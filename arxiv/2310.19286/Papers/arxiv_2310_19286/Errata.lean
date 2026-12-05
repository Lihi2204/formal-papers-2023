module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Wang, Cosmin G. Petra, "Local
   convergence of a sequential quadratic programming method for a class of nonsmooth nonconvex
   objectives", arXiv:2310.19286, https://arxiv.org/abs/2310.19286. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See Papers/arxiv_2310_19286/README.md. -/

public import Papers.arxiv_2310_19286.GlobalConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2310_19286.PotentialKL
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential

/-! # Compiled Source Discrepancies and Sharp Repairs (`arXiv:2310.19286`)
Genuine-carrier counterexamples on `EuclideanSpace ℝ (Fin 2)` and sharp repair theorems for
`eqn:opt-sqp-fea-I`, `lem:lambda-sqp-prop`, penalty stabilization (`alg:sqp`/`lem:bounded-lp`/
`thm:simp-KKT`/`prop:large-k`), `Algorithm_local.tex:18` (`dom ∂F*`), accumulation-point
feasibility in `lem:bounded-lp`, and `lem:step-size`/`lem:lag-decrease`/`thm:local-KL`. -/

namespace Papers.arxiv_2310_19286
@[expose] public section
open Filter Set Optimization VariationalAnalysis
open scoped Topology BigOperators Gradient InnerProductSpace NNReal
universe u₁ u₂ u₃

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable def e0 : E2 := WithLp.toLp 2 ![1, 0]
private noncomputable def e1 : E2 := WithLp.toLp 2 ![0, 1]
private lemma e0_inner (z : E2) : ⟪e0, z⟫_ℝ = z 0 := by
  dsimp [e0]; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [inner]
private lemma e1_inner (z : E2) : ⟪e1, z⟫_ℝ = z 1 := by
  dsimp [e1]; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [inner]
private lemma norm_e0 : ‖e0‖ = 1 := by
  have h : ‖e0‖ ^ 2 = 1 := by simp [e0, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  nlinarith [norm_nonneg e0]
private lemma norm_e1 : ‖e1‖ = 1 := by
  have h : ‖e1‖ ^ 2 = 1 := by simp [e1, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  nlinarith [norm_nonneg e1]
private lemma forall_fin1 {P : Fin 1 → Prop} (h0 : P 0) : ∀ i, P i := fun i ↦
  Subsingleton.elim i 0 ▸ h0
private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j, P j :=
  fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1
private lemma e2_mem_closedBall {x : E2} {R : ℝ} (hR : 0 ≤ R) (h : (x 0) ^ 2 + (x 1) ^ 2 ≤ R ^ 2) :
    x ∈ Metric.closedBall 0 R := by
  have h2 : ‖x‖ ^ 2 ≤ R ^ 2 := by
    simpa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
  rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_sq_le_sq h2 hR
private lemma e2_affine_grad (c : E2) (b : ℝ) {f : E2 → ℝ} (hf : ∀ z, f z = ⟪c, z⟫_ℝ + b)
    (x : E2) : ∇ f x = c := by
  rw [funext hf, show (∇ (fun z : E2 ↦ ⟪c, z⟫_ℝ + b) x) = (InnerProductSpace.toDual ℝ E2).symm
    (fderiv ℝ (fun z : E2 ↦ innerSL ℝ c z + b) x) from rfl,
    (((innerSL ℝ c).hasFDerivAt).add_const b).fderiv,
    (InnerProductSpace.toDual ℝ E2).symm_apply_eq]; ext z; simp
private lemma hasStrictFDerivAt_half_norm_sq (x : E2) :
    HasStrictFDerivAt (fun z : E2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ x) x := by
  convert (hasStrictFDerivAt_norm_sq x).const_mul (1 / 2 : ℝ) using 1; ext v; simp
private noncomputable def mkConstBoundedSQP {ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]
    {P : NonlinearProgram E2 ιEq ιIneq} {D : Set E2} {S : SQPIteration P} {b : ℝ} (hb : 0 < b)
    (hB : ∀ k, S.B k = b • ContinuousLinearMap.id ℝ E2) (hfeas : P.feasibleSet ⊆ D)
    (hx : ∀ k, S.x k ∈ D) (hxd : ∀ k, S.x k + S.d k ∈ D) : HasBoundedSQPIterates P D S :=
  { feasible_subset := hfeas, x_mem := hx, x_add_d_mem := hxd, b := b, b_pos := hb, M_B := b,
    M_B_nonneg := hb.le, B_coercive := fun k _ ↦ by simp [hB k, inner_smul_right],
    B_symm := fun k _ _ ↦ by simp [hB k, real_inner_smul_left, real_inner_smul_right],
    B_bounded := fun k ↦ by
      rw [hB k, norm_smul, Real.norm_of_nonneg hb.le]
      exact mul_le_of_le_one_right hb.le ContinuousLinearMap.norm_id_le }
private noncomputable def mkAffineLip {ιEq ιIneq : Type*} (P : NonlinearProgram E2 ιEq ιIneq)
    (heq : ∀ i, ∃ c b, ∀ z, P.eqCon i z = ⟪c, z⟫_ℝ + b)
    (hineq : ∀ j, ∃ c b, ∀ z, P.ineqCon j z = ⟪c, z⟫_ℝ + b) : HasLipschitzConstraintGradients P :=
  { eqCon_c1 := fun i ↦ let ⟨c, _, h⟩ := heq i; by
      rw [funext h]; exact (innerSL ℝ c).contDiff.add contDiff_const,
    ineqCon_c1 := fun j ↦ let ⟨c, _, h⟩ := hineq j; by
      rw [funext h]; exact (innerSL ℝ c).contDiff.add contDiff_const, H := 0, H_nonneg := le_rfl,
    eqCon_grad_lip := fun i x y ↦ let ⟨c, b, h⟩ := heq i; by
      rw [e2_affine_grad c b h x, e2_affine_grad c b h y]; simp,
    ineqCon_grad_lip := fun j x y ↦ let ⟨c, b, h⟩ := hineq j; by
      rw [e2_affine_grad c b h x, e2_affine_grad c b h y]; simp }
private lemma e2_hasMFCQ {ιIneq : Type*} (P : NonlinearProgram E2 (Fin 1) ιIneq) (x : E2)
    (heq : ∀ z, P.eqCon 0 z = z 1) (hineq : ∀ j, 0 < P.ineqCon j x) : P.HasMFCQ x := by
  rw [P.hasMFCQ_iff_gradient]; have hg0 : ∇ (P.eqCon 0) x = e1 :=
    e2_affine_grad e1 0 (fun w ↦ by rw [heq, e1_inner, add_zero]) x
  refine ⟨(Fintype.linearIndependent_iff (R := ℝ)).2 (fun c hc ↦ forall_fin1 ?_), 0,
    fun _ ↦ by simp, fun j hj ↦ by rw [P.mem_activeSet_iff] at hj; linarith [hineq j]⟩
  exact (by simpa [hg0] using hc : c 0 = 0 ∨ e1 = 0).resolve_right
    (fun h ↦ by simpa [e1] using congrArg (fun v : E2 ↦ v 1) h)
private noncomputable def sqpCounterProgram : NonlinearProgram E2 (Fin 1) (Fin 2) :=
  { obj := fun x ↦ -2 * |x 1| + (1 / 2 : ℝ) * ‖x‖ ^ 2, eqCon := fun _ x ↦ x 1,
    ineqCon := fun j x ↦ if j = 0 then x 0 + 1 else 1 - x 0 }
private lemma sqpCounter_obj_eq :
    sqpCounterProgram.obj = fun z : E2 ↦ 0 * z 0 + (-2 : ℝ) * |z 1| + (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
  ext z; dsimp [sqpCounterProgram]; ring
private lemma sqpCounter_grad_eq (z : E2) : ∇ (sqpCounterProgram.eqCon 0) z = e1 :=
  e2_affine_grad e1 0 (fun w ↦ by simp [sqpCounterProgram, e1_inner]) z
private lemma sqpCounter_ineq_eq (j : Fin 2) (z : E2) :
    sqpCounterProgram.ineqCon j z = ⟪if j = 0 then e0 else -e0, z⟫_ℝ + 1 := by
  by_cases hj : j = 0 <;> simp [sqpCounterProgram, hj, e0_inner]; ring
private noncomputable def sqpCounter_hasUpperC2Objective :=
  hasUpperC2Objective_closedBall_absModel sqpCounterProgram 0 (-2) 1 2 (by norm_num) one_pos
    zero_le_two sqpCounter_obj_eq
private noncomputable def sqpCounter_hasLipschitzConstraintGradients := mkAffineLip
  sqpCounterProgram (fun _ ↦ ⟨e1, 0, fun w ↦ by simp [sqpCounterProgram, e1_inner]⟩)
  fun j ↦ ⟨if j = 0 then e0 else -e0, 1, sqpCounter_ineq_eq j⟩
private lemma sqpCounter_feasible_zero : sqpCounterProgram.IsFeasible 0 :=
  ⟨fun _ ↦ rfl, forall_fin2 (by simp [sqpCounterProgram]) (by simp [sqpCounterProgram])⟩
private lemma sqpCounter_hasMFCQ_zero : sqpCounterProgram.HasMFCQ 0 := e2_hasMFCQ sqpCounterProgram
  0 (fun _ ↦ rfl) (forall_fin2 (by norm_num [sqpCounterProgram]) (by norm_num [sqpCounterProgram]))
private lemma sqpCounter_not_diff_zero : ¬ DifferentiableAt ℝ sqpCounterProgram.obj 0 :=
  not_differentiableAt_e2_absModel sqpCounter_obj_eq (by norm_num) rfl
private lemma multSupNorm_fin1_eq_abs {lamEq : Fin 1 → ℝ} {ιIneq : Type*} [Fintype ιIneq] :
    multSupNorm lamEq (fun _ : ιIneq ↦ (0 : ℝ)) = |lamEq 0| := by
  rw [multSupNorm_def, show Finset.univ.sup (fun i : Fin 1 ↦ ‖lamEq i‖₊) = ‖lamEq 0‖₊ by
    simp [Finset.univ_unique], show Finset.univ.sup (fun _ : ιIneq ↦ ‖(0 : ℝ)‖₊) = 0 by simp,
    NNReal.coe_zero, max_eq_left (NNReal.coe_nonneg _), coe_nnNorm, Real.norm_eq_abs]
/-! ### 1. Erratum `eqn:opt-sqp-fea-I` (`Algorithm2.tex:150`) -/
/-- Literal inconsistent equality set `V_k^e = {i ∈ E | v_i * w_i ≠ 0}` (`eqn:opt-sqp-fea-I`). -/
noncomputable def literalInconsistentEq {ιEq : Type*} [Fintype ιEq] (v w : ιEq → ℝ) :
    Finset ιEq := by classical exact Finset.univ.filter fun i ↦ v i * w i ≠ 0
private noncomputable def err1X : E2 := WithLp.toLp 2 ![0, (2 : ℝ)]
private noncomputable def err1D : E2 := WithLp.toLp 2 ![0, (-1 : ℝ)]
private noncomputable def err1B : E2 →L[ℝ] E2 := (2 : ℝ) • ContinuousLinearMap.id ℝ E2
private lemma err1_hg : (0 : E2) ∈ clarkeGradSubdiff sqpCounterProgram.obj err1X := by
  have hev : sqpCounterProgram.obj =ᶠ[𝓝 err1X]
      ((fun z : E2 ↦ ⟪(-2 : ℝ) • e1, z⟫_ℝ) + fun z : E2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds err1X zero_lt_one) fun z hz ↦ by
      have hd : |z 1 - 2| < 1 := by
        simpa [Real.norm_eq_abs, err1X] using (PiLp.norm_apply_le (z - err1X) 1).trans_lt hz
      dsimp [sqpCounterProgram]
      rw [abs_of_pos (by linarith [(abs_lt.1 hd).1]), real_inner_smul_left, e1_inner]
  rw [(HasStrictFDerivAt.congr_of_eventuallyEq (by
      rw [show (innerSL ℝ (0 : E2)) = innerSL ℝ ((-2 : ℝ) • e1) + innerSL ℝ err1X by
        rw [← map_add, show (-2 : ℝ) • e1 + err1X = 0 by ext i; fin_cases i <;> simp [e1, err1X]]]
      exact ((innerSL ℝ _).hasStrictFDerivAt).add (hasStrictFDerivAt_half_norm_sq err1X))
    hev.symm).clarkeGradSubdiff_eq_singleton]; rfl
private lemma err1_lin : sqpCounterProgram.eqCon 0 err1X +
    ⟪∇ (sqpCounterProgram.eqCon 0) err1X, err1D⟫_ℝ = 1 := by
  rw [sqpCounter_grad_eq, e1_inner]; dsimp [sqpCounterProgram, err1X, err1D]; norm_num
private lemma err1_kkt : IsRelaxedQPKKT sqpCounterProgram err1X 0 err1B 2 err1D (fun _ ↦ 1)
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ -2) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 4) (fun _ ↦ 2) :=
  ⟨by ext i; fin_cases i <;> simp [err1B, err1D, sqpCounter_grad_eq, e1],
    forall_fin1 (by dsimp; rw [err1_lin]; norm_num), fun _ ↦ by simp,
    fun j ↦ ⟨le_rfl, by
      rw [e2_affine_grad _ 1 (sqpCounter_ineq_eq j)]
      by_cases hj : j = 0 <;> simp [hj, sqpCounterProgram, e0_inner, err1X, err1D]⟩,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
/-- Disproof of literal `eqn:opt-sqp-fea-I` (`Algorithm2.tex:150`): under relaxed-QP KKT with
`θ > 0`, `v_i * w_i = 0` so `V_k^e = ∅`, even when `c_0(x) + ⟨∇ c_0(x), d⟩ = 1 ≠ 0`. -/
theorem erratum_inconsistentEq_empty :
    (∀ {E : Type u₁} {ιEq : Type u₂} {ιIneq : Type u₃} [NormedAddCommGroup E]
        [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ιEq] [Fintype ιIneq]
        {P : NonlinearProgram E ιEq ιIneq} {x g : E} {B : E →L[ℝ] E} {theta : ℝ}, 0 < theta →
        ∀ {d : E} {v w lamEq p q : ιEq → ℝ} {t lamIneq r : ιIneq → ℝ},
          IsRelaxedQPKKT P x g B theta d v w t lamEq lamIneq p q r →
        (∀ i : ιEq, v i * w i = 0) ∧ literalInconsistentEq v w = ∅ ∧
          {i : ιEq | v i * w i ≠ 0} = (∅ : Set ιEq)) ∧
      (∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 2))
        (O D : Set (EuclideanSpace ℝ (Fin 2))) (x g d : EuclideanSpace ℝ (Fin 2))
        (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v w lamEq p q : Fin 1 → ℝ)
        (t lamIneq r : Fin 2 → ℝ) (_ : HasUpperC2Objective P O D)
        (_ : HasLipschitzConstraintGradients P), P.IsFeasible 0 ∧ P.HasMFCQ 0 ∧
        ¬ DifferentiableAt ℝ P.obj 0 ∧ g ∈ clarkeGradSubdiff P.obj x ∧ d ≠ 0 ∧
        IsRelaxedQPKKT P x g B 2 d v w t lamEq lamIneq p q r ∧ v 0 = 1 ∧ w 0 = 0 ∧
        P.eqCon 0 x + ⟪∇ (P.eqCon 0) x, d⟫_ℝ = 1 ∧ P.eqCon 0 x + ⟪∇ (P.eqCon 0) x, d⟫_ℝ ≠ 0 ∧
        literalInconsistentEq v w = ∅) := by
  refine ⟨fun {E ιEq ιIneq _ _ _ _ _ P x g B theta} _ {d v w lamEq p q t lamIneq r} hkkt ↦ ?_,
    ⟨sqpCounterProgram, Set.univ, Metric.closedBall 0 2, err1X, 0, err1D, err1B, (fun _ ↦ 1),
      (fun _ ↦ 0), (fun _ ↦ -2), (fun _ ↦ 0), (fun _ ↦ 4), (fun _ ↦ 0), (fun _ ↦ 0), (fun _ ↦ 2),
      sqpCounter_hasUpperC2Objective, sqpCounter_hasLipschitzConstraintGradients,
      sqpCounter_feasible_zero, sqpCounter_hasMFCQ_zero, sqpCounter_not_diff_zero, err1_hg,
      fun h ↦ by simpa [err1D] using congrArg (· 1) h, err1_kkt, rfl, rfl, err1_lin,
      by rw [err1_lin]; norm_num, Finset.filter_eq_empty_iff.2 fun _ _ ↦ by simp⟩⟩
  rcases hkkt with ⟨_, _, _, _, hpq, _, hcomp, _, _, _⟩
  have hvw : ∀ i : ιEq, v i * w i = 0 := fun i ↦ by
    have : p i + q i = 2 * theta := by linarith [(hpq i).1, (hpq i).2]
    rcases lt_or_ge 0 (p i) with hp | hp
    · rw [(mul_eq_zero.1 (hcomp i).1).resolve_left hp.ne', zero_mul]
    · rw [(mul_eq_zero.1 (hcomp i).2).resolve_left (by linarith : 0 < q i).ne', mul_zero]
  exact ⟨hvw, Finset.filter_eq_empty_iff.2 fun i _ ↦ not_not.2 (hvw i),
    Set.eq_empty_iff_forall_notMem.2 fun i hi ↦ hi (hvw i)⟩
/-- Sharp repair for `eqn:opt-sqp-fea-I`: `consistentEq` and `inconsistentEq` partition `univ`,
match `c_i(x) + ⟨∇ c_i(x), d⟩ ≠ 0`, satisfy `lambda_sqp_prop`, and capture `0 ∈ inconsistentEq`. -/
theorem erratum_inconsistentEq_repair :
    (∀ {E : Type u₁} {ιEq : Type u₂} {ιIneq : Type u₃} [NormedAddCommGroup E]
        [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ιEq] [Fintype ιIneq] [DecidableEq ιEq]
        {P : NonlinearProgram E ιEq ιIneq} {x g : E} {B : E →L[ℝ] E} {theta : ℝ}, 0 < theta →
        ∀ {d : E} {v w lamEq p q : ιEq → ℝ} {t lamIneq r : ιIneq → ℝ},
          IsRelaxedQPKKT P x g B theta d v w t lamEq lamIneq p q r →
        Disjoint (consistentEq v w) (inconsistentEq v w) ∧
          consistentEq v w ∪ inconsistentEq v w = Finset.univ ∧
          (∀ i : ιEq, P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ ≠ 0 ↔ i ∈ inconsistentEq v w) ∧
          (∀ i ∈ inconsistentEq v w, v i * w i = 0 ∧ lamEq i = -eqConstraintSign P x i d * theta))
      ∧ (∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 2))
        (O D : Set (EuclideanSpace ℝ (Fin 2))) (x g d : EuclideanSpace ℝ (Fin 2))
        (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v w lamEq p q : Fin 1 → ℝ)
        (t lamIneq r : Fin 2 → ℝ) (_ : HasUpperC2Objective P O D)
        (_ : HasLipschitzConstraintGradients P), P.IsFeasible 0 ∧ P.HasMFCQ 0 ∧
        ¬ DifferentiableAt ℝ P.obj 0 ∧ g ∈ clarkeGradSubdiff P.obj x ∧ d ≠ 0 ∧
        IsRelaxedQPKKT P x g B 2 d v w t lamEq lamIneq p q r ∧ v 0 = 1 ∧ w 0 = 0 ∧
        P.eqCon 0 x + ⟪∇ (P.eqCon 0) x, d⟫_ℝ = 1 ∧ (0 : Fin 1) ∈ inconsistentEq v w) := by
  refine ⟨fun {E ιEq ιIneq _ _ _ _ _ _ P x g B theta} htheta {d v w lamEq p q t lamIneq r}
      hkkt ↦ ?_, ⟨sqpCounterProgram, Set.univ, Metric.closedBall 0 2, err1X, 0, err1D, err1B,
      (fun _ ↦ 1), (fun _ ↦ 0), (fun _ ↦ -2), (fun _ ↦ 0), (fun _ ↦ 4), (fun _ ↦ 0), (fun _ ↦ 0),
      (fun _ ↦ 2), sqpCounter_hasUpperC2Objective, sqpCounter_hasLipschitzConstraintGradients,
      sqpCounter_feasible_zero, sqpCounter_hasMFCQ_zero, sqpCounter_not_diff_zero, err1_hg,
      fun h ↦ by simpa [err1D] using congrArg (· 1) h, err1_kkt, rfl, rfl, err1_lin,
      mem_inconsistentEq.2 (Or.inl one_ne_zero)⟩⟩
  have hprop := lambda_sqp_prop htheta hkkt
  refine ⟨disjoint_consistentEq_inconsistentEq _ _, union_consistentEq_inconsistentEq _ _,
    fun i ↦ ?_, hprop.2.2.2.1⟩
  rw [show P.eqCon i x + ⟪∇ (P.eqCon i) x, d⟫_ℝ = v i - w i by linarith [hkkt.2.1 i],
    mem_inconsistentEq]
  exact ⟨fun hne ↦ not_and_or.1 fun ⟨hv, hw⟩ ↦ hne (by simp [hv, hw]), fun hvw ↦ by
    rcases mul_eq_zero.1 (hprop.2.2.2.1 i (mem_inconsistentEq.2 hvw)).1 with h | h <;>
      [rw [h, zero_sub]; rw [h, sub_zero]] <;> simp_all⟩
/-! ### 2. Erratum `lem:lambda-sqp-prop` (`Algorithm2.tex:217, 242`) -/
private noncomputable def ineqBoundProgram : NonlinearProgram E2 (Fin 1) (Fin 1) :=
  { obj := fun x ↦ 2 * x 0 - |x 1| + (1 / 2 : ℝ) * ‖x‖ ^ 2, eqCon := fun _ x ↦ x 1,
    ineqCon := fun _ x ↦ x 0 }
/-- Disproof of strict `λ_j^{k+1} < θ_k` on `consistentIneq t` (`Algorithm2.tex:217, 242`) via an
`E2` KKT tuple with `θ = 1`, `t 0 = r 0 = 0`, and `λ_0 = 1`. -/
theorem erratum_lambda_sqp_prop_strict_lt_false :
    (∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1))
        (O D : Set (EuclideanSpace ℝ (Fin 2))) (x g d : EuclideanSpace ℝ (Fin 2))
        (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (v w lamEq p q t lamIneq r : Fin 1 → ℝ) (_ : HasUpperC2Objective P O D)
        (_ : HasLipschitzConstraintGradients P), P.IsFeasible x ∧ P.HasMFCQ x ∧
        ¬ DifferentiableAt ℝ P.obj 0 ∧ g ∈ clarkeGradSubdiff P.obj x ∧ d ≠ 0 ∧
        IsRelaxedQPKKT P x g B 1 d v w t lamEq lamIneq p q r ∧
        t 0 = 0 ∧ (0 : Fin 1) ∈ consistentIneq t ∧ r 0 = 0 ∧ lamIneq 0 = 1) ∧
      ¬ (∀ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1))
          (O D : Set (EuclideanSpace ℝ (Fin 2))) (x g d : EuclideanSpace ℝ (Fin 2))
          (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (theta : ℝ)
          (v w lamEq p q t lamIneq r : Fin 1 → ℝ), HasUpperC2Objective P O D →
          HasLipschitzConstraintGradients P → 0 < theta → g ∈ clarkeGradSubdiff P.obj x →
          IsRelaxedQPKKT P x g B theta d v w t lamEq lamIneq p q r →
          ∀ j ∈ consistentIneq t, lamIneq j < theta) := by
  let x : E2 := WithLp.toLp 2 ![(1 : ℝ), 0]; let g : E2 := WithLp.toLp 2 ![(3 : ℝ), 0]
  let d : E2 := WithLp.toLp 2 ![(-1 : ℝ), 0]; let B : E2 →L[ℝ] E2 := (2 : ℝ) • .id ℝ E2
  have hobj_eq : ineqBoundProgram.obj = fun z : E2 ↦ 2 * z 0 + (-1 : ℝ) * |z 1| +
      (1 / 2 : ℝ) * ‖z‖ ^ 2 := by ext z; dsimp [ineqBoundProgram]; ring
  let hobj := hasUpperC2Objective_closedBall_absModel ineqBoundProgram 2 (-1) 1 2 (by norm_num)
    one_pos zero_le_two hobj_eq
  let hlip := mkAffineLip ineqBoundProgram
    (fun _ ↦ ⟨e1, 0, fun _ ↦ by simp [ineqBoundProgram, e1_inner]⟩)
    (fun _ ↦ ⟨e0, 0, fun _ ↦ by simp [ineqBoundProgram, e0_inner]⟩)
  have hg : g ∈ clarkeGradSubdiff ineqBoundProgram.obj x := mem_clarkeGradSubdiff_e2_absModel
    hobj_eq (by norm_num) rfl (by norm_num [x, g]) (by norm_num [g])
  have hgi : ∀ z, ∇ (ineqBoundProgram.ineqCon 0) z = e0 :=
    e2_affine_grad e0 0 (fun w ↦ by simp [ineqBoundProgram, e0_inner])
  have hineq : ineqBoundProgram.ineqCon 0 x + ⟪∇ (ineqBoundProgram.ineqCon 0) x, d⟫_ℝ + 0 = 0 := by
    rw [hgi, e0_inner]; norm_num [ineqBoundProgram, x, d]
  have hkkt : IsRelaxedQPKKT ineqBoundProgram x g B 1 d (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) :=
    ⟨by ext i; fin_cases i <;> simp [g, B, d, hgi, e0]; norm_num, forall_fin1 (by
        dsimp; rw [e2_affine_grad e1 0 (fun _ ↦ by simp [ineqBoundProgram, e1_inner]) x, e1_inner]
        norm_num [ineqBoundProgram, x, d]),
      forall_fin1 (by dsimp; rw [hineq, mul_zero]), forall_fin1 ⟨zero_le_one, by dsimp; rw [hineq]⟩,
      fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have ht0 : (0 : Fin 1) ∈ consistentIneq (fun _ : Fin 1 ↦ (0 : ℝ)) := mem_consistentIneq.2 rfl
  exact ⟨⟨ineqBoundProgram, Set.univ, Metric.closedBall 0 2, x, g, d, B, (fun _ ↦ 0), (fun _ ↦ 0),
    (fun _ ↦ 0), (fun _ ↦ 1), (fun _ ↦ 1), (fun _ ↦ 0), (fun _ ↦ 1), (fun _ ↦ 0), hobj, hlip,
    ⟨fun _ ↦ rfl, fun _ ↦ by dsimp [ineqBoundProgram, x]; norm_num⟩, e2_hasMFCQ ineqBoundProgram x
      (fun _ ↦ rfl) (forall_fin1 (by norm_num [ineqBoundProgram, x])),
    not_differentiableAt_e2_absModel hobj_eq (by norm_num) rfl, hg,
    fun h ↦ by simpa [d] using congrArg (fun z : E2 ↦ z 0) h, hkkt, rfl, ht0, rfl, rfl⟩,
    fun hall ↦ absurd (hall _ _ _ x g d B 1 _ _ _ _ _ _ _ _ hobj hlip one_pos hg hkkt 0 ht0)
      (by norm_num)⟩
/-- Sharp repair for `lem:lambda-sqp-prop`: closed interval bound `λ_j^{k+1} ∈ [0, θ]` on
`consistentIneq t` and all `j`, with `λ_j^{k+1} = θ` on `inconsistentIneq t`. -/
theorem erratum_lambda_sqp_prop_repair {E ιEq ιIneq : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ιEq] [Fintype ιIneq]
    {P : NonlinearProgram E ιEq ιIneq} {x g d : E} {B : E →L[ℝ] E} {theta : ℝ} (htheta : 0 < theta)
    {v w lamEq p q : ιEq → ℝ} {t lamIneq r : ιIneq → ℝ}
    (hkkt : IsRelaxedQPKKT P x g B theta d v w t lamEq lamIneq p q r) :
    (∀ j ∈ consistentIneq t, lamIneq j ∈ Set.Icc 0 theta) ∧ (∀ j, lamIneq j ∈ Set.Icc 0 theta) ∧
      (∀ j ∈ inconsistentIneq t, lamIneq j = theta) :=
  let hprop := lambda_sqp_prop htheta hkkt; ⟨fun j _ ↦ hprop.2.1 j, hprop.2.1, hprop.2.2.2.2⟩
/-! ### 3. Erratum `lem:bounded-lp` / `thm:simp-KKT` / `prop:large-k` -/
private lemma eq_of_tendsto_of_mapClusterPt {x : ℕ → E2} {a b : E2} (hx : Tendsto x atTop (𝓝 a))
    (hc : MapClusterPt b atTop x) : b = a :=
  let ⟨_, hφ, h⟩ := hc.tendsto_subseq; tendsto_nhds_unique h (hx.comp hφ.tendsto_atTop)
private noncomputable def pow2X (k : ℕ) : E2 := WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ)), 0]
private noncomputable def pow2D (k : ℕ) : E2 := WithLp.toLp 2 ![-(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), 0]
private lemma pow2D_ne_zero (k : ℕ) : pow2D k ≠ 0 :=
  fun h ↦ absurd (congrArg (fun z : E2 ↦ z 0) h) (neg_ne_zero.2 (by positivity))
private lemma pow2D_quad (k : ℕ) : ⟪pow2D k, ((2 : ℝ) • ContinuousLinearMap.id ℝ E2) (pow2D k)⟫_ℝ =
    2 * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ 2 := by
  dsimp [pow2D]; simp [inner_smul_right, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
private lemma pow2_step (k : ℕ) : (2 : ℝ) ^ (-(k : ℤ)) = 2 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
  rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by push_cast; ring, zpow_sub₀ two_ne_zero, zpow_one]
  ring
private lemma pow2X_add_pow2D (k : ℕ) : pow2X k + (1 : ℝ) • pow2D k = pow2X (k + 1) := by
  ext i; fin_cases i <;> [skip; simp [pow2X, pow2D]]; dsimp only [pow2X, pow2D]
  change (2 : ℝ) ^ (-(k : ℤ)) + 1 * -(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) =
    (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)); rw [pow2_step k]; ring
private lemma pow2X_norm_sq (k : ℕ) : ‖pow2X k‖ ^ 2 = ((2 : ℝ) ^ (-(k : ℤ))) ^ 2 := by
  dsimp [pow2X]; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
private lemma pow2X_norm (k : ℕ) : ‖pow2X k‖ = (1 / 2 : ℝ) ^ k := by
  have hsq := pow2X_norm_sq k; have : (0 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  rw [show ‖pow2X k‖ = (2 : ℝ) ^ (-(k : ℤ)) by nlinarith [norm_nonneg (pow2X k)], zpow_neg,
    zpow_natCast, one_div, inv_pow]
private lemma pow2X_tendsto : Tendsto pow2X atTop (𝓝 (0 : E2)) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, funext pow2X_norm]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
private lemma pow2_lineSearch {ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]
    {P : NonlinearProgram E2 ιEq ιIneq} {θ : ℕ → ℝ} (k : ℕ)
    (ho : ∀ n, P.obj (pow2X n) = (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(n : ℤ))) ^ 2)
    (hv : constraintViolation P (pow2X (k + 1)) = constraintViolation P (pow2X k)) :
    LineSearchCondAt P (fun _ ↦ (2 : ℝ) • .id ℝ E2) θ pow2X pow2D (1 / 2) k 1 := by
  rw [lineSearchCondAt_def, pow2X_add_pow2D k, meritFun_def, meritFun_def, hv, pow2D_quad k, ho k,
    ho (k + 1), pow2_step k]; nlinarith [sq_nonneg ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))]
private lemma pow2X_feasible (k : ℕ) : sqpCounterProgram.IsFeasible (pow2X k) :=
  ⟨fun _ ↦ rfl, forall_fin2 (by dsimp [sqpCounterProgram, pow2X]; positivity)
    (by dsimp [sqpCounterProgram, pow2X]; exact sub_nonneg.2 (zpow_le_one_of_nonpos₀ one_le_two
      (by omega)))⟩
private lemma half_pow_succ_le (k : ℕ) : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
  rw [pow_succ']; nlinarith [pow_le_one₀ (n := k) (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
private noncomputable def nonStabSQP : SQPIteration sqpCounterProgram :=
  { x := pow2X, d := pow2D, B := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ E2,
    g := fun k ↦ WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ)), 3 / 2 - (1 / 2 : ℝ) ^ (k + 1)],
    theta := fun k ↦ 2 - (1 / 2 : ℝ) ^ k, v := fun _ _ ↦ 0, w := fun _ _ ↦ 0, t := fun _ _ ↦ 0,
    lamIneq := fun _ _ ↦ 0, lamEq := fun k _ ↦ 3 / 2 - (1 / 2 : ℝ) ^ (k + 1),
    p := fun k _ ↦ (2 - (1 / 2 : ℝ) ^ k) + (3 / 2 - (1 / 2 : ℝ) ^ (k + 1)),
    q := fun k _ ↦ (2 - (1 / 2 : ℝ) ^ k) - (3 / 2 - (1 / 2 : ℝ) ^ (k + 1)),
    r := fun k _ ↦ 2 - (1 / 2 : ℝ) ^ k, alpha := fun _ ↦ 1, eta := 1 / 2, tauAlpha := 1 / 2,
    gamma := 1 / 2, eta_mem := ⟨by norm_num, by norm_num⟩, step_exp := fun _ ↦ 0,
    tauAlpha_mem := ⟨by norm_num, by norm_num⟩, gamma_pos := by norm_num,
    alpha_eq := fun _ ↦ by norm_num, lineSearch_min := fun _ _ ↦ by simp,
    x_succ := fun k ↦ by simpa using (pow2X_add_pow2D k).symm,
    theta_pos := fun k ↦ by
      linarith [pow_le_one₀ (n := k) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)],
    g_mem := fun k ↦ mem_clarkeGradSubdiff_e2_absModel sqpCounter_obj_eq (by norm_num) rfl
      (by simp [pow2X]) (abs_le.2 ⟨by dsimp; linarith [half_pow_succ_le k],
        by dsimp; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1)]⟩),
    kkt := fun k ↦ by
      have hrel : (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ']; ring
      have h0 : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      have hd0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by positivity
      refine ⟨?_, forall_fin1 (by dsimp; rw [sqpCounter_grad_eq, e1_inner]; simp [sqpCounterProgram,
        pow2X, pow2D]), fun _ ↦ by simp, forall_fin2 ⟨le_rfl, ?_⟩ ⟨le_rfl, ?_⟩,
        fun _ ↦ ⟨by ring, by ring⟩, fun _ ↦ by ring, fun _ ↦ by simp, fun _ ↦ by simp,
        fun _ ↦ ⟨le_rfl, le_rfl, by dsimp; linarith [half_pow_succ_le k],
          by dsimp; linarith [half_pow_succ_le k]⟩,
        fun _ ↦ ⟨le_rfl, by
          linarith [pow_le_one₀ (n := k) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]⟩⟩
      · rw [Fin.sum_univ_one, Fin.sum_univ_two, sqpCounter_grad_eq]; ext i; fin_cases i
        · dsimp [pow2X, pow2D, e1]; change (2 : ℝ) ^ (-(k : ℤ)) +
            2 * -(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) - _ - _ = 0; rw [pow2_step k]; ring
        · simp [pow2X, pow2D, e1]
      · dsimp; rw [e2_affine_grad _ 1 (sqpCounter_ineq_eq 0)]; simp only [↓reduceIte, e0_inner]
        change 0 ≤ (2 : ℝ) ^ (-(k : ℤ)) + 1 + -(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) + 0
        linarith [pow2_step k]
      · dsimp; rw [e2_affine_grad _ 1 (sqpCounter_ineq_eq 1)]; simp only [one_ne_zero, ↓reduceIte,
          inner_neg_left, e0_inner, sqpCounterProgram]; change 0 ≤ 1 - (2 : ℝ) ^ (-(k : ℤ)) +
          -(-(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) + 0
        linarith [zpow_le_one_of_nonpos₀ (one_le_two : (1 : ℝ) ≤ 2) (by omega : -(k : ℤ) ≤ 0)],
    lineSearch_ok := fun k ↦ pow2_lineSearch k
      (fun m ↦ by dsimp [sqpCounterProgram]; rw [pow2X_norm_sq]; simp [pow2X])
      (by simp [(constraintViolation_eq_zero_iff _ _).2 (pow2X_feasible _)]) }
private noncomputable def nonStab_hasBoundedSQPIterates :
    HasBoundedSQPIterates sqpCounterProgram (Metric.closedBall (0 : E2) 2) nonStabSQP :=
  have hpowX : ∀ k : ℕ, pow2X k ∈ Metric.closedBall (0 : E2) 2 := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pow2X_norm]
    exact (pow_le_one₀ (by norm_num) (by norm_num)).trans one_le_two
  mkConstBoundedSQP two_pos (fun _ ↦ rfl) (fun x hx ↦ e2_mem_closedBall zero_le_two <| by
      have he0 := hx.1 0; have hi0 := hx.2 0; have hi1 := hx.2 1
      dsimp [sqpCounterProgram] at he0 hi0 hi1; nlinarith) hpowX fun k ↦ by
    rw [show nonStabSQP.x k + nonStabSQP.d k = pow2X (k + 1) by
      simpa [nonStabSQP] using pow2X_add_pow2D k]; exact hpowX (k + 1)
/-- Disproof of finite penalty stabilization under `HasPaperPenaltyUpdate` (`lem:bounded-lp`,
`thm:simp-KKT`, `prop:large-k`, `Algorithm2.tex:473, 540, 594`, `Algorithm_local.tex:132-135`). -/
theorem erratum_paperPenaltyUpdate_not_stabilizes :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 2))
      (O D : Set (EuclideanSpace ℝ (Fin 2))) (S : SQPIteration P) (_ : HasUpperC2Objective P O D)
      (_ : HasLipschitzConstraintGradients P) (_ : HasBoundedSQPIterates P D S),
      HasPaperPenaltyUpdate S ∧ (∀ xBar, MapClusterPt xBar atTop S.x → P.IsFeasible xBar) ∧
      (∀ xBar, MapClusterPt xBar atTop S.x → P.HasMFCQ xBar) ∧
      MapClusterPt (0 : EuclideanSpace ℝ (Fin 2)) atTop S.x ∧ (∀ k, S.d k ≠ 0) ∧
      ¬ DifferentiableAt ℝ P.obj 0 ∧ (∀ k, multSupNorm (S.lamEq k) (S.lamIneq k) ≤ 2) ∧
      (∀ k, S.theta k < S.theta (k + 1)) ∧ ¬ ∃ k₀ : ℕ, ∀ k ≥ k₀, S.theta k = S.theta k₀ := by
  have hmult_eq : ∀ k, multSupNorm (nonStabSQP.lamEq k) (nonStabSQP.lamIneq k) =
      3 / 2 - (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    dsimp [nonStabSQP]
    rw [multSupNorm_fin1_eq_abs, abs_of_nonneg (by linarith [half_pow_succ_le k])]
  have hlt : ∀ k, nonStabSQP.theta k < nonStabSQP.theta (k + 1) := fun k ↦ by
    dsimp [nonStabSQP]; have : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith [show (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) by rw [pow_succ']; ring]
  exact ⟨sqpCounterProgram, Set.univ, Metric.closedBall 0 2, nonStabSQP,
    sqpCounter_hasUpperC2Objective, sqpCounter_hasLipschitzConstraintGradients,
    nonStab_hasBoundedSQPIterates, hasPaperPenaltyUpdate_iff.2 fun k ↦ by
      rw [hmult_eq k, show 3 / 2 - (1 / 2 : ℝ) ^ (k + 1) + nonStabSQP.gamma =
        nonStabSQP.theta (k + 1) by dsimp [nonStabSQP]; ring, max_eq_right (hlt k).le],
    fun _ h ↦ (eq_of_tendsto_of_mapClusterPt pow2X_tendsto h).symm ▸ sqpCounter_feasible_zero,
    fun _ h ↦ (eq_of_tendsto_of_mapClusterPt pow2X_tendsto h).symm ▸ sqpCounter_hasMFCQ_zero,
    mapClusterPt_of_tendsto_strictMono strictMono_id pow2X_tendsto, pow2D_ne_zero,
    sqpCounter_not_diff_zero, fun k ↦ by
      rw [hmult_eq k]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)],
    hlt, fun ⟨k₀, hk₀⟩ ↦ by linarith [hlt k₀, hk₀ (k₀ + 1) (Nat.le_succ k₀)]⟩
/-- Sharp repair for `lem:bounded-lp`, `prop:large-k`, and `thm:simp-KKT` under
`HasHysteresisPenaltyUpdate`: finite stabilization, vanishing slacks, and KKT stationarity. -/
theorem erratum_hysteresisPenaltyUpdate_repair {E ιEq ιIneq : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ιEq] [Fintype ιIneq]
    {P : NonlinearProgram E ιEq ιIneq} {O D : Set E} (hobj : HasUpperC2Objective P O D)
    (hc : HasLipschitzConstraintGradients P) {S : SQPIteration P} (hb : HasBoundedSQPIterates P D S)
    (hupd : HasHysteresisPenaltyUpdate S)
    (hAccumFeas : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.IsFeasible xBar)
    (hMFCQ : ∀ xBar : E, MapClusterPt xBar atTop S.x → P.HasMFCQ xBar) :
    ∃ (M_θ : ℝ) (k₀ : ℕ) (thetaBar : ℝ), 0 < thetaBar ∧ 0 < M_θ ∧ Monotone S.theta ∧
      (∀ k, S.theta k ≤ M_θ) ∧ (∀ k ≥ k₀, S.theta k = thetaBar ∧
        multSupNorm (S.lamEq k) (S.lamIneq k) + S.gamma ≤ thetaBar ∧ S.v k = 0 ∧ S.w k = 0 ∧
        S.t k = 0) ∧ (∀ {xBar : E}, MapClusterPt xBar atTop S.x →
        ∃ (φ : ℕ → ℕ) (lamEqBar : ιEq → ℝ) (lamIneqBar : ιIneq → ℝ), StrictMono φ ∧
          Tendsto (S.x ∘ φ) atTop (𝓝 xBar) ∧ Tendsto (S.lamEq ∘ φ) atTop (𝓝 lamEqBar) ∧
          Tendsto (S.lamIneq ∘ φ) atTop (𝓝 lamIneqBar) ∧
          IsNonsmoothKKTPoint P xBar lamEqBar lamIneqBar) := by
  obtain ⟨_, _, hlam_bd⟩ := exists_multSupNorm_bound_of_hasMFCQ hobj hc hb hAccumFeas hMFCQ
  obtain ⟨M_θ, k₀, thetaBar, hθ_pos, hM_pos, hmono, hbd_θ, hθ_eq⟩ :=
    theta_stabilizes_of_hysteresisPenaltyUpdate hupd hlam_bd
  refine ⟨M_θ, k₀, thetaBar, hθ_pos, hM_pos, hmono, hbd_θ, fun k hk ↦ ?_, fun hclus ↦
    simp_KKT_of_hysteresisPenaltyUpdate hobj hc hb hupd hAccumFeas hMFCQ hclus⟩
  have hk_eq := hθ_eq k hk
  have hM_le : multSupNorm (S.lamEq k) (S.lamIneq k) + S.gamma ≤ thetaBar := by
    by_contra! hlt; have hstep := hupd k; rw [← hk_eq] at hlt; simp only [hlt, ↓reduceIte] at hstep
    rw [hθ_eq (k + 1) (hk.trans (Nat.le_succ k))] at hstep; linarith [S.gamma_pos]
  rcases S.kkt k with ⟨_, _, _, _, hpq, hr_eq, hcomp_eq, hcomp_t, _, _⟩
  have hle_eq := fun i ↦ abs_le.1 (abs_lamEq_le_multSupNorm (S.lamEq k) (S.lamIneq k) i)
  have hle_in := fun j ↦ abs_le.1 (abs_lamIneq_le_multSupNorm (S.lamEq k) (S.lamIneq k) j)
  exact ⟨hk_eq, hM_le, funext fun i ↦ (mul_eq_zero.1 (hcomp_eq i).1).resolve_left (by
      linarith [(hpq i).1, (hle_eq i).1, S.gamma_pos, hk_eq] : 0 < S.p k i).ne',
    funext fun i ↦ (mul_eq_zero.1 (hcomp_eq i).2).resolve_left (by
      linarith [(hpq i).2, (hle_eq i).2, S.gamma_pos, hk_eq] : 0 < S.q k i).ne',
    funext fun j ↦ (mul_eq_zero.1 (hcomp_t j)).resolve_left (by
      linarith [hr_eq j, (hle_in j).2, S.gamma_pos, hk_eq] : 0 < S.r k j).ne'⟩
/-! ### 4. Erratum `Algorithm_local.tex:18` (`dom ∂F*` Boundedness) -/
private lemma erratum4_base_props :
    let D : Set E2 := Metric.closedBall 0 1; let f : E2 → ℝ := 0; let F := upperC2ConvReg f D 2
    D.Nonempty ∧ Convex ℝ D ∧ IsCompact D ∧ IsProperPotential F ∧ LowerSemicontinuous F ∧
      IsStronglyConvexWith 2 F ∧ Convex ℝ {p : E2 × ℝ | F p.1 ≤ (p.2 : EReal)} := by
  intro D f F; have hD_ne : D.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hstr : IsStronglyConvexWith 2 F := by
    simpa only [sub_zero] using isStronglyConvexWith_upperC2ConvReg
      (by simpa [f] using convexOn_const (0 : ℝ) (convex_closedBall 0 1) :
        ConvexOn ℝ D fun x : E2 ↦ -f x + (0 / 2 : ℝ) * ‖x‖ ^ 2)
  exact ⟨hD_ne, convex_closedBall 0 1, isCompact_closedBall 0 1,
    isProperPotential_upperC2ConvReg f hD_ne 2, lowerSemicontinuous_upperC2ConvReg
      Metric.isClosed_closedBall continuous_zero.continuousOn, hstr,
    hstr.convex_epigraph (by norm_num)⟩
/-- Disproof of `dom ∂F*` boundedness (`Algorithm_local.tex:18`): for `D = closedBall 0 1`, `f = 0`,
`σ = 2`, `F = upperC2ConvReg f D σ` is proper, LSC, strongly convex, and Lipschitz on `D`, yet
`dom ∂F* = Set.univ` is unbounded. -/
theorem erratum_dom_subdiff_fenchelConjugate_unbounded :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := 0; let F := upperC2ConvReg f D 2
    D.Nonempty ∧ Convex ℝ D ∧ IsCompact D ∧ IsProperPotential F ∧ LowerSemicontinuous F ∧
      IsStronglyConvexWith 2 F ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | F p.1 ≤ (p.2 : EReal)} ∧
      LipschitzOnWith 2 (fun x ↦ (F x).toReal) D ∧
      {y | (TauCeti.subdifferential (innerₗ _) (TauCeti.fenchelConjugate (innerₗ _) F)
        y).Nonempty} = Set.univ ∧ ¬ Bornology.IsBounded {y | (TauCeti.subdifferential
        (innerₗ _) (TauCeti.fenchelConjugate (innerₗ _) F) y).Nonempty} := by
  intro D f F; obtain ⟨hD_ne, hD_conv, hD_comp, hprop, hlsc, hstr, hconv_epi⟩ := erratum4_base_props
  have hF_mem : ∀ {u}, u ∈ D → F u = ((‖u‖ ^ 2 : ℝ) : EReal) := fun hu ↦ by
    dsimp [F]; rw [upperC2ConvReg_of_mem hu]; simp [f]
  have hlip : LipschitzOnWith 2 (fun x ↦ (F x).toReal) D :=
    LipschitzOnWith.of_dist_le_mul fun x hx z hz ↦ by
      rw [hF_mem hx, hF_mem hz, EReal.toReal_coe, EReal.toReal_coe, Real.dist_eq,
        show ‖x‖ ^ 2 - ‖z‖ ^ 2 = (‖x‖ + ‖z‖) * (‖x‖ - ‖z‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg z))]
      have hbd := add_le_add (Metric.mem_closedBall.1 hx) (Metric.mem_closedBall.1 hz)
      rw [dist_zero_right, dist_zero_right] at hbd; simpa [dist_eq_norm] using mul_le_mul
        (hbd.trans_eq one_add_one_eq_two) (abs_norm_sub_norm_le x z) (abs_nonneg _) (by norm_num)
  have hdom : {y : E2 | (TauCeti.subdifferential (innerₗ E2)
      (TauCeti.fenchelConjugate (innerₗ E2) F) y).Nonempty} = Set.univ :=
    Set.eq_univ_iff_forall.2 fun y ↦ by
      obtain ⟨x_y, hx_y_D, hx_y_max⟩ := hD_comp.exists_isMaxOn hD_ne
        ((continuous_id.inner continuous_const).sub (continuous_norm.pow 2)).continuousOn
      have hFstar : TauCeti.fenchelConjugate (innerₗ E2) F y =
          ((⟪x_y, y⟫_ℝ - ‖x_y‖ ^ 2 : ℝ) : EReal) := le_antisymm
        (TauCeti.fenchelConjugate_le (innerₗ E2) fun x ↦ by
          by_cases hx : x ∈ D
          · rw [hF_mem hx, innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
            exact hx_y_max hx
          · dsimp [F]; rw [upperC2ConvReg_of_notMem hx, EReal.sub_top]; exact bot_le)
        (by simpa [hF_mem hx_y_D, EReal.coe_sub] using
          TauCeti.sub_le_fenchelConjugate (innerₗ E2) F x_y y)
      exact ⟨x_y, (prop_conj hprop hconv_epi hlsc x_y y).2.1.2 <| by
        change F x_y + TauCeti.fenchelConjugate (innerₗ E2) F y = _
        rw [hF_mem hx_y_D, hFstar, ← EReal.coe_add]; congr 1; ring⟩
  have hunbdd : ¬ Bornology.IsBounded (Set.univ : Set E2) := fun hbd ↦ by
    obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : E2); let w : E2 := WithLp.toLp 2 ![|R| + 1, 0]
    have hw : ‖w‖ ≤ R := by simpa [w, dist_zero_right] using hR (Set.mem_univ w)
    nlinarith [le_abs_self R, norm_nonneg w, show ‖w‖ ^ 2 = (|R| + 1) ^ 2 by
      simp [w, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]]
  exact ⟨hD_ne, hD_conv, hD_comp, hprop, hlsc, hstr, hconv_epi, hlip, hdom, by rwa [hdom]⟩
/-- Sharp repair for `Algorithm_local.tex:18`: `range ∂F* ⊆ D` is bounded, every slope
`v ∈ ∂F*(y)` has `‖v‖ ≤ 1`, and `F*` has `(1 / 2)`-Lipschitz gradient and Lipschitz constant `1`. -/
theorem erratum_dom_subdiff_fenchelConjugate_repair :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := 0; let F := upperC2ConvReg f D 2
    let Fstar := TauCeti.fenchelConjugate (innerₗ _) F; let phi := fun y ↦ (Fstar y).toReal
    (∀ y v, v ∈ TauCeti.subdifferential (innerₗ _) Fstar y ↔
      y ∈ TauCeti.subdifferential (innerₗ _) F v) ∧
      {v | (TauCeti.subdifferential (innerₗ _) F v).Nonempty} ⊆ D ∧
      {v | ∃ y, v ∈ TauCeti.subdifferential (innerₗ _) Fstar y} ⊆ D ∧
      Bornology.IsBounded {v | ∃ y, v ∈ TauCeti.subdifferential (innerₗ _) Fstar y} ∧
      (∀ y v, v ∈ TauCeti.subdifferential (innerₗ _) Fstar y → ‖v‖ ≤ 1) ∧
      (∀ y, HasGradientAt phi (gradient phi y) y) ∧
      TauCeti.HasLipschitzGrad (1 / 2 : ℝ) phi (gradient phi) ∧ LipschitzWith 1 phi := by
  intro D f F Fstar phi; obtain ⟨hD_ne, _, _, _, hlsc, hstr, _⟩ := erratum4_base_props
  simpa only [NNReal.coe_one] using prop_upperC2ConvReg_fenchelConjugate_range_bounded (R := 1)
    hD_ne (by simp only [NNReal.coe_one]; rfl) hlsc two_pos hstr
/-! ### 5. Accumulation-Point Feasibility Necessity in `lem:bounded-lp` -/
private noncomputable def infeasAccumProgram : NonlinearProgram E2 (Fin 0) (Fin 2) :=
  { obj := fun x ↦ -2 * |x 1| + (1 / 2 : ℝ) * ‖x‖ ^ 2, eqCon := Fin.elim0,
    ineqCon := fun j x ↦ if j = 0 then -Real.cos (x 1) else 16 - ‖x‖ ^ 2 }
private lemma infeasAccum_obj_eq :
    infeasAccumProgram.obj = fun z : E2 ↦ 0 * z 0 + (-2 : ℝ) * |z 1| + (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
  ext z; dsimp [infeasAccumProgram]; ring
private lemma infeasAccum_grad_ineq0 (z : E2) :
    ∇ (infeasAccumProgram.ineqCon 0) z = Real.sin (z 1) • e1 := by
  have hd : HasDerivAt (fun u : ℝ ↦ -Real.cos u) (Real.sin (z 1)) (innerSL ℝ e1 z) := by
    rw [innerSL_apply_apply, e1_inner]; exact neg_neg (Real.sin (z 1)) ▸ (Real.hasDerivAt_cos _).neg
  refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
  rw [show infeasAccumProgram.ineqCon 0 = (fun u : ℝ ↦ -Real.cos u) ∘ (innerSL ℝ e1) by
    ext w; simp [infeasAccumProgram, e1_inner]]
  exact (hd.hasFDerivAt.comp z (innerSL ℝ e1).hasFDerivAt).congr_fderiv
    (by ext w; simp [e1_inner, mul_comm])
private lemma infeasAccum_grad_ineq1 (z : E2) :
    ∇ (infeasAccumProgram.ineqCon 1) z = (-2 : ℝ) • z :=
  (hasGradientAt_iff_hasFDerivAt.2 <| ((hasFDerivAt_const (16 : ℝ) z).sub
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt).congr_fderiv (by ext w; simp)).gradient
private noncomputable def infeasAccum_lip : HasLipschitzConstraintGradients infeasAccumProgram :=
  { eqCon_c1 := fun i ↦ i.elim0, H := 2, H_nonneg := zero_le_two, eqCon_grad_lip := fun i ↦ i.elim0,
    ineqCon_c1 := forall_fin2
      (by rw [show infeasAccumProgram.ineqCon 0 = (fun u : ℝ ↦ -Real.cos u) ∘ (innerSL ℝ e1) by
            ext w; simp [infeasAccumProgram, e1_inner]]
          exact (Real.contDiff_cos.neg.comp (innerSL ℝ e1).contDiff).of_le le_top)
      (by rw [show infeasAccumProgram.ineqCon 1 = fun w : E2 ↦
              16 - ((innerSL ℝ e0 w) ^ 2 + (innerSL ℝ e1 w) ^ 2) by
            ext w; simp [infeasAccumProgram, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
              e0_inner, e1_inner]]
          exact (contDiff_const.sub (((innerSL ℝ e0).contDiff.pow 2).add
            ((innerSL ℝ e1).contDiff.pow 2))).of_le le_top),
    ineqCon_grad_lip := forall_fin2
      (fun x y ↦ by
        rw [infeasAccum_grad_ineq0, infeasAccum_grad_ineq0, ← sub_smul, norm_smul, Real.norm_eq_abs,
          norm_e1, mul_one]
        have h1 := (Real.abs_sin_sub_sin_le _ _).trans
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1)
        linarith [norm_nonneg (x - y)])
      (fun x y ↦ by
        rw [infeasAccum_grad_ineq1, infeasAccum_grad_ineq1, ← smul_sub, norm_smul]; norm_num) }
private lemma infeasAccum_viol (k : ℕ) : constraintViolation infeasAccumProgram (pow2X k) = 1 := by
  rw [constraintViolation_def]; simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add,
    Fin.sum_univ_two, Fin.isValue]; dsimp [infeasAccumProgram]
  have h1 : ‖pow2X k‖ ^ 2 ≤ 1 := by
    rw [pow2X_norm, sq_le_one_iff_abs_le_one, abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  rw [show (pow2X k) 1 = 0 from rfl, Real.cos_zero, neg_neg, max_eq_right zero_le_one,
    max_eq_left (by linarith : -(16 - ‖pow2X k‖ ^ 2) ≤ 0), add_zero]
private noncomputable def infeasAccumSQP (m : ℝ) (hm : 0 ≤ m) : SQPIteration infeasAccumProgram :=
  { x := pow2X, d := pow2D, B := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ E2,
    g := fun k ↦ WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ)), 0], theta := fun k ↦ 1 + m * k,
    v := fun _ ↦ Fin.elim0, w := fun _ ↦ Fin.elim0, lamEq := fun _ ↦ Fin.elim0,
    p := fun _ ↦ Fin.elim0, q := fun _ ↦ Fin.elim0, t := fun _ j ↦ if j = 0 then 1 else 0,
    lamIneq := fun k j ↦ if j = 0 then 1 + m * k else 0,
    r := fun k j ↦ if j = 0 then 0 else 1 + m * k, alpha := fun _ ↦ 1, eta := 1 / 2,
    tauAlpha := 1 / 2, gamma := 1, step_exp := fun _ ↦ 0, gamma_pos := one_pos,
    eta_mem := ⟨by norm_num, by norm_num⟩, tauAlpha_mem := ⟨by norm_num, by norm_num⟩,
    alpha_eq := fun _ ↦ by norm_num, lineSearch_min := fun _ _ ↦ by simp,
    x_succ := fun k ↦ by simpa using (pow2X_add_pow2D k).symm, theta_pos := fun k ↦ by positivity,
    g_mem := fun k ↦ mem_clarkeGradSubdiff_e2_absModel infeasAccum_obj_eq (by norm_num) rfl
      (by simp [pow2X]) (by norm_num),
    kkt := fun k ↦ by
      have hth : 0 ≤ 1 + m * (k : ℝ) := by positivity
      have hsum : (∑ j : Fin 2, (if j = 0 then 1 + m * (k : ℝ) else 0) •
          ∇ (infeasAccumProgram.ineqCon j) (pow2X k)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          by_cases hj : j = 0 <;> [subst hj; simp [hj]]; rw [infeasAccum_grad_ineq0]; simp [pow2X]
      refine ⟨?_, fun i ↦ i.elim0, forall_fin2 ?_ (by simp), forall_fin2 ⟨hth, ?_⟩ ⟨le_rfl, ?_⟩,
        fun i ↦ i.elim0, fun j ↦ by dsimp only; split_ifs <;> ring, fun i ↦ i.elim0,
        fun j ↦ by dsimp only; split_ifs <;> simp, fun i ↦ i.elim0,
        fun j ↦ by dsimp only; split_ifs <;> exact ⟨by positivity, by positivity⟩⟩
      · rw [Finset.univ_eq_empty, Finset.sum_empty, hsum, sub_zero, sub_zero]; ext i; fin_cases i
        · dsimp only [pow2X, pow2D]; change (2 : ℝ) ^ (-(k : ℤ)) +
            2 * -(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = 0; rw [pow2_step k]; ring
        · simp [pow2D]
      · dsimp only; rw [infeasAccum_grad_ineq0]; simp [infeasAccumProgram, pow2X]
      · dsimp only; rw [infeasAccum_grad_ineq0]; simp [infeasAccumProgram, pow2X]
      · dsimp only; rw [infeasAccum_grad_ineq1, real_inner_smul_left, PiLp.inner_apply,
          Fin.sum_univ_two]; dsimp [infeasAccumProgram]; rw [pow2X_norm_sq]; dsimp [pow2X, pow2D]
        change 0 ≤ 16 - ((2 : ℝ) ^ (-(k : ℤ))) ^ 2 +
          -2 * (-(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (2 : ℝ) ^ (-(k : ℤ)) + 0 * 0) + 0
        rw [pow2_step k]; nlinarith [sq_nonneg ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))],
    lineSearch_ok := fun k ↦ pow2_lineSearch k
      (fun n ↦ by dsimp [infeasAccumProgram]; rw [pow2X_norm_sq]; simp [pow2X])
      (by rw [infeasAccum_viol, infeasAccum_viol]) }
/-- Necessity of accumulation-point feasibility in `lem:bounded-lp` (`Algorithm2.tex:472-476`):
an SQP trajectory with nonempty feasible set and MFCQ at every accumulation point converging to an
infeasible stationary point of `c_0(x) = -cos(x_1)` has `‖λ^{k+1}‖_∞ → +∞` and `θ_k → +∞` under
both `HasPaperPenaltyUpdate` and `HasHysteresisPenaltyUpdate`. -/
theorem erratum_bounded_lp_infeasible_accum_unbounded :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 2))
      (O D : Set (EuclideanSpace ℝ (Fin 2))) (S₁ S₂ : SQPIteration P)
      (_ : HasUpperC2Objective P O D) (_ : HasLipschitzConstraintGradients P)
      (_ : HasBoundedSQPIterates P D S₁) (_ : HasBoundedSQPIterates P D S₂),
      P.feasibleSet.Nonempty ∧ ¬ DifferentiableAt ℝ P.obj 0 ∧ ¬ P.IsFeasible 0 ∧
      HasPaperPenaltyUpdate S₁ ∧ HasHysteresisPenaltyUpdate S₂ ∧
      (∀ S ∈ ({S₁, S₂} : Set (SQPIteration P)),
        MapClusterPt (0 : EuclideanSpace ℝ (Fin 2)) atTop S.x ∧
        (∀ xBar, MapClusterPt xBar atTop S.x → P.HasMFCQ xBar) ∧
        (∀ k, S.d k ≠ 0 ∧ constraintViolation P (S.x k) = 1) ∧
        Tendsto (fun k ↦ multSupNorm (S.lamEq k) (S.lamIneq k)) atTop atTop ∧
        Tendsto S.theta atTop atTop) := by
  let D : Set E2 := Metric.closedBall 0 4; let hm2 : (0 : ℝ) ≤ 2 := zero_le_two
  let hobj := hasUpperC2Objective_closedBall_absModel infeasAccumProgram 0 (-2) 1 4 (by norm_num)
    one_pos (by norm_num) infeasAccum_obj_eq
  have hfeas_sub : infeasAccumProgram.feasibleSet ⊆ D := fun x hx ↦ by
    have h1 := hx.2 1; dsimp [infeasAccumProgram] at h1
    rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg x]
  have hx_mem : ∀ k, pow2X k ∈ D := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pow2X_norm]
    exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (by norm_num)
  have hb_gen : ∀ (m : ℝ) (hm : 0 ≤ m),
      HasBoundedSQPIterates infeasAccumProgram D (infeasAccumSQP m hm) := fun m hm ↦
    mkConstBoundedSQP two_pos (fun _ ↦ rfl) hfeas_sub hx_mem fun k ↦ by
      rw [show (infeasAccumSQP m hm).x k + (infeasAccumSQP m hm).d k = pow2X (k + 1) by
        simpa [infeasAccumSQP] using pow2X_add_pow2D k]; exact hx_mem (k + 1)
  have hmult : ∀ (m : ℝ) (hm : 0 ≤ m) (k : ℕ),
      multSupNorm ((infeasAccumSQP m hm).lamEq k) ((infeasAccumSQP m hm).lamIneq k) =
        1 + m * k := fun m hm k ↦ by
    rw [multSupNorm_def, show Finset.univ.sup (fun i : Fin 0 ↦
        ‖(infeasAccumSQP m hm).lamEq k i‖₊) = 0 by simp,
      show Finset.univ.sup (fun j : Fin 2 ↦ ‖(infeasAccumSQP m hm).lamIneq k j‖₊) =
        ‖(1 + m * (k : ℝ))‖₊ by simp [infeasAccumSQP, Fin.univ_succ],
      NNReal.coe_zero, coe_nnNorm, Real.norm_eq_abs, max_eq_right (abs_nonneg _),
      abs_of_nonneg (by positivity)]
  have hmfcq0 : infeasAccumProgram.HasMFCQ 0 := by
    rw [infeasAccumProgram.hasMFCQ_iff_gradient]
    refine ⟨(Fintype.linearIndependent_iff (R := ℝ)).2 fun _ _ i ↦ i.elim0, 0, fun i ↦ i.elim0,
      fun j hj ↦ by fin_cases j <;>
        (rw [infeasAccumProgram.mem_activeSet_iff] at hj; norm_num [infeasAccumProgram] at hj)⟩
  have hfeas_ne : infeasAccumProgram.feasibleSet.Nonempty := ⟨Real.pi • e1, fun i ↦ i.elim0,
    forall_fin2 (by simp [infeasAccumProgram, e1, Real.cos_pi]) (by
      dsimp [infeasAccumProgram]; rw [norm_smul, norm_e1, mul_one,
        Real.norm_of_nonneg Real.pi_pos.le]; nlinarith [Real.pi_pos, Real.pi_lt_four])⟩
  have hupd1 : HasPaperPenaltyUpdate (infeasAccumSQP 1 zero_le_one) :=
    hasPaperPenaltyUpdate_iff.2 fun k ↦ by
      rw [hmult 1 zero_le_one k]; dsimp [infeasAccumSQP]; push_cast; rw [max_eq_right (by linarith)]
      ring
  have hupd2 : HasHysteresisPenaltyUpdate (infeasAccumSQP 2 hm2) :=
    hasHysteresisPenaltyUpdate_iff.2 fun k ↦ by
      have hlt : (infeasAccumSQP 2 hm2).theta k < multSupNorm ((infeasAccumSQP 2 hm2).lamEq k)
          ((infeasAccumSQP 2 hm2).lamIneq k) + (infeasAccumSQP 2 hm2).gamma := by
        rw [hmult 2 hm2 k]; dsimp [infeasAccumSQP]; linarith
      simp only [hlt, ↓reduceIte]; rw [hmult 2 hm2 k]; dsimp [infeasAccumSQP]; push_cast; ring
  have hbr : ∀ (m : ℝ) (hm : 0 ≤ m), 0 < m →
      MapClusterPt (0 : E2) atTop (infeasAccumSQP m hm).x ∧
      (∀ xBar, MapClusterPt xBar atTop (infeasAccumSQP m hm).x → infeasAccumProgram.HasMFCQ xBar) ∧
      (∀ k, (infeasAccumSQP m hm).d k ≠ 0 ∧
        constraintViolation infeasAccumProgram ((infeasAccumSQP m hm).x k) = 1) ∧
      Tendsto (fun k ↦ multSupNorm ((infeasAccumSQP m hm).lamEq k)
        ((infeasAccumSQP m hm).lamIneq k)) atTop atTop ∧
      Tendsto (infeasAccumSQP m hm).theta atTop atTop := fun m hm hm_pos ↦ by
    have hdiv := tendsto_atTop_add_const_left _ 1
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hm_pos)
    exact ⟨mapClusterPt_of_tendsto_strictMono strictMono_id pow2X_tendsto,
      fun xBar hc ↦ by rwa [eq_of_tendsto_of_mapClusterPt pow2X_tendsto hc],
      fun k ↦ ⟨pow2D_ne_zero k, infeasAccum_viol k⟩, by simpa only [hmult m hm] using hdiv, hdiv⟩
  refine ⟨infeasAccumProgram, Set.univ, D, infeasAccumSQP 1 zero_le_one, infeasAccumSQP 2 hm2,
    hobj, infeasAccum_lip, hb_gen 1 zero_le_one, hb_gen 2 hm2, hfeas_ne,
    not_differentiableAt_e2_absModel infeasAccum_obj_eq (by norm_num) rfl,
    fun hf ↦ by have h0 := hf.2 0; norm_num [infeasAccumProgram] at h0, hupd1, hupd2, ?_⟩
  rintro S (rfl | rfl) <;> [exact hbr 1 zero_le_one one_pos; exact hbr 2 hm2 two_pos]
/-! ### 6. Step-Size Threshold `η ≤ 1 - c_b` Necessity in `lem:step-size` / `thm:local-KL` -/
private noncomputable def stepA0 : ℝ := 1 / (6 * Real.pi ^ 2)
private noncomputable def stepRho : ℝ := 31999 / 1000
private noncomputable def stepSigma : ℝ := 63999 / 2000
private noncomputable def stepPhi (u : ℝ) : ℝ :=
  stepA0 * (Real.sin (2 * Real.pi * u) - 2 * Real.sin (Real.pi * u))
private noncomputable def stepPhiDeriv (u : ℝ) : ℝ :=
  2 * Real.pi * stepA0 * (Real.cos (2 * Real.pi * u) - Real.cos (Real.pi * u))
private noncomputable def stepLamStar : ℝ := (-32031 / 31000 : ℝ) * (3 * Real.pi / 2)
private lemma stepLamStar_abs_le : |stepLamStar| ≤ 7 := by
  unfold stepLamStar; rw [abs_of_neg (by nlinarith [Real.pi_gt_three])]; linarith [Real.pi_lt_four]
private noncomputable def stepSizeProgram : NonlinearProgram E2 (Fin 1) (Fin 2) :=
  { obj := fun x ↦ -(1024 / 31 : ℝ) * x 0 - 10 * |x 1| + (stepRho / 2) * ‖x‖ ^ 2,
    eqCon := fun _ x ↦ x 1 + stepPhi (x 0),
    ineqCon := fun j x ↦ if j = 0 then 2 + x 0 else 2 - x 0 }
private lemma stepSize_obj_eq : stepSizeProgram.obj = fun z : E2 ↦
    -(1024 / 31 : ℝ) * z 0 + (-10 : ℝ) * |z 1| + (stepRho / 2) * ‖z‖ ^ 2 := by
  ext z; dsimp [stepSizeProgram]; ring
private lemma stepSize_ineq_eq (j : Fin 2) (z : E2) :
    stepSizeProgram.ineqCon j z = ⟪if j = 0 then e0 else -e0, z⟫_ℝ + 2 := by
  by_cases hj : j = 0 <;> (simp [stepSizeProgram, hj, e0_inner]; ring)
private lemma stepSize_feas_zero : stepSizeProgram.IsFeasible 0 := ⟨fun _ ↦ by
  simp [stepSizeProgram, stepPhi], fun j ↦ by fin_cases j <;> norm_num [stepSizeProgram]⟩
private lemma stepSize_feas_e0 : stepSizeProgram.IsFeasible e0 := ⟨fun _ ↦ by
  simp [stepSizeProgram, stepPhi, e0], fun j ↦ by fin_cases j <;> norm_num [stepSizeProgram, e0]⟩
private lemma stepSize_quad_d0 : ⟪(32 / 31 : ℝ) • e0, ((32 : ℝ) • ContinuousLinearMap.id ℝ E2)
    ((32 / 31 : ℝ) • e0)⟫_ℝ = 32 * (32 / 31 : ℝ) ^ 2 := by
  rw [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, norm_e0, mul_one, Real.norm_of_nonneg (by norm_num)]
private lemma stepSize_grad_eq (z : E2) :
    ∇ (stepSizeProgram.eqCon 0) z = stepPhiDeriv (z 0) • e0 + e1 := by
  have hd : HasDerivAt stepPhi (stepPhiDeriv (z 0)) (innerSL ℝ e0 z) := by
    rw [innerSL_apply_apply, e0_inner]
    have h1 := (Real.hasDerivAt_sin _).comp (z 0) ((hasDerivAt_id _).const_mul (2 * Real.pi))
    have h2 := ((Real.hasDerivAt_sin _).comp (z 0)
      ((hasDerivAt_id _).const_mul Real.pi)).const_mul 2
    exact ((h1.sub h2).const_mul stepA0).congr_deriv (by dsimp [stepPhiDeriv]; ring)
  refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
  rw [show stepSizeProgram.eqCon 0 = fun w : E2 ↦ innerSL ℝ e1 w + stepPhi (innerSL ℝ e0 w) by
    ext w; simp [stepSizeProgram, e0_inner, e1_inner]]
  exact ((innerSL ℝ e1).hasFDerivAt.add (hd.hasFDerivAt.comp z
    (innerSL ℝ e0).hasFDerivAt)).congr_fderiv (by ext w; simp [e0_inner, e1_inner]; ring)
private lemma stepSize_eqCon_smooth : ∀ i, ContDiff ℝ ⊤ (stepSizeProgram.eqCon i) :=
  forall_fin1 <| by
    have hphi : ContDiff ℝ ⊤ stepPhi := contDiff_const.mul ((Real.contDiff_sin.comp
      (contDiff_const.mul contDiff_id)).sub (contDiff_const.mul (Real.contDiff_sin.comp
        (contDiff_const.mul contDiff_id))))
    rw [show stepSizeProgram.eqCon 0 = fun w : E2 ↦ innerSL ℝ e1 w + stepPhi (innerSL ℝ e0 w) by
      ext w; simp [stepSizeProgram, e0_inner, e1_inner]]
    exact (innerSL ℝ e1).contDiff.add (hphi.comp (innerSL ℝ e0).contDiff)
private lemma stepSize_ineqCon_smooth (j : Fin 2) : ContDiff ℝ ⊤ (stepSizeProgram.ineqCon j) := by
  rw [show stepSizeProgram.ineqCon j =
    fun w : E2 ↦ innerSL ℝ (if j = 0 then e0 else -e0) w + 2 from funext (stepSize_ineq_eq j)]
  exact (innerSL ℝ _).contDiff.add contDiff_const
private noncomputable def stepSize_lip : HasLipschitzConstraintGradients stepSizeProgram :=
  { eqCon_c1 := fun i ↦ (stepSize_eqCon_smooth i).of_le le_top, H := 1, H_nonneg := zero_le_one,
    ineqCon_c1 := fun j ↦ (stepSize_ineqCon_smooth j).of_le le_top,
    ineqCon_grad_lip := fun j x y ↦ by
      rw [e2_affine_grad _ 2 (stepSize_ineq_eq j) x, e2_affine_grad _ 2 (stepSize_ineq_eq j) y]
      simp,
    eqCon_grad_lip := forall_fin1 fun x y ↦ by
      rw [stepSize_grad_eq, stepSize_grad_eq, add_sub_add_right_eq_sub, ← sub_smul, norm_smul,
        Real.norm_eq_abs, norm_e0, mul_one, one_mul]
      have h2c : |Real.cos (2 * Real.pi * x 0) - Real.cos (2 * Real.pi * y 0)| ≤
          2 * Real.pi * |x 0 - y 0| := (Real.abs_cos_sub_cos_le _ _).trans_eq
        (by rw [← mul_sub, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)])
      have h1c : |Real.cos (Real.pi * x 0) - Real.cos (Real.pi * y 0)| ≤ Real.pi * |x 0 - y 0| :=
        (Real.abs_cos_sub_cos_le _ _).trans_eq (by rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos])
      have hpos : 0 < 2 * Real.pi * stepA0 := by dsimp [stepA0]; positivity
      have hdiff : |stepPhiDeriv (x 0) - stepPhiDeriv (y 0)| ≤
          (6 * Real.pi ^ 2 * stepA0) * |x 0 - y 0| := by
        rw [show stepPhiDeriv (x 0) - stepPhiDeriv (y 0) = 2 * Real.pi * stepA0 *
            ((Real.cos (2 * Real.pi * x 0) - Real.cos (2 * Real.pi * y 0)) -
              (Real.cos (Real.pi * x 0) - Real.cos (Real.pi * y 0))) by
          dsimp [stepPhiDeriv]; ring, abs_mul, abs_of_pos hpos]
        exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h2c h1c))
          hpos.le).trans_eq (by ring)
      rw [show 6 * Real.pi ^ 2 * stepA0 = 1 by dsimp [stepA0]; field_simp [Real.pi_ne_zero],
        one_mul] at hdiff
      exact hdiff.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0) }
private lemma stepSize_not_lineSearch_one :
    ¬ LineSearchCondAt stepSizeProgram (fun _ ↦ (32 : ℝ) • ContinuousLinearMap.id ℝ E2) (fun _ ↦ 8)
      (fun k ↦ if k = 0 then 0 else e0) (fun k ↦ if k = 0 then (32 / 31 : ℝ) • e0 else 0)
      (3999 / 4000) 0 1 := by
  rw [lineSearchCondAt_def, not_le]
  have hphi_pos : 1 / 744 < stepPhi (32 / 31) := by
    have hsin2 := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi / 31) (by positivity)
      (by linarith [Real.pi_pos])
    have hcube := Real.sin_gt_sub_cube (x := Real.pi / 31) (by positivity)
    have hp3 : (Real.pi / 31) ^ 3 < (4 / 31 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith [Real.pi_lt_four]) (by positivity) three_ne_zero
    have hsin1 : 2 / 31 < Real.sin (Real.pi / 31) := by linarith [Real.pi_gt_three]
    have ha0 : 1 / 96 < stepA0 := one_div_lt_one_div_of_lt (by positivity)
      (by nlinarith [Real.pi_gt_three, Real.pi_lt_four])
    rw [show stepPhi (32 / 31) =
        stepA0 * (Real.sin (2 * Real.pi / 31) + 2 * Real.sin (Real.pi / 31)) by
      dsimp [stepPhi]; rw [show 2 * Real.pi * (32 / 31 : ℝ) = 2 * Real.pi / 31 + 2 * Real.pi by
        ring, show Real.pi * (32 / 31 : ℝ) = Real.pi / 31 + Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_add_pi]; ring]
    nlinarith [show (0 : ℝ) < stepA0 by dsimp [stepA0]; positivity]
  have hviol1 : 1 / 744 < constraintViolation stepSizeProgram ((32 / 31 : ℝ) • e0) := by
    rw [constraintViolation_def]; simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue]
    dsimp [stepSizeProgram, e0]; simp only [mul_zero, zero_add, mul_one]
    rw [abs_of_pos (by linarith), max_eq_left (by norm_num : -(2 + (32 / 31 : ℝ)) ≤ 0),
      max_eq_left (by norm_num : -(2 - (32 / 31 : ℝ)) ≤ 0)]; linarith
  simp only [↓reduceIte, zero_add, one_smul, meritFun_def,
    (constraintViolation_eq_zero_iff _ _).2 stepSize_feas_zero, mul_zero, add_zero]
  have ho1 : stepSizeProgram.obj ((32 / 31 : ℝ) • e0) =
      -(1024 / 31 : ℝ) * (32 / 31) + (stepRho / 2) * (32 / 31) ^ 2 := by
    dsimp only [stepSizeProgram]; rw [norm_smul, norm_e0]; norm_num [e0]
  rw [stepSize_quad_d0, show stepSizeProgram.obj 0 = 0 by simp [stepSizeProgram], ho1]
  dsimp [stepRho]; linarith
private noncomputable def stepSizeSQP : SQPIteration stepSizeProgram :=
  { x := fun k ↦ if k = 0 then 0 else e0, d := fun k ↦ if k = 0 then (32 / 31 : ℝ) • e0 else 0,
    g := fun k ↦ if k = 0 then WithLp.toLp 2 ![-(1024 / 31 : ℝ), 0]
      else WithLp.toLp 2 ![-32031 / 31000, stepLamStar],
    B := fun _ ↦ (32 : ℝ) • ContinuousLinearMap.id ℝ E2, theta := fun _ ↦ 8,
    v := fun _ _ ↦ 0, w := fun _ _ ↦ 0, t := fun _ _ ↦ 0, lamIneq := fun _ _ ↦ 0,
    lamEq := fun k _ ↦ if k = 0 then 0 else stepLamStar, r := fun _ _ ↦ 8,
    p := fun k _ ↦ 8 + if k = 0 then 0 else stepLamStar,
    q := fun k _ ↦ 8 - if k = 0 then 0 else stepLamStar,
    alpha := fun k ↦ if k = 0 then 31 / 32 else 1, eta := 3999 / 4000, tauAlpha := 31 / 32,
    gamma := 1, step_exp := fun k ↦ if k = 0 then 1 else 0, gamma_pos := one_pos,
    eta_mem := ⟨by norm_num, by norm_num⟩, tauAlpha_mem := ⟨by norm_num, by norm_num⟩,
    theta_pos := fun _ ↦ by norm_num, alpha_eq := fun k ↦ by by_cases hk : k = 0 <;> simp [hk],
    g_mem := fun k ↦ by
      by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte]
      · exact mem_clarkeGradSubdiff_e2_absModel stepSize_obj_eq (by norm_num) rfl (by norm_num)
          (by norm_num)
      · exact mem_clarkeGradSubdiff_e2_absModel stepSize_obj_eq (by norm_num) rfl
          (by norm_num [e0, stepRho]) (stepLamStar_abs_le.trans (by norm_num)),
    kkt := fun k ↦ by
      have hl_bd := abs_le.1 stepLamStar_abs_le
      refine ⟨?_, forall_fin1 ?_, fun _ ↦ by simp, fun j ↦ ⟨le_rfl, ?_⟩,
        fun _ ↦ ⟨by ring, by ring⟩, fun _ ↦ by ring, fun _ ↦ by simp, fun _ ↦ by simp,
        fun _ ↦ ⟨le_rfl, le_rfl, by split_ifs <;> linarith, by split_ifs <;> linarith⟩,
        fun _ ↦ ⟨le_rfl, by norm_num⟩⟩
      · rw [Fin.sum_univ_one, Fin.sum_univ_two]; simp only [zero_smul, add_zero, sub_zero]
        by_cases hk : k = 0
        · simp only [hk, ↓reduceIte, zero_smul, sub_zero]; ext i; fin_cases i <;> norm_num [e0]
        · simp only [hk, ↓reduceIte, map_zero, add_zero]; rw [stepSize_grad_eq]; ext i; fin_cases i
          · dsimp [e0, e1, stepPhiDeriv, stepA0, stepLamStar]
            simp only [mul_one, Real.cos_two_pi, Real.cos_pi]; field_simp [Real.pi_ne_zero]; ring
          · simp [e0, e1]
      · by_cases hk : k = 0
        · simp only [hk, ↓reduceIte, sub_zero, add_zero]; rw [stepSize_grad_eq]
          simp [stepSizeProgram, stepPhi, stepPhiDeriv, inner_smul_right, e1_inner, e0]
        · simp [hk, stepSizeProgram, stepPhi, e0]
      · rw [e2_affine_grad _ 2 (stepSize_ineq_eq j)]; by_cases hk : k = 0
        · by_cases hj : j = 0 <;>
            (simp [hk, hj, stepSizeProgram, inner_smul_right, norm_e0]; norm_num)
        · by_cases hj : j = 0 <;> (simp [hk, hj, stepSizeProgram]; norm_num [e0]),
    lineSearch_ok := fun k ↦ by
      by_cases hk : k = 0
      · subst hk; rw [lineSearchCondAt_def]; simp only [↓reduceIte, zero_add, smul_smul]
        rw [show (31 / 32 : ℝ) * (32 / 31) = 1 by norm_num, one_smul]
        simp only [meritFun_def, (constraintViolation_eq_zero_iff _ _).2 stepSize_feas_zero,
          (constraintViolation_eq_zero_iff _ _).2 stepSize_feas_e0, mul_zero, add_zero]
        rw [stepSize_quad_d0, show stepSizeProgram.obj 0 = 0 by simp [stepSizeProgram],
          show stepSizeProgram.obj e0 = -(1024 / 31 : ℝ) + stepRho / 2 by
            dsimp only [stepSizeProgram]; rw [norm_e0]; simp [e0]]; norm_num [stepRho]
      · rw [lineSearchCondAt_def]; simp [hk],
    lineSearch_min := fun k m hm ↦ by
      by_cases hk : k = 0 <;> [subst hk; simp [hk] at hm]
      simp only [↓reduceIte, Nat.lt_one_iff] at hm; subst hm; exact stepSize_not_lineSearch_one,
    x_succ := fun k ↦ by
      by_cases hk : k = 0 <;> [subst hk; simp [hk]]
      simp only [one_ne_zero, ↓reduceIte, zero_add, smul_smul]; norm_num }
/-- Necessity of `S.eta ≤ 1 - hBkC.c_b` for unit-step acceptance in `lem:step-size`,
`lem:lag-decrease`, and `thm:local-KL` (`Algorithm_local.tex:684-761`): `S.eta = 3999 / 4000 ∈
(1 - hBkC.c_b, 1)` rejects `α = 1` (`S.alpha k < 1`) at a zero-slack KKT step under `AsspKL` and
`AsspBkC` (`c_b = 3 / 4`). -/
theorem erratum_step_size_large_eta_rejects_unit_step :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 2))
      (O D : Set (EuclideanSpace ℝ (Fin 2))) (S : SQPIteration P) (hobj : HasUpperC2Objective P O D)
      (hc : HasLipschitzConstraintGradients P) (hb : HasBoundedSQPIterates P D S),
      HasPaperPenaltyUpdate S ∧ HasHysteresisPenaltyUpdate S ∧
      (∀ xBar, MapClusterPt xBar atTop S.x → P.IsFeasible xBar ∧ P.HasMFCQ xBar) ∧
      ¬ DifferentiableAt ℝ P.obj 0 ∧ ¬ DifferentiableAt ℝ P.obj (S.x 1) ∧
      ∃ (σ l thetaBar : ℝ) (_ : AsspKL P D σ l) (hBkC : AsspBkC P D S hc hb thetaBar) (k : ℕ),
        k ≥ hBkC.k_stabilize ∧ 2 * hb.b ≥ l + σ ∧ l / hBkC.c_b > hb.b ∧ hb.b ≥ σ ∧
        σ > hobj.rho ∧ hBkC.c_b = 3 / 4 ∧ 1 - hBkC.c_b < S.eta ∧ S.v k = 0 ∧ S.w k = 0 ∧
        S.t k = 0 ∧ S.d k ≠ 0 ∧ ¬ LineSearchCondAt P S.B S.theta S.x S.d S.eta k 1 ∧
        S.alpha k < 1 := by
  let D : Set E2 := Metric.closedBall 0 4
  let hobj := hasUpperC2Objective_closedBall_absModel stepSizeProgram (-(1024 / 31)) (-10) stepRho
    4 (by norm_num) (by norm_num [stepRho]) (by norm_num) stepSize_obj_eq
  let hb : HasBoundedSQPIterates stepSizeProgram D stepSizeSQP :=
    mkConstBoundedSQP (by norm_num) (fun _ ↦ rfl) (fun x hx ↦ by
      have hi0 := hx.2 0; have hi1 := hx.2 1; have he0 := hx.1 0
      dsimp [stepSizeProgram] at hi0 hi1 he0
      have hphi_bd : |stepPhi (x 0)| ≤ 1 := by
        dsimp [stepPhi]; rw [abs_mul, abs_of_pos (by dsimp [stepA0]; positivity)]
        have h2' : |(2 : ℝ) * Real.sin (Real.pi * x 0)| ≤ 2 := by
          rw [abs_mul, abs_of_pos two_pos]; linarith [Real.abs_sin_le_one (Real.pi * x 0)]
        have hs : |Real.sin (2 * Real.pi * x 0) - 2 * Real.sin (Real.pi * x 0)| ≤ 3 :=
          (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (2 * Real.pi * x 0), h2'])
        have ha : stepA0 * 3 ≤ 1 := by
          dsimp [stepA0]; exact (one_div_mul_eq_div (6 * Real.pi ^ 2) 3).trans_le
            ((div_le_one (by positivity)).2 (by nlinarith [Real.pi_gt_three]))
        exact (mul_le_mul_of_nonneg_left hs (by dsimp [stepA0]; positivity)).trans ha
      have hphi_sq := (sq_le_one_iff_abs_le_one _).2 hphi_bd
      have hx1 : x 1 = -stepPhi (x 0) := by linarith
      exact e2_mem_closedBall (by norm_num) (by rw [hx1]; nlinarith [mul_nonneg hi0 hi1]))
      (fun k ↦ by dsimp [stepSizeSQP]; split_ifs <;>
        [exact Metric.mem_closedBall_self (by norm_num);
         (rw [Metric.mem_closedBall, dist_zero_right, norm_e0]; norm_num)])
      (fun k ↦ by dsimp [stepSizeSQP]; split_ifs <;>
        [(rw [zero_add, Metric.mem_closedBall, dist_zero_right, norm_smul, norm_e0]; norm_num);
         (rw [add_zero, Metric.mem_closedBall, dist_zero_right, norm_e0]; norm_num)])
  have hKL_pot : IsSubdiffKLFun (upperC2Potential stepSizeProgram D stepSigma 32) :=
    (thm_upperC2andKL_closedBall_absModel stepSizeProgram (by norm_num) (by norm_num) hobj
      stepSize_obj_eq (forall_fin1 fun x _ ↦
        (analyticOnNhd_e2_coord 1 x (Set.mem_univ x)).add (analyticAt_const.mul
          (((Real.analyticOnNhd_sin _ (Set.mem_univ _)).comp (analyticAt_const.mul
            (analyticOnNhd_e2_coord 0 x (Set.mem_univ x)))).sub (analyticAt_const.mul
              ((Real.analyticOnNhd_sin _ (Set.mem_univ _)).comp (analyticAt_const.mul
                (analyticOnNhd_e2_coord 0 x (Set.mem_univ x))))))))
      (forall_fin2 (fun x _ ↦ analyticAt_const.add (analyticOnNhd_e2_coord 0 x (Set.mem_univ x)))
        (fun x _ ↦ analyticAt_const.sub (analyticOnNhd_e2_coord 0 x (Set.mem_univ x))))
      (by dsimp only [hobj]; rw [hasUpperC2Objective_closedBall_absModel_rho]
          norm_num [stepSigma, stepRho])
      32).2.2.2.2
  let hKL : AsspKL stepSizeProgram D stepSigma 32 :=
    { potential_KL := hKL_pot, eqCon_c2 := fun i ↦ (stepSize_eqCon_smooth i).of_le le_top,
      ineqCon_c2 := fun j ↦ (stepSize_ineqCon_smooth j).of_le le_top }
  let hBkC : AsspBkC stepSizeProgram D stepSizeSQP stepSize_lip hb 8 :=
    { c_b := 3 / 4, c_b_mem := ⟨by norm_num, by norm_num⟩, k_stabilize := 0,
      theta_eq := fun _ _ ↦ rfl,
      c_b_bound := by dsimp [stepSize_lip, hb, mkConstBoundedSQP]; norm_num }
  have hmult_le : ∀ k, multSupNorm (stepSizeSQP.lamEq k) (stepSizeSQP.lamIneq k) ≤ 7 := fun k ↦ by
    dsimp [stepSizeSQP]; rw [multSupNorm_fin1_eq_abs]; split_ifs <;>
      [norm_num; exact stepLamStar_abs_le]
  have hx_lim : Tendsto stepSizeSQP.x atTop (𝓝 e0) := tendsto_const_nhds.congr'
    (Filter.eventually_atTop.2 ⟨1, fun k hk ↦ by simp [stepSizeSQP, Nat.ne_of_gt hk]⟩)
  have hmfcq_e0 : stepSizeProgram.HasMFCQ e0 := by
    rw [stepSizeProgram.hasMFCQ_iff_gradient]
    refine ⟨(Fintype.linearIndependent_iff (R := ℝ)).2 (fun c hc ↦ forall_fin1 ?_), 0,
      fun _ ↦ by simp, forall_fin2 ?_ ?_⟩
    · simpa [e0, e1] using congrArg (fun v : E2 ↦ v 1) (by simpa [stepSize_grad_eq] using hc :
        c 0 • (stepPhiDeriv (e0 0) • e0 + e1) = 0)
    · intro hj; rw [stepSizeProgram.mem_activeSet_iff] at hj; norm_num [stepSizeProgram, e0] at hj
    · intro hj; rw [stepSizeProgram.mem_activeSet_iff] at hj; norm_num [stepSizeProgram, e0] at hj
  refine ⟨stepSizeProgram, Set.univ, D, stepSizeSQP, hobj, stepSize_lip, hb,
    hasPaperPenaltyUpdate_iff.2 fun k ↦ (max_eq_left (by linarith [hmult_le k] :
      multSupNorm (stepSizeSQP.lamEq k) (stepSizeSQP.lamIneq k) + 1 ≤ 8)).symm,
    hasHysteresisPenaltyUpdate_iff.2 fun k ↦ by
      have h : ¬ stepSizeSQP.theta k <
          multSupNorm (stepSizeSQP.lamEq k) (stepSizeSQP.lamIneq k) + stepSizeSQP.gamma := by
        change ¬ 8 < _ + 1; linarith [hmult_le k]
      simp only [h, ↓reduceIte]; rfl,
    fun _ hc ↦ (eq_of_tendsto_of_mapClusterPt hx_lim hc).symm ▸ ⟨stepSize_feas_e0, hmfcq_e0⟩,
    not_differentiableAt_e2_absModel stepSize_obj_eq (by norm_num) rfl,
    not_differentiableAt_e2_absModel stepSize_obj_eq (by norm_num) (x := stepSizeSQP.x 1) rfl,
    stepSigma, 32, 8, hKL, hBkC, 0, le_rfl,
    by dsimp [hb, mkConstBoundedSQP, stepSigma]; norm_num,
    by dsimp [hBkC, hb, mkConstBoundedSQP]; norm_num,
    by dsimp [hb, mkConstBoundedSQP, stepSigma]; norm_num,
    by dsimp only [hobj]; rw [hasUpperC2Objective_closedBall_absModel_rho]
       norm_num [stepSigma, stepRho],
    rfl,
    by dsimp [hBkC, stepSizeSQP]; norm_num, rfl, rfl, rfl,
    fun h ↦ by simpa [stepSizeSQP, e0] using congrArg (fun v : E2 ↦ v 0) h,
    stepSize_not_lineSearch_one, by dsimp [stepSizeSQP]; norm_num⟩
end
end Papers.arxiv_2310_19286
