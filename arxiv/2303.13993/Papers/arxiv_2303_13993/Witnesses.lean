module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Girish Nair, Iman Shames,
   "Nonlinear Dual control based on Fast Moving Horizon estimation and Model Predictive Control
   with an observability constraint", arXiv:2303.13993 (v1), https://arxiv.org/abs/2303.13993,
   DOI: https://doi.org/10.1109/CDC45484.2021.9683222. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13993.ActiveSlam

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Joint Non-Vacuity Witnesses (`arXiv:2303.13993v1`)

Concrete `EuclideanSpace ℝ (Fin 2)` joint non-vacuity witnesses for Flayac, Nair, and Shames
(`arXiv:2303.13993v1`) proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. Concrete 2D linear contraction system `witnessDyn` (`nx = nu = np = ny = 2`, $L = 2$) with
   zero penalty `witnessPenalty`, deterministic quadratic-projection optimizer `witnessPsi`, and
   exact Observability Gramian $\mathcal{O} = 2 L I_2$ (`witness_gramian_eq`).
2. Public assumption witnesses for nominal ISS feedback (`witness_nomAssump`), homogeneous gain
   (`witness_homAssump`), fast MHPE optimizer contraction for every $\nu$
   (`witness_fastOptimizerAssump`), MPC admissibility (`witness_mpcAssump`), and initial
   observability (`witness_initObsAssump`), combined in `exists_outputFeedback_iss_witness`.
3. Complete closed-loop trajectory instantiation of `outputFeedback_iss_and_limsup_error` with
   strictly positive bounded noise `0 < ν` (`exists_outputFeedback_iss_full_trajectory_witness`),
   together with direct closed-loop instantiation of `cor_ISS_aug_sys`
   (`exists_cor_ISS_aug_sys_witness`).
4. Concrete 2D bearing-only Active SLAM witness (`exists_activeSlam_bearing_gramian_witness`)
   exhibiting a globally $C^3$ regularized bearing sensor agreeing locally with
   `bearingMeasurement` along two non-collinear planar integrator steps, with strictly positive
   definite Observability Gramian (`Matrix.PosDef`).

Case-1 counterexamples live in `Papers/arxiv_2303_13993/Counterexamples.lean`.

## Main declarations

* `Papers.arxiv_2303_13993.witnessDyn`, `Papers.arxiv_2303_13993.witnessPenalty`,
  `Papers.arxiv_2303_13993.witnessPsi`: concrete 2D witness dynamics, penalty, and optimizer.
* `Papers.arxiv_2303_13993.witness_gramian_eq`,
  `Papers.arxiv_2303_13993.witness_nomAssump`,
  `Papers.arxiv_2303_13993.witness_homAssump`,
  `Papers.arxiv_2303_13993.witness_fastOptimizerAssump`,
  `Papers.arxiv_2303_13993.witness_mpcAssump`,
  `Papers.arxiv_2303_13993.witness_initObsAssump`: closed-form Gramian and public assumption
  witnesses.
* `Papers.arxiv_2303_13993.exists_outputFeedback_iss_witness`,
  `Papers.arxiv_2303_13993.exists_outputFeedback_iss_full_trajectory_witness`,
  `Papers.arxiv_2303_13993.exists_cor_ISS_aug_sys_witness`: joint hypothesis satisfaction,
  complete closed-loop trajectory, and Corollary 6.2 (`cor:ISS_aug_sys`) witnesses for
  Theorem 6.1 (`th:ISS_aug_sys`) and Corollary 6.2 (`cor:ISS_aug_sys`).
* `Papers.arxiv_2303_13993.exists_activeSlam_bearing_gramian_witness`: Section 7
  (`section:application`) bearing-only Active SLAM `ParamDynamics` witness with positive definite
  two-step Observability Gramian.
-/

@[expose] public section

namespace Papers.arxiv_2303_13993

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. Joint Non-Vacuity Witnesses (`Fin 2`) -/

section JointNonVacuityWitness

/-- Concrete 2D linear contraction system $x_{t+1} = \frac{1}{2} x_t + u_t$, $y_t = x_t + p + v_t$
with $\mathcal{U} = \widebar{B}(0, 1)$, $\mathcal{P} = \mathbb{R}^2$, and $\bar{p} = 0$. -/
noncomputable def witnessDyn : ParamDynamics 2 2 2 2 where
  f x u _p := (1 / 2 : ℝ) • x + u
  h x p := x + p
  ctrlSet := Metric.closedBall 0 1
  paramSet := Set.univ
  trueParam := 0
  trueParam_mem := trivial
  f_zero := by simp
  f_contDiff := ((contDiff_id.const_smul (1 / 2 : ℝ)).comp contDiff_fst).add
    (contDiff_fst.comp contDiff_snd)
  h_contDiff := contDiff_fst.add contDiff_snd
  ctrlSet_compact := isCompact_closedBall _ _
  paramSet_closed := isClosed_univ
  paramSet_convex := convex_univ

/-- Zero penalty function on `witnessDyn.paramSet`. -/
def witnessPenalty : PenaltyFunction 2 witnessDyn.paramSet where
  toFun _ := 0
  nonneg _ := le_rfl
  contDiff := contDiff_const
  convexOn := convexOn_const 0 convex_univ
  eq_zero_on_paramSet _ _ := rfl

/-- Rollout states of `witnessDyn` are independent of the parameter argument `q`. -/
theorem witness_horizonState_indep {L : ℕ} (xInit : EuclideanSpace ℝ (Fin 2))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2)) (k : Fin L) :
    horizonState witnessDyn xInit uSeq q k = horizonState witnessDyn xInit uSeq 0 k := by
  rcases k with ⟨k, hk⟩
  have hnat : ∀ m : ℕ, (hm : m < L) →
      horizonState witnessDyn xInit uSeq q ⟨m, hm⟩ =
        horizonState witnessDyn xInit uSeq 0 ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [horizonState_succ witnessDyn xInit uSeq q hm,
        horizonState_succ witnessDyn xInit uSeq 0 hm, ih (Nat.lt_of_succ_lt hm)]
      rfl
  exact hnat k hk

/-- Closed-form $L$-step Observability Gramian of `witnessDyn`:
$\mathcal{O}(p, x_{\mathrm{init}}, u_{\mathrm{seq}}) = (2 L) I_2$. -/
theorem witness_gramian_eq {L : ℕ} (xInit : EuclideanSpace ℝ (Fin 2))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    observabilityGramian witnessDyn xInit uSeq p =
      ((2 * L : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hjac : ∀ k : Fin L,
      predOutputJacobian witnessDyn xInit uSeq p k = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro k
    have hfun_eq : (fun q : EuclideanSpace ℝ (Fin 2) ↦
        horizonPredOutput witnessDyn xInit uSeq q k) =
        fun q ↦ q + horizonState witnessDyn xInit uSeq 0 k := by
      funext q
      rw [horizonPredOutput_def, witness_horizonState_indep xInit uSeq q k]
      exact add_comm _ _
    ext i j
    simp only [predOutputJacobian_def, hfun_eq, fderiv_add_const, fderiv_fun_id,
      LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, ContinuousLinearMap.id_apply,
      EuclideanSpace.basisFun_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [observabilityGramian_eq_two_smul_sum]
  ext i j
  simp only [Matrix.smul_apply, hjac, Matrix.transpose_one, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul,
    Matrix.natCast_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- Quadratic gain `r ↦ r ^ 2` belongs to class $\mathcal{K}_\infty$. -/
theorem witness_isClassKInf_sq : ODE.IsClassKInf (fun r : ℝ ↦ r ^ 2) :=
  ODE.isClassKInf_pow two_ne_zero

/-- Nominal ISS state feedback witness for `witnessDyn` using `κ := 0` and
$V(x) = \Vert x \Vert^2$. -/
theorem witness_nomAssump :
    NominalISSFeedbackAssump witnessDyn (fun _ _ ↦ 0) 0 (fun x ↦ ‖x‖ ^ 2)
      (fun r ↦ r ^ 2) (fun r ↦ r ^ 2) (fun r ↦ (1 / 2 : ℝ) * r ^ 2) (fun r ↦ 2 * r ^ 2) := by
  refine ⟨fun _ _ ↦ (Metric.mem_closedBall_self zero_le_one :
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 1),
    LipschitzWith.const 0, rfl, witness_isClassKInf_sq, witness_isClassKInf_sq,
    witness_isClassKInf_sq.const_mul (by norm_num),
    (witness_isClassKInf_sq.const_mul two_pos).isClassK,
    fun x ↦ ⟨le_rfl, le_rfl⟩, fun x d ↦ ?_⟩
  dsimp only [witnessDyn]
  rw [zero_add]
  have htri : ‖(1 / 2 : ℝ) • x + d‖ ≤ (1 / 2 : ℝ) * ‖x‖ + ‖d‖ := by
    simpa [norm_smul] using norm_add_le ((1 / 2 : ℝ) • x) d
  have hsq_le : ‖(1 / 2 : ℝ) • x + d‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖ + ‖d‖) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
      exact htri)
  nlinarith [sq_nonneg ((1 / 2 : ℝ) * ‖x‖ - ‖d‖)]

/-- Homogeneous gain witness `r ↦ 2 * r ^ 2` of degree `s = 2`. -/
theorem witness_homAssump : IsHomogeneousClassKInf (fun r : ℝ ↦ 2 * r ^ 2) 2 := by
  refine ⟨two_pos, witness_isClassKInf_sq.const_mul two_pos, fun {lam r} _ _ ↦ ?_⟩
  simp only [Real.rpow_two]
  ring

/-- Closed-form expression for the 2-step noisy MHPE cost `cumulativeError` on `witnessDyn`. -/
theorem witness_cumulativeError_eq (xInit : EuclideanSpace ℝ (Fin 2))
    (uSeq : Fin 2 → EuclideanSpace ℝ (Fin 2)) (vSeq : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    cumulativeError witnessDyn witnessPenalty xInit uSeq vSeq p =
      (vSeq 0 0 - p 0) ^ 2 + (vSeq 0 1 - p 1) ^ 2 +
        ((vSeq 1 0 - p 0) ^ 2 + (vSeq 1 1 - p 1) ^ 2) := by
  have h0 := witness_horizonState_indep xInit uSeq p 0
  have h1 := witness_horizonState_indep xInit uSeq p 1
  have ht0 := witness_horizonState_indep xInit uSeq witnessDyn.trueParam 0
  have ht1 := witness_horizonState_indep xInit uSeq witnessDyn.trueParam 1
  simp only [cumulativeError_def, horizonPredOutput_def, Fin.sum_univ_two]
  rw [h0, h1, ht0, ht1]
  dsimp only [witnessDyn, witnessPenalty]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    PiLp.add_apply, PiLp.sub_apply, add_zero]
  ring

/-- Uniqueness of constrained minimizers of `cumulativeError` on `closedBall 0 r`
for `witnessDyn`. -/
theorem witness_unique_min {xInit : EuclideanSpace ℝ (Fin 2)}
    {uSeq : Fin 2 → EuclideanSpace ℝ (Fin 2)} {vSeq : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Metric.closedBall 0 r) (hq : q ∈ Metric.closedBall 0 r)
    (hpmin : IsMinOn (cumulativeError witnessDyn witnessPenalty xInit uSeq vSeq)
      (Metric.closedBall 0 r) p)
    (hqmin : IsMinOn (cumulativeError witnessDyn witnessPenalty xInit uSeq vSeq)
      (Metric.closedBall 0 r) q) :
    q = p := by
  have heq : cumulativeError witnessDyn witnessPenalty xInit uSeq vSeq q =
      cumulativeError witnessDyn witnessPenalty xInit uSeq vSeq p :=
    le_antisymm (hqmin hp) (hpmin hq)
  let mid : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (q + p)
  have hmid_mem : mid ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
    have hconv := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) hq hp
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [mid, smul_add] using hconv
  have hmid_ge : cumulativeError witnessDyn witnessPenalty xInit uSeq vSeq p ≤
      cumulativeError witnessDyn witnessPenalty xInit uSeq vSeq mid := hpmin hmid_mem
  rw [witness_cumulativeError_eq, witness_cumulativeError_eq] at heq hmid_ge
  have hm0 : mid 0 = (q 0 + p 0) / 2 := by
    simp only [mid, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hm1 : mid 1 = (q 1 + p 1) / 2 := by
    simp only [mid, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  rw [hm0, hm1] at hmid_ge
  have hsq_nonpos : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 ≤ 0 := by linarith
  have h0 : q 0 = p 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
  have h1 : q 1 = p 1 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
  ext i
  fin_cases i <;> simp [h0, h1]

/-- Deterministic fast MHPE update contracting by `1 / 4` toward the 2-step average
`p^* = (1 / 2) • (vSeq 0 + vSeq 1)` of the disturbance window. -/
noncomputable def witnessPsi :
    ℕ → EuclideanSpace ℝ (Fin 2) → (Fin 2 → EuclideanSpace ℝ (Fin 2)) →
      (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) :=
  fun _ _ _ vSeq p ↦
    let pstar : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (vSeq 0 + vSeq 1)
    pstar + (1 / 4 : ℝ) • (p - pstar)

/-- Fast MHPE optimizer assumption (`rbar = 1`, `γ = 1 / 4`) for `witnessDyn` and `witnessPsi`
uniformly over every disturbance radius `ν : ℝ`. -/
theorem witness_fastOptimizerAssump (ν : ℝ) :
    FastOptimizerAssump witnessDyn witnessPenalty 2 witnessPsi 1 (1 / 4) ν := by
  refine ⟨zero_lt_one, by norm_num, fun _ _ xInit uSeq vSeq pstar hv _ hmin p _ ↦ ?_⟩
  have hv0 : ‖vSeq 0‖ ≤ ν := (norm_le_pi_norm vSeq 0).trans hv
  have hv1 : ‖vSeq 1‖ ≤ ν := (norm_le_pi_norm vSeq 1).trans hv
  let qStar : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (vSeq 0 + vSeq 1)
  have hqStar_norm : ‖qStar‖ ≤ ν := by
    have h1 : ‖qStar‖ = (1 / 2 : ℝ) * ‖vSeq 0 + vSeq 1‖ := by
      dsimp only [qStar]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h2 : ‖vSeq 0 + vSeq 1‖ ≤ ‖vSeq 0‖ + ‖vSeq 1‖ := norm_add_le _ _
    linarith
  have hqStar_mem : qStar ∈ Metric.closedBall witnessDyn.trueParam ν := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa [witnessDyn] using hqStar_norm
  have hmin_le : cumulativeError witnessDyn witnessPenalty xInit uSeq vSeq pstar ≤
      cumulativeError witnessDyn witnessPenalty xInit uSeq vSeq qStar := hmin hqStar_mem
  rw [witness_cumulativeError_eq, witness_cumulativeError_eq] at hmin_le
  have hq0 : qStar 0 = (vSeq 0 0 + vSeq 1 0) / 2 := by
    simp only [qStar, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hq1 : qStar 1 = (vSeq 0 1 + vSeq 1 1) / 2 := by
    simp only [qStar, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hdiff :
      (vSeq 0 0 - pstar 0) ^ 2 + (vSeq 0 1 - pstar 1) ^ 2 +
        ((vSeq 1 0 - pstar 0) ^ 2 + (vSeq 1 1 - pstar 1) ^ 2) -
      ((vSeq 0 0 - qStar 0) ^ 2 + (vSeq 0 1 - qStar 1) ^ 2 +
        ((vSeq 1 0 - qStar 0) ^ 2 + (vSeq 1 1 - qStar 1) ^ 2)) =
      2 * ((pstar 0 - qStar 0) ^ 2 + (pstar 1 - qStar 1) ^ 2) := by
    rw [hq0, hq1]; ring
  have hsq_nonpos : (pstar 0 - qStar 0) ^ 2 + (pstar 1 - qStar 1) ^ 2 ≤ 0 := by linarith
  have hp0 : pstar 0 = qStar 0 := by
    nlinarith [sq_nonneg (pstar 0 - qStar 0), sq_nonneg (pstar 1 - qStar 1)]
  have hp1 : pstar 1 = qStar 1 := by
    nlinarith [sq_nonneg (pstar 0 - qStar 0), sq_nonneg (pstar 1 - qStar 1)]
  have hp_eq : qStar = pstar := by
    ext i
    fin_cases i <;> simp [hp0, hp1]
  dsimp only [witnessPsi]
  change ‖qStar + (1 / 4 : ℝ) • (p - qStar) - pstar‖ ≤ (1 / 4 : ℝ) * ‖p - pstar‖
  rw [hp_eq]
  have hsub : pstar + (1 / 4 : ℝ) • (p - pstar) - pstar = (1 / 4 : ℝ) • (p - pstar) := by abel
  rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- MPC admissibility assumption witness for `witnessDyn` at horizon `L' = 0` (`L = 2`). -/
theorem witness_mpcAssump :
    MPCAdmissibilityAssump witnessDyn (fun _ _ ↦ 0) (fun r ↦ (1 / 2 : ℝ) * r ^ 2)
      (fun r ↦ 2 * r ^ 2) (witness_isClassKInf_sq.const_mul two_pos) 0 := by
  intro M _
  refine ⟨2, 1 / 2, two_pos, by norm_num, by norm_num,
    fun xPastInit _ uPast _ xCurr _ pHat _ ↦ ⟨2, 0, ?_, ?_, ?_, le_rfl⟩⟩
  · simp [witnessDyn]
  · simp only [norm_zero]
    exact (Dynamics.isClassKInf_invClassKInf
      (witness_isClassKInf_sq.const_mul two_pos)).isClassK.nonneg
      (mul_nonneg (by norm_num) ((witness_isClassKInf_sq.const_mul (by norm_num)).isClassK.nonneg
        (mul_nonneg (by norm_num) (norm_nonneg xCurr))))
  · simp only [add_zero]
    rw [← observabilityGramian_eq_past_add_step witnessDyn xPastInit uPast 0 0 pHat,
      witness_gramian_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp only [dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.mulVec, star_trivial, smul_eq_mul]
      norm_num
      nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]

/-- Initial 2-step observability assumption witness for `witnessDyn` with `M0 = 1`, `δbar0 = 2`. -/
theorem witness_initObsAssump : InitialObservabilityAssump witnessDyn 2 1 2 := by
  refine ⟨zero_lt_one, two_pos, fun xInit _ ↦ ?_⟩
  refine ⟨fun _ ↦ 0, fun _ ↦ (Metric.mem_closedBall_self zero_le_one :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 1), ?_⟩
  rw [witness_gramian_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp only [dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.mulVec, star_trivial, smul_eq_mul, Nat.cast_ofNat]
    norm_num
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]

/-- **Joint non-vacuity witness for Theorem 6.1 (`th:ISS_aug_sys`) and Corollary 6.2
(`cor:ISS_aug_sys`)** on `EuclideanSpace ℝ (Fin 2)`: exhibits a concrete controllable/observable
2D system (`witnessDyn`, $L = 2$) with quadratic ISS Lyapunov function $V(x) = \Vert x \Vert^2$,
$2$-homogeneous gain $\sigma(r) = 2 r^2$, fast MHE contraction rate $\gamma = 1/4 < 1/2$, and
noise bound $\nu = 1/8 > 0$ satisfying every hypothesis of `outputFeedback_iss_and_limsup_error`. -/
theorem exists_outputFeedback_iss_witness :
    ∃ (dyn : ParamDynamics 2 2 2 2) (θ : PenaltyFunction 2 dyn.paramSet)
      (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Lκ : NNReal) (V : EuclideanSpace ℝ (Fin 2) → ℝ) (αLow αHigh α σ : ℝ → ℝ)
      (s : ℝ)
      (ψ : ℕ → EuclideanSpace ℝ (Fin 2) → (Fin 2 → EuclideanSpace ℝ (Fin 2)) →
        (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2))
      (rbar γ ν M0 δbar0 : ℝ) (hσ : ODE.IsClassKInf σ),
      NominalISSFeedbackAssump dyn κ Lκ V αLow αHigh α σ ∧
      IsHomogeneousClassKInf σ s ∧
      FastOptimizerAssump dyn θ 2 ψ rbar γ ν ∧
      γ < 1 / 2 ∧
      MPCAdmissibilityAssump dyn κ α σ hσ 0 ∧
      InitialObservabilityAssump dyn 2 M0 δbar0 ∧
      0 < ν :=
  ⟨witnessDyn, witnessPenalty, fun _ _ ↦ 0, 0, fun x ↦ ‖x‖ ^ 2,
    fun r ↦ r ^ 2, fun r ↦ r ^ 2, fun r ↦ (1 / 2 : ℝ) * r ^ 2, fun r ↦ 2 * r ^ 2,
    2, witnessPsi, 1, 1 / 4, 1 / 8, 1, 2, witness_isClassKInf_sq.const_mul two_pos,
    witness_nomAssump, witness_homAssump, witness_fastOptimizerAssump (1 / 8), by norm_num,
    witness_mpcAssump, witness_initObsAssump, by norm_num⟩

/-- **Complete closed-loop trajectory witness for Theorem 6.1 (`th:ISS_aug_sys`) and Corollary 6.2
(`cor:ISS_aug_sys`)**: instantiates `outputFeedback_iss_and_limsup_error` on `witnessDyn`
(`nx = nu = np = ny = 2`, $L = 2$) with concrete nonzero bounded noise `0 < ν` and a concrete
initial trajectory window satisfying all standing and local small-gain conditions. -/
theorem exists_outputFeedback_iss_full_trajectory_witness :
    ∃ (ν γ : ℝ)
      (β_iss : ℝ → ℝ → ℝ) (γ_iss : ℝ → ℝ)
      (uObs : EuclideanSpace ℝ (Fin 2) → (Fin 0 → EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (v v0 : ℕ → EuclideanSpace ℝ (Fin 2))
      (pStar : ℕ → EuclideanSpace ℝ (Fin 2))
      (wSeq : ℕ → AugDisturbance 2 2)
      (χ : ℕ → AugState 2 2),
      0 < ν ∧ 0 < γ ∧ γ < 1 / 2 ∧
      ODE.IsClassKL β_iss ∧ ODE.IsClassK γ_iss ∧
      IsBoundedNoise ν v v0 ∧ (∀ t : ℕ, v t ≠ 0 ∧ v0 t ≠ 0) ∧
      χ = augClosedLoopState witnessDyn (fun _ _ ↦ 0) uObs witnessPsi 0 0 0 v v0 ∧
      wSeq = (fun j : ℕ ↦ (pStar j - witnessDyn.trueParam, v0 (0 + 1 + j))) ∧
      0 < seqLinfNorm wSeq ∧ seqLinfNorm wSeq ≤ ν ∧
      (∀ k : ℕ, ‖χ k‖ ≤ β_iss ‖χ 0‖ (k : ℝ) + γ_iss (seqLinfNorm wSeq)) ∧
      (∀ k : ℕ, ‖(χ k).2‖ ≤ ((1 + γ) / (1 - γ)) * ν) ∧
      Filter.limsup (fun k : ℕ ↦ ‖(χ k).2‖) Filter.atTop ≤ ((1 + γ) / (1 - γ)) * ν := by
  let κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ 0
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
  let σ : ℝ → ℝ := fun r ↦ 2 * r ^ 2
  obtain ⟨K, hK_nonneg, hK_mono, Rbar, δbar, r0, rmax, lam, νmax, δ', μ,
    α1, σ1, β_iss, γ_iss,
    hRbar, hδbar, hr0, _, _, _, hνmax, _, _, _, _, _, hβ_iss, hγ_iss,
    h0_mem, hMain⟩ :=
    outputFeedback_iss_and_limsup_error (L' := 0) witnessDyn witnessPenalty witness_nomAssump
      witness_homAssump (νOpt := 1) zero_lt_one (fun {_} _ _ ↦ witness_fastOptimizerAssump _)
      (by norm_num) witness_mpcAssump witness_initObsAssump
  have hK1_pos : 0 < K 1 (1 / 8) + 1 := by linarith [hK_nonneg 1 (1 / 8)]
  have hδmin_pos : 0 < min 2 δbar := lt_min two_pos hδbar
  let ν : ℝ := min (min νmax (1 / 8)) (min 2 δbar / (2 * (K 1 (1 / 8) + 1)))
  have hν_pos : 0 < ν := lt_min (lt_min hνmax (by norm_num)) (div_pos hδmin_pos (by linarith))
  have hν_le_νmax : ν ≤ νmax := (min_le_left _ _).trans (min_le_left _ _)
  have hν_le_18 : ν ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hK_small : K 1 ν * ν < min 2 δbar := by
    have hK_le : K 1 ν ≤ K 1 (1 / 8) + 1 := (hK_mono 1 ν (1 / 8) hν_le_18).trans (by linarith)
    have hν_le_frac : ν ≤ min 2 δbar / (2 * (K 1 (1 / 8) + 1)) := min_le_right _ _
    have hmul : K 1 ν * ν ≤ (K 1 (1 / 8) + 1) * (min 2 δbar / (2 * (K 1 (1 / 8) + 1))) :=
      mul_le_mul hK_le hν_le_frac hν_pos.le (by linarith)
    have hsimp : (K 1 (1 / 8) + 1) * (min 2 δbar / (2 * (K 1 (1 / 8) + 1))) = min 2 δbar / 2 := by
      field_simp [hK1_pos.ne']
    linarith
  let xInitSeq : Fin 2 → EuclideanSpace ℝ (Fin 2) := 0
  let uInitSeq : Fin 2 → EuclideanSpace ℝ (Fin 2) := 0
  let pHatInit : EuclideanSpace ℝ (Fin 2) := 0
  let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![ν, 0]
  let v0 : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, ν]
  have hv_norm : ∀ t : ℕ, ‖v t‖ = ν := fun _ ↦ by
    have hsq : ‖WithLp.toLp 2 (![ν, 0] : Fin 2 → ℝ)‖ ^ 2 = ν ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    calc ‖WithLp.toLp 2 (![ν, 0] : Fin 2 → ℝ)‖
        = √(‖WithLp.toLp 2 (![ν, 0] : Fin 2 → ℝ)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = √(ν ^ 2) := by rw [hsq]
      _ = ν := Real.sqrt_sq hν_pos.le
  have hv0_norm : ∀ t : ℕ, ‖v0 t‖ = ν := fun _ ↦ by
    have hsq : ‖WithLp.toLp 2 (![0, ν] : Fin 2 → ℝ)‖ ^ 2 = ν ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    calc ‖WithLp.toLp 2 (![0, ν] : Fin 2 → ℝ)‖
        = √(‖WithLp.toLp 2 (![0, ν] : Fin 2 → ℝ)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = √(ν ^ 2) := by rw [hsq]
      _ = ν := Real.sqrt_sq hν_pos.le
  have hNoise : IsBoundedNoise ν v v0 := ⟨hν_pos, fun t ↦ ⟨(hv_norm t).le, (hv0_norm t).le⟩⟩
  have hNoise_ne : ∀ t : ℕ, v t ≠ 0 ∧ v0 t ≠ 0 := fun t ↦
    ⟨norm_ne_zero_iff.mp (by rw [hv_norm t]; exact hν_pos.ne'),
      norm_ne_zero_iff.mp (by rw [hv0_norm t]; exact hν_pos.ne')⟩
  have hxInit : ∀ j : Fin 2, ‖xInitSeq j‖ ≤ 1 := fun _ ↦ by simp [xInitSeq]
  have huInit : ∀ j : Fin 2, uInitSeq j ∈ witnessDyn.ctrlSet := fun _ ↦ by
    simp [uInitSeq, witnessDyn]
  have hInitGram :
      (observabilityGramian witnessDyn (xInitSeq 0) uInitSeq witnessDyn.trueParam -
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [witness_gramian_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp only [dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.mulVec, star_trivial, smul_eq_mul, Nat.cast_ofNat]
      norm_num
      nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hχ0 : (xInitSeq (Fin.last (0 + 1)), pHatInit - witnessDyn.trueParam) ∈
      augSublevelSet V σ lam Rbar ∩ (Set.univ ×ˢ Metric.closedBall 0 r0) := by
    have hzero : (xInitSeq (Fin.last (0 + 1)), pHatInit - witnessDyn.trueParam) =
        (0 : AugState 2 2) := by
      simp [xInitSeq, pHatInit, witnessDyn]
    rw [hzero]
    exact interior_subset h0_mem
  obtain ⟨uObs, pStar, hMain1, hMain_iss, hMain_err, hMain_lim⟩ :=
    hMain hν_pos hν_le_νmax hK_small xInitSeq uInitSeq pHatInit v v0
      hNoise hxInit huInit hInitGram hχ0
  let wSeq : ℕ → AugDisturbance 2 2 :=
    fun j ↦ (pStar j - witnessDyn.trueParam, v0 (0 + 1 + j))
  let χ : ℕ → AugState 2 2 :=
    augClosedLoopState witnessDyn κ uObs witnessPsi xInitSeq (Fin.init uInitSeq) pHatInit v v0
  have hwSeq_norm : ∀ j : ℕ, ‖wSeq j‖ ≤ ν := fun j ↦ by
    have hpj : ‖pStar j - witnessDyn.trueParam‖ ≤ ν := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using (hMain1 j).2.2.1
    rw [Prod.norm_def]
    exact max_le hpj (hv0_norm (0 + 1 + j)).le
  have hwSeq_bdd : IsBoundedSeq wSeq := isBoundedSeq_of_forall_norm_le hwSeq_norm
  have hwSeq_pos : 0 < seqLinfNorm wSeq := by
    have h0_le : ν ≤ ‖wSeq 0‖ := by
      rw [Prod.norm_def, ← hv0_norm (0 + 1 + 0)]
      exact le_max_right _ _
    exact hν_pos.trans_le (h0_le.trans (norm_apply_le_seqLinfNorm hwSeq_bdd 0))
  have hwSeq_le : seqLinfNorm wSeq ≤ ν := seqLinfNorm_le_of_forall hwSeq_norm
  have hErr_bound : ∀ k : ℕ, ‖(χ k).2‖ ≤ ((1 + (1 / 4 : ℝ)) / (1 - (1 / 4 : ℝ))) * ν :=
    fun k ↦ by simpa [χ, pHatInit, witnessDyn] using hMain_err k
  exact ⟨ν, 1 / 4, β_iss, γ_iss, uObs, v, v0, pStar, wSeq, χ,
    hν_pos, by norm_num, by norm_num, hβ_iss, hγ_iss, hNoise, hNoise_ne,
    rfl, rfl, hwSeq_pos, hwSeq_le, hMain_iss, hErr_bound, hMain_lim⟩

/-- **Direct closed-loop witness for Corollary 6.2 (`cor:ISS_aug_sys`)**:
instantiates `cor_ISS_aug_sys` directly on `witnessDyn` (`L' = 0`, `κ = fun _ _ ↦ 0`,
`V x = ‖x‖ ^ 2`, `σ r = 2 * r ^ 2`, `s = 2`, `γ = 1 / 4`, `M0 = 1`, `νOpt = 1`) with strictly
positive noise `0 < ν` (`v t ≠ 0 ∧ v0 t ≠ 0`, `0 < seqLinfNorm wSeq ≤ ν`), proving forward
invariance of $\Omega$, boundedness of `wSeq`, closed-loop ISS on $\Omega$, and the finite-time
and asymptotic estimation-error bounds
$\limsup_{k \to +\infty} \Vert e_k \Vert \le \frac{1 + \gamma}{1 - \gamma} \nu$. -/
theorem exists_cor_ISS_aug_sys_witness :
    ∃ (Rbar r0 lam ν γ : ℝ)
      (β_iss : ℝ → ℝ → ℝ) (γ_iss : ℝ → ℝ)
      (uObs : EuclideanSpace ℝ (Fin 2) → (Fin 0 → EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (v v0 : ℕ → EuclideanSpace ℝ (Fin 2))
      (pStar : ℕ → EuclideanSpace ℝ (Fin 2))
      (wSeq : ℕ → AugDisturbance 2 2)
      (χ : ℕ → AugState 2 2),
      0 < Rbar ∧ 0 < r0 ∧ 0 < lam ∧ 0 < ν ∧ 0 < γ ∧ γ < 1 / 2 ∧
      ODE.IsClassKL β_iss ∧ ODE.IsClassK γ_iss ∧
      let Ω : Set (AugState 2 2) :=
        augSublevelSet (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
          (fun r : ℝ ↦ 2 * r ^ 2) lam Rbar ∩
          (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r0)
      (0 : AugState 2 2) ∈ interior Ω ∧
      IsBoundedNoise ν v v0 ∧ (∀ t : ℕ, v t ≠ 0 ∧ v0 t ≠ 0) ∧
      χ = augClosedLoopState witnessDyn (fun _ _ ↦ 0) uObs witnessPsi 0 0 0 v v0 ∧
      wSeq = (fun j : ℕ ↦ (pStar j - witnessDyn.trueParam, v0 (0 + 1 + j))) ∧
      (∀ k : ℕ, χ k ∈ Ω) ∧
      ((∀ k : ℕ, wSeq k ∈ Metric.closedBall 0 ν) ∧ IsBoundedSeq wSeq) ∧
      0 < seqLinfNorm wSeq ∧ seqLinfNorm wSeq ≤ ν ∧
      (∀ k : ℕ, ‖χ k‖ ≤ β_iss ‖χ 0‖ (k : ℝ) + γ_iss (seqLinfNorm wSeq)) ∧
      (∀ k : ℕ, ‖(χ k).2‖ ≤ ((1 + γ) / (1 - γ)) * ν) ∧
      Filter.limsup (fun k : ℕ ↦ ‖(χ k).2‖) Filter.atTop ≤ ((1 + γ) / (1 - γ)) * ν := by
  let κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ 0
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
  let σ : ℝ → ℝ := fun r ↦ 2 * r ^ 2
  obtain ⟨K, hK_nonneg, hK_mono, Rbar, δbar, r0, lam, νmax, _α1, _σ1, β_iss, γ_iss,
    hRbar, hδbar, hr0, hlam, hνmax, _hα1, _hσ1, hβ_iss, hγ_iss, h0_mem, hCor⟩ :=
    cor_ISS_aug_sys (L' := 0) witnessDyn witnessPenalty witness_nomAssump witness_homAssump
      (νOpt := 1) zero_lt_one (fun {_} _ _ ↦ witness_fastOptimizerAssump _) (by norm_num)
      witness_mpcAssump witness_initObsAssump
  have hK1_pos : 0 < K 1 (1 / 8) + 1 := by linarith [hK_nonneg 1 (1 / 8)]
  have hδmin_pos : 0 < min 2 δbar := lt_min two_pos hδbar
  let ν : ℝ := min (min νmax (1 / 8)) (min 2 δbar / (2 * (K 1 (1 / 8) + 1)))
  have hν_pos : 0 < ν := lt_min (lt_min hνmax (by norm_num)) (div_pos hδmin_pos (by linarith))
  have hν_le_νmax : ν ≤ νmax := (min_le_left _ _).trans (min_le_left _ _)
  have hν_le_18 : ν ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hK_small : K 1 ν * ν < min 2 δbar := by
    have hK_le : K 1 ν ≤ K 1 (1 / 8) + 1 := (hK_mono 1 ν (1 / 8) hν_le_18).trans (by linarith)
    have hν_le_frac : ν ≤ min 2 δbar / (2 * (K 1 (1 / 8) + 1)) := min_le_right _ _
    have hmul : K 1 ν * ν ≤ (K 1 (1 / 8) + 1) * (min 2 δbar / (2 * (K 1 (1 / 8) + 1))) :=
      mul_le_mul hK_le hν_le_frac hν_pos.le (by linarith)
    have hsimp : (K 1 (1 / 8) + 1) * (min 2 δbar / (2 * (K 1 (1 / 8) + 1))) = min 2 δbar / 2 := by
      field_simp [hK1_pos.ne']
    linarith
  let xInitSeq : Fin 2 → EuclideanSpace ℝ (Fin 2) := 0
  let uInitSeq : Fin 2 → EuclideanSpace ℝ (Fin 2) := 0
  let pHatInit : EuclideanSpace ℝ (Fin 2) := 0
  let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![ν, 0]
  let v0 : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, ν]
  have hv_norm : ∀ t : ℕ, ‖v t‖ = ν := fun _ ↦ by
    have hsq : ‖WithLp.toLp 2 (![ν, 0] : Fin 2 → ℝ)‖ ^ 2 = ν ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    calc ‖WithLp.toLp 2 (![ν, 0] : Fin 2 → ℝ)‖
        = √(‖WithLp.toLp 2 (![ν, 0] : Fin 2 → ℝ)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = √(ν ^ 2) := by rw [hsq]
      _ = ν := Real.sqrt_sq hν_pos.le
  have hv0_norm : ∀ t : ℕ, ‖v0 t‖ = ν := fun _ ↦ by
    have hsq : ‖WithLp.toLp 2 (![0, ν] : Fin 2 → ℝ)‖ ^ 2 = ν ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    calc ‖WithLp.toLp 2 (![0, ν] : Fin 2 → ℝ)‖
        = √(‖WithLp.toLp 2 (![0, ν] : Fin 2 → ℝ)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = √(ν ^ 2) := by rw [hsq]
      _ = ν := Real.sqrt_sq hν_pos.le
  have hNoise : IsBoundedNoise ν v v0 := ⟨hν_pos, fun t ↦ ⟨(hv_norm t).le, (hv0_norm t).le⟩⟩
  have hNoise_ne : ∀ t : ℕ, v t ≠ 0 ∧ v0 t ≠ 0 := fun t ↦
    ⟨norm_ne_zero_iff.mp (by rw [hv_norm t]; exact hν_pos.ne'),
      norm_ne_zero_iff.mp (by rw [hv0_norm t]; exact hν_pos.ne')⟩
  have hxInit : ∀ j : Fin 2, ‖xInitSeq j‖ ≤ 1 := fun _ ↦ by simp [xInitSeq]
  have huInit : ∀ j : Fin 2, uInitSeq j ∈ witnessDyn.ctrlSet := fun _ ↦ by
    simp [uInitSeq, witnessDyn]
  have hInitGram :
      (observabilityGramian witnessDyn (xInitSeq 0) uInitSeq witnessDyn.trueParam -
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [witness_gramian_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp only [dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.mulVec, star_trivial, smul_eq_mul, Nat.cast_ofNat]
      norm_num
      nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hχ0 : (xInitSeq (Fin.last (0 + 1)), pHatInit - witnessDyn.trueParam) ∈
      augSublevelSet V σ lam Rbar ∩ (Set.univ ×ˢ Metric.closedBall 0 r0) := by
    have hzero : (xInitSeq (Fin.last (0 + 1)), pHatInit - witnessDyn.trueParam) =
        (0 : AugState 2 2) := by
      simp [xInitSeq, pHatInit, witnessDyn]
    rw [hzero]
    exact interior_subset h0_mem
  obtain ⟨uObs, pStar, hIn_omega, hW_ball, _hDiss, hISS, hErr, hLim⟩ :=
    hCor hν_pos hν_le_νmax hK_small xInitSeq uInitSeq pHatInit v v0
      hNoise hxInit huInit hInitGram hχ0
  let wSeq : ℕ → AugDisturbance 2 2 :=
    fun j ↦ (pStar j - witnessDyn.trueParam, v0 (0 + 1 + j))
  let χ : ℕ → AugState 2 2 :=
    augClosedLoopState witnessDyn κ uObs witnessPsi xInitSeq (Fin.init uInitSeq) pHatInit v v0
  have hwSeq_pos : 0 < seqLinfNorm wSeq := by
    have h0_le : ν ≤ ‖wSeq 0‖ := by
      rw [Prod.norm_def, ← hv0_norm (0 + 1 + 0)]
      exact le_max_right _ _
    exact hν_pos.trans_le (h0_le.trans (norm_apply_le_seqLinfNorm hW_ball.2 0))
  have hwSeq_le : seqLinfNorm wSeq ≤ ν := seqLinfNorm_le_of_forall fun j ↦ by
    have hj := hW_ball.1 j
    rwa [Metric.mem_closedBall, dist_zero_right] at hj
  have hχ0_snd : (χ 0).2 = 0 := by
    simp [χ, augClosedLoopState_def, augClosedLoopWindow_zero, pHatInit, witnessDyn]
  have hErr_bound : ∀ k : ℕ, ‖(χ k).2‖ ≤ ((1 + (1 / 4 : ℝ)) / (1 - (1 / 4 : ℝ))) * ν := fun k ↦ by
    have hk := hErr k
    change ‖(χ k).2‖ ≤
      (1 / 4 : ℝ) ^ k * ‖(χ 0).2‖ + ((1 + (1 / 4 : ℝ)) / (1 - (1 / 4 : ℝ))) * ν at hk
    rw [hχ0_snd, norm_zero, mul_zero, zero_add] at hk
    exact hk
  exact ⟨Rbar, r0, lam, ν, 1 / 4, β_iss, γ_iss, uObs, v, v0, pStar, wSeq, χ,
    hRbar, hr0, hlam, hν_pos, by norm_num, by norm_num, hβ_iss, hγ_iss,
    h0_mem, hNoise, hNoise_ne, rfl, rfl, hIn_omega, hW_ball, hwSeq_pos, hwSeq_le,
    hISS, hErr_bound, hLim⟩

end JointNonVacuityWitness

/-! ### 2. Bearing-Only Active SLAM Witness (Section 7) -/

section ActiveSlamWitness

private noncomputable def regBearingObs
    (x p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (‖p - x‖ ^ 2 + Real.smoothTransition (2 - ‖p - x‖ ^ 2)) ^ ((-1 : ℝ) / 2) • (p - x)

private lemma regBearingObs_denom_pos (x p : EuclideanSpace ℝ (Fin 2)) :
    0 < ‖p - x‖ ^ 2 + Real.smoothTransition (2 - ‖p - x‖ ^ 2) := by
  rcases le_total (‖p - x‖ ^ 2) 1 with hr | hr
  · have htr : Real.smoothTransition (2 - ‖p - x‖ ^ 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    rw [htr]
    linarith [sq_nonneg ‖p - x‖]
  · have htr : 0 ≤ Real.smoothTransition (2 - ‖p - x‖ ^ 2) :=
      Real.smoothTransition.nonneg _
    linarith

private lemma contDiff_regBearingObs :
    ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      regBearingObs z.1 z.2) := by
  have hsub : ContDiff ℝ 3
      (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ z.2 - z.1) :=
    contDiff_snd.sub contDiff_fst
  have hsq : ContDiff ℝ 3
      (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖z.2 - z.1‖ ^ 2) :=
    hsub.norm_sq (𝕜 := ℝ)
  have htrans : ContDiff ℝ 3
      (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Real.smoothTransition (2 - ‖z.2 - z.1‖ ^ 2)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub hsq)
  have hdenom : ContDiff ℝ 3
      (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖z.2 - z.1‖ ^ 2 + Real.smoothTransition (2 - ‖z.2 - z.1‖ ^ 2)) :=
    hsq.add htrans
  have hpow : ContDiff ℝ 3
      (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (‖z.2 - z.1‖ ^ 2 + Real.smoothTransition (2 - ‖z.2 - z.1‖ ^ 2)) ^ ((-1 : ℝ) / 2)) :=
    hdenom.rpow_const_of_ne (fun z ↦ (regBearingObs_denom_pos z.1 z.2).ne')
  exact hpow.smul hsub

private lemma regBearingObs_eq_of_two_lt {x p : EuclideanSpace ℝ (Fin 2)}
    (h : 2 < ‖p - x‖ ^ 2) : regBearingObs x p = bearingMeasurement x p := by
  have htr : Real.smoothTransition (2 - ‖p - x‖ ^ 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hpow : (‖p - x‖ ^ 2 + (0 : ℝ)) ^ ((-1 : ℝ) / 2) = ‖p - x‖⁻¹ := by
    rw [add_zero, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num [Real.rpow_neg_one]
  calc regBearingObs x p
      = (‖p - x‖ ^ 2 + Real.smoothTransition (2 - ‖p - x‖ ^ 2)) ^ ((-1 : ℝ) / 2) • (p - x) := rfl
    _ = (‖p - x‖ ^ 2 + (0 : ℝ)) ^ ((-1 : ℝ) / 2) • (p - x) := by rw [htr]
    _ = ‖p - x‖⁻¹ • (p - x) := by rw [hpow]
    _ = bearingMeasurement x p := rfl

private noncomputable def bearingWitnessDyn : ParamDynamics 2 2 2 2 where
  f x u _ := simpleIntegratorStep 1 x u
  h := regBearingObs
  ctrlSet := Metric.closedBall 0 5
  paramSet := Set.univ
  trueParam := WithLp.toLp 2 ![4, 0]
  trueParam_mem := trivial
  f_zero := by
    calc simpleIntegratorStep 1 0 0
        = (0 : EuclideanSpace ℝ (Fin 2)) + (1 : ℝ) • 0 := rfl
      _ = 0 := by rw [smul_zero, add_zero]
  f_contDiff := contDiff_fst.add ((contDiff_fst.comp contDiff_snd).const_smul (1 : ℝ))
  h_contDiff := contDiff_regBearingObs
  ctrlSet_compact := isCompact_closedBall _ _
  paramSet_closed := isClosed_univ
  paramSet_convex := convex_univ

/-- **Section 7 bearing-only Active SLAM witness (`section:application`)**:
exhibits a concrete `ParamDynamics 2 2 2 2` instance with planar integrator dynamics
$x_{t+1} = x_t + u_t$ (`simpleIntegratorStep 1`), compact control set $\widebar{B}(0, 5)$,
landmark $\bar{p} = (4, 0)^T$, and a globally $C^3$ regularized bearing sensor agreeing with
`bearingMeasurement` on neighborhoods of $\bar{p}$ along the two non-collinear states
$x_0 = (0, 0)^T$ and $x_1 = (0, 4)^T$, yielding a strictly positive definite Observability Gramian
(`Matrix.PosDef`). -/
theorem exists_activeSlam_bearing_gramian_witness :
    ∃ (dyn : ParamDynamics 2 2 2 2)
      (xInit : EuclideanSpace ℝ (Fin 2))
      (uSeq : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (pbar : EuclideanSpace ℝ (Fin 2)),
      pbar = dyn.trueParam ∧
      pbar = WithLp.toLp 2 ![4, 0] ∧
      (∀ x u p, dyn.f x u p = simpleIntegratorStep 1 x u) ∧
      (∀ k, uSeq k ∈ dyn.ctrlSet) ∧
      (∀ k, pbar ≠ horizonState dyn xInit uSeq pbar k) ∧
      (∀ k, ∀ᶠ p in 𝓝 pbar,
        dyn.h (horizonState dyn xInit uSeq pbar k) p =
          bearingMeasurement (horizonState dyn xInit uSeq pbar k) p) ∧
      observabilityGramian dyn xInit uSeq pbar =
        (2 : ℝ) • (bearingOuterMat (horizonState dyn xInit uSeq pbar 0) pbar +
          bearingOuterMat (horizonState dyn xInit uSeq pbar 1) pbar) ∧
      (observabilityGramian dyn xInit uSeq pbar).PosDef := by
  let xInit : EuclideanSpace ℝ (Fin 2) := 0
  let uSeq : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 4], 0]
  let pbar : EuclideanSpace ℝ (Fin 2) := bearingWitnessDyn.trueParam
  have hx0 : horizonState bearingWitnessDyn xInit uSeq pbar 0 = 0 := rfl
  have hx1 : horizonState bearingWitnessDyn xInit uSeq pbar 1 = WithLp.toLp 2 ![0, 4] := by
    have hsucc : horizonState bearingWitnessDyn xInit uSeq pbar ⟨1, by decide⟩ =
        bearingWitnessDyn.f (horizonState bearingWitnessDyn xInit uSeq pbar ⟨0, by decide⟩)
          (uSeq ⟨0, by decide⟩) pbar :=
      horizonState_succ bearingWitnessDyn xInit uSeq pbar (by decide : 0 + 1 < 2)
    have hsucc' : horizonState bearingWitnessDyn xInit uSeq pbar 1 =
        bearingWitnessDyn.f (horizonState bearingWitnessDyn xInit uSeq pbar 0) (uSeq 0) pbar :=
      hsucc
    rw [hsucc', hx0]
    calc bearingWitnessDyn.f 0 (uSeq 0) pbar
        = (0 : EuclideanSpace ℝ (Fin 2)) + (1 : ℝ) • uSeq 0 := rfl
      _ = WithLp.toLp 2 ![0, 4] := by rw [one_smul, zero_add]; rfl
  have hu0_mem : uSeq 0 ∈ bearingWitnessDyn.ctrlSet := by
    change uSeq 0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖uSeq 0‖ ^ 2 = 16 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [uSeq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      norm_num
    calc ‖uSeq 0‖ = √(‖uSeq 0‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = √(4 ^ 2) := by rw [hsq]; norm_num
      _ = 4 := Real.sqrt_sq (by norm_num)
      _ ≤ 5 := by norm_num
  have hu_mem : ∀ k : Fin 2, uSeq k ∈ bearingWitnessDyn.ctrlSet := fun k ↦ by
    fin_cases k
    · exact hu0_mem
    · simp [uSeq, bearingWitnessDyn]
  have hsq_gt : ∀ k : Fin 2, 2 < ‖pbar - horizonState bearingWitnessDyn xInit uSeq pbar k‖ ^ 2 := by
    intro k
    fin_cases k
    · change 2 < ‖pbar - horizonState bearingWitnessDyn xInit uSeq pbar 0‖ ^ 2
      rw [hx0, EuclideanSpace.norm_sq_eq]
      simp [pbar, bearingWitnessDyn, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      norm_num
    · change 2 < ‖pbar - horizonState bearingWitnessDyn xInit uSeq pbar 1‖ ^ 2
      rw [hx1, EuclideanSpace.norm_sq_eq]
      simp [pbar, bearingWitnessDyn, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      norm_num
  have hne : ∀ k : Fin 2, pbar ≠ horizonState bearingWitnessDyn xInit uSeq pbar k := by
    intro k heq
    have hgt := hsq_gt k
    rw [← heq, sub_self, norm_zero] at hgt
    norm_num at hgt
  have hh_loc : ∀ k : Fin 2, ∀ᶠ p in 𝓝 pbar,
      bearingWitnessDyn.h (horizonState bearingWitnessDyn xInit uSeq pbar k) p =
        bearingMeasurement (horizonState bearingWitnessDyn xInit uSeq pbar k) p := by
    intro k
    set xk := horizonState bearingWitnessDyn xInit uSeq pbar k
    have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | 2 < ‖p - xk‖ ^ 2} :=
      isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm.pow 2)
    have hnhds : ∀ᶠ p in 𝓝 pbar, 2 < ‖p - xk‖ ^ 2 := hopen.mem_nhds (hsq_gt k)
    filter_upwards [hnhds] with p hp
    exact regBearingObs_eq_of_two_lt hp
  have hgram : observabilityGramian bearingWitnessDyn xInit uSeq pbar =
      (2 : ℝ) • (bearingOuterMat (horizonState bearingWitnessDyn xInit uSeq pbar 0) pbar +
        bearingOuterMat (horizonState bearingWitnessDyn xInit uSeq pbar 1) pbar) := by
    have h := simpleIntegrator_bearing_observabilityGramian_eq bearingWitnessDyn 1
      (fun _ _ _ ↦ rfl) xInit uSeq pbar hne hh_loc
    rwa [Fin.sum_univ_two] at h
  have hposDef : (observabilityGramian bearingWitnessDyn xInit uSeq pbar).PosDef := by
    rw [hgram]
    apply bearing_two_noncollinear_gramian_posDef
    rw [hx0, hx1]
    simp [pbar, bearingWitnessDyn]
  exact ⟨bearingWitnessDyn, xInit, uSeq, pbar, rfl, rfl, fun _ _ _ ↦ rfl,
    hu_mem, hne, hh_loc, hgram, hposDef⟩

end ActiveSlamWitness

end Papers.arxiv_2303_13993

end
