module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. McAllister, Peyman Mohajerin
   Esfahani, "Distributionally Robust Model Predictive Control: Closed-loop Guarantees and
   Scalable Algorithms", arXiv:2309.12758v2, https://arxiv.org/abs/2309.12758v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12758.DetectablePerformance
public import Papers.arxiv_2309_12758.DetectablePathwiseISS
public import Papers.arxiv_2309_12758.OptimalTerminalCost

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Remark 3.1 Sharp Counterexamples and Section 6.1 Closed-Loop Guarantees

Formalization of sharp scalar counterexamples showing that $R \succ 0$ and $P \succ 0$ are
necessary in the Remark 3.1 (`\label{rem:detectable}`) detectable extensions of Theorem 3.2,
Corollary 3.3, and Theorem 3.4, together with the end-to-end closed-loop and polyhedral continuity
instantiations on the Section 6.1 small-scale benchmark of Robert D. McAllister and Peyman
Mohajerin Esfahani, *Distributionally Robust Model Predictive Control: Closed-loop Guarantees and
Scalable Algorithms*, `arXiv:2309.12758v2` (`paper.tex:516-518, 1032-1115`), all under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2309.12758».counterexample_detectable_zero_R`: scalar counterexample showing
  necessity of $R \succ 0$ for `theorem_iss_of_detectable` and `corollary_mss_of_detectable`.
- `Papers.«arxiv-2309.12758».counterexample_detectable_zero_P`: scalar counterexample showing
  necessity of $P \succ 0$ for `corollary_mss_of_detectable`.
- `Papers.«arxiv-2309.12758».section6_smallScale_closedLoop_guarantees`: end-to-end closed-loop
  guarantees (`theorem_performance`, `theorem_resie`, `corollary_mss`, and refutation of
  `DARETerminalCost`) on the Section 6.1 small-scale benchmark.
- `Papers.«arxiv-2309.12758».section6_smallScale_polyhedral_continuity`: polyhedrality of
  `exampleW`, `exampleXf`, `exampleZ` and continuity of `optimalValue` on the Section 6.1
  small-scale benchmark (`cor:contV`).

## Source correspondence

In `paper.tex` (`arXiv:2309.12758v2`):
- Section 3.3, Remark 3.1 (`516-518`): `counterexample_detectable_zero_R`,
  `counterexample_detectable_zero_P`.
- Section 6.1 (`1032-1115`) and Corollary C.2 (`1295-1297`):
  `section6_smallScale_closedLoop_guarantees`, `section6_smallScale_polyhedral_continuity`.

## Formalization notes

Remark 3.1 relies tacitly on $R \succ 0$ and $P \succ 0$, which are shown necessary by the
counterexamples in this module.
-/

public section

namespace Papers.arxiv_2309_12758

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace BigOperators MatrixOrder ENNReal

section CounterexamplesAndSmallScale

private lemma scalar_dynamicsRegularities :
    DynamicsRegularities (Metric.closedBall (0 : InputSpace 1) 1)
      (Metric.closedBall (0 : DistSpace 1) 1)
      ((Set.univ : Set (StateSpace 1)) ×ˢ Metric.closedBall (0 : InputSpace 1) 1)
      (Set.univ : Set (StateSpace 1)) := by
  have h0U : (0 : InputSpace 1) ∈ Metric.closedBall 0 1 := Metric.mem_closedBall_self zero_le_one
  have h0W : (0 : DistSpace 1) ∈ Metric.closedBall 0 1 := Metric.mem_closedBall_self zero_le_one
  have hintW : (0 : DistSpace 1) ∈ interior (Metric.closedBall 0 1) :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩
  rw [dynamicsRegularities_iff]
  exact ⟨Set.Subset.rfl, Metric.isClosed_closedBall, convex_closedBall 0 1, h0U,
    Metric.isBounded_closedBall, Metric.isClosed_closedBall, convex_closedBall 0 1, h0W,
    Metric.isBounded_closedBall, hintW, isClosed_univ.prod Metric.isClosed_closedBall,
    convex_univ.prod (convex_closedBall 0 1), ⟨trivial, h0U⟩, isClosed_univ, convex_univ, trivial⟩

private lemma norm_fin_one_const (r : ℝ) :
    ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ r) : EuclideanSpace ℝ (Fin 1))‖ = |r| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma worstCaseCost_eq_zero_of_paramHorizonCost_eq_zero {n m q N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {W : Set (DistSpace q)} {d : AmbiguityParam q}
    (hcost : PosSemidefCost Q R P) (hd : d ∈ compatibleAmbiguityParams W)
    (x : StateSpace n) (θ : PolicyParam N m q)
    (hzero : ∀ w : Fin N → DistSpace q, paramHorizonCost A B G Q R P x θ w = 0) :
    worstCaseCost A B G Q R P d x θ = 0 := by
  obtain ⟨_, _, ⟨μ, _, _, hμ_eq⟩, _⟩ :=
    worstCaseCost_eq_sSup_horizonAmbiguitySet (A := A) (B := B) (G := G) hcost hd x θ
  rw [← hμ_eq]
  simp [hzero]

/-- Sharp $1 \times 1$ counterexample showing necessity of $R \succ 0$ in Remark 3.1:
for $(A, B, G) = (0, 1, 0)$, $(Q, R, P) = (0, 0, 1)$, $N = 2$, $\mathbb{U} = \mathbb{W} = [-1, 1]$,
$\mathbb{Z} = \mathbb{R} \times \mathbb{U}$, and $\mathbb{X}_f = \mathbb{R}$, all of
`DynamicsRegularities`, `PosSemidefCost`, `TerminalCostConstraint`, `DetectableStageCost`, and
$P \succ 0$ hold, yet the constant DRMPC control law $\kappa_d(x) \equiv 1$ satisfies
$|\phi_d(k; 0, \mathbf{0})| = 1$ for every $k \ge 1$ (refuting both pathwise ISS and mean-squared
ISS). -/
theorem counterexample_detectable_zero_R :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let G : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 0
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let U : Set (InputSpace 1) := Metric.closedBall 0 1
    let W : Set (DistSpace 1) := Metric.closedBall 0 1
    let Z : Set (StateSpace 1 × InputSpace 1) := Set.univ ×ˢ U
    let Xf : Set (StateSpace 1) := Set.univ
    let κ : AmbiguityParam 1 → StateSpace 1 → InputSpace 1 :=
      fun _ _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let d₀ : AmbiguityParam 1 := (0, 0)
    DynamicsRegularities U W Z Xf ∧
      PosSemidefCost Q R P ∧
      P.PosDef ∧
      TerminalCostConstraint A B G Q R P Z Xf W ∧
      DetectableStageCost A B G Q Z Xf W 2 ∧
      IsDRMPCControlLaw A B G Q R P Z Xf W 2 κ ∧
      (0 : StateSpace 1) ∈ feasibleSet A B G Z Xf W 2 ∧
      d₀ ∈ compatibleAmbiguityParams W ∧
      (∀ k : ℕ, 1 ≤ k → ‖closedLoopTraj A B G κ d₀ k 0 0‖ = 1) ∧
      (¬ ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ : ℝ → ℝ, IsClassK γ ∧
        ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W 2,
          ∀ w : ℕ → DistSpace 1, (∀ i : ℕ, w i ∈ W) →
            ‖closedLoopTraj A B G κ d₀ k x w‖ ≤ lam ^ k * c * ‖x‖ + γ (seqInfNorm w)) ∧
      (¬ ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ > 0,
        ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W 2, ∀ d ∈ compatibleAmbiguityParams W,
          ∀ μ ∈ infiniteAmbiguitySet W d,
            Integrable (fun w ↦ ‖closedLoopTraj A B G κ d k x w‖ ^ 2) μ ∧
            ∫ w, ‖closedLoopTraj A B G κ d k x w‖ ^ 2 ∂μ ≤
              lam ^ k * c * ‖x‖ ^ 2 + γ * worstCaseStageTrace G P d) := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let G : Matrix (Fin 1) (Fin 1) ℝ := 0
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 0
  let R : Matrix (Fin 1) (Fin 1) ℝ := 0
  let P : Matrix (Fin 1) (Fin 1) ℝ := 1
  let U : Set (InputSpace 1) := Metric.closedBall 0 1
  let W : Set (DistSpace 1) := Metric.closedBall 0 1
  let Z : Set (StateSpace 1 × InputSpace 1) := Set.univ ×ˢ U
  let Xf : Set (StateSpace 1) := Set.univ
  let u₁ : InputSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let κ : AmbiguityParam 1 → StateSpace 1 → InputSpace 1 := fun _ _ ↦ u₁
  let d₀ : AmbiguityParam 1 := (0, 0)
  have hreg : DynamicsRegularities U W Z Xf := scalar_dynamicsRegularities
  have hcost : PosSemidefCost Q R P :=
    posSemidefCost_iff.mpr ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero,
      Matrix.PosDef.one.posSemidef⟩
  have hterm : TerminalCostConstraint A B G Q R P Z Xf W := by
    rw [terminalCostConstraint_iff]
    refine ⟨Matrix.PosDef.one.posSemidef, by simp [Xf], 0, ?_, ?_, fun _ _ _ _ ↦ trivial⟩
    · simp only [A, B, Q, R, P, Matrix.zero_mul, Matrix.mul_zero, transpose_zero, add_zero,
        sub_zero]
      exact Matrix.PosDef.one.posSemidef
    · intro x _
      exact ⟨trivial, by simp [U, Metric.mem_closedBall]⟩
  have hdet : DetectableStageCost A B G Q Z Xf W 2 :=
    detectableStageCost_iff.mpr
      ⟨Matrix.PosSemidef.zero, Matrix.isSchurStable_zero.isDetectable _, Or.inr rfl⟩
  have hu₁_norm : ‖u₁‖ = 1 := by
    dsimp only [u₁]; rw [norm_fin_one_const]; norm_num
  have hu₁_U : u₁ ∈ U := by
    rw [Metric.mem_closedBall, dist_zero_right, hu₁_norm]
  have h0_U : (0 : InputSpace 1) ∈ U := Metric.mem_closedBall_self zero_le_one
  have h0_W : (0 : DistSpace 1) ∈ W := Metric.mem_closedBall_self zero_le_one
  let θ₁ : PolicyParam 2 1 1 :=
    (0, WithLp.toLp 2 fun p : Fin 2 × Fin 1 ↦ if (p.1 : ℕ) = 0 then (1 : ℝ) else 0)
  have hθ₁_first : firstInput θ₁ = u₁ := by
    rw [firstInput_of_pos (by decide : 1 ≤ 2)]
    ext i; fin_cases i; simp [θ₁, u₁, unstackSeq_apply]
  have hθ₁_input (w : Fin 2 → DistSpace 1) (k : Fin 2) :
      policyInput θ₁ w k = if (k : ℕ) = 0 then u₁ else 0 := by
    ext i; fin_cases i
    have hsp := congrArg (fun v : StackedInput 2 1 ↦ v.ofLp (k, 0)) (stackSeq_policyInput θ₁ w)
    rw [stackSeq_apply] at hsp
    have h0m : (θ₁.1.toEuclideanLin (stackSeq w)).ofLp (k, 0) = 0 := by simp [θ₁]
    rw [PiLp.add_apply, h0m, zero_add] at hsp
    change (policyInput θ₁ w k).ofLp 0 = (if (k : ℕ) = 0 then u₁ else 0).ofLp 0
    rw [hsp]
    fin_cases k <;> simp [θ₁, u₁]
  have hθ₁_feas (x : StateSpace 1) : θ₁ ∈ feasiblePolicies A B G Z Xf W 2 x := by
    rw [mem_feasiblePolicies_iff]
    refine ⟨by rw [mem_causalPolicySpace_iff]; intro _ _ _ _ _; rfl,
      fun w _ ↦ ⟨fun k ↦ ?_, trivial⟩⟩
    refine ⟨trivial, ?_⟩
    rw [hθ₁_input w k]
    split_ifs
    · exact hu₁_U
    · exact h0_U
  have h0_feas : (0 : StateSpace 1) ∈ feasibleSet A B G Z Xf W 2 :=
    mem_feasibleSet_iff.mpr ⟨θ₁, hθ₁_feas 0⟩
  have hθ₁_cost0 (x : StateSpace 1) (w : Fin 2 → DistSpace 1) :
      paramHorizonCost A B G Q R P x θ₁ w = 0 := by
    rw [paramHorizonCost_def, detHorizonCost_def, Fin.sum_univ_two]
    have hst : ∀ k : Fin 2, stageCost Q R (openLoopState A B G x (policyInput θ₁ w) w k.castSucc)
        (policyInput θ₁ w k) = 0 := fun k ↦ by
      simp [stageCost_apply, Q, R]
    have hlast : openLoopState A B G x (policyInput θ₁ w) w (Fin.last 2) = 0 := by
      rw [show (Fin.last 2 : Fin 3) = (1 : Fin 2).succ from rfl, openLoopState_castSucc_succ,
        hθ₁_input w 1]
      ext i; simp [A, B, G]
    rw [hst 0, hst 1, hlast]
    simp [terminalCost_apply]
  have hκ_law : IsDRMPCControlLaw A B G Q R P Z Xf W 2 κ := by
    rw [isDRMPCControlLaw_iff]
    refine ⟨?_, fun _ _ ↦ measurable_const⟩
    rw [isPointwiseOptimalControl_iff]
    intro d hd x hx
    have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
    rw [mem_firstInputSet_iff]
    refine ⟨θ₁, (mem_optimalPolicySet_iff).mpr ⟨hθ₁_feas x, ?_⟩, hθ₁_first⟩
    have hwc0 : worstCaseCost A B G Q R P d x θ₁ = 0 :=
      worstCaseCost_eq_zero_of_paramHorizonCost_eq_zero hcost hd x θ₁ (hθ₁_cost0 x)
    have hopt_nn : 0 ≤ optimalValue A B G Q R P Z Xf W 2 d x :=
      optimalValue_nonneg hreg hcost hd hx
    have hopt_le : optimalValue A B G Q R P Z Xf W 2 d x ≤ worstCaseCost A B G Q R P d x θ₁ :=
      (isLeast_optimalValue (Q := Q) (R := R) (P := P) hreg hd_mem.1 hd_mem.2.1 hx).2
        ⟨θ₁, hθ₁_feas x, rfl⟩
    linarith
  have hdirac0_zm : Measure.dirac (0 : DistSpace 1) ∈ zeroMeanMeasures W := by
    rw [mem_zeroMeanMeasures_iff]
    refine ⟨Measure.dirac.isProbabilityMeasure, ?_, integrable_dirac (by simp), by simp⟩
    rw [Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet.compl]
    simp
  have hdirac0_lp : MemLp id 2 (Measure.dirac (0 : DistSpace 1)) :=
    memLp_dirac (by simp)
  have hdirac0_cov : secondMomentMatrix (Measure.dirac (0 : DistSpace 1)) = 0 := by
    ext i j; simp [secondMomentMatrix_apply]
  have hd₀_compat : d₀ ∈ compatibleAmbiguityParams W := by
    rw [mem_compatibleAmbiguityParams_iff]
    refine ⟨le_rfl, Matrix.PosSemidef.zero, fun S hS ↦ ?_⟩
    rw [Optimization.gelbrichCovBall_zero_eq_singleton Matrix.PosSemidef.zero] at hS
    rw [Set.mem_singleton_iff.mp hS]
    exact ⟨Measure.dirac 0, hdirac0_zm, hdirac0_lp, hdirac0_cov⟩
  have htraj_eq : ∀ k : ℕ, 1 ≤ k → ∀ w : ℕ → DistSpace 1,
      closedLoopTraj A B G κ d₀ k 0 w = u₁ := by
    intro k hk w
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [closedLoopTraj_succ, closedLoopStep_apply]
    ext i; fin_cases i
    simp [A, B, G, κ, u₁]
  have htraj_norm : ∀ k : ℕ, 1 ≤ k → ‖closedLoopTraj A B G κ d₀ k 0 0‖ = 1 := fun k hk ↦ by
    rw [htraj_eq k hk 0, hu₁_norm]
  have hno_iss : ¬ ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ : ℝ → ℝ, IsClassK γ ∧
      ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W 2,
        ∀ w : ℕ → DistSpace 1, (∀ i : ℕ, w i ∈ W) →
          ‖closedLoopTraj A B G κ d₀ k x w‖ ≤ lam ^ k * c * ‖x‖ + γ (seqInfNorm w) := by
    rintro ⟨lam, _, c, _, γ, hγ, hbound⟩
    have h1 := hbound 1 0 h0_feas (fun _ ↦ 0) (fun _ ↦ h0_W)
    have hsinf : seqInfNorm (fun _ : ℕ ↦ (0 : DistSpace 1)) = 0 := by
      rw [seqInfNorm_def]
      have hr : Set.range (fun _ : ℕ ↦ ‖(0 : DistSpace 1)‖) = {0} := by
        ext r; simp
      rw [hr, csSup_singleton]
    have hγ0 : γ 0 = 0 := ((isClassK_iff).mp hγ).2.2
    have hn1 : ‖closedLoopTraj A B G κ d₀ 1 0 (fun _ ↦ 0)‖ = 1 := htraj_norm 1 le_rfl
    rw [hn1, norm_zero, mul_zero, hsinf, hγ0, add_zero] at h1
    linarith
  have hno_mss : ¬ ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ > 0,
      ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W 2, ∀ d ∈ compatibleAmbiguityParams W,
        ∀ μ ∈ infiniteAmbiguitySet W d,
          Integrable (fun w ↦ ‖closedLoopTraj A B G κ d k x w‖ ^ 2) μ ∧
          ∫ w, ‖closedLoopTraj A B G κ d k x w‖ ^ 2 ∂μ ≤
            lam ^ k * c * ‖x‖ ^ 2 + γ * worstCaseStageTrace G P d := by
    rintro ⟨lam, _, c, _, γ, _, hbound⟩
    let μ₀ : Measure (ℕ → DistSpace 1) := Measure.infinitePi fun _ : ℕ ↦ Measure.dirac 0
    have hμ₀_prob : IsProbabilityMeasure μ₀ :=
      ⟨by
        rw [← Set.pi_univ (Set.univ : Set ℕ),
          @Measure.infinitePi_pi_univ _ _ _ (fun _ : ℕ ↦ Measure.dirac (0 : DistSpace 1))
            (fun _ ↦ inferInstance) _ (fun _ : ℕ ↦ (Set.univ : Set (DistSpace 1)))
            (fun _ ↦ MeasurableSet.univ)]
        simp⟩
    have hμ₀_eval (k : ℕ) : μ₀.map (fun w : ℕ → DistSpace 1 ↦ w k) = Measure.dirac 0 :=
      @Measure.infinitePi_map_eval _ _ _ (fun _ : ℕ ↦ Measure.dirac (0 : DistSpace 1))
        (fun _ ↦ inferInstance) k
    have hμ₀_mem : μ₀ ∈ infiniteAmbiguitySet W d₀ := by
      rw [mem_infiniteAmbiguitySet_iff]
      refine ⟨hμ₀_prob, ?_, ?_, fun k ↦ ?_⟩
      · have hW_m : MeasurableSet W := Metric.isClosed_closedBall.measurableSet
        rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ ↦ hW_m),
          @Measure.infinitePi_pi_univ _ _ _ (fun _ : ℕ ↦ Measure.dirac (0 : DistSpace 1))
            (fun _ ↦ inferInstance) _ (fun _ ↦ W) (fun _ ↦ hW_m)]
        have h1 : Measure.dirac (0 : DistSpace 1) W = 1 := by
          rw [Measure.dirac_apply' _ hW_m]; simp [h0_W]
        simp [h1]
      · exact @ProbabilityTheory.iIndepFun_infinitePi _ _ _ (fun _ ↦ DistSpace 1) _
          (fun _ ↦ Measure.dirac 0) (fun _ ↦ inferInstance) (fun _ w ↦ w)
          (fun _ ↦ measurable_id)
      · rw [hμ₀_eval k, mem_gelbrichAmbiguitySet_iff, hdirac0_cov]
        exact ⟨hdirac0_zm, hdirac0_lp,
          MeasureTheory.self_mem_gelbrichCovBall Matrix.PosSemidef.zero le_rfl⟩
    have hδ0 : worstCaseStageTrace G P d₀ = 0 := by
      rw [worstCaseStageTrace_def]
      have himg : ((fun S ↦ (Gᵀ * P * G * S).trace) ''
          MeasureTheory.gelbrichCovBall d₀.2 d₀.1) = {0} := by
        ext r
        simp only [Set.mem_image, Set.mem_singleton_iff, G, transpose_zero, Matrix.zero_mul,
          Matrix.trace_zero]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hr ↦ ⟨0,
          MeasureTheory.self_mem_gelbrichCovBall Matrix.PosSemidef.zero le_rfl, hr.symm⟩⟩
      rw [himg, csSup_singleton]
    have h1 := (hbound 1 0 h0_feas d₀ hd₀_compat μ₀ hμ₀_mem).2
    have hconst : (fun w : ℕ → DistSpace 1 ↦ ‖closedLoopTraj A B G κ d₀ 1 0 w‖ ^ 2) =
        fun _ ↦ (1 : ℝ) :=
      funext fun w ↦ by rw [htraj_eq 1 le_rfl w, hu₁_norm]; norm_num
    rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul, norm_zero,
      zero_pow two_ne_zero, mul_zero, hδ0, mul_zero, add_zero] at h1
    linarith
  exact ⟨hreg, hcost, Matrix.PosDef.one, hterm, hdet, hκ_law, h0_feas, hd₀_compat, htraj_norm,
    hno_iss, hno_mss⟩

/-- Sharp $1 \times 1$ counterexample showing necessity of $P \succ 0$ in Remark 3.1:
for $(A, B, G) = (0, 0, 1)$, $(Q, R, P) = (0, 1, 0)$, $N = 1$, $\mathbb{U} = \mathbb{W} = [-1, 1]$,
$\mathbb{Z} = \mathbb{R} \times \mathbb{U}$, and $\mathbb{X}_f = \mathbb{R}$, all of
`DynamicsRegularities`, `PosSemidefCost`, `TerminalCostConstraint`, `DetectableStageCost`, and
$R \succ 0$ hold, yet for the symmetric Rademacher disturbance law with $d = (0, [1]) \in
\mathcal{D}$, one has $\delta_d = 0$ while $\mathbb{E}[|\phi_d(1; 0, \mathbf{w}_\infty)|^2] = 1$,
refuting mean-squared ISS (`corollary_mss_of_detectable`). -/
theorem counterexample_detectable_zero_P :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let G : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P : Matrix (Fin 1) (Fin 1) ℝ := 0
    let U : Set (InputSpace 1) := Metric.closedBall 0 1
    let W : Set (DistSpace 1) := Metric.closedBall 0 1
    let Z : Set (StateSpace 1 × InputSpace 1) := Set.univ ×ˢ U
    let Xf : Set (StateSpace 1) := Set.univ
    let κ : AmbiguityParam 1 → StateSpace 1 → InputSpace 1 := fun _ _ ↦ 0
    let d₁ : AmbiguityParam 1 := (0, 1)
    DynamicsRegularities U W Z Xf ∧
      PosSemidefCost Q R P ∧
      R.PosDef ∧
      TerminalCostConstraint A B G Q R P Z Xf W ∧
      DetectableStageCost A B G Q Z Xf W 1 ∧
      IsDRMPCControlLaw A B G Q R P Z Xf W 1 κ ∧
      (0 : StateSpace 1) ∈ feasibleSet A B G Z Xf W 1 ∧
      d₁ ∈ compatibleAmbiguityParams W ∧
      worstCaseStageTrace G P d₁ = 0 ∧
      ¬ ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ > 0,
        ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W 1, ∀ d ∈ compatibleAmbiguityParams W,
          ∀ μ ∈ infiniteAmbiguitySet W d,
            Integrable (fun w ↦ ‖closedLoopTraj A B G κ d k x w‖ ^ 2) μ ∧
            ∫ w, ‖closedLoopTraj A B G κ d k x w‖ ^ 2 ∂μ ≤
              lam ^ k * c * ‖x‖ ^ 2 + γ * worstCaseStageTrace G P d := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 0
  let G : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 0
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let P : Matrix (Fin 1) (Fin 1) ℝ := 0
  let U : Set (InputSpace 1) := Metric.closedBall 0 1
  let W : Set (DistSpace 1) := Metric.closedBall 0 1
  let Z : Set (StateSpace 1 × InputSpace 1) := Set.univ ×ˢ U
  let Xf : Set (StateSpace 1) := Set.univ
  let κ : AmbiguityParam 1 → StateSpace 1 → InputSpace 1 := fun _ _ ↦ 0
  let d₁ : AmbiguityParam 1 := (0, 1)
  have hreg : DynamicsRegularities U W Z Xf := scalar_dynamicsRegularities
  have hcost : PosSemidefCost Q R P :=
    posSemidefCost_iff.mpr ⟨Matrix.PosSemidef.zero, Matrix.PosDef.one.posSemidef,
      Matrix.PosSemidef.zero⟩
  have h0_U : (0 : InputSpace 1) ∈ U := Metric.mem_closedBall_self zero_le_one
  have hterm : TerminalCostConstraint A B G Q R P Z Xf W := by
    rw [terminalCostConstraint_iff]
    refine ⟨Matrix.PosSemidef.zero, by simp [Xf], 0, ?_, ?_, fun _ _ _ _ ↦ trivial⟩
    · simp only [A, B, Q, R, P, Matrix.zero_mul, Matrix.mul_zero, transpose_zero, add_zero,
        sub_zero]
      exact Matrix.PosSemidef.zero
    · intro x _; exact ⟨trivial, by simp [h0_U]⟩
  have hdet : DetectableStageCost A B G Q Z Xf W 1 :=
    detectableStageCost_iff.mpr
      ⟨Matrix.PosSemidef.zero, Matrix.isSchurStable_zero.isDetectable _, Or.inr rfl⟩
  have h0_feas_pol (x : StateSpace 1) :
      (0 : PolicyParam 1 1 1) ∈ feasiblePolicies A B G Z Xf W 1 x := by
    rw [mem_feasiblePolicies_iff]
    refine ⟨by rw [mem_causalPolicySpace_iff]; intro _ _ _ _ _; rfl,
      fun w _ ↦ ⟨fun k ↦ ?_, trivial⟩⟩
    have hu0 : policyInput (0 : PolicyParam 1 1 1) w k = 0 := by
      ext i; simp [policyInput_def, policyInputStacked_def]
    rw [hu0]; exact ⟨trivial, h0_U⟩
  have h0_feas : (0 : StateSpace 1) ∈ feasibleSet A B G Z Xf W 1 :=
    mem_feasibleSet_iff.mpr ⟨0, h0_feas_pol 0⟩
  have h0_cost0 (x : StateSpace 1) (w : Fin 1 → DistSpace 1) :
      paramHorizonCost A B G Q R P x (0 : PolicyParam 1 1 1) w = 0 := by
    rw [paramHorizonCost_def, detHorizonCost_def]
    have hu0 : ∀ k : Fin 1, policyInput (0 : PolicyParam 1 1 1) w k = 0 := fun k ↦ by
      ext i; simp [policyInput_def, policyInputStacked_def]
    simp [hu0, stageCost_apply, terminalCost_apply, Q, P]
  have hκ_law : IsDRMPCControlLaw A B G Q R P Z Xf W 1 κ := by
    rw [isDRMPCControlLaw_iff]
    refine ⟨?_, fun _ _ ↦ measurable_const⟩
    rw [isPointwiseOptimalControl_iff]
    intro d hd x hx
    have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
    rw [mem_firstInputSet_iff]
    refine ⟨0, (mem_optimalPolicySet_iff).mpr ⟨h0_feas_pol x, ?_⟩, ?_⟩
    · have hwc0 := worstCaseCost_eq_zero_of_paramHorizonCost_eq_zero hcost hd x 0 (h0_cost0 x)
      have hopt_nn := optimalValue_nonneg hreg hcost hd hx
      have hopt_le := (isLeast_optimalValue (Q := Q) (R := R) (P := P) hreg hd_mem.1
        hd_mem.2.1 hx).2 ⟨0, h0_feas_pol x, rfl⟩
      linarith
    · rw [firstInput_of_pos le_rfl]
      ext i; simp [κ, unstackSeq_apply]
  let e₁ : DistSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have he₁_norm : ‖e₁‖ = 1 := by dsimp only [e₁]; rw [norm_fin_one_const]; norm_num
  have hne₁_norm : ‖-e₁‖ = 1 := by rw [norm_neg, he₁_norm]
  have he₁_W : e₁ ∈ W := by rw [Metric.mem_closedBall, dist_zero_right, he₁_norm]
  have hne₁_W : -e₁ ∈ W := by rw [Metric.mem_closedBall, dist_zero_right, hne₁_norm]
  let ν₁ : Measure (DistSpace 1) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac e₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac (-e₁)
  have hν₁_prob : IsProbabilityMeasure ν₁ := ⟨by
    simp only [ν₁, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hν₁_W : ν₁ Wᶜ = 0 := by
    have hW_m : MeasurableSet W := Metric.isClosed_closedBall.measurableSet
    simp [ν₁, Measure.dirac_apply' _ hW_m.compl, he₁_W, hne₁_W]
  have hν₁_int_id : Integrable (id : DistSpace 1 → DistSpace 1) ν₁ :=
    ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  have hν₁_mean : ∫ z, z ∂ν₁ = 0 := by
    have h1 : Integrable (id : DistSpace 1 → DistSpace 1) ((1 / 2 : ℝ≥0∞) • Measure.dirac e₁) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have h2 : Integrable (id : DistSpace 1 → DistSpace 1) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-e₁)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    change ∫ z, id z ∂ν₁ = 0
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp
  have hν₁_zm : ν₁ ∈ zeroMeanMeasures W :=
    mem_zeroMeanMeasures_iff.mpr ⟨hν₁_prob, hν₁_W, hν₁_int_id, hν₁_mean⟩
  have hν₁_lp : MemLp (id : DistSpace 1 → DistSpace 1) 2 ν₁ := by
    refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
    have hW_ae : ∀ᵐ z ∂ν₁, z ∈ W := ae_iff.mpr hν₁_W
    exact hW_ae.mono fun z hz ↦ by
      simpa only [W, Metric.mem_closedBall, dist_zero_right, id_eq] using hz
  have hν₁_cov : secondMomentMatrix ν₁ = 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [secondMomentMatrix_apply, Matrix.one_apply_eq]
    have hf_cont : Continuous fun z : DistSpace 1 ↦ z.ofLp 0 * z.ofLp 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).mul
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
    have h1 : Integrable (fun z : DistSpace 1 ↦ z.ofLp 0 * z.ofLp 0)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac e₁) :=
      (integrable_dirac eNorm_lt_top).smul_measure (by simp)
    have h2 : Integrable (fun z : DistSpace 1 ↦ z.ofLp 0 * z.ofLp 0)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (-e₁)) :=
      (integrable_dirac eNorm_lt_top).smul_measure (by simp)
    change ∫ z : DistSpace 1, z.ofLp 0 * z.ofLp 0 ∂ν₁ = 1
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ hf_cont.stronglyMeasurable,
      integral_dirac' _ _ hf_cont.stronglyMeasurable]
    simp only [e₁, WithLp.ofLp_neg, Pi.neg_apply, mul_neg, neg_neg, mul_one]
    norm_num
  have hd₁_compat : d₁ ∈ compatibleAmbiguityParams W := by
    rw [mem_compatibleAmbiguityParams_iff]
    refine ⟨le_rfl, Matrix.PosDef.one.posSemidef, fun S hS ↦ ?_⟩
    rw [Optimization.gelbrichCovBall_zero_eq_singleton Matrix.PosDef.one.posSemidef] at hS
    rw [Set.mem_singleton_iff.mp hS]
    exact ⟨ν₁, hν₁_zm, hν₁_lp, hν₁_cov⟩
  have hδ0 : worstCaseStageTrace G P d₁ = 0 := by
    rw [worstCaseStageTrace_def]
    have himg : ((fun S ↦ (Gᵀ * P * G * S).trace) ''
        MeasureTheory.gelbrichCovBall d₁.2 d₁.1) = {0} := by
      ext r
      simp only [Set.mem_image, Set.mem_singleton_iff, P, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.trace_zero]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hr ↦ ⟨1,
        MeasureTheory.self_mem_gelbrichCovBall Matrix.PosDef.one.posSemidef le_rfl, hr.symm⟩⟩
    rw [himg, csSup_singleton]
  have hno_mss : ¬ ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ > 0,
      ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W 1, ∀ d ∈ compatibleAmbiguityParams W,
        ∀ μ ∈ infiniteAmbiguitySet W d,
          Integrable (fun w ↦ ‖closedLoopTraj A B G κ d k x w‖ ^ 2) μ ∧
          ∫ w, ‖closedLoopTraj A B G κ d k x w‖ ^ 2 ∂μ ≤
            lam ^ k * c * ‖x‖ ^ 2 + γ * worstCaseStageTrace G P d := by
    rintro ⟨lam, _, c, _, γ, _, hbound⟩
    let μ₁ : Measure (ℕ → DistSpace 1) := Measure.infinitePi fun _ : ℕ ↦ ν₁
    have hμ₁_prob : IsProbabilityMeasure μ₁ :=
      ⟨by
        rw [← Set.pi_univ (Set.univ : Set ℕ),
          @Measure.infinitePi_pi_univ _ _ _ (fun _ ↦ ν₁) (fun _ ↦ hν₁_prob) _
            (fun _ : ℕ ↦ (Set.univ : Set (DistSpace 1))) (fun _ ↦ MeasurableSet.univ)]
        simp [@IsProbabilityMeasure.measure_univ _ _ ν₁ hν₁_prob]⟩
    have hμ₁_eval (k : ℕ) : μ₁.map (fun w : ℕ → DistSpace 1 ↦ w k) = ν₁ :=
      @Measure.infinitePi_map_eval _ _ _ (fun _ ↦ ν₁) (fun _ ↦ hν₁_prob) k
    have hμ₁_mem : μ₁ ∈ infiniteAmbiguitySet W d₁ := by
      rw [mem_infiniteAmbiguitySet_iff]
      refine ⟨hμ₁_prob, ?_, ?_, fun k ↦ ?_⟩
      · have hW_m : MeasurableSet W := Metric.isClosed_closedBall.measurableSet
        rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ ↦ hW_m),
          @Measure.infinitePi_pi_univ _ _ _ (fun _ ↦ ν₁) (fun _ ↦ hν₁_prob) _
            (fun _ ↦ W) (fun _ ↦ hW_m)]
        have : IsProbabilityMeasure ν₁ := hν₁_prob
        have hW1 : ν₁ W = 1 := (prob_compl_eq_zero_iff hW_m).mp hν₁_W
        simp [hW1]
      · exact @ProbabilityTheory.iIndepFun_infinitePi _ _ _ (fun _ ↦ DistSpace 1) _
          (fun _ ↦ ν₁) (fun _ ↦ hν₁_prob) (fun _ w ↦ w) (fun _ ↦ measurable_id)
      · rw [hμ₁_eval k, mem_gelbrichAmbiguitySet_iff, hν₁_cov]
        exact ⟨hν₁_zm, hν₁_lp,
          MeasureTheory.self_mem_gelbrichCovBall Matrix.PosDef.one.posSemidef le_rfl⟩
    have h1 := (hbound 1 0 h0_feas d₁ hd₁_compat μ₁ hμ₁_mem).2
    have htraj1 (w : ℕ → DistSpace 1) : closedLoopTraj A B G κ d₁ 1 0 w = w 0 := by
      rw [closedLoopTraj_succ, closedLoopTraj_zero, closedLoopStep_apply]
      ext i; fin_cases i; simp [A, B, G, κ]
    simp_rw [htraj1] at h1
    have hint_val : ∫ w, ‖w 0‖ ^ 2 ∂μ₁ = 1 := by
      have hf_cont2 : Continuous fun z : DistSpace 1 ↦ ‖z‖ ^ 2 := continuous_norm.pow 2
      have him := integral_map (measurable_pi_apply (X := fun _ : ℕ ↦ DistSpace 1) 0).aemeasurable
        (f := fun z : DistSpace 1 ↦ ‖z‖ ^ 2) hf_cont2.aestronglyMeasurable (μ := μ₁)
      rw [hμ₁_eval 0] at him
      rw [← him]
      have h1a : Integrable (fun z : DistSpace 1 ↦ ‖z‖ ^ 2)
          ((1 / 2 : ℝ≥0∞) • Measure.dirac e₁) :=
        (integrable_dirac eNorm_lt_top).smul_measure (by simp)
      have h2a : Integrable (fun z : DistSpace 1 ↦ ‖z‖ ^ 2)
          ((1 / 2 : ℝ≥0∞) • Measure.dirac (-e₁)) :=
        (integrable_dirac eNorm_lt_top).smul_measure (by simp)
      rw [integral_add_measure h1a h2a, integral_smul_measure, integral_smul_measure,
        integral_dirac' _ _ hf_cont2.stronglyMeasurable,
        integral_dirac' _ _ hf_cont2.stronglyMeasurable,
        he₁_norm, hne₁_norm]
      norm_num
    rw [hint_val, norm_zero, zero_pow two_ne_zero, mul_zero, hδ0, mul_zero, add_zero] at h1
    linarith
  exact ⟨hreg, hcost, Matrix.PosDef.one, hterm, hdet, hκ_law, h0_feas, hd₁_compat, hδ0, hno_mss⟩

/-- End-to-end closed-loop instantiation on the Section 6.1 small-scale benchmark
(`paper.tex:1032-1115`): for every horizon $N \ge 1$, there exists a Borel-measurable DRMPC control
law $\kappa$ simultaneously realizing `theorem_performance`, `theorem_resie`, and `corollary_mss`
on `(exampleA, ..., exampleTrueCov)` with nontrivial feasible initial condition $[1, 1]' \in
\mathcal{X}$ and compatible ambiguity parameter $d = (0.1, 0.01 I_2) \in \mathcal{D}$, even though
no $(P', \mathbb{X}_f')$ satisfies Assumption 3.3 (`DARETerminalCost`). -/
theorem section6_smallScale_closedLoop_guarantees {N : ℕ} (hN : 1 ≤ N) :
    ∃ κ : AmbiguityParam 2 → StateSpace 2 → InputSpace 2,
      IsDRMPCControlLaw exampleA exampleB exampleG exampleQ exampleR exampleP
        exampleZ exampleXf exampleW N κ ∧
      IsRPI exampleA exampleB exampleG exampleZ exampleXf exampleW N κ
        (feasibleSet exampleA exampleB exampleG exampleZ exampleXf exampleW N) ∧
      (∀ x ∈ feasibleSet exampleA exampleB exampleG exampleZ exampleXf exampleW N,
        ∀ d ∈ compatibleAmbiguityParams exampleW, ∀ μ ∈ infiniteAmbiguitySet exampleW d,
          (∀ k : ℕ, Integrable (fun w ↦ stageCost exampleQ exampleR
            (closedLoopTraj exampleA exampleB exampleG κ d k x w)
            (κ d (closedLoopTraj exampleA exampleB exampleG κ d k x w))) μ) ∧
          Filter.limsup (fun k : ℕ ↦ avgClosedLoopCost exampleA exampleB exampleG
            exampleQ exampleR κ k x d μ) Filter.atTop ≤
            worstCaseStageTrace exampleG exampleP d) ∧
      (∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ > 0,
        ∀ k : ℕ, ∀ x ∈ feasibleSet exampleA exampleB exampleG exampleZ exampleXf exampleW N,
          ∀ d ∈ compatibleAmbiguityParams exampleW, ∀ μ ∈ infiniteAmbiguitySet exampleW d,
            Integrable (fun w ↦ stageCost exampleQ exampleR
              (closedLoopTraj exampleA exampleB exampleG κ d k x w)
              (κ d (closedLoopTraj exampleA exampleB exampleG κ d k x w))) μ ∧
            ∫ w, stageCost exampleQ exampleR
              (closedLoopTraj exampleA exampleB exampleG κ d k x w)
              (κ d (closedLoopTraj exampleA exampleB exampleG κ d k x w)) ∂μ ≤
              lam ^ k * c * ‖x‖ ^ 2 + γ * worstCaseStageTrace exampleG exampleP d) ∧
      (∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ > 0,
        ∀ k : ℕ, ∀ x ∈ feasibleSet exampleA exampleB exampleG exampleZ exampleXf exampleW N,
          ∀ d ∈ compatibleAmbiguityParams exampleW, ∀ μ ∈ infiniteAmbiguitySet exampleW d,
            Integrable (fun w ↦ ‖closedLoopTraj exampleA exampleB exampleG κ d k x w‖ ^ 2) μ ∧
            ∫ w, ‖closedLoopTraj exampleA exampleB exampleG κ d k x w‖ ^ 2 ∂μ ≤
              lam ^ k * c * ‖x‖ ^ 2 + γ * worstCaseStageTrace exampleG exampleP d) ∧
      exampleD ∈ compatibleAmbiguityParams exampleW ∧
      (WithLp.toLp 2 ![1, 1] : StateSpace 2) ∈
        feasibleSet exampleA exampleB exampleG exampleZ exampleXf exampleW N ∧
      ¬ ∃ (P' : Matrix (Fin 2) (Fin 2) ℝ) (Xf' : Set (StateSpace 2)),
        DARETerminalCost exampleA exampleB exampleG exampleQ exampleR P' exampleZ Xf'
          exampleW := by
  obtain ⟨_, _, hreg, hcost, hterm, htrack, hcompat, _, hfeas, hno_dare⟩ :=
    section6_smallScale_benchmark (N := N)
  obtain ⟨κ, hκ⟩ := exists_isDRMPCControlLaw (N := N) (A := exampleA) (B := exampleB)
    (G := exampleG) (Q := exampleQ) (R := exampleR) (P := exampleP) hreg hcost
  obtain ⟨hrpi, hperf⟩ := theorem_performance hN hreg hcost hterm hκ
  exact ⟨κ, hκ, hrpi, hperf, theorem_resie hN hreg hcost hterm htrack hκ,
    corollary_mss hN hreg hcost hterm htrack hκ, hcompat, hfeas, hno_dare⟩

/-- End-to-end polyhedral continuity witness (`cor:contV`, `paper.tex:1295-1297`) on the
Section 6.1 small-scale system (`paper.tex:1034-1060`): `exampleW`, `exampleXf`, and `exampleZ`
are convex polyhedra, and `optimalValue` is continuous on the feasible set for every $N \in
\mathbb{N}$. -/
theorem section6_smallScale_polyhedral_continuity {N : ℕ} :
    TauCeti.IsConvexPolyhedron exampleW ∧
      TauCeti.IsConvexPolyhedron exampleXf ∧
      TauCeti.IsConvexPolyhedron exampleZ ∧
      ContinuousOn
        (optimalValue exampleA exampleB exampleG exampleQ exampleR exampleP
          exampleZ exampleXf exampleW N exampleD)
        (feasibleSet exampleA exampleB exampleG exampleZ exampleXf exampleW N) := by
  obtain ⟨_, _, hreg, hcost, _, _, hcompat, _, _, _⟩ :=
    section6_smallScale_benchmark (N := N)
  let p0 : DistSpace 2 →ᴬ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toContinuousAffineMap
  let p1 : DistSpace 2 →ᴬ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousAffineMap
  let cw : DistSpace 2 →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ (DistSpace 2) 1
  have hW_poly : TauCeti.IsConvexPolyhedron exampleW := by
    rw [show exampleW = (({w | (p0 - cw) w ≤ 0} ∩ {w | (-p0 - cw) w ≤ 0}) ∩
        ({w | (p1 - cw) w ≤ 0} ∩ {w | (-p1 - cw) w ≤ 0})) by
      ext w
      simp only [exampleW_def, Set.mem_inter_iff, Set.mem_ofPred_eq,
        ContinuousAffineMap.sub_apply, ContinuousAffineMap.neg_apply,
        ContinuousAffineMap.coe_const, Function.const_apply,
        ContinuousLinearMap.coe_toContinuousAffineMap,
        EuclideanSpace.proj, PiLp.proj_apply, p0, p1, cw]
      constructor
      · rintro ⟨h0, h1⟩
        rcases abs_le.mp h0 with ⟨_, _⟩
        rcases abs_le.mp h1 with ⟨_, _⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩]
    exact ((TauCeti.isConvexPolyhedron_setOf_le (p0 - cw)).inter
        (TauCeti.isConvexPolyhedron_setOf_le (-p0 - cw))).inter
      ((TauCeti.isConvexPolyhedron_setOf_le (p1 - cw)).inter
        (TauCeti.isConvexPolyhedron_setOf_le (-p1 - cw)))
  have hXf_poly : TauCeti.IsConvexPolyhedron exampleXf := by
    rw [exampleXf_def]
    exact TauCeti.isConvexPolyhedron_univ
  let u0 : InputSpace 2 →ᴬ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toContinuousAffineMap
  let u1 : InputSpace 2 →ᴬ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousAffineMap
  let cu : InputSpace 2 →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ (InputSpace 2) 1
  have hU_poly : TauCeti.IsConvexPolyhedron exampleU := by
    rw [show exampleU = (({u | (u0 - cu) u ≤ 0} ∩ {u | (-u0 - cu) u ≤ 0}) ∩
        ({u | (u1 - cu) u ≤ 0} ∩ {u | (-u1) u ≤ 0})) by
      ext u
      simp only [exampleU_def, Set.mem_inter_iff, Set.mem_ofPred_eq,
        ContinuousAffineMap.sub_apply, ContinuousAffineMap.neg_apply,
        ContinuousAffineMap.coe_const, Function.const_apply,
        ContinuousLinearMap.coe_toContinuousAffineMap,
        EuclideanSpace.proj, PiLp.proj_apply, u0, u1, cu]
      constructor
      · rintro ⟨h0, h1, h1nn⟩
        rcases abs_le.mp h0 with ⟨_, _⟩
        rcases abs_le.mp h1 with ⟨_, _⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
          abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩]
    exact ((TauCeti.isConvexPolyhedron_setOf_le (u0 - cu)).inter
        (TauCeti.isConvexPolyhedron_setOf_le (-u0 - cu))).inter
      ((TauCeti.isConvexPolyhedron_setOf_le (u1 - cu)).inter
        (TauCeti.isConvexPolyhedron_setOf_le (-u1)))
  have hZ_poly : TauCeti.IsConvexPolyhedron exampleZ := by
    rw [exampleZ_def, Set.univ_prod]
    exact hU_poly.preimage
      (ContinuousLinearMap.snd ℝ (StateSpace 2) (InputSpace 2)).toContinuousAffineMap
  exact ⟨hW_poly, hXf_poly, hZ_poly,
    continuousOn_optimalValue_of_polyhedral hreg hcost hZ_poly hXf_poly hW_poly exampleD hcompat⟩

end CounterexamplesAndSmallScale

end Papers.arxiv_2309_12758
