module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Zagorowska, Paola Falugi, Edward
   O'Dwyer, Eric C. Kerrigan, "Automatic scenario generation for efficient solution of robust
   optimal control problems", arXiv:2303.08540 (v3), https://arxiv.org/abs/2303.08540, DOI:
   https://doi.org/10.1002/rnc.7038. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08540.ProblemFormulation

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Inexact Local Reduction, Scenario Similarity, and Constraint-Violation Bounds

Formalization of Section 3.5.1 (Definition 3.1, Algorithm 3, Theorem 3.3, Theorem 3.4, and
Equations (20)–(32)) of Zagorowska, Falugi, O'Dwyer, and Kerrigan (`arXiv:2303.08540v3`) under
standard Lean axioms: scenario similarity (`AreSimilarScenarios`), tolerance-filtered inexact local
reduction (`RobustControlProblem.IsInexactLocalReductionSeq` with `finite_H`,
`isRobustToScenarios`, `isRobustSolution_or_exists_similar_of_stationary`), uniform stage-constraint
boundedness (`IsC1Problem.exists_stageConstraint_sub_norm_le_two_mul`), local Lipschitz bounds
(`IsC1Problem.thm_cstrSatisfaction`, `IsC1Problem.thm_cstrSatisfaction_posViolation`,
`IsC1Problem.thm_cstrSatisfaction_horizonCost`, `IsC1Problem.thm_multipleScenarios`,
`IsC1Problem.thm_multipleScenarios_posViolation`), and a non-vacuity witness on
`twoStageBenchmark` (`twoStageBenchmark_inexactLocalReduction_nonvacuity`).

## Formalization notes

1. Algorithm 3 (`\label{alg:LocalReductionInexact}`, `mainArxiv.tex:528–537`) sequentially
   overwrites $\mathbb{H}_{j+1}$ inside the `ForAll` loop, whereas line 510 specifies adjoining the
   worst-case scenario iff it is not similar to any scenario in $\mathbb{H}_j$; we formalize line
   510.
2. Theorem 3.3 (`\label{thm:CstrSatisfaction}`, `mainArxiv.tex:565`) occasionally writes $d_k^i$
   for constant $d^i$ and "identical scenarios" for "similar scenarios"; we use constant $d^i$ and
   `AreSimilarScenarios N (ε_wStar / N) ε_dStar sc₁ sc₂` with $N > 0$.
3. Theorem 3.3's proof (`mainArxiv.tex:631`) bounds $\|z_k^1 - z_k^2\|_2^2 \le 4\varsigma_z^2$
   using $\varsigma_z > 0$ from BIBO boundedness and $\|z_k^i\|_2 \le \|\mathbf{z}^i\|_2 \le
   \varsigma_z$.
-/

public section

namespace Papers.arxiv_2303_08540

open PaperLib Set
open scoped BigOperators Topology ENNReal

/-! ### 1. Scenario Similarity and Stagewise Pythagorean Norm Bounds -/

section ScenarioSimilarity

variable {N n_w n_d : ℕ}

/-- Two scenarios `sc₁ = (w¹, d¹)` and `sc₂ = (w², d²)` are `(ε_w, ε_d)`-similar over horizon `N`
when `(1 / N) * ‖sc₁.w - sc₂.w‖ ^ 2 ≤ ε_w` and `‖sc₁.d - sc₂.d‖ ^ 2 ≤ ε_d`. -/
def AreSimilarScenarios (N : ℕ) (ε_w ε_d : ℝ) (sc₁ sc₂ : Scenario N n_w n_d) : Prop :=
  (1 / (N : ℝ)) * ‖sc₁.w - sc₂.w‖ ^ 2 ≤ ε_w ∧ ‖sc₁.d - sc₂.d‖ ^ 2 ≤ ε_d

/-- Definitional unfolding of `AreSimilarScenarios`. -/
theorem areSimilarScenarios_def (N : ℕ) (ε_w ε_d : ℝ) (sc₁ sc₂ : Scenario N n_w n_d) :
    AreSimilarScenarios N ε_w ε_d sc₁ sc₂ =
      ((1 / (N : ℝ)) * ‖sc₁.w - sc₂.w‖ ^ 2 ≤ ε_w ∧ ‖sc₁.d - sc₂.d‖ ^ 2 ≤ ε_d) := by
  unfold AreSimilarScenarios; rfl

/-- Membership characterization for `AreSimilarScenarios`. -/
@[simp, grind =]
theorem areSimilarScenarios_iff {ε_w ε_d : ℝ} {sc₁ sc₂ : Scenario N n_w n_d} :
    AreSimilarScenarios N ε_w ε_d sc₁ sc₂ ↔
      (1 / (N : ℝ)) * ‖sc₁.w - sc₂.w‖ ^ 2 ≤ ε_w ∧ ‖sc₁.d - sc₂.d‖ ^ 2 ≤ ε_d := by
  rw [areSimilarScenarios_def]

/-- Reflexivity of `AreSimilarScenarios` for nonnegative tolerances. -/
theorem areSimilarScenarios_refl {ε_w ε_d : ℝ} (hεw : 0 ≤ ε_w) (hεd : 0 ≤ ε_d)
    (sc : Scenario N n_w n_d) : AreSimilarScenarios N ε_w ε_d sc sc := by
  rw [areSimilarScenarios_iff]; simp [hεw, hεd]

/-- Symmetry of `AreSimilarScenarios`. -/
theorem AreSimilarScenarios.symm {ε_w ε_d : ℝ} {sc₁ sc₂ : Scenario N n_w n_d}
    (h : AreSimilarScenarios N ε_w ε_d sc₁ sc₂) : AreSimilarScenarios N ε_w ε_d sc₂ sc₁ := by
  rw [areSimilarScenarios_iff] at h ⊢
  rw [norm_sub_rev sc₂.w sc₁.w, norm_sub_rev sc₂.d sc₁.d]; exact h

/-- Monotonicity of `AreSimilarScenarios` in the tolerances `ε_w` and `ε_d`. -/
theorem AreSimilarScenarios.mono {ε_w₁ ε_w₂ ε_d₁ ε_d₂ : ℝ} {sc₁ sc₂ : Scenario N n_w n_d}
    (h : AreSimilarScenarios N ε_w₁ ε_d₁ sc₁ sc₂) (hw : ε_w₁ ≤ ε_w₂) (hd : ε_d₁ ≤ ε_d₂) :
    AreSimilarScenarios N ε_w₂ ε_d₂ sc₁ sc₂ := by
  rw [areSimilarScenarios_iff] at h ⊢; exact ⟨h.1.trans hw, h.2.trans hd⟩

/-- Unnormalized trajectory bound `‖sc₁.w - sc₂.w‖ ^ 2 ≤ ε_wStar` for `0 < N`. -/
theorem AreSimilarScenarios.distTraj_norm_sq_le {ε_wStar ε_dStar : ℝ}
    {sc₁ sc₂ : Scenario N n_w n_d} (hN : 0 < N)
    (hsim : AreSimilarScenarios N (ε_wStar / (N : ℝ)) ε_dStar sc₁ sc₂) :
    ‖sc₁.w - sc₂.w‖ ^ 2 ≤ ε_wStar := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2 := mul_le_mul_of_nonneg_left (areSimilarScenarios_iff.1 hsim).1 hNpos.le
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  calc ‖sc₁.w - sc₂.w‖ ^ 2 = (N : ℝ) * ((1 / (N : ℝ)) * ‖sc₁.w - sc₂.w‖ ^ 2) := by
        field_simp [hNne]
    _ ≤ (N : ℝ) * (ε_wStar / (N : ℝ)) := h2
    _ = ε_wStar := by field_simp [hNne]

/-- Pythagorean stagewise disturbance bound at every stage `k : Fin N`. -/
theorem AreSimilarScenarios.stage_norm_sq_le {ε_wStar ε_dStar : ℝ}
    {sc₁ sc₂ : Scenario N n_w n_d} (hN : 0 < N)
    (hsim : AreSimilarScenarios N (ε_wStar / (N : ℝ)) ε_dStar sc₁ sc₂) (k : Fin N) :
    ‖sc₁.w k - sc₂.w k‖ ^ 2 ≤ ε_wStar :=
  (DistTraj.norm_apply_sq_le (sc₁.w - sc₂.w) k).trans (hsim.distTraj_norm_sq_le hN)

/-- Combined stagewise and constant uncertainty Pythagorean bound at every stage `k : Fin N`. -/
theorem AreSimilarScenarios.stage_add_const_norm_sq_le {ε_wStar ε_dStar : ℝ}
    {sc₁ sc₂ : Scenario N n_w n_d} (hN : 0 < N)
    (hsim : AreSimilarScenarios N (ε_wStar / (N : ℝ)) ε_dStar sc₁ sc₂) (k : Fin N) :
    ‖sc₁.w k - sc₂.w k‖ ^ 2 + ‖sc₁.d - sc₂.d‖ ^ 2 ≤ ε_wStar + ε_dStar :=
  add_le_add (hsim.stage_norm_sq_le hN k) (areSimilarScenarios_iff.1 hsim).2

end ScenarioSimilarity

/-! ### 2. Inexact Local Reduction Algorithm -/

namespace RobustControlProblem

section InexactLocalReduction

variable {N n_x n_u n_w n_d n_q n_r n_g : ℕ}

/-- Iterate sequence `(H, θ, sc)` of the tolerance-filtered inexact local reduction algorithm
(Algorithm 3). -/
structure IsInexactLocalReductionSeq (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)
    (ε_w ε_d : ℝ) (H : ℕ → Set (Scenario N n_w n_d))
    (θ : ℕ → AugmentedParam N n_q n_r) (sc : ℕ → Scenario N n_w n_d) : Prop where
  /-- The initial scenario set `H 0` is finite. -/
  H_zero_finite : (H 0).Finite
  /-- Every interim scenario set `H j` is a subset of `P.uncertaintySet`. -/
  H_subset : ∀ j, H j ⊆ P.uncertaintySet
  /-- Every iterate `θ j` solves the relaxed subproblem `P.toSemiInfiniteProgram (H j)`. -/
  theta_opt : ∀ j, (P.toSemiInfiniteProgram (H j)).IsOptimal (θ j)
  /-- Each candidate `sc (j + 1)` is a worst-case scenario for `θ j` over `P.uncertaintySet`. -/
  sc_worst : ∀ j, P.IsWorstCaseScenario (θ j) (sc (j + 1))
  /-- When `0 < P.gMax (θ j) P.uncertaintySet` and `sc (j + 1)` is not similar to any scenario in
  `H j`, it is inserted into `H (j + 1)`. -/
  H_insert_of_not_similar : ∀ j,
    0 < P.gMax (θ j) P.uncertaintySet →
    (∀ s ∈ H j, ¬ AreSimilarScenarios N ε_w ε_d (sc (j + 1)) s) →
    H (j + 1) = insert (sc (j + 1)) (H j)
  /-- Otherwise, the scenario set remains unchanged. -/
  H_eq_of_stop : ∀ j,
    (P.gMax (θ j) P.uncertaintySet ≤ 0 ∨
      ∃ s ∈ H j, AreSimilarScenarios N ε_w ε_d (sc (j + 1)) s) →
    H (j + 1) = H j

namespace IsInexactLocalReductionSeq

variable {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}
variable {ε_w ε_d : ℝ} {H : ℕ → Set (Scenario N n_w n_d)}
variable {θ : ℕ → AugmentedParam N n_q n_r} {sc : ℕ → Scenario N n_w n_d}

/-- Every interim scenario set `H j` in an inexact local reduction sequence is finite. -/
theorem finite_H (hseq : P.IsInexactLocalReductionSeq ε_w ε_d H θ sc) :
    ∀ j, (H j).Finite
  | 0 => hseq.H_zero_finite
  | j + 1 => by
    by_cases hcond : P.gMax (θ j) P.uncertaintySet ≤ 0 ∨
        ∃ s ∈ H j, AreSimilarScenarios N ε_w ε_d (sc (j + 1)) s
    · rw [hseq.H_eq_of_stop j hcond]; exact hseq.finite_H j
    · push Not at hcond
      rw [hseq.H_insert_of_not_similar j hcond.1 hcond.2]
      exact (hseq.finite_H j).insert (sc (j + 1))

/-- At every iteration `j`, `θ j` is robust to the `(H j).ncard` scenarios in `H j`. -/
theorem isRobustToScenarios (hseq : P.IsInexactLocalReductionSeq ε_w ε_d H θ sc) (j : ℕ) :
    P.IsRobustToScenarios (θ j) (H j) (H j).ncard := by
  rw [isRobustToScenarios_def]
  exact ⟨hseq.finite_H j, rfl,
    (Optimization.SemiInfiniteProgram.isFeasible_iff).2
      (Optimization.SemiInfiniteProgram.isOptimal_iff.1 (hseq.theta_opt j)).1⟩

/-- At any stationary iteration `H (j + 1) = H j`, `θ j` is robust to `H j`, and either `θ j` is
globally robust or `sc (j + 1)` is `(ε_w, ε_d)`-similar to some scenario in `H j`. -/
theorem isRobustSolution_or_exists_similar_of_stationary
    (hseq : P.IsInexactLocalReductionSeq ε_w ε_d H θ sc) {j : ℕ}
    (hstat : H (j + 1) = H j) :
    P.IsRobustToScenarios (θ j) (H j) (H j).ncard ∧
      (P.IsRobustSolution (θ j) ∨ ∃ s ∈ H j, AreSimilarScenarios N ε_w ε_d (sc (j + 1)) s) := by
  refine ⟨hseq.isRobustToScenarios j, ?_⟩
  by_cases hpos : 0 < P.gMax (θ j) P.uncertaintySet
  · right; by_contra hnsim; push Not at hnsim
    have hmem : sc (j + 1) ∈ H j := by
      rw [← hstat, hseq.H_insert_of_not_similar j hpos hnsim]; exact Set.mem_insert _ _
    have hfeas := (isRobustToScenarios_iff.1 (hseq.isRobustToScenarios j)).2.2 (sc (j + 1)) hmem
    have hmax := P.gMax_eq_of_isWorstCaseScenario (hseq.sc_worst j)
    linarith
  · left
    have hle : P.gMax (θ j) P.uncertaintySet ≤ 0 := not_lt.mp hpos
    rw [P.gMax_eq_of_isWorstCaseScenario (hseq.sc_worst j)] at hle
    rw [isRobustSolution_iff]
    exact fun s hs ↦ (isMaxOn_iff.1 (isWorstCaseScenario_iff.1 (hseq.sc_worst j)).2 s hs).trans hle

end IsInexactLocalReductionSeq

end InexactLocalReduction

end RobustControlProblem

/-! ### 3. Boundedness Bound, Local Lipschitz Regularity, and Constraint-Violation Bounds -/

section ConstraintViolationBounds

variable {N n_x n_u n_w n_d n_q n_r n_g : ℕ}

private def mkStageInput (x : Vec n_x) (u : Vec n_u) (w : Vec n_w) (d : Vec n_d) :
    StageInput n_x n_u n_w n_d :=
  WithLp.toLp 2 (WithLp.toLp 2 (x, u), WithLp.toLp 2 (w, d))

private lemma norm_le_of_sq_le_sq {E : Type*} [SeminormedAddGroup E] {x : E} {r : ℝ}
    (hr : 0 ≤ r) (h : ‖x‖ ^ 2 ≤ r ^ 2) : ‖x‖ ≤ r := by
  rwa [sq_le_sq, abs_of_nonneg (norm_nonneg x), abs_of_nonneg hr] at h

private lemma norm_sq_le_sq_of_le {E : Type*} [SeminormedAddGroup E] {x : E} {r : ℝ}
    (h : ‖x‖ ≤ r) : ‖x‖ ^ 2 ≤ r ^ 2 :=
  sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg x),
    abs_of_nonneg ((norm_nonneg x).trans h)]; exact h)

private lemma sq_le_mul_sq_of_le {a L b : ℝ} (ha : 0 ≤ a) (h : a ≤ L * b) :
    a ^ 2 ≤ L ^ 2 * b ^ 2 := by
  have hmul := mul_self_le_mul_self ha h
  linarith [sq a, show L ^ 2 * b ^ 2 = (L * b) * (L * b) by ring]

private lemma vec_abs_apply_le_norm {n : ℕ} (v : Vec n) (i : Fin n) : |v i| ≤ ‖v‖ := by
  have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [Real.norm_eq_abs] using
      Finset.single_le_sum (fun j _ ↦ sq_nonneg |v j|) (Finset.mem_univ i)
  rwa [sq_le_sq, abs_of_nonneg (abs_nonneg _), abs_of_nonneg (norm_nonneg _)] at hsq

private lemma exists_bibo_bound {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g}
    (hC1 : P.IsC1Problem) (qr : PolicyParam N n_q n_r) {ς_w : ℝ} (hςw : 0 < ς_w) :
    ∃ ς_z > 0, ∀ sc : Scenario N n_w n_d, ‖sc‖ ≤ ς_w → ‖P.rollout qr sc‖ ≤ ς_z := by
  have hcont : Continuous (fun sc : Scenario N n_w n_d ↦ ‖P.rollout qr sc‖) :=
    continuous_norm.comp (hC1.continuous_rollout.comp (continuous_const.prodMk continuous_id))
  obtain ⟨sc₀, _, hmax⟩ := (isCompact_closedBall (0 : Scenario N n_w n_d) ς_w).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hςw.le⟩ hcont.continuousOn
  refine ⟨max 1 ‖P.rollout qr sc₀‖, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun sc hsc ↦ ?_⟩
  exact (isMaxOn_iff.1 hmax sc (by simpa [Metric.mem_closedBall, dist_zero_right] using hsc)).trans
    (le_max_right _ _)

private lemma mkStageInput_mem_closedBall (z : SystemTraj N n_x n_u)
    (sc : Scenario N n_w n_d) (k : Fin N) {ς_z ς_w : ℝ} (hςz : 0 ≤ ς_z) (hςw : 0 ≤ ς_w)
    (hz : ‖z‖ ≤ ς_z) (hsc : ‖sc‖ ≤ ς_w) :
    mkStageInput (z.x k.castSucc) (z.u k) (sc.w k) sc.d ∈
      Metric.closedBall (0 : StageInput n_x n_u n_w n_d) (ς_z + ς_w) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  refine norm_le_of_sq_le_sq (by linarith) ?_
  rw [StageInput.norm_sq_eq]
  change (‖z.x k.castSucc‖ ^ 2 + ‖z.u k‖ ^ 2) + (‖sc.w k‖ ^ 2 + ‖sc.d‖ ^ 2) ≤ (ς_z + ς_w) ^ 2
  have h1 := (SystemTraj.norm_stage_sq_le z k).trans (norm_sq_le_sq_of_le hz)
  have hsc_sq : ‖sc.w‖ ^ 2 + ‖sc.d‖ ^ 2 ≤ ς_w ^ 2 :=
    (Scenario.norm_sq_eq sc).symm.trans_le (norm_sq_le_sq_of_le hsc)
  have h2 := (add_le_add_left (DistTraj.norm_apply_sq_le sc.w k) _).trans hsc_sq
  nlinarith

private lemma pair_mem_closedBall (z : SystemTraj N n_x n_u) (sc : Scenario N n_w n_d)
    {ς_z ς_w : ℝ} (hςz : 0 ≤ ς_z) (hςw : 0 ≤ ς_w) (hz : ‖z‖ ≤ ς_z) (hsc : ‖sc‖ ≤ ς_w) :
    WithLp.toLp 2 (z, sc) ∈
      Metric.closedBall (0 : WithLp 2 (SystemTraj N n_x n_u × Scenario N n_w n_d)) (ς_z + ς_w) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  refine norm_le_of_sq_le_sq (by linarith) ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖z‖ ^ 2 + ‖sc‖ ^ 2 ≤ (ς_z + ς_w) ^ 2
  have h1 := norm_sq_le_sq_of_le hz; have h2 := norm_sq_le_sq_of_le hsc; nlinarith

private lemma stage_pair_norm_sub_sq_le (z₁ z₂ : SystemTraj N n_x n_u) (k : Fin N)
    {ς_z : ℝ} (hςz : 0 ≤ ς_z) (hz₁ : ‖z₁‖ ≤ ς_z) (hz₂ : ‖z₂‖ ≤ ς_z) :
    ‖z₁.x k.castSucc - z₂.x k.castSucc‖ ^ 2 + ‖z₁.u k - z₂.u k‖ ^ 2 ≤ 4 * ς_z ^ 2 := by
  let p₁ : WithLp 2 (Vec n_x × Vec n_u) := WithLp.toLp 2 (z₁.x k.castSucc, z₁.u k)
  let p₂ : WithLp 2 (Vec n_x × Vec n_u) := WithLp.toLp 2 (z₂.x k.castSucc, z₂.u k)
  have hp₁ : ‖p₁‖ ≤ ς_z := norm_le_of_sq_le_sq hςz <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact (SystemTraj.norm_stage_sq_le z₁ k).trans (norm_sq_le_sq_of_le hz₁)
  have hp₂ : ‖p₂‖ ≤ ς_z := norm_le_of_sq_le_sq hςz <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact (SystemTraj.norm_stage_sq_le z₂ k).trans (norm_sq_le_sq_of_le hz₂)
  have hsq := norm_sq_le_sq_of_le
    ((norm_sub_le p₁ p₂).trans ((add_le_add hp₁ hp₂).trans_eq (two_mul ς_z).symm))
  rw [WithLp.prod_norm_sq_eq_of_L2] at hsq
  change ‖z₁.x k.castSucc - z₂.x k.castSucc‖ ^ 2 + ‖z₁.u k - z₂.u k‖ ^ 2 ≤ (2 * ς_z) ^ 2 at hsq
  nlinarith

namespace RobustControlProblem

/-- Uniform stage-constraint difference bound (`2 * M`) over `P.uncertaintySet` under `IsC1Problem`
and `IsCompactUncertainty`. -/
theorem IsC1Problem.exists_stageConstraint_sub_norm_le_two_mul
    {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g} (hC1 : P.IsC1Problem)
    (hU : P.IsCompactUncertainty) (qr : PolicyParam N n_q n_r) (k : Fin N) :
    ∃ M ≥ 0, ∀ sc₁ ∈ P.uncertaintySet, ∀ sc₂ ∈ P.uncertaintySet,
      ‖P.stageConstraint k ((P.rollout qr sc₁).x k.castSucc) ((P.rollout qr sc₁).u k)
          (sc₁.w k) sc₁.d -
        P.stageConstraint k ((P.rollout qr sc₂).x k.castSucc) ((P.rollout qr sc₂).u k)
          (sc₂.w k) sc₂.d‖ ≤ 2 * M := by
  let f : Scenario N n_w n_d → Vec n_g := fun sc ↦
    P.stageConstraint k ((P.rollout qr sc).x k.castSucc) ((P.rollout qr sc).u k) (sc.w k) sc.d
  have hroll : ContDiff ℝ 1 (fun sc : Scenario N n_w n_d ↦ P.rollout qr sc) :=
    hC1.contDiff_rollout.comp (contDiff_withLp_prodMk contDiff_const contDiff_id)
  have hf_cont : Continuous f :=
    (hC1.contDiff_stageConstraint_comp k
      ((contDiff_piLp_apply 2 (i := k.castSucc)).comp (SystemTraj.contDiff_x.comp hroll))
      ((contDiff_piLp_apply 2 (i := k)).comp (SystemTraj.contDiff_u.comp hroll))
      ((contDiff_piLp_apply 2 (i := k)).comp Scenario.contDiff_w)
      Scenario.contDiff_d).continuous
  have hbdd : BddAbove ((fun sc ↦ ‖f sc‖) '' P.uncertaintySet) :=
    (hU.isCompact_uncertaintySet.image (continuous_norm.comp hf_cont)).bddAbove
  let M : ℝ := max 0 (sSup ((fun sc ↦ ‖f sc‖) '' P.uncertaintySet))
  have hleM : ∀ sc ∈ P.uncertaintySet, ‖f sc‖ ≤ M := fun sc hsc ↦
    (le_csSup hbdd (mem_image_of_mem _ hsc)).trans (le_max_right 0 _)
  exact ⟨M, le_max_left 0 _, fun sc₁ hsc₁ sc₂ hsc₂ ↦
    (norm_sub_le (f sc₁) (f sc₂)).trans
      ((add_le_add (hleM sc₁ hsc₁) (hleM sc₂ hsc₂)).trans_eq (two_mul M).symm)⟩

/-- Under `P.IsC1Problem`, `g_k` is globally Lipschitz on `Metric.closedBall 0 R`. -/
theorem IsC1Problem.exists_lipschitzOnWith_stageConstraint
    {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g} (hC1 : P.IsC1Problem)
    (k : Fin N) (R : ℝ) :
    ∃ L : NNReal, LipschitzOnWith L
      (fun v : StageInput n_x n_u n_w n_d ↦ P.stageConstraint k v.x v.u v.w v.d)
      (Metric.closedBall 0 R) :=
  ((hC1.contDiff_stageConstraint k).locallyLipschitz.locallyLipschitzOn
      (s := Metric.closedBall 0 R)).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 R)

/-- Under `P.IsC1Problem`, `P.horizonCost` is globally Lipschitz on `Metric.closedBall 0 R`. -/
theorem IsC1Problem.exists_lipschitzOnWith_horizonCost
    {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g} (hC1 : P.IsC1Problem) (R : ℝ) :
    ∃ L : NNReal, LipschitzOnWith L
      (fun p : WithLp 2 (SystemTraj N n_x n_u × Scenario N n_w n_d) ↦
        P.horizonCost p.ofLp.1 p.ofLp.2)
      (Metric.closedBall 0 R) :=
  (hC1.contDiff_horizonCost.locallyLipschitz.locallyLipschitzOn).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 R)

private theorem thm_cstrSatisfaction_of_lipschitz
    (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g) (k : Fin N)
    {z₁ z₂ : SystemTraj N n_x n_u} {sc₁ sc₂ : Scenario N n_w n_d}
    {L ς_z ε_wStar ε_dStar : ℝ} (hN : 0 < N) (hςz : 0 ≤ ς_z)
    (hz₁ : ‖z₁‖ ≤ ς_z) (hz₂ : ‖z₂‖ ≤ ς_z)
    (hsim : AreSimilarScenarios N (ε_wStar / (N : ℝ)) ε_dStar sc₁ sc₂)
    (hlip : ‖P.stageConstraint k (z₁.x k.castSucc) (z₁.u k) (sc₁.w k) sc₁.d -
        P.stageConstraint k (z₂.x k.castSucc) (z₂.u k) (sc₂.w k) sc₂.d‖ ≤
      L * ‖mkStageInput (z₁.x k.castSucc) (z₁.u k) (sc₁.w k) sc₁.d -
        mkStageInput (z₂.x k.castSucc) (z₂.u k) (sc₂.w k) sc₂.d‖) :
    ‖P.stageConstraint k (z₁.x k.castSucc) (z₁.u k) (sc₁.w k) sc₁.d -
      P.stageConstraint k (z₂.x k.castSucc) (z₂.u k) (sc₂.w k) sc₂.d‖ ^ 2 ≤
    L ^ 2 * (ε_wStar + ε_dStar + 4 * ς_z ^ 2) := by
  have hsq_lip := sq_le_mul_sq_of_le (norm_nonneg _) hlip
  have hin : ‖mkStageInput (z₁.x k.castSucc) (z₁.u k) (sc₁.w k) sc₁.d -
      mkStageInput (z₂.x k.castSucc) (z₂.u k) (sc₂.w k) sc₂.d‖ ^ 2 ≤
      ε_wStar + ε_dStar + 4 * ς_z ^ 2 := by
    rw [StageInput.norm_sq_eq]
    change (‖z₁.x k.castSucc - z₂.x k.castSucc‖ ^ 2 + ‖z₁.u k - z₂.u k‖ ^ 2) +
      (‖sc₁.w k - sc₂.w k‖ ^ 2 + ‖sc₁.d - sc₂.d‖ ^ 2) ≤ ε_wStar + ε_dStar + 4 * ς_z ^ 2
    have h1 := stage_pair_norm_sub_sq_le z₁ z₂ k hςz hz₁ hz₂
    have h2 := hsim.stage_add_const_norm_sq_le hN k
    linarith
  exact hsq_lip.trans (mul_le_mul_of_nonneg_left hin (sq_nonneg L))

/-- Quadratic stage-constraint bound for similar scenarios under `P.IsC1Problem` (Theorem 3.3). -/
theorem IsC1Problem.thm_cstrSatisfaction
    {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g} (hC1 : P.IsC1Problem)
    (hN : 0 < N) {ς_w : ℝ} (hςw : 0 < ς_w) (qr : PolicyParam N n_q n_r) (k : Fin N) :
    ∃ ς_z > 0, (∀ sc : Scenario N n_w n_d, ‖sc‖ ≤ ς_w → ‖P.rollout qr sc‖ ≤ ς_z) ∧
      ∃ L : NNReal,
        LipschitzOnWith L
          (fun v : StageInput n_x n_u n_w n_d ↦ P.stageConstraint k v.x v.u v.w v.d)
          (Metric.closedBall 0 (ς_z + ς_w)) ∧
        ∀ (sc₁ sc₂ : Scenario N n_w n_d) (ε_wStar ε_dStar : ℝ),
          ‖sc₁‖ ≤ ς_w → ‖sc₂‖ ≤ ς_w →
          AreSimilarScenarios N (ε_wStar / (N : ℝ)) ε_dStar sc₁ sc₂ →
          ‖P.stageConstraint k ((P.rollout qr sc₁).x k.castSucc) ((P.rollout qr sc₁).u k)
              (sc₁.w k) sc₁.d -
            P.stageConstraint k ((P.rollout qr sc₂).x k.castSucc) ((P.rollout qr sc₂).u k)
              (sc₂.w k) sc₂.d‖ ^ 2 ≤
          (L : ℝ) ^ 2 * (ε_wStar + ε_dStar + 4 * ς_z ^ 2) := by
  obtain ⟨ς_z, hςz, hbibo⟩ := exists_bibo_bound hC1 qr hςw
  obtain ⟨K, hK⟩ := hC1.exists_lipschitzOnWith_stageConstraint k (ς_z + ς_w)
  refine ⟨ς_z, hςz, hbibo, K, hK, fun sc₁ sc₂ ε_wStar ε_dStar hsc₁ hsc₂ hsim ↦ ?_⟩
  have hlip := hK.norm_sub_le
    (mkStageInput_mem_closedBall (P.rollout qr sc₁) sc₁ k (hςz := hςz.le) (hςw := hςw.le)
      (hbibo sc₁ hsc₁) hsc₁)
    (mkStageInput_mem_closedBall (P.rollout qr sc₂) sc₂ k (hςz := hςz.le) (hςw := hςw.le)
      (hbibo sc₂ hsc₂) hsc₂)
  exact P.thm_cstrSatisfaction_of_lipschitz k hN hςz.le (hbibo sc₁ hsc₁) (hbibo sc₂ hsc₂)
    hsim hlip

/-- Positive constraint-violation corollary of `thm_cstrSatisfaction` for component `h : Fin n_g`.
-/
theorem IsC1Problem.thm_cstrSatisfaction_posViolation
    {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g} (hC1 : P.IsC1Problem)
    (hN : 0 < N) {ς_w : ℝ} (hςw : 0 < ς_w) (qr : PolicyParam N n_q n_r)
    (k : Fin N) (h : Fin n_g) :
    ∃ ς_z > 0, (∀ sc : Scenario N n_w n_d, ‖sc‖ ≤ ς_w → ‖P.rollout qr sc‖ ≤ ς_z) ∧
      ∃ L : NNReal,
        LipschitzOnWith L
          (fun v : StageInput n_x n_u n_w n_d ↦ P.stageConstraint k v.x v.u v.w v.d)
          (Metric.closedBall 0 (ς_z + ς_w)) ∧
        ∀ (sc₁ sc₂ : Scenario N n_w n_d) (ε_wStar ε_dStar : ℝ),
          ‖sc₁‖ ≤ ς_w → ‖sc₂‖ ≤ ς_w →
          AreSimilarScenarios N (ε_wStar / (N : ℝ)) ε_dStar sc₁ sc₂ →
          P.stageConstraint k ((P.rollout qr sc₁).x k.castSucc) ((P.rollout qr sc₁).u k)
            (sc₁.w k) sc₁.d h ≤ 0 →
          (max 0 (P.stageConstraint k ((P.rollout qr sc₂).x k.castSucc) ((P.rollout qr sc₂).u k)
            (sc₂.w k) sc₂.d h)) ^ 2 ≤
          (L : ℝ) ^ 2 * (ε_wStar + ε_dStar + 4 * ς_z ^ 2) := by
  obtain ⟨ς_z, hςz, hbibo, L, hL, hbound⟩ := hC1.thm_cstrSatisfaction hN hςw qr k
  refine ⟨ς_z, hςz, hbibo, L, hL, fun sc₁ sc₂ ε_wStar ε_dStar hsc₁ hsc₂ hsim hfeas₁ ↦ ?_⟩
  let v₁ := P.stageConstraint k ((P.rollout qr sc₁).x k.castSucc) ((P.rollout qr sc₁).u k)
    (sc₁.w k) sc₁.d
  let v₂ := P.stageConstraint k ((P.rollout qr sc₂).x k.castSucc) ((P.rollout qr sc₂).u k)
    (sc₂.w k) sc₂.d
  have hpos_le : max 0 (v₂ h) ≤ ‖v₁ - v₂‖ := by
    by_cases hv₂ : v₂ h ≤ 0
    · rw [max_eq_left hv₂]; exact norm_nonneg _
    · push Not at hv₂; rw [max_eq_right hv₂.le]
      have hsub : v₂ h ≤ |(v₁ - v₂) h| :=
        (by linarith : v₂ h ≤ v₂ h - v₁ h).trans
          ((abs_sub_comm (v₁ h) (v₂ h)) ▸ le_abs_self (v₂ h - v₁ h))
      exact hsub.trans (vec_abs_apply_le_norm (v₁ - v₂) h)
  have hsq : (max 0 (v₂ h)) ^ 2 ≤ ‖v₁ - v₂‖ ^ 2 := by
    simpa only [sq] using mul_self_le_mul_self (le_max_left 0 _) hpos_le
  exact hsq.trans (hbound sc₁ sc₂ ε_wStar ε_dStar hsc₁ hsc₂ hsim)

private theorem thm_cstrSatisfaction_horizonCost_of_lipschitz
    (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)
    {z₁ z₂ : SystemTraj N n_x n_u} {sc₁ sc₂ : Scenario N n_w n_d}
    {L ς_z ε_wStar ε_dStar : ℝ} (hN : 0 < N)
    (hz₁ : ‖z₁‖ ≤ ς_z) (hz₂ : ‖z₂‖ ≤ ς_z)
    (hsim : AreSimilarScenarios N (ε_wStar / (N : ℝ)) ε_dStar sc₁ sc₂)
    (hlip : |P.horizonCost z₁ sc₁ - P.horizonCost z₂ sc₂| ≤
      L * ‖WithLp.toLp 2 (z₁, sc₁) - WithLp.toLp 2 (z₂, sc₂)‖) :
    |P.horizonCost z₁ sc₁ - P.horizonCost z₂ sc₂| ^ 2 ≤
    L ^ 2 * (ε_wStar + ε_dStar + 4 * ς_z ^ 2) := by
  have hsq_lip := sq_le_mul_sq_of_le (abs_nonneg _) hlip
  have hz_diff : ‖z₁ - z₂‖ ^ 2 ≤ 4 * ς_z ^ 2 := by
    have hsq := norm_sq_le_sq_of_le
      ((norm_sub_le z₁ z₂).trans ((add_le_add hz₁ hz₂).trans_eq (two_mul ς_z).symm))
    nlinarith
  have hsc_diff : ‖sc₁ - sc₂‖ ^ 2 ≤ ε_wStar + ε_dStar := by
    rw [Scenario.norm_sq_eq, Scenario.sub_w, Scenario.sub_d]
    exact add_le_add (hsim.distTraj_norm_sq_le hN) (areSimilarScenarios_iff.1 hsim).2
  have hin : ‖WithLp.toLp 2 (z₁, sc₁) - WithLp.toLp 2 (z₂, sc₂)‖ ^ 2 ≤
      ε_wStar + ε_dStar + 4 * ς_z ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖z₁ - z₂‖ ^ 2 + ‖sc₁ - sc₂‖ ^ 2 ≤ ε_wStar + ε_dStar + 4 * ς_z ^ 2; linarith
  exact hsq_lip.trans (mul_le_mul_of_nonneg_left hin (sq_nonneg L))

/-- Horizon-cost analogue of `thm_cstrSatisfaction` under `P.IsC1Problem`. -/
theorem IsC1Problem.thm_cstrSatisfaction_horizonCost
    {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g} (hC1 : P.IsC1Problem)
    (hN : 0 < N) {ς_w : ℝ} (hςw : 0 < ς_w) (qr : PolicyParam N n_q n_r) :
    ∃ ς_z > 0, (∀ sc : Scenario N n_w n_d, ‖sc‖ ≤ ς_w → ‖P.rollout qr sc‖ ≤ ς_z) ∧
      ∃ L : NNReal,
        LipschitzOnWith L
          (fun p : WithLp 2 (SystemTraj N n_x n_u × Scenario N n_w n_d) ↦
            P.horizonCost p.ofLp.1 p.ofLp.2)
          (Metric.closedBall 0 (ς_z + ς_w)) ∧
        ∀ (sc₁ sc₂ : Scenario N n_w n_d) (ε_wStar ε_dStar : ℝ),
          ‖sc₁‖ ≤ ς_w → ‖sc₂‖ ≤ ς_w →
          AreSimilarScenarios N (ε_wStar / (N : ℝ)) ε_dStar sc₁ sc₂ →
          |P.horizonCost (P.rollout qr sc₁) sc₁ - P.horizonCost (P.rollout qr sc₂) sc₂| ^ 2 ≤
          (L : ℝ) ^ 2 * (ε_wStar + ε_dStar + 4 * ς_z ^ 2) := by
  obtain ⟨ς_z, hςz, hbibo⟩ := exists_bibo_bound hC1 qr hςw
  obtain ⟨K, hK⟩ := hC1.exists_lipschitzOnWith_horizonCost (ς_z + ς_w)
  refine ⟨ς_z, hςz, hbibo, K, hK, fun sc₁ sc₂ ε_wStar ε_dStar hsc₁ hsc₂ hsim ↦ ?_⟩
  have hlip : |P.horizonCost (P.rollout qr sc₁) sc₁ - P.horizonCost (P.rollout qr sc₂) sc₂| ≤
      (K : ℝ) *
        ‖WithLp.toLp 2 (P.rollout qr sc₁, sc₁) - WithLp.toLp 2 (P.rollout qr sc₂, sc₂)‖ := by
    simpa only [Real.norm_eq_abs] using hK.norm_sub_le
      (pair_mem_closedBall (P.rollout qr sc₁) sc₁ (hςz := hςz.le) (hςw := hςw.le)
        (hbibo sc₁ hsc₁) hsc₁)
      (pair_mem_closedBall (P.rollout qr sc₂) sc₂ (hςz := hςz.le) (hςw := hςw.le)
        (hbibo sc₂ hsc₂) hsc₂)
  exact P.thm_cstrSatisfaction_horizonCost_of_lipschitz hN (hbibo sc₁ hsc₁)
    (hbibo sc₂ hsc₂) hsim hlip

end RobustControlProblem

end ConstraintViolationBounds

/-! ### 4. Multiple-Scenario Constraint-Violation Bound -/

section MultipleScenarios

variable {N n_x n_u n_w n_d n_q n_r n_g : ℕ}

/-- Maximum squared disturbance-trajectory distance from `H` to `sc_star`. -/
noncomputable def maxDistTrajSq (H : Finset (Scenario N n_w n_d)) (hH : H.Nonempty)
    (sc_star : Scenario N n_w n_d) : ℝ :=
  H.sup' hH fun sc ↦ ‖sc.w - sc_star.w‖ ^ 2

/-- Definitional unfolding of `maxDistTrajSq`. -/
theorem maxDistTrajSq_def (H : Finset (Scenario N n_w n_d)) (hH : H.Nonempty)
    (sc_star : Scenario N n_w n_d) :
    maxDistTrajSq H hH sc_star = H.sup' hH fun sc ↦ ‖sc.w - sc_star.w‖ ^ 2 := by
  unfold maxDistTrajSq; rfl

/-- Maximum squared constant-uncertainty distance from `H` to `sc_star`. -/
noncomputable def maxConstDistSq (H : Finset (Scenario N n_w n_d)) (hH : H.Nonempty)
    (sc_star : Scenario N n_w n_d) : ℝ :=
  H.sup' hH fun sc ↦ ‖sc.d - sc_star.d‖ ^ 2

/-- Definitional unfolding of `maxConstDistSq`. -/
theorem maxConstDistSq_def (H : Finset (Scenario N n_w n_d)) (hH : H.Nonempty)
    (sc_star : Scenario N n_w n_d) :
    maxConstDistSq H hH sc_star = H.sup' hH fun sc ↦ ‖sc.d - sc_star.d‖ ^ 2 := by
  unfold maxConstDistSq; rfl

/-- Every scenario in `H` is similar to `sc_star` with tolerances `maxDistTrajSq H hH sc_star / N`
and `maxConstDistSq H hH sc_star` when `0 < N`. -/
theorem areSimilarScenarios_of_mem_maxDist {H : Finset (Scenario N n_w n_d)} (hH : H.Nonempty)
    {sc sc_star : Scenario N n_w n_d} (hN : 0 < N) (hsc : sc ∈ H) :
    AreSimilarScenarios N (maxDistTrajSq H hH sc_star / (N : ℝ))
      (maxConstDistSq H hH sc_star) sc sc_star := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [areSimilarScenarios_iff]
  refine ⟨?_, Finset.le_sup' (f := fun s : Scenario N n_w n_d ↦ ‖s.d - sc_star.d‖ ^ 2) hsc⟩
  have hw : ‖sc.w - sc_star.w‖ ^ 2 ≤ maxDistTrajSq H hH sc_star :=
    Finset.le_sup' (f := fun s : Scenario N n_w n_d ↦ ‖s.w - sc_star.w‖ ^ 2) hsc
  calc (1 / (N : ℝ)) * ‖sc.w - sc_star.w‖ ^ 2 = ‖sc.w - sc_star.w‖ ^ 2 / (N : ℝ) := by ring
    _ ≤ maxDistTrajSq H hH sc_star / (N : ℝ) := div_le_div_of_nonneg_right hw hNpos.le

namespace RobustControlProblem

/-- Multiple-scenario quadratic stage-constraint bound under `P.IsC1Problem` (Theorem 3.4). -/
theorem IsC1Problem.thm_multipleScenarios
    {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g} (hC1 : P.IsC1Problem)
    (hN : 0 < N) {ς_w : ℝ} (hςw : 0 < ς_w) (qr : PolicyParam N n_q n_r) (k : Fin N)
    {H : Finset (Scenario N n_w n_d)} (hH : H.Nonempty) {sc_star : Scenario N n_w n_d}
    (hH_norm : ∀ sc ∈ H, ‖sc‖ ≤ ς_w) (hstar_norm : ‖sc_star‖ ≤ ς_w) :
    ∃ ς_z > 0, (∀ sc : Scenario N n_w n_d, ‖sc‖ ≤ ς_w → ‖P.rollout qr sc‖ ≤ ς_z) ∧
      ∃ L : NNReal,
        LipschitzOnWith L
          (fun v : StageInput n_x n_u n_w n_d ↦ P.stageConstraint k v.x v.u v.w v.d)
          (Metric.closedBall 0 (ς_z + ς_w)) ∧
        ∀ sc ∈ H,
          ‖P.stageConstraint k ((P.rollout qr sc).x k.castSucc) ((P.rollout qr sc).u k)
              (sc.w k) sc.d -
            P.stageConstraint k ((P.rollout qr sc_star).x k.castSucc) ((P.rollout qr sc_star).u k)
              (sc_star.w k) sc_star.d‖ ^ 2 ≤
          (L : ℝ) ^ 2 *
            (maxDistTrajSq H hH sc_star + maxConstDistSq H hH sc_star + 4 * ς_z ^ 2) := by
  obtain ⟨ς_z, hςz, hbibo, L, hL, hbound⟩ := hC1.thm_cstrSatisfaction hN hςw qr k
  exact ⟨ς_z, hςz, hbibo, L, hL, fun sc hsc ↦
    hbound sc sc_star (maxDistTrajSq H hH sc_star) (maxConstDistSq H hH sc_star)
      (hH_norm sc hsc) hstar_norm (areSimilarScenarios_of_mem_maxDist hH hN hsc)⟩

/-- Positive constraint-violation corollary of `thm_multipleScenarios` for component `h : Fin n_g`.
-/
theorem IsC1Problem.thm_multipleScenarios_posViolation
    {P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g} (hC1 : P.IsC1Problem)
    (hN : 0 < N) {ς_w : ℝ} (hςw : 0 < ς_w) (qr : PolicyParam N n_q n_r)
    (k : Fin N) (h : Fin n_g)
    {H : Finset (Scenario N n_w n_d)} (hH : H.Nonempty) {sc_star : Scenario N n_w n_d}
    (hH_norm : ∀ sc ∈ H, ‖sc‖ ≤ ς_w) (hstar_norm : ‖sc_star‖ ≤ ς_w)
    (hH_feas : ∀ sc ∈ H,
      P.stageConstraint k ((P.rollout qr sc).x k.castSucc) ((P.rollout qr sc).u k)
        (sc.w k) sc.d h ≤ 0) :
    ∃ ς_z > 0, (∀ sc : Scenario N n_w n_d, ‖sc‖ ≤ ς_w → ‖P.rollout qr sc‖ ≤ ς_z) ∧
      ∃ L : NNReal,
        LipschitzOnWith L
          (fun v : StageInput n_x n_u n_w n_d ↦ P.stageConstraint k v.x v.u v.w v.d)
          (Metric.closedBall 0 (ς_z + ς_w)) ∧
        (max 0 (P.stageConstraint k ((P.rollout qr sc_star).x k.castSucc)
          ((P.rollout qr sc_star).u k) (sc_star.w k) sc_star.d h)) ^ 2 ≤
        (L : ℝ) ^ 2 *
          (maxDistTrajSq H hH sc_star + maxConstDistSq H hH sc_star + 4 * ς_z ^ 2) := by
  obtain ⟨ς_z, hςz, hbibo, L, hL, hbound⟩ := hC1.thm_cstrSatisfaction_posViolation hN hςw qr k h
  obtain ⟨sc₀, hsc₀⟩ := id hH
  exact ⟨ς_z, hςz, hbibo, L, hL,
    hbound sc₀ sc_star (maxDistTrajSq H hH sc_star) (maxConstDistSq H hH sc_star)
      (hH_norm sc₀ hsc₀) hstar_norm (areSimilarScenarios_of_mem_maxDist hH hN hsc₀)
      (hH_feas sc₀ hsc₀)⟩

end RobustControlProblem

end MultipleScenarios

/-! ### 5. Concrete Non-Vacuity Instantiation on `twoStageBenchmark` -/

section BenchmarkInstantiation

/-- Concrete scalar-entry vector in `Vec 1` for benchmark instantiations. -/
def benchmarkVec1 (a : ℝ) : Vec 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ a

/-- Definitional unfolding of `benchmarkVec1`. -/
theorem benchmarkVec1_def (a : ℝ) : benchmarkVec1 a = WithLp.toLp 2 (fun _ : Fin 1 ↦ a) := by
  unfold benchmarkVec1; rfl

/-- Concrete two-stage scenario `((w₀, w₁), d)` in `Scenario 2 1 1`. -/
def benchmarkScenario (w₀ w₁ d : ℝ) : Scenario 2 1 1 :=
  Scenario.mk' (WithLp.toLp 2 ![benchmarkVec1 w₀, benchmarkVec1 w₁]) (benchmarkVec1 d)

/-- Definitional unfolding of `benchmarkScenario`. -/
theorem benchmarkScenario_def (w₀ w₁ d : ℝ) :
    benchmarkScenario w₀ w₁ d =
      Scenario.mk' (WithLp.toLp 2 ![benchmarkVec1 w₀, benchmarkVec1 w₁]) (benchmarkVec1 d) := by
  unfold benchmarkScenario; rfl

private lemma benchmarkScenario_norm_le_two {w₀ w₁ d : ℝ}
    (hw₀ : |w₀| ≤ 1) (hw₁ : |w₁| ≤ 1) (hd : |d| ≤ 1) :
    ‖benchmarkScenario w₀ w₁ d‖ ≤ 2 := by
  refine norm_le_of_sq_le_sq (by norm_num) ?_
  rw [Scenario.norm_sq_eq, DistTraj.norm_sq_eq, Fin.sum_univ_two]
  have hv : ∀ a : ℝ, ‖benchmarkVec1 a‖ ^ 2 = a ^ 2 := fun a ↦ by
    rw [PiLp.norm_sq_eq_of_L2]; simp [benchmarkVec1_def]
  simp only [benchmarkScenario_def, Scenario.w_mk', Scenario.d_mk']
  change ‖benchmarkVec1 w₀‖ ^ 2 + ‖benchmarkVec1 w₁‖ ^ 2 + ‖benchmarkVec1 d‖ ^ 2 ≤ (2 : ℝ) ^ 2
  rw [hv w₀, hv w₁, hv d]; nlinarith [abs_le.mp hw₀, abs_le.mp hw₁, abs_le.mp hd]

/-- Concrete two-element scenario set `{benchmarkScenario 0 0 0, benchmarkScenario 1 0 0}`. -/
noncomputable def benchmarkScenarioFinset : Finset (Scenario 2 1 1) := by
  classical
  exact {benchmarkScenario 0 0 0, benchmarkScenario 1 0 0}

/-- Definitional unfolding of `benchmarkScenarioFinset`. -/
theorem benchmarkScenarioFinset_def :
    benchmarkScenarioFinset =
      (by classical exact {benchmarkScenario 0 0 0, benchmarkScenario 1 0 0}) := by
  unfold benchmarkScenarioFinset; rfl

/-- Nonemptiness of `benchmarkScenarioFinset`. -/
theorem benchmarkScenarioFinset_nonempty : benchmarkScenarioFinset.Nonempty := by
  classical
  exact ⟨benchmarkScenario 0 0 0, by simp [benchmarkScenarioFinset]⟩

private noncomputable def benchTwoStage : RobustControlProblem 2 1 1 1 1 1 1 1 :=
  RobustControlProblem.ofMemorylessPolicy 0 (fun _ x u w d ↦ x + u + w + d)
    (fun _ _ q r ↦ q + r) (fun x _ _ ↦ (x 0) ^ 2) (fun _ _ u _ _ ↦ (u 0) ^ 2)
    (fun _ x _ _ _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x 0 - 3)
    {w | w 0 ∈ Set.Icc (-1 : ℝ) 1} {d | d 0 ∈ Set.Icc (-1 : ℝ) 1}

private lemma benchTwoStage_isC1 : benchTwoStage.IsC1Problem where
  contDiff_dynamics _ :=
    (((contDiff_withLp_fst.comp contDiff_withLp_fst).add
      (contDiff_withLp_snd.comp contDiff_withLp_fst)).add
      (contDiff_withLp_fst.comp contDiff_withLp_snd)).add
      (contDiff_withLp_snd.comp contDiff_withLp_snd)
  contDiff_policy k :=
    ((contDiff_piLp_apply 2 (i := Fin.last k.1)).comp
      (contDiff_withLp_fst.comp contDiff_withLp_snd)).add
      (contDiff_withLp_snd.comp contDiff_withLp_snd)
  contDiff_terminalCost := ((contDiff_piLp_apply 2 (i := 0)).comp contDiff_withLp_fst).pow 2
  contDiff_stageCost _ :=
    ((contDiff_piLp_apply 2 (i := 0)).comp (contDiff_withLp_snd.comp contDiff_withLp_fst)).pow 2
  contDiff_stageConstraint _ := contDiff_piLp' 2 fun _ ↦
    ((contDiff_piLp_apply 2 (i := 0)).comp
      (contDiff_withLp_fst.comp contDiff_withLp_fst)).sub contDiff_const

private lemma benchTwoStage_isCompact : benchTwoStage.IsCompactUncertainty := by
  have hcomp : IsCompact {v : Vec 1 | v 0 ∈ Set.Icc (-1 : ℝ) 1} := by
    have himg : (@WithLp.toLp 2 (Fin 1 → ℝ)) '' (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) =
        {v : Vec 1 | v 0 ∈ Set.Icc (-1 : ℝ) 1} := by
      ext v; exact ⟨by rintro ⟨f, hf, rfl⟩; exact hf 0 (mem_univ 0),
        fun hv ↦ ⟨v.ofLp, fun i _ ↦ by fin_cases i; exact hv, rfl⟩⟩
    rw [← himg]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (PiLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous
  have hne : ({v : Vec 1 | v 0 ∈ Set.Icc (-1 : ℝ) 1}).Nonempty :=
    ⟨benchmarkVec1 0, by simp [benchmarkVec1_def]⟩
  exact ⟨hne, hcomp, hne, hcomp⟩

private lemma benchTwoStage_horizonCost (qr : PolicyParam 2 1 1) (sc : Scenario 2 1 1) :
    benchTwoStage.horizonCost (benchTwoStage.rollout qr sc) sc =
      (qr.q 0 0 + qr.q 1 0 + 2 * qr.r 0 + sc.w 0 0 + sc.w 1 0 + 2 * sc.d 0) ^ 2 +
        ((qr.q 0 0 + qr.r 0) ^ 2 + (qr.q 1 0 + qr.r 0) ^ 2) := by
  have hx0 : (benchTwoStage.rollout qr sc).x 0 0 = 0 :=
    congrArg (fun v : Vec 1 ↦ v 0) (benchTwoStage.rollout_x_zero qr sc)
  have hu0 : (benchTwoStage.rollout qr sc).u 0 0 = qr.q 0 0 + qr.r 0 := by
    have h := congrArg (fun v : Vec 1 ↦ v 0) (benchTwoStage.rollout_u_apply qr sc 0)
    change (benchTwoStage.rollout qr sc).u 0 0 = qr.q 0 0 + qr.r 0 at h
    exact h
  have hu1 : (benchTwoStage.rollout qr sc).u 1 0 = qr.q 1 0 + qr.r 0 := by
    have h := congrArg (fun v : Vec 1 ↦ v 0) (benchTwoStage.rollout_u_apply qr sc 1)
    change (benchTwoStage.rollout qr sc).u 1 0 = qr.q 1 0 + qr.r 0 at h
    exact h
  have hx1 : (benchTwoStage.rollout qr sc).x 1 0 =
      (benchTwoStage.rollout qr sc).x 0 0 + (benchTwoStage.rollout qr sc).u 0 0 +
        sc.w 0 0 + sc.d 0 :=
    congrArg (fun v : Vec 1 ↦ v 0) (benchTwoStage.rollout_x_succ qr sc 0)
  have hx2 : (benchTwoStage.rollout qr sc).x 2 0 =
      (benchTwoStage.rollout qr sc).x 1 0 + (benchTwoStage.rollout qr sc).u 1 0 +
        sc.w 1 0 + sc.d 0 :=
    congrArg (fun v : Vec 1 ↦ v 0) (benchTwoStage.rollout_x_succ qr sc 1)
  rw [RobustControlProblem.horizonCost_def, Fin.sum_univ_two]
  change ((benchTwoStage.rollout qr sc).x (Fin.last 2) 0) ^ 2 +
    ((benchTwoStage.rollout qr sc).u 0 0 ^ 2 + (benchTwoStage.rollout qr sc).u 1 0 ^ 2) = _
  rw [show Fin.last 2 = (2 : Fin 3) from rfl, hu0, hu1,
    show (benchTwoStage.rollout qr sc).x 2 0 =
      qr.q 0 0 + qr.q 1 0 + 2 * qr.r 0 + sc.w 0 0 + sc.w 1 0 + 2 * sc.d 0 by linarith]

private lemma benchTwoStage_isRobust :
    benchTwoStage.IsRobustSolution (AugmentedParam.mk' 0 16) := by
  rw [RobustControlProblem.isRobustSolution_iff_constraints]
  intro sc hsc
  rw [RobustControlProblem.mem_uncertaintySet_iff, RobustControlProblem.mem_distTrajSet_iff] at hsc
  have hw0 := hsc.1 0; have hw1 := hsc.1 1; have hd := hsc.2
  refine ⟨?_, RobustControlProblem.allStageConstraintsNonpos_iff.mpr fun k h ↦ ?_⟩
  · simp only [AugmentedParam.qr_mk', AugmentedParam.γ_mk', benchTwoStage_horizonCost]
    have h0 : (0 : PolicyParam 2 1 1).q 0 0 = 0 ∧ (0 : PolicyParam 2 1 1).q 1 0 = 0 ∧
        (0 : PolicyParam 2 1 1).r 0 = 0 := ⟨rfl, rfl, rfl⟩
    rw [h0.1, h0.2.1, h0.2.2]; nlinarith [hw0.1, hw0.2, hw1.1, hw1.2, hd.1, hd.2]
  · have hx0 : (benchTwoStage.rollout 0 sc).x 0 0 = 0 :=
      congrArg (fun v : Vec 1 ↦ v 0) (benchTwoStage.rollout_x_zero 0 sc)
    fin_cases h; fin_cases k
    · change (benchTwoStage.rollout 0 sc).x 0 0 - 3 ≤ 0; linarith
    · have hu0 : (benchTwoStage.rollout 0 sc).u 0 0 = 0 := by
        have h := congrArg (fun v : Vec 1 ↦ v 0) (benchTwoStage.rollout_u_apply 0 sc 0)
        change (benchTwoStage.rollout 0 sc).u 0 0 = (0 : ℝ) + 0 at h
        linarith
      have hx1 : (benchTwoStage.rollout 0 sc).x 1 0 =
          (benchTwoStage.rollout 0 sc).x 0 0 + (benchTwoStage.rollout 0 sc).u 0 0 +
            sc.w 0 0 + sc.d 0 :=
        congrArg (fun v : Vec 1 ↦ v 0) (benchTwoStage.rollout_x_succ 0 sc 0)
      change (benchTwoStage.rollout 0 sc).x 1 0 - 3 ≤ 0; linarith [hw0.2, hd.2]

/-- Concrete non-vacuity instantiation witnessing `IsC1Problem.thm_cstrSatisfaction`,
`IsC1Problem.thm_multipleScenarios`, and `IsRobustSolution` on `twoStageBenchmark`, together with a
concrete stationary two-scenario `IsInexactLocalReductionSeq` on the two-stage quadratic benchmark.
-/
theorem twoStageBenchmark_inexactLocalReduction_nonvacuity :
    let sc_star := benchmarkScenario 0 1 0
    let H := benchmarkScenarioFinset
    let hH := benchmarkScenarioFinset_nonempty
    let g := fun sc : Scenario 2 1 1 ↦
      twoStageBenchmark.stageConstraint 1
        ((twoStageBenchmark.rollout 0 sc).x (1 : Fin 2).castSucc)
        ((twoStageBenchmark.rollout 0 sc).u 1) (sc.w 1) sc.d
    (∃ ς_z > 0, (∀ sc : Scenario 2 1 1, ‖sc‖ ≤ 2 → ‖twoStageBenchmark.rollout 0 sc‖ ≤ ς_z) ∧
      ∃ L : NNReal,
        LipschitzOnWith L
          (fun v : StageInput 1 1 1 1 ↦ twoStageBenchmark.stageConstraint 1 v.x v.u v.w v.d)
          (Metric.closedBall 0 (ς_z + 2)) ∧
        ∀ (s₁ s₂ : Scenario 2 1 1) (ε_wStar ε_dStar : ℝ),
          ‖s₁‖ ≤ 2 → ‖s₂‖ ≤ 2 →
          AreSimilarScenarios 2 (ε_wStar / (2 : ℝ)) ε_dStar s₁ s₂ →
          ‖g s₁ - g s₂‖ ^ 2 ≤ (L : ℝ) ^ 2 * (ε_wStar + ε_dStar + 4 * ς_z ^ 2)) ∧
      (∃ ς_z > 0, (∀ sc : Scenario 2 1 1, ‖sc‖ ≤ 2 → ‖twoStageBenchmark.rollout 0 sc‖ ≤ ς_z) ∧
        ∃ L : NNReal,
          LipschitzOnWith L
            (fun v : StageInput 1 1 1 1 ↦ twoStageBenchmark.stageConstraint 1 v.x v.u v.w v.d)
            (Metric.closedBall 0 (ς_z + 2)) ∧
          ∀ sc ∈ H,
            ‖g sc - g sc_star‖ ^ 2 ≤
              (L : ℝ) ^ 2 *
                (maxDistTrajSq H hH sc_star + maxConstDistSq H hH sc_star + 4 * ς_z ^ 2)) ∧
      twoStageBenchmark.IsRobustSolution (AugmentedParam.mk' 0 16) ∧
      (∃ (P : RobustControlProblem 2 1 1 1 1 1 1 1)
          (H_seq : ℕ → Set (Scenario 2 1 1)) (θ_seq : ℕ → AugmentedParam 2 1 1)
          (sc_seq : ℕ → Scenario 2 1 1),
        P.IsC1Problem ∧ P.IsCompactUncertainty ∧
          P.IsInexactLocalReductionSeq 1 1 H_seq θ_seq sc_seq ∧
          (∀ j, H_seq (j + 1) = H_seq j) ∧ (H_seq 0).ncard = 2 ∧ P.IsRobustSolution (θ_seq 0)) := by
  classical
  dsimp only
  set sc_star := benchmarkScenario 0 1 0; set H := benchmarkScenarioFinset
  have hH := benchmarkScenarioFinset_nonempty
  have hsc₁ : ‖benchmarkScenario 0 0 0‖ ≤ 2 :=
    benchmarkScenario_norm_le_two (by norm_num) (by norm_num) (by norm_num)
  have hsc₂ : ‖benchmarkScenario 1 0 0‖ ≤ 2 :=
    benchmarkScenario_norm_le_two (by norm_num) (by norm_num) (by norm_num)
  have hsc_star : ‖sc_star‖ ≤ 2 :=
    benchmarkScenario_norm_le_two (by norm_num) (by norm_num) (by norm_num)
  have hH_norm : ∀ sc ∈ H, ‖sc‖ ≤ 2 := fun sc hsc ↦ by
    simp only [H, benchmarkScenarioFinset, Finset.mem_insert, Finset.mem_singleton] at hsc
    rcases hsc with rfl | rfl <;> assumption
  let scPos := benchmarkScenario 1 1 1; let scNeg := benchmarkScenario (-1) (-1) (-1)
  let θ_star : AugmentedParam 2 1 1 := AugmentedParam.mk' 0 16
  have hpos_mem : scPos ∈ benchTwoStage.uncertaintySet := by
    rw [RobustControlProblem.mem_uncertaintySet_iff, RobustControlProblem.mem_distTrajSet_iff]
    refine ⟨fun k ↦ ?_, by change (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num⟩
    fin_cases k <;> (change (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num)
  have hneg_mem : scNeg ∈ benchTwoStage.uncertaintySet := by
    rw [RobustControlProblem.mem_uncertaintySet_iff, RobustControlProblem.mem_distTrajSet_iff]
    refine ⟨fun k ↦ ?_, by change (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num⟩
    fin_cases k <;> (change (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num)
  have hagg_pos : benchTwoStage.aggConstraint (benchTwoStage.rollout 0 scPos) scPos 16 = 0 := by
    have hle := (RobustControlProblem.isRobustSolution_iff.1 benchTwoStage_isRobust) scPos hpos_mem
    have hc :=
      benchTwoStage.horizonCost_sub_le_aggConstraint (benchTwoStage.rollout 0 scPos) scPos 16
    rw [benchTwoStage_horizonCost] at hc
    have hv : ((0 : PolicyParam 2 1 1).q 0 0 + (0 : PolicyParam 2 1 1).q 1 0 +
        2 * (0 : PolicyParam 2 1 1).r 0 + scPos.w 0 0 + scPos.w 1 0 + 2 * scPos.d 0) ^ 2 +
        (((0 : PolicyParam 2 1 1).q 0 0 + (0 : PolicyParam 2 1 1).r 0) ^ 2 +
          ((0 : PolicyParam 2 1 1).q 1 0 + (0 : PolicyParam 2 1 1).r 0) ^ 2) = 16 := by
      change (0 + 0 + 2 * 0 + 1 + 1 + 2 * 1) ^ 2 + ((0 + 0) ^ 2 + (0 + 0) ^ 2) = 16; norm_num
    exact le_antisymm hle (by linarith)
  have hworst : benchTwoStage.IsWorstCaseScenario θ_star scPos :=
    RobustControlProblem.isWorstCaseScenario_iff.2 ⟨hpos_mem, isMaxOn_iff.2 fun s hs ↦
      ((RobustControlProblem.isRobustSolution_iff.1 benchTwoStage_isRobust) s hs).trans_eq
        hagg_pos.symm⟩
  have hopt_H : (benchTwoStage.toSemiInfiniteProgram
      ({scPos, scNeg} : Set (Scenario 2 1 1))).IsOptimal θ_star := by
    rw [Optimization.SemiInfiniteProgram.isOptimal_iff,
      ← Optimization.SemiInfiniteProgram.isFeasible_iff]
    refine ⟨(benchTwoStage.isFeasible_toSemiInfiniteProgram_iff).2 fun s hs ↦
        (benchTwoStage.isRobustSolution_iff_constraints.1 benchTwoStage_isRobust) s
          (hs.elim (fun h ↦ h ▸ hpos_mem) (fun h ↦ h ▸ hneg_mem)),
      isMinOn_iff.2 fun θ' hθ' ↦ ?_⟩
    rw [benchTwoStage.toSemiInfiniteProgram_obj]
    have hfeas' := (benchTwoStage.isFeasible_toSemiInfiniteProgram_iff).1
      ((Optimization.SemiInfiniteProgram.isFeasible_iff).2 hθ')
    have hp := (hfeas' scPos (Or.inl rfl)).1; have hm := (hfeas' scNeg (Or.inr rfl)).1
    rw [benchTwoStage_horizonCost] at hp hm
    have hw1 : scPos.w 0 0 = 1 ∧ scPos.w 1 0 = 1 ∧ scPos.d 0 = 1 := ⟨rfl, rfl, rfl⟩
    have hw2 : scNeg.w 0 0 = -1 ∧ scNeg.w 1 0 = -1 ∧ scNeg.d 0 = -1 := ⟨rfl, rfl, rfl⟩
    rw [hw1.1, hw1.2.1, hw1.2.2] at hp; rw [hw2.1, hw2.2.1, hw2.2.2] at hm
    set s := θ'.qr.q 0 0 + θ'.qr.q 1 0 + 2 * θ'.qr.r 0
    have h1 : (s + 4) ^ 2 ≤ θ'.γ := by
      nlinarith [sq_nonneg (θ'.qr.q 0 0 + θ'.qr.r 0), sq_nonneg (θ'.qr.q 1 0 + θ'.qr.r 0)]
    have h2 : (s - 4) ^ 2 ≤ θ'.γ := by
      nlinarith [sq_nonneg (θ'.qr.q 0 0 + θ'.qr.r 0), sq_nonneg (θ'.qr.q 1 0 + θ'.qr.r 0)]
    change (16 : ℝ) ≤ θ'.γ; nlinarith [sq_nonneg s]
  have hne_sc : scPos ≠ scNeg := fun heq ↦ by
    have hd : scPos.d 0 = scNeg.d 0 := congrArg (fun s : Scenario 2 1 1 ↦ s.d 0) heq
    change (1 : ℝ) = -1 at hd; norm_num at hd
  exact ⟨twoStageBenchmark_isC1Problem.thm_cstrSatisfaction
      (by norm_num : 0 < 2) (by norm_num : (0 : ℝ) < 2) (0 : PolicyParam 2 1 1) 1,
    twoStageBenchmark_isC1Problem.thm_multipleScenarios
      (by norm_num : 0 < 2) (by norm_num : (0 : ℝ) < 2) (0 : PolicyParam 2 1 1) 1
      hH hH_norm hsc_star,
    twoStageBenchmark_isRobustSolution_and_exists_worstCase.1,
    benchTwoStage, fun _ ↦ {scPos, scNeg}, fun _ ↦ θ_star, fun _ ↦ scPos,
    benchTwoStage_isC1, benchTwoStage_isCompact,
    { H_zero_finite := (Set.finite_singleton scNeg).insert scPos
      H_subset := fun _ _ hs ↦ hs.elim (fun h ↦ h ▸ hpos_mem) (fun h ↦ h ▸ hneg_mem)
      theta_opt := fun _ ↦ hopt_H, sc_worst := fun _ ↦ hworst
      H_insert_of_not_similar := fun _ hpos _ ↦ by
        rw [(benchTwoStage.gMax_eq_of_isWorstCaseScenario hworst).trans hagg_pos] at hpos
        exact absurd hpos (lt_irrefl 0)
      H_eq_of_stop := fun _ _ ↦ rfl },
    fun _ ↦ rfl, Set.ncard_pair hne_sc, benchTwoStage_isRobust⟩

end BenchmarkInstantiation

end Papers.arxiv_2303_08540
