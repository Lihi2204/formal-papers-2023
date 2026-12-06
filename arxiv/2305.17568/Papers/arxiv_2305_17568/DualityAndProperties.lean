module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghao Ying, Yunkai Zhang, Yuhao Ding,
   Alec Koppel, Javad Lavaei, "Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent RL
   with General Utilities", arXiv:2305.17568 (v1), https://arxiv.org/abs/2305.17568. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2305_17568.TruncatedPolicyGradient

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linter.Style
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Assumptions, KKT Equivalence, Dual Boundedness, and Lagrangian Smoothness

Formalization of Section 4 (`Assumptions 4.1–4.3`) and Appendix F
(`Lemma F.3`, `Lemma F.5`, `Lemma F.6`) of Donghao Ying, Yunkai Zhang, Yuhao Ding, Alec Koppel,
and Javad Lavaei, *Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent RL with General
Utilities* (`arXiv:2305.17568v1`).

## Main declarations

* `Papers.arxiv_2305_17568.localOccL2Norm`,
  `Papers.arxiv_2305_17568.HasUtilityLipschitzGrad`,
  `Papers.arxiv_2305_17568.HasBoundedScoreAndSmoothUtilities`,
  `Papers.arxiv_2305_17568.dualBox`, `Papers.arxiv_2305_17568.IsFOSP`,
  `Papers.arxiv_2305_17568.HasDualInteriorBound`
* `Papers.arxiv_2305_17568.primalStationarityMetric`,
  `Papers.arxiv_2305_17568.dualStationarityMetric`,
  `Papers.arxiv_2305_17568.stationarityGap`, `Papers.arxiv_2305_17568.IsEpsFOSP`,
  `Papers.arxiv_2305_17568.lemma_kkt_equivalence`,
  `Papers.arxiv_2305_17568.lemma_kkt_equivalence_of_mem_interior`
* `Papers.arxiv_2305_17568.lemma_boundedness_dual`
* `Papers.arxiv_2305_17568.lemma_properties_shadowReward_bound`,
  `Papers.arxiv_2305_17568.lemma_properties_lagrangian_bound`,
  `Papers.arxiv_2305_17568.lemma_properties_lagrangian_lipschitz`,
  `Papers.arxiv_2305_17568.lagrangian_smooth_ineq`

## Source correspondence

Corresponds to `arXiv:2305.17568v1`:
- Section 4.
- Appendix F.1 and Appendix F.2.

## Formalization Notes

- In `app/appendix3.tex` line 173, the dual constraint box is written as $[0, \overline{u}]^n$,
  a variable typo for $[0, \overline{\mu}]^n$.
- In `app/appendix3.tex` line 199, the hypothesis of Lemma F.6 writes "$u^\star$ is in the
  interior of $\mathcal{U}$" as a variable typo for $\mu^\star$ (and the proof only uses
  $\mu^\star \in [0, \overline{\mu}]^n$ with $\mu_i^\star < \overline{\mu}$ for all $i$).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2305_17568

section LocalL2NormAndAssumptions

section LocalL2Norm

variable {ι : Type*} [Fintype ι]

/-- Euclidean $\ell_2$-norm $\|v\|_2 = \sqrt{\sum_p v(p)^2}$ on a finite coordinate space
$\iota \to \mathbb{R}$, contrasting with the $\ell_\infty$ sup norm `‖v‖` on `Pi`. -/
def localOccL2Norm (v : ι → ℝ) : ℝ :=
  Real.sqrt (∑ p : ι, (v p) ^ 2)

/-- Definitional unfolding of `localOccL2Norm`. -/
theorem localOccL2Norm_def (v : ι → ℝ) :
    localOccL2Norm v = Real.sqrt (∑ p : ι, (v p) ^ 2) := (rfl)

/-- Nonnegativity of `localOccL2Norm`. -/
theorem localOccL2Norm_nonneg (v : ι → ℝ) : 0 ≤ localOccL2Norm v :=
  Real.sqrt_nonneg _

/-- Squared identity for `localOccL2Norm`. -/
theorem localOccL2Norm_sq (v : ι → ℝ) : (localOccL2Norm v) ^ 2 = ∑ p : ι, (v p) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Coordinatewise bound $|v(p)| \le \|v\|_2$. -/
theorem abs_apply_le_localOccL2Norm (v : ι → ℝ) (p : ι) : |v p| ≤ localOccL2Norm v := by
  rw [localOccL2Norm_def, ← Real.sqrt_sq_eq_abs (v p)]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun q _ ↦ sq_nonneg (v q)) (Finset.mem_univ p))

/-- Sup-norm bound $\|v\|_\infty \le \|v\|_2$ on a finite coordinate space. -/
theorem pi_norm_le_localOccL2Norm (v : ι → ℝ) : ‖v‖ ≤ localOccL2Norm v := by
  rw [pi_norm_le_iff_of_nonneg (localOccL2Norm_nonneg v)]
  intro p
  rw [Real.norm_eq_abs]
  exact abs_apply_le_localOccL2Norm v p

/-- Dimension-dependent bound $\|v\|_2 \le \sqrt{|\iota|} \cdot \|v\|_\infty$. -/
theorem localOccL2Norm_le_sqrt_card_mul_pi_norm (v : ι → ℝ) :
    localOccL2Norm v ≤ Real.sqrt (Fintype.card ι) * ‖v‖ := by
  have hsum : ∑ p : ι, (v p) ^ 2 ≤ (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
    calc
      ∑ p : ι, (v p) ^ 2 ≤ ∑ _p : ι, ‖v‖ ^ 2 := Finset.sum_le_sum fun p _ ↦ by
        have hp : |v p| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v p
        nlinarith [abs_nonneg (v p), norm_nonneg v, sq_abs (v p)]
      _ = (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by simp
  rw [localOccL2Norm_def]
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg v)])

end LocalL2Norm

section Assumptions

variable {n : ℕ} {Θ S A : Fin n → Type*}
variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

/-- Assumption 4.1: $L_\lambda > 0$ and on each local occupancy
sub-simplex $\mathcal{B}_i$, $f_i$ and $g_i$ are differentiable with $L_\lambda$-Lipschitz
Euclidean gradients from the $\ell_2$ norm to the $\ell_\infty$ norm. -/
def HasUtilityLipschitzGrad (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (L_lam : ℝ) : Prop :=
  0 < L_lam ∧ ∀ i : Fin n,
    (∀ lam ∈ localOccupancySubsimplex (S i) (A i) mdp.discount,
      DifferentiableAt ℝ (prob.f i) lam ∧ DifferentiableAt ℝ (prob.g i) lam) ∧
    (∀ lam₁ ∈ localOccupancySubsimplex (S i) (A i) mdp.discount,
      ∀ lam₂ ∈ localOccupancySubsimplex (S i) (A i) mdp.discount,
        ‖eucGrad (prob.f i) lam₁ - eucGrad (prob.f i) lam₂‖ ≤
          L_lam * localOccL2Norm (lam₁ - lam₂) ∧
        ‖eucGrad (prob.g i) lam₁ - eucGrad (prob.g i) lam₂‖ ≤
          L_lam * localOccL2Norm (lam₁ - lam₂))

/-- Definitional unfolding of `HasUtilityLipschitzGrad`. -/
theorem hasUtilityLipschitzGrad_def (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (L_lam : ℝ) :
    HasUtilityLipschitzGrad mdp prob L_lam =
      (0 < L_lam ∧ ∀ i : Fin n,
        (∀ lam ∈ localOccupancySubsimplex (S i) (A i) mdp.discount,
          DifferentiableAt ℝ (prob.f i) lam ∧ DifferentiableAt ℝ (prob.g i) lam) ∧
        (∀ lam₁ ∈ localOccupancySubsimplex (S i) (A i) mdp.discount,
          ∀ lam₂ ∈ localOccupancySubsimplex (S i) (A i) mdp.discount,
            ‖eucGrad (prob.f i) lam₁ - eucGrad (prob.f i) lam₂‖ ≤
              L_lam * localOccL2Norm (lam₁ - lam₂) ∧
            ‖eucGrad (prob.g i) lam₁ - eucGrad (prob.g i) lam₂‖ ≤
              L_lam * localOccL2Norm (lam₁ - lam₂))) := by rfl

/-- Equivalence characterization of `HasUtilityLipschitzGrad`. -/
theorem hasUtilityLipschitzGrad_iff (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (L_lam : ℝ) :
    HasUtilityLipschitzGrad mdp prob L_lam ↔
      0 < L_lam ∧ ∀ i : Fin n,
        (∀ lam ∈ localOccupancySubsimplex (S i) (A i) mdp.discount,
          DifferentiableAt ℝ (prob.f i) lam ∧ DifferentiableAt ℝ (prob.g i) lam) ∧
        (∀ lam₁ ∈ localOccupancySubsimplex (S i) (A i) mdp.discount,
          ∀ lam₂ ∈ localOccupancySubsimplex (S i) (A i) mdp.discount,
            ‖eucGrad (prob.f i) lam₁ - eucGrad (prob.f i) lam₂‖ ≤
              L_lam * localOccL2Norm (lam₁ - lam₂) ∧
            ‖eucGrad (prob.g i) lam₁ - eucGrad (prob.g i) lam₂‖ ≤
              L_lam * localOccL2Norm (lam₁ - lam₂)) :=
  by rw [hasUtilityLipschitzGrad_def mdp prob]

section ParameterizedAssumptions

variable [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
variable [∀ i, CompleteSpace (Θ i)]

/-- Assumption 4.2: on `ThetaSet`, local policy probabilities are
positive and differentiable with local scores bounded by $M_\pi > 0$, and $F(\theta)$ and
$G_i(\theta)$ are differentiable with $L_\theta$-Lipschitz gradients. -/
def HasBoundedScoreAndSmoothUtilities (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    (ThetaSet : Set (GlobalParam Θ)) (M_π L_θ : ℝ) : Prop :=
  0 < M_π ∧ 0 < L_θ ∧
    (∀ θ ∈ ThetaSet,
      (∀ (i : Fin n) (s : GlobalState S) (ai : A i),
        0 < (π i (θ i) s ai).toReal ∧
        DifferentiableAt ℝ (fun θi' ↦ (π i θi' s ai).toReal) (θ i) ∧
        ‖localScore π i (θ i) s ai‖ ≤ M_π) ∧
      DifferentiableAt ℝ (fun θ' ↦ prob.globalObjective mdp (evalParamPolicy π θ')) θ ∧
      ∀ i : Fin n,
        DifferentiableAt ℝ (fun θ' ↦ prob.constraintValue mdp (evalParamPolicy π θ') i) θ) ∧
    (∀ θ ∈ ThetaSet, ∀ θ' ∈ ThetaSet,
      ‖gradient (fun θ'' ↦ prob.globalObjective mdp (evalParamPolicy π θ'')) θ -
          gradient (fun θ'' ↦ prob.globalObjective mdp (evalParamPolicy π θ'')) θ'‖ ≤
        L_θ * ‖θ - θ'‖ ∧
      ∀ i : Fin n,
        ‖gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ -
            gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ'‖ ≤
          L_θ * ‖θ - θ'‖)

/-- Definitional unfolding of `HasBoundedScoreAndSmoothUtilities`. -/
theorem hasBoundedScoreAndSmoothUtilities_def (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    (ThetaSet : Set (GlobalParam Θ)) (M_π L_θ : ℝ) :
    HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ =
      (0 < M_π ∧ 0 < L_θ ∧
        (∀ θ ∈ ThetaSet,
          (∀ (i : Fin n) (s : GlobalState S) (ai : A i),
            0 < (π i (θ i) s ai).toReal ∧
            DifferentiableAt ℝ (fun θi' ↦ (π i θi' s ai).toReal) (θ i) ∧
            ‖localScore π i (θ i) s ai‖ ≤ M_π) ∧
          DifferentiableAt ℝ (fun θ' ↦ prob.globalObjective mdp (evalParamPolicy π θ')) θ ∧
          ∀ i : Fin n,
            DifferentiableAt ℝ (fun θ' ↦ prob.constraintValue mdp (evalParamPolicy π θ') i) θ) ∧
        (∀ θ ∈ ThetaSet, ∀ θ' ∈ ThetaSet,
          ‖gradient (fun θ'' ↦ prob.globalObjective mdp (evalParamPolicy π θ'')) θ -
              gradient (fun θ'' ↦ prob.globalObjective mdp (evalParamPolicy π θ'')) θ'‖ ≤
            L_θ * ‖θ - θ'‖ ∧
          ∀ i : Fin n,
            ‖gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ -
                gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ'‖ ≤
              L_θ * ‖θ - θ'‖)) := by rfl

/-- Equivalence characterization of `HasBoundedScoreAndSmoothUtilities`. -/
theorem hasBoundedScoreAndSmoothUtilities_iff (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    (ThetaSet : Set (GlobalParam Θ)) (M_π L_θ : ℝ) :
    HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ ↔
      0 < M_π ∧ 0 < L_θ ∧
        (∀ θ ∈ ThetaSet,
          (∀ (i : Fin n) (s : GlobalState S) (ai : A i),
            0 < (π i (θ i) s ai).toReal ∧
            DifferentiableAt ℝ (fun θi' ↦ (π i θi' s ai).toReal) (θ i) ∧
            ‖localScore π i (θ i) s ai‖ ≤ M_π) ∧
          DifferentiableAt ℝ (fun θ' ↦ prob.globalObjective mdp (evalParamPolicy π θ')) θ ∧
          ∀ i : Fin n,
            DifferentiableAt ℝ (fun θ' ↦ prob.constraintValue mdp (evalParamPolicy π θ') i) θ) ∧
        (∀ θ ∈ ThetaSet, ∀ θ' ∈ ThetaSet,
          ‖gradient (fun θ'' ↦ prob.globalObjective mdp (evalParamPolicy π θ'')) θ -
              gradient (fun θ'' ↦ prob.globalObjective mdp (evalParamPolicy π θ'')) θ'‖ ≤
            L_θ * ‖θ - θ'‖ ∧
          ∀ i : Fin n,
            ‖gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ -
                gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ'‖ ≤
              L_θ * ‖θ - θ'‖) :=
  by rw [hasBoundedScoreAndSmoothUtilities_def mdp prob]

end ParameterizedAssumptions

/-- Dual box constraint set $\mathcal{U} = [0, \overline{\mu}]^n \subseteq \mathbb{R}^n$
equipped with the Euclidean `PiLp 2` geometry. -/
def dualBox (n : ℕ) (μBar : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Optimization.productSet (fun _ : Fin n ↦ Set.Icc (0 : ℝ) μBar)

/-- Definitional unfolding of `dualBox`. -/
theorem dualBox_def (n : ℕ) (μBar : ℝ) :
    dualBox n μBar = Optimization.productSet (fun _ : Fin n ↦ Set.Icc (0 : ℝ) μBar) := (rfl)

/-- Membership characterization of `dualBox`. -/
@[simp]
theorem mem_dualBox_iff {n : ℕ} {μBar : ℝ} {μ : EuclideanSpace ℝ (Fin n)} :
    μ ∈ dualBox n μBar ↔ ∀ i : Fin n, 0 ≤ μ i ∧ μ i ≤ μBar := Iff.rfl

/-- Zero belongs to `dualBox n μBar` whenever `0 ≤ μBar`. -/
theorem zero_mem_dualBox {n : ℕ} {μBar : ℝ} (hμBar : 0 ≤ μBar) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ dualBox n μBar := fun _ ↦ ⟨le_rfl, hμBar⟩

/-- Nonemptiness of `dualBox n μBar` whenever `0 ≤ μBar`. -/
theorem nonempty_dualBox {n : ℕ} {μBar : ℝ} (hμBar : 0 ≤ μBar) : (dualBox n μBar).Nonempty :=
  ⟨0, zero_mem_dualBox hμBar⟩

/-- Closedness of `dualBox n μBar`. -/
theorem isClosed_dualBox (n : ℕ) (μBar : ℝ) : IsClosed (dualBox n μBar) :=
  Optimization.isClosed_productSet fun _ ↦ isClosed_Icc

/-- Convexity of `dualBox n μBar`. -/
theorem convex_dualBox (n : ℕ) (μBar : ℝ) : Convex ℝ (dualBox n μBar) :=
  Optimization.convex_productSet fun _ ↦ convex_Icc 0 μBar

/-- Euclidean norm bound $\|\mu\|_2 \le \sqrt{n}\,\overline{\mu}$ for $\mu \in \mathcal{U}$. -/
theorem norm_le_sqrt_card_mul_of_mem_dualBox {n : ℕ} {μBar : ℝ} (hμBar : 0 ≤ μBar)
    {μ : EuclideanSpace ℝ (Fin n)} (hμ : μ ∈ dualBox n μBar) :
    ‖μ‖ ≤ Real.sqrt n * μBar := by
  have hsq : ‖μ‖ ^ 2 ≤ (Real.sqrt n * μBar) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i : Fin n, ‖μ i‖ ^ 2 ≤ ∑ _i : Fin n, μBar ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have hi := mem_dualBox_iff.mp hμ i
        rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
        exact sq_le_sq' (by linarith) hi.2
      _ = (Real.sqrt n * μBar) ^ 2 := by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hpos : 0 ≤ Real.sqrt n * μBar := mul_nonneg (Real.sqrt_nonneg n) hμBar
  nlinarith [norm_nonneg μ]

/-- Interior characterization of `dualBox`: `μ ∈ interior (dualBox n μBar)` iff
`0 < μ i ∧ μ i < μBar` for every `i : Fin n`. -/
theorem mem_interior_dualBox_iff {n : ℕ} {μBar : ℝ} {μ : EuclideanSpace ℝ (Fin n)} :
    μ ∈ interior (dualBox n μBar) ↔ ∀ i : Fin n, 0 < μ i ∧ μ i < μBar := by
  constructor
  · intro hμ i
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hμ)
    let ei : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
    have hei_norm : ‖ei‖ = 1 := by
      have hsq : ‖ei‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)).trans (by simp [ei])
        simp [ei, Pi.single_eq_of_ne hj]
      nlinarith [norm_nonneg ei]
    have hplus : μ + (r / 2) • ei ∈ dualBox n μBar := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hr).le, hei_norm, mul_one]
      linarith
    have hminus : μ - (r / 2) • ei ∈ dualBox n μBar := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (half_pos hr).le, hei_norm, mul_one]
      linarith
    have hp := (mem_dualBox_iff.mp hplus i).2
    have hm := (mem_dualBox_iff.mp hminus i).1
    have hei_i : ei i = 1 := by
      change (Pi.single i (1 : ℝ) : Fin n → ℝ) i = 1
      exact Pi.single_eq_same (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ)
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hei_i, mul_one] at hp
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hei_i, mul_one] at hm
    exact ⟨by linarith, by linarith⟩
  · intro hμ
    refine mem_interior.mpr ⟨⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
        Set.Ioo 0 μBar, fun x hx i ↦ ?_,
      isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i),
      Set.mem_iInter.mpr fun i ↦ hμ i⟩
    have hxi := Set.mem_iInter.mp hx i
    exact ⟨hxi.1.le, hxi.2.le⟩

section KKTAndDualInterior

variable [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
variable [∀ i, CompleteSpace (Θ i)]

/-- First-order stationary point (FOSP) / KKT conditions (`app/appendix3.tex:206-210`) for the
decentralized Safe MARL problem Eq. (5). -/
def IsFOSP (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (ThetaSet : Set (GlobalParam Θ))
    (θStar : GlobalParam Θ) (μStar : Fin n → ℝ) : Prop :=
  θStar ∈ ThetaSet ∧ (∀ i : Fin n, 0 ≤ μStar i) ∧
    (∀ i : Fin n, 0 ≤ prob.constraintValue mdp (evalParamPolicy π θStar) i) ∧
    (∀ i : Fin n, prob.constraintValue mdp (evalParamPolicy π θStar) i * μStar i = 0) ∧
    (∀ θ' ∈ ThetaSet,
      ⟪gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μStar) θStar,
        θ' - θStar⟫_ℝ ≤ 0)

/-- Definitional unfolding of `IsFOSP`. -/
theorem isFOSP_def (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (ThetaSet : Set (GlobalParam Θ))
    (θStar : GlobalParam Θ) (μStar : Fin n → ℝ) :
    IsFOSP mdp prob π ThetaSet θStar μStar =
      (θStar ∈ ThetaSet ∧ (∀ i : Fin n, 0 ≤ μStar i) ∧
        (∀ i : Fin n, 0 ≤ prob.constraintValue mdp (evalParamPolicy π θStar) i) ∧
        (∀ i : Fin n, prob.constraintValue mdp (evalParamPolicy π θStar) i * μStar i = 0) ∧
        (∀ θ' ∈ ThetaSet,
          ⟪gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μStar) θStar,
            θ' - θStar⟫_ℝ ≤ 0)) := by rfl

/-- Equivalence characterization of `IsFOSP`. -/
theorem isFOSP_iff (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (ThetaSet : Set (GlobalParam Θ))
    (θStar : GlobalParam Θ) (μStar : Fin n → ℝ) :
    IsFOSP mdp prob π ThetaSet θStar μStar ↔
      θStar ∈ ThetaSet ∧ (∀ i : Fin n, 0 ≤ μStar i) ∧
        (∀ i : Fin n, 0 ≤ prob.constraintValue mdp (evalParamPolicy π θStar) i) ∧
        (∀ i : Fin n, prob.constraintValue mdp (evalParamPolicy π θStar) i * μStar i = 0) ∧
        (∀ θ' ∈ ThetaSet,
          ⟪gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μStar) θStar,
            θ' - θStar⟫_ℝ ≤ 0) :=
  by rw [isFOSP_def mdp prob]

/-- Assumption 4.3: there exist an FOSP $(\theta^\star,
\mu^\star)$ of Eq. (5) and $\overline{\mu} > 0$ such that
$\mu_i^\star < \overline{\mu}$ for all $i \in \mathcal{N}$. -/
def HasDualInteriorBound (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (ThetaSet : Set (GlobalParam Θ)) (μBar : ℝ) : Prop :=
  0 < μBar ∧ ∃ θStar μStar, IsFOSP mdp prob π ThetaSet θStar μStar ∧ ∀ i : Fin n, μStar i < μBar

/-- Definitional unfolding of `HasDualInteriorBound`. -/
theorem hasDualInteriorBound_def (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (ThetaSet : Set (GlobalParam Θ)) (μBar : ℝ) :
    HasDualInteriorBound mdp prob π ThetaSet μBar =
      (0 < μBar ∧ ∃ θStar μStar,
        IsFOSP mdp prob π ThetaSet θStar μStar ∧ ∀ i : Fin n, μStar i < μBar) := by rfl

/-- Equivalence characterization of `HasDualInteriorBound`. -/
theorem hasDualInteriorBound_iff (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (ThetaSet : Set (GlobalParam Θ)) (μBar : ℝ) :
    HasDualInteriorBound mdp prob π ThetaSet μBar ↔
      0 < μBar ∧ ∃ θStar μStar,
        IsFOSP mdp prob π ThetaSet θStar μStar ∧ ∀ i : Fin n, μStar i < μBar :=
  by rw [hasDualInteriorBound_def mdp prob]

end KKTAndDualInterior

end Assumptions

end LocalL2NormAndAssumptions

section StationarityMetricsAndKKTEquivalence

variable {n : ℕ} {Θ S A : Fin n → Type*}
variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

section MetricDefs

variable [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
variable [∀ i, CompleteSpace (Θ i)]

/-- Primal stationarity metric:
$\mathcal{X}(\theta, \mu) \coloneqq \max_{\theta' \in \Theta, \|\theta' - \theta\|_2 \le 1}
\langle \nabla_\theta \mathcal{L}(\theta, \mu), \theta' - \theta \rangle$. -/
def primalStationarityMetric (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (ThetaSet : Set (GlobalParam Θ))
    (θ : GlobalParam Θ) (μ : Fin n → ℝ) : ℝ :=
  sSup { v : ℝ | ∃ θ' ∈ ThetaSet, ‖θ' - θ‖ ≤ 1 ∧
    v = ⟪gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ) θ, θ' - θ⟫_ℝ }

/-- Definitional unfolding of `primalStationarityMetric`. -/
theorem primalStationarityMetric_def (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (ThetaSet : Set (GlobalParam Θ))
    (θ : GlobalParam Θ) (μ : Fin n → ℝ) :
    primalStationarityMetric mdp prob π ThetaSet θ μ =
      sSup { v : ℝ | ∃ θ' ∈ ThetaSet, ‖θ' - θ‖ ≤ 1 ∧
        v = ⟪gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ) θ,
          θ' - θ⟫_ℝ } := by rfl

private theorem bddAbove_primalStationaritySet (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    (ThetaSet : Set (GlobalParam Θ)) (θ : GlobalParam Θ) (μ : Fin n → ℝ) :
    BddAbove { v : ℝ | ∃ θ' ∈ ThetaSet, ‖θ' - θ‖ ≤ 1 ∧
      v = ⟪gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ) θ,
        θ' - θ⟫_ℝ } :=
  ⟨‖gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ) θ‖, by
    rintro _ ⟨θ', _, hnorm, rfl⟩
    exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hnorm)⟩

/-- Nonnegativity of `primalStationarityMetric` when `θ ∈ ThetaSet`. -/
theorem primalStationarityMetric_nonneg (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    {ThetaSet : Set (GlobalParam Θ)} {θ : GlobalParam Θ} (hθ : θ ∈ ThetaSet) (μ : Fin n → ℝ) :
    0 ≤ primalStationarityMetric mdp prob π ThetaSet θ μ :=
  le_csSup (bddAbove_primalStationaritySet mdp prob π ThetaSet θ μ) ⟨θ, hθ, by simp, by simp⟩

/-- Upper bound `primalStationarityMetric ≤ ‖∇_θ L(θ, μ)‖`. -/
theorem primalStationarityMetric_le_norm_gradient (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    (ThetaSet : Set (GlobalParam Θ)) (θ : GlobalParam Θ) (μ : Fin n → ℝ) :
    primalStationarityMetric mdp prob π ThetaSet θ μ ≤
      ‖gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ) θ‖ := by
  let S₀ : Set ℝ := { v : ℝ | ∃ θ' ∈ ThetaSet, ‖θ' - θ‖ ≤ 1 ∧
    v = ⟪gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ) θ, θ' - θ⟫_ℝ }
  rcases Set.eq_empty_or_nonempty S₀ with hEmpty | hNe
  · rw [primalStationarityMetric_def]; change sSup S₀ ≤ _
    rw [hEmpty, Real.sSup_empty]; exact norm_nonneg _
  · refine csSup_le hNe ?_
    rintro _ ⟨θ', _, hnorm, rfl⟩
    exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hnorm)

end MetricDefs

/-- Dual stationarity metric:
$\mathcal{Y}(\theta, \mu) \coloneqq -\min_{\mu' \in \mathcal{U}, \|\mu' - \mu\|_2 \le 1}
\langle \nabla_\mu \mathcal{L}(\theta, \mu), \mu' - \mu \rangle$. -/
def dualStationarityMetric (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (μBar : ℝ)
    (θ : GlobalParam Θ) (μ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  - sInf { v : ℝ | ∃ μ' ∈ dualBox n μBar, ‖μ' - μ‖ ≤ 1 ∧
    v = ⟪gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
      prob.lagrangian mdp (evalParamPolicy π θ) μ''.ofLp) μ, μ' - μ⟫_ℝ }

/-- Definitional unfolding of `dualStationarityMetric`. -/
theorem dualStationarityMetric_def (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (μBar : ℝ)
    (θ : GlobalParam Θ) (μ : EuclideanSpace ℝ (Fin n)) :
    dualStationarityMetric mdp prob π μBar θ μ =
      - sInf { v : ℝ | ∃ μ' ∈ dualBox n μBar, ‖μ' - μ‖ ≤ 1 ∧
        v = ⟪gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
          prob.lagrangian mdp (evalParamPolicy π θ) μ''.ofLp) μ, μ' - μ⟫_ℝ } := by rfl

private theorem bddBelow_dualStationaritySet (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A) (μBar : ℝ)
    (θ : GlobalParam Θ) (μ : EuclideanSpace ℝ (Fin n)) :
    BddBelow { v : ℝ | ∃ μ' ∈ dualBox n μBar, ‖μ' - μ‖ ≤ 1 ∧
      v = ⟪gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
        prob.lagrangian mdp (evalParamPolicy π θ) μ''.ofLp) μ, μ' - μ⟫_ℝ } :=
  ⟨-‖gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
      prob.lagrangian mdp (evalParamPolicy π θ) μ''.ofLp) μ‖, by
    rintro _ ⟨μ', _, hnorm, rfl⟩
    exact neg_le_of_abs_le ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hnorm))⟩

/-- Nonnegativity of `dualStationarityMetric` when `μ ∈ dualBox n μBar`. -/
theorem dualStationarityMetric_nonneg (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A) {μBar : ℝ}
    (θ : GlobalParam Θ) {μ : EuclideanSpace ℝ (Fin n)} (hμ : μ ∈ dualBox n μBar) :
    0 ≤ dualStationarityMetric mdp prob π μBar θ μ := by
  rw [dualStationarityMetric_def, neg_nonneg]
  exact csInf_le (bddBelow_dualStationaritySet mdp prob π μBar θ μ) ⟨μ, hμ, by simp, by simp⟩

/-- Supremum characterization of `dualStationarityMetric`:
$\mathcal{Y}(\theta, \mu) = \sup_{\mu' \in \mathcal{U}, \|\mu' - \mu\|_2 \le 1}
\langle \nabla_\mu \mathcal{L}(\theta, \mu), \mu - \mu' \rangle$. -/
theorem dualStationarityMetric_eq_sSup (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A) (μBar : ℝ)
    (θ : GlobalParam Θ) (μ : EuclideanSpace ℝ (Fin n)) :
    dualStationarityMetric mdp prob π μBar θ μ =
      sSup { v : ℝ | ∃ μ' ∈ dualBox n μBar, ‖μ' - μ‖ ≤ 1 ∧
        v = ⟪gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
          prob.lagrangian mdp (evalParamPolicy π θ) μ''.ofLp) μ, μ - μ'⟫_ℝ } := by
  let g := gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
    prob.lagrangian mdp (evalParamPolicy π θ) μ''.ofLp) μ
  let S₀ : Set ℝ := { v : ℝ | ∃ μ' ∈ dualBox n μBar, ‖μ' - μ‖ ≤ 1 ∧ v = ⟪g, μ' - μ⟫_ℝ }
  let S₁ : Set ℝ := { v : ℝ | ∃ μ' ∈ dualBox n μBar, ‖μ' - μ‖ ≤ 1 ∧ v = ⟪g, μ - μ'⟫_ℝ }
  have hS₁_bdd : BddAbove S₁ := ⟨‖g‖, by
    rintro _ ⟨μ', _, hnorm, rfl⟩
    exact (real_inner_le_norm g (μ - μ')).trans
      (mul_le_of_le_one_right (norm_nonneg g) (by rwa [norm_sub_rev]))⟩
  rcases Set.eq_empty_or_nonempty S₀ with hEmpty | hNe₀
  · have hEmpty₁ : S₁ = ∅ := by
      ext v; simp only [Set.mem_empty_iff_false, iff_false, S₁]
      rintro ⟨μ', hμ', hnorm, rfl⟩
      have hmem : ⟪g, μ' - μ⟫_ℝ ∈ S₀ := ⟨μ', hμ', hnorm, rfl⟩
      rw [hEmpty] at hmem; exact hmem
    change -sInf S₀ = sSup S₁
    rw [hEmpty, hEmpty₁, Real.sInf_empty, Real.sSup_empty, neg_zero]
  · obtain ⟨_, μ₀, hμ₀, hnorm₀, rfl⟩ := hNe₀
    have hNe₁ : S₁.Nonempty := ⟨⟪g, μ - μ₀⟫_ℝ, μ₀, hμ₀, hnorm₀, rfl⟩
    change -sInf S₀ = sSup S₁
    apply le_antisymm
    · rw [neg_le]
      refine le_csInf ⟨⟪g, μ₀ - μ⟫_ℝ, μ₀, hμ₀, hnorm₀, rfl⟩ ?_
      rintro _ ⟨μ', hμ', hnorm, rfl⟩
      rw [neg_le, ← inner_neg_right, neg_sub]
      exact le_csSup hS₁_bdd ⟨μ', hμ', hnorm, rfl⟩
    · refine csSup_le hNe₁ ?_
      rintro _ ⟨μ', hμ', hnorm, rfl⟩
      rw [le_neg, ← inner_neg_right, neg_sub]
      exact csInf_le (bddBelow_dualStationaritySet mdp prob π μBar θ μ) ⟨μ', hμ', hnorm, rfl⟩

private theorem inner_dualGrad_update (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ)
    (μ : EuclideanSpace ℝ (Fin n)) (i : Fin n) (δ : ℝ) :
    let μ' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update μ.ofLp i (μ i + δ))
    ‖μ' - μ‖ = |δ| ∧
      ⟪gradient (fun μ'' : EuclideanSpace ℝ (Fin n) ↦
          prob.lagrangian mdp (evalParamPolicy π θ) μ''.ofLp) μ, μ' - μ⟫_ℝ =
        (1 / (n : ℝ)) * prob.constraintValue mdp (evalParamPolicy π θ) i * δ := by
  intro μ'
  have hμ'_ne : ∀ j ≠ i, μ' j = μ j := fun j hj ↦ Function.update_of_ne hj _ μ.ofLp
  have hμ'_eq : μ' i = μ i + δ := Function.update_self i _ μ.ofLp
  have hnorm : ‖μ' - μ‖ = |δ| := by
    have hsq : ‖μ' - μ‖ ^ 2 = |δ| ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
      · change ‖μ' j - μ j‖ ^ 2 = 0
        rw [hμ'_ne j hj, sub_self, norm_zero, sq, mul_zero]
      · change ‖μ' i - μ i‖ ^ 2 = |δ| ^ 2
        rw [hμ'_eq, add_sub_cancel_left, Real.norm_eq_abs]
    nlinarith [norm_nonneg (μ' - μ), abs_nonneg δ]
  refine ⟨hnorm, ?_⟩
  rw [(hasGradientAt_lagrangianParam_dual mdp prob π θ μ).gradient, PiLp.inner_apply]
  refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
  · change ⟪(1 / (n : ℝ)) * prob.constraintValue mdp (evalParamPolicy π θ) j, μ' j - μ j⟫_ℝ = 0
    rw [hμ'_ne j hj, sub_self, inner_zero_right]
  · change ⟪(1 / (n : ℝ)) * prob.constraintValue mdp (evalParamPolicy π θ) i, μ' i - μ i⟫_ℝ = _
    rw [hμ'_eq, add_sub_cancel_left, real_inner_comm, RCLike.inner_apply, conj_trivial, mul_assoc]

private theorem dualStationarity_coord_bound (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A) {μBar : ℝ}
    {θ : GlobalParam Θ} {μ : EuclideanSpace ℝ (Fin n)} (hμ : μ ∈ dualBox n μBar)
    (i : Fin n) {δ : ℝ} (hδ_abs : |δ| ≤ 1) (hmem_i : μ i + δ ∈ Set.Icc (0 : ℝ) μBar)
    (hY : dualStationarityMetric mdp prob π μBar θ μ = 0) :
    0 ≤ prob.constraintValue mdp (evalParamPolicy π θ) i * δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
  let μ' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update μ.ofLp i (μ i + δ))
  have hμ'_mem : μ' ∈ dualBox n μBar := fun j ↦ by
    change Function.update μ.ofLp i (μ i + δ) j ∈ Set.Icc (0 : ℝ) μBar
    by_cases hj : j = i
    · subst hj; simpa [Function.update_self] using hmem_i
    · rw [Function.update_of_ne hj]; exact mem_dualBox_iff.mp hμ j
  obtain ⟨hnorm, hinner⟩ := inner_dualGrad_update mdp prob π θ μ i δ
  have hinf := csInf_le (bddBelow_dualStationaritySet mdp prob π μBar θ μ)
    ⟨μ', hμ'_mem, hnorm.trans_le hδ_abs, hinner.symm⟩
  rw [dualStationarityMetric_def] at hY
  have hmul : 0 ≤ (1 / (n : ℝ)) * (prob.constraintValue mdp (evalParamPolicy π θ) i * δ) := by
    linarith
  exact nonneg_of_mul_nonneg_right hmul (by positivity)

section GapAndKKT

variable [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
variable [∀ i, CompleteSpace (Θ i)]

/-- Combined first-order stationarity gap:
$\mathcal{E}(\theta, \mu) \coloneqq \mathcal{X}(\theta, \mu)^2 + \mathcal{Y}(\theta, \mu)^2$. -/
def stationarityGap (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (ThetaSet : Set (GlobalParam Θ)) (μBar : ℝ)
    (θ : GlobalParam Θ) (μ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (primalStationarityMetric mdp prob π ThetaSet θ μ.ofLp) ^ 2 +
    (dualStationarityMetric mdp prob π μBar θ μ) ^ 2

/-- Definitional unfolding of `stationarityGap`. -/
theorem stationarityGap_def (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (ThetaSet : Set (GlobalParam Θ)) (μBar : ℝ)
    (θ : GlobalParam Θ) (μ : EuclideanSpace ℝ (Fin n)) :
    stationarityGap mdp prob π ThetaSet μBar θ μ =
      (primalStationarityMetric mdp prob π ThetaSet θ μ.ofLp) ^ 2 +
        (dualStationarityMetric mdp prob π μBar θ μ) ^ 2 := by rfl

/-- Nonnegativity of `stationarityGap`. -/
theorem stationarityGap_nonneg (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (ThetaSet : Set (GlobalParam Θ)) (μBar : ℝ)
    (θ : GlobalParam Θ) (μ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ stationarityGap mdp prob π ThetaSet μBar θ μ := by
  rw [stationarityGap_def mdp prob]; positivity

/-- $\epsilon$-FOSP predicate: $(\theta, \mu) \in \Theta \times \mathcal{U}$
and $\mathcal{E}(\theta, \mu) \le \epsilon$. -/
def IsEpsFOSP (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (ThetaSet : Set (GlobalParam Θ)) (μBar : ℝ)
    (θ : GlobalParam Θ) (μ : EuclideanSpace ℝ (Fin n)) (eps : ℝ) : Prop :=
  θ ∈ ThetaSet ∧ μ ∈ dualBox n μBar ∧ stationarityGap mdp prob π ThetaSet μBar θ μ ≤ eps

/-- Definitional unfolding of `IsEpsFOSP`. -/
theorem isEpsFOSP_def (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (ThetaSet : Set (GlobalParam Θ)) (μBar : ℝ)
    (θ : GlobalParam Θ) (μ : EuclideanSpace ℝ (Fin n)) (eps : ℝ) :
    IsEpsFOSP mdp prob π ThetaSet μBar θ μ eps =
      (θ ∈ ThetaSet ∧ μ ∈ dualBox n μBar ∧
        stationarityGap mdp prob π ThetaSet μBar θ μ ≤ eps) := by rfl

/-- Equivalence characterization of `IsEpsFOSP`. -/
theorem isEpsFOSP_iff (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (ThetaSet : Set (GlobalParam Θ)) (μBar : ℝ)
    (θ : GlobalParam Θ) (μ : EuclideanSpace ℝ (Fin n)) (eps : ℝ) :
    IsEpsFOSP mdp prob π ThetaSet μBar θ μ eps ↔
      θ ∈ ThetaSet ∧ μ ∈ dualBox n μBar ∧
        stationarityGap mdp prob π ThetaSet μBar θ μ ≤ eps :=
  by rw [isEpsFOSP_def mdp prob]

/-- **Lemma F.6**: if `ThetaSet` is convex,
`θStar ∈ ThetaSet`, `μStar ∈ dualBox n μBar` satisfies `μStar i < μBar` for all `i`, and
`stationarityGap mdp prob π ThetaSet μBar θStar μStar = 0`, then `(θStar, μStar.ofLp)` is a
first-order stationary point (`IsFOSP`) of Eq. (5). -/
theorem lemma_kkt_equivalence (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) {ThetaSet : Set (GlobalParam Θ)} {μBar : ℝ}
    (hconv : Convex ℝ ThetaSet) (_hμBar : 0 < μBar)
    {θStar : GlobalParam Θ} {μStar : EuclideanSpace ℝ (Fin n)}
    (hθ : θStar ∈ ThetaSet) (hμ : μStar ∈ dualBox n μBar)
    (hμ_lt : ∀ i : Fin n, μStar i < μBar)
    (hgap : stationarityGap mdp prob π ThetaSet μBar θStar μStar = 0) :
    IsFOSP mdp prob π ThetaSet θStar μStar.ofLp := by
  have hx : 0 ≤ (primalStationarityMetric mdp prob π ThetaSet θStar μStar.ofLp) ^ 2 := sq_nonneg _
  have hy : 0 ≤ (dualStationarityMetric mdp prob π μBar θStar μStar) ^ 2 := sq_nonneg _
  rw [stationarityGap_def] at hgap
  have hX : primalStationarityMetric mdp prob π ThetaSet θStar μStar.ofLp = 0 :=
    sq_eq_zero_iff.mp (by linarith)
  have hY : dualStationarityMetric mdp prob π μBar θStar μStar = 0 :=
    sq_eq_zero_iff.mp (by linarith)
  have hgi : ∀ i : Fin n, 0 ≤ prob.constraintValue mdp (evalParamPolicy π θStar) i := fun i ↦ by
    let δ : ℝ := min 1 (μBar - μStar i)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (sub_pos.mpr (hμ_lt i))
    have hprod := dualStationarity_coord_bound mdp prob π hμ i
      (by rw [abs_of_pos hδ_pos]; exact min_le_left _ _)
      ⟨by linarith [(mem_dualBox_iff.mp hμ i).1], by linarith [min_le_right 1 (μBar - μStar i)]⟩ hY
    exact nonneg_of_mul_nonneg_left hprod hδ_pos
  refine ⟨hθ, fun i ↦ (mem_dualBox_iff.mp hμ i).1, hgi, fun i ↦ ?_, fun θ' hθ' ↦ ?_⟩
  · have hμi := (mem_dualBox_iff.mp hμ i).1
    rcases eq_or_lt_of_le hμi with h0 | hμi_pos
    · simp [show μStar.ofLp i = 0 from h0.symm]
    · let δ : ℝ := min 1 (μStar i)
      have hδ_pos : 0 < δ := lt_min zero_lt_one hμi_pos
      have hprod := dualStationarity_coord_bound mdp prob π hμ i
        (by rw [abs_neg, abs_of_pos hδ_pos]; exact min_le_left _ _)
        ⟨by linarith [min_le_right 1 (μStar i)], by linarith [(mem_dualBox_iff.mp hμ i).2]⟩ hY
      have hle0 : prob.constraintValue mdp (evalParamPolicy π θStar) i * μStar.ofLp i ≤ 0 := by
        have hneg : prob.constraintValue mdp (evalParamPolicy π θStar) i ≤ 0 :=
          nonpos_of_mul_nonpos_right (by linarith) hδ_pos
        exact mul_nonpos_of_nonpos_of_nonneg hneg hμi
      exact le_antisymm hle0 (mul_nonneg (hgi i) hμi)
  · by_cases hle : ‖θ' - θStar‖ ≤ 1
    · exact (le_csSup (bddAbove_primalStationaritySet mdp prob π ThetaSet θStar μStar.ofLp)
        ⟨θ', hθ', hle, rfl⟩).trans_eq hX
    · push Not at hle
      have hnorm_pos : 0 < ‖θ' - θStar‖ := lt_trans zero_lt_one hle
      let t : ℝ := ‖θ' - θStar‖⁻¹
      have ht_pos : 0 < t := inv_pos.mpr hnorm_pos
      let θ'' : GlobalParam Θ := (1 - t) • θStar + t • θ'
      have hdiff : θ'' - θStar = t • (θ' - θStar) := by
        dsimp only [θ'']; rw [sub_smul, one_smul, smul_sub]; abel
      have hnorm'' : ‖θ'' - θStar‖ ≤ 1 := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le,
          show t * ‖θ' - θStar‖ = 1 from inv_mul_cancel₀ hnorm_pos.ne']
      have hsup := le_csSup (bddAbove_primalStationaritySet mdp prob π ThetaSet θStar μStar.ofLp)
        ⟨θ'', hconv hθ hθ' (sub_nonneg.mpr (inv_le_one_iff₀.mpr (Or.inr hle.le))) ht_pos.le
          (by ring), hnorm'', rfl⟩
      rw [hdiff, real_inner_smul_right, ← primalStationarityMetric_def, hX] at hsup
      exact nonpos_of_mul_nonpos_right hsup ht_pos

/-- Corollary of `lemma_kkt_equivalence` when `μStar ∈ interior (dualBox n μBar)`. -/
theorem lemma_kkt_equivalence_of_mem_interior (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    {ThetaSet : Set (GlobalParam Θ)} {μBar : ℝ} (hconv : Convex ℝ ThetaSet) (hμBar : 0 < μBar)
    {θStar : GlobalParam Θ} {μStar : EuclideanSpace ℝ (Fin n)}
    (hθ : θStar ∈ ThetaSet) (hμ_int : μStar ∈ interior (dualBox n μBar))
    (hgap : stationarityGap mdp prob π ThetaSet μBar θStar μStar = 0) :
    IsFOSP mdp prob π ThetaSet θStar μStar.ofLp :=
  lemma_kkt_equivalence mdp prob π hconv hμBar hθ (interior_subset hμ_int)
    (fun i ↦ (mem_interior_dualBox_iff.mp hμ_int i).2) hgap

end GapAndKKT

end StationarityMetricsAndKKTEquivalence

section DualBoundedness

/-- **Lemma F.3** (`app/appendix3.tex:76–92`, strong duality and boundedness of optimal
dual multiplier in centralized general-utility RL): if `f, g : (S × A → ℝ) → ℝ` are concave on
`Set.univ`, `closure (lam '' ThetaSet)` is convex, Slater's condition holds at `θTilde ∈ ThetaSet`
with `0 < ξ ≤ g (lam θTilde)`, and `θStar ∈ ThetaSet` is constrained optimal, then there exists
$\mu^\star \in [0, (f(\lambda^{\pi_{\theta^\star}}) - f(\lambda^{\pi_{\widetilde{\theta}}})) / \xi]$
achieving strong duality and complementary slackness. -/
theorem lemma_boundedness_dual {S A Θ : Type*} [Finite S] [Finite A]
    (ThetaSet : Set Θ) (lam : Θ → S × A → ℝ) (f g : (S × A → ℝ) → ℝ)
    (hf_conc : ConcaveOn ℝ Set.univ f) (hg_conc : ConcaveOn ℝ Set.univ g)
    (hconv : Convex ℝ (closure (lam '' ThetaSet)))
    {θTilde θStar : Θ} {ξ : ℝ}
    (hθTilde : θTilde ∈ ThetaSet) (hξ : 0 < ξ) (hslater : ξ ≤ g (lam θTilde))
    (hθStar : θStar ∈ ThetaSet) (hfeas : 0 ≤ g (lam θStar))
    (hopt : ∀ θ ∈ ThetaSet, 0 ≤ g (lam θ) → f (lam θ) ≤ f (lam θStar)) :
    ∃ μStar : ℝ,
      0 ≤ μStar ∧
      μStar ≤ (f (lam θStar) - f (lam θTilde)) / ξ ∧
      (∀ θ ∈ ThetaSet, f (lam θ) + μStar * g (lam θ) ≤ f (lam θStar)) ∧
      f (lam θStar) + μStar * g (lam θStar) = f (lam θStar) := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite A
  have hf_cont : Continuous f := continuousOn_univ.mp (hf_conc.continuousOn isOpen_univ)
  have hg_cont : Continuous g := continuousOn_univ.mp (hg_conc.continuousOn isOpen_univ)
  let B : Set (ℝ × ℝ) :=
    { p : ℝ × ℝ | ∃ l ∈ closure (lam '' ThetaSet), -g l < p.1 ∧ p.2 < f l }
  have hB_conv : Convex ℝ B := by
    rintro ⟨u₁, t₁⟩ ⟨l₁, hl₁, hu₁, ht₁⟩ ⟨u₂, t₂⟩ ⟨l₂, hl₂, hu₂, ht₂⟩ a b ha hb hab
    refine ⟨a • l₁ + b • l₂, hconv hl₁ hl₂ ha hb hab, ?_, ?_⟩
    · have hg_ineq : a * g l₁ + b * g l₂ ≤ g (a • l₁ + b • l₂) := by
        simpa [smul_eq_mul] using hg_conc.2 (Set.mem_univ l₁) (Set.mem_univ l₂) ha hb hab
      have hstrict : -(a * g l₁ + b * g l₂) < a * u₁ + b * u₂ := by
        rcases eq_or_lt_of_le ha with rfl | _
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hu₂
        · nlinarith
      change -g (a • l₁ + b • l₂) < a * u₁ + b * u₂; linarith
    · have hf_ineq : a * f l₁ + b * f l₂ ≤ f (a • l₁ + b • l₂) := by
        simpa [smul_eq_mul] using hf_conc.2 (Set.mem_univ l₁) (Set.mem_univ l₂) ha hb hab
      have hstrict : a * t₁ + b * t₂ < a * f l₁ + b * f l₂ := by
        rcases eq_or_lt_of_le ha with rfl | _
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using ht₂
        · nlinarith
      change a * t₁ + b * t₂ < f (a • l₁ + b • l₂); linarith
  have hB_open : IsOpen B := by
    have hBeq : B = ⋃ l ∈ closure (lam '' ThetaSet), Set.Ioi (-g l) ×ˢ Set.Iio (f l) := by
      ext ⟨u, t⟩
      simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioi, Set.mem_Iio,
        exists_prop]
    rw [hBeq]
    exact isOpen_biUnion fun _ _ ↦ isOpen_Ioi.prod isOpen_Iio
  have hnotMem : ((0 : ℝ), f (lam θStar)) ∉ B := by
    rintro ⟨l, hl, hgu, hft⟩
    let U : Set (S × A → ℝ) := { l' | 0 < g l' ∧ f (lam θStar) < f l' }
    have hU_open : IsOpen U := (isOpen_Ioi.preimage hg_cont).inter (isOpen_Ioi.preimage hf_cont)
    obtain ⟨l', hl'U, θ, hθ, rfl⟩ :=
      mem_closure_iff.mp hl U hU_open ⟨by dsimp at hgu; linarith, hft⟩
    linarith [hopt θ hθ hl'U.1.le, hl'U.2]
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hB_conv hB_open hnotMem
  let α : ℝ := φ (1, 0)
  let β : ℝ := φ (0, 1)
  have hφ_eval : ∀ u t : ℝ, φ (u, t) = α * u + β * t := fun u t ↦ by
    have hdecomp : (u, t) = u • (1, (0 : ℝ)) + t • (0, (1 : ℝ)) := Prod.ext (by simp) (by simp)
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [α, β]; ring
  have hsep : ∀ θ ∈ ThetaSet, ∀ u t : ℝ, -g (lam θ) < u → t < f (lam θ) →
      β * f (lam θStar) < α * u + β * t := fun θ hθ u t hu ht ↦ by
    have hlt := hφ (u, t) ⟨lam θ, subset_closure ⟨θ, hθ, rfl⟩, hu, ht⟩
    rw [hφ_eval 0 (f (lam θStar)), hφ_eval u t, mul_zero, zero_add] at hlt
    exact hlt
  have hα_nonneg : 0 ≤ α := by
    by_contra hlt; push Not at hlt
    let t0 : ℝ := f (lam θStar) - 1
    let c : ℝ := (β * f (lam θStar) - β * t0 - 1) / α
    let u0 : ℝ := max (1 - g (lam θStar)) c
    have hlt' := hsep θStar hθStar u0 t0 (by linarith [le_max_left (1 - g (lam θStar)) c])
      (by dsimp only [t0]; linarith)
    have hαu : α * u0 ≤ α * c := mul_le_mul_of_nonpos_left (le_max_right _ _) hlt.le
    have hαc : α * c = β * f (lam θStar) - β * t0 - 1 := mul_div_cancel₀ _ hlt.ne
    linarith
  have hβ_nonpos : β ≤ 0 := by
    by_contra hlt; push Not at hlt
    let u0 : ℝ := 1 - g (lam θStar)
    let c : ℝ := (β * f (lam θStar) - α * u0 - 1) / β
    let t0 : ℝ := min (f (lam θStar) - 1) c
    have hlt' := hsep θStar hθStar u0 t0 (by dsimp only [u0]; linarith)
      (by linarith [min_le_left (f (lam θStar) - 1) c])
    have hβt : β * t0 ≤ β * c := mul_le_mul_of_nonneg_left (min_le_right _ _) hlt.le
    have hβc : β * c = β * f (lam θStar) - α * u0 - 1 := mul_div_cancel₀ _ hlt.ne'
    linarith
  have hβ_neg : β < 0 := lt_of_le_of_ne hβ_nonpos fun hβ0 ↦ by
    have hlt' := hsep θTilde hθTilde 0 (f (lam θTilde) - 1) (by linarith) (by linarith)
    rw [hβ0, zero_mul, mul_zero, zero_mul, add_zero] at hlt'
    exact lt_irrefl 0 hlt'
  have hnegβ_pos : 0 < -β := neg_pos.mpr hβ_neg
  let μStar : ℝ := α / (-β)
  have hμStar_nonneg : 0 ≤ μStar := div_nonneg hα_nonneg hnegβ_pos.le
  have hdual_ineq : ∀ θ ∈ ThetaSet, f (lam θ) + μStar * g (lam θ) ≤ f (lam θStar) := by
    intro θ hθ
    have hbase : β * f (lam θStar) ≤ -α * g (lam θ) + β * f (lam θ) := by
      by_contra hbad; push Not at hbad
      let d : ℝ := (-α * g (lam θ) + β * f (lam θ)) - β * f (lam θStar)
      have hαβ_pos : 0 < α - β := by linarith
      let ε : ℝ := (-d) / (2 * (α - β))
      have hε_pos : 0 < ε := div_pos (neg_pos.mpr (by dsimp only [d]; linarith)) (by positivity)
      have hlt' := hsep θ hθ (-g (lam θ) + ε) (f (lam θ) - ε) (by linarith) (by linarith)
      have hprod : (α - β) * ε = (-d) / 2 := by dsimp only [ε]; field_simp [hαβ_pos.ne']
      linarith
    have hmul : (-β) * (f (lam θ) + μStar * g (lam θ)) ≤ (-β) * f (lam θStar) := by
      have hlhs : (-β) * (f (lam θ) + μStar * g (lam θ)) = -β * f (lam θ) + α * g (lam θ) := by
        dsimp only [μStar]; field_simp [hβ_neg.ne]; ring
      linarith
    exact le_of_mul_le_mul_left hmul hnegβ_pos
  exact ⟨μStar, hμStar_nonneg, (le_div_iff₀ hξ).mpr
      (by linarith [hdual_ineq θTilde hθTilde, mul_le_mul_of_nonneg_left hslater hμStar_nonneg]),
    hdual_ineq, le_antisymm (hdual_ineq θStar hθStar)
      (le_add_of_nonneg_right (mul_nonneg hμStar_nonneg hfeas))⟩

end DualBoundedness

section LagrangianPropertiesAndSmoothness

variable {n : ℕ} {Θ S A : Fin n → Type*}
variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

private theorem continuousOn_eucGrad_of_utilityLipschitz {i : Fin n}
    {u : (S i × A i → ℝ) → ℝ} {γ L_lam : ℝ} (hL : 0 < L_lam)
    (hlip : ∀ lam₁ ∈ localOccupancySubsimplex (S i) (A i) γ,
      ∀ lam₂ ∈ localOccupancySubsimplex (S i) (A i) γ,
        ‖eucGrad u lam₁ - eucGrad u lam₂‖ ≤ L_lam * localOccL2Norm (lam₁ - lam₂)) :
    ContinuousOn (eucGrad u) (localOccupancySubsimplex (S i) (A i) γ) := by
  rw [Metric.continuousOn_iff]
  intro lam₁ h₁ ε hε
  let C : ℝ := L_lam * Real.sqrt (Fintype.card (S i × A i)) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC_pos, fun lam₂ h₂ hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  calc
    ‖eucGrad u lam₂ - eucGrad u lam₁‖ ≤ L_lam * localOccL2Norm (lam₂ - lam₁) := hlip _ h₂ _ h₁
    _ ≤ (L_lam * Real.sqrt (Fintype.card (S i × A i))) * ‖lam₂ - lam₁‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (localOccL2Norm_le_sqrt_card_mul_pi_norm _) hL.le
    _ ≤ (L_lam * Real.sqrt (Fintype.card (S i × A i))) * (ε / C) :=
        mul_le_mul_of_nonneg_left hdist.le (by positivity)
    _ < C * (ε / C) := mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) (div_pos hε hC_pos)
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

private theorem continuous_localOccL2Norm {ι : Type*} [Fintype ι] :
    Continuous (localOccL2Norm : (ι → ℝ) → ℝ) := by
  change Continuous fun v : ι → ℝ ↦ Real.sqrt (∑ p : ι, (v p) ^ 2)
  fun_prop

/-- **Lemma F.5, Part I**: under `HasUtilityLipschitzGrad`, the
Euclidean gradients $\nabla_{\lambda_i} f_i(\lambda_i)$ and $\nabla_{\lambda_i} g_i(\lambda_i)$
are uniformly bounded in $\ell_2$-norm over the compact local occupancy sub-simplices
$\mathcal{B}_i$. -/
theorem lemma_properties_shadowReward_bound (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) {L_lam : ℝ}
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam) :
    ∃ M_r : ℝ, 0 < M_r ∧
      ∀ (i : Fin n) (lam : S i × A i → ℝ),
        lam ∈ localOccupancySubsimplex (S i) (A i) mdp.discount →
          localOccL2Norm (eucGrad (prob.f i) lam) ≤ M_r ∧
            localOccL2Norm (eucGrad (prob.g i) lam) ≤ M_r := by
  have hper : ∀ i : Fin n, ∃ M_i : ℝ, 0 ≤ M_i ∧
      ∀ lam ∈ localOccupancySubsimplex (S i) (A i) mdp.discount,
        localOccL2Norm (eucGrad (prob.f i) lam) ≤ M_i ∧
          localOccL2Norm (eucGrad (prob.g i) lam) ≤ M_i := fun i ↦ by
    have hcomp := isCompact_localOccupancySubsimplex (Si := S i) (Ai := A i) mdp.discount_lt_one
    have hne : (localOccupancySubsimplex (S i) (A i) mdp.discount).Nonempty :=
      ⟨0, zero_mem_localOccupancySubsimplex mdp.discount_lt_one⟩
    obtain ⟨lf, _, hlf⟩ := hcomp.exists_isMaxOn hne (continuous_localOccL2Norm.comp_continuousOn
      (continuousOn_eucGrad_of_utilityLipschitz hutil.1 fun l₁ h₁ l₂ h₂ ↦
        ((hutil.2 i).2 l₁ h₁ l₂ h₂).1))
    obtain ⟨lg, _, hlg⟩ := hcomp.exists_isMaxOn hne (continuous_localOccL2Norm.comp_continuousOn
      (continuousOn_eucGrad_of_utilityLipschitz hutil.1 fun l₁ h₁ l₂ h₂ ↦
        ((hutil.2 i).2 l₁ h₁ l₂ h₂).2))
    exact ⟨max (localOccL2Norm (eucGrad (prob.f i) lf)) (localOccL2Norm (eucGrad (prob.g i) lg)),
      le_max_of_le_left (localOccL2Norm_nonneg _), fun lam hlam ↦
        ⟨(hlf hlam).trans (le_max_left _ _), (hlg hlam).trans (le_max_right _ _)⟩⟩
  choose M hM using hper
  refine ⟨1 + ∑ i : Fin n, M i,
    by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ (hM i).1],
    fun i lam hlam ↦ ?_⟩
  have hMi := Finset.single_le_sum (fun j _ ↦ (hM j).1) (Finset.mem_univ i)
  exact ⟨((hM i).2 lam hlam).1.trans (by linarith), ((hM i).2 lam hlam).2.trans (by linarith)⟩

/-- Corollary of `lemma_properties_shadowReward_bound` for `shadowReward` at every factorized
policy $\pi$. -/
theorem lemma_properties_shadowReward_bound_policy (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) {L_lam : ℝ}
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam) :
    ∃ M_r : ℝ, 0 < M_r ∧
      ∀ (π : FactorizedPolicy S A) (i : Fin n),
        localOccL2Norm (shadowReward i (prob.f i) mdp π) ≤ M_r ∧
          localOccL2Norm (shadowReward i (prob.g i) mdp π) ≤ M_r := by
  obtain ⟨M_r, hM_r_pos, hM_r⟩ := lemma_properties_shadowReward_bound mdp prob hutil
  refine ⟨M_r, hM_r_pos, fun π i ↦ ?_⟩
  rw [shadowReward_def, shadowReward_def]
  exact hM_r i _ (localOccupancy_mem_localOccupancySubsimplex mdp π i)

section WithParamSpace

variable [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
variable [∀ i, CompleteSpace (Θ i)]

omit [∀ i, Fintype (S i)] in
private theorem norm_globalScore_le (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ)
    (s : GlobalState S) (a : GlobalAction A) {M_π : ℝ} (hM_π : 0 ≤ M_π)
    (hpos : ∀ j s' aj, 0 < (π j (θ j) s' aj).toReal)
    (hdiff : ∀ j s' aj, DifferentiableAt ℝ (fun θj' ↦ (π j θj' s' aj).toReal) (θ j))
    (hscore : ∀ j s' aj, ‖localScore π j (θ j) s' aj‖ ≤ M_π) :
    ‖globalScore π θ s a‖ ≤ Real.sqrt n * M_π := by
  have hsq : ‖globalScore π θ s a‖ ^ 2 ≤ (Real.sqrt n * M_π) ^ 2 := by
    rw [norm_sq_globalScore_eq_sum π θ s a (fun j ↦ hpos j s (a j)) (fun j ↦ hdiff j s (a j))]
    calc
      ∑ j : Fin n, ‖localScore π j (θ j) s (a j)‖ ^ 2 ≤ ∑ _j : Fin n, M_π ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          sq_le_sq' (by linarith [norm_nonneg (localScore π j (θ j) s (a j))]) (hscore j s (a j))
      _ = (Real.sqrt n * M_π) ^ 2 := by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hprod_nonneg : 0 ≤ Real.sqrt n * M_π := mul_nonneg (Real.sqrt_nonneg n) hM_π
  nlinarith [norm_nonneg (globalScore π θ s a)]

private theorem norm_discountedPolicyScoreSum_le (mdp : MultiAgentCMDP n S A)
    (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ)
    (Q : GlobalState S → GlobalAction A → ℝ) {B_Q M_π : ℝ}
    (hB_Q : 0 ≤ B_Q) (hM_π : 0 ≤ M_π)
    (hpos : ∀ j s aj, 0 < (π j (θ j) s aj).toReal)
    (hdiff : ∀ j s aj, DifferentiableAt ℝ (fun θj' ↦ (π j θj' s aj).toReal) (θ j))
    (hscore : ∀ j s aj, ‖localScore π j (θ j) s aj‖ ≤ M_π)
    (hQ : ∀ s a, |Q s a| ≤ B_Q) :
    ‖(1 - mdp.discount)⁻¹ • ∑ s : GlobalState S,
        discountedStateOccupancy mdp (evalParamPolicy π θ) s •
          ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
            (Q s a • globalScore π θ s a)‖ ≤
      (1 - mdp.discount)⁻¹ * (B_Q * (Real.sqrt n * M_π)) := by
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1γ.le)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (inv_nonneg.mpr h1γ.le)
  calc
    ∑ s : GlobalState S, ‖discountedStateOccupancy mdp (evalParamPolicy π θ) s •
        ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal •
          (Q s a • globalScore π θ s a)‖
      ≤ ∑ s : GlobalState S, discountedStateOccupancy mdp (evalParamPolicy π θ) s *
          (B_Q * (Real.sqrt n * M_π)) := Finset.sum_le_sum fun s _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (discountedStateOccupancy_nonneg _ _ s)]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_)
          (discountedStateOccupancy_nonneg _ _ s)
        calc
          ∑ a : GlobalAction A, ‖(globalPolicy (evalParamPolicy π θ) s a).toReal •
              (Q s a • globalScore π θ s a)‖
            ≤ ∑ a : GlobalAction A, (globalPolicy (evalParamPolicy π θ) s a).toReal *
                (B_Q * (Real.sqrt n * M_π)) := Finset.sum_le_sum fun a _ ↦ by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (hQ s a)
                (norm_globalScore_le π θ s a hM_π hpos hdiff hscore) (norm_nonneg _) hB_Q)
                ENNReal.toReal_nonneg
          _ = B_Q * (Real.sqrt n * M_π) := by
              rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    _ = B_Q * (Real.sqrt n * M_π) := by
        rw [← Finset.sum_mul, sum_discountedStateOccupancy, one_mul]

private theorem abs_shadowQValue_le (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A)
    (i : Fin n) (u : (S i × A i → ℝ) → ℝ) {M_r : ℝ}
    (hMr : localOccL2Norm (eucGrad u (fun p ↦ localOccupancy mdp π i p.1 p.2)) ≤ M_r)
    (s : GlobalState S) (a : GlobalAction A) :
    |shadowQValue i u mdp π s a| ≤ M_r / (1 - mdp.discount) := by
  rw [shadowQValue_def]
  refine abs_localRewardQValue_le mdp π i _ (fun p ↦ ?_) s a
  rw [shadowReward_def]
  exact (abs_apply_le_localOccL2Norm _ p).trans hMr

/-- Uniform gradient norm bound on each local constraint value:
$\|\nabla_\theta G_i(\theta)\|_2 \le \frac{\sqrt{n}\,M_r M_\pi}{(1 - \gamma)^2}$
(`app/appendix3.tex:190`). -/
theorem norm_gradient_constraintValue_le (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    {ThetaSet : Set (GlobalParam Θ)} {L_lam M_π L_θ M_r : ℝ}
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hMr_nonneg : 0 ≤ M_r)
    (hMr : ∀ (j : Fin n) (lam : S j × A j → ℝ),
      lam ∈ localOccupancySubsimplex (S j) (A j) mdp.discount →
        localOccL2Norm (eucGrad (prob.g j) lam) ≤ M_r)
    {θ : GlobalParam Θ} (hθ : θ ∈ ThetaSet) (i : Fin n) :
    ‖gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ‖ ≤
      Real.sqrt n * M_r * M_π / (1 - mdp.discount) ^ 2 := by
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  obtain ⟨hscore, _, _⟩ := hpol.2.2.1 θ hθ
  have hgrad := hasGradientAt_localUtilityParam mdp π i (prob.g i) θ
    (fun j s aj ↦ (hscore j s aj).1) (fun j s aj ↦ (hscore j s aj).2.1)
    ((hutil.2 i).1 _ (localOccupancy_mem_localOccupancySubsimplex mdp _ i)).2
  have heq : (fun θ' ↦ prob.constraintValue mdp (evalParamPolicy π θ') i) =
      fun θ' ↦ prob.g i (fun p ↦ localOccupancy mdp (evalParamPolicy π θ') i p.1 p.2) :=
    funext fun θ' ↦ SafeMARLProblem.constraintValue_def mdp prob (evalParamPolicy π θ') i
  rw [heq, hgrad.gradient]
  refine (norm_discountedPolicyScoreSum_le mdp π θ _ (div_nonneg hMr_nonneg h1γ.le) hpol.1.le
    (fun j s aj ↦ (hscore j s aj).1) (fun j s aj ↦ (hscore j s aj).2.1)
    (fun j s aj ↦ (hscore j s aj).2.2)
    (abs_shadowQValue_le mdp (evalParamPolicy π θ) i (prob.g i)
      (hMr i _ (localOccupancy_mem_localOccupancySubsimplex mdp _ i)))).trans_eq ?_
  field_simp [h1γ.ne']

/-- **Lemma F.5, Part II**: under `HasUtilityLipschitzGrad`,
`HasBoundedScoreAndSmoothUtilities`, and $0 < \overline{\mu}$, both the Lagrangian and its
primal gradient are uniformly bounded on $\Theta \times \mathcal{U}$, with explicit bounds
$M_L = M_f + \overline{\mu} M_g$ and
$M_\theta = \max(1, \sqrt{n}) (1 + \overline{\mu}) M_r M_\pi / (1 - \gamma)^2$. -/
theorem lemma_properties_lagrangian_bound (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    {ThetaSet : Set (GlobalParam Θ)} {L_lam M_π L_θ μBar : ℝ}
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hμBar : 0 < μBar) :
    ∃ M_L M_θ : ℝ, 0 < M_L ∧ 0 < M_θ ∧
      ∀ θ ∈ ThetaSet, ∀ μ ∈ dualBox n μBar,
        |prob.lagrangian mdp (evalParamPolicy π θ) μ.ofLp| ≤ M_L ∧
          ‖gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ.ofLp) θ‖ ≤ M_θ := by
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  obtain ⟨M_r, hM_r_pos, hM_r⟩ := lemma_properties_shadowReward_bound mdp prob hutil
  have hval : ∀ i : Fin n, ∃ M_fi M_gi : ℝ, 0 ≤ M_fi ∧ 0 ≤ M_gi ∧
      ∀ lam ∈ localOccupancySubsimplex (S i) (A i) mdp.discount,
        |prob.f i lam| ≤ M_fi ∧ |prob.g i lam| ≤ M_gi := fun i ↦ by
    have hcomp := isCompact_localOccupancySubsimplex (Si := S i) (Ai := A i) mdp.discount_lt_one
    have hne : (localOccupancySubsimplex (S i) (A i) mdp.discount).Nonempty :=
      ⟨0, zero_mem_localOccupancySubsimplex mdp.discount_lt_one⟩
    obtain ⟨lf, _, hlf⟩ := hcomp.exists_isMaxOn hne (continuous_abs.comp_continuousOn
      fun lam hlam ↦ (((hutil.2 i).1 lam hlam).1.continuousAt).continuousWithinAt)
    obtain ⟨lg, _, hlg⟩ := hcomp.exists_isMaxOn hne (continuous_abs.comp_continuousOn
      fun lam hlam ↦ (((hutil.2 i).1 lam hlam).2.continuousAt).continuousWithinAt)
    exact ⟨|prob.f i lf|, |prob.g i lg|, abs_nonneg _, abs_nonneg _,
      fun lam hlam ↦ ⟨hlf hlam, hlg hlam⟩⟩
  choose M_fi M_gi hM_fi_nonneg hM_gi_nonneg hval_bound using hval
  let M_f : ℝ := 1 + ∑ i : Fin n, M_fi i
  let M_g : ℝ := 1 + ∑ i : Fin n, M_gi i
  let M_L : ℝ := M_f + μBar * M_g
  let M_θ : ℝ := max 1 (Real.sqrt n) * (1 + μBar) * M_r * M_π / (1 - mdp.discount) ^ 2
  have hM_f_pos : 0 < M_f :=
    by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hM_fi_nonneg i]
  have hM_g_pos : 0 < M_g :=
    by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hM_gi_nonneg i]
  have hM_L_pos : 0 < M_L := by dsimp only [M_L]; positivity
  have hM_θ_pos : 0 < M_θ := by
    have hM_π_pos : 0 < M_π := hpol.1
    have hmax_pos : (0 : ℝ) < max 1 (Real.sqrt n) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp only [M_θ]; positivity
  refine ⟨M_L, M_θ, hM_L_pos, hM_θ_pos, fun θ hθ μ hμ ↦ ⟨?_, ?_⟩⟩
  · rw [SafeMARLProblem.lagrangian_eq_avg]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simpa using hM_L_pos.le
    · have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc
        1 / (n : ℝ) * |∑ i : Fin n, (prob.f i (fun p ↦ localOccupancy mdp (evalParamPolicy π θ)
            i p.1 p.2) + μ.ofLp i * prob.constraintValue mdp (evalParamPolicy π θ) i)|
          ≤ 1 / (n : ℝ) * ∑ _i : Fin n, M_L := mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
              have hlam := localOccupancy_mem_localOccupancySubsimplex mdp (evalParamPolicy π θ) i
              have hf_le : |prob.f i (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2)|
                  ≤ M_f := ((hval_bound i _ hlam).1).trans (by
                have hs := Finset.single_le_sum (fun j _ ↦ hM_fi_nonneg j) (Finset.mem_univ i)
                dsimp only [M_f]; linarith)
              have hg_le : |prob.constraintValue mdp (evalParamPolicy π θ) i| ≤ M_g := by
                rw [SafeMARLProblem.constraintValue_def]
                exact ((hval_bound i _ hlam).2).trans (by
                  have hs := Finset.single_le_sum (fun j _ ↦ hM_gi_nonneg j) (Finset.mem_univ i)
                  dsimp only [M_g]; linarith)
              have hμi := mem_dualBox_iff.mp hμ i
              have habs := abs_add_le
                (prob.f i (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) i p.1 p.2))
                (μ.ofLp i * prob.constraintValue mdp (evalParamPolicy π θ) i)
              rw [abs_mul, abs_of_nonneg hμi.1] at habs
              exact habs.trans (add_le_add hf_le
                (mul_le_mul hμi.2 hg_le (abs_nonneg _) hμBar.le)))) (by positivity)
        _ = M_L := by simp [hn_real.ne']
  · obtain ⟨hscore, _, _⟩ := hpol.2.2.1 θ hθ
    have hgrad := hasGradientAt_lagrangianParam mdp prob π θ μ.ofLp
      (fun j s aj ↦ (hscore j s aj).1) (fun j s aj ↦ (hscore j s aj).2.1)
      (fun j ↦ ((hutil.2 j).1 _ (localOccupancy_mem_localOccupancySubsimplex mdp _ j)).1)
      (fun j ↦ ((hutil.2 j).1 _ (localOccupancy_mem_localOccupancySubsimplex mdp _ j)).2)
    rw [hgrad.gradient]
    let Qsum : GlobalState S → GlobalAction A → ℝ := fun s a ↦
      (1 / (n : ℝ)) * ∑ j : Fin n,
        (shadowQValue j (prob.f j) mdp (evalParamPolicy π θ) s a +
          μ.ofLp j * shadowQValue j (prob.g j) mdp (evalParamPolicy π θ) s a)
    have hQsum : ∀ s a, |Qsum s a| ≤ (1 + μBar) * M_r / (1 - mdp.discount) := fun s a ↦ by
      dsimp only [Qsum]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp only [Nat.cast_zero, div_zero, zero_mul, abs_zero]; positivity
      · have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc
          1 / (n : ℝ) * |∑ j : Fin n, (shadowQValue j (prob.f j) mdp (evalParamPolicy π θ) s a +
              μ.ofLp j * shadowQValue j (prob.g j) mdp (evalParamPolicy π θ) s a)|
            ≤ 1 / (n : ℝ) * ∑ _j : Fin n, ((1 + μBar) * M_r / (1 - mdp.discount)) :=
              mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun j _ ↦ by
                  have hlam :=
                    localOccupancy_mem_localOccupancySubsimplex mdp (evalParamPolicy π θ) j
                  have hqf := abs_shadowQValue_le mdp (evalParamPolicy π θ) j (prob.f j)
                    (hM_r j _ hlam).1 s a
                  have hqg := abs_shadowQValue_le mdp (evalParamPolicy π θ) j (prob.g j)
                    (hM_r j _ hlam).2 s a
                  have hμj := mem_dualBox_iff.mp hμ j
                  have habs := abs_add_le
                    (shadowQValue j (prob.f j) mdp (evalParamPolicy π θ) s a)
                    (μ.ofLp j * shadowQValue j (prob.g j) mdp (evalParamPolicy π θ) s a)
                  rw [abs_mul, abs_of_nonneg hμj.1] at habs
                  exact habs.trans ((add_le_add hqf
                    (mul_le_mul hμj.2 hqg (abs_nonneg _) hμBar.le)).trans_eq (by ring))))
                (by positivity)
          _ = (1 + μBar) * M_r / (1 - mdp.discount) := by simp [hn_real.ne']
    have hbound := norm_discountedPolicyScoreSum_le mdp π θ Qsum (by positivity) hpol.1.le
      (fun j s aj ↦ (hscore j s aj).1) (fun j s aj ↦ (hscore j s aj).2.1)
      (fun j s aj ↦ (hscore j s aj).2.2) hQsum
    have hrew : (1 - mdp.discount)⁻¹ * (((1 + μBar) * M_r / (1 - mdp.discount)) *
          (Real.sqrt n * M_π)) =
        Real.sqrt n * ((1 + μBar) * M_r * M_π / (1 - mdp.discount) ^ 2) := by
      field_simp [h1γ.ne']
    have hM_π_pos : 0 < M_π := hpol.1
    exact hbound.trans (by
      rw [hrew]
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans_eq
        (by dsimp only [M_θ]; ring))

private theorem gradient_lagrangianParam_eq_add_sum (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    {ThetaSet : Set (GlobalParam Θ)} {M_π L_θ : ℝ}
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    {θ : GlobalParam Θ} (hθ : θ ∈ ThetaSet) (μ : Fin n → ℝ) :
    gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ) θ =
      gradient (fun θ'' ↦ prob.globalObjective mdp (evalParamPolicy π θ'')) θ +
        (1 / (n : ℝ)) • ∑ i : Fin n, μ i •
          gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ := by
  obtain ⟨_, hF_diff, hG_diff⟩ := hpol.2.2.1 θ hθ
  have hsum : HasFDerivAt
      (fun θ'' ↦ prob.globalObjective mdp (evalParamPolicy π θ'') +
        (1 / (n : ℝ)) * ∑ i : Fin n, μ i * prob.constraintValue mdp (evalParamPolicy π θ'') i)
      (InnerProductSpace.toDual ℝ (GlobalParam Θ)
        (gradient (fun θ'' ↦ prob.globalObjective mdp (evalParamPolicy π θ'')) θ +
          (1 / (n : ℝ)) • ∑ i : Fin n, μ i •
            gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ)) θ := by
    have hf := (hasGradientAt_iff_hasFDerivAt.mp hF_diff.hasGradientAt).add
      (((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        (hasGradientAt_iff_hasFDerivAt.mp (hG_diff i).hasGradientAt).const_mul (μ i))).const_smul
          (1 / (n : ℝ)))
    convert hf using 1
    simp only [map_add, map_smul, map_sum]
  have heq : (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ) =
      fun θ'' ↦ prob.globalObjective mdp (evalParamPolicy π θ'') +
        (1 / (n : ℝ)) * ∑ i : Fin n, μ i * prob.constraintValue mdp (evalParamPolicy π θ'') i :=
    funext fun θ'' ↦ SafeMARLProblem.lagrangian_def mdp prob (evalParamPolicy π θ'') μ
  rw [heq]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hsum).gradient

/-- Primal Lipschitz gradient bound in $\theta$: for $\theta, \theta' \in \Theta$ and
$\mu \in \mathcal{U}$,
$\|\nabla_\theta \mathcal{L}(\theta, \mu) - \nabla_\theta \mathcal{L}(\theta', \mu)\|_2
\le (1 + \overline{\mu}) L_\theta \|\theta - \theta'\|_2$. -/
theorem norm_gradient_lagrangian_sub_theta_le (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    {ThetaSet : Set (GlobalParam Θ)} {M_π L_θ μBar : ℝ}
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hμBar : 0 ≤ μBar) {θ θ' : GlobalParam Θ} (hθ : θ ∈ ThetaSet) (hθ' : θ' ∈ ThetaSet)
    {μ : EuclideanSpace ℝ (Fin n)} (hμ : μ ∈ dualBox n μBar) :
    ‖gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ.ofLp) θ -
        gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ.ofLp) θ'‖ ≤
      (1 + μBar) * L_θ * ‖θ - θ'‖ := by
  rw [gradient_lagrangianParam_eq_add_sum mdp prob π hpol hθ μ.ofLp,
    gradient_lagrangianParam_eq_add_sum mdp prob π hpol hθ' μ.ofLp]
  have hsplit :
      (gradient (fun θ'' ↦ prob.globalObjective mdp (evalParamPolicy π θ'')) θ +
          (1 / (n : ℝ)) • ∑ i : Fin n, μ.ofLp i •
            gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ) -
        (gradient (fun θ'' ↦ prob.globalObjective mdp (evalParamPolicy π θ'')) θ' +
          (1 / (n : ℝ)) • ∑ i : Fin n, μ.ofLp i •
            gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ') =
      (gradient (fun θ'' ↦ prob.globalObjective mdp (evalParamPolicy π θ'')) θ -
          gradient (fun θ'' ↦ prob.globalObjective mdp (evalParamPolicy π θ'')) θ') +
        (1 / (n : ℝ)) • ∑ i : Fin n, μ.ofLp i •
          (gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ -
            gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ') := by
    simp only [smul_sub, Finset.sum_sub_distrib]; abel
  rw [hsplit]
  obtain ⟨hF_lip, hG_lip⟩ := hpol.2.2.2 θ hθ θ' hθ'
  refine (norm_add_le _ _).trans ?_
  have hsum_bound :
      ‖(1 / (n : ℝ)) • ∑ i : Fin n, μ.ofLp i •
          (gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ -
            gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ')‖ ≤
        μBar * L_θ * ‖θ - θ'‖ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simpa using mul_nonneg (mul_nonneg hμBar hpol.2.1.le) (norm_nonneg _)
    · have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc
        1 / (n : ℝ) * ‖∑ i : Fin n, μ.ofLp i •
            (gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ -
              gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ')‖
          ≤ 1 / (n : ℝ) * ∑ _i : Fin n, (μBar * L_θ * ‖θ - θ'‖) := mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
              have hμi := mem_dualBox_iff.mp hμ i
              rw [norm_smul, Real.norm_of_nonneg hμi.1, mul_assoc]
              exact mul_le_mul hμi.2 (hG_lip i) (norm_nonneg _) hμBar)) (by positivity)
        _ = μBar * L_θ * ‖θ - θ'‖ := by simp [hn_real.ne']
  linarith

/-- Dual Lipschitz continuity of the primal Lagrangian gradient in $\mu$: for $\theta \in \Theta$
and $\mu, \mu' \in \mathbb{R}^n$,
$\|\nabla_\theta \mathcal{L}(\theta, \mu) - \nabla_\theta \mathcal{L}(\theta, \mu')\|_2
\le \frac{M_r M_\pi}{(1 - \gamma)^2} \|\mu - \mu'\|_2$. -/
theorem norm_gradient_lagrangian_sub_mu_le (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    {ThetaSet : Set (GlobalParam Θ)} {L_lam M_π L_θ M_r : ℝ}
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hMr_nonneg : 0 ≤ M_r)
    (hMr : ∀ (j : Fin n) (lam : S j × A j → ℝ),
      lam ∈ localOccupancySubsimplex (S j) (A j) mdp.discount →
        localOccL2Norm (eucGrad (prob.g j) lam) ≤ M_r)
    {θ : GlobalParam Θ} (hθ : θ ∈ ThetaSet) (μ μ' : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ.ofLp) θ -
        gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ'.ofLp) θ‖ ≤
      (M_r * M_π / (1 - mdp.discount) ^ 2) * ‖μ - μ'‖ := by
  have h1γ : 0 < 1 - mdp.discount := sub_pos.mpr mdp.discount_lt_one
  rw [gradient_lagrangianParam_eq_add_sum mdp prob π hpol hθ μ.ofLp,
    gradient_lagrangianParam_eq_add_sum mdp prob π hpol hθ μ'.ofLp]
  have hsplit :
      (gradient (fun θ'' ↦ prob.globalObjective mdp (evalParamPolicy π θ'')) θ +
          (1 / (n : ℝ)) • ∑ i : Fin n, μ.ofLp i •
            gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ) -
        (gradient (fun θ'' ↦ prob.globalObjective mdp (evalParamPolicy π θ'')) θ +
          (1 / (n : ℝ)) • ∑ i : Fin n, μ'.ofLp i •
            gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ) =
      (1 / (n : ℝ)) • ∑ i : Fin n, (μ.ofLp i - μ'.ofLp i) •
        gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    exact congr_arg _ (Finset.sum_congr rfl fun i _ ↦ (sub_smul (μ.ofLp i) (μ'.ofLp i) _).symm)
  rw [hsplit]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hM_π_pos : 0 < M_π := hpol.1
    simpa using by positivity
  · have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hcs : ∑ i : Fin n, |μ.ofLp i - μ'.ofLp i| ≤ Real.sqrt n * ‖μ - μ'‖ := by
      have hsq : (∑ i : Fin n, |μ.ofLp i - μ'.ofLp i|) ^ 2 ≤ (Real.sqrt n * ‖μ - μ'‖) ^ 2 := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun i ↦ |μ.ofLp i - μ'.ofLp i|) (fun _ ↦ (1 : ℝ))
        have hnorm_sq : ∑ i : Fin n, |μ.ofLp i - μ'.ofLp i| ^ 2 = ‖μ - μ'‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply, Real.norm_eq_abs]
        simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hnorm_sq] at h1
        exact h1.trans_eq (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_comm])
      nlinarith [mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg (μ - μ')),
        Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ abs_nonneg (μ.ofLp i - μ'.ofLp i)]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hM_π_pos : 0 < M_π := hpol.1
    calc
      1 / (n : ℝ) * ‖∑ i : Fin n, (μ.ofLp i - μ'.ofLp i) •
          gradient (fun θ'' ↦ prob.constraintValue mdp (evalParamPolicy π θ'') i) θ‖
        ≤ 1 / (n : ℝ) * ((Real.sqrt n * M_r * M_π / (1 - mdp.discount) ^ 2) *
            ∑ i : Fin n, |μ.ofLp i - μ'.ofLp i|) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (norm_gradient_constraintValue_le mdp prob π hutil hpol hMr_nonneg hMr hθ i)
            (abs_nonneg _)
      _ ≤ 1 / (n : ℝ) * ((Real.sqrt n * M_r * M_π / (1 - mdp.discount) ^ 2) *
            (Real.sqrt n * ‖μ - μ'‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by positivity)) (by positivity)
      _ = (M_r * M_π / (1 - mdp.discount) ^ 2) * ‖μ - μ'‖ := by
          have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
          calc
            1 / (n : ℝ) * ((Real.sqrt n * M_r * M_π / (1 - mdp.discount) ^ 2) *
                (Real.sqrt n * ‖μ - μ'‖))
              = ((Real.sqrt n * Real.sqrt n) / (n : ℝ)) *
                  ((M_r * M_π / (1 - mdp.discount) ^ 2) * ‖μ - μ'‖) := by ring
            _ = (M_r * M_π / (1 - mdp.discount) ^ 2) * ‖μ - μ'‖ := by
                rw [hsq, div_self hn_real.ne', one_mul]

/-- **Lemma F.5, Part III**: under `HasUtilityLipschitzGrad`,
`HasBoundedScoreAndSmoothUtilities`, $0 < \overline{\mu}$, and shadow-reward bound `M_r`,
$\nabla_\theta \mathcal{L}(\theta, \mu)$ is Lipschitz with constants
$L_{\theta\theta} \coloneqq (1 + \overline{\mu}) L_\theta$ in $\theta$ and
$L_{\theta\mu} \coloneqq M_r M_\pi / (1 - \gamma)^2$ in $\mu$. -/
theorem lemma_properties_lagrangian_lipschitz (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    {ThetaSet : Set (GlobalParam Θ)} {L_lam M_π L_θ μBar M_r : ℝ}
    (hutil : HasUtilityLipschitzGrad mdp prob L_lam)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hμBar : 0 < μBar) (hMr_pos : 0 < M_r)
    (hMr : ∀ (j : Fin n) (lam : S j × A j → ℝ),
      lam ∈ localOccupancySubsimplex (S j) (A j) mdp.discount →
        localOccL2Norm (eucGrad (prob.f j) lam) ≤ M_r ∧
          localOccL2Norm (eucGrad (prob.g j) lam) ≤ M_r) :
    (∀ θ ∈ ThetaSet, ∀ θ' ∈ ThetaSet, ∀ μ ∈ dualBox n μBar,
      ‖gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ.ofLp) θ -
          gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ.ofLp) θ'‖ ≤
        (1 + μBar) * L_θ * ‖θ - θ'‖) ∧
    (∀ θ ∈ ThetaSet, ∀ μ μ' : EuclideanSpace ℝ (Fin n),
      ‖gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ.ofLp) θ -
          gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ'.ofLp) θ‖ ≤
        (M_r * M_π / (1 - mdp.discount) ^ 2) * ‖μ - μ'‖) :=
  ⟨fun _ hθ _ hθ' _ hμ ↦
      norm_gradient_lagrangian_sub_theta_le mdp prob π hpol hμBar.le hθ hθ' hμ,
    fun _ hθ μ μ' ↦
      norm_gradient_lagrangian_sub_mu_le mdp prob π hutil hpol hMr_pos.le
        (fun j lam hlam ↦ (hMr j lam hlam).2) hθ μ μ'⟩

/-- Quadratic smoothness descent inequality for the Lagrangian on a convex parameter domain
`ThetaSet`:
$\mathcal{L}(\theta, \mu) - \mathcal{L}(\theta', \mu) \le
\langle \nabla_\theta \mathcal{L}(\theta, \mu), \theta - \theta' \rangle +
\frac{L_{\theta\theta}}{2} \|\theta' - \theta\|_2^2$
with $L_{\theta\theta} = (1 + \overline{\mu}) L_\theta$. -/
theorem lagrangian_smooth_ineq (mdp : MultiAgentCMDP n S A)
    (prob : SafeMARLProblem n S A) (π : ParamFactorizedPolicy Θ S A)
    {ThetaSet : Set (GlobalParam Θ)} {M_π L_θ μBar : ℝ}
    (hconv : Convex ℝ ThetaSet)
    (hpol : HasBoundedScoreAndSmoothUtilities mdp prob π ThetaSet M_π L_θ)
    (hμBar : 0 ≤ μBar) {θ θ' : GlobalParam Θ} (hθ : θ ∈ ThetaSet) (hθ' : θ' ∈ ThetaSet)
    {μ : EuclideanSpace ℝ (Fin n)} (hμ : μ ∈ dualBox n μBar) :
    prob.lagrangian mdp (evalParamPolicy π θ) μ.ofLp -
        prob.lagrangian mdp (evalParamPolicy π θ') μ.ofLp ≤
      ⟪gradient (fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ.ofLp) θ,
          θ - θ'⟫_ℝ +
        ((1 + μBar) * L_θ / 2) * ‖θ' - θ‖ ^ 2 := by
  let L_fun : GlobalParam Θ → ℝ := fun θ'' ↦ prob.lagrangian mdp (evalParamPolicy π θ'') μ.ofLp
  let g : GlobalParam Θ → GlobalParam Θ := fun θ'' ↦ gradient L_fun θ''
  let L_tt : ℝ := (1 + μBar) * L_θ
  let γ : ℝ → GlobalParam Θ := fun t ↦ (1 - t) • θ + t • θ'
  let φ : ℝ → ℝ := fun t ↦
    -L_fun (γ t) + L_fun θ - t * ⟪g θ, θ - θ'⟫_ℝ - (L_tt / 2) * t ^ 2 * ‖θ' - θ‖ ^ 2
  let φ' : ℝ → ℝ := fun t ↦ -⟪g (γ t), θ' - θ⟫_ℝ - ⟪g θ, θ - θ'⟫_ℝ - L_tt * t * ‖θ' - θ‖ ^ 2
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ ThetaSet := fun t ht ↦
    hconv hθ hθ' (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (θ' - θ) t := fun t ↦ by
    have heq : γ = fun s : ℝ ↦ θ + s • (θ' - θ) := funext fun s ↦ by
      dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; module
    rw [heq]; simpa using ((hasDerivAt_id t).smul_const (θ' - θ)).const_add θ
  have hL_diff : ∀ θ'' ∈ ThetaSet, DifferentiableAt ℝ L_fun θ'' := fun θ'' hθ'' ↦ by
    obtain ⟨_, hF_diff, hG_diff⟩ := hpol.2.2.1 θ'' hθ''
    have heq : L_fun = fun θ''' ↦ prob.globalObjective mdp (evalParamPolicy π θ''') +
        (1 / (n : ℝ)) * ∑ i : Fin n,
          μ.ofLp i * prob.constraintValue mdp (evalParamPolicy π θ''') i :=
      funext fun θ''' ↦ SafeMARLProblem.lagrangian_def mdp prob (evalParamPolicy π θ''') μ.ofLp
    rw [heq]
    exact hF_diff.add ((DifferentiableAt.fun_sum fun i _ ↦
      (hG_diff i).const_mul (μ.ofLp i)).const_mul (1 / (n : ℝ)))
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hLt := hasGradientAt_iff_hasFDerivAt.mp (hL_diff (γ t) (hγ_mem t ht)).hasGradientAt
    have hcomp : HasDerivAt (fun s ↦ L_fun (γ s)) ⟪g (γ t), θ' - θ⟫_ℝ t := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        HasFDerivAt.comp_hasDerivAt t hLt (hγ_deriv t)
    have hquad : HasDerivAt (fun s : ℝ ↦ (L_tt / 2) * s ^ 2 * ‖θ' - θ‖ ^ 2)
        ((L_tt / 2) * (2 * t) * ‖θ' - θ‖ ^ 2) t :=
      (((by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t).const_mul
        (L_tt / 2)).mul_const _)
    exact (((hcomp.neg.add_const (L_fun θ)).sub
      ((hasDerivAt_id t).mul_const ⟪g θ, θ - θ'⟫_ℝ)).sub hquad).congr_deriv
      (by dsimp only [φ']; ring)
  have hφ_nonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), φ' t ≤ 0 := fun t ht ↦ by
    have htIcc := interior_subset ht
    have hrew : -⟪g (γ t), θ' - θ⟫_ℝ - ⟪g θ, θ - θ'⟫_ℝ = ⟪g θ - g (γ t), θ' - θ⟫_ℝ := by
      have hneg : -⟪g θ, θ - θ'⟫_ℝ = ⟪g θ, θ' - θ⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      rw [sub_eq_add_neg, add_comm, hneg, ← sub_eq_add_neg, inner_sub_left]
    have hdiff_γ : θ - γ t = -(t • (θ' - θ)) := by
      dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; module
    have hnorm_γ : ‖θ - γ t‖ = t * ‖θ' - θ‖ := by
      rw [hdiff_γ, norm_neg, norm_smul, Real.norm_of_nonneg htIcc.1]
    have hlip := norm_gradient_lagrangian_sub_theta_le mdp prob π hpol hμBar hθ (hγ_mem t htIcc) hμ
    change ‖g θ - g (γ t)‖ ≤ L_tt * ‖θ - γ t‖ at hlip
    rw [hnorm_γ] at hlip
    have hcs : ⟪g θ - g (γ t), θ' - θ⟫_ℝ ≤ L_tt * t * ‖θ' - θ‖ ^ 2 :=
      (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hlip (norm_nonneg _)).trans_eq
        (by ring))
    dsimp only [φ']; linarith
  have hanti : AntitoneOn φ (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t (interior_subset ht)).hasDerivWithinAt) hφ_nonpos
  have h10 := hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp only [φ, γ, sub_self, zero_smul, add_zero, sub_zero, one_smul, one_mul, one_pow,
    mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h10
  dsimp only [L_fun, g, L_tt] at h10
  linarith

end WithParamSpace

end LagrangianPropertiesAndSmoothness

attribute [nolint defsWithUnderscore] HasBoundedScoreAndSmoothUtilities HasDualInteriorBound
  HasUtilityLipschitzGrad IsEpsFOSP IsFOSP dualBox dualStationarityMetric localOccL2Norm
  primalStationarityMetric stationarityGap

end Papers.arxiv_2305_17568
