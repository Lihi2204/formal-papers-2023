module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Botao Hao, Rahul Jain, Tor Lattimore,
   Benjamin Van Roy, Zheng Wen, "Leveraging Demonstrations to Improve Online Learning: Quality
   Matters", arXiv:2302.03319 (v4), https://arxiv.org/abs/2302.03319. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03319.Setting
public import Papers.arxiv_2302_03319.ContinuousMutualInfo
public import Papers.arxiv_2302_03319.RegretDecomposition
public import Papers.arxiv_2302_03319.GaussianOrderStatistics
public import Papers.arxiv_2302_03319.BayesianBootstrapping
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Compiling Counterexamples for Source Discrepancies

Formalizes six concrete counterexamples under the standing hypotheses of Botao Hao, Rahul Jain,
Tor Lattimore, Benjamin Van Roy, and Zheng Wen, *"Leveraging Demonstrations to Improve Online
Learning: Quality Matters"* (`arXiv:2302.03319v4`), proving all claims under standard Lean axioms:

1. **MAP objective optimization direction** (`computation.tex`, Lemma 5.1, `lemma:MAP`): for
   $d = 2, K = 2, N = 2, t = 1, \Sigma_0 = \mathbf{I}_2, \lambda = 1, \beta = 1$ with distinct
   standard basis arms `stdBasisArm 2`, $\bar{A} = (0, 1)$, $\bar{R} = (0, 0)$, $A_0 = 0$,
   $R_0 = 0$, `mapObjective` is unbounded above on $\mathbb{R}^2 \times \mathbb{R}^2$ and
   attains its unique global minimum $4 \log 2$ at $(0, 0)$ (where `softmaxExpertProb` equals
   $(1/2, 1/2)$), which is the unique global maximizer of `jointLogPosterior`.
2. **Simplex pairwise $\ell_1$ distance** (`appendix.tex`, Section C): for $K = 2$, the distinct
   standard basis arms $e_0, e_1 \in \mathbb{R}^2$ satisfy $\|e_0 - e_1\|_1 = 2 > 1$, refuting
   the intermediate bound $\|A^* - b\|_1 \le 1$ and explaining the factor $2\beta$ in the
   knowledgeability penalty.
3. **Unrestricted $\alpha_1$ regime in the informative-set failure probability** (`theory.tex`,
   Lemma 4.5, `lemma:lemma1`, line 107): for $K = 2, T = 4, \beta = 1, \lambda = 1, N = 1$
   (satisfying $\log_2 T \le K$), $\alpha_1 = 2 > 1$ and the unguarded formula for $f_1$ evaluates
   above $1.4 > 1$, so $1 - f_1 < 0$, violating $0 \le \varepsilon \le 1$ in Definition 4.1
   (`def:informative_set`).
4. **Missing binary-entropy remainder in Lemma 4.2** (`theory.tex`, lines 58–66; `appendix.tex`,
   lines 43–61): for $K = 2$, $\varepsilon = 1/100$, $p = (99/100, 1/100)$ on `Fin 2`, and
   $\mathcal{U} = \{0\}$ ($\mathbb{P}(A^* \in \mathcal{U}) = 99/100 = 1 - \varepsilon$,
   $|\mathcal{U}| = 1$), the unadjusted bound $\log(1) + \varepsilon\log(2/\varepsilon) =
   (1/100)\log 200$ is strictly less than $\mathcal{H}(p)$, whereas adding $+\varepsilon = 1/100$
   restores the bound.
5. **First-moment expected range insufficiency in Lemma 4.3** (`theory.tex`, lines 69–76;
   `appendix.tex`, lines 76–95): for $K = 2, d = 2, T = 1$ with `stdBasisArm 2`, $C_1 = 1$,
   $\varepsilon = 1/4$, and two-point law $P = \frac{3}{4}\delta_0 + \frac{1}{4}\delta_1$ with
   $\theta(0) = 0$, $\theta(1) = 4 e_0$, $A^*(0) = 1$, $A^*(1) = 0$, and $\mathcal{U} \equiv \{1\}$,
   $\mathcal{U}$ is $(1 - 1/4)$-informative and $\mathbb{E}[\max_a \langle a, \theta\rangle -
   \min_a \langle a, \theta\rangle] = 1 \le 1$, yet the out-of-$\mathcal{U}$ regret term equals
   $3/4 > 1/4 = C_1 T \varepsilon$.
6. **Nonemptiness requirement in Lemma 4.2** (`theory.tex`, lines 40–45, 58–66; `appendix.tex`,
   line 45): Definition 4.1 does not prohibit $\mathcal{U}(D_0) = \emptyset$. On a $K = 2, d = 2,
   T = 1$ `ThompsonSamplingBandit` instance with $\varepsilon = 99/100$, $\mathcal{U}(0) =
   \emptyset$ (probability $99/100$), and $\mathcal{U}(1) = \{0, 1\}$ (probability $1/100$),
   $\mathcal{U}$ is $(1 - \varepsilon)$-informative with $\mathbb{E}[|\mathcal{U}|] = 1/50$, so
   $\log \mathbb{E}[|\mathcal{U}|] + \varepsilon \log(2/\varepsilon) + \varepsilon < 0$ and the
   square-root bound collapses to $0$, whereas both the conditional entropy $H(A^* \mid D_0) =
   \frac{1}{100}\log 2$ and the in-$\mathcal{U}$ Bayesian regret equal to $1/200$ are strictly
   positive.

## Main declarations

- `Papers.«arxiv-2302.03319».mapObjective_unbounded_above_counterexample` and
  `Papers.«arxiv-2302.03319».mapObjective_no_global_max_counterexample`: Counterexample 1 for
  Lemma 5.1.
- `Papers.«arxiv-2302.03319».stdBasisArm_diff_l1_norm_counterexample`: Counterexample 2 for the
  simplex pairwise $\ell_1$ distance.
- `Papers.«arxiv-2302.03319».unguardedF1`,
  `Papers.«arxiv-2302.03319».f1_exceeds_one_when_alpha1_ge_one_counterexample`, and
  `Papers.«arxiv-2302.03319».not_isInformativeSet_unguardedF1_counterexample`: Counterexample 3
  for the unguarded formula of Lemma 4.5.
- `Papers.«arxiv-2302.03319».lemma4_2_entropy_remainder_counterexample`: Counterexample 4 for the
  missing binary-entropy remainder $+\varepsilon$ in Lemma 4.2.
- `Papers.«arxiv-2302.03319».lemma4_3_first_moment_counterexample`: Counterexample 5 for the
  first-moment expected reward range hypothesis in Lemma 4.3.
- `Papers.«arxiv-2302.03319».lemma4_2_empty_U_counterexample`: Counterexample 6 for the
  nonemptiness requirement on $\mathcal{U}$ in Lemma 4.2.

## Source correspondence

- `computation.tex` (Section 5.1, Lemma 5.1, `lemma:MAP`).
- `theory.tex` (Section 4.2, Definition 4.1 `def:informative_set`, Lemma 4.2, Lemma 4.3;
  Section 4.3, Lemma 4.5 `lemma:lemma1`).
- `appendix.tex` (Section B, Eqs. `eqn:entropy1`–`eqn:entropy3`; Section C).
-/

public section

namespace Papers.arxiv_2302_03319

open scoped BigOperators ENNReal NNReal
open MeasureTheory InformationTheory

section MAPCounterexample

/-- Explicit evaluation of `mapObjective` at $d = 2, K = 2, N = 2, t = 1$,
$\Sigma_0 = \mathbf{I}_2, \lambda = 1, \beta = 1$, `stdBasisArm 2`,
`demoActions = ![0, 1]`, `demoRewards = ![0, 0]`, `onlineActions = ![0]`,
and `onlineRewards = ![0]`. -/
private lemma mapObjective_two_dim_eval (θ ϑ : EuclideanSpace ℝ (Fin 2)) :
    mapObjective 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdBasisArm 2)
        ![0, 1] ![0, 0] ![0] ![0] θ ϑ =
      4 * Real.log (Real.exp (ϑ.ofLp 0) + Real.exp (ϑ.ofLp 1)) - 2 * (ϑ.ofLp 0 + ϑ.ofLp 1) +
        ((ϑ.ofLp 0 - θ.ofLp 0) ^ 2 + (ϑ.ofLp 1 - θ.ofLp 1) ^ 2 +
          3 * (θ.ofLp 0) ^ 2 + 2 * (θ.ofLp 1) ^ 2) := by
  rw [mapObjective_def, mapActionLoss_def, mapRewardLoss_def, mapPriorLoss_def]
  have hact :
      -2 * ∑ n : Fin 2,
          ((1 : ℝ) * actionMeanReward (stdBasisArm 2) ϑ ((![0, 1] : Fin 2 → Fin 2) n) -
            Real.log (∑ b : Fin 2, Real.exp ((1 : ℝ) * actionMeanReward (stdBasisArm 2) ϑ b))) =
        4 * Real.log (Real.exp (ϑ.ofLp 0) + Real.exp (ϑ.ofLp 1)) -
          2 * (ϑ.ofLp 0 + ϑ.ofLp 1) := by
    simp only [Fin.sum_univ_two, one_mul, actionMeanReward_stdBasisArm, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hrew :
      (∑ n : Fin 2,
          ((![0, 0] : Fin 2 → ℝ) n -
            actionMeanReward (stdBasisArm 2) θ ((![0, 1] : Fin 2 → Fin 2) n)) ^ 2 +
        ∑ τ : Fin 1,
          ((![0] : Fin 1 → ℝ) τ -
            actionMeanReward (stdBasisArm 2) θ ((![0] : Fin 1 → Fin 2) τ)) ^ 2) =
        2 * (θ.ofLp 0) ^ 2 + (θ.ofLp 1) ^ 2 := by
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, actionMeanReward_stdBasisArm,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    ring
  have hnorm :
      ‖ϑ - θ‖ ^ 2 = (ϑ.ofLp 0 - θ.ofLp 0) ^ 2 + (ϑ.ofLp 1 - θ.ofLp 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hquad :
      dotProduct θ.ofLp ((1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec θ.ofLp) =
        (θ.ofLp 0) ^ 2 + (θ.ofLp 1) ^ 2 := by
    simp [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, sq]
  rw [hact, hrew, hnorm, hquad]
  ring

private lemma mapActionLoss_two_dim_ge (ϑ : EuclideanSpace ℝ (Fin 2)) :
    4 * Real.log 2 ≤
      4 * Real.log (Real.exp (ϑ.ofLp 0) + Real.exp (ϑ.ofLp 1)) - 2 * (ϑ.ofLp 0 + ϑ.ofLp 1) := by
  set a := ϑ.ofLp 0
  set b := ϑ.ofLp 1
  have h1 := Real.add_one_le_exp ((a - b) / 2)
  have h2 := Real.add_one_le_exp (-(a - b) / 2)
  have hsum : (2 : ℝ) ≤ Real.exp ((a - b) / 2) + Real.exp (-(a - b) / 2) := by linarith
  have hmul : 2 * Real.exp ((a + b) / 2) ≤ Real.exp a + Real.exp b := by
    calc 2 * Real.exp ((a + b) / 2)
        ≤ (Real.exp ((a - b) / 2) + Real.exp (-(a - b) / 2)) * Real.exp ((a + b) / 2) := by
          gcongr
      _ = Real.exp ((a - b) / 2 + (a + b) / 2) + Real.exp (-(a - b) / 2 + (a + b) / 2) := by
          rw [add_mul, ← Real.exp_add, ← Real.exp_add]
      _ = Real.exp a + Real.exp b := by ring_nf
  have hlog := Real.log_le_log (by positivity) hmul
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith

/-- Counterexample 1 (`computation.tex`, Lemma 5.1, `lemma:MAP`): in the non-degenerate
$d = 2, K = 2, N = 2, t = 1, \Sigma_0 = \mathbf{I}_2, \lambda = 1, \beta = 1$ instance with
distinct arms `stdBasisArm 2`, `demoActions = ![0, 1]`, `demoRewards = ![0, 0]`,
`onlineActions = ![0]`, `onlineRewards = ![0]`, `mapObjective` is unbounded above for every
$M \in \mathbb{R}$ and attains its unique global minimum $4 \log 2$ at $(0, 0)$ (where
`softmaxExpertProb` assigns probability $1/2$ to each arm). -/
theorem mapObjective_unbounded_above_counterexample :
    stdBasisArm 2 0 ≠ stdBasisArm 2 1 ∧
      softmaxExpertProb 1 (stdBasisArm 2) 0 0 = 1 / 2 ∧
      softmaxExpertProb 1 (stdBasisArm 2) 0 1 = 1 / 2 ∧
      (∀ θ ϑ : EuclideanSpace ℝ (Fin 2),
        mapObjective 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdBasisArm 2)
            ![0, 1] ![0, 0] ![0] ![0] θ ϑ =
          4 * Real.log (Real.exp (ϑ.ofLp 0) + Real.exp (ϑ.ofLp 1)) - 2 * (ϑ.ofLp 0 + ϑ.ofLp 1) +
            ((ϑ.ofLp 0 - θ.ofLp 0) ^ 2 + (ϑ.ofLp 1 - θ.ofLp 1) ^ 2 +
              3 * (θ.ofLp 0) ^ 2 + 2 * (θ.ofLp 1) ^ 2)) ∧
      (∀ M : ℝ, ∃ θ ϑ : EuclideanSpace ℝ (Fin 2),
        M < mapObjective 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdBasisArm 2)
          ![0, 1] ![0, 0] ![0] ![0] θ ϑ) ∧
      IsMinOn
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          mapObjective 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdBasisArm 2)
            ![0, 1] ![0, 0] ![0] ![0] p.1 p.2)
        Set.univ (0, 0) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        IsMinOn
          (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            mapObjective 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdBasisArm 2)
              ![0, 1] ![0, 0] ![0] ![0] q.1 q.2)
          Set.univ p → p = (0, 0)) := by
  have hne : stdBasisArm 2 0 ≠ stdBasisArm 2 1 := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
    simp [stdBasisArm_def, EuclideanSpace.single] at h0
  have hsoft0 : softmaxExpertProb 1 (stdBasisArm 2) 0 0 = 1 / 2 := by
    rw [softmaxExpertProb_def, Fin.sum_univ_two]
    simp only [one_mul, actionMeanReward_stdBasisArm, PiLp.zero_apply, Real.exp_zero]
    norm_num
  have hsoft1 : softmaxExpertProb 1 (stdBasisArm 2) 0 1 = 1 / 2 := by
    rw [softmaxExpertProb_def, Fin.sum_univ_two]
    simp only [one_mul, actionMeanReward_stdBasisArm, PiLp.zero_apply, Real.exp_zero]
    norm_num
  have hzero :
      mapObjective 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdBasisArm 2)
          ![0, 1] ![0, 0] ![0] ![0] 0 0 = 4 * Real.log 2 := by
    rw [mapObjective_two_dim_eval]
    simp only [PiLp.zero_apply, Real.exp_zero, add_zero, mul_zero, sub_zero, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    norm_num
  refine ⟨hne, hsoft0, hsoft1, mapObjective_two_dim_eval, ?_, ?_, ?_⟩
  · intro M
    let c : ℝ := |M| + 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := c • stdBasisArm 2 0
    refine ⟨x₀, x₀, ?_⟩
    rw [mapObjective_two_dim_eval]
    have hx₀_0 : x₀.ofLp 0 = c := by
      simp [x₀, stdBasisArm_def, EuclideanSpace.single]
    have hx₀_1 : x₀.ofLp 1 = 0 := by
      simp [x₀, stdBasisArm_def, EuclideanSpace.single]
    have hact := mapActionLoss_two_dim_ge x₀
    have hc_ge : 1 ≤ c := by linarith [abs_nonneg M]
    have hM_lt : M < c := by linarith [le_abs_self M]
    have hc_sq : c ≤ c ^ 2 := by nlinarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hx₀_0, hx₀_1] at hact ⊢
    linarith [sq_nonneg c]
  · intro p _
    change mapObjective 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdBasisArm 2)
        ![0, 1] ![0, 0] ![0] ![0] 0 0 ≤
      mapObjective 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdBasisArm 2)
        ![0, 1] ![0, 0] ![0] ![0] p.1 p.2
    rw [hzero, mapObjective_two_dim_eval]
    have hact := mapActionLoss_two_dim_ge p.2
    linarith [sq_nonneg (p.2.ofLp 0 - p.1.ofLp 0), sq_nonneg (p.2.ofLp 1 - p.1.ofLp 1),
      sq_nonneg (p.1.ofLp 0), sq_nonneg (p.1.ofLp 1)]
  · intro p hp
    have hle := hp (Set.mem_univ (0, 0))
    change mapObjective 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdBasisArm 2)
        ![0, 1] ![0, 0] ![0] ![0] p.1 p.2 ≤
      mapObjective 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdBasisArm 2)
        ![0, 1] ![0, 0] ![0] ![0] 0 0 at hle
    rw [hzero, mapObjective_two_dim_eval] at hle
    have hact := mapActionLoss_two_dim_ge p.2
    have hd0 := sq_nonneg (p.2.ofLp 0 - p.1.ofLp 0)
    have hd1 := sq_nonneg (p.2.ofLp 1 - p.1.ofLp 1)
    have hq0 := sq_nonneg (p.1.ofLp 0)
    have hq1 := sq_nonneg (p.1.ofLp 1)
    have hp1_0 : p.1.ofLp 0 = 0 := by nlinarith
    have hp1_1 : p.1.ofLp 1 = 0 := by nlinarith
    have hp2_0 : p.2.ofLp 0 = 0 := by nlinarith
    have hp2_1 : p.2.ofLp 1 = 0 := by nlinarith
    exact Prod.ext
      (PiLp.ext fun i ↦ by fin_cases i <;> [exact hp1_0; exact hp1_1])
      (PiLp.ext fun i ↦ by fin_cases i <;> [exact hp2_0; exact hp2_1])

/-- Corollary of Counterexample 1: no global maximizer exists for `mapObjective` in the $d = 2,
N = 2, t = 1$ instance, whereas $(0, 0)$ is the unique global maximizer of `jointLogPosterior` by
Lemma 5.1. -/
theorem mapObjective_no_global_max_counterexample (cOnline : ℝ) :
    (¬ ∃ p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      IsMaxOn
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          mapObjective 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdBasisArm 2)
            ![0, 1] ![0, 0] ![0] ![0] p.1 p.2)
        Set.univ p₀) ∧
    IsMaxOn
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        jointLogPosterior 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) cOnline (stdBasisArm 2)
          ![0, 1] ![0, 0] ![0] ![0] p.1 p.2)
      Set.univ (0, 0) ∧
    (∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      IsMaxOn
        (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          jointLogPosterior 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ)
            (1 : Matrix (Fin 2) (Fin 2) ℝ) cOnline (stdBasisArm 2)
            ![0, 1] ![0, 0] ![0] ![0] q.1 q.2)
        Set.univ p → p = (0, 0)) := by
  rcases mapObjective_unbounded_above_counterexample with
    ⟨_, _, _, _, hub, hmin, huniq⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p₀, hp₀⟩
    obtain ⟨θ, ϑ, hlt⟩ := hub
      (mapObjective 1 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) (stdBasisArm 2)
        ![0, 1] ![0, 0] ![0] ![0] p₀.1 p₀.2)
    exact not_lt.mpr (hp₀ (Set.mem_univ (θ, ϑ))) hlt
  · exact (mapObjective_isMinOn_iff_jointLogPosterior_isMaxOn 1 1
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) cOnline
      (stdBasisArm 2) ![0, 1] ![0, 0] ![0] ![0] Set.univ (0, 0)).mp hmin
  · intro p hp
    exact huniq p ((mapObjective_isMinOn_iff_jointLogPosterior_isMaxOn 1 1
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) cOnline
      (stdBasisArm 2) ![0, 1] ![0, 0] ![0] ![0] Set.univ p).mpr hp)

end MAPCounterexample

section SimplexL1Counterexample

/-- Counterexample 2 (`appendix.tex`, Section C): for $K = 2$, the distinct standard basis arms
$e_0, e_1 \in \mathbb{R}^2$ satisfy $\|e_0 - e_1\|_1 = 2 > 1$, refuting $\|A^* - b\|_1 \le 1$. -/
theorem stdBasisArm_diff_l1_norm_counterexample :
    stdBasisArm 2 0 ≠ stdBasisArm 2 1 ∧
      ∑ i : Fin 2, |(stdBasisArm 2 0 - stdBasisArm 2 1).ofLp i| = 2 ∧
      1 < ∑ i : Fin 2, |(stdBasisArm 2 0 - stdBasisArm 2 1).ofLp i| := by
  have hne : stdBasisArm 2 0 ≠ stdBasisArm 2 1 := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
    simp [stdBasisArm_def, EuclideanSpace.single] at h0
  have hsum : ∑ i : Fin 2, |(stdBasisArm 2 0 - stdBasisArm 2 1).ofLp i| = 2 := by
    simp [Fin.sum_univ_two, stdBasisArm_def, EuclideanSpace.single]
    norm_num
  exact ⟨hne, hsum, by linarith⟩

end SimplexL1Counterexample

section InformativeSetFormulaCounterexample

/-- Unguarded formula for $f_1$ in Lemma 4.5 (`theory.tex`, `lemma:lemma1`, line 107), before
clamping $\alpha_1 < 1$ or guarding $1 - f_1 \ge 0$. -/
@[expose] noncomputable def unguardedF1 (K T N : ℕ) (β lam : ℝ) : ℝ :=
  3 / (T : ℝ) +
    (1 - 1 /
      (Real.exp (β * Real.sqrt (2 * Real.log ((T : ℝ) * (K : ℝ))) / lam) *
        (1 + (K : ℝ) * min (Real.log ((T : ℝ) * β) / β) 1 +
          Real.log (T : ℝ) /
            Real.log (1 / ((K : ℝ) * min (Real.log ((T : ℝ) * β) / β) 1)) +
          (K : ℝ) / ((T : ℝ) * β)))) ^ N

lemma unguardedF1_def (K T N : ℕ) (β lam : ℝ) :
    unguardedF1 K T N β lam =
      3 / (T : ℝ) +
        (1 - 1 /
          (Real.exp (β * Real.sqrt (2 * Real.log ((T : ℝ) * (K : ℝ))) / lam) *
            (1 + (K : ℝ) * min (Real.log ((T : ℝ) * β) / β) 1 +
              Real.log (T : ℝ) /
                Real.log (1 / ((K : ℝ) * min (Real.log ((T : ℝ) * β) / β) 1)) +
              (K : ℝ) / ((T : ℝ) * β)))) ^ N := rfl

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have hb := Real.exp_bound (x := 1) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_one, one_pow] at hb
  norm_num at hb
  linarith [(abs_le.mp hb).2]

/-- Counterexample 3 (`theory.tex`, Lemma 4.5, `lemma:lemma1`, line 107): at $K = 2, T = 4,
\beta = 1, \lambda = 1, N = 1$ (which satisfies $\log_2 4 \le 2$), we have $\alpha_1 = 2 > 1$ and
the unguarded formula `unguardedF1 2 4 1 1 1` strictly exceeds $1.4 > 1$, giving $1 - f_1 < 0$. -/
theorem f1_exceeds_one_when_alpha1_ge_one_counterexample :
    Real.logb 2 4 ≤ 2 ∧
      (2 : ℝ) * min (Real.log ((4 : ℝ) * 1) / 1) 1 = 2 ∧
      1.4 < unguardedF1 2 4 1 1 1 ∧
      1 < unguardedF1 2 4 1 1 1 ∧
      1 - unguardedF1 2 4 1 1 1 < 0 := by
  have hlogb : Real.logb 2 4 ≤ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  have hlog4_gt_one : 1 < Real.log 4 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr exp_one_lt_four
  have hmin : min (Real.log ((4 : ℝ) * 1) / 1) 1 = 1 := by
    norm_num
    exact le_of_lt hlog4_gt_one
  have halpha1 : (2 : ℝ) * min (Real.log ((4 : ℝ) * 1) / 1) 1 = 2 := by
    rw [hmin]
    norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ratio : Real.log 4 / Real.log (1 / 2) = -2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, one_div, Real.log_inv]
    push_cast
    field_simp [ne_of_gt hlog2_pos]
  have hlog8_gt_one : 1 < Real.log ((4 : ℕ) * (2 : ℕ)) := by
    norm_num
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [exp_one_lt_four])
  have hsqrt_gt_one : 1 < Real.sqrt (2 * Real.log ((4 : ℕ) * (2 : ℕ))) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hexp_gt_two : 2 < Real.exp (1 * Real.sqrt (2 * Real.log ((4 : ℕ) * (2 : ℕ))) / 1) := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
    have h2 : Real.exp 1 < Real.exp (1 * Real.sqrt (2 * Real.log ((4 : ℕ) * (2 : ℕ))) / 1) := by
      apply Real.exp_lt_exp.mpr
      rw [one_mul, div_one]
      exact hsqrt_gt_one
    linarith
  have hmin_nat : min (Real.log (((4 : ℕ) : ℝ) * 1) / 1) 1 = 1 := by
    simpa using hmin
  have hval : unguardedF1 2 4 1 1 1 =
      3 / 4 + (1 - 1 / (Real.exp (1 * Real.sqrt (2 * Real.log ((4 : ℕ) * (2 : ℕ))) / 1) *
        (3 / 2))) := by
    rw [unguardedF1_def, hmin_nat]
    norm_num [hlog_ratio]
  have hf1_gt : 1.4 < unguardedF1 2 4 1 1 1 := by
    rw [hval]
    set E := Real.exp (1 * Real.sqrt (2 * Real.log ((4 : ℕ) * (2 : ℕ))) / 1)
    have hinv : 1 / (E * (3 / 2)) < 1 / 3 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith
  exact ⟨hlogb, halpha1, hf1_gt, by linarith, by linarith⟩

/-- Corollary of Counterexample 3: no random subset $\mathcal{U}$ can be $(1 - f_1)$-informative
in the sense of Definition 4.1 (`def:informative_set`) when $\varepsilon$ is set to the unguarded
value `unguardedF1 2 4 1 1 1`. -/
theorem not_isInformativeSet_unguardedF1_counterexample {Ω A : Type*} [MeasurableSpace Ω]
    (U : Ω → Finset A) (optimalArm : Ω → A) (P : Measure Ω) :
    ¬ IsInformativeSet U optimalArm P (unguardedF1 2 4 1 1 1) := by
  intro h
  have hf1 := f1_exceeds_one_when_alpha1_ge_one_counterexample.2.2.2.1
  linarith [h.2.1]

end InformativeSetFormulaCounterexample

private lemma log_two_le_five_sixths : Real.log 2 ≤ 5 / 6 := by
  have h1 : Real.log (4 / 3) ≤ 4 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log (3 / 2) ≤ 3 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hprod : Real.log 2 = Real.log (4 / 3) + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

private lemma log_two_ge_seven_twelfths : 7 / 12 ≤ Real.log 2 := by
  have h34 : 1 / 4 ≤ Real.log (4 / 3 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (x := (3 / 4 : ℝ)) (by norm_num)
    rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv] at h; linarith
  have h23 : 1 / 3 ≤ Real.log (3 / 2 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (x := (2 / 3 : ℝ)) (by norm_num)
    rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h; linarith
  have hp : Real.log 2 = Real.log (4 / 3 : ℝ) + Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

section Lemma4_5TBetaCounterexample

/-- Counterexample (`theory.tex`, Lemma 4.5, line 112): at $K = 2, T = 4, N = 1, \lambda = 1$
(with $\log_2 4 \le 2$), for $\beta = 1/8$ ($T\beta = 1/2 < 1$) we have
$\alpha_1 = -16\log 2 < 0$, $1/\alpha_1 < 0$ (outside $(0, \infty)$), and
$f_2 < 0 < 1 \le |\mathcal{U}_A|$ for every `demoActions`; for $\beta = 1/4$ ($T\beta = 1$),
$\alpha_1 = 0$ and $\log 4 / \log(1/\alpha_1) = 0$. -/
theorem lemma4_5_T_beta_le_one_counterexample :
    Real.logb 2 4 ≤ 2 ∧
      (4 : ℝ) * (1 / 8) < 1 ∧
      deliberatenessPenalty 2 4 (1 / 8) = -16 * Real.log 2 ∧
      deliberatenessPenalty 2 4 (1 / 8) < 0 ∧
      informativeCardBound 2 1 4 (deliberatenessPenalty 2 4 (1 / 8))
        (knowledgeabilityPenalty 2 4 (1 / 8) 1) (1 / 8) < 0 ∧
      informativeCardBound 2 1 4 (deliberatenessPenalty 2 4 (1 / 8))
        (knowledgeabilityPenalty 2 4 (1 / 8) 1) (1 / 8) < 1 ∧
      (∀ demoActions : Fin 1 → Fin 2, informativeCardBound 2 1 4 (deliberatenessPenalty 2 4 (1 / 8))
        (knowledgeabilityPenalty 2 4 (1 / 8) 1) (1 / 8) < (demonstratedActions demoActions).card) ∧
      1 / deliberatenessPenalty 2 4 (1 / 8) < 0 ∧
      Real.log (4 : ℝ) / Real.log (1 / deliberatenessPenalty 2 4 (1 / 8)) < 0 ∧
      (4 : ℝ) * (1 / 4) = 1 ∧
      deliberatenessPenalty 2 4 (1 / 4) = 0 ∧
      Real.log (4 : ℝ) / Real.log (1 / deliberatenessPenalty 2 4 (1 / 4)) = 0 := by
  have hlog2 := log_two_ge_seven_twelfths
  have hlogb : Real.logb 2 4 ≤ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  have hpen8 : deliberatenessPenalty 2 4 (1 / 8) = -16 * Real.log 2 := by
    rw [deliberatenessPenalty_def]; push_cast
    rw [show (4 : ℝ) * (1 / 8) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv,
      min_eq_left (by linarith : -Real.log 2 / (1 / 8) ≤ 1)]; ring
  have hcard : informativeCardBound 2 1 4 (deliberatenessPenalty 2 4 (1 / 8))
      (knowledgeabilityPenalty 2 4 (1 / 8) 1) (1 / 8) < 0 := by
    have hsq : Real.sqrt (2 * Real.log (((4 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) ≤ 9 / 4 := by
      rw [Real.sqrt_le_left (by norm_num),
        show ((4 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith [log_two_le_five_sixths]
    have hα₂ : knowledgeabilityPenalty 2 4 (1 / 8) 1 ≤ 2 := by
      have hb := Real.exp_bound (x := 9 / 16) (n := 2) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      norm_num at hb
      rw [knowledgeabilityPenalty_def]
      exact (Real.exp_le_exp.mpr (by linarith :
        2 * (1 / 8 : ℝ) * Real.sqrt (2 * Real.log (((4 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) / 1 ≤
          (9 / 16 : ℝ))).trans (by linarith [(abs_le.mp hb).2])
    rw [informativeCardBound_def, hpen8]; push_cast
    rw [show ((2 : ℝ) * 1) / ((4 : ℝ) * (1 / 8)) = 4 by norm_num]
    exact min_lt_of_left_lt (by linarith)
  have hpen4 : deliberatenessPenalty 2 4 (1 / 4) = 0 := by rw [deliberatenessPenalty_def]; norm_num
  refine ⟨hlogb, by norm_num, hpen8, by linarith, hcard, hcard.trans zero_lt_one, fun d ↦ ?_,
    by rw [hpen8]; exact div_neg_of_pos_of_neg zero_lt_one (by linarith), ?_,
    by norm_num, hpen4, by rw [hpen4]; simp⟩
  · have hpos : (1 : ℝ) ≤ ((demonstratedActions d).card : ℝ) := by
      exact_mod_cast card_demonstratedActions_pos le_rfl d
    exact hcard.trans (by linarith)
  · rw [hpen8, show (1 : ℝ) / (-16 * Real.log 2) = -(1 / (16 * Real.log 2)) by ring,
      Real.log_neg_eq_log]
    exact div_neg_of_pos_of_neg (Real.log_pos (by norm_num))
      (Real.log_neg (by positivity) (by rw [div_lt_one (by linarith)]; linarith))

end Lemma4_5TBetaCounterexample

section EntropyRemainderCounterexample

/-- Two-point probability measure on `Fin 2` assigning mass $99/100$ to `0` and $1/100$ to `1`. -/
private noncomputable def bernoulli99Measure : Measure (Fin 2) :=
  (99 / 100 : ℝ≥0∞) • Measure.dirac 0 + (1 / 100 : ℝ≥0∞) • Measure.dirac 1

private instance : IsProbabilityMeasure bernoulli99Measure where
  measure_univ := by
    simp only [bernoulli99Measure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    calc (99 / 100 : ℝ≥0∞) + 1 / 100 = (99 + 1) / 100 := by rw [← ENNReal.add_div]
      _ = 100 / 100 := by norm_num
      _ = 1 := ENNReal.div_self (by norm_num) (by norm_num)

private lemma bernoulli99Measure_real_zero : bernoulli99Measure.real {0} = 99 / 100 := by
  simp [bernoulli99Measure, Measure.real]

private lemma bernoulli99Measure_real_one : bernoulli99Measure.real {1} = 1 / 100 := by
  simp [bernoulli99Measure, Measure.real]

/-- Counterexample 4 (`theory.tex`, Lemma 4.2, lines 58–66; `appendix.tex`, lines 43–61):
for $K = 2$, $\varepsilon = 1/100$, distribution $p = (99/100, 1/100)$ on `Fin 2`, and
deterministic informative set $\mathcal{U} = \{0\}$ ($\mathbb{P}(A^* \in \mathcal{U}) = 99/100 =
1 - \varepsilon$, $|\mathcal{U}| = 1$), the unadjusted bound $\log(1) +
\varepsilon\log(2/\varepsilon)
= (1/100)\log 200$ is strictly smaller than the true Shannon entropy $\mathcal{H}(p) =
-(99/100)\log(99/100) - (1/100)\log(1/100)$, whereas adding the binary-entropy remainder
$+\varepsilon = 1/100$ makes the inequality hold. -/
theorem lemma4_2_entropy_remainder_counterexample :
    let P : Measure (Fin 2) :=
      (99 / 100 : ℝ≥0∞) • Measure.dirac 0 + (1 / 100 : ℝ≥0∞) • Measure.dirac 1
    let U : Fin 2 → Finset (Fin 2) := fun _ ↦ {0}
    let ε : ℝ := 1 / 100
    IsInformativeSet U id P ε ∧
      (∀ ω : Fin 2, (U ω).card = 1) ∧
      shannonEntropyReal P =
        -(99 / 100 : ℝ) * Real.log (99 / 100) - (1 / 100 : ℝ) * Real.log (1 / 100) ∧
      Real.log (1 : ℝ) + ε * Real.log (2 / ε) < shannonEntropyReal P ∧
      shannonEntropyReal P ≤ Real.log (1 : ℝ) + ε * Real.log (2 / ε) + ε := by
  dsimp only
  change IsInformativeSet (fun _ : Fin 2 ↦ ({0} : Finset (Fin 2))) id
      bernoulli99Measure (1 / 100) ∧
    (∀ ω : Fin 2, ({0} : Finset (Fin 2)).card = 1) ∧
    shannonEntropyReal bernoulli99Measure =
      -(99 / 100 : ℝ) * Real.log (99 / 100) - (1 / 100 : ℝ) * Real.log (1 / 100) ∧
    Real.log (1 : ℝ) + (1 / 100 : ℝ) * Real.log (2 / (1 / 100 : ℝ)) <
      shannonEntropyReal bernoulli99Measure ∧
    shannonEntropyReal bernoulli99Measure ≤
      Real.log (1 : ℝ) + (1 / 100 : ℝ) * Real.log (2 / (1 / 100 : ℝ)) + 1 / 100
  have hinf : IsInformativeSet (fun _ : Fin 2 ↦ ({0} : Finset (Fin 2))) id
      bernoulli99Measure (1 / 100) := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    have hset : {ω : Fin 2 | id ω ∈ ({0} : Finset (Fin 2))} = {0} := by
      ext ω
      simp
    rw [hset, bernoulli99Measure_real_zero]
    norm_num
  have hcard : ∀ ω : Fin 2, ({0} : Finset (Fin 2)).card = 1 := fun _ ↦ Finset.card_singleton 0
  have hent : shannonEntropyReal bernoulli99Measure =
      -(99 / 100 : ℝ) * Real.log (99 / 100) - (1 / 100 : ℝ) * Real.log (1 / 100) := by
    rw [shannonEntropyReal_def, Fin.sum_univ_two, bernoulli99Measure_real_zero,
      bernoulli99Measure_real_one]
    simp only [Real.negMulLog_def]
    ring
  have hlog200 :
      Real.log (1 : ℝ) + (1 / 100 : ℝ) * Real.log (2 / (1 / 100 : ℝ)) =
        (1 / 100 : ℝ) * Real.log 2 + (1 / 100 : ℝ) * Real.log 100 := by
    have hmul : Real.log (2 / (1 / 100 : ℝ)) = Real.log 2 + Real.log 100 := by
      rw [show (2 / (1 / 100 : ℝ)) = 2 * 100 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
    rw [Real.log_one, zero_add, hmul]
    ring
  have hlog100_inv : Real.log (1 / 100 : ℝ) = -Real.log 100 := by
    rw [one_div, Real.log_inv]
  have hlog99_ub : Real.log (99 / 100 : ℝ) ≤ -1 / 100 := by
    have h := Real.log_le_sub_one_of_pos (x := (99 / 100 : ℝ)) (by norm_num)
    linarith
  have hlog99_lb : -(1 / 99 : ℝ) ≤ Real.log (99 / 100 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (x := (100 / 99 : ℝ)) (by norm_num)
    have hinv : Real.log (100 / 99 : ℝ) = -Real.log (99 / 100 : ℝ) := by
      rw [show (100 / 99 : ℝ) = (99 / 100 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hlt : Real.log (1 : ℝ) + (1 / 100 : ℝ) * Real.log (2 / (1 / 100 : ℝ)) <
      shannonEntropyReal bernoulli99Measure := by
    rw [hlog200, hent, hlog100_inv]
    have h2 := log_two_le_five_sixths
    linarith
  have hle : shannonEntropyReal bernoulli99Measure ≤
      Real.log (1 : ℝ) + (1 / 100 : ℝ) * Real.log (2 / (1 / 100 : ℝ)) + 1 / 100 := by
    rw [hlog200, hent, hlog100_inv]
    have h2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  exact ⟨hinf, hcard, hent, hlt, hle⟩

end EntropyRemainderCounterexample

section Lemma4_3FirstMomentCounterexample

/-- Two-point probability measure on `Fin 2` with weight $3/4$ on `0` and $1/4$ on `1`. -/
private noncomputable def twoPointThreeQuarterMeasure : Measure (Fin 2) :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1

private instance : IsProbabilityMeasure twoPointThreeQuarterMeasure where
  measure_univ := by
    simp only [twoPointThreeQuarterMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
    calc (3 / 4 : ℝ≥0∞) + 1 / 4 = (3 + 1) / 4 := by rw [← ENNReal.add_div]
      _ = 4 / 4 := by norm_num
      _ = 1 := ENNReal.div_self (by norm_num) (by norm_num)

private lemma twoPointThreeQuarterMeasure_real_zero :
    twoPointThreeQuarterMeasure.real {0} = 3 / 4 := by
  simp [twoPointThreeQuarterMeasure, Measure.real]

private lemma twoPointThreeQuarterMeasure_real_one :
    twoPointThreeQuarterMeasure.real {1} = 1 / 4 := by
  simp [twoPointThreeQuarterMeasure, Measure.real]

private lemma integral_twoPointThreeQuarterMeasure (f : Fin 2 → ℝ) :
    ∫ ω, f ω ∂twoPointThreeQuarterMeasure = (3 / 4 : ℝ) * f 0 + (1 / 4 : ℝ) * f 1 := by
  have hint0 : Integrable f ((3 / 4 : ℝ≥0∞) • Measure.dirac (0 : Fin 2)) :=
    (integrable_dirac (by simp)).smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hint1 : Integrable f ((1 / 4 : ℝ≥0∞) • Measure.dirac (1 : Fin 2)) :=
    (integrable_dirac (by simp)).smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))
  rw [twoPointThreeQuarterMeasure, integral_add_measure hint0 hint1,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

private lemma setIntegral_singleton_twoPointThreeQuarterMeasure_one (f : Fin 2 → ℝ) :
    ∫ ω in ({1} : Set (Fin 2)), f ω ∂twoPointThreeQuarterMeasure = (1 / 4 : ℝ) * f 1 := by
  rw [integral_singleton]
  simp [twoPointThreeQuarterMeasure_real_one]

/-- Counterexample 5 (`theory.tex`, Lemma 4.3, lines 69–76; `appendix.tex`, lines 76–95):
for $K = 2, d = 2, T = 1$ with standard basis arms `stdBasisArm 2`, $C_1 = 1$, $\varepsilon = 1/4$,
and discrete law $P = \frac{3}{4}\delta_0 + \frac{1}{4}\delta_1$ on `Fin 2` with $\theta(0) = 0$,
$\theta(1) = 4 e_0$, $A^*(0) = 1$, $A^*(1) = 0$, and $\mathcal{U}(\omega) = \{1\}$:
(i) `IsInformativeSet U optimalArm P (1 / 4)` holds;
(ii) the expected reward range equals $1 \le 1$;
(iii) the out-of-$\mathcal{U}$ regret contribution at $t = 1$ equals $3/4 > 1/4 = C_1 T
\varepsilon$,
refuting Lemma 4.3 under only the first-moment expected reward range hypothesis. -/
theorem lemma4_3_first_moment_counterexample :
    let θ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, (4 : ℝ) • stdBasisArm 2 0]
    let optimalArm : Fin 2 → Fin 2 := ![1, 0]
    let U : Fin 2 → Finset (Fin 2) := fun _ ↦ {1}
    let P : Measure (Fin 2) :=
      (3 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1
    IsOptimalArm (stdBasisArm 2) θ optimalArm ∧
      IsInformativeSet U optimalArm P (1 / 4) ∧
      (∫ ω,
        (Finset.univ.sup' Finset.univ_nonempty
            (fun a ↦ actionMeanReward (stdBasisArm 2) (θ ω) a) -
          Finset.univ.inf' Finset.univ_nonempty
            (fun a ↦ actionMeanReward (stdBasisArm 2) (θ ω) a))
        ∂P = 1) ∧
      (∑ a ∈ Finset.univ \ ({1} : Finset (Fin 2)),
        P.real {ω | optimalArm ω = a} *
          ((∫ ω in {ω | optimalArm ω = a}, actionMeanReward (stdBasisArm 2) (θ ω) a ∂P) /
            P.real {ω | optimalArm ω = a} -
            ∫ ω, actionMeanReward (stdBasisArm 2) (θ ω) a ∂P) = 3 / 4) ∧
      (1 : ℝ) * 1 * (1 / 4 : ℝ) <
        ∑ a ∈ Finset.univ \ ({1} : Finset (Fin 2)),
          P.real {ω | optimalArm ω = a} *
            ((∫ ω in {ω | optimalArm ω = a}, actionMeanReward (stdBasisArm 2) (θ ω) a ∂P) /
              P.real {ω | optimalArm ω = a} -
              ∫ ω, actionMeanReward (stdBasisArm 2) (θ ω) a ∂P) := by
  dsimp only
  change IsOptimalArm (stdBasisArm 2) (![0, (4 : ℝ) • stdBasisArm 2 0]) (![1, 0]) ∧
    IsInformativeSet (fun _ : Fin 2 ↦ ({1} : Finset (Fin 2))) (![1, 0])
      twoPointThreeQuarterMeasure (1 / 4) ∧
    (∫ ω,
      (Finset.univ.sup' Finset.univ_nonempty
          (fun a ↦ actionMeanReward (stdBasisArm 2) ((![0, (4 : ℝ) • stdBasisArm 2 0]) ω) a) -
        Finset.univ.inf' Finset.univ_nonempty
          (fun a ↦ actionMeanReward (stdBasisArm 2) ((![0, (4 : ℝ) • stdBasisArm 2 0]) ω) a))
      ∂twoPointThreeQuarterMeasure = 1) ∧
    (∑ a ∈ Finset.univ \ ({1} : Finset (Fin 2)),
      twoPointThreeQuarterMeasure.real {ω | (![1, 0] : Fin 2 → Fin 2) ω = a} *
        ((∫ ω in {ω | (![1, 0] : Fin 2 → Fin 2) ω = a},
            actionMeanReward (stdBasisArm 2) ((![0, (4 : ℝ) • stdBasisArm 2 0]) ω) a
            ∂twoPointThreeQuarterMeasure) /
          twoPointThreeQuarterMeasure.real {ω | (![1, 0] : Fin 2 → Fin 2) ω = a} -
          ∫ ω, actionMeanReward (stdBasisArm 2) ((![0, (4 : ℝ) • stdBasisArm 2 0]) ω) a
            ∂twoPointThreeQuarterMeasure) = 3 / 4) ∧
    (1 : ℝ) * 1 * (1 / 4 : ℝ) <
      ∑ a ∈ Finset.univ \ ({1} : Finset (Fin 2)),
        twoPointThreeQuarterMeasure.real {ω | (![1, 0] : Fin 2 → Fin 2) ω = a} *
          ((∫ ω in {ω | (![1, 0] : Fin 2 → Fin 2) ω = a},
              actionMeanReward (stdBasisArm 2) ((![0, (4 : ℝ) • stdBasisArm 2 0]) ω) a
              ∂twoPointThreeQuarterMeasure) /
            twoPointThreeQuarterMeasure.real {ω | (![1, 0] : Fin 2 → Fin 2) ω = a} -
            ∫ ω, actionMeanReward (stdBasisArm 2) ((![0, (4 : ℝ) • stdBasisArm 2 0]) ω) a
              ∂twoPointThreeQuarterMeasure)
  have hopt : IsOptimalArm (stdBasisArm 2) (![0, (4 : ℝ) • stdBasisArm 2 0]) (![1, 0]) := by
    intro ω a
    fin_cases ω <;> fin_cases a <;> simp [stdBasisArm_def, EuclideanSpace.single]
  have hinf : IsInformativeSet (fun _ : Fin 2 ↦ ({1} : Finset (Fin 2))) (![1, 0])
      twoPointThreeQuarterMeasure (1 / 4) := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    have hset : {ω : Fin 2 | (![1, 0] : Fin 2 → Fin 2) ω ∈ ({1} : Finset (Fin 2))} = {0} := by
      ext ω
      fin_cases ω <;> simp
    rw [hset, twoPointThreeQuarterMeasure_real_zero]
    norm_num
  have hrange : ∫ ω,
      (Finset.univ.sup' Finset.univ_nonempty
          (fun a ↦ actionMeanReward (stdBasisArm 2) ((![0, (4 : ℝ) • stdBasisArm 2 0]) ω) a) -
        Finset.univ.inf' Finset.univ_nonempty
          (fun a ↦ actionMeanReward (stdBasisArm 2) ((![0, (4 : ℝ) • stdBasisArm 2 0]) ω) a))
      ∂twoPointThreeQuarterMeasure = 1 := by
    rw [integral_twoPointThreeQuarterMeasure]
    have h0 : Finset.univ.sup' Finset.univ_nonempty
          (fun a ↦ actionMeanReward (stdBasisArm 2) ((![0, (4 : ℝ) • stdBasisArm 2 0]) 0) a) -
        Finset.univ.inf' Finset.univ_nonempty
          (fun a ↦ actionMeanReward (stdBasisArm 2) ((![0, (4 : ℝ) • stdBasisArm 2 0]) 0) a) =
            0 := by
      simp [Fin.univ_succ, actionMeanReward_def]
    have h1 : Finset.univ.sup' Finset.univ_nonempty
          (fun a ↦ actionMeanReward (stdBasisArm 2) ((![0, (4 : ℝ) • stdBasisArm 2 0]) 1) a) -
        Finset.univ.inf' Finset.univ_nonempty
          (fun a ↦ actionMeanReward (stdBasisArm 2) ((![0, (4 : ℝ) • stdBasisArm 2 0]) 1) a) =
            4 := by
      simp [Fin.univ_succ, stdBasisArm_def, EuclideanSpace.single]
    rw [h0, h1]
    norm_num
  have hout : (∑ a ∈ Finset.univ \ ({1} : Finset (Fin 2)),
      twoPointThreeQuarterMeasure.real {ω | (![1, 0] : Fin 2 → Fin 2) ω = a} *
        ((∫ ω in {ω | (![1, 0] : Fin 2 → Fin 2) ω = a},
            actionMeanReward (stdBasisArm 2) ((![0, (4 : ℝ) • stdBasisArm 2 0]) ω) a
            ∂twoPointThreeQuarterMeasure) /
          twoPointThreeQuarterMeasure.real {ω | (![1, 0] : Fin 2 → Fin 2) ω = a} -
          ∫ ω, actionMeanReward (stdBasisArm 2) ((![0, (4 : ℝ) • stdBasisArm 2 0]) ω) a
            ∂twoPointThreeQuarterMeasure)) = 3 / 4 := by
    have hdiff : Finset.univ \ ({1} : Finset (Fin 2)) = {0} := by decide
    have hset0 : {ω : Fin 2 | (![1, 0] : Fin 2 → Fin 2) ω = 0} = {1} := by
      ext ω
      fin_cases ω <;> simp
    rw [hdiff, Finset.sum_singleton, hset0, twoPointThreeQuarterMeasure_real_one,
      setIntegral_singleton_twoPointThreeQuarterMeasure_one, integral_twoPointThreeQuarterMeasure]
    simp [stdBasisArm_def, EuclideanSpace.single]
    norm_num
  exact ⟨hopt, hinf, hrange, hout, by linarith⟩

end Lemma4_3FirstMomentCounterexample

section Lemma4_2EmptyUCounterexample

open ProbabilityTheory

private noncomputable def ce6_μ0 : Measure (Fin 5) := Measure.dirac 0

private noncomputable def ce6_μ1 : Measure (Fin 5) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3 + Measure.dirac 4)

private noncomputable def ce6Measure : Measure (Fin 5) :=
  (99 / 100 : ℝ≥0∞) • Measure.dirac 0 +
    (1 / 400 : ℝ≥0∞) • (Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3 + Measure.dirac 4)

private lemma ce6Measure_eq :
    ce6Measure = (99 / 100 : ℝ≥0∞) • ce6_μ0 + (1 / 100 : ℝ≥0∞) • ce6_μ1 := by
  rw [ce6Measure, ce6_μ0, ce6_μ1, smul_smul]
  congr 2
  rw [show (1 / 100 : ℝ≥0∞) = ((1 / 100 : ℝ≥0) : ℝ≥0∞) by simp,
    show (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by simp,
    show (1 / 400 : ℝ≥0∞) = ((1 / 400 : ℝ≥0) : ℝ≥0∞) by simp]
  norm_cast
  norm_num

private instance : IsProbabilityMeasure ce6_μ0 := Measure.dirac.isProbabilityMeasure

private instance : IsProbabilityMeasure ce6_μ1 where
  measure_univ := by
    simp only [ce6_μ1, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      measure_univ, smul_eq_mul]
    rw [show (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by simp,
      show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) by simp]
    norm_cast
    norm_num

private instance : IsProbabilityMeasure ce6Measure where
  measure_univ := by
    rw [ce6Measure_eq]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [show (99 / 100 : ℝ≥0∞) = ((99 / 100 : ℝ≥0) : ℝ≥0∞) by simp,
      show (1 / 100 : ℝ≥0∞) = ((1 / 100 : ℝ≥0) : ℝ≥0∞) by simp]
    norm_cast
    norm_num

private lemma ce6_μ1_map {α : Type*} [MeasurableSpace α] (f : Fin 5 → α) :
    ce6_μ1.map f = (1 / 4 : ℝ≥0∞) •
      (Measure.dirac (f 1) + Measure.dirac (f 2) + Measure.dirac (f 3) + Measure.dirac (f 4)) := by
  rw [ce6_μ1, Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_add _ _ Measurable.of_discrete, Measure.map_add _ _ Measurable.of_discrete,
    Measure.map_add _ _ Measurable.of_discrete, Measure.map_dirac' Measurable.of_discrete,
    Measure.map_dirac' Measurable.of_discrete, Measure.map_dirac' Measurable.of_discrete,
    Measure.map_dirac' Measurable.of_discrete]

private lemma integral_ce6_μ1 (f : Fin 5 → ℝ) :
    ∫ ω, f ω ∂ce6_μ1 = (1 / 4 : ℝ) * (f 1 + f 2 + f 3 + f 4) := by
  have h : ∀ i : Fin 5, Integrable f (Measure.dirac i) := fun _ ↦ Integrable.of_finite
  rw [ce6_μ1, integral_smul_measure,
    integral_add_measure (((h 1).add_measure (h 2)).add_measure (h 3)) (h 4),
    integral_add_measure ((h 1).add_measure (h 2)) (h 3),
    integral_add_measure (h 1) (h 2), integral_dirac, integral_dirac, integral_dirac,
      integral_dirac]
  norm_num

private lemma integral_ce6Measure (f : Fin 5 → ℝ) :
    ∫ ω, f ω ∂ce6Measure =
      (99 / 100 : ℝ) * f 0 + (1 / 400 : ℝ) * (f 1 + f 2 + f 3 + f 4) := by
  have hint0 : Integrable f ((99 / 100 : ℝ≥0∞) • ce6_μ0) :=
    Integrable.of_finite.smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hint1 : Integrable f ((1 / 100 : ℝ≥0∞) • ce6_μ1) :=
    Integrable.of_finite.smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))
  rw [ce6Measure_eq, integral_add_measure hint0 hint1, integral_smul_measure,
    integral_smul_measure, ce6_μ0, integral_dirac, integral_ce6_μ1]
  simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]; ring

private noncomputable def ce6_θ : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![stdBasisArm 2 1, stdBasisArm 2 1, stdBasisArm 2 1, stdBasisArm 2 0, stdBasisArm 2 0]

private def ce6_opt : Fin 5 → Fin 2 := ![1, 1, 1, 0, 0]
private def ce6_D0 : Fin 5 → Fin 2 := ![0, 1, 1, 1, 1]
private def ce6_act : Fin 1 → Fin 5 → Fin 2 := fun _ ↦ ![1, 1, 0, 1, 0]

private noncomputable def ce6_rew : Fin 1 → Fin 5 → ℝ :=
  fun t ω ↦ actionMeanReward (stdBasisArm 2) (ce6_θ ω) (ce6_act t ω)

private abbrev Ce6Hist := Fin 2 × (Fin 0 → Fin 2 × ℝ)
private def ce6_h0 : Ce6Hist := (0, Fin.elim0)
private def ce6_h1 : Ce6Hist := (1, Fin.elim0)

private noncomputable def ce6_H0 : Fin 5 → Ce6Hist :=
  historyWithOffline ce6_D0 (fun s ω ↦ (ce6_act s ω, ce6_rew s ω)) 0 (Nat.zero_le 1)

private lemma ce6_H0_eval (ω : Fin 5) : ce6_H0 ω = if ω = 0 then ce6_h0 else ce6_h1 := by
  fin_cases ω <;>
    exact Prod.ext (by simp [ce6_H0, historyWithOffline_def, ce6_D0, ce6_h0, ce6_h1])
      (Subsingleton.elim _ _)

private noncomputable def ce6_κ : Kernel Ce6Hist (Fin 5) :=
  { toFun := fun h ↦ if h.1 = 0 then ce6_μ0 else ce6_μ1
    measurable' := Measurable.ite (measurable_fst (measurableSet_singleton 0))
      measurable_const measurable_const }

private lemma ce6_κ_apply (h : Ce6Hist) : ce6_κ h = if h.1 = 0 then ce6_μ0 else ce6_μ1 := rfl

private instance : IsMarkovKernel ce6_κ where
  isProbabilityMeasure h := by rw [ce6_κ_apply]; split_ifs <;> infer_instance

private lemma ce6_map_H0 : ce6Measure.map ce6_H0 =
    (99 / 100 : ℝ≥0∞) • Measure.dirac ce6_h0 + (1 / 100 : ℝ≥0∞) • Measure.dirac ce6_h1 := by
  rw [ce6Measure_eq, Measure.map_add _ _ Measurable.of_discrete,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable]
  have h0 : ce6_μ0.map ce6_H0 = Measure.dirac ce6_h0 := by
    rw [ce6_μ0, Measure.map_dirac' Measurable.of_discrete, ce6_H0_eval 0]; simp
  have h1 : ce6_μ1.map ce6_H0 = Measure.dirac ce6_h1 := by
    rw [ce6_μ1_map, ce6_H0_eval 1, ce6_H0_eval 2, ce6_H0_eval 3, ce6_H0_eval 4]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ext s _; simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hfour : (1 / 4 : ℝ≥0∞) * 4 = 1 := by
      rw [show (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by simp,
        show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) by simp]
      norm_cast; norm_num
    calc (1 / 4 : ℝ≥0∞) * (Measure.dirac ce6_h1 s + Measure.dirac ce6_h1 s +
            Measure.dirac ce6_h1 s + Measure.dirac ce6_h1 s)
        = ((1 / 4 : ℝ≥0∞) * 4) * Measure.dirac ce6_h1 s := by ring
      _ = Measure.dirac ce6_h1 s := by rw [hfour, one_mul]
  rw [h0, h1]

private lemma ce6_map_prod_H0 :
    ce6Measure.map (fun ω ↦ (ce6_H0 ω, ω)) = (ce6Measure.map ce6_H0) ⊗ₘ ce6_κ := by
  ext s hs
  have hLHS : ce6Measure.map (fun ω ↦ (ce6_H0 ω, ω)) =
      (99 / 100 : ℝ≥0∞) • (ce6_μ0.map (fun ω ↦ (ce6_h0, ω))) +
        (1 / 100 : ℝ≥0∞) • (ce6_μ1.map (fun ω ↦ (ce6_h1, ω))) := by
    rw [ce6Measure_eq, Measure.map_add _ _ Measurable.of_discrete,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable]
    have h0 : ce6_μ0.map (fun ω ↦ (ce6_H0 ω, ω)) = ce6_μ0.map (fun ω ↦ (ce6_h0, ω)) := by
      rw [ce6_μ0, Measure.map_dirac' Measurable.of_discrete,
        Measure.map_dirac' Measurable.of_discrete, ce6_H0_eval 0]; simp
    have h1 : ce6_μ1.map (fun ω ↦ (ce6_H0 ω, ω)) = ce6_μ1.map (fun ω ↦ (ce6_h1, ω)) := by
      rw [ce6_μ1_map, ce6_μ1_map, ce6_H0_eval 1, ce6_H0_eval 2, ce6_H0_eval 3, ce6_H0_eval 4]; simp
    rw [h0, h1]
  rw [hLHS, Measure.compProd_apply hs, ce6_map_H0, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ce6_κ_apply, ce6_h0, ce6_h1, Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [Measure.map_apply Measurable.of_discrete hs, Measure.map_apply Measurable.of_discrete hs]

private lemma ce6_condDistrib_ae {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [Nonempty α] (Y : Fin 5 → α) :
    condDistrib Y ce6_H0 ce6Measure =ᵐ[ce6Measure.map ce6_H0] ce6_κ.map Y := by
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    Measurable.of_discrete Measurable.of_discrete ?_
  calc ce6Measure.map (fun ω ↦ (ce6_H0 ω, Y ω))
      = (ce6Measure.map (fun ω ↦ (ce6_H0 ω, ω))).map (Prod.map id Y) := by
        rw [Measure.map_map (measurable_id.prodMap Measurable.of_discrete) Measurable.of_discrete]
        rfl
    _ = ((ce6Measure.map ce6_H0) ⊗ₘ ce6_κ).map (Prod.map id Y) := by rw [ce6_map_prod_H0]
    _ = (ce6Measure.map ce6_H0) ⊗ₘ (ce6_κ.map Y) :=
        (Measure.compProd_map (Measurable.of_discrete (f := Y))).symm

private lemma ce6_ae_apply_of_ne_zero {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → β} (hfg : f =ᵐ[μ] g) (a : α) (ha : μ {a} ≠ 0) : f a = g a := by
  by_contra hne; exact ha (measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hfg))

private lemma ce6_map_H0_h1_ne_zero : (ce6Measure.map ce6_H0) {ce6_h1} ≠ 0 := by
  rw [ce6_map_H0]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  intro h0
  have h1 : (1 / 100 : ℝ≥0∞) * Measure.dirac ce6_h1 {ce6_h1} = 0 :=
    le_antisymm (le_trans le_add_self h0.le) bot_le
  simp at h1

private lemma ce6_compProd_congr_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (κ₁ κ₂ : Kernel α β) [IsSFiniteKernel κ₁] [IsSFiniteKernel κ₂]
    (h : κ₁ =ᵐ[μ] κ₂) : μ ⊗ₘ κ₁ = μ ⊗ₘ κ₂ := by
  ext s hs; rw [Measure.compProd_apply hs, Measure.compProd_apply hs]
  refine lintegral_congr_ae ?_; filter_upwards [h] with a ha; rw [ha]

private noncomputable def ce6_κD : Kernel (Fin 2) (Fin 5) :=
  { toFun := fun d ↦ if d = 0 then ce6_μ0 else ce6_μ1
    measurable' := Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const }

private lemma ce6_κD_apply (d : Fin 2) : ce6_κD d = if d = 0 then ce6_μ0 else ce6_μ1 := rfl

private instance : IsMarkovKernel ce6_κD where
  isProbabilityMeasure d := by rw [ce6_κD_apply]; split_ifs <;> infer_instance

private lemma ce6_map_D0 : ce6Measure.map ce6_D0 =
    (99 / 100 : ℝ≥0∞) • Measure.dirac 0 + (1 / 100 : ℝ≥0∞) • Measure.dirac 1 := by
  have heq : ce6_D0 = Prod.fst ∘ ce6_H0 := by
    ext ω; fin_cases ω <;> simp [ce6_D0, ce6_H0_eval, ce6_h0, ce6_h1]
  rw [heq, ← Measure.map_map measurable_fst Measurable.of_discrete, ce6_map_H0,
    Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst]; rfl

private lemma ce6_condDistrib_opt_D0 :
    condDistrib ce6_opt ce6_D0 ce6Measure =ᵐ[ce6Measure.map ce6_D0] ce6_κD.map ce6_opt := by
  have hprod : ce6Measure.map (fun ω ↦ (ce6_D0 ω, ω)) = (ce6Measure.map ce6_D0) ⊗ₘ ce6_κD := by
    ext s hs
    have hLHS : ce6Measure.map (fun ω ↦ (ce6_D0 ω, ω)) =
        (99 / 100 : ℝ≥0∞) • (ce6_μ0.map (fun ω ↦ ((0 : Fin 2), ω))) +
          (1 / 100 : ℝ≥0∞) • (ce6_μ1.map (fun ω ↦ ((1 : Fin 2), ω))) := by
      rw [ce6Measure_eq, Measure.map_add _ _ Measurable.of_discrete,
        Measure.map_smul _ Measurable.of_discrete.aemeasurable,
        Measure.map_smul _ Measurable.of_discrete.aemeasurable]
      have h0 : ce6_μ0.map (fun ω ↦ (ce6_D0 ω, ω)) = ce6_μ0.map (fun ω ↦ ((0 : Fin 2), ω)) := by
        rw [ce6_μ0, Measure.map_dirac' Measurable.of_discrete,
          Measure.map_dirac' Measurable.of_discrete]; rfl
      have h1 : ce6_μ1.map (fun ω ↦ (ce6_D0 ω, ω)) = ce6_μ1.map (fun ω ↦ ((1 : Fin 2), ω)) := by
        rw [ce6_μ1_map, ce6_μ1_map]; rfl
      rw [h0, h1]
    rw [hLHS, Measure.compProd_apply hs, ce6_map_D0, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ce6_κD_apply, ↓reduceIte, one_ne_zero]
    rw [Measure.map_apply Measurable.of_discrete hs, Measure.map_apply Measurable.of_discrete hs]
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    Measurable.of_discrete Measurable.of_discrete ?_
  calc ce6Measure.map (fun ω ↦ (ce6_D0 ω, ce6_opt ω))
      = (ce6Measure.map (fun ω ↦ (ce6_D0 ω, ω))).map (Prod.map id ce6_opt) := by
        rw [Measure.map_map (measurable_id.prodMap Measurable.of_discrete) Measurable.of_discrete]
        rfl
    _ = ((ce6Measure.map ce6_D0) ⊗ₘ ce6_κD).map (Prod.map id ce6_opt) := by rw [hprod]
    _ = (ce6Measure.map ce6_D0) ⊗ₘ (ce6_κD.map ce6_opt) :=
        (Measure.compProd_map (Measurable.of_discrete (f := ce6_opt))).symm

private noncomputable def ce6_bandit :
    ThompsonSamplingBandit (Fin 5) (Fin 2) (Fin 2) 1 ce6Measure (stdBasisArm 2) where
  θ := ce6_θ
  optimalArm := ce6_opt
  D₀ := ce6_D0
  act := ce6_act
  rew := ce6_rew
  vθ := 1
  vη := 1
  hv_pos := by norm_num
  hθ_meas := Measurable.of_discrete
  hθ_int := Integrable.of_finite
  hopt_meas := Measurable.of_discrete
  hopt := fun ω a ↦ by
    fin_cases ω <;> fin_cases a <;>
      simp [ce6_θ, ce6_opt, actionMeanReward_stdBasisArm, stdBasisArm_def, EuclideanSpace.single]
  hD₀_meas := Measurable.of_discrete
  hact_meas := fun _ ↦ Measurable.of_discrete
  hrew_meas := fun _ ↦ Measurable.of_discrete
  hrew_int := fun _ ↦ Integrable.of_finite
  hcond_indep := fun t ↦ by
    obtain rfl : t = 0 := Fin.eq_zero t
    rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete,
      ← Measure.compProd_eq_comp_prod]
    have hae1 : condDistrib (fun ω ↦ (ce6_θ ω, ce6_opt ω)) ce6_H0 ce6Measure
        =ᵐ[ce6Measure.map ce6_H0] ce6_κ.map (fun ω ↦ (ce6_θ ω, ce6_opt ω)) :=
      ce6_condDistrib_ae _
    have hae2 : condDistrib (ce6_act 0) ce6_H0 ce6Measure
        =ᵐ[ce6Measure.map ce6_H0] ce6_κ.map (ce6_act 0) :=
      ce6_condDistrib_ae _
    have hae_prod :
        (condDistrib (fun ω ↦ (ce6_θ ω, ce6_opt ω)) ce6_H0 ce6Measure).prod
            (condDistrib (ce6_act 0) ce6_H0 ce6Measure) =ᵐ[ce6Measure.map ce6_H0]
          (ce6_κ.map (fun ω ↦ (ce6_θ ω, ce6_opt ω))).prod (ce6_κ.map (ce6_act 0)) := by
      filter_upwards [hae1, hae2] with h h1 h2
      rw [Kernel.prod_apply, Kernel.prod_apply, h1, h2]
    change ce6Measure.map (fun ω ↦ (ce6_H0 ω, (ce6_θ ω, ce6_opt ω), ce6_act 0 ω)) =
      (ce6Measure.map ce6_H0) ⊗ₘ
        ((condDistrib (fun ω ↦ (ce6_θ ω, ce6_opt ω)) ce6_H0 ce6Measure).prod
          (condDistrib (ce6_act 0) ce6_H0 ce6Measure))
    rw [ce6_compProd_congr_ae _ _ _ hae_prod]
    have hLHS : ce6Measure.map (fun ω ↦ (ce6_H0 ω, (ce6_θ ω, ce6_opt ω), ce6_act 0 ω)) =
        (ce6Measure.map ce6_H0) ⊗ₘ
          (ce6_κ.map (fun ω ↦ ((ce6_θ ω, ce6_opt ω), ce6_act 0 ω))) := by
      calc ce6Measure.map (fun ω ↦ (ce6_H0 ω, (ce6_θ ω, ce6_opt ω), ce6_act 0 ω))
          = (ce6Measure.map (fun ω ↦ (ce6_H0 ω, ω))).map
              (Prod.map id (fun ω ↦ ((ce6_θ ω, ce6_opt ω), ce6_act 0 ω))) := by
            rw [Measure.map_map (measurable_id.prodMap Measurable.of_discrete)
              Measurable.of_discrete]
            rfl
        _ = ((ce6Measure.map ce6_H0) ⊗ₘ ce6_κ).map
              (Prod.map id (fun ω ↦ ((ce6_θ ω, ce6_opt ω), ce6_act 0 ω))) := by
            rw [ce6_map_prod_H0]
        _ = (ce6Measure.map ce6_H0) ⊗ₘ
              (ce6_κ.map (fun ω ↦ ((ce6_θ ω, ce6_opt ω), ce6_act 0 ω))) :=
            (Measure.compProd_map Measurable.of_discrete).symm
    rw [hLHS]; congr 1; ext h : 1
    rw [Kernel.map_apply _ Measurable.of_discrete, Kernel.prod_apply,
      Kernel.map_apply _ Measurable.of_discrete, Kernel.map_apply _ Measurable.of_discrete,
        ce6_κ_apply]
    split_ifs
    · rw [ce6_μ0, Measure.map_dirac' Measurable.of_discrete,
      Measure.map_dirac' Measurable.of_discrete,
        Measure.map_dirac' Measurable.of_discrete, Measure.dirac_prod_dirac]
    · have hhalf : (1 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = 1 / 2 := by
        rw [show (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by simp,
          show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by simp]
        norm_cast; norm_num
      have hp1 : ce6_μ1.map (fun ω ↦ (ce6_θ ω, ce6_opt ω)) =
          (1 / 2 : ℝ≥0∞) • Measure.dirac (stdBasisArm 2 1, (1 : Fin 2)) +
            (1 / 2 : ℝ≥0∞) • Measure.dirac (stdBasisArm 2 0, (0 : Fin 2)) := by
        rw [ce6_μ1_map]; simp only [ce6_θ, ce6_opt, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.isValue]
        ext s _; simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]
        calc (1 / 4 : ℝ≥0∞) * (Measure.dirac (stdBasisArm 2 1, (1 : Fin 2)) s +
                Measure.dirac (stdBasisArm 2 1, (1 : Fin 2)) s +
                Measure.dirac (stdBasisArm 2 0, (0 : Fin 2)) s +
                Measure.dirac (stdBasisArm 2 0, (0 : Fin 2)) s)
            = ((1 / 4 : ℝ≥0∞) + 1 / 4) * Measure.dirac (stdBasisArm 2 1, (1 : Fin 2)) s +
                ((1 / 4 : ℝ≥0∞) + 1 / 4) * Measure.dirac (stdBasisArm 2 0, (0 : Fin 2)) s := by ring
          _ = (1 / 2 : ℝ≥0∞) * Measure.dirac (stdBasisArm 2 1, (1 : Fin 2)) s +
                (1 / 2 : ℝ≥0∞) * Measure.dirac (stdBasisArm 2 0, (0 : Fin 2)) s := by rw [hhalf]
      have hp2 : ce6_μ1.map (ce6_act 0) =
          (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2) +
            (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 2) := by
        rw [ce6_μ1_map]; simp only [ce6_act, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        ext s _; simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]
        calc (1 / 4 : ℝ≥0∞) * (Measure.dirac (1 : Fin 2) s + Measure.dirac (0 : Fin 2) s +
                Measure.dirac (1 : Fin 2) s + Measure.dirac (0 : Fin 2) s)
            = ((1 / 4 : ℝ≥0∞) + 1 / 4) * Measure.dirac (1 : Fin 2) s +
                ((1 / 4 : ℝ≥0∞) + 1 / 4) * Measure.dirac (0 : Fin 2) s := by ring
          _ = (1 / 2 : ℝ≥0∞) * Measure.dirac (1 : Fin 2) s +
                (1 / 2 : ℝ≥0∞) * Measure.dirac (0 : Fin 2) s := by rw [hhalf]
      have hj : ce6_μ1.map (fun ω ↦ ((ce6_θ ω, ce6_opt ω), ce6_act 0 ω)) =
          (1 / 4 : ℝ≥0∞) • (Measure.dirac ((stdBasisArm 2 1, (1 : Fin 2)), (1 : Fin 2)) +
              Measure.dirac ((stdBasisArm 2 1, (1 : Fin 2)), (0 : Fin 2)) +
              Measure.dirac ((stdBasisArm 2 0, (0 : Fin 2)), (1 : Fin 2)) +
              Measure.dirac ((stdBasisArm 2 0, (0 : Fin 2)), (0 : Fin 2))) := by
                rw [ce6_μ1_map]; rfl
      have hquarter : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 / 4 := by
        rw [show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by simp,
          show (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by simp]
        norm_cast; norm_num
      rw [hp1, hp2, hj]; ext s _
      simp only [Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
        Measure.prod_smul_right, Measure.dirac_prod_dirac, FunLike.coe_smul, FunLike.coe_add,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul, smul_add, smul_smul, hquarter]; ring
  hprob_match := fun t ↦ by
    obtain rfl : t = 0 := Fin.eq_zero t
    have hae1 : condDistrib (ce6_act 0) ce6_H0 ce6Measure
        =ᵐ[ce6Measure.map ce6_H0] ce6_κ.map (ce6_act 0) := ce6_condDistrib_ae _
    have hae2 : condDistrib ce6_opt ce6_H0 ce6Measure
        =ᵐ[ce6Measure.map ce6_H0] ce6_κ.map ce6_opt := ce6_condDistrib_ae _
    have heq_κ : ce6_κ.map (ce6_act 0) = ce6_κ.map ce6_opt := by
      ext h : 1
      rw [Kernel.map_apply _ Measurable.of_discrete, Kernel.map_apply _ Measurable.of_discrete,
        ce6_κ_apply]
      split_ifs
      · rw [ce6_μ0, Measure.map_dirac' Measurable.of_discrete,
        Measure.map_dirac' Measurable.of_discrete]; rfl
      · rw [ce6_μ1_map, ce6_μ1_map]
        have ha1 : ce6_act 0 1 = 1 := rfl
        have ha2 : ce6_act 0 2 = 0 := rfl
        have ha3 : ce6_act 0 3 = 1 := rfl
        have ha4 : ce6_act 0 4 = 0 := rfl
        have ho1 : ce6_opt 1 = 1 := rfl
        have ho2 : ce6_opt 2 = 1 := rfl
        have ho3 : ce6_opt 3 = 0 := rfl
        have ho4 : ce6_opt 4 = 0 := rfl
        rw [ha1, ha2, ha3, ha4, ho1, ho2, ho3, ho4]; ext s _
        simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]; ring
    filter_upwards [hae1, hae2] with h h1 h2
    exact h1.trans ((congrArg (fun κ : Kernel Ce6Hist (Fin 2) ↦ κ h) heq_κ).trans h2.symm)
  hnoise_indep := fun t ↦ by
    have hzero : (fun ω ↦ ce6_rew t ω - actionMeanReward (stdBasisArm 2) (ce6_θ ω) (ce6_act t ω)) =
        fun _ ↦ (0 : ℝ) := by ext ω; simp [ce6_rew]
    rw [hzero]; exact indepFun_const_right _ 0
  hnoise_mean := fun t ↦ by simp [ce6_rew]
  hnoise_subg := fun t ↦ by
    have hzero : (fun ω ↦ ce6_rew t ω - actionMeanReward (stdBasisArm 2) (ce6_θ ω) (ce6_act t ω)) =
        fun _ ↦ (0 : ℝ) := by ext ω; simp [ce6_rew]
    rw [hzero]; refine ⟨fun _ ↦ integrable_const _, fun s ↦ ?_⟩
    simp only [mgf, mul_zero, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
      NNReal.coe_one, one_mul]
    exact Real.one_le_exp (by positivity)
  hpost_subg := fun t ↦ by
    obtain rfl : t = 0 := Fin.eq_zero t
    filter_upwards [ce6_condDistrib_ae ce6_θ] with h hh a
    change HasSubgaussianMGF (fun x ↦ actionMeanReward (stdBasisArm 2) x a -
        ∫ y, actionMeanReward (stdBasisArm 2) y a ∂(condDistrib ce6_θ ce6_H0 ce6Measure h))
      1 (condDistrib ce6_θ ce6_H0 ce6Measure h)
    rw [hh, Kernel.map_apply _ Measurable.of_discrete]
    have _ : IsProbabilityMeasure ((ce6_κ h).map ce6_θ) :=
      ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    have hmem : ∀ᵐ x ∂((ce6_κ h).map ce6_θ),
        actionMeanReward (stdBasisArm 2) x a ∈ Set.Icc (0 : ℝ) 1 := by
      have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) |
          actionMeanReward (stdBasisArm 2) x a ∉ Set.Icc (0 : ℝ) 1} :=
        measurableSet_Icc.preimage (continuous_const.inner continuous_id).measurable |>.compl
      rw [ae_iff, Measure.map_apply Measurable.of_discrete hmeas, ce6_κ_apply]
      split_ifs
      · rw [ce6_μ0, Measure.dirac_apply' _ (hmeas.preimage Measurable.of_discrete)]
        fin_cases a <;> simp [ce6_θ, actionMeanReward_stdBasisArm, stdBasisArm_def,
          EuclideanSpace.single]
      · rw [ce6_μ1]
        simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          Measure.dirac_apply' _ (hmeas.preimage Measurable.of_discrete)]
        fin_cases a <;> simp [ce6_θ, actionMeanReward_stdBasisArm, stdBasisArm_def,
          EuclideanSpace.single]
    have hsub := hasSubgaussianMGF_of_mem_Icc
      (continuous_const.inner continuous_id).measurable.aemeasurable hmem
    refine ⟨hsub.integrable_exp_mul, fun s ↦ ?_⟩
    refine (hsub.mgf_le s).trans (Real.exp_le_exp.mpr ?_)
    have hnorm : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
    rw [NNReal.coe_one, hnorm]; nlinarith [sq_nonneg s]

private lemma ce6_condEntropyGiven_eval :
    condEntropyGiven ce6_opt ce6_D0 ce6Measure = (1 / 100 : ℝ) * Real.log 2 := by
  rw [condEntropyGiven_def]
  have hcongr : (fun u ↦ shannonEntropyReal (condDistrib ce6_opt ce6_D0 ce6Measure u))
      =ᵐ[ce6Measure.map ce6_D0]
      fun u ↦ shannonEntropyReal ((ce6_κD.map ce6_opt) u) := by
    filter_upwards [ce6_condDistrib_opt_D0] with u hu
    rw [hu]
  rw [integral_congr_ae hcongr, ce6_map_D0]
  have hint0 : Integrable (fun u ↦ shannonEntropyReal ((ce6_κD.map ce6_opt) u))
      ((99 / 100 : ℝ≥0∞) • Measure.dirac (0 : Fin 2)) :=
    Integrable.of_finite.smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have hint1 : Integrable (fun u ↦ shannonEntropyReal ((ce6_κD.map ce6_opt) u))
      ((1 / 100 : ℝ≥0∞) • Measure.dirac (1 : Fin 2)) :=
    Integrable.of_finite.smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))
  rw [integral_add_measure hint0 hint1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  have hsh0 : shannonEntropyReal ((ce6_κD.map ce6_opt) 0) = 0 := by
    rw [Kernel.map_apply _ Measurable.of_discrete, ce6_κD_apply, ite_eq_left_iff.mpr (by simp),
      ce6_μ0, Measure.map_dirac' Measurable.of_discrete, shannonEntropyReal_def, Fin.sum_univ_two]
    simp [ce6_opt, Measure.real]
  have hsh1 : shannonEntropyReal ((ce6_κD.map ce6_opt) 1) = Real.log 2 := by
    rw [Kernel.map_apply _ Measurable.of_discrete, ce6_κD_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
    have hmap : ce6_μ1.map ce6_opt =
        (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 2) := by
      rw [ce6_μ1_map]
      simp only [ce6_opt, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      have hhalf : (1 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = 1 / 2 := by
        rw [show (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by simp,
          show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by simp]
        norm_cast; norm_num
      ext s _
      simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      calc (1 / 4 : ℝ≥0∞) * (Measure.dirac 1 s + Measure.dirac 1 s +
              Measure.dirac 0 s + Measure.dirac 0 s)
          = ((1 / 4 : ℝ≥0∞) + 1 / 4) * Measure.dirac 1 s +
              ((1 / 4 : ℝ≥0∞) + 1 / 4) * Measure.dirac 0 s := by ring
        _ = (1 / 2 : ℝ≥0∞) * Measure.dirac 1 s + (1 / 2 : ℝ≥0∞) * Measure.dirac 0 s := by
            rw [hhalf]
    rw [hmap, shannonEntropyReal_def, Fin.sum_univ_two]
    have hr0 : ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 2)).real {(0 : Fin 2)} = 1 / 2 := by
      simp [Measure.real]
    have hr1 : ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 2)).real {(1 : Fin 2)} = 1 / 2 := by
      simp [Measure.real]
    rw [hr0, hr1, Real.negMulLog_def]
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    change -(1 / 2 : ℝ) * Real.log (1 / 2 : ℝ) + -(1 / 2 : ℝ) * Real.log (1 / 2 : ℝ) = Real.log 2
    rw [hlog_half]
    ring
  rw [hsh0, hsh1]
  simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  ring

private lemma ce6_integral_map_eq
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : Fin 5 → α) (φ : α → ℝ) (hφ : StronglyMeasurable φ) :
    ∫ x, φ x ∂(ce6_μ1.map f) =
      (1 / 4 : ℝ) * (φ (f 1) + φ (f 2) + φ (f 3) + φ (f 4)) := by
  have hi : ∀ i : Fin 5, Integrable φ (Measure.dirac (f i)) :=
    fun i ↦ integrable_dirac' hφ (by simp)
  rw [ce6_μ1_map, integral_smul_measure,
    integral_add_measure (((hi 1).add_measure (hi 2)).add_measure (hi 3)) (hi 4),
    integral_add_measure ((hi 1).add_measure (hi 2)) (hi 3),
    integral_add_measure (hi 1) (hi 2),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  norm_num

private lemma ce6_setIntegral_map_eq
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : Fin 5 → α) (s : Set α) (hs : MeasurableSet s) (φ : α → ℝ)
    (hφ : StronglyMeasurable φ) :
    ∫ x in s, φ x ∂(ce6_μ1.map f) =
      (1 / 4 : ℝ) *
        (s.indicator φ (f 1) + s.indicator φ (f 2) +
          s.indicator φ (f 3) + s.indicator φ (f 4)) := by
  rw [← integral_indicator hs, ce6_integral_map_eq f _ (hφ.indicator hs)]

private lemma ce6_in_regret_eval :
    ∑ t : Fin 1, ∫ ω,
        (∑ a ∈ (![∅, ({0, 1} : Finset (Fin 2))] : Fin 2 → Finset (Fin 2)) (ce6_bandit.D₀ ω),
          postProb (ce6_bandit.postJoint t (ce6_bandit.history t ω)) a *
            postDelta (ce6_bandit.postJoint t (ce6_bandit.history t ω)) (stdBasisArm 2) a)
        ∂ce6Measure =
      1 / 200 := by
  let g : Fin 5 → EuclideanSpace ℝ (Fin 2) × Fin 2 × Fin 2 × ℝ :=
    fun ω ↦ (ce6_θ ω, ce6_opt ω, ce6_act 0 ω, ce6_rew 0 ω)
  have hg_post : ce6_bandit.postJoint 0 ce6_h1 = ce6_μ1.map g := by
    rw [ThompsonSamplingBandit.postJoint_def ce6_bandit,
      ThompsonSamplingBandit.history_def ce6_bandit]
    exact (ce6_ae_apply_of_ne_zero (ce6_condDistrib_ae g) ce6_h1 ce6_map_H0_h1_ne_zero).trans
      (Kernel.map_apply _ Measurable.of_discrete ce6_h1)
  have hdir_apply : ∀ (p : EuclideanSpace ℝ (Fin 2) × Fin 2 × Fin 2 × ℝ) (a : Fin 2),
      Measure.dirac p {q : EuclideanSpace ℝ (Fin 2) × Fin 2 × Fin 2 × ℝ | q.2.1 = a} =
        if p.2.1 = a then 1 else 0 := fun p a ↦ by
    rw [Measure.dirac_apply]
    simp only [Set.mem_ofPred_eq, Set.indicator_apply, Pi.one_apply]
  have hprob0 : postProb (ce6_μ1.map g) 0 = 1 / 2 := by
    rw [postProb_def, Measure.real_def, ce6_μ1_map]
    simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [hdir_apply (g 1) 0, hdir_apply (g 2) 0, hdir_apply (g 3) 0, hdir_apply (g 4) 0]
    have hg0 : (g 1).2.1 = 1 := rfl
    have hg1 : (g 2).2.1 = 1 := rfl
    have hg2 : (g 3).2.1 = 0 := rfl
    have hg3 : (g 4).2.1 = 0 := rfl
    rw [hg0, hg1, hg2, hg3]
    simp only [one_ne_zero, ↓reduceIte, zero_add, add_zero]
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  have hprob1 : postProb (ce6_μ1.map g) 1 = 1 / 2 := by
    rw [postProb_def, Measure.real_def, ce6_μ1_map]
    simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [hdir_apply (g 1) 1, hdir_apply (g 2) 1, hdir_apply (g 3) 1, hdir_apply (g 4) 1]
    have hg0 : (g 1).2.1 = 1 := rfl
    have hg1 : (g 2).2.1 = 1 := rfl
    have hg2 : (g 3).2.1 = 0 := rfl
    have hg3 : (g 4).2.1 = 0 := rfl
    rw [hg0, hg1, hg2, hg3]
    simp only [zero_ne_one, ↓reduceIte, add_zero]
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  have hφ_sm : ∀ a : Fin 2, StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × Fin 2 × Fin 2 × ℝ ↦
        actionMeanReward (stdBasisArm 2) p.1 a) := fun a ↦
    ((continuous_const.inner continuous_id).measurable.comp measurable_fst).stronglyMeasurable
  have hmean0 : postMean (ce6_μ1.map g) (stdBasisArm 2) 0 = 1 / 2 := by
    rw [postMean_def, ce6_integral_map_eq g _ (hφ_sm 0)]
    simp [g, ce6_θ, actionMeanReward_stdBasisArm, stdBasisArm_def]
    norm_num
  have hmean1 : postMean (ce6_μ1.map g) (stdBasisArm 2) 1 = 1 / 2 := by
    rw [postMean_def, ce6_integral_map_eq g _ (hφ_sm 1)]
    simp [g, ce6_θ, actionMeanReward_stdBasisArm, stdBasisArm_def]
    norm_num
  have hcond0 : postCondMean (ce6_μ1.map g) (stdBasisArm 2) 0 = 1 := by
    rw [postCondMean_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [hprob0]; norm_num) h),
      hprob0, ce6_setIntegral_map_eq g {p | p.2.1 = 0}
        ((measurable_fst.comp measurable_snd) (measurableSet_singleton 0)) _ (hφ_sm 0)]
    simp [g, ce6_θ, ce6_opt, actionMeanReward_stdBasisArm, stdBasisArm_def]
    norm_num
  have hcond1 : postCondMean (ce6_μ1.map g) (stdBasisArm 2) 1 = 1 := by
    rw [postCondMean_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [hprob1]; norm_num) h),
      hprob1, ce6_setIntegral_map_eq g {p | p.2.1 = 1}
        ((measurable_fst.comp measurable_snd) (measurableSet_singleton 1)) _ (hφ_sm 1)]
    simp [g, ce6_θ, ce6_opt, actionMeanReward_stdBasisArm, stdBasisArm_def]
    norm_num
  have hsum_h1 :
      ∑ a ∈ ({0, 1} : Finset (Fin 2)),
          postProb (ce6_bandit.postJoint 0 ce6_h1) a *
            postDelta (ce6_bandit.postJoint 0 ce6_h1) (stdBasisArm 2) a =
        1 / 2 := by
    rw [hg_post]
    simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
      Finset.sum_singleton, postDelta_def, hprob0, hprob1, hcond0, hcond1, hmean0, hmean1]
    norm_num
  have hhist : ∀ ω : Fin 5, ce6_bandit.history 0 ω = ce6_H0 ω := fun ω ↦ by
    rw [ThompsonSamplingBandit.history_def]
    rfl
  have hD0 : ce6_bandit.D₀ = ce6_D0 := rfl
  rw [Fin.sum_univ_one, hD0, integral_ce6Measure]
  have hd0 : ce6_D0 0 = 0 := rfl
  have hd1 : ce6_D0 1 = 1 := rfl
  have hd2 : ce6_D0 2 = 1 := rfl
  have hd3 : ce6_D0 3 = 1 := rfl
  have hd4 : ce6_D0 4 = 1 := rfl
  rw [hd0, hd1, hd2, hd3, hd4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_empty, mul_zero, zero_add]
  have hev : ∀ ω : Fin 5, ω ≠ 0 →
      (∑ a ∈ ({0, 1} : Finset (Fin 2)),
        postProb (ce6_bandit.postJoint 0 (ce6_bandit.history 0 ω)) a *
          postDelta (ce6_bandit.postJoint 0 (ce6_bandit.history 0 ω)) (stdBasisArm 2) a) =
        1 / 2 := fun ω hω ↦ by
    rw [hhist ω, ce6_H0_eval ω, ite_eq_right_iff.mpr (fun h ↦ absurd h hω)]
    exact hsum_h1
  rw [hev 1 (by decide), hev 2 (by decide), hev 3 (by decide), hev 4 (by decide)]
  norm_num

private lemma ce6_log_rhs_neg :
    Real.log (1 / 50 : ℝ) + (99 / 100 : ℝ) * Real.log (2 / (99 / 100 : ℝ)) + 99 / 100 < 0 := by
  have hlog2 := log_two_ge_seven_twelfths
  have hlog50 : 35 / 12 ≤ Real.log 50 := by
    have h32 : (5 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (5 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    have hle := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (5 : ℕ)) (by norm_num :
      (2 : ℝ) ^ (5 : ℕ) ≤ 50)
    linarith
  have hlog_inv50 : Real.log (1 / 50 : ℝ) ≤ -35 / 12 := by
    rw [one_div, Real.log_inv]
    linarith
  have hlog_ratio : Real.log (2 / (99 / 100 : ℝ)) ≤ 101 / 99 := by
    have h := Real.log_le_sub_one_of_pos (x := (2 / (99 / 100 : ℝ))) (by norm_num)
    linarith
  have hmul : (99 / 100 : ℝ) * Real.log (2 / (99 / 100 : ℝ)) ≤ 101 / 100 := by nlinarith
  linarith

private lemma ce6_card_integral_eval :
    ∫ ω, (((![∅, ({0, 1} : Finset (Fin 2))] : Fin 2 → Finset (Fin 2))
      (ce6_bandit.D₀ ω)).card : ℝ) ∂ce6Measure = 1 / 50 := by
  rw [integral_ce6Measure]
  simp [ce6_bandit, ce6_D0]
  norm_num

private lemma ce6_empty_U_spec (P : Measure (Fin 5)) (hP : P = ce6Measure) :
    let D₀ : Fin 5 → Fin 2 := ![0, 1, 1, 1, 1]
    let optimalArm : Fin 5 → Fin 2 := ![1, 1, 1, 0, 0]
    let U : Fin 2 → Finset (Fin 2) := ![∅, {0, 1}]
    let ε : ℝ := 99 / 100
    ∃ (_ : IsProbabilityMeasure P)
      (B : ThompsonSamplingBandit (Fin 5) (Fin 2) (Fin 2) 1 P (stdBasisArm 2)),
      B.D₀ = D₀ ∧
      B.optimalArm = optimalArm ∧
      (U 0).card = 0 ∧
      IsInformativeSet (fun ω ↦ U (B.D₀ ω)) B.optimalArm P ε ∧
      (∫ ω, ((U (B.D₀ ω)).card : ℝ) ∂P = 1 / 50) ∧
      Real.log (∫ ω, ((U (B.D₀ ω)).card : ℝ) ∂P) + ε * Real.log ((2 : ℝ) / ε) + ε < 0 ∧
      condEntropyGiven B.optimalArm B.D₀ P = (1 / 100 : ℝ) * Real.log 2 ∧
      Real.log (∫ ω, ((U (B.D₀ ω)).card : ℝ) ∂P) + ε * Real.log ((2 : ℝ) / ε) + ε <
        condEntropyGiven B.optimalArm B.D₀ P ∧
      (∑ t : Fin 1, ∫ ω, (∑ a ∈ U (B.D₀ ω),
        postProb (B.postJoint t (B.history t ω)) a *
          postDelta (B.postJoint t (B.history t ω)) (stdBasisArm 2) a) ∂P = 1 / 200) ∧
      Real.sqrt (2 * (B.totalVarProxy : ℝ) * (1 : ℝ) *
        (∫ ω, ((U (B.D₀ ω)).card : ℝ) ∂P) *
        (Real.log (∫ ω, ((U (B.D₀ ω)).card : ℝ) ∂P) +
          ε * Real.log ((2 : ℝ) / ε) + ε)) = 0 ∧
      Real.sqrt (2 * (B.totalVarProxy : ℝ) * (1 : ℝ) *
        (∫ ω, ((U (B.D₀ ω)).card : ℝ) ∂P) *
        (Real.log (∫ ω, ((U (B.D₀ ω)).card : ℝ) ∂P) +
          ε * Real.log ((2 : ℝ) / ε) + ε)) <
        ∑ t : Fin 1, ∫ ω, (∑ a ∈ U (B.D₀ ω),
          postProb (B.postJoint t (B.history t ω)) a *
            postDelta (B.postJoint t (B.history t ω)) (stdBasisArm 2) a) ∂P ∧
      Real.sqrt ((1 : ℝ) * (∫ ω, ((U (B.D₀ ω)).card : ℝ) ∂P) *
        (Real.log (∫ ω, ((U (B.D₀ ω)).card : ℝ) ∂P) +
          ε * Real.log ((2 : ℝ) / ε))) <
        ∑ t : Fin 1, ∫ ω, (∑ a ∈ U (B.D₀ ω),
          postProb (B.postJoint t (B.history t ω)) a *
            postDelta (B.postJoint t (B.history t ω)) (stdBasisArm 2) a) ∂P := by
  subst hP
  dsimp only
  have hce : condEntropyGiven ce6_bandit.optimalArm ce6_bandit.D₀ ce6Measure =
      (1 / 100 : ℝ) * Real.log 2 := ce6_condEntropyGiven_eval
  refine ⟨inferInstance, ce6_bandit, rfl, rfl, by decide, ?_, ?_, ?_, hce, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have hset : {ω : Fin 5 | ce6_bandit.optimalArm ω ∈
        (![∅, ({0, 1} : Finset (Fin 2))] : Fin 2 → Finset (Fin 2)) (ce6_bandit.D₀ ω)} =
        {1, 2, 3, 4} := by
      ext ω
      fin_cases ω <;> simp [ce6_bandit, ce6_D0, ce6_opt]
    rw [hset]
    change ce6Measure.real {1, 2, 3, 4} ≥ 1 - 99 / 100
    rw [Measure.real_def, ce6Measure_eq, ce6_μ0, ce6_μ1]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
    norm_num [ENNReal.toReal_mul]
  · exact ce6_card_integral_eval
  · rw [ce6_card_integral_eval]
    exact ce6_log_rhs_neg
  · rw [ce6_card_integral_eval, hce]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith [ce6_log_rhs_neg, hlog2]
  · exact ce6_in_regret_eval
  · rw [ce6_card_integral_eval]
    refine Real.sqrt_eq_zero_of_nonpos ?_
    have hnonneg : 0 ≤ 2 * (ce6_bandit.totalVarProxy : ℝ) * 1 * (1 / 50 : ℝ) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hnonneg ce6_log_rhs_neg.le
  · rw [ce6_card_integral_eval, ce6_in_regret_eval]
    have hzero : Real.sqrt (2 * (ce6_bandit.totalVarProxy : ℝ) * 1 * (1 / 50 : ℝ) *
        (Real.log (1 / 50 : ℝ) + (99 / 100 : ℝ) * Real.log (2 / (99 / 100 : ℝ)) +
          99 / 100)) = 0 := by
      refine Real.sqrt_eq_zero_of_nonpos ?_
      have hnonneg : 0 ≤ 2 * (ce6_bandit.totalVarProxy : ℝ) * 1 * (1 / 50 : ℝ) := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hnonneg ce6_log_rhs_neg.le
    rw [hzero]
    norm_num
  · rw [ce6_card_integral_eval, ce6_in_regret_eval]
    have hneg : Real.log (1 / 50 : ℝ) + (99 / 100 : ℝ) * Real.log (2 / (99 / 100 : ℝ)) ≤ 0 := by
      linarith [ce6_log_rhs_neg]
    have hzero : Real.sqrt ((1 : ℝ) * (1 / 50 : ℝ) *
        (Real.log (1 / 50 : ℝ) + (99 / 100 : ℝ) * Real.log (2 / (99 / 100 : ℝ)))) = 0 := by
      refine Real.sqrt_eq_zero_of_nonpos ?_
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hneg
    rw [hzero]
    norm_num

/-- Counterexample 6 (`theory.tex`, Definition 4.1 `def:informative_set` lines 40–45, Lemma 4.2
`lemma:decomp1` lines 58–66; `appendix.tex`, Eq. `eqn:entropy2` line 45): Definition 4.1 does not
require $\mathcal{U}(D_0) \ne \emptyset$. On a concrete $K = 2, d = 2, T = 1$
`ThompsonSamplingBandit` instance with $\varepsilon = 99/100$, $\mathcal{U}(0) = \emptyset$
(probability $99/100$), and $\mathcal{U}(1) = \{0, 1\}$ (probability $1/100$), $\mathcal{U}$ is
$(1 - \varepsilon)$-informative with $\mathbb{E}[|\mathcal{U}|] = 1/50$, so
$\log \mathbb{E}[|\mathcal{U}|] + \varepsilon \log(2/\varepsilon) + \varepsilon < 0$ and the
square-root bound collapses to $0$, whereas both $H(A^* \mid D_0) = \frac{1}{100}\log 2$ and the
in-$\mathcal{U}$ Bayesian regret equal to $1/200$ are strictly positive. -/
theorem lemma4_2_empty_U_counterexample :
    let P : Measure (Fin 5) :=
      (99 / 100 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 400 : ℝ≥0∞) • (Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3 + Measure.dirac 4)
    let D₀ : Fin 5 → Fin 2 := ![0, 1, 1, 1, 1]
    let optimalArm : Fin 5 → Fin 2 := ![1, 1, 1, 0, 0]
    let U : Fin 2 → Finset (Fin 2) := ![∅, {0, 1}]
    let ε : ℝ := 99 / 100
    ∃ (_ : IsProbabilityMeasure P)
      (B : ThompsonSamplingBandit (Fin 5) (Fin 2) (Fin 2) 1 P (stdBasisArm 2)),
      B.D₀ = D₀ ∧
      B.optimalArm = optimalArm ∧
      (U 0).card = 0 ∧
      IsInformativeSet (fun ω ↦ U (B.D₀ ω)) B.optimalArm P ε ∧
      (∫ ω, ((U (B.D₀ ω)).card : ℝ) ∂P = 1 / 50) ∧
      Real.log (∫ ω, ((U (B.D₀ ω)).card : ℝ) ∂P) + ε * Real.log ((2 : ℝ) / ε) + ε < 0 ∧
      condEntropyGiven B.optimalArm B.D₀ P = (1 / 100 : ℝ) * Real.log 2 ∧
      Real.log (∫ ω, ((U (B.D₀ ω)).card : ℝ) ∂P) + ε * Real.log ((2 : ℝ) / ε) + ε <
        condEntropyGiven B.optimalArm B.D₀ P ∧
      (∑ t : Fin 1, ∫ ω, (∑ a ∈ U (B.D₀ ω),
        postProb (B.postJoint t (B.history t ω)) a *
          postDelta (B.postJoint t (B.history t ω)) (stdBasisArm 2) a) ∂P = 1 / 200) ∧
      Real.sqrt (2 * (B.totalVarProxy : ℝ) * (1 : ℝ) *
        (∫ ω, ((U (B.D₀ ω)).card : ℝ) ∂P) *
        (Real.log (∫ ω, ((U (B.D₀ ω)).card : ℝ) ∂P) +
          ε * Real.log ((2 : ℝ) / ε) + ε)) = 0 ∧
      Real.sqrt (2 * (B.totalVarProxy : ℝ) * (1 : ℝ) *
        (∫ ω, ((U (B.D₀ ω)).card : ℝ) ∂P) *
        (Real.log (∫ ω, ((U (B.D₀ ω)).card : ℝ) ∂P) +
          ε * Real.log ((2 : ℝ) / ε) + ε)) <
        ∑ t : Fin 1, ∫ ω, (∑ a ∈ U (B.D₀ ω),
          postProb (B.postJoint t (B.history t ω)) a *
            postDelta (B.postJoint t (B.history t ω)) (stdBasisArm 2) a) ∂P ∧
      Real.sqrt ((1 : ℝ) * (∫ ω, ((U (B.D₀ ω)).card : ℝ) ∂P) *
        (Real.log (∫ ω, ((U (B.D₀ ω)).card : ℝ) ∂P) +
          ε * Real.log ((2 : ℝ) / ε))) <
        ∑ t : Fin 1, ∫ ω, (∑ a ∈ U (B.D₀ ω),
          postProb (B.postJoint t (B.history t ω)) a *
            postDelta (B.postJoint t (B.history t ω)) (stdBasisArm 2) a) ∂P :=
  ce6_empty_U_spec _ rfl

end Lemma4_2EmptyUCounterexample

end Papers.arxiv_2302_03319
