module

/- Source paper attribution (adapted work):
   Francisco Nunes Ferreira Quialheiro Simoes, Mehdi Dastani, and Thijs van Ommen,
   "Causal Entropy and Information Gain for Measuring Causal Control",
   arXiv:2309.07703 (v1, 2023), https://arxiv.org/abs/2309.07703
   Copyright © 2023 Francisco Nunes Ferreira Quialheiro Simoes, Mehdi Dastani, and
   Thijs van Ommen.
   Source licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties (see Section 5 of CC BY 4.0).
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from
   the source preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2309_07703.CausalEntropy

/-!
# Running Example: Comparing Observational Mutual Information and Causal Information Gain

Formalization of Section 3 (Example 1, Figure 1, Table 1), Section 5.1 (Table 2), and Appendix A of
Francisco Nunes Ferreira Quialheiro Simoes, Mehdi Dastani, and Thijs van Ommen,
*Causal Entropy and Information Gain for Measuring Causal Control* (`arXiv:2309.07703v2`).

## Main declarations

- **Running example SCM (Section 3, Example 1, Figure 1)**:
  - `Papers.arxiv_2309_07703.RunningExampleVar`: endogenous variable indices $\{W, X_1, X_2, Y\}$.
  - `Papers.arxiv_2309_07703.RunningExampleRange`: endogenous value ranges
    ($W, X_2 \in \mathrm{Fin}\ 2$ and $X_1, Y \in \mathrm{Fin}\ 3$).
  - `Papers.arxiv_2309_07703.runningExampleGraph`,
    `Papers.arxiv_2309_07703.isAcyclic_runningExampleGraph`: directed acyclic causal graph with
    edges $W \to X_1$, $W \to Y$, and $X_2 \to Y$.
  - `Papers.arxiv_2309_07703.runningExampleQ`, `Papers.arxiv_2309_07703.runningExampleSCM`: the
    ice-cream shop structural causal model with noise parameter $q = 1 / 2^6 = 1 / 64$.
- **Observational distributions, entropies, and mutual information (Table 1, Appendix A)**:
  - `Papers.arxiv_2309_07703.entailedMarginal_runningExampleSCM_W`,
    `Papers.arxiv_2309_07703.entailedMarginal_runningExampleSCM_X2`,
    `Papers.arxiv_2309_07703.entailedMarginal_runningExampleSCM_Y_zero`,
    `Papers.arxiv_2309_07703.entailedMarginal_runningExampleSCM_Y_one`,
    `Papers.arxiv_2309_07703.entailedMarginal_runningExampleSCM_Y_two`,
    `Papers.arxiv_2309_07703.entailedMarginal_runningExampleSCM_X1_zero`,
    `Papers.arxiv_2309_07703.entailedMarginal_runningExampleSCM_X1_one`,
    `Papers.arxiv_2309_07703.entailedMarginal_runningExampleSCM_X1_two`: exact observational
    marginals of $W, X_2, Y, X_1$.
  - `Papers.arxiv_2309_07703.varEntropy_runningExampleSCM_W`,
    `Papers.arxiv_2309_07703.varEntropy_runningExampleSCM_Y`,
    `Papers.arxiv_2309_07703.varCondEntropy_runningExampleSCM_Y_W`,
    `Papers.arxiv_2309_07703.varCondEntropyPointwise_runningExampleSCM_Y_X1_one`,
    `Papers.arxiv_2309_07703.varCondEntropy_runningExampleSCM_Y_X1_eq_weighted_sum`,
    `Papers.arxiv_2309_07703.varCondEntropy_runningExampleSCM_Y_X1`,
    `Papers.arxiv_2309_07703.varCondEntropy_runningExampleSCM_Y_X2`: exact closed-form expressions
    for $H(W)$, $H(Y)$, $H(Y \mid W)$, $H(Y \mid X_1 = 1)$, $H(Y \mid X_1)$, and $H(Y \mid X_2)$.
  - `Papers.arxiv_2309_07703.varMutualInfo_runningExampleSCM_Y_W`,
    `Papers.arxiv_2309_07703.varMutualInfo_runningExampleSCM_Y_X2`,
    `Papers.arxiv_2309_07703.varMutualInfo_runningExampleSCM_Y_X1_lt_Y_W`,
    `Papers.arxiv_2309_07703.varMutualInfo_runningExampleSCM_Y_X2_lt_Y_X1`: exact mutual
    information formulas and strict observational ranking $I(Y; X_2) < I(Y; X_1) < I(Y; W)$.
- **Interventional distributions, causal entropy, and causal information gain
  (Section 5.1, Table 2, Appendix A)**:
  - `Papers.arxiv_2309_07703.not_hasTotalCausalEffect_runningExampleSCM_X1_Y`,
    `Papers.arxiv_2309_07703.hasTotalCausalEffect_runningExampleSCM_X2_Y`,
    `Papers.arxiv_2309_07703.hasTotalCausalEffect_runningExampleSCM_W_Y`,
    `Papers.arxiv_2309_07703.hasTotalCausalEffect_runningExampleSCM_W_X1`: total causal effect
    relations in `runningExampleSCM`.
  - `Papers.arxiv_2309_07703.postInterventionEntropy_runningExampleSCM_Y_X1`,
    `Papers.arxiv_2309_07703.postInterventionEntropy_runningExampleSCM_Y_X2`,
    `Papers.arxiv_2309_07703.causalEntropy_runningExampleSCM_Y_X1`,
    `Papers.arxiv_2309_07703.causalEntropy_runningExampleSCM_Y_X2`: protocol-independent
    interventional and causal entropies
    $H_c(Y \mid \mathrm{do}(X_1 \sim X_1')) = H(Y) = 2 - \frac{3}{8}\log_2 3$ and
    $H_c(Y \mid \mathrm{do}(X_2 \sim X_2')) = 1$.
  - `Papers.arxiv_2309_07703.causalInfoGain_runningExampleSCM_Y_X1`,
    `Papers.arxiv_2309_07703.causalInfoGain_runningExampleSCM_Y_X2`,
    `Papers.arxiv_2309_07703.causalInfoGain_runningExampleSCM_Y_X2_pos`,
    `Papers.arxiv_2309_07703.causalInfoGain_runningExampleSCM_Y_X1_lt_Y_X2`,
    `Papers.arxiv_2309_07703.runningExampleSCM_mutualInfo_vs_causalInfoGain`: protocol-independent
    causal information gains $I_c(Y \mid \mathrm{do}(X_1 \sim X_1')) = 0$ and
    $I_c(Y \mid \mathrm{do}(X_2 \sim X_2')) = 1 - \frac{3}{8}\log_2 3 > 0$, proving the strict
    ranking reversal between observational mutual information ($I(Y; X_2) < I(Y; X_1)$) and causal
    information gain
    ($I_c(Y \mid \mathrm{do}(X_1 \sim X_1')) < I_c(Y \mid \mathrm{do}(X_2 \sim X_2'))$).

## Source correspondence

- Section 3, Example 1, Figure 1 (`ecai23_article.tex:262-315`):
  `Papers.arxiv_2309_07703.RunningExampleVar`,
  `Papers.arxiv_2309_07703.RunningExampleRange`,
  `Papers.arxiv_2309_07703.runningExampleGraph`,
  `Papers.arxiv_2309_07703.isAcyclic_runningExampleGraph`,
  `Papers.arxiv_2309_07703.runningExampleQ`,
  `Papers.arxiv_2309_07703.runningExampleSCM`
- Table 1 (`ecai23_article.tex:321-337`):
  `Papers.arxiv_2309_07703.varEntropy_runningExampleSCM_Y`,
  `Papers.arxiv_2309_07703.varCondEntropy_runningExampleSCM_Y_X1`,
  `Papers.arxiv_2309_07703.varCondEntropy_runningExampleSCM_Y_X2`,
  `Papers.arxiv_2309_07703.varMutualInfo_runningExampleSCM_Y_W`,
  `Papers.arxiv_2309_07703.varMutualInfo_runningExampleSCM_Y_X2`,
  `Papers.arxiv_2309_07703.varMutualInfo_runningExampleSCM_Y_X1`,
  `Papers.arxiv_2309_07703.varMutualInfo_runningExampleSCM_Y_X1_lt_Y_W`,
  `Papers.arxiv_2309_07703.varMutualInfo_runningExampleSCM_Y_X2_lt_Y_X1`
- Section 5.1, Table 2 (`ecai23_article.tex:450-478`):
  `Papers.arxiv_2309_07703.not_hasTotalCausalEffect_runningExampleSCM_X1_Y`,
  `Papers.arxiv_2309_07703.hasTotalCausalEffect_runningExampleSCM_X2_Y`,
  `Papers.arxiv_2309_07703.postInterventionEntropy_runningExampleSCM_Y_X1`,
  `Papers.arxiv_2309_07703.postInterventionEntropy_runningExampleSCM_Y_X2`,
  `Papers.arxiv_2309_07703.causalEntropy_runningExampleSCM_Y_X1`,
  `Papers.arxiv_2309_07703.causalEntropy_runningExampleSCM_Y_X2`,
  `Papers.arxiv_2309_07703.causalInfoGain_runningExampleSCM_Y_X1`,
  `Papers.arxiv_2309_07703.causalInfoGain_runningExampleSCM_Y_X2`,
  `Papers.arxiv_2309_07703.causalInfoGain_runningExampleSCM_Y_X2_pos`,
  `Papers.arxiv_2309_07703.causalInfoGain_runningExampleSCM_Y_X1_lt_Y_X2`,
  `Papers.arxiv_2309_07703.runningExampleSCM_mutualInfo_vs_causalInfoGain`
- Appendix A (`ecai23_article.tex:539-582`):
  `Papers.arxiv_2309_07703.entailedMarginal_runningExampleSCM_Y_zero`,
  `Papers.arxiv_2309_07703.entailedMarginal_runningExampleSCM_Y_one`,
  `Papers.arxiv_2309_07703.entailedMarginal_runningExampleSCM_Y_two`,
  `Papers.arxiv_2309_07703.entailedMarginal_runningExampleSCM_X1_zero`,
  `Papers.arxiv_2309_07703.entailedMarginal_runningExampleSCM_X1_one`,
  `Papers.arxiv_2309_07703.entailedMarginal_runningExampleSCM_X1_two`,
  `Papers.arxiv_2309_07703.varCondEntropyPointwise_runningExampleSCM_Y_W_zero`,
  `Papers.arxiv_2309_07703.varCondEntropyPointwise_runningExampleSCM_Y_W_one`,
  `Papers.arxiv_2309_07703.varCondEntropy_runningExampleSCM_Y_W`,
  `Papers.arxiv_2309_07703.varCondEntropyPointwise_runningExampleSCM_Y_X1_zero`,
  `Papers.arxiv_2309_07703.varCondEntropyPointwise_runningExampleSCM_Y_X1_two`,
  `Papers.arxiv_2309_07703.condProb_runningExampleSCM_Y_zero_given_X1_one`,
  `Papers.arxiv_2309_07703.condProb_runningExampleSCM_Y_one_given_X1_one`,
  `Papers.arxiv_2309_07703.condProb_runningExampleSCM_Y_two_given_X1_one`,
  `Papers.arxiv_2309_07703.varCondEntropyPointwise_runningExampleSCM_Y_X1_one`,
  `Papers.arxiv_2309_07703.varCondEntropy_runningExampleSCM_Y_X1_eq_weighted_sum`,
  `Papers.arxiv_2309_07703.varCondEntropyPointwise_runningExampleSCM_Y_X2_zero`,
  `Papers.arxiv_2309_07703.varCondEntropyPointwise_runningExampleSCM_Y_X2_one`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Function Relation

namespace Papers.«arxiv_2309_07703»

/-! ### Section 3: Endogenous Variables, Ranges, Causal Graph, and SCM -/

/-- Endogenous variable indices $\{W, X_1, X_2, Y\}$ of the ice-cream shop running example SCM. -/
inductive RunningExampleVar : Type
  /-- Binary temperature confounder $W \in \{0, 1\}$ (cold $= 0$, warm $= 1$). -/
  | W : RunningExampleVar
  /-- Ternary shorts-wearing indicator $X_1 \in \{0, 1, 2\}$ (few $= 0$, some $= 1$, many $= 2$). -/
  | X1 : RunningExampleVar
  /-- Binary advertising indicator $X_2 \in \{0, 1\}$. -/
  | X2 : RunningExampleVar
  /-- Ternary ice-cream sales volume outcome $Y \in \{0, 1, 2\}$ (low $= 0$, medium $= 1$,
  high $= 2$). -/
  | Y : RunningExampleVar
  deriving DecidableEq

/-- Finite enumeration of the four endogenous variables $\{W, X_1, X_2, Y\}$. -/
instance instFintypeRunningExampleVar : Fintype RunningExampleVar where
  elems := {.W, .X1, .X2, .Y}
  complete v := by cases v <;> simp

/-- Topological index `RunningExampleVar ≃ Fin 4` mapping `W ↦ 0`, `X2 ↦ 1`, `X1 ↦ 2`, `Y ↦ 3`. -/
@[expose] def runningExampleVarEquivFin4 : RunningExampleVar ≃ Fin 4 where
  toFun
    | .W => 0
    | .X2 => 1
    | .X1 => 2
    | .Y => 3
  invFun
    | ⟨0, _⟩ => .W
    | ⟨1, _⟩ => .X2
    | ⟨2, _⟩ => .X1
    | ⟨3, _⟩ => .Y
  left_inv v := by cases v <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Definitional unfolding of `runningExampleVarEquivFin4`. -/
lemma runningExampleVarEquivFin4_def :
    runningExampleVarEquivFin4 =
      { toFun := fun | .W => 0 | .X2 => 1 | .X1 => 2 | .Y => 3
        invFun := fun | ⟨0, _⟩ => .W | ⟨1, _⟩ => .X2 | ⟨2, _⟩ => .X1 | ⟨3, _⟩ => .Y
        left_inv := fun v ↦ by cases v <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl } := rfl

/-- Value ranges $R_{X_i}$ of the endogenous variables in the running example SCM:
$W, X_2 \in \mathrm{Fin}\ 2$ and $X_1, Y \in \mathrm{Fin}\ 3$. -/
abbrev RunningExampleRange : RunningExampleVar → Type
  | .W => Fin 2
  | .X1 => Fin 3
  | .X2 => Fin 2
  | .Y => Fin 3

/-- Every endogenous variable in `RunningExampleVar` has a finite value range. -/
instance instFintypeRunningExampleRange (v : RunningExampleVar) :
    Fintype (RunningExampleRange v) := by
  cases v <;> infer_instance

/-- Every endogenous variable in `RunningExampleVar` has decidable equality on its value range. -/
instance instDecidableEqRunningExampleRange (v : RunningExampleVar) :
    DecidableEq (RunningExampleRange v) := by
  cases v <;> infer_instance

/-- Every endogenous variable in `RunningExampleVar` has a nonempty value range. -/
instance instNonemptyRunningExampleRange (v : RunningExampleVar) :
    Nonempty (RunningExampleRange v) := by
  cases v <;> infer_instance

/-- Causal graph $G^{\mathcal{C}}$ of the running example SCM on $\{W, X_1, X_2, Y\}$ with directed
edges $W \to X_1$, $W \to Y$, and $X_2 \to Y$. -/
@[expose] def runningExampleGraph : Digraph RunningExampleVar where
  Adj u v :=
    match u, v with
    | .W, .X1 => True
    | .W, .Y => True
    | .X2, .Y => True
    | _, _ => False

/-- Definitional unfolding of `runningExampleGraph`. -/
lemma runningExampleGraph_def :
    runningExampleGraph =
      { Adj := fun u v ↦
          match u, v with
          | .W, .X1 => True
          | .W, .Y => True
          | .X2, .Y => True
          | _, _ => False } := rfl

/-- The causal graph `runningExampleGraph` is acyclic (a DAG). -/
theorem isAcyclic_runningExampleGraph : runningExampleGraph.IsAcyclic := by
  refine isAcyclic_of_rank (f := fun v ↦ (runningExampleVarEquivFin4 v).val) ?_
  intro u v huv
  cases u <;> cases v <;> simp [runningExampleGraph, runningExampleVarEquivFin4] at huv ⊢

/-- Noise parameter $q = 1 / 64 = 1 / 2^6$ for $N_{X_1} \sim \mathrm{Bern}(1 / 2^6)$ in the running
example SCM. -/
@[expose] def runningExampleQ : ℝ := 1 / 64

/-- Definitional unfolding of `runningExampleQ`. -/
lemma runningExampleQ_def : runningExampleQ = 1 / 64 := rfl

/-- The noise parameter `runningExampleQ` equals $1 / 2^6$. -/
theorem runningExampleQ_eq_one_div_two_pow_six : runningExampleQ = 1 / 2 ^ 6 := by
  rw [runningExampleQ_def]
  norm_num

/-- The noise parameter `runningExampleQ` is nonnegative. -/
theorem runningExampleQ_nonneg : 0 ≤ runningExampleQ := by
  rw [runningExampleQ_def]
  norm_num

/-- The noise parameter `runningExampleQ` is at most $1$. -/
theorem runningExampleQ_le_one : runningExampleQ ≤ 1 := by
  rw [runningExampleQ_def]
  norm_num

/-- The ice-cream shop Structural Causal Model over $\{W, X_1, X_2, Y\}$ with structural
assignments:
- $W := N_W$ with $N_W \sim \mathrm{Bern}(1 / 2)$,
- $X_2 := N_{X_2}$ with $N_{X_2} \sim \mathrm{Bern}(1 / 4)$,
- $X_1 := W + N_{X_1}$ with $N_{X_1} \sim \mathrm{Bern}(1 / 2^6)$,
- $Y := X_2 + W$ with $N_Y \sim \delta_0$. -/
@[expose] def runningExampleSCM : StructuralCausalModel RunningExampleVar RunningExampleRange where
  NoiseRange _ := Fin 2
  graph := runningExampleGraph
  isAcyclic := isAcyclic_runningExampleGraph
  assign v parents noise :=
    match v with
    | .W => noise
    | .X2 => noise
    | .X1 =>
        let w : Fin 2 := parents ⟨.W, Digraph.mem_inNeighborSet_iff.mpr trivial⟩
        ⟨w.val + noise.val, by omega⟩
    | .Y =>
        let w : Fin 2 := parents ⟨.W, Digraph.mem_inNeighborSet_iff.mpr trivial⟩
        let x2 : Fin 2 := parents ⟨.X2, Digraph.mem_inNeighborSet_iff.mpr trivial⟩
        ⟨x2.val + w.val, by omega⟩
  noiseDist
    | .W => bernoulliFin2 (1 / 2) (by norm_num) (by norm_num)
    | .X1 => bernoulliFin2 runningExampleQ runningExampleQ_nonneg runningExampleQ_le_one
    | .X2 => bernoulliFin2 (1 / 4) (by norm_num) (by norm_num)
    | .Y => PMF.pure 0

/-- Definitional unfolding of `runningExampleSCM`. -/
lemma runningExampleSCM_def :
    runningExampleSCM =
      { NoiseRange := fun _ ↦ Fin 2
        graph := runningExampleGraph
        isAcyclic := isAcyclic_runningExampleGraph
        assign := fun v parents noise ↦
          match v with
          | .W => noise
          | .X2 => noise
          | .X1 =>
              let w : Fin 2 := parents ⟨.W, Digraph.mem_inNeighborSet_iff.mpr trivial⟩
              ⟨w.val + noise.val, by omega⟩
          | .Y =>
              let w : Fin 2 := parents ⟨.W, Digraph.mem_inNeighborSet_iff.mpr trivial⟩
              let x2 : Fin 2 := parents ⟨.X2, Digraph.mem_inNeighborSet_iff.mpr trivial⟩
              ⟨x2.val + w.val, by omega⟩
        noiseDist := fun
          | .W => bernoulliFin2 (1 / 2) (by norm_num) (by norm_num)
          | .X1 => bernoulliFin2 runningExampleQ runningExampleQ_nonneg runningExampleQ_le_one
          | .X2 => bernoulliFin2 (1 / 4) (by norm_num) (by norm_num)
          | .Y => PMF.pure 0 } := rfl

/-! ### Noise Evaluations and Observational Marginals & Pair Distributions -/

/-- Evaluation of $W$ on noise realization $n$ in `runningExampleSCM`: $W = N_W$. -/
@[simp, grind =] theorem evalNoise_runningExampleSCM_W
    (n : ∀ v, runningExampleSCM.NoiseRange v) :
    runningExampleSCM.evalNoise n .W = n .W := by
  rw [runningExampleSCM.evalNoise_apply n .W]
  rfl

/-- Evaluation of $X_2$ on noise realization $n$ in `runningExampleSCM`: $X_2 = N_{X_2}$. -/
@[simp, grind =] theorem evalNoise_runningExampleSCM_X2
    (n : ∀ v, runningExampleSCM.NoiseRange v) :
    runningExampleSCM.evalNoise n .X2 = n .X2 := by
  rw [runningExampleSCM.evalNoise_apply n .X2]
  rfl

/-- Evaluation of $X_1$ on noise realization $n$ in `runningExampleSCM`: $X_1 = N_W + N_{X_1}$. -/
@[simp, grind =] theorem evalNoise_runningExampleSCM_X1
    (n : ∀ v, runningExampleSCM.NoiseRange v) :
    runningExampleSCM.evalNoise n .X1 = ⟨(n .W).val + (n .X1).val, by omega⟩ := by
  rw [runningExampleSCM.evalNoise_apply n .X1]
  apply Fin.ext
  change (runningExampleSCM.evalNoise n .W).val + (n .X1).val = (n .W).val + (n .X1).val
  rw [evalNoise_runningExampleSCM_W]

/-- Evaluation of $Y$ on noise realization $n$ in `runningExampleSCM`: $Y = N_{X_2} + N_W$. -/
@[simp, grind =] theorem evalNoise_runningExampleSCM_Y
    (n : ∀ v, runningExampleSCM.NoiseRange v) :
    runningExampleSCM.evalNoise n .Y = ⟨(n .X2).val + (n .W).val, by omega⟩ := by
  rw [runningExampleSCM.evalNoise_apply n .Y]
  apply Fin.ext
  change (runningExampleSCM.evalNoise n .X2).val + (runningExampleSCM.evalNoise n .W).val =
    (n .X2).val + (n .W).val
  rw [evalNoise_runningExampleSCM_X2, evalNoise_runningExampleSCM_W]

/-- In `runningExampleSCM`, the observational marginal distribution of $W$ is
$\mathrm{Bern}(1 / 2)$. -/
theorem entailedMarginal_runningExampleSCM_W :
    runningExampleSCM.entailedMarginal .W =
      bernoulliFin2 (1 / 2) (by norm_num) (by norm_num) := by
  rw [StructuralCausalModel.entailedMarginal_eq_map_jointNoiseDist]
  have hfun : (fun n : ∀ v, runningExampleSCM.NoiseRange v ↦
        runningExampleSCM.evalNoise n .W) =
      (fun n : ∀ v, runningExampleSCM.NoiseRange v ↦ n .W) := by
    funext n
    exact evalNoise_runningExampleSCM_W n
  have hmap : runningExampleSCM.jointNoiseDist.map
        (fun n ↦ runningExampleSCM.evalNoise n .W) =
      runningExampleSCM.jointNoiseDist.map (fun n ↦ n .W) :=
    congrArg (PMF.map · runningExampleSCM.jointNoiseDist) hfun
  exact hmap.trans (runningExampleSCM.map_coord_jointNoiseDist .W)

/-- For each $w \in \{0, 1\}$, $p_W(w) = 1 / 2$ in `runningExampleSCM`. -/
theorem toReal_entailedMarginal_runningExampleSCM_W (w : RunningExampleRange .W) :
    (runningExampleSCM.entailedMarginal .W w).toReal = 1 / 2 := by
  rw [entailedMarginal_runningExampleSCM_W]
  fin_cases w <;> norm_num

/-- In `runningExampleSCM`, the observational marginal distribution of $X_2$ is
$\mathrm{Bern}(1 / 4)$. -/
theorem entailedMarginal_runningExampleSCM_X2 :
    runningExampleSCM.entailedMarginal .X2 =
      bernoulliFin2 (1 / 4) (by norm_num) (by norm_num) := by
  rw [StructuralCausalModel.entailedMarginal_eq_map_jointNoiseDist]
  have hfun : (fun n : ∀ v, runningExampleSCM.NoiseRange v ↦
        runningExampleSCM.evalNoise n .X2) =
      (fun n : ∀ v, runningExampleSCM.NoiseRange v ↦ n .X2) := by
    funext n
    exact evalNoise_runningExampleSCM_X2 n
  have hmap : runningExampleSCM.jointNoiseDist.map
        (fun n ↦ runningExampleSCM.evalNoise n .X2) =
      runningExampleSCM.jointNoiseDist.map (fun n ↦ n .X2) :=
    congrArg (PMF.map · runningExampleSCM.jointNoiseDist) hfun
  exact hmap.trans (runningExampleSCM.map_coord_jointNoiseDist .X2)

/-- In `runningExampleSCM`, $p_{X_2}(0) = 3 / 4$. -/
theorem toReal_entailedMarginal_runningExampleSCM_X2_zero :
    (runningExampleSCM.entailedMarginal .X2 0).toReal = 3 / 4 := by
  rw [entailedMarginal_runningExampleSCM_X2]
  norm_num

/-- In `runningExampleSCM`, $p_{X_2}(1) = 1 / 4$. -/
theorem toReal_entailedMarginal_runningExampleSCM_X2_one :
    (runningExampleSCM.entailedMarginal .X2 1).toReal = 1 / 4 := by
  rw [entailedMarginal_runningExampleSCM_X2]
  norm_num

/-- Equivalence between noise realizations `∀ v, runningExampleSCM.NoiseRange v` and
`Fin 2 × Fin 2 × Fin 2 × Fin 2`. -/
private def runningExampleNoiseEquiv :
    (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (∀ v, runningExampleSCM.NoiseRange v) where
  toFun
    | ⟨nw, nx1, nx2, ny⟩, .W => nw
    | ⟨nw, nx1, nx2, ny⟩, .X1 => nx1
    | ⟨nw, nx1, nx2, ny⟩, .X2 => nx2
    | ⟨nw, nx1, nx2, ny⟩, .Y => ny
  invFun n := (n .W, n .X1, n .X2, n .Y)
  left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
  right_inv n := by
    funext v
    cases v <;> rfl

private lemma prod_runningExampleVar {M : Type*} [CommMonoid M] (g : RunningExampleVar → M) :
    ∏ v : RunningExampleVar, g v = g .W * g .X1 * g .X2 * g .Y := by
  have huniv : (Finset.univ : Finset RunningExampleVar) = {.W, .X1, .X2, .Y} := rfl
  rw [huniv]
  simp [mul_assoc]

private lemma toReal_jointNoiseDist_runningExampleSCM
    (n : ∀ v, runningExampleSCM.NoiseRange v) :
    (runningExampleSCM.jointNoiseDist n).toReal =
      (bernoulliFin2 (1 / 2) (by norm_num) (by norm_num) (n .W)).toReal *
        (bernoulliFin2 runningExampleQ runningExampleQ_nonneg
          runningExampleQ_le_one (n .X1)).toReal *
        (bernoulliFin2 (1 / 4) (by norm_num) (by norm_num) (n .X2)).toReal *
        ((PMF.pure (0 : Fin 2)) (n .Y)).toReal := by
  rw [StructuralCausalModel.jointNoiseDist_apply, prod_runningExampleVar,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  rfl

private lemma toReal_map_jointNoiseDist_runningExampleSCM {α : Type*} [DecidableEq α]
    (f : (∀ v, runningExampleSCM.NoiseRange v) → α) (a : α) :
    (runningExampleSCM.jointNoiseDist.map f a).toReal =
      ∑ nw : Fin 2, ∑ nx1 : Fin 2, ∑ nx2 : Fin 2,
        if a = f (runningExampleNoiseEquiv (nw, nx1, nx2, 0)) then
          (bernoulliFin2 (1 / 2) (by norm_num) (by norm_num) nw).toReal *
            (bernoulliFin2 runningExampleQ runningExampleQ_nonneg
              runningExampleQ_le_one nx1).toReal *
            (bernoulliFin2 (1 / 4) (by norm_num) (by norm_num) nx2).toReal
        else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun n _ ↦ by
      split_ifs
      · exact runningExampleSCM.jointNoiseDist.apply_ne_top n
      · exact ENNReal.zero_ne_top]
  rw [← runningExampleNoiseEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun nw _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun nx1 _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun nx2 _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero,
    toReal_jointNoiseDist_runningExampleSCM]
  have h0 : ((PMF.pure (0 : Fin 2))
      (runningExampleNoiseEquiv (nw, nx1, nx2, 0) .Y)).toReal = 1 := by
    change ((PMF.pure (0 : Fin 2)) 0).toReal = 1
    simp
  have h1 : ((PMF.pure (0 : Fin 2))
      (runningExampleNoiseEquiv (nw, nx1, nx2, 1) .Y)).toReal = 0 := by
    change ((PMF.pure (0 : Fin 2)) 1).toReal = 0
    simp
  rw [h0, h1, mul_one, mul_zero, ite_self, add_zero]
  rfl

/-- In `runningExampleSCM`, the observational marginal probability $p_Y(0) = 3 / 8$. -/
theorem entailedMarginal_runningExampleSCM_Y_zero :
    (runningExampleSCM.entailedMarginal .Y 0).toReal = 3 / 8 := by
  rw [StructuralCausalModel.entailedMarginal_eq_map_jointNoiseDist,
    toReal_map_jointNoiseDist_runningExampleSCM]
  simp only [evalNoise_runningExampleSCM_Y, runningExampleNoiseEquiv, Fin.sum_univ_two]
  norm_num [runningExampleQ]

/-- In `runningExampleSCM`, the observational marginal probability $p_Y(1) = 1 / 2$. -/
theorem entailedMarginal_runningExampleSCM_Y_one :
    (runningExampleSCM.entailedMarginal .Y 1).toReal = 1 / 2 := by
  rw [StructuralCausalModel.entailedMarginal_eq_map_jointNoiseDist,
    toReal_map_jointNoiseDist_runningExampleSCM]
  simp only [evalNoise_runningExampleSCM_Y, runningExampleNoiseEquiv, Fin.sum_univ_two]
  norm_num [runningExampleQ]

/-- In `runningExampleSCM`, the observational marginal probability $p_Y(2) = 1 / 8$. -/
theorem entailedMarginal_runningExampleSCM_Y_two :
    (runningExampleSCM.entailedMarginal .Y 2).toReal = 1 / 8 := by
  rw [StructuralCausalModel.entailedMarginal_eq_map_jointNoiseDist,
    toReal_map_jointNoiseDist_runningExampleSCM]
  simp only [evalNoise_runningExampleSCM_Y, runningExampleNoiseEquiv, Fin.sum_univ_two]
  norm_num [runningExampleQ]

/-- In `runningExampleSCM`, the observational marginal probability
$p_{X_1}(0) = (1 - q) / 2 = 63 / 128$. -/
theorem entailedMarginal_runningExampleSCM_X1_zero :
    (runningExampleSCM.entailedMarginal .X1 0).toReal = (1 - runningExampleQ) / 2 := by
  rw [StructuralCausalModel.entailedMarginal_eq_map_jointNoiseDist,
    toReal_map_jointNoiseDist_runningExampleSCM]
  simp only [evalNoise_runningExampleSCM_X1, runningExampleNoiseEquiv, Fin.sum_univ_two]
  norm_num [runningExampleQ]

/-- In `runningExampleSCM`, the observational marginal probability $p_{X_1}(1) = 1 / 2$. -/
theorem entailedMarginal_runningExampleSCM_X1_one :
    (runningExampleSCM.entailedMarginal .X1 1).toReal = 1 / 2 := by
  rw [StructuralCausalModel.entailedMarginal_eq_map_jointNoiseDist,
    toReal_map_jointNoiseDist_runningExampleSCM]
  simp only [evalNoise_runningExampleSCM_X1, runningExampleNoiseEquiv, Fin.sum_univ_two]
  norm_num [runningExampleQ]

/-- In `runningExampleSCM`, the observational marginal probability
$p_{X_1}(2) = q / 2 = 1 / 128$. -/
theorem entailedMarginal_runningExampleSCM_X1_two :
    (runningExampleSCM.entailedMarginal .X1 2).toReal = runningExampleQ / 2 := by
  rw [StructuralCausalModel.entailedMarginal_eq_map_jointNoiseDist,
    toReal_map_jointNoiseDist_runningExampleSCM]
  simp only [evalNoise_runningExampleSCM_X1, runningExampleNoiseEquiv, Fin.sum_univ_two]
  norm_num [runningExampleQ]

private lemma entailedPairDist_eq_map_jointNoiseDist (u v : RunningExampleVar) :
    runningExampleSCM.entailedPairDist u v =
      runningExampleSCM.jointNoiseDist.map
        (fun n ↦ (runningExampleSCM.evalNoise n u, runningExampleSCM.evalNoise n v)) := by
  rw [StructuralCausalModel.entailedPairDist_def, StructuralCausalModel.entailedDist_def,
    PMF.map_comp]
  rfl

private lemma toReal_entailedPairDist_runningExampleSCM_W_Y
    (w : RunningExampleRange .W) (y : RunningExampleRange .Y) :
    (runningExampleSCM.entailedPairDist .W .Y (w, y)).toReal =
      if w = 0 ∧ y = 0 then 3 / 8
      else if w = 0 ∧ y = 1 then 1 / 8
      else if w = 1 ∧ y = 1 then 3 / 8
      else if w = 1 ∧ y = 2 then 1 / 8
      else 0 := by
  rw [entailedPairDist_eq_map_jointNoiseDist, toReal_map_jointNoiseDist_runningExampleSCM]
  fin_cases w <;> fin_cases y <;>
    · simp only [evalNoise_runningExampleSCM_W, evalNoise_runningExampleSCM_Y,
        runningExampleNoiseEquiv, Fin.sum_univ_two]
      norm_num [runningExampleQ]

private lemma toReal_entailedPairDist_runningExampleSCM_X2_Y
    (x2 : RunningExampleRange .X2) (y : RunningExampleRange .Y) :
    (runningExampleSCM.entailedPairDist .X2 .Y (x2, y)).toReal =
      if x2 = 0 ∧ y = 0 then 3 / 8
      else if x2 = 0 ∧ y = 1 then 3 / 8
      else if x2 = 1 ∧ y = 1 then 1 / 8
      else if x2 = 1 ∧ y = 2 then 1 / 8
      else 0 := by
  rw [entailedPairDist_eq_map_jointNoiseDist, toReal_map_jointNoiseDist_runningExampleSCM]
  fin_cases x2 <;> fin_cases y <;>
    · simp only [evalNoise_runningExampleSCM_X2, evalNoise_runningExampleSCM_Y,
        runningExampleNoiseEquiv, Fin.sum_univ_two]
      norm_num [runningExampleQ]

private lemma toReal_entailedPairDist_runningExampleSCM_X1_Y_zero
    (y : RunningExampleRange .Y) :
    (runningExampleSCM.entailedPairDist .X1 .Y (0, y)).toReal =
      if y = 0 then 3 * (1 - runningExampleQ) / 8
      else if y = 1 then (1 - runningExampleQ) / 8
      else 0 := by
  rw [entailedPairDist_eq_map_jointNoiseDist, toReal_map_jointNoiseDist_runningExampleSCM]
  fin_cases y <;>
    · simp only [evalNoise_runningExampleSCM_X1, evalNoise_runningExampleSCM_Y,
        runningExampleNoiseEquiv, Fin.sum_univ_two]
      norm_num [runningExampleQ]

private lemma toReal_entailedPairDist_runningExampleSCM_X1_Y_one
    (y : RunningExampleRange .Y) :
    (runningExampleSCM.entailedPairDist .X1 .Y (1, y)).toReal =
      if y = 0 then 3 * runningExampleQ / 8
      else if y = 1 then 3 / 8 - runningExampleQ / 4
      else (1 - runningExampleQ) / 8 := by
  rw [entailedPairDist_eq_map_jointNoiseDist, toReal_map_jointNoiseDist_runningExampleSCM]
  fin_cases y <;>
    · simp only [evalNoise_runningExampleSCM_X1, evalNoise_runningExampleSCM_Y,
        runningExampleNoiseEquiv, Fin.sum_univ_two]
      norm_num [runningExampleQ]

private lemma toReal_entailedPairDist_runningExampleSCM_X1_Y_two
    (y : RunningExampleRange .Y) :
    (runningExampleSCM.entailedPairDist .X1 .Y (2, y)).toReal =
      if y = 0 then 0
      else if y = 1 then 3 * runningExampleQ / 8
      else runningExampleQ / 8 := by
  rw [entailedPairDist_eq_map_jointNoiseDist, toReal_map_jointNoiseDist_runningExampleSCM]
  fin_cases y <;>
    · simp only [evalNoise_runningExampleSCM_X1, evalNoise_runningExampleSCM_Y,
        runningExampleNoiseEquiv, Fin.sum_univ_two]
      norm_num [runningExampleQ]

/-- Conditional probability $p_{Y \mid X_1 = 1}(0) = 3q / 4 = 3 / 256$. -/
theorem condProb_runningExampleSCM_Y_zero_given_X1_one :
    (runningExampleSCM.entailedPairDist .X1 .Y (1, 0)).toReal /
      (runningExampleSCM.entailedMarginal .X1 1).toReal = 3 * runningExampleQ / 4 := by
  rw [toReal_entailedPairDist_runningExampleSCM_X1_Y_one,
    entailedMarginal_runningExampleSCM_X1_one]
  norm_num [runningExampleQ]

/-- Conditional probability $p_{Y \mid X_1 = 1}(1) = 3 / 4 - q / 2 = 95 / 128$. -/
theorem condProb_runningExampleSCM_Y_one_given_X1_one :
    (runningExampleSCM.entailedPairDist .X1 .Y (1, 1)).toReal /
      (runningExampleSCM.entailedMarginal .X1 1).toReal = 3 / 4 - runningExampleQ / 2 := by
  rw [toReal_entailedPairDist_runningExampleSCM_X1_Y_one,
    entailedMarginal_runningExampleSCM_X1_one]
  norm_num [runningExampleQ]

/-- Conditional probability $p_{Y \mid X_1 = 1}(2) = (1 - q) / 4 = 63 / 256$. -/
theorem condProb_runningExampleSCM_Y_two_given_X1_one :
    (runningExampleSCM.entailedPairDist .X1 .Y (1, 2)).toReal /
      (runningExampleSCM.entailedMarginal .X1 1).toReal = (1 - runningExampleQ) / 4 := by
  rw [toReal_entailedPairDist_runningExampleSCM_X1_Y_one,
    entailedMarginal_runningExampleSCM_X1_one]
  norm_num [runningExampleQ]

/-! ### Base-2 Logarithm Helpers and Observational Entropies -/

private lemma log_two_ne_zero : Real.log 2 ≠ 0 :=
  Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)

private lemma logb_two_self : Real.logb 2 2 = 1 := by
  rw [Real.logb, div_self log_two_ne_zero]

private lemma logb_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  rw [Real.logb, Real.log_pow, mul_div_cancel_right₀ _ log_two_ne_zero]

private lemma logb_two_div {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.logb 2 (a / b) = Real.logb 2 a - Real.logb 2 b := by
  rw [Real.logb, Real.logb, Real.logb, Real.log_div ha hb, sub_div]

private lemma logb_two_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.logb 2 (a * b) = Real.logb 2 a + Real.logb 2 b := by
  rw [Real.logb, Real.logb, Real.logb, Real.log_mul ha hb, add_div]

private lemma logb_two_one_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
  rw [logb_two_div (by norm_num) (by norm_num), Real.logb_one, logb_two_self, zero_sub]

private lemma logb_two_one_fourth : Real.logb 2 (1 / 4 : ℝ) = -2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [logb_two_div (by norm_num) (by norm_num), Real.logb_one, h4, logb_two_pow,
    Nat.cast_ofNat, zero_sub]

private lemma logb_two_one_eighth : Real.logb 2 (1 / 8 : ℝ) = -3 := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [logb_two_div (by norm_num) (by norm_num), Real.logb_one, h8, logb_two_pow,
    Nat.cast_ofNat, zero_sub]

private lemma logb_two_three_fourths : Real.logb 2 (3 / 4 : ℝ) = Real.logb 2 3 - 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [logb_two_div (by norm_num) (by norm_num), h4, logb_two_pow, Nat.cast_ofNat]

private lemma logb_two_three_eighths : Real.logb 2 (3 / 8 : ℝ) = Real.logb 2 3 - 3 := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [logb_two_div (by norm_num) (by norm_num), h8, logb_two_pow, Nat.cast_ofNat]

/-- In `runningExampleSCM`, the entropy of the fair binary variable $W$ is
$H(W) = 1\ \mathrm{bit}$. -/
theorem varEntropy_runningExampleSCM_W : runningExampleSCM.varEntropy .W = 1 := by
  rw [StructuralCausalModel.varEntropy_def, shannonEntropyBits_eq_neg_sum_logb,
    Fin.sum_univ_two, toReal_entailedMarginal_runningExampleSCM_W 0,
    toReal_entailedMarginal_runningExampleSCM_W 1, logb_two_one_half]
  ring

/-- In `runningExampleSCM`, the prior entropy of $Y$ is
$H(Y) = 2 - \frac{3}{8} \log_2 3 \approx 1.41\ \mathrm{bits}$. -/
theorem varEntropy_runningExampleSCM_Y :
    runningExampleSCM.varEntropy .Y = 2 - (3 / 8 : ℝ) * Real.logb 2 3 := by
  rw [StructuralCausalModel.varEntropy_def, shannonEntropyBits_eq_neg_sum_logb,
    Fin.sum_univ_three, entailedMarginal_runningExampleSCM_Y_zero,
    entailedMarginal_runningExampleSCM_Y_one, entailedMarginal_runningExampleSCM_Y_two,
    logb_two_three_eighths, logb_two_one_half, logb_two_one_eighth]
  ring

/-- Pointwise conditional entropy $H(Y \mid W = 0) = 2 - \frac{3}{4} \log_2 3 \approx 0.81$. -/
theorem varCondEntropyPointwise_runningExampleSCM_Y_W_zero :
    runningExampleSCM.varCondEntropyPointwise .Y .W 0 =
      2 - (3 / 4 : ℝ) * Real.logb 2 3 := by
  rw [StructuralCausalModel.varCondEntropyPointwise_def,
    condEntropyPointwiseBits_eq_neg_sum_logb,
    StructuralCausalModel.map_fst_entailedPairDist, Fin.sum_univ_three,
    toReal_entailedMarginal_runningExampleSCM_W 0,
    toReal_entailedPairDist_runningExampleSCM_W_Y 0 0,
    toReal_entailedPairDist_runningExampleSCM_W_Y 0 1,
    toReal_entailedPairDist_runningExampleSCM_W_Y 0 2]
  have h0 : (3 / 8 : ℝ) / (1 / 2) = 3 / 4 := by norm_num
  have h1 : (1 / 8 : ℝ) / (1 / 2) = 1 / 4 := by norm_num
  have h2 : (0 : ℝ) / (1 / 2) = 0 := by norm_num
  simp only [and_self, ↓reduceIte, show (1 : Fin 3) = 0 ↔ False by decide,
    show (2 : Fin 3) = 0 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide,
    show (0 : Fin 2) = 1 ↔ False by decide, and_false, false_and, h0, h1, h2,
    logb_two_three_fourths, logb_two_one_fourth, Real.logb_zero]
  ring

/-- Pointwise conditional entropy $H(Y \mid W = 1) = 2 - \frac{3}{4} \log_2 3 \approx 0.81$. -/
theorem varCondEntropyPointwise_runningExampleSCM_Y_W_one :
    runningExampleSCM.varCondEntropyPointwise .Y .W 1 =
      2 - (3 / 4 : ℝ) * Real.logb 2 3 := by
  rw [StructuralCausalModel.varCondEntropyPointwise_def,
    condEntropyPointwiseBits_eq_neg_sum_logb,
    StructuralCausalModel.map_fst_entailedPairDist, Fin.sum_univ_three,
    toReal_entailedMarginal_runningExampleSCM_W 1,
    toReal_entailedPairDist_runningExampleSCM_W_Y 1 0,
    toReal_entailedPairDist_runningExampleSCM_W_Y 1 1,
    toReal_entailedPairDist_runningExampleSCM_W_Y 1 2]
  have h0 : (0 : ℝ) / (1 / 2) = 0 := by norm_num
  have h1 : (3 / 8 : ℝ) / (1 / 2) = 3 / 4 := by norm_num
  have h2 : (1 / 8 : ℝ) / (1 / 2) = 1 / 4 := by norm_num
  simp only [and_self, ↓reduceIte, show (1 : Fin 2) = 0 ↔ False by decide,
    show (0 : Fin 3) = 1 ↔ False by decide, show (0 : Fin 3) = 2 ↔ False by decide,
    show (2 : Fin 3) = 1 ↔ False by decide, and_false, false_and, h0, h1, h2,
    logb_two_three_fourths, logb_two_one_fourth, Real.logb_zero]
  ring

/-- Conditional entropy $H(Y \mid W) = 2 - \frac{3}{4} \log_2 3 \approx 0.81\ \mathrm{bits}$. -/
theorem varCondEntropy_runningExampleSCM_Y_W :
    runningExampleSCM.varCondEntropy .Y .W = 2 - (3 / 4 : ℝ) * Real.logb 2 3 := by
  rw [StructuralCausalModel.varCondEntropy_eq_sum, Fin.sum_univ_two,
    toReal_entailedMarginal_runningExampleSCM_W 0,
    toReal_entailedMarginal_runningExampleSCM_W 1,
    varCondEntropyPointwise_runningExampleSCM_Y_W_zero,
    varCondEntropyPointwise_runningExampleSCM_Y_W_one]
  ring

/-- Since $X_1 = 0$ implies $W = 0$,
$H(Y \mid X_1 = 0) = H(Y \mid W = 0) = 2 - \frac{3}{4}\log_2 3$. -/
theorem varCondEntropyPointwise_runningExampleSCM_Y_X1_zero :
    runningExampleSCM.varCondEntropyPointwise .Y .X1 0 =
      runningExampleSCM.varCondEntropyPointwise .Y .W 0 := by
  rw [varCondEntropyPointwise_runningExampleSCM_Y_W_zero,
    StructuralCausalModel.varCondEntropyPointwise_def,
    condEntropyPointwiseBits_eq_neg_sum_logb,
    StructuralCausalModel.map_fst_entailedPairDist, Fin.sum_univ_three,
    entailedMarginal_runningExampleSCM_X1_zero,
    toReal_entailedPairDist_runningExampleSCM_X1_Y_zero 0,
    toReal_entailedPairDist_runningExampleSCM_X1_Y_zero 1,
    toReal_entailedPairDist_runningExampleSCM_X1_Y_zero 2]
  have h0 : 3 * (1 - runningExampleQ) / 8 / ((1 - runningExampleQ) / 2) = 3 / 4 := by
    norm_num [runningExampleQ]
  have h1 : (1 - runningExampleQ) / 8 / ((1 - runningExampleQ) / 2) = 1 / 4 := by
    norm_num [runningExampleQ]
  have h2 : (0 : ℝ) / ((1 - runningExampleQ) / 2) = 0 := by
    norm_num [runningExampleQ]
  simp only [↓reduceIte, show (1 : Fin 3) = 0 ↔ False by decide,
    show (2 : Fin 3) = 0 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide,
    h0, h1, h2, logb_two_three_fourths, logb_two_one_fourth, Real.logb_zero]
  ring

/-- Since $X_1 = 2$ implies $W = 1$,
$H(Y \mid X_1 = 2) = H(Y \mid W = 1) = 2 - \frac{3}{4}\log_2 3$. -/
theorem varCondEntropyPointwise_runningExampleSCM_Y_X1_two :
    runningExampleSCM.varCondEntropyPointwise .Y .X1 2 =
      runningExampleSCM.varCondEntropyPointwise .Y .W 1 := by
  rw [varCondEntropyPointwise_runningExampleSCM_Y_W_one,
    StructuralCausalModel.varCondEntropyPointwise_def,
    condEntropyPointwiseBits_eq_neg_sum_logb,
    StructuralCausalModel.map_fst_entailedPairDist, Fin.sum_univ_three,
    entailedMarginal_runningExampleSCM_X1_two,
    toReal_entailedPairDist_runningExampleSCM_X1_Y_two 0,
    toReal_entailedPairDist_runningExampleSCM_X1_Y_two 1,
    toReal_entailedPairDist_runningExampleSCM_X1_Y_two 2]
  have h0 : (0 : ℝ) / (runningExampleQ / 2) = 0 := by
    norm_num [runningExampleQ]
  have h1 : 3 * runningExampleQ / 8 / (runningExampleQ / 2) = 3 / 4 := by
    norm_num [runningExampleQ]
  have h2 : runningExampleQ / 8 / (runningExampleQ / 2) = 1 / 4 := by
    norm_num [runningExampleQ]
  simp only [↓reduceIte, show (1 : Fin 3) = 0 ↔ False by decide,
    show (2 : Fin 3) = 0 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide,
    h0, h1, h2, logb_two_three_fourths, logb_two_one_fourth, Real.logb_zero]
  ring

/-- Pointwise conditional entropy $H(Y \mid X_1 = 1)$:
$$H(Y \mid X_1 = 1) = -\frac{3q}{4}\log_2\frac{3q}{4}
  - \left(\frac{3}{4} - \frac{q}{2}\right)\log_2\left(\frac{3}{4} - \frac{q}{2}\right)
  - \frac{1 - q}{4}\log_2\frac{1 - q}{4}.$$ -/
theorem varCondEntropyPointwise_runningExampleSCM_Y_X1_one :
    runningExampleSCM.varCondEntropyPointwise .Y .X1 1 =
      -(3 * runningExampleQ / 4) * Real.logb 2 (3 * runningExampleQ / 4) -
        (3 / 4 - runningExampleQ / 2) * Real.logb 2 (3 / 4 - runningExampleQ / 2) -
        ((1 - runningExampleQ) / 4) * Real.logb 2 ((1 - runningExampleQ) / 4) := by
  rw [StructuralCausalModel.varCondEntropyPointwise_def,
    condEntropyPointwiseBits_eq_neg_sum_logb,
    StructuralCausalModel.map_fst_entailedPairDist, Fin.sum_univ_three,
    condProb_runningExampleSCM_Y_zero_given_X1_one,
    condProb_runningExampleSCM_Y_one_given_X1_one,
    condProb_runningExampleSCM_Y_two_given_X1_one]
  ring

/-- Three-term weighted expansion of the expected conditional entropy $H(Y \mid X_1)$:
$$H(Y \mid X_1) = \frac{1 - q}{2} H(Y \mid X_1 = 0) + \frac{1}{2} H(Y \mid X_1 = 1)
  + \frac{q}{2} H(Y \mid X_1 = 2).$$ -/
theorem varCondEntropy_runningExampleSCM_Y_X1_eq_weighted_sum :
    runningExampleSCM.varCondEntropy .Y .X1 =
      ((1 - runningExampleQ) / 2) * runningExampleSCM.varCondEntropyPointwise .Y .X1 0 +
        (1 / 2 : ℝ) * runningExampleSCM.varCondEntropyPointwise .Y .X1 1 +
        (runningExampleQ / 2) * runningExampleSCM.varCondEntropyPointwise .Y .X1 2 := by
  rw [StructuralCausalModel.varCondEntropy_eq_sum, Fin.sum_univ_three,
    entailedMarginal_runningExampleSCM_X1_zero,
    entailedMarginal_runningExampleSCM_X1_one,
    entailedMarginal_runningExampleSCM_X1_two]

/-- Simplified expected conditional entropy $H(Y \mid X_1)$:
$$H(Y \mid X_1) = \frac{1}{2}\left(2 - \frac{3}{4}\log_2 3\right)
  + \frac{1}{2} H(Y \mid X_1 = 1).$$ -/
theorem varCondEntropy_runningExampleSCM_Y_X1 :
    runningExampleSCM.varCondEntropy .Y .X1 =
      (1 / 2 : ℝ) * (2 - (3 / 4 : ℝ) * Real.logb 2 3) +
        (1 / 2 : ℝ) * runningExampleSCM.varCondEntropyPointwise .Y .X1 1 := by
  rw [varCondEntropy_runningExampleSCM_Y_X1_eq_weighted_sum,
    varCondEntropyPointwise_runningExampleSCM_Y_X1_zero,
    varCondEntropyPointwise_runningExampleSCM_Y_X1_two,
    varCondEntropyPointwise_runningExampleSCM_Y_W_zero,
    varCondEntropyPointwise_runningExampleSCM_Y_W_one]
  ring

/-- Pointwise conditional entropy $H(Y \mid X_2 = 0) = 1\ \mathrm{bit}$. -/
theorem varCondEntropyPointwise_runningExampleSCM_Y_X2_zero :
    runningExampleSCM.varCondEntropyPointwise .Y .X2 0 = 1 := by
  rw [StructuralCausalModel.varCondEntropyPointwise_def,
    condEntropyPointwiseBits_eq_neg_sum_logb,
    StructuralCausalModel.map_fst_entailedPairDist, Fin.sum_univ_three,
    toReal_entailedMarginal_runningExampleSCM_X2_zero,
    toReal_entailedPairDist_runningExampleSCM_X2_Y 0 0,
    toReal_entailedPairDist_runningExampleSCM_X2_Y 0 1,
    toReal_entailedPairDist_runningExampleSCM_X2_Y 0 2]
  have h0 : (3 / 8 : ℝ) / (3 / 4) = 1 / 2 := by norm_num
  have h2 : (0 : ℝ) / (3 / 4) = 0 := by norm_num
  simp only [and_self, ↓reduceIte, show (1 : Fin 3) = 0 ↔ False by decide,
    show (2 : Fin 3) = 0 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide,
    show (0 : Fin 2) = 1 ↔ False by decide, and_false, false_and, h0, h2,
    logb_two_one_half, Real.logb_zero]
  ring

/-- Pointwise conditional entropy $H(Y \mid X_2 = 1) = 1\ \mathrm{bit}$. -/
theorem varCondEntropyPointwise_runningExampleSCM_Y_X2_one :
    runningExampleSCM.varCondEntropyPointwise .Y .X2 1 = 1 := by
  rw [StructuralCausalModel.varCondEntropyPointwise_def,
    condEntropyPointwiseBits_eq_neg_sum_logb,
    StructuralCausalModel.map_fst_entailedPairDist, Fin.sum_univ_three,
    toReal_entailedMarginal_runningExampleSCM_X2_one,
    toReal_entailedPairDist_runningExampleSCM_X2_Y 1 0,
    toReal_entailedPairDist_runningExampleSCM_X2_Y 1 1,
    toReal_entailedPairDist_runningExampleSCM_X2_Y 1 2]
  have h0 : (0 : ℝ) / (1 / 4) = 0 := by norm_num
  have h1 : (1 / 8 : ℝ) / (1 / 4) = 1 / 2 := by norm_num
  simp only [and_self, ↓reduceIte, show (1 : Fin 2) = 0 ↔ False by decide,
    show (0 : Fin 3) = 1 ↔ False by decide, show (0 : Fin 3) = 2 ↔ False by decide,
    show (2 : Fin 3) = 1 ↔ False by decide, and_false, false_and, h0, h1,
    logb_two_one_half, Real.logb_zero]
  ring

/-- Conditional entropy $H(Y \mid X_2) = 1\ \mathrm{bit}$. -/
theorem varCondEntropy_runningExampleSCM_Y_X2 :
    runningExampleSCM.varCondEntropy .Y .X2 = 1 := by
  rw [StructuralCausalModel.varCondEntropy_eq_sum, Fin.sum_univ_two,
    toReal_entailedMarginal_runningExampleSCM_X2_zero,
    toReal_entailedMarginal_runningExampleSCM_X2_one,
    varCondEntropyPointwise_runningExampleSCM_Y_X2_zero,
    varCondEntropyPointwise_runningExampleSCM_Y_X2_one]
  ring

/-! ### Mutual Information Formulas and Strict Inequalities -/

/-- Mutual information $I(Y; W) = \frac{3}{8} \log_2 3 \approx 0.60\ \mathrm{bits}$. -/
theorem varMutualInfo_runningExampleSCM_Y_W :
    runningExampleSCM.varMutualInfo .Y .W = (3 / 8 : ℝ) * Real.logb 2 3 := by
  rw [runningExampleSCM.varMutualInfo_comm .Y .W,
    runningExampleSCM.varMutualInfo_eq_varEntropy_sub_varCondEntropy .W .Y,
    varEntropy_runningExampleSCM_Y, varCondEntropy_runningExampleSCM_Y_W]
  ring

/-- Mutual information $I(Y; X_2) = 1 - \frac{3}{8} \log_2 3 \approx 0.41\ \mathrm{bits}$. -/
theorem varMutualInfo_runningExampleSCM_Y_X2 :
    runningExampleSCM.varMutualInfo .Y .X2 = 1 - (3 / 8 : ℝ) * Real.logb 2 3 := by
  rw [runningExampleSCM.varMutualInfo_comm .Y .X2,
    runningExampleSCM.varMutualInfo_eq_varEntropy_sub_varCondEntropy .X2 .Y,
    varEntropy_runningExampleSCM_Y, varCondEntropy_runningExampleSCM_Y_X2]
  ring

/-- Mutual information
$I(Y; X_1) = 1 - \frac{1}{2} H(Y \mid X_1 = 1) \approx 0.56\ \mathrm{bits}$. -/
theorem varMutualInfo_runningExampleSCM_Y_X1 :
    runningExampleSCM.varMutualInfo .Y .X1 =
      1 - (1 / 2 : ℝ) * runningExampleSCM.varCondEntropyPointwise .Y .X1 1 := by
  rw [runningExampleSCM.varMutualInfo_comm .Y .X1,
    runningExampleSCM.varMutualInfo_eq_varEntropy_sub_varCondEntropy .X1 .Y,
    varEntropy_runningExampleSCM_Y, varCondEntropy_runningExampleSCM_Y_X1]
  ring

private lemma logb_two_lt_of_pow_lt {x : ℝ} (hx : 0 < x) {a b : ℕ} (ha : 0 < a)
    (h : x ^ a < (2 : ℝ) ^ b) : Real.logb 2 x < (b : ℝ) / (a : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hlog : Real.log (x ^ a) < Real.log ((2 : ℝ) ^ b) :=
    Real.log_lt_log (pow_pos hx a) h
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [Real.logb, div_lt_iff₀ hlog2, div_mul_eq_mul_div, lt_div_iff₀ ha']
  linarith

private lemma div_lt_logb_two_of_pow_lt {x : ℝ} {a b : ℕ} (ha : 0 < a)
    (h : (2 : ℝ) ^ b < x ^ a) : (b : ℝ) / (a : ℝ) < Real.logb 2 x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hlog : Real.log ((2 : ℝ) ^ b) < Real.log (x ^ a) :=
    Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [Real.logb, lt_div_iff₀ hlog2, div_mul_eq_mul_div, div_lt_iff₀ ha']
  linarith

private lemma logb_two_three_lt_two : Real.logb 2 3 < 2 := by
  simpa using logb_two_lt_of_pow_lt (x := 3) (a := 1) (b := 2) (by norm_num) (by norm_num)
    (by norm_num)

private lemma eleven_div_seven_lt_logb_two_three : (11 / 7 : ℝ) < Real.logb 2 3 := by
  simpa using div_lt_logb_two_of_pow_lt (x := 3) (a := 7) (b := 11) (by norm_num) (by norm_num)

private lemma logb_two_sixty_three_lt_six : Real.logb 2 63 < 6 := by
  simpa using logb_two_lt_of_pow_lt (x := 63) (a := 1) (b := 6) (by norm_num) (by norm_num)
    (by norm_num)

private lemma eleven_div_two_lt_logb_two_sixty_three : (11 / 2 : ℝ) < Real.logb 2 63 := by
  simpa using div_lt_logb_two_of_pow_lt (x := 63) (a := 2) (b := 11) (by norm_num) (by norm_num)

private lemma thirteen_div_two_lt_logb_two_ninety_five : (13 / 2 : ℝ) < Real.logb 2 95 := by
  simpa using div_lt_logb_two_of_pow_lt (x := 95) (a := 2) (b := 13) (by norm_num) (by norm_num)

private lemma logb_two_ninety_five_lt_five_add_logb_two_three :
    Real.logb 2 95 < 5 + Real.logb 2 3 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.logb 2 95 < Real.logb 2 96 := by
    rw [Real.logb, Real.logb]
    exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num)) hlog2
  have h96 : Real.logb 2 96 = 5 + Real.logb 2 3 := by
    have hsplit : (96 : ℝ) = (2 : ℝ) ^ (5 : ℕ) * 3 := by norm_num
    rw [hsplit, logb_two_mul (by norm_num) (by norm_num), logb_two_pow, Nat.cast_ofNat]
  linarith

private lemma varCondEntropyPointwise_runningExampleSCM_Y_X1_one_expanded :
    runningExampleSCM.varCondEntropyPointwise .Y .X1 1 =
      929 / 128 - (3 / 256 : ℝ) * Real.logb 2 3 -
        (95 / 128 : ℝ) * Real.logb 2 95 - (63 / 256 : ℝ) * Real.logb 2 63 := by
  rw [varCondEntropyPointwise_runningExampleSCM_Y_X1_one]
  have h1 : 3 * runningExampleQ / 4 = (3 : ℝ) / (2 : ℝ) ^ (8 : ℕ) := by
    norm_num [runningExampleQ]
  have h2 : 3 / 4 - runningExampleQ / 2 = (95 : ℝ) / (2 : ℝ) ^ (7 : ℕ) := by
    norm_num [runningExampleQ]
  have h3 : (1 - runningExampleQ) / 4 = (63 : ℝ) / (2 : ℝ) ^ (8 : ℕ) := by
    norm_num [runningExampleQ]
  rw [h1, h2, h3, logb_two_div (by norm_num) (by norm_num),
    logb_two_div (by norm_num) (by norm_num), logb_two_div (by norm_num) (by norm_num),
    logb_two_pow, logb_two_pow]
  norm_num
  ring

/-- In the running example SCM, $I(Y; X_1) < I(Y; W)$: the confounder $W$ carries strictly more
mutual information with $Y$ than its noisy proxy $X_1$. -/
theorem varMutualInfo_runningExampleSCM_Y_X1_lt_Y_W :
    runningExampleSCM.varMutualInfo .Y .X1 < runningExampleSCM.varMutualInfo .Y .W := by
  rw [varMutualInfo_runningExampleSCM_Y_X1, varMutualInfo_runningExampleSCM_Y_W,
    varCondEntropyPointwise_runningExampleSCM_Y_X1_one_expanded]
  have h3 := logb_two_three_lt_two
  have h63 := logb_two_sixty_three_lt_six
  have h95 := logb_two_ninety_five_lt_five_add_logb_two_three
  linarith

/-- In the running example SCM, $I(Y; X_2) < I(Y; X_1)$: observational mutual information ranks the
causally irrelevant variable $X_1$ strictly above the true causal control variable $X_2$. -/
theorem varMutualInfo_runningExampleSCM_Y_X2_lt_Y_X1 :
    runningExampleSCM.varMutualInfo .Y .X2 < runningExampleSCM.varMutualInfo .Y .X1 := by
  rw [varMutualInfo_runningExampleSCM_Y_X2, varMutualInfo_runningExampleSCM_Y_X1,
    varCondEntropyPointwise_runningExampleSCM_Y_X1_one_expanded]
  have h3 := eleven_div_seven_lt_logb_two_three
  have h63 := eleven_div_two_lt_logb_two_sixty_three
  have h95 := thirteen_div_two_lt_logb_two_ninety_five
  linarith

/-! ### Section 5.1: Total Causal Effect, Causal Entropy, and Causal Information Gain -/

private lemma not_reflTransGen_runningExampleGraph_X1_Y :
    ¬ ReflTransGen runningExampleGraph.Adj .X1 .Y := by
  intro h
  have hle : ∀ v, ReflTransGen runningExampleGraph.Adj .X1 v → v = .X1 := by
    intro v hv
    induction hv with
    | refl => rfl
    | tail _ hadj ih =>
        subst ih
        cases ‹RunningExampleVar› <;> simp [runningExampleGraph] at hadj
  exact absurd (hle .Y h) (by decide)

/-- In `runningExampleSCM`, $X_1$ has no total causal effect on $Y$. -/
theorem not_hasTotalCausalEffect_runningExampleSCM_X1_Y :
    ¬ runningExampleSCM.HasTotalCausalEffect .X1 .Y :=
  runningExampleSCM.not_hasTotalCausalEffect_of_not_reflTransGen
    not_reflTransGen_runningExampleGraph_X1_Y

/-- Under $\mathrm{do}(X_1 = x_1)$, the post-intervention marginal distribution of $Y$ coincides
with its observational marginal distribution $p_Y$ for every $x_1 \in R_{X_1}$. -/
theorem postInterventionMarginal_runningExampleSCM_X1_Y (x1 : RunningExampleRange .X1) :
    runningExampleSCM.postInterventionMarginal .X1 x1 .Y =
      runningExampleSCM.entailedMarginal .Y :=
  runningExampleSCM.postInterventionMarginal_eq_entailedMarginal_of_not_reflTransGen
    not_reflTransGen_runningExampleGraph_X1_Y x1

/-- Under $\mathrm{do}(X_1 = x_1)$, the pointwise post-intervention entropy
$H(Y \mid \mathrm{do}(X_1 = x_1))$ equals the prior entropy
$H(Y) = 2 - \frac{3}{8} \log_2 3 \approx 1.41\ \mathrm{bits}$ for every $x_1 \in R_{X_1}$. -/
theorem postInterventionEntropy_runningExampleSCM_Y_X1 (x1 : RunningExampleRange .X1) :
    runningExampleSCM.postInterventionEntropy .Y .X1 x1 =
      runningExampleSCM.varEntropy .Y :=
  runningExampleSCM.postInterventionEntropy_eq_varEntropy_of_not_reflTransGen
    not_reflTransGen_runningExampleGraph_X1_Y x1

/-- Under any atomic intervention $\mathrm{do}(X_2 = x_2)$, $Y$ evaluates on noise realization $n$
to $x_2 + N_W$. -/
@[simp, grind =] theorem intervenedEval_runningExampleSCM_X2_Y
    (x2 : RunningExampleRange .X2) (n : ∀ v, runningExampleSCM.NoiseRange v) :
    runningExampleSCM.intervenedEval .X2 x2 n .Y =
      ⟨x2.val + (n .W).val, by omega⟩ := by
  have hW : runningExampleSCM.intervenedEval .X2 x2 n .W = n .W := by
    rw [runningExampleSCM.intervenedEval_of_ne .X2 x2 n (by decide)]
    rfl
  rw [runningExampleSCM.intervenedEval_of_ne .X2 x2 n (by decide)]
  apply Fin.ext
  change (runningExampleSCM.intervenedEval .X2 x2 n .X2).val +
    (runningExampleSCM.intervenedEval .X2 x2 n .W).val = x2.val + (n .W).val
  rw [runningExampleSCM.intervenedEval_self .X2 x2 n, hW]

/-- Under $\mathrm{do}(X_2 = 0)$, the post-intervention marginal distribution of $Y$ assigns mass
$1 / 2$ to $Y = 0$, $1 / 2$ to $Y = 1$, and $0$ to $Y = 2$. -/
theorem postInterventionMarginal_runningExampleSCM_X2_zero_Y (y : RunningExampleRange .Y) :
    (runningExampleSCM.postInterventionMarginal .X2 0 .Y y).toReal =
      if y = 0 then 1 / 2 else if y = 1 then 1 / 2 else 0 := by
  rw [StructuralCausalModel.postInterventionMarginal_eq_map_jointNoiseDist,
    toReal_map_jointNoiseDist_runningExampleSCM]
  fin_cases y <;>
    · simp only [intervenedEval_runningExampleSCM_X2_Y, runningExampleNoiseEquiv,
        Fin.sum_univ_two]
      norm_num [runningExampleQ]

/-- Under $\mathrm{do}(X_2 = 1)$, the post-intervention marginal distribution of $Y$ assigns mass
$0$ to $Y = 0$, $1 / 2$ to $Y = 1$, and $1 / 2$ to $Y = 2$. -/
theorem postInterventionMarginal_runningExampleSCM_X2_one_Y (y : RunningExampleRange .Y) :
    (runningExampleSCM.postInterventionMarginal .X2 1 .Y y).toReal =
      if y = 0 then 0 else if y = 1 then 1 / 2 else 1 / 2 := by
  rw [StructuralCausalModel.postInterventionMarginal_eq_map_jointNoiseDist,
    toReal_map_jointNoiseDist_runningExampleSCM]
  fin_cases y <;>
    · simp only [intervenedEval_runningExampleSCM_X2_Y, runningExampleNoiseEquiv,
        Fin.sum_univ_two]
      norm_num [runningExampleQ]

/-- In `runningExampleSCM`, $X_2$ has a total causal effect on $Y$ ($X_2 \to Y$). -/
theorem hasTotalCausalEffect_runningExampleSCM_X2_Y :
    runningExampleSCM.HasTotalCausalEffect .X2 .Y := by
  refine ⟨0, fun h ↦ ?_⟩
  have h0 := congrArg (fun p : PMF (RunningExampleRange .Y) ↦ (p 0).toReal) h
  rw [postInterventionMarginal_runningExampleSCM_X2_zero_Y,
    entailedMarginal_runningExampleSCM_Y_zero] at h0
  norm_num at h0

/-- Under $\mathrm{do}(W = 0)$, $Y$ evaluates on noise realization $n$ to $N_{X_2}$. -/
@[simp, grind =] theorem intervenedEval_runningExampleSCM_W_zero_Y
    (n : ∀ v, runningExampleSCM.NoiseRange v) :
    runningExampleSCM.intervenedEval .W 0 n .Y =
      ⟨(n .X2).val, by omega⟩ := by
  have hX2 : runningExampleSCM.intervenedEval .W 0 n .X2 = n .X2 := by
    rw [runningExampleSCM.intervenedEval_of_ne .W 0 n (by decide)]
    rfl
  rw [runningExampleSCM.intervenedEval_of_ne .W 0 n (by decide)]
  apply Fin.ext
  change (runningExampleSCM.intervenedEval .W 0 n .X2).val +
    (runningExampleSCM.intervenedEval .W 0 n .W).val = (n .X2).val
  rw [runningExampleSCM.intervenedEval_self .W 0 n, hX2]
  rfl

/-- Under $\mathrm{do}(W = 0)$, $X_1$ evaluates on noise realization $n$ to $N_{X_1}$. -/
@[simp, grind =] theorem intervenedEval_runningExampleSCM_W_zero_X1
    (n : ∀ v, runningExampleSCM.NoiseRange v) :
    runningExampleSCM.intervenedEval .W 0 n .X1 =
      ⟨(n .X1).val, by omega⟩ := by
  rw [runningExampleSCM.intervenedEval_of_ne .W 0 n (by decide)]
  apply Fin.ext
  change (runningExampleSCM.intervenedEval .W 0 n .W).val + (n .X1).val = (n .X1).val
  rw [runningExampleSCM.intervenedEval_self .W 0 n]
  exact Nat.zero_add _

/-- In `runningExampleSCM`, $W$ has a total causal effect on $Y$ ($W \to Y$). -/
theorem hasTotalCausalEffect_runningExampleSCM_W_Y :
    runningExampleSCM.HasTotalCausalEffect .W .Y := by
  refine ⟨0, fun h ↦ ?_⟩
  have h0 := congrArg (fun p : PMF (RunningExampleRange .Y) ↦ (p 0).toReal) h
  have hpost : (runningExampleSCM.postInterventionMarginal .W 0 .Y 0).toReal = 3 / 4 := by
    rw [StructuralCausalModel.postInterventionMarginal_eq_map_jointNoiseDist,
      toReal_map_jointNoiseDist_runningExampleSCM]
    simp only [intervenedEval_runningExampleSCM_W_zero_Y, runningExampleNoiseEquiv,
      Fin.sum_univ_two]
    norm_num [runningExampleQ]
  rw [hpost, entailedMarginal_runningExampleSCM_Y_zero] at h0
  norm_num at h0

/-- In `runningExampleSCM`, $W$ has a total causal effect on $X_1$ ($W \to X_1$). -/
theorem hasTotalCausalEffect_runningExampleSCM_W_X1 :
    runningExampleSCM.HasTotalCausalEffect .W .X1 := by
  refine ⟨0, fun h ↦ ?_⟩
  have h0 := congrArg (fun p : PMF (RunningExampleRange .X1) ↦ (p 0).toReal) h
  have hpost :
      (runningExampleSCM.postInterventionMarginal .W 0 .X1 0).toReal = 1 - runningExampleQ := by
    rw [StructuralCausalModel.postInterventionMarginal_eq_map_jointNoiseDist,
      toReal_map_jointNoiseDist_runningExampleSCM]
    simp only [intervenedEval_runningExampleSCM_W_zero_X1, runningExampleNoiseEquiv,
      Fin.sum_univ_two]
    norm_num [runningExampleQ]
  rw [hpost, entailedMarginal_runningExampleSCM_X1_zero] at h0
  norm_num [runningExampleQ] at h0

/-- Under $\mathrm{do}(X_2 = x_2)$, the pointwise post-intervention entropy of $Y$ is
$H(Y \mid \mathrm{do}(X_2 = x_2)) = H(W) = 1\ \mathrm{bit}$ for every $x_2 \in R_{X_2}$. -/
theorem postInterventionEntropy_runningExampleSCM_Y_X2 (x2 : RunningExampleRange .X2) :
    runningExampleSCM.postInterventionEntropy .Y .X2 x2 = 1 := by
  rw [StructuralCausalModel.postInterventionEntropy_def, shannonEntropyBits_eq_neg_sum_logb,
    Fin.sum_univ_three]
  fin_cases x2
  · simp only [Fin.zero_eta, postInterventionMarginal_runningExampleSCM_X2_zero_Y 0,
      postInterventionMarginal_runningExampleSCM_X2_zero_Y 1,
      postInterventionMarginal_runningExampleSCM_X2_zero_Y 2, ↓reduceIte,
      show (1 : Fin 3) = 0 ↔ False by decide, show (2 : Fin 3) = 0 ↔ False by decide,
      show (2 : Fin 3) = 1 ↔ False by decide, logb_two_one_half, Real.logb_zero]
    ring
  · simp only [Fin.mk_one, postInterventionMarginal_runningExampleSCM_X2_one_Y 0,
      postInterventionMarginal_runningExampleSCM_X2_one_Y 1,
      postInterventionMarginal_runningExampleSCM_X2_one_Y 2, ↓reduceIte,
      show (1 : Fin 3) = 0 ↔ False by decide, show (2 : Fin 3) = 0 ↔ False by decide,
      show (2 : Fin 3) = 1 ↔ False by decide, logb_two_one_half, Real.logb_zero]
    ring

/-- For every intervention protocol $X_1'$, the causal entropy
$H_c(Y \mid \mathrm{do}(X_1 \sim X_1'))$ in `runningExampleSCM` equals the prior entropy
$H(Y) = 2 - \frac{3}{8} \log_2 3 \approx 1.41\ \mathrm{bits}$. -/
theorem causalEntropy_runningExampleSCM_Y_X1 (protocol : PMF (RunningExampleRange .X1)) :
    runningExampleSCM.causalEntropy .Y .X1 protocol =
      runningExampleSCM.varEntropy .Y :=
  runningExampleSCM.causalEntropy_eq_varEntropy_of_not_hasTotalCausalEffect
    not_hasTotalCausalEffect_runningExampleSCM_X1_Y protocol

/-- For every intervention protocol $X_2'$, the causal entropy
$H_c(Y \mid \mathrm{do}(X_2 \sim X_2'))$ in `runningExampleSCM` equals $1\ \mathrm{bit}$. -/
theorem causalEntropy_runningExampleSCM_Y_X2 (protocol : PMF (RunningExampleRange .X2)) :
    runningExampleSCM.causalEntropy .Y .X2 protocol = 1 :=
  runningExampleSCM.causalEntropy_eq_const_of_forall .Y .X2 protocol
    postInterventionEntropy_runningExampleSCM_Y_X2

/-- For every intervention protocol $X_1'$, the causal information gain
$I_c(Y \mid \mathrm{do}(X_1 \sim X_1'))$ in `runningExampleSCM` vanishes: intervening on $X_1$
provides zero causal control over $Y$. -/
theorem causalInfoGain_runningExampleSCM_Y_X1 (protocol : PMF (RunningExampleRange .X1)) :
    runningExampleSCM.causalInfoGain .Y .X1 protocol = 0 :=
  runningExampleSCM.causalInfoGain_eq_zero_of_not_hasTotalCausalEffect
    not_hasTotalCausalEffect_runningExampleSCM_X1_Y protocol

/-- For every intervention protocol $X_2'$, the causal information gain
$I_c(Y \mid \mathrm{do}(X_2 \sim X_2'))$ in `runningExampleSCM` equals
$1 - \frac{3}{8} \log_2 3 \approx 0.41\ \mathrm{bits}$. -/
theorem causalInfoGain_runningExampleSCM_Y_X2 (protocol : PMF (RunningExampleRange .X2)) :
    runningExampleSCM.causalInfoGain .Y .X2 protocol =
      1 - (3 / 8 : ℝ) * Real.logb 2 3 := by
  rw [StructuralCausalModel.causalInfoGain_def, varEntropy_runningExampleSCM_Y,
    causalEntropy_runningExampleSCM_Y_X2]
  ring

/-- For every intervention protocol $X_2'$, the causal information gain
$I_c(Y \mid \mathrm{do}(X_2 \sim X_2'))$ in `runningExampleSCM` is strictly positive. -/
theorem causalInfoGain_runningExampleSCM_Y_X2_pos (protocol : PMF (RunningExampleRange .X2)) :
    0 < runningExampleSCM.causalInfoGain .Y .X2 protocol := by
  rw [causalInfoGain_runningExampleSCM_Y_X2]
  linarith [logb_two_three_lt_two]

/-- For all intervention protocols $X_1'$ and $X_2'$, causal information gain strictly ranks $X_2$
above $X_1$:
$0 = I_c(Y \mid \mathrm{do}(X_1 \sim X_1')) < I_c(Y \mid \mathrm{do}(X_2 \sim X_2'))$. -/
theorem causalInfoGain_runningExampleSCM_Y_X1_lt_Y_X2
    (p1 : PMF (RunningExampleRange .X1)) (p2 : PMF (RunningExampleRange .X2)) :
    runningExampleSCM.causalInfoGain .Y .X1 p1 <
      runningExampleSCM.causalInfoGain .Y .X2 p2 := by
  rw [causalInfoGain_runningExampleSCM_Y_X1]
  exact causalInfoGain_runningExampleSCM_Y_X2_pos p2

/-- Complete formalization of the running example comparison: observational mutual information
ranks $X_1$ strictly above $X_2$ ($I(Y; X_2) < I(Y; X_1)$), whereas causal information gain ranks
$X_2$ strictly above $X_1$
($I_c(Y \mid \mathrm{do}(X_1 \sim X_1')) < I_c(Y \mid \mathrm{do}(X_2 \sim X_2'))$) for all
intervention protocols $X_1', X_2'$. -/
theorem runningExampleSCM_mutualInfo_vs_causalInfoGain :
    runningExampleSCM.varMutualInfo .Y .X2 < runningExampleSCM.varMutualInfo .Y .X1 ∧
      ∀ (p1 : PMF (RunningExampleRange .X1)) (p2 : PMF (RunningExampleRange .X2)),
        runningExampleSCM.causalInfoGain .Y .X1 p1 <
          runningExampleSCM.causalInfoGain .Y .X2 p2 :=
  ⟨varMutualInfo_runningExampleSCM_Y_X2_lt_Y_X1,
    causalInfoGain_runningExampleSCM_Y_X1_lt_Y_X2⟩

attribute [nolint defsWithUnderscore]
  instDecidableEqRunningExampleVar
  instFintypeRunningExampleVar
  runningExampleVarEquivFin4
  RunningExampleRange
  instFintypeRunningExampleRange
  instDecidableEqRunningExampleRange
  runningExampleGraph
  runningExampleQ
  runningExampleSCM

end Papers.«arxiv_2309_07703»
