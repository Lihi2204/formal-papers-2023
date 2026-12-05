module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Shuai Ma, "Global Algorithms for
   Mean-Variance Optimization in Markov Decision Processes", arXiv:2302.13710 (v1),
   https://arxiv.org/abs/2302.13710. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13710.DomainShrinking
public import Papers.arxiv_2302_13710.PolicyDominance

/-!
# Global Domain-Shrinking Algorithm for Mean-Variance MDPs (Xia–Ma, arXiv:2302.13710)

Formalization of the bounded-interval domain-shrinking global optimization algorithms (Algorithm 1,
Theorem 1, Corollary 1, Algorithm 1-Plus, and Remark 4) from Section 3 of Li Xia and Shuai Ma,
*"Global Algorithms for Mean-Variance Optimization in Markov Decision Processes"*
(`arXiv:2302.13710` (v1), `Global_MV_MDP_v12.tex`, lines 731–955),
with concrete `[Nontrivial]` `Fin 2 × Bool` witnesses for `Fig. 4`, Algorithm 1-Plus speedup, and
`β < 0` sharpness.

## Main declarations

* **Algorithm 1 and 1-Plus**: `Papers.arxiv_2302_13710.MVAlgoResult`,
  `Papers.arxiv_2302_13710.mvAlgoStepAcc`, `Papers.arxiv_2302_13710.MVShrinkInv`,
  `Papers.arxiv_2302_13710.mvDomainShrinkLoop`,
  `Papers.arxiv_2302_13710.mvPseudoGenGreedySolver`,
  `Papers.arxiv_2302_13710.mvAlgo1GenRun`, `Papers.arxiv_2302_13710.mvAlgo1Gen`,
  `Papers.arxiv_2302_13710.mvAlgo1`, `Papers.arxiv_2302_13710.mvAlgo1Var`,
  `Papers.arxiv_2302_13710.mvAlgo1PlusRun`, `Papers.arxiv_2302_13710.mvAlgo1Plus`,
  `Papers.arxiv_2302_13710.mvAlgo1Gen_correct`, `Papers.arxiv_2302_13710.mvAlgo1_correct`,
  `Papers.arxiv_2302_13710.mvAlgo1Var_correct`,
  `Papers.arxiv_2302_13710.mvAlgo1_greedy_correct`,
  `Papers.arxiv_2302_13710.mvAlgo1Var_greedy_correct`,
  `Papers.arxiv_2302_13710.mvAlgo1Plus_correct`,
  `Papers.arxiv_2302_13710.mvAlgo1Plus_greedy_correct`,
  `Papers.arxiv_2302_13710.mvAlgo1Gen_steps_le_card_image`,
  `Papers.arxiv_2302_13710.mvAlgo1Gen_steps_le`,
  `Papers.arxiv_2302_13710.mvAlgo1_steps_le_card_image`,
  `Papers.arxiv_2302_13710.mvAlgo1_steps_le`, `Papers.arxiv_2302_13710.mvAlgo1Var_steps_le`,
  `Papers.arxiv_2302_13710.mvAlgo1Plus_steps_le_card_image`,
  `Papers.arxiv_2302_13710.mvAlgo1Plus_steps_le`.
* **`[Nontrivial]` `Fin 2 × Bool` witnesses**: `Papers.arxiv_2302_13710.fig4Kernel`,
  `Papers.arxiv_2302_13710.fig4Reward`,
  `Papers.arxiv_2302_13710.isMDPTransitionKernel_fig4Kernel`,
  `Papers.arxiv_2302_13710.isUnichainMDP_fig4Kernel`,
  `Papers.arxiv_2302_13710.fig4WorstSolver`,
  `Papers.arxiv_2302_13710.fig4_worstCase_witness`,
  `Papers.arxiv_2302_13710.fig4_algo1Plus_speedup_witness`,
  `Papers.arxiv_2302_13710.negMvMDP_algo1_sharpness_witness`,
  `Papers.arxiv_2302_13710.posMvMDP_algo1_witness`.

## Source correspondence (`Global_MV_MDP_v12.tex`)

* `\label{algo1}` (lines 743–801): `MVAlgoResult`, `mvAlgo1Gen`, `mvAlgo1`.
* `\label{theorem1}` (lines 805–844): `mvAlgo1Gen_correct`, `mvAlgo1_correct`,
  `mvAlgo1_greedy_correct`.
* `Corollary 1` (lines 864–867): `mvAlgo1Gen_steps_le_card_image`, `mvAlgo1Gen_steps_le`,
  `mvAlgo1_steps_le_card_image`, `mvAlgo1_steps_le`.
* `\label{fig_shrinkingproc}` (lines 848–860): `fig4Kernel`, `fig4Reward`, `fig4WorstSolver`,
  `fig4_worstCase_witness`.
* `\label{eq_Ydeleting}` (`Algorithm 1-Plus`, lines 923–941): `mvAlgo1Plus`,
  `mvAlgo1Plus_correct`, `mvAlgo1Plus_greedy_correct`, `mvAlgo1Plus_steps_le_card_image`,
  `mvAlgo1Plus_steps_le`, `fig4_algo1Plus_speedup_witness`.
* `Remark 4` (lines 944–954): `mvAlgo1Var`, `mvAlgo1Var_correct`, `mvAlgo1Var_greedy_correct`,
  `mvAlgo1Var_steps_le`.

## Scope and precision notes

* **Implicit `0 ≤ β` assumption in `\label{algo1}` and `\label{theorem1}`:** the square-area
  rule requires `0 ≤ β`; for `β < 0`, `mvPseudoOptVal` is unbounded below
  and randomized policies beat deterministic ones (`negMvMDP_algo1_sharpness_witness`).
* **Mean-cardinality bound refinement in Corollary 1:** each step removes either a distinct
  policy mean or `J₁`, giving `steps ≤ 2 * |(mvMean hU r) '' univ| + 1 ≤ 2 * |S → A| + 1`
  (attained at equality on `Fig. 4` with `2` means and `5` steps).
-/

@[expose] public section

namespace Papers.arxiv_2302_13710

open Filter Finset ProbabilityTheory
open scoped Topology

/-! ### 2. Bounded-Interval Domain-Shrinking Optimization and Variance Specialization -/

section AlgorithmOne

/-- Output of the domain-shrinking global mean-variance algorithm: iteration count `steps`,
best deterministic policy `bestPolicy`, and objective value `bestVal`. -/
@[ext]
structure MVAlgoResult (S A : Type*) where
  /-- Number of auxiliary MDP evaluations performed until domain exhaustion. -/
  steps : ℕ
  /-- Best deterministic stationary policy found across all iterations. -/
  bestPolicy : S → A
  /-- Objective value attained by `bestPolicy`. -/
  bestVal : ℝ

/-- Update the best `(policy, value)` accumulator when evaluating policy `d` with objective
`obj d`. -/
noncomputable def mvAlgoStepAcc {S A : Type*} (obj : (S → A) → ℝ) (d : S → A)
    (acc : Option ((S → A) × ℝ)) : Option ((S → A) × ℝ) :=
  match acc with
  | none => some (d, obj d)
  | some (dstar, vstar) => if obj d < vstar then some (d, obj d) else some (dstar, vstar)

lemma mvAlgoStepAcc_def {S A : Type*} (obj : (S → A) → ℝ) (d : S → A)
    (acc : Option ((S → A) × ℝ)) :
    mvAlgoStepAcc obj d acc = match acc with
      | none => some (d, obj d)
      | some (dstar, vstar) => if obj d < vstar then some (d, obj d) else some (dstar, vstar) := rfl
@[simp, grind =] lemma mvAlgoStepAcc_none {S A : Type*} (obj : (S → A) → ℝ) (d : S → A) :
    mvAlgoStepAcc obj d none = some (d, obj d) := rfl
@[simp, grind =] lemma mvAlgoStepAcc_some {S A : Type*} (obj : (S → A) → ℝ) (d dstar : S → A)
    (vstar : ℝ) : mvAlgoStepAcc obj d (some (dstar, vstar)) =
      if obj d < vstar then some (d, obj d) else some (dstar, vstar) := rfl

/-- Loop invariant for domain-shrinking search: every policy mean outside `D.toSet` is already
dominated by `vstar = obj dstar` (and before step `0`, `D` is nonempty and covers all means). -/
def MVShrinkInv {S A : Type*} (meanOf obj : (S → A) → ℝ) (D : MVDomain)
    (acc : Option ((S → A) × ℝ)) : Prop :=
  match acc with
  | none => D.intervals ≠ [] ∧ ∀ d : S → A, meanOf d ∈ D.toSet
  | some (dstar, vstar) => vstar = obj dstar ∧ ∀ d : S → A, meanOf d ∈ D.toSet ∨ vstar ≤ obj d

lemma MVShrinkInv_def {S A : Type*} (meanOf obj : (S → A) → ℝ) (D : MVDomain)
    (acc : Option ((S → A) × ℝ)) :
    MVShrinkInv meanOf obj D acc = match acc with
      | none => D.intervals ≠ [] ∧ ∀ d : S → A, meanOf d ∈ D.toSet
      | some (dstar, vstar) =>
        vstar = obj dstar ∧ ∀ d : S → A, meanOf d ∈ D.toSet ∨ vstar ≤ obj d := rfl
@[simp, grind =] lemma MVShrinkInv_none {S A : Type*} (meanOf obj : (S → A) → ℝ) (D : MVDomain) :
    MVShrinkInv meanOf obj D none ↔ D.intervals ≠ [] ∧ ∀ d : S → A, meanOf d ∈ D.toSet := Iff.rfl
@[simp, grind =] lemma MVShrinkInv_some {S A : Type*} (meanOf obj : (S → A) → ℝ) (D : MVDomain)
    (dstar : S → A) (vstar : ℝ) :
    MVShrinkInv meanOf obj D (some (dstar, vstar)) ↔
      vstar = obj dstar ∧ ∀ d : S → A, meanOf d ∈ D.toSet ∨ vstar ≤ obj d := Iff.rfl

private lemma mvShrinkInv_step {S A : Type*} (meanOf obj : (S → A) → ℝ) (solve : ℝ → S → A)
    (shrinkStep : ℝ → (S → A) → MVDomain → MVDomain)
    (hdom : ∀ D : MVDomain, ∀ d : S → A, meanOf d ∈ D.toSet →
      meanOf d ∉ (shrinkStep D.firstMidpoint (solve D.firstMidpoint) D).toSet →
      obj (solve D.firstMidpoint) ≤ obj d) {D : MVDomain}
    {acc : Option ((S → A) × ℝ)} (hinv : MVShrinkInv meanOf obj D acc) :
    MVShrinkInv meanOf obj (shrinkStep D.firstMidpoint (solve D.firstMidpoint) D)
      (mvAlgoStepAcc obj (solve D.firstMidpoint) acc) := by
  let D' := shrinkStep D.firstMidpoint (solve D.firstMidpoint) D
  rcases acc with _ | ⟨dstar, vstar⟩
  · simp only [mvAlgoStepAcc_none, MVShrinkInv, true_and]
    exact fun d ↦ by_cases (fun hmem : meanOf d ∈ D'.toSet ↦ Or.inl hmem)
      (fun hmem ↦ Or.inr (hdom D d (hinv.2 d) hmem))
  · simp only [mvAlgoStepAcc_some]; obtain ⟨hvstar, hle⟩ := hinv
    split_ifs with hlt
    · refine ⟨rfl, fun d ↦ by_cases (fun hmem : meanOf d ∈ D'.toSet ↦ Or.inl hmem) fun hmem ↦ ?_⟩
      by_cases hmemD : meanOf d ∈ D.toSet
      · exact Or.inr (hdom D d hmemD hmem)
      · exact Or.inr (hlt.le.trans ((hle d).resolve_left hmemD))
    · refine ⟨hvstar, fun d ↦ by_cases (fun hmem : meanOf d ∈ D'.toSet ↦ Or.inl hmem) fun hmem ↦ ?_⟩
      by_cases hmemD : meanOf d ∈ D.toSet
      · exact Or.inr ((le_of_not_gt hlt).trans (hdom D d hmemD hmem))
      · exact Or.inr ((hle d).resolve_left hmemD)

/-- Generic well-founded domain-shrinking optimization loop driven by `activeCount` termination
and a policy dominance rule `hdom`. -/
noncomputable def mvDomainShrinkLoop {S A : Type*} (means : Finset ℝ) (meanOf obj : (S → A) → ℝ)
    (solve : ℝ → S → A) (shrinkStep : ℝ → (S → A) → MVDomain → MVDomain)
    (hdrop : ∀ D : MVDomain, D.intervals ≠ [] → ∀ d : S → A,
      (shrinkStep D.firstMidpoint d D).activeCount means < D.activeCount means)
    (hdom : ∀ D : MVDomain, ∀ d : S → A, meanOf d ∈ D.toSet →
      meanOf d ∉ (shrinkStep D.firstMidpoint (solve D.firstMidpoint) D).toSet →
      obj (solve D.firstMidpoint) ≤ obj d)
    (D : MVDomain) (acc : Option ((S → A) × ℝ)) (hinv : MVShrinkInv meanOf obj D acc) :
    { res : MVAlgoResult S A // res.bestVal = obj res.bestPolicy ∧
      (∀ d : S → A, res.bestVal ≤ obj d) ∧ res.steps ≤ D.activeCount means } :=
  if hD : D.intervals = [] then match acc, hinv with
    | none, h => False.elim (h.1 hD)
    | some (dstar, vstar), ⟨hv, hle⟩ => ⟨⟨0, dstar, vstar⟩, hv, fun d ↦ (hle d).elim
        (fun hmem ↦ by simp [MVDomain.toSet_of_nil hD] at hmem) id, Nat.zero_le _⟩
  else
    let d := solve D.firstMidpoint
    let tail := mvDomainShrinkLoop means meanOf obj solve shrinkStep hdrop hdom
      (shrinkStep D.firstMidpoint d D) (mvAlgoStepAcc obj d acc)
      (by exact mvShrinkInv_step meanOf obj solve shrinkStep hdom hinv)
    ⟨⟨tail.1.steps + 1, tail.1.bestPolicy, tail.1.bestVal⟩,
      tail.2.1, tail.2.2.1, Nat.succ_le_of_lt (Nat.lt_of_le_of_lt tail.2.2.2 (hdrop D hD d))⟩
termination_by D.activeCount means
decreasing_by exact hdrop D hD d

private lemma mvDomainShrinkLoop_val_of_nil {S A : Type*} {means : Finset ℝ}
    {meanOf obj : (S → A) → ℝ} {solve : ℝ → S → A}
    {shrinkStep : ℝ → (S → A) → MVDomain → MVDomain}
    {hdrop : ∀ D : MVDomain, D.intervals ≠ [] → ∀ d : S → A,
      (shrinkStep D.firstMidpoint d D).activeCount means < D.activeCount means}
    {hdom : ∀ D : MVDomain, ∀ d : S → A, meanOf d ∈ D.toSet →
      meanOf d ∉ (shrinkStep D.firstMidpoint (solve D.firstMidpoint) D).toSet →
      obj (solve D.firstMidpoint) ≤ obj d}
    {D : MVDomain} (hD : D.intervals = []) (dstar : S → A) (vstar : ℝ)
    (hinv : MVShrinkInv meanOf obj D (some (dstar, vstar))) :
    (mvDomainShrinkLoop means meanOf obj solve shrinkStep hdrop hdom D
      (some (dstar, vstar)) hinv).1 = ⟨0, dstar, vstar⟩ := by
  conv_lhs => rw [mvDomainShrinkLoop]; simp [hD]

private lemma mvDomainShrinkLoop_val_step {S A : Type*} {means : Finset ℝ}
    {meanOf obj : (S → A) → ℝ} {solve : ℝ → S → A}
    {shrinkStep : ℝ → (S → A) → MVDomain → MVDomain}
    {hdrop : ∀ D : MVDomain, D.intervals ≠ [] → ∀ d : S → A,
      (shrinkStep D.firstMidpoint d D).activeCount means < D.activeCount means}
    {hdom : ∀ D : MVDomain, ∀ d : S → A, meanOf d ∈ D.toSet →
      meanOf d ∉ (shrinkStep D.firstMidpoint (solve D.firstMidpoint) D).toSet →
      obj (solve D.firstMidpoint) ≤ obj d}
    {D D' : MVDomain} (hD : D.intervals ≠ []) {acc acc' : Option ((S → A) × ℝ)}
    (hD' : D' = shrinkStep D.firstMidpoint (solve D.firstMidpoint) D)
    (hacc' : acc' = mvAlgoStepAcc obj (solve D.firstMidpoint) acc)
    (hinv : MVShrinkInv meanOf obj D acc) :
    (mvDomainShrinkLoop means meanOf obj solve shrinkStep hdrop hdom D acc hinv).1 =
      let tail := (mvDomainShrinkLoop means meanOf obj solve shrinkStep hdrop hdom D' acc'
        (hD' ▸ hacc' ▸ mvShrinkInv_step meanOf obj solve shrinkStep hdom hinv)).1
      ⟨tail.steps + 1, tail.bestPolicy, tail.bestVal⟩ := by
  subst hD'; subst hacc'; conv_lhs => rw [mvDomainShrinkLoop]; simp [hD]

private lemma mvDomainShrinkLoop_correct_of_optVal {S A : Type*} (obj : (S → A) → ℝ)
    (optVal : ℝ) (hmin : IsLeast (Set.range obj) optVal) {res : MVAlgoResult S A}
    (hval : res.bestVal = obj res.bestPolicy) (hle : ∀ d : S → A, res.bestVal ≤ obj d) :
    res.bestVal = obj res.bestPolicy ∧ res.bestVal = optVal ∧ IsLeast (Set.range obj) res.bestVal :=
  ⟨hval, le_antisymm (by obtain ⟨d, rfl⟩ := hmin.1; exact hle d)
    (hval ▸ hmin.2 ⟨res.bestPolicy, rfl⟩),
    ⟨⟨res.bestPolicy, hval.symm⟩, by rintro _ ⟨d, rfl⟩; exact hle d⟩⟩

private lemma mvDomainShrinkLoop_steps_le_card {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    {res : MVAlgoResult S A}
    (hsteps : res.steps ≤ (MVDomain.init (mvMinReward r) (mvMaxReward r)).activeCount
      (Finset.image (mvMean hU r) Finset.univ)) :
    res.steps ≤ 2 * (Finset.image (mvMean hU r) Finset.univ).card + 1 ∧
      res.steps ≤ 2 * Fintype.card (S → A) + 1 := by
  have : Nonempty S := hU.nonempty_state
  have hact : (MVDomain.init (mvMinReward r) (mvMaxReward r)).activeCount
      (Finset.image (mvMean hU r) Finset.univ) ≤
      2 * (Finset.image (mvMean hU r) Finset.univ).card + 1 := by
    rw [MVDomain.activeCount_def, MVDomain.init_length (mvMinReward_le_mvMaxReward r)]
    have hcard := Finset.card_filter_le (Finset.image (mvMean hU r) Finset.univ)
      (· ∈ (MVDomain.init (mvMinReward r) (mvMaxReward r)).toSet); omega
  have himg := hsteps.trans hact
  have hle : (Finset.image (mvMean hU r) Finset.univ).card ≤ Fintype.card (S → A) :=
    Finset.card_image_le.trans_eq Finset.card_univ
  exact ⟨himg, by omega⟩

section AlgoOneHelpers

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

private lemma mvAlgo1Gen_hdrop {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (D : MVDomain) (hD : D.intervals ≠ []) (d : S → A) :
    (D.shrink D.firstMidpoint |D.firstMidpoint - mvMean hU r d|).activeCount
        (Finset.image (mvMean hU r) Finset.univ) <
      D.activeCount (Finset.image (mvMean hU r) Finset.univ) :=
  Nat.lt_of_succ_le (MVDomain.activeCount_shrink_lt hD
    (Finset.mem_image.mpr ⟨d, Finset.mem_univ d, rfl⟩))

end AlgoOneHelpers

section AlgoOneInstances

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- Canonical greedy optimal deterministic solver for the generalized `(β, w)` auxiliary MDP
`M(y)`, built from `ProbabilityTheory.optimalAvgGreedyRule`. -/
noncomputable def mvPseudoGenGreedySolver {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β w : ℝ) (r : S → A → ℝ) (y : ℝ) :
    {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y} :=
  ⟨optimalAvgGreedyRule hU (mvAuxCost β w r y),
    mvPseudoGenOptVal_optimalAvgGreedyRule hU β w r y⟩

lemma mvPseudoGenGreedySolver_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β w : ℝ)
    (r : S → A → ℝ) : mvPseudoGenGreedySolver hU β w r = fun y ↦
      ⟨optimalAvgGreedyRule hU (mvAuxCost β w r y),
        mvPseudoGenOptVal_optimalAvgGreedyRule hU β w r y⟩ := rfl
@[simp, grind =] lemma mvPseudoGenGreedySolver_coe {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β w : ℝ) (r : S → A → ℝ) (y : ℝ) :
    (mvPseudoGenGreedySolver hU β w r y).1 = optimalAvgGreedyRule hU (mvAuxCost β w r y) := rfl

private lemma mvShrinkInv_init {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (obj : (S → A) → ℝ)
    (r : S → A → ℝ) :
    MVShrinkInv (mvMean hU r) obj (MVDomain.init (mvMinReward r) (mvMaxReward r)) none := by
  have : Nonempty S := hU.nonempty_state
  refine ⟨MVDomain.init_intervals_ne_nil (mvMinReward_le_mvMaxReward r), fun d ↦ ?_⟩
  rw [MVDomain.init_toSet]; exact mvMean_mem_Icc hU r d

private lemma mvAlgo1Gen_hdom {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β)
    (w : ℝ) (r : S → A → ℝ)
    (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y})
    (D : MVDomain) (d : S → A) (hin : mvMean hU r d ∈ D.toSet)
    (hout : mvMean hU r d ∉
      (D.shrink D.firstMidpoint |D.firstMidpoint - mvMean hU r (solve D.firstMidpoint).1|).toSet) :
    mvGenObj hU β w r (solve D.firstMidpoint).1 ≤ mvGenObj hU β w r d := by
  rw [MVDomain.shrink_toSet, Set.mem_sdiff, not_and, not_not] at hout
  exact mvGenObj_le_of_optimal_mvPseudoGenObj hU hβ w r D.firstMidpoint
    (solve D.firstMidpoint).2 d (hout hin)

/-- Bundled subtype execution of the general `(β, w)` domain-shrinking optimization loop carrying
its global optimality and step-count certificates. -/
noncomputable def mvAlgo1GenRun {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β)
    (w : ℝ) (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y}) :
    { res : MVAlgoResult S A // res.bestVal = mvGenObj hU β w r res.bestPolicy ∧
      (∀ d : S → A, res.bestVal ≤ mvGenObj hU β w r d) ∧
      res.steps ≤ (MVDomain.init (mvMinReward r) (mvMaxReward r)).activeCount
        (Finset.image (mvMean hU r) Finset.univ) } :=
  mvDomainShrinkLoop (Finset.image (mvMean hU r) Finset.univ) (mvMean hU r)
    (mvGenObj hU β w r) (fun y ↦ (solve y).1)
    (fun y d D ↦ D.shrink y |y - mvMean hU r d|) (by exact mvAlgo1Gen_hdrop hU r)
    (by exact mvAlgo1Gen_hdom hU hβ w r solve) (MVDomain.init (mvMinReward r) (mvMaxReward r)) none
    (by exact mvShrinkInv_init hU (mvGenObj hU β w r) r)

/-- Global domain-shrinking algorithm for general `(β, w)` with `0 ≤ β`: iteratively solves
the auxiliary MDP at `y = D.firstMidpoint`, removes `[y - |y - μ^{d*(y)}|, y + |y - μ^{d*(y)}|]`,
and tracks the best deterministic policy encountered. -/
noncomputable def mvAlgo1Gen {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β)
    (w : ℝ) (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y}) :
    MVAlgoResult S A := (mvAlgo1GenRun hU hβ w r solve).1
lemma mvAlgo1Gen_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β) (w : ℝ)
    (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y}) :
    mvAlgo1Gen hU hβ w r solve = (mvAlgo1GenRun hU hβ w r solve).1 := rfl

/-- Global domain-shrinking algorithm for the standard mean-variance objective `β * σ^d - μ^d`
(`w = 1`, `0 ≤ β`). -/
noncomputable def mvAlgo1 {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β)
    (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y}) : MVAlgoResult S A :=
  mvAlgo1Gen hU hβ 1 r solve
lemma mvAlgo1_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β) (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y}) :
    mvAlgo1 hU hβ r solve = mvAlgo1Gen hU hβ 1 r solve := rfl

/-- Pure-variance domain-shrinking algorithm (`β = 1, w = 0`) finding a deterministic policy
globally minimizing steady-state variance `σ^d`. -/
noncomputable def mvAlgo1Var {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A //
      mvPseudoGenObj hU 1 0 r d y = mvPseudoGenOptVal hU 1 0 r y}) : MVAlgoResult S A :=
  mvAlgo1Gen hU zero_le_one 0 r solve
lemma mvAlgo1Var_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ) (solve : (y : ℝ) →
    {d : S → A // mvPseudoGenObj hU 1 0 r d y = mvPseudoGenOptVal hU 1 0 r y}) :
    mvAlgo1Var hU r solve = mvAlgo1Gen hU zero_le_one 0 r solve := rfl

/-- **Global optimality (general `(β, w)` with `0 ≤ β`):** `mvAlgo1Gen` terminates with a
deterministic policy attaining `mvGenOptVal hU β w r`. -/
theorem mvAlgo1Gen_correct {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β)
    (w : ℝ) (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y}) :
    let res := mvAlgo1Gen hU hβ w r solve
    res.bestVal = mvGenObj hU β w r res.bestPolicy ∧ res.bestVal = mvGenOptVal hU β w r ∧
      IsLeast (Set.range (mvGenObj hU β w r)) res.bestVal :=
  mvDomainShrinkLoop_correct_of_optVal (mvGenObj hU β w r) (mvGenOptVal hU β w r)
    (isLeast_mvGenObj hU β w r) (mvAlgo1GenRun hU hβ w r solve).2.1
    (mvAlgo1GenRun hU hβ w r solve).2.2.1

/-- **Global optimality (`w = 1`, `0 ≤ β`):** `mvAlgo1` terminates with a deterministic policy
attaining `mvOptVal hU β r`. -/
theorem mvAlgo1_correct {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β)
    (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y}) :
    let res := mvAlgo1 hU hβ r solve
    res.bestVal = mvObj hU β r res.bestPolicy ∧ res.bestVal = mvOptVal hU β r ∧
      IsLeast (Set.range (mvObj hU β r)) res.bestVal := by
  have h := mvAlgo1Gen_correct hU hβ 1 r solve
  simpa only [mvAlgo1_def, mvGenObj_one_right, mvGenOptVal_one_right,
    show mvGenObj hU β 1 r = mvObj hU β r from funext fun d ↦ mvGenObj_one_right hU β r d] using h

/-- **Pure-variance global optimality (`β = 1, w = 0`):** `mvAlgo1Var` terminates with a
deterministic policy attaining the global minimum steady-state variance `mvGenOptVal hU 1 0 r`. -/
theorem mvAlgo1Var_correct {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU 1 0 r d y = mvPseudoGenOptVal hU 1 0 r y}) :
    let res := mvAlgo1Var hU r solve
    res.bestVal = mvVar hU r res.bestPolicy ∧ res.bestVal = mvGenOptVal hU 1 0 r ∧
      IsLeast (Set.range (mvVar hU r)) res.bestVal := by
  have h := mvAlgo1Gen_correct hU zero_le_one 0 r solve
  simpa only [mvAlgo1Var_def, mvGenObj_zero_right,
    show mvGenObj hU 1 0 r = mvVar hU r from funext fun d ↦ mvGenObj_zero_right hU r d] using h

/-- **Global optimality (canonical greedy solver):** `mvAlgo1` instantiated with
`mvPseudoGreedySolver` attains `mvOptVal hU β r`. -/
theorem mvAlgo1_greedy_correct {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β)
    (r : S → A → ℝ) : let res := mvAlgo1 hU hβ r (mvPseudoGreedySolver hU β r)
    res.bestVal = mvObj hU β r res.bestPolicy ∧ res.bestVal = mvOptVal hU β r ∧
      IsLeast (Set.range (mvObj hU β r)) res.bestVal :=
  mvAlgo1_correct hU hβ r (mvPseudoGreedySolver hU β r)

/-- **Pure-variance global optimality (canonical greedy solver):** `mvAlgo1Var` instantiated with
`mvPseudoGenGreedySolver` attains the global minimum steady-state variance `mvGenOptVal hU 1 0 r`.
-/
theorem mvAlgo1Var_greedy_correct {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ) :
    let res := mvAlgo1Var hU r (mvPseudoGenGreedySolver hU 1 0 r)
    res.bestVal = mvVar hU r res.bestPolicy ∧ res.bestVal = mvGenOptVal hU 1 0 r ∧
      IsLeast (Set.range (mvVar hU r)) res.bestVal :=
  mvAlgo1Var_correct hU r (mvPseudoGenGreedySolver hU 1 0 r)

/-- **Mean-image complexity bound (general `(β, w)`):** `mvAlgo1Gen` terminates in at most
`2 * |(mvMean hU r) '' univ| + 1` iterations. -/
theorem mvAlgo1Gen_steps_le_card_image {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (w : ℝ) (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y}) :
    (mvAlgo1Gen hU hβ w r solve).steps ≤ 2 * (Finset.image (mvMean hU r) Finset.univ).card + 1 :=
  (mvDomainShrinkLoop_steps_le_card hU r (mvAlgo1GenRun hU hβ w r solve).2.2.2).1

/-- **Mean-image complexity bound (`w = 1`):** `mvAlgo1` terminates in at most
`2 * |(mvMean hU r) '' univ| + 1` iterations. -/
theorem mvAlgo1_steps_le_card_image {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y}) :
    (mvAlgo1 hU hβ r solve).steps ≤ 2 * (Finset.image (mvMean hU r) Finset.univ).card + 1 :=
  mvAlgo1Gen_steps_le_card_image hU hβ 1 r solve

/-- **Policy-space complexity bound (general `(β, w)`):** `mvAlgo1Gen` terminates in at most
`2 * |S → A| + 1` iterations. -/
theorem mvAlgo1Gen_steps_le {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β)
    (w : ℝ) (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoGenObj hU β w r d y = mvPseudoGenOptVal hU β w r y}) :
    (mvAlgo1Gen hU hβ w r solve).steps ≤ 2 * Fintype.card (S → A) + 1 :=
  (mvDomainShrinkLoop_steps_le_card hU r (mvAlgo1GenRun hU hβ w r solve).2.2.2).2

/-- **Policy-space complexity bound (`w = 1`):** `mvAlgo1` terminates in at most
`2 * |S → A| + 1` iterations. -/
theorem mvAlgo1_steps_le {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β)
    (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y}) :
    (mvAlgo1 hU hβ r solve).steps ≤ 2 * Fintype.card (S → A) + 1 :=
  mvAlgo1Gen_steps_le hU hβ 1 r solve

/-- **Pure-variance complexity bound:** `mvAlgo1Var` terminates in at most `2 * |S → A| + 1`
iterations. -/
theorem mvAlgo1Var_steps_le {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A //
      mvPseudoGenObj hU 1 0 r d y = mvPseudoGenOptVal hU 1 0 r y}) :
    (mvAlgo1Var hU r solve).steps ≤ 2 * Fintype.card (S → A) + 1 :=
  mvAlgo1Gen_steps_le hU zero_le_one 0 r solve

end AlgoOneInstances

end AlgorithmOne

/-! ### 3. Half-Plane Accelerated Domain-Shrinking Variant (`mvAlgo1Plus`) -/

section AlgorithmOnePlusHelpers

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

private lemma mvAlgo1Plus_hdrop {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ)
    (D : MVDomain) (hD : D.intervals ≠ []) (d : S → A) :
    ((D.shrink D.firstMidpoint |D.firstMidpoint - mvMean hU r d|).shrinkLeft
        (mvMean hU r d - β * mvVar hU r d)).activeCount
        (Finset.image (mvMean hU r) Finset.univ) <
      D.activeCount (Finset.image (mvMean hU r) Finset.univ) :=
  Nat.lt_of_succ_le (MVDomain.activeCount_shrink_shrinkLeft_lt hD
    (Finset.mem_image.mpr ⟨d, Finset.mem_univ d, rfl⟩) (mvMean hU r d - β * mvVar hU r d))

end AlgorithmOnePlusHelpers

section AlgorithmOnePlus

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

private lemma mvAlgo1Plus_hdom {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β)
    (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    (D : MVDomain) (d : S → A) (hin : mvMean hU r d ∈ D.toSet)
    (hout : mvMean hU r d ∉ ((D.shrink D.firstMidpoint
        |D.firstMidpoint - mvMean hU r (solve D.firstMidpoint).1|).shrinkLeft
      (mvMean hU r (solve D.firstMidpoint).1 - β * mvVar hU r (solve D.firstMidpoint).1)).toSet) :
    mvObj hU β r (solve D.firstMidpoint).1 ≤ mvObj hU β r d := by
  let y := D.firstMidpoint; let dtilde := (solve y).1
  by_cases hin' : mvMean hU r d ∈ (D.shrink y |y - mvMean hU r dtilde|).toSet
  · rw [MVDomain.shrinkLeft_toSet, Set.mem_sdiff, not_and, not_not] at hout
    exact mvObj_le_of_mvMean_le_sub_mul_mvVar hU hβ r dtilde d (hout hin')
  · rw [MVDomain.shrink_toSet, Set.mem_sdiff, not_and, not_not] at hin'
    exact mvObj_le_of_optimal_mvPseudoObj hU hβ r y (solve y).2 d (hin' hin)

/-- Bundled subtype execution of `mvAlgo1Plus` carrying its optimality and step-count
certificates. -/
noncomputable def mvAlgo1PlusRun {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β)
    (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y}) :
    { res : MVAlgoResult S A // res.bestVal = mvObj hU β r res.bestPolicy ∧
      (∀ d : S → A, res.bestVal ≤ mvObj hU β r d) ∧
      res.steps ≤ (MVDomain.init (mvMinReward r) (mvMaxReward r)).activeCount
        (Finset.image (mvMean hU r) Finset.univ) } :=
  mvDomainShrinkLoop (Finset.image (mvMean hU r) Finset.univ) (mvMean hU r) (mvObj hU β r)
    (fun y ↦ (solve y).1)
    (fun y d D ↦ (D.shrink y |y - mvMean hU r d|).shrinkLeft (mvMean hU r d - β * mvVar hU r d))
    (by exact mvAlgo1Plus_hdrop hU β r) (by exact mvAlgo1Plus_hdom hU hβ r solve)
    (MVDomain.init (mvMinReward r) (mvMaxReward r)) none
    (by exact mvShrinkInv_init hU (mvObj hU β r) r)

/-- Half-plane accelerated domain-shrinking algorithm (`0 ≤ β`): additionally removes
`(-∞, μ^{d*(y)} - β * σ^{d*(y)}]` at each iteration via half-plane policy dominance. -/
noncomputable def mvAlgo1Plus {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β)
    (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y}) : MVAlgoResult S A :=
  (mvAlgo1PlusRun hU hβ r solve).1

lemma mvAlgo1Plus_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β)
    (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y}) :
    mvAlgo1Plus hU hβ r solve = (mvAlgo1PlusRun hU hβ r solve).1 := rfl

/-- **Global optimality of `mvAlgo1Plus`:** for `0 ≤ β`, `mvAlgo1Plus` terminates with a
deterministic policy attaining `mvOptVal hU β r`. -/
theorem mvAlgo1Plus_correct {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β)
    (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y}) :
    let res := mvAlgo1Plus hU hβ r solve
    res.bestVal = mvObj hU β r res.bestPolicy ∧ res.bestVal = mvOptVal hU β r ∧
      IsLeast (Set.range (mvObj hU β r)) res.bestVal :=
  mvDomainShrinkLoop_correct_of_optVal (mvObj hU β r) (mvOptVal hU β r) (isLeast_mvObj hU β r)
    (mvAlgo1PlusRun hU hβ r solve).2.1 (mvAlgo1PlusRun hU hβ r solve).2.2.1

/-- **Global optimality of `mvAlgo1Plus` (canonical greedy solver):** `mvAlgo1Plus`
instantiated with `mvPseudoGreedySolver` attains `mvOptVal hU β r`. -/
theorem mvAlgo1Plus_greedy_correct {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ) :
    let res := mvAlgo1Plus hU hβ r (mvPseudoGreedySolver hU β r)
    res.bestVal = mvObj hU β r res.bestPolicy ∧ res.bestVal = mvOptVal hU β r ∧
      IsLeast (Set.range (mvObj hU β r)) res.bestVal :=
  mvAlgo1Plus_correct hU hβ r (mvPseudoGreedySolver hU β r)

/-- **Mean-image complexity bound for `mvAlgo1Plus`:** terminates in at most
`2 * |(mvMean hU r) '' univ| + 1` iterations. -/
theorem mvAlgo1Plus_steps_le_card_image {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y}) :
    (mvAlgo1Plus hU hβ r solve).steps ≤ 2 * (Finset.image (mvMean hU r) Finset.univ).card + 1 :=
  (mvDomainShrinkLoop_steps_le_card hU r (mvAlgo1PlusRun hU hβ r solve).2.2.2).1

/-- **Policy-space complexity bound for `mvAlgo1Plus`:** terminates in at most `2 * |S → A| + 1`
iterations. -/
theorem mvAlgo1Plus_steps_le {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β)
    (r : S → A → ℝ) (solve : (y : ℝ) →
      {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y}) :
    (mvAlgo1Plus hU hβ r solve).steps ≤ 2 * Fintype.card (S → A) + 1 :=
  (mvDomainShrinkLoop_steps_le_card hU r (mvAlgo1PlusRun hU hβ r solve).2.2.2).2

end AlgorithmOnePlus

/-! ### 4. Concrete `[Nontrivial]` `Fin 2 × Bool` Witnesses -/

section Witnesses

/-- Deterministic reset-to-`1` MDP transition kernel on `Fin 2 × Bool`. -/
def fig4Kernel : Fin 2 → Bool → Fin 2 → ℝ := fun _ _ s' ↦ if s' = 1 then 1 else 0

lemma fig4Kernel_def :
    fig4Kernel = fun _ _ s' ↦ if s' = 1 then (1 : ℝ) else 0 := rfl
@[simp, grind =] lemma fig4Kernel_apply (s : Fin 2) (a : Bool) (s' : Fin 2) :
    fig4Kernel s a s' = if s' = 1 then 1 else 0 := rfl

/-- Reward table on `Fin 2 × Bool` with range `[0, 8]` and stationary policy means `{4, 6}`. -/
def fig4Reward : Fin 2 → Bool → ℝ :=
  fun s a ↦ if s = 0 then (if a then 8 else 0) else (if a then 6 else 4)

lemma fig4Reward_def :
    fig4Reward = fun s a ↦ if s = 0 then (if a then (8 : ℝ) else 0) else (if a then 6 else 4) := rfl
@[simp, grind =] lemma fig4Reward_apply (s : Fin 2) (a : Bool) :
    fig4Reward s a = if s = 0 then (if a then 8 else 0) else (if a then 6 else 4) := rfl

/-- `fig4Kernel` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_fig4Kernel : IsMDPTransitionKernel fig4Kernel := by
  rw [isMDPTransitionKernel_iff]; refine fun a ↦ ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · fin_cases s <;> cases a <;> fin_cases s' <;> norm_num [fig4Kernel_apply]
  · fin_cases s <;> cases a <;> norm_num [fig4Kernel_apply, Fin.sum_univ_two]

/-- `fig4Kernel` is a `[Nontrivial]` unichain MDP on `Fin 2 × Bool`. -/
theorem isUnichainMDP_fig4Kernel :
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧ IsUnichainMDP fig4Kernel := by
  refine ⟨inferInstance, inferInstance, isMDPTransitionKernel_fig4Kernel, fun d ↦ ?_⟩
  have hStoch := isStochasticMatrix_mdpPolicyTransitionMatrix isMDPTransitionKernel_fig4Kernel
    (isStochasticMatrix_deterministicPolicyMatrix d)
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨1, fun x ↦ ⟨1, ?_⟩⟩
  rw [pow_one, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]; norm_num [fig4Kernel_apply]

private lemma fig4Kernel_stationary {π : Matrix (Fin 2) Bool ℝ} (hπ : IsStochasticMatrix π) :
    let hPπ := isUnichainMDP_fig4Kernel.2.2.isUnichain_stochastic hπ
    policyStationary hPπ = fun s : Fin 2 ↦ if s = 1 then (1 : ℝ) else 0 := by
  dsimp only; let hPπ := isUnichainMDP_fig4Kernel.2.2.isUnichain_stochastic hπ
  let ν : Fin 2 → ℝ := fun s ↦ if s = 1 then 1 else 0
  have hprob : IsProbDist ν :=
    isProbDist_iff.mpr ⟨fun s ↦ by fin_cases s <;> norm_num [ν], by norm_num [ν, Fin.sum_univ_two]⟩
  have hstat : IsStationaryMeasure (mdpPolicyTransitionMatrix fig4Kernel π) ν := by
    rw [isStationaryMeasure_iff]; ext j; rw [Matrix.vecMul, dotProduct]
    fin_cases j
    · simp [ν, mdpPolicyTransitionMatrix_apply, fig4Kernel_apply]
    · simp only [ν, Fin.sum_univ_two, Fin.isValue, zero_ne_one, ↓reduceIte, zero_mul, zero_add,
        mdpPolicyTransitionMatrix_apply, fig4Kernel_apply, one_mul]
      simpa [Fintype.sum_bool] using hπ.row_sum 1
  exact (eq_policyStationary hPπ hprob hstat).symm

private lemma fig4_mean_var_obj (β : ℝ) (d : Fin 2 → Bool) :
    let hU := isUnichainMDP_fig4Kernel.2.2
    mvMean hU fig4Reward d = (if d 1 then 6 else 4) ∧ mvVar hU fig4Reward d = 0 ∧
      mvObj hU β fig4Reward d = (if d 1 then -6 else -4) := by
  dsimp only; let hU := isUnichainMDP_fig4Kernel.2.2
  have hstat := fig4Kernel_stationary (isStochasticMatrix_deterministicPolicyMatrix d)
  have hm : mvMean hU fig4Reward d = if d 1 then 6 else 4 := by
    rw [mvMean_eq_sum, hstat]
    cases hd1 : d 1 <;> norm_num [Fin.sum_univ_two, fig4Reward_apply, hd1]
  have hv : mvVar hU fig4Reward d = 0 := by
    rw [mvVar_eq_sum, hstat, hm]
    cases hd1 : d 1 <;> norm_num [Fin.sum_univ_two, fig4Reward_apply, hd1]
  have ho : mvObj hU β fig4Reward d = if d 1 then -6 else -4 := by
    rw [mvObj_eq_sub, hm, hv]; cases d 1 <;> norm_num
  exact ⟨hm, hv, ho⟩

private lemma fig4_min_max_reward : mvMinReward fig4Reward = 0 ∧ mvMaxReward fig4Reward = 8 := by
  refine ⟨le_antisymm
      (mvMinReward_le fig4Reward 0 false |>.trans_eq (by norm_num [fig4Reward_apply])) ?_,
    le_antisymm ?_ ((by norm_num [fig4Reward_apply] : (8 : ℝ) = fig4Reward 0 true) ▸
      le_mvMaxReward fig4Reward 0 true)⟩
  · rw [mvMinReward_eq_inf']; exact Finset.le_inf' _ _ fun ⟨s, a⟩ _ ↦ by
      fin_cases s <;> cases a <;> norm_num [fig4Reward_apply]
  · rw [mvMaxReward_eq_sup']; exact Finset.sup'_le _ _ fun ⟨s, a⟩ _ ↦ by
      fin_cases s <;> cases a <;> norm_num [fig4Reward_apply]

private lemma fig4_card_image_means :
    (Finset.image (mvMean isUnichainMDP_fig4Kernel.2.2 fig4Reward) Finset.univ).card = 2 := by
  have himg :
      Finset.image (mvMean isUnichainMDP_fig4Kernel.2.2 fig4Reward) Finset.univ = {4, 6} := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨d, rfl⟩; rw [(fig4_mean_var_obj 0 d).1]; cases d 1 <;> simp
    · rintro (rfl | rfl)
      · exact ⟨fun _ ↦ false, by simpa using (fig4_mean_var_obj 0 (fun _ ↦ false)).1⟩
      · exact ⟨fun _ ↦ true, by simpa using (fig4_mean_var_obj 0 (fun _ ↦ true)).1⟩
  rw [himg]; exact Finset.card_pair (by norm_num)

/-- Optimal auxiliary solver for `fig4Kernel` / `fig4Reward` at `β = 1 / 2` breaking the tie at
`y = 4` in favor of `fun _ ↦ false`. -/
noncomputable def fig4WorstSolver :
    (y : ℝ) → {d : Fin 2 → Bool //
      mvPseudoObj isUnichainMDP_fig4Kernel.2.2 (1 / 2) fig4Reward d y =
        mvPseudoOptVal isUnichainMDP_fig4Kernel.2.2 (1 / 2) fig4Reward y} :=
  fun y ↦ ⟨if y ≤ 4 then (fun _ ↦ false) else (fun _ ↦ true), by
    let hU := isUnichainMDP_fig4Kernel.2.2
    refine le_antisymm ?_ (mvPseudoOptVal_le hU (1 / 2) fig4Reward _ y)
    rw [mvPseudoOptVal_eq_inf']; refine Finset.le_inf' _ _ fun d _ ↦ ?_
    rw [mvPseudoObj_eq, mvPseudoObj_eq]
    have hd := fig4_mean_var_obj (1 / 2) d
    have hf := fig4_mean_var_obj (1 / 2) (fun _ ↦ false)
    have ht := fig4_mean_var_obj (1 / 2) (fun _ ↦ true)
    split_ifs <;> cases hd1 : d 1 <;> simp_all <;> linarith⟩

lemma fig4WorstSolver_coe (y : ℝ) :
    (fig4WorstSolver y).1 = if y ≤ 4 then (fun _ ↦ false) else (fun _ ↦ true) := rfl

private lemma subClosed_split {J : MVInterval} {a b : ℝ} (hab : a ≤ b)
    (hlo : J.lo < a) (hhi : b < J.hi) (J1 J2 : MVInterval)
    (hJ1 : J1.lo = b ∧ J1.hi = J.hi ∧ J1.loClosed = false ∧ J1.hiClosed = J.hiClosed)
    (hJ2 : J2.lo = J.lo ∧ J2.hi = a ∧ J2.loClosed = J.loClosed ∧ J2.hiClosed = false) :
    J.subClosed a b = [J1, J2] := by
  rw [MVInterval.subClosed_def]
  have hcond : a ≤ b ∧ J.lo ≤ b ∧ a ≤ J.hi := ⟨hab, hlo.le.trans hab, hab.trans hhi.le⟩
  split_ifs
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨MVInterval.ext hJ1.1.symm hJ1.2.1.symm hJ1.2.2.1.symm hJ1.2.2.2.symm,
    MVInterval.ext hJ2.1.symm hJ2.2.1.symm hJ2.2.2.1.symm hJ2.2.2.2.symm⟩

private lemma subClosed_eq_nil_of_Icc {J : MVInterval} {a b : ℝ}
    (hlo : a ≤ J.lo) (hhi : J.hi ≤ b) : J.subClosed a b = [] :=
  MVInterval.subClosed_eq_nil_of_subset fun _ hx ↦
    ⟨hlo.trans (J.lo_le_of_mem hx), (J.le_hi_of_mem hx).trans hhi⟩

private lemma subClosed_eq_self_of_hi_open {J : MVInterval} {a b : ℝ}
    (hhi : J.hi ≤ a) (hopen : J.hiClosed = false) : J.subClosed a b = [J] := by
  rw [MVInterval.subClosed_def]
  by_cases hcond : a ≤ b ∧ J.lo ≤ b ∧ a ≤ J.hi
  · have ha : J.hi = a := le_antisymm hhi hcond.2.2
    have hlt : J.lo < a := by
      rcases J.nonempty with h | ⟨_, _, hhc⟩
      · exact ha ▸ h
      · simp [hopen] at hhc
    have hnot : ¬ b < J.hi := not_lt.mpr (ha ▸ hcond.1)
    split_ifs
    simp only [List.nil_append, List.cons.injEq, and_true]
    exact MVInterval.ext rfl ha.symm rfl hopen.symm
  · split_ifs; rfl

private lemma subIic_eq_self_of_le_open {J : MVInterval} {b : ℝ}
    (hle : b ≤ J.lo) (hopen : J.loClosed = false) : J.subIic b = [J] := by
  rw [MVInterval.subIic_def]
  by_cases h1 : b < J.lo
  · split_ifs; rfl
  · have hb : b = J.lo := le_antisymm hle (not_lt.mp h1)
    have h2 : b < J.hi := by
      rcases J.nonempty with h | ⟨_, hlc, _⟩
      · exact hb ▸ h
      · simp [hopen] at hlc
    split_ifs
    simp only [List.cons.injEq, and_true]
    exact MVInterval.ext hb rfl hopen.symm rfl

private lemma subIic_eq_nil_of_hi_le {J : MVInterval} {b : ℝ} (h : J.hi ≤ b) : J.subIic b = [] := by
  rw [MVInterval.subIic_def]; simp [not_lt.mpr (J.lo_le_hi.trans h), not_lt.mpr h]

private lemma fig4_init_intervals :
    (MVDomain.init (mvMinReward fig4Reward) (mvMaxReward fig4Reward)).intervals =
      [MVInterval.closed 0 8 (by norm_num)] := by
  rw [fig4_min_max_reward.1, fig4_min_max_reward.2, MVDomain.init_intervals_of_le (by norm_num)]

private def fig4I0 : MVInterval := MVInterval.closed 0 8 (by norm_num)
private def fig4I48 : MVInterval := ⟨4, 8, false, true, Or.inl (by norm_num)⟩
private def fig4I04 : MVInterval := ⟨0, 4, true, false, Or.inl (by norm_num)⟩
private def fig4I68 : MVInterval := ⟨6, 8, false, true, Or.inl (by norm_num)⟩
private def fig4I46 : MVInterval := ⟨4, 6, false, false, Or.inl (by norm_num)⟩

private lemma fig4_solver_le {y : ℝ} (hy : y ≤ 4) : (fig4WorstSolver y).1 = fun _ ↦ false := by
  rw [fig4WorstSolver_coe]; split_ifs; rfl

private lemma fig4_solver_gt {y : ℝ} (hy : 4 < y) : (fig4WorstSolver y).1 = fun _ ↦ true := by
  rw [fig4WorstSolver_coe]; split_ifs with h <;> first | exact absurd hy (not_lt.mpr h) | rfl

private lemma fig4_stats :
    let hU := isUnichainMDP_fig4Kernel.2.2
    mvMean hU fig4Reward (fun _ ↦ false) = 4 ∧ mvMean hU fig4Reward (fun _ ↦ true) = 6 ∧
      mvVar hU fig4Reward (fun _ ↦ false) = 0 ∧ mvVar hU fig4Reward (fun _ ↦ true) = 0 ∧
      mvObj hU (1 / 2) fig4Reward (fun _ ↦ false) = -4 ∧
      mvObj hU (1 / 2) fig4Reward (fun _ ↦ true) = -6 := by
  have hf := fig4_mean_var_obj (1 / 2) (fun _ ↦ false)
  have ht := fig4_mean_var_obj (1 / 2) (fun _ ↦ true)
  exact ⟨by simpa using hf.1, by simpa using ht.1, by simpa using hf.2.1,
    by simpa using ht.2.1, by simpa using hf.2.2, by simpa using ht.2.2⟩

private lemma fig4_acc_improve (obj : (Fin 2 → Bool) → ℝ) (y : ℝ) {d dstar : Fin 2 → Bool}
    {vstar v : ℝ} (hs : (fig4WorstSolver y).1 = d) (ho : obj d = v) (hlt : v < vstar) :
    mvAlgoStepAcc obj (fig4WorstSolver y).1 (some (dstar, vstar)) = some (d, v) := by
  rw [hs, mvAlgoStepAcc_some, ho]; split_ifs; rfl

private lemma fig4_acc_stay (obj : (Fin 2 → Bool) → ℝ) (y : ℝ) {d dstar : Fin 2 → Bool}
    {vstar v : ℝ} (hs : (fig4WorstSolver y).1 = d) (ho : obj d = v) (hle : vstar ≤ v) :
    mvAlgoStepAcc obj (fig4WorstSolver y).1 (some (dstar, vstar)) = some (dstar, vstar) := by
  rw [hs, mvAlgoStepAcc_some, ho]
  split_ifs with h <;> first | exact absurd h (not_lt.mpr hle) | rfl

private lemma fig4_mid_eq {D : MVDomain} {J : MVInterval} {rest : List MVInterval}
    (hD : D.intervals = J :: rest) {m : ℝ} (hm : (J.lo + J.hi) / 2 = m) : D.firstMidpoint = m := by
  rw [MVDomain.firstMidpoint_of_intervals_eq hD, MVInterval.midpoint_def, hm]

private lemma fig4_D1_eq (y : ℝ) (hy : y = 4) (d : Fin 2 → Bool) (hd : d = fun _ ↦ false)
    {D : MVDomain} (hD : D.intervals = [fig4I0]) :
    (D.shrink y |y - mvMean isUnichainMDP_fig4Kernel.2.2 fig4Reward d|).intervals =
      [fig4I48, fig4I04] := by
  have hm := fig4_stats.1
  rw [MVDomain.shrink_intervals, hy, hd, hm, hD, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, sub_self, abs_zero, sub_zero, add_zero]
  exact subClosed_split le_rfl (by simp [fig4I0]) (by simp [fig4I0]; norm_num)
    fig4I48 fig4I04 (by simp [fig4I48, fig4I0]) (by simp [fig4I04, fig4I0])

/-- **Worst-case `2 * |means| + 1 = 5` witness:** for `fig4Kernel`, `fig4Reward`, and `β = 1 / 2`,
there are `2` distinct policy means `{4, 6}` inside `[mvMinReward, mvMaxReward] = [0, 8]`, and
`mvAlgo1` with `fig4WorstSolver` takes all `5` steps to return `mvOptVal = -6`. -/
theorem fig4_worstCase_witness :
    let hU := isUnichainMDP_fig4Kernel.2.2
    let res := mvAlgo1 hU (by norm_num) fig4Reward fig4WorstSolver
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      (Finset.image (mvMean hU fig4Reward) Finset.univ).card = 2 ∧
      mvMinReward fig4Reward = 0 ∧ mvMaxReward fig4Reward = 8 ∧
      res.steps = 5 ∧ res.bestVal = mvOptVal hU (1 / 2) fig4Reward ∧ res.bestVal = -6 := by
  dsimp only; let hU := isUnichainMDP_fig4Kernel.2.2
  let D0 := MVDomain.init (mvMinReward fig4Reward) (mvMaxReward fig4Reward)
  have hD0 : D0.intervals = [fig4I0] := fig4_init_intervals
  obtain ⟨hm_f, hm_t, _, _, ho_f, ho_t⟩ := fig4_stats
  have hy0 := fig4_mid_eq hD0 (by simp [fig4I0]; norm_num : (fig4I0.lo + fig4I0.hi) / 2 = 4)
  let D1 := D0.shrink D0.firstMidpoint
    |D0.firstMidpoint - mvMean hU fig4Reward (fig4WorstSolver D0.firstMidpoint).1|
  have hD1 : D1.intervals = [fig4I48, fig4I04] :=
    fig4_D1_eq _ hy0 _ (fig4_solver_le hy0.le) hD0
  have hy1 := fig4_mid_eq hD1 (by norm_num [fig4I48] : (fig4I48.lo + fig4I48.hi) / 2 = 6)
  let D2 := D1.shrink D1.firstMidpoint
    |D1.firstMidpoint - mvMean hU fig4Reward (fig4WorstSolver D1.firstMidpoint).1|
  have hD2 : D2.intervals = [fig4I68, fig4I46, fig4I04] := by
    dsimp only [D2]
    rw [MVDomain.shrink_intervals, hy1, fig4_solver_gt (by norm_num), hm_t, hD1,
      List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, sub_self, abs_zero,
      sub_zero, add_zero, subClosed_split le_rfl (by norm_num [fig4I48]) (by norm_num [fig4I48])
        fig4I68 fig4I46 (by simp [fig4I68, fig4I48]) (by simp [fig4I46, fig4I48]),
      subClosed_eq_self_of_hi_open (by norm_num [fig4I04]) rfl]; rfl
  have hy2 := fig4_mid_eq hD2 (by norm_num [fig4I68] : (fig4I68.lo + fig4I68.hi) / 2 = 7)
  let D3 := D2.shrink D2.firstMidpoint
    |D2.firstMidpoint - mvMean hU fig4Reward (fig4WorstSolver D2.firstMidpoint).1|
  have hD3 : D3.intervals = [fig4I46, fig4I04] := by
    dsimp only [D3]
    rw [MVDomain.shrink_intervals, hy2, fig4_solver_gt (by norm_num), hm_t, hD2,
      List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      subClosed_eq_nil_of_Icc (by norm_num [fig4I68]) (by norm_num [fig4I68]),
      subClosed_eq_self_of_hi_open (by norm_num [fig4I46]) rfl,
      subClosed_eq_self_of_hi_open (by norm_num [fig4I04]) rfl]; rfl
  have hy3 := fig4_mid_eq hD3 (by norm_num [fig4I46] : (fig4I46.lo + fig4I46.hi) / 2 = 5)
  let D4 := D3.shrink D3.firstMidpoint
    |D3.firstMidpoint - mvMean hU fig4Reward (fig4WorstSolver D3.firstMidpoint).1|
  have hD4 : D4.intervals = [fig4I04] := by
    dsimp only [D4]
    rw [MVDomain.shrink_intervals, hy3, fig4_solver_gt (by norm_num), hm_t, hD3,
      List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      subClosed_eq_nil_of_Icc (by norm_num [fig4I46]) (by norm_num [fig4I46]),
      subClosed_eq_self_of_hi_open (by norm_num [fig4I04]) rfl]; rfl
  have hy4 := fig4_mid_eq hD4 (by norm_num [fig4I04] : (fig4I04.lo + fig4I04.hi) / 2 = 2)
  let D5 := D4.shrink D4.firstMidpoint
    |D4.firstMidpoint - mvMean hU fig4Reward (fig4WorstSolver D4.firstMidpoint).1|
  have hD5 : D5.intervals = [] := by
    dsimp only [D5]
    rw [MVDomain.shrink_intervals, hy4, fig4_solver_le (by norm_num), hm_f, hD4,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact subClosed_eq_nil_of_Icc (by norm_num [fig4I04]) (by norm_num [fig4I04])
  let obj := mvGenObj hU (1 / 2) 1 fig4Reward
  have hs0 : mvAlgoStepAcc obj (fig4WorstSolver D0.firstMidpoint).1 none =
      some (fun _ ↦ false, -4) := by
    rw [hy0, fig4_solver_le le_rfl, mvAlgoStepAcc_none]; dsimp only [obj]
    rw [mvGenObj_one_right, ho_f]
  have hs1 := fig4_acc_improve obj D1.firstMidpoint (dstar := fun _ ↦ false) (vstar := -4) (v := -6)
    (fig4_solver_gt (by rw [hy1]; norm_num)) (by dsimp only [obj]; rw [mvGenObj_one_right, ho_t])
    (by norm_num)
  have hs2 := fig4_acc_stay obj D2.firstMidpoint (dstar := fun _ ↦ true) (vstar := -6) (v := -6)
    (fig4_solver_gt (by rw [hy2]; norm_num)) (by dsimp only [obj]; rw [mvGenObj_one_right, ho_t])
    le_rfl
  have hs3 := fig4_acc_stay obj D3.firstMidpoint (dstar := fun _ ↦ true) (vstar := -6) (v := -6)
    (fig4_solver_gt (by rw [hy3]; norm_num)) (by dsimp only [obj]; rw [mvGenObj_one_right, ho_t])
    le_rfl
  have hs4 := fig4_acc_stay obj D4.firstMidpoint (dstar := fun _ ↦ true) (vstar := -6) (v := -4)
    (fig4_solver_le (by rw [hy4]; norm_num)) (by dsimp only [obj]; rw [mvGenObj_one_right, ho_f])
    (by norm_num)
  have hres : mvAlgo1 hU (by norm_num) fig4Reward fig4WorstSolver = ⟨5, fun _ ↦ true, -6⟩ := by
    change (mvDomainShrinkLoop _ _ _ _ _ _ _ D0 none _).1 = _
    rw [mvDomainShrinkLoop_val_step (by rw [hD0]; simp) rfl hs0.symm]; dsimp only
    rw [mvDomainShrinkLoop_val_step (by rw [hD1]; simp) rfl hs1.symm]; dsimp only
    rw [mvDomainShrinkLoop_val_step (by rw [hD2]; simp) rfl hs2.symm]; dsimp only
    rw [mvDomainShrinkLoop_val_step (by rw [hD3]; simp) rfl hs3.symm]; dsimp only
    rw [mvDomainShrinkLoop_val_step (by rw [hD4]; simp) rfl hs4.symm]; dsimp only
    rw [mvDomainShrinkLoop_val_of_nil hD5]
  have hcorr := mvAlgo1_correct hU (by norm_num : (0 : ℝ) ≤ 1 / 2) fig4Reward fig4WorstSolver
  exact ⟨inferInstance, inferInstance, fig4_card_image_means, fig4_min_max_reward.1,
    fig4_min_max_reward.2, by rw [hres], hcorr.2.1, by rw [hres]⟩

/-- **Strict speedup witness for `mvAlgo1Plus`:** on `fig4Kernel`, `fig4Reward`, `β = 1 / 2`, and
`fig4WorstSolver`, `mvAlgo1Plus` terminates in `3` iterations (`3 < 5`) with `mvOptVal = -6`. -/
theorem fig4_algo1Plus_speedup_witness :
    let hU := isUnichainMDP_fig4Kernel.2.2
    let res := mvAlgo1Plus hU (by norm_num) fig4Reward fig4WorstSolver
    let res1 := mvAlgo1 hU (by norm_num) fig4Reward fig4WorstSolver
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      res.steps = 3 ∧ res.steps < res1.steps ∧
      res.bestVal = mvOptVal hU (1 / 2) fig4Reward ∧ res.bestVal = -6 := by
  dsimp only; let hU := isUnichainMDP_fig4Kernel.2.2
  let D0 := MVDomain.init (mvMinReward fig4Reward) (mvMaxReward fig4Reward)
  have hD0 : D0.intervals = [fig4I0] := fig4_init_intervals
  obtain ⟨hm_f, hm_t, hv_f, hv_t, ho_f, ho_t⟩ := fig4_stats
  let stepFn := fun (y : ℝ) (d : Fin 2 → Bool) (D : MVDomain) ↦
    (D.shrink y |y - mvMean hU fig4Reward d|).shrinkLeft
      (mvMean hU fig4Reward d - (1 / 2 : ℝ) * mvVar hU fig4Reward d)
  have hy0 := fig4_mid_eq hD0 (by simp [fig4I0]; norm_num : (fig4I0.lo + fig4I0.hi) / 2 = 4)
  let P1 := stepFn D0.firstMidpoint (fig4WorstSolver D0.firstMidpoint).1 D0
  have hP1 : P1.intervals = [fig4I48] := by
    dsimp only [P1, stepFn]
    rw [MVDomain.shrinkLeft_intervals, fig4_D1_eq _ hy0 _ (fig4_solver_le hy0.le) hD0, hy0,
      fig4_solver_le le_rfl, hm_f, hv_f, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, mul_zero, sub_zero,
      subIic_eq_self_of_le_open (by norm_num [fig4I48]) rfl,
      subIic_eq_nil_of_hi_le (by norm_num [fig4I04])]; rfl
  have hy1 := fig4_mid_eq hP1 (by norm_num [fig4I48] : (fig4I48.lo + fig4I48.hi) / 2 = 6)
  let P2 := stepFn P1.firstMidpoint (fig4WorstSolver P1.firstMidpoint).1 P1
  have hP2 : P2.intervals = [fig4I68] := by
    dsimp only [P2, stepFn]
    rw [MVDomain.shrinkLeft_intervals, MVDomain.shrink_intervals, hy1, fig4_solver_gt (by norm_num),
      hm_t, hv_t, hP1, sub_self, abs_zero, sub_zero, add_zero]
    have hs : fig4I48.subClosed 6 6 = [fig4I68, fig4I46] :=
      subClosed_split le_rfl (by norm_num [fig4I48]) (by norm_num [fig4I48]) fig4I68
        fig4I46 (by simp [fig4I68, fig4I48]) (by simp [fig4I46, fig4I48])
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hs, mul_zero, sub_zero]
    rw [subIic_eq_self_of_le_open (by norm_num [fig4I68]) rfl,
      subIic_eq_nil_of_hi_le (by norm_num [fig4I46])]; rfl
  have hy2 := fig4_mid_eq hP2 (by norm_num [fig4I68] : (fig4I68.lo + fig4I68.hi) / 2 = 7)
  let P3 := stepFn P2.firstMidpoint (fig4WorstSolver P2.firstMidpoint).1 P2
  have hP3 : P3.intervals = [] := by
    dsimp only [P3, stepFn]
    rw [MVDomain.shrinkLeft_intervals, MVDomain.shrink_intervals, hy2, fig4_solver_gt (by norm_num),
      hm_t, hv_t, hP2]
    have hs : fig4I68.subClosed (7 - |7 - 6|) (7 + |7 - 6|) = [] :=
      subClosed_eq_nil_of_Icc (by norm_num [fig4I68]) (by norm_num [fig4I68])
    simp [hs]
  have hs0 : mvAlgoStepAcc (mvObj hU (1 / 2) fig4Reward)
      (fig4WorstSolver D0.firstMidpoint).1 none = some (fun _ ↦ false, -4) := by
    rw [hy0, fig4_solver_le le_rfl, mvAlgoStepAcc_none, ho_f]
  have hs1 := fig4_acc_improve (mvObj hU (1 / 2) fig4Reward) P1.firstMidpoint
    (dstar := fun _ ↦ false) (vstar := -4) (fig4_solver_gt (by rw [hy1]; norm_num))
    ho_t (by norm_num)
  have hs2 := fig4_acc_stay (mvObj hU (1 / 2) fig4Reward) P2.firstMidpoint
    (dstar := fun _ ↦ true) (vstar := -6) (fig4_solver_gt (by rw [hy2]; norm_num)) ho_t le_rfl
  have hres : mvAlgo1Plus hU (by norm_num) fig4Reward fig4WorstSolver = ⟨3, fun _ ↦ true, -6⟩ := by
    change (mvDomainShrinkLoop _ _ _ _ _ _ _ D0 none _).1 = _
    rw [mvDomainShrinkLoop_val_step (by rw [hD0]; simp) rfl hs0.symm]; dsimp only
    rw [mvDomainShrinkLoop_val_step (by rw [hP1]; simp) rfl hs1.symm]; dsimp only
    rw [mvDomainShrinkLoop_val_step (by rw [hP2]; simp) rfl hs2.symm]; dsimp only
    rw [mvDomainShrinkLoop_val_of_nil hP3]
  have hcorr := mvAlgo1Plus_correct hU (by norm_num : (0 : ℝ) ≤ 1 / 2) fig4Reward fig4WorstSolver
  have h5 := fig4_worstCase_witness.2.2.2.2.2.1
  exact ⟨inferInstance, inferInstance, by rw [hres], by rw [hres, h5]; norm_num, hcorr.2.1,
    by rw [hres]⟩

private lemma negMvMDP_stationary_det (d : Fin 2 → Bool) :
    policyStationary (isUnichainMDP_negMvMDP.2.2.isUnichain_deterministic d) =
      fun s : Fin 2 ↦ if s = 0 then (1 : ℝ) else 0 := by
  let hPd := isUnichainMDP_negMvMDP.2.2.isUnichain_deterministic d
  let ν : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 else 0
  have hp : IsProbDist ν := isProbDist_iff.mpr
    ⟨fun s ↦ by fin_cases s <;> norm_num [ν], by norm_num [ν, Fin.sum_univ_two]⟩
  have hs : IsStationaryMeasure
      (mdpPolicyTransitionMatrix negMvMDP (deterministicPolicyMatrix d)) ν := by
    rw [isStationaryMeasure_iff]; ext j; rw [Matrix.vecMul, dotProduct]
    fin_cases j <;> simp [ν, negMvMDP_apply]
  exact (eq_policyStationary hPd hp hs).symm

/-- **Sharpness witness (`β = -1 < 0`) on `negMvMDP` / `negMvReward`:** for `β < 0`,
`mvPseudoOptVal` is unbounded below, `uniformPolicyMatrix` beats every deterministic policy
(`-6 < -4`), and square-area policy dominance fails (`d₀ ≡ false` solves the auxiliary problem at
`y = 5` and `μ^{d₁} = 4 ∈ [0, 10]`, yet `mvObj (-1) d₁ < mvObj (-1) d₀`). -/
theorem negMvMDP_algo1_sharpness_witness :
    let hU := isUnichainMDP_negMvMDP.2.2
    let hPπ := hU.isUnichain_stochastic (isStochasticMatrix_uniformPolicyMatrix :
      IsStochasticMatrix uniformPolicyMatrix)
    let d0 : Fin 2 → Bool := fun _ ↦ false
    let d1 : Fin 2 → Bool := fun _ ↦ true
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      ¬ BddBelow (Set.range (mvPseudoOptVal hU (-1) negMvReward)) ∧
      (∀ d : Fin 2 → Bool, mvStochObj (-1) negMvReward hPπ < mvObj hU (-1) negMvReward d) ∧
      mvPseudoObj hU (-1) negMvReward d0 5 = mvPseudoOptVal hU (-1) negMvReward 5 ∧
      mvMean hU negMvReward d1 ∈
        Set.Icc (5 - |5 - mvMean hU negMvReward d0|) (5 + |5 - mvMean hU negMvReward d0|) ∧
      mvObj hU (-1) negMvReward d1 < mvObj hU (-1) negMvReward d0 := by
  dsimp only; let hU := isUnichainMDP_negMvMDP.2.2
  let d0 : Fin 2 → Bool := fun _ ↦ false; let d1 : Fin 2 → Bool := fun _ ↦ true
  have hw := negMvMDP_sharpness_witness
  have hdet (d : Fin 2 → Bool) : mvMean hU negMvReward d = (if d 0 then 4 else 0) ∧
      mvObj hU (-1) negMvReward d = (if d 0 then -4 else 0) := by
    have hm : mvMean hU negMvReward d = if d 0 then 4 else 0 := by
      rw [mvMean_eq_sum, negMvMDP_stationary_det d]
      cases hd0 : d 0 <;> norm_num [Fin.sum_univ_two, negMvReward_apply, hd0]
    have hv : mvVar hU negMvReward d = 0 := by
      rw [mvVar_eq_sum, negMvMDP_stationary_det d, hm]
      cases hd0 : d 0 <;> norm_num [Fin.sum_univ_two, negMvReward_apply, hd0]
    refine ⟨hm, ?_⟩; rw [mvObj_eq_sub, hm, hv]; cases d 0 <;> norm_num
  have hps5 : mvPseudoObj hU (-1) negMvReward d0 5 = mvPseudoOptVal hU (-1) negMvReward 5 := by
    refine le_antisymm ?_ (mvPseudoOptVal_le hU (-1) negMvReward d0 5)
    rw [mvPseudoOptVal_eq_inf']; refine Finset.le_inf' _ _ fun d _ ↦ ?_
    rw [mvPseudoObj_eq, mvPseudoObj_eq, (hdet d0).1, (hdet d0).2, (hdet d).1, (hdet d).2]
    cases d 0 <;> norm_num [d0]
  have hIcc : mvMean hU negMvReward d1 ∈
      Set.Icc (5 - |5 - mvMean hU negMvReward d0|) (5 + |5 - mvMean hU negMvReward d0|) := by
    rw [(hdet d0).1, (hdet d1).1]; norm_num [d0, d1]
  have hlt_obj : mvObj hU (-1) negMvReward d1 < mvObj hU (-1) negMvReward d0 := by
    rw [(hdet d0).2, (hdet d1).2]; norm_num [d0, d1]
  refine ⟨inferInstance, inferInstance, hw.2.2.1, fun d ↦ ?_, hps5, hIcc, hlt_obj⟩
  exact hw.2.2.2.2.2.trans_le (hw.2.2.2.1 ▸ mvOptVal_le hU (-1) negMvReward d)

/-- **Positive `posMvMDP` global algorithm witness (`β = 1 / 4`):** both `mvAlgo1` and
`mvAlgo1Plus` with `mvPseudoGreedySolver` recover `mvOptVal = -16 / 9` on `posMvMDP`. -/
theorem posMvMDP_algo1_witness :
    let hU := isUnichainMDP_posMvMDP.2.2
    let solve := mvPseudoGreedySolver hU (1 / 4) posMvReward
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      (mvAlgo1 hU (by norm_num) posMvReward solve).bestVal = -(16 / 9) ∧
      (mvAlgo1 hU (by norm_num) posMvReward solve).bestVal = mvOptVal hU (1 / 4) posMvReward ∧
      (mvAlgo1Plus hU (by norm_num) posMvReward solve).bestVal = -(16 / 9) ∧
      (mvAlgo1Plus hU (by norm_num) posMvReward solve).bestVal =
        mvOptVal hU (1 / 4) posMvReward := by
  dsimp only; let hU := isUnichainMDP_posMvMDP.2.2
  let solve := mvPseudoGreedySolver hU (1 / 4) posMvReward
  have hopt := posMvMDP_witness.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 := (mvAlgo1_correct hU (by norm_num : (0 : ℝ) ≤ 1 / 4) posMvReward solve).2.1
  have h2 := (mvAlgo1Plus_correct hU (by norm_num : (0 : ℝ) ≤ 1 / 4) posMvReward solve).2.1
  exact ⟨inferInstance, inferInstance, h1.trans hopt, h1, h2.trans hopt, h2⟩

end Witnesses

end Papers.arxiv_2302_13710
