module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binghui Peng, Aviad Rubinstein, "Fast swap
   regret minimization and applications to approximate correlated equilibria", arXiv:2310.19647,
   https://arxiv.org/abs/2310.19647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Strategic.Correlated
public import CslibFrontier.GameTheory.Strategic.NoRegret
public import CslibFrontier.MachineLearning.OnlineLearning.Hedge
public import CslibFrontier.MachineLearning.OnlineLearning.LowerBounds
public import CslibFrontier.MachineLearning.OnlineLearning.RegretMatching
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Online Learning, Swap Regret, Correlated Equilibria, and MWU

This module formalizes Section 2 (`sec:pre`) of Binghui Peng and Aviad Rubinstein,
*Fast swap regret minimization and applications to approximate correlated equilibria*
(`arXiv:2310.19647`), building directly on upstream `CslibFrontier` online-learning and
strategic-game definitions.

## Main definitions

* `Papers.arxiv_2310_19647.externalRegretAt`, `Papers.arxiv_2310_19647.externalRegret`:
  reward-form external regret (`sec:pre`, §2.1).
* `Papers.arxiv_2310_19647.swapRegretAt`, `Papers.arxiv_2310_19647.swapRegret`:
  reward-form swap regret (`eq:swap-def`, §2.1, Appendix A).
* `Papers.arxiv_2310_19647.IsCausalOnlineAlg`, `Papers.arxiv_2310_19647.adaptiveReward`:
  causal online learning algorithms and strong adaptive adversary interaction (`sec:pre`, Remark).
* `Papers.arxiv_2310_19647.NormalFormGame`, `Papers.arxiv_2310_19647.IsApproxCE`:
  multi-player normal-form utility games and `ε`-approximate correlated equilibria (§2.2),
  bridging directly to `Cslib.GameTheory.CostGame.IsApproxCorrelatedEquilibrium`.
* `Papers.arxiv_2310_19647.mwuProb`, `Papers.arxiv_2310_19647.mwuTunedRate`:
  Multiplicative Weights Update in reward form (`algo:mwu`).

## Main results

* `Papers.arxiv_2310_19647.timeAverage_productDist_isApproxCE_of_swapRegret_le`:
  Lemma `lem:uncouple1` — bounded per-player swap regret implies the empirical distribution is
  an `(R / T)`-correlated equilibrium.
* `Papers.arxiv_2310_19647.mwu_externalRegret_le_eta`,
  `Papers.arxiv_2310_19647.mwu_externalRegret_le_tuned`:
  Lemma `lem:mwu` — external regret guarantee `log n / η + η T B^2 ≤ 2 B √(T log n)` for MWU
  against any `[0, B]`-bounded reward sequence (hence against a strong adaptive adversary).
-/

public section

namespace Papers.arxiv_2310_19647

open Finset Function Real
open Cslib.GameTheory
open Cslib.MachineLearning.OnlineLearning

/-! ### Section 2.1: Online Learning, External Regret, and Swap Regret -/

section Regret

variable {ι : Type*} [Fintype ι]

/-- Reward-form external regret against a fixed action `iStar` over `T` rounds. -/
def externalRegretAt (p r : ℕ → ι → ℝ) (T : ℕ) (iStar : ι) : ℝ :=
  ∑ t ∈ range T, r t iStar - ∑ t ∈ range T, ∑ i, p t i * r t i

/-- Formula for `externalRegretAt` as a difference of cumulative sums. -/
theorem externalRegretAt_eq_sub (p r : ℕ → ι → ℝ) (T : ℕ) (iStar : ι) :
    externalRegretAt p r T iStar =
      ∑ t ∈ range T, r t iStar - ∑ t ∈ range T, ∑ i, p t i * r t i := by
  rw [externalRegretAt]

/-- Reward-form external regret matches `Cslib`'s loss-form `externalRegretOf` on negated
rewards. -/
theorem externalRegretAt_eq_experts (p r : ℕ → ι → ℝ) (T : ℕ) (iStar : ι) :
    externalRegretAt p r T iStar = Experts.externalRegretOf p (fun t i ↦ -r t i) T iStar := by
  simp only [externalRegretAt, Experts.externalRegretOf, mul_neg, sum_neg_distrib,
    sum_sub_distrib]
  ring

/-- Reward-form external regret over `T` rounds: `max_{i* ∈ ι} ∑_{t < T} r_t(i*) - ∑ ⟨p_t, r_t⟩`.
-/
noncomputable def externalRegret [Nonempty ι] (p r : ℕ → ι → ℝ) (T : ℕ) : ℝ :=
  univ.sup' univ_nonempty fun iStar ↦ externalRegretAt p r T iStar

/-- External regret against a specific action is bounded by `externalRegret`. -/
theorem externalRegretAt_le_externalRegret [Nonempty ι] (p r : ℕ → ι → ℝ) (T : ℕ) (iStar : ι) :
    externalRegretAt p r T iStar ≤ externalRegret p r T :=
  le_sup' (fun j ↦ externalRegretAt p r T j) (mem_univ iStar)

/-- Upper bound characterization of `externalRegret`. -/
theorem externalRegret_le_iff [Nonempty ι] {p r : ℕ → ι → ℝ} {T : ℕ} {R : ℝ} :
    externalRegret p r T ≤ R ↔ ∀ iStar : ι, externalRegretAt p r T iStar ≤ R := by
  simp only [externalRegret, sup'_le_iff, mem_univ, forall_const]

/-- Reward-form swap regret against a fixed swap function `φ : ι → ι` over `T` rounds
(`eq:swap-def`). -/
def swapRegretAt (p r : ℕ → ι → ℝ) (T : ℕ) (φ : ι → ι) : ℝ :=
  ∑ t ∈ range T, ∑ i, p t i * r t (φ i) - ∑ t ∈ range T, ∑ i, p t i * r t i

/-- Formula for `swapRegretAt` as a difference of cumulative sums. -/
theorem swapRegretAt_eq_sub (p r : ℕ → ι → ℝ) (T : ℕ) (φ : ι → ι) :
    swapRegretAt p r T φ =
      ∑ t ∈ range T, ∑ i, p t i * r t (φ i) - ∑ t ∈ range T, ∑ i, p t i * r t i := by
  rw [swapRegretAt]

/-- Reward-form swap regret matches `Cslib`'s loss-form `swapRegretOf` on negated rewards. -/
theorem swapRegretAt_eq_experts (p r : ℕ → ι → ℝ) (T : ℕ) (φ : ι → ι) :
    swapRegretAt p r T φ = Experts.swapRegretOf p (fun t i ↦ -r t i) T φ := by
  simp only [swapRegretAt, Experts.swapRegretOf, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ ↦ sum_congr rfl fun i _ ↦ ?_
  ring

/-- Per-round difference form of `swapRegretAt`. -/
theorem swapRegretAt_eq_sum_sub (p r : ℕ → ι → ℝ) (T : ℕ) (φ : ι → ι) :
    swapRegretAt p r T φ = ∑ t ∈ range T, ∑ i, p t i * (r t (φ i) - r t i) := by
  simp only [swapRegretAt, ← sum_sub_distrib, ← mul_sub]

/-- Action-factored form of `swapRegretAt` (Appendix A of `arXiv:2310.19647`). -/
theorem swapRegretAt_eq_sum_action (p r : ℕ → ι → ℝ) (T : ℕ) (φ : ι → ι) :
    swapRegretAt p r T φ = ∑ i, ∑ t ∈ range T, p t i * (r t (φ i) - r t i) := by
  rw [swapRegretAt_eq_sum_sub, sum_comm]

@[simp]
theorem swapRegretAt_id (p r : ℕ → ι → ℝ) (T : ℕ) : swapRegretAt p r T id = 0 := by
  simp [swapRegretAt]

/-- Swap regret against a constant swap function equals external regret when each `p t` sums to
`1`. -/
theorem swapRegretAt_const {p r : ℕ → ι → ℝ} {T : ℕ} (hp : ∀ t < T, ∑ i, p t i = 1) (iStar : ι) :
    swapRegretAt p r T (fun _ ↦ iStar) = externalRegretAt p r T iStar := by
  rw [swapRegretAt_eq_experts, externalRegretAt_eq_experts]
  exact Experts.swapRegretOf_const hp iStar

/-- Swap regret is invariant under shifting all rewards in round `t` by a constant `c t`. -/
theorem swapRegretAt_add_const (p r : ℕ → ι → ℝ) (c : ℕ → ℝ) (T : ℕ) (φ : ι → ι) :
    swapRegretAt p (fun t i ↦ r t i + c t) T φ = swapRegretAt p r T φ := by
  simp only [swapRegretAt_eq_sum_sub, add_sub_add_right_eq_sub]

/-- Swap regret scales linearly with reward scaling. -/
theorem swapRegretAt_mul_const (p r : ℕ → ι → ℝ) (c : ℝ) (T : ℕ) (φ : ι → ι) :
    swapRegretAt p (fun t i ↦ c * r t i) T φ = c * swapRegretAt p r T φ := by
  simp only [swapRegretAt_eq_sum_sub, mul_sum]
  refine sum_congr rfl fun t _ ↦ sum_congr rfl fun i _ ↦ ?_
  ring

/-- Reward-form swap regret over `T` rounds (`eq:swap-def`, equivalently Appendix A):
`∑_{i ∈ ι} max_{j ∈ ι} ∑_{t < T} p_t(i) (r_t(j) - r_t(i))`. -/
noncomputable def swapRegret [Nonempty ι] (p r : ℕ → ι → ℝ) (T : ℕ) : ℝ :=
  ∑ i, univ.sup' univ_nonempty fun j ↦ ∑ t ∈ range T, p t i * (r t j - r t i)

/-- Swap regret against any fixed swap function `φ` is bounded by `swapRegret`. -/
theorem swapRegretAt_le_swapRegret [Nonempty ι] (p r : ℕ → ι → ℝ) (T : ℕ) (φ : ι → ι) :
    swapRegretAt p r T φ ≤ swapRegret p r T := by
  rw [swapRegretAt_eq_sum_action, swapRegret]
  exact sum_le_sum fun i _ ↦
    le_sup' (fun j ↦ ∑ t ∈ range T, p t i * (r t j - r t i)) (mem_univ (φ i))

/-- There exists an optimal swap function achieving `swapRegret`. -/
theorem exists_swapRegretAt_eq_swapRegret [Nonempty ι] (p r : ℕ → ι → ℝ) (T : ℕ) :
    ∃ φ : ι → ι, swapRegretAt p r T φ = swapRegret p r T := by
  have h : ∀ i : ι, ∃ j : ι,
      (∑ t ∈ range T, p t i * (r t j - r t i)) =
        univ.sup' univ_nonempty fun k ↦ ∑ t ∈ range T, p t i * (r t k - r t i) := fun i ↦ by
    obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' univ_nonempty
      (fun k ↦ ∑ t ∈ range T, p t i * (r t k - r t i))
    exact ⟨j, hj.symm⟩
  choose φ hφ using h
  refine ⟨φ, ?_⟩
  rw [swapRegretAt_eq_sum_action, swapRegret]
  exact sum_congr rfl fun i _ ↦ hφ i

/-- Upper bound characterization of `swapRegret`: `swapRegret ≤ R` iff every swap function
achieves at most `R`. -/
theorem swapRegret_le_iff [Nonempty ι] {p r : ℕ → ι → ℝ} {T : ℕ} {R : ℝ} :
    swapRegret p r T ≤ R ↔ ∀ φ : ι → ι, swapRegretAt p r T φ ≤ R := by
  refine ⟨fun h φ ↦ (swapRegretAt_le_swapRegret p r T φ).trans h, fun h ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := exists_swapRegretAt_eq_swapRegret p r T
  exact hφ ▸ h φ

/-- Equivalence between `swapRegret` and the explicit maximum over all swap functions
`φ : ι → ι` (`eq:swap-def`, Appendix A). -/
theorem swapRegret_eq_sup'_swapFun [Nonempty ι] [DecidableEq ι] (p r : ℕ → ι → ℝ) (T : ℕ) :
    swapRegret p r T = univ.sup' univ_nonempty fun φ : ι → ι ↦ swapRegretAt p r T φ := by
  apply le_antisymm
  · obtain ⟨φ, hφ⟩ := exists_swapRegretAt_eq_swapRegret p r T
    rw [← hφ]
    exact le_sup' (fun ψ : ι → ι ↦ swapRegretAt p r T ψ) (mem_univ φ)
  · rw [sup'_le_iff]
    intro φ _
    exact swapRegretAt_le_swapRegret p r T φ

/-- Swap regret depends only on rounds `< T`. -/
theorem swapRegret_congr [Nonempty ι] {p p' r r' : ℕ → ι → ℝ} {T : ℕ}
    (hp : ∀ t < T, p t = p' t) (hr : ∀ t < T, r t = r' t) :
    swapRegret p r T = swapRegret p' r' T := by
  unfold swapRegret
  refine sum_congr rfl fun i _ ↦ congrArg (univ.sup' univ_nonempty) ?_
  funext j
  exact sum_congr rfl fun t ht ↦ by rw [hp t (mem_range.mp ht), hr t (mem_range.mp ht)]

/-- Swap regret is always nonnegative (comparing against `id`). -/
theorem swapRegret_nonneg [Nonempty ι] (p r : ℕ → ι → ℝ) (T : ℕ) :
    0 ≤ swapRegret p r T := by
  simpa only [swapRegretAt_id] using swapRegretAt_le_swapRegret p r T id

/-- External regret is bounded above by swap regret when each `p t` sums to `1`. -/
theorem externalRegret_le_swapRegret [Nonempty ι] {p r : ℕ → ι → ℝ} {T : ℕ}
    (hp : ∀ t < T, ∑ i, p t i = 1) :
    externalRegret p r T ≤ swapRegret p r T := by
  rw [externalRegret_le_iff]
  intro iStar
  rw [← swapRegretAt_const hp iStar]
  exact swapRegretAt_le_swapRegret p r T (fun _ ↦ iStar)

/-- Swap regret is invariant under per-round constant reward shifts. -/
theorem swapRegret_add_const [Nonempty ι] (p r : ℕ → ι → ℝ) (c : ℕ → ℝ) (T : ℕ) :
    swapRegret p (fun t i ↦ r t i + c t) T = swapRegret p r T := by
  apply le_antisymm <;> rw [swapRegret_le_iff] <;> intro φ
  · rw [swapRegretAt_add_const]
    exact swapRegretAt_le_swapRegret p r T φ
  · rw [← swapRegretAt_add_const p r c T φ]
    exact swapRegretAt_le_swapRegret p (fun t i ↦ r t i + c t) T φ

/-- Swap regret scales linearly under nonnegative reward scaling. -/
theorem swapRegret_mul_const [Nonempty ι] (p r : ℕ → ι → ℝ) {c : ℝ} (hc : 0 ≤ c) (T : ℕ) :
    swapRegret p (fun t i ↦ c * r t i) T = c * swapRegret p r T := by
  apply le_antisymm
  · rw [swapRegret_le_iff]
    intro φ
    rw [swapRegretAt_mul_const]
    exact mul_le_mul_of_nonneg_left (swapRegretAt_le_swapRegret p r T φ) hc
  · obtain ⟨φ, hφ⟩ := exists_swapRegretAt_eq_swapRegret p r T
    rw [← hφ, ← swapRegretAt_mul_const]
    exact swapRegretAt_le_swapRegret p (fun t i ↦ c * r t i) T φ

/-- Subadditivity of swap regret over two consecutive horizon blocks `[0, T₁)` and
`[T₁, T₁ + T₂)`. -/
theorem swapRegret_add_le [Nonempty ι] (p r : ℕ → ι → ℝ) (T₁ T₂ : ℕ) :
    swapRegret p r (T₁ + T₂) ≤
      swapRegret p r T₁ + swapRegret (fun t ↦ p (T₁ + t)) (fun t ↦ r (T₁ + t)) T₂ := by
  rw [swapRegret_le_iff]
  intro φ
  have hsplit : swapRegretAt p r (T₁ + T₂) φ =
      swapRegretAt p r T₁ φ + swapRegretAt (fun t ↦ p (T₁ + t)) (fun t ↦ r (T₁ + t)) T₂ φ := by
    simp only [swapRegretAt_eq_sum_sub, sum_range_add]
  rw [hsplit]
  exact add_le_add (swapRegretAt_le_swapRegret p r T₁ φ)
    (swapRegretAt_le_swapRegret (fun t ↦ p (T₁ + t)) (fun t ↦ r (T₁ + t)) T₂ φ)

/-- Subadditivity of swap regret across `m` consecutive blocks of length `T`. -/
theorem swapRegret_mul_le [Nonempty ι] (p r : ℕ → ι → ℝ) (m T : ℕ) :
    swapRegret p r (m * T) ≤
      ∑ b ∈ range m, swapRegret (fun t ↦ p (b * T + t)) (fun t ↦ r (b * T + t)) T := by
  induction m with
  | zero =>
    simp only [zero_mul, range_zero, sum_empty]
    rw [swapRegret_le_iff]
    intro φ
    simp [swapRegretAt]
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_succ]
    exact (swapRegret_add_le p r (m * T) T).trans (add_le_add ih le_rfl)

end Regret

/-! ### Causal Online Algorithms and Strong Adaptive Adversaries -/

section OnlineAlg

variable {ι : Type*} [Fintype ι]

/-- A causal online learning algorithm on `[0, B]`-bounded reward sequences: in round `t`, after
any `[0, B]`-valued reward history `r 0, …, r (t - 1)`, `alg r t` is a probability distribution
on `ι` depending only on rounds strictly before `t`. -/
structure IsCausalOnlineAlg (B : ℝ) (alg : (ℕ → ι → ℝ) → ℕ → ι → ℝ) : Prop where
  /-- Probabilities are nonnegative after any `[0, B]`-valued history. -/
  nonneg : ∀ {r : ℕ → ι → ℝ} {t : ℕ},
    (∀ s < t, ∀ i, r s i ∈ Set.Icc (0 : ℝ) B) → ∀ i, 0 ≤ alg r t i
  /-- Probabilities sum to `1` after any `[0, B]`-valued history. -/
  sum_eq_one : ∀ {r : ℕ → ι → ℝ} {t : ℕ},
    (∀ s < t, ∀ i, r s i ∈ Set.Icc (0 : ℝ) B) → ∑ i, alg r t i = 1
  /-- Round-`t` distribution depends only on rounds `< t` for `[0, B]`-valued histories. -/
  congr : ∀ {r r' : ℕ → ι → ℝ} {t : ℕ},
    (∀ s < t, ∀ i, r s i ∈ Set.Icc (0 : ℝ) B) → (∀ s < t, r s = r' s) → alg r t = alg r' t

/-- Bridge to `Cslib.MachineLearning.OnlineLearning.Experts.IsOnlineAlgorithm` when `B = 1`
(under `ℓ t i = 1 - r t i`). -/
theorem IsCausalOnlineAlg.toLossOnlineAlg {alg : (ℕ → ι → ℝ) → ℕ → ι → ℝ}
    (halg : IsCausalOnlineAlg 1 alg) :
    Experts.IsOnlineAlgorithm (fun ℓ ↦ alg (fun t i ↦ 1 - ℓ t i)) where
  nonneg hℓ i := halg.nonneg (fun s hs j ↦ ⟨by linarith [(hℓ s hs j).2],
    by linarith [(hℓ s hs j).1]⟩) i
  sum_eq_one hℓ := halg.sum_eq_one (fun s hs j ↦ ⟨by linarith [(hℓ s hs j).2],
    by linarith [(hℓ s hs j).1]⟩)
  congr hℓ hEq := halg.congr (fun s hs j ↦ ⟨by linarith [(hℓ s hs j).2],
    by linarith [(hℓ s hs j).1]⟩) fun s hs ↦ by funext j; rw [hEq s hs]

/-- Bridge from `Cslib.MachineLearning.OnlineLearning.Experts.IsOnlineAlgorithm` to
`IsCausalOnlineAlg 1` via `ℓ t i = 1 - r t i`. -/
theorem isCausalOnlineAlg_of_lossOnlineAlg {H : (ℕ → ι → ℝ) → ℕ → ι → ℝ}
    (hH : Experts.IsOnlineAlgorithm H) :
    IsCausalOnlineAlg 1 (fun r ↦ H (fun t i ↦ 1 - r t i)) where
  nonneg hr i := hH.nonneg (fun s hs j ↦ ⟨by linarith [(hr s hs j).2],
    by linarith [(hr s hs j).1]⟩) i
  sum_eq_one hr := hH.sum_eq_one (fun s hs j ↦ ⟨by linarith [(hr s hs j).2],
    by linarith [(hr s hs j).1]⟩)
  congr hr hEq := hH.congr (fun s hs j ↦ ⟨by linarith [(hr s hs j).2],
    by linarith [(hr s hs j).1]⟩) fun s hs ↦ by funext j; rw [hEq s hs]

/-- Strong adaptive adversary interaction (`sec:pre`, Remark): at round `t`, the adversary observes
the past reward history and the algorithm's current mixed strategy `p_t`, then chooses reward
vector `adv t hist p_t`. -/
noncomputable def adaptiveReward (alg : (ℕ → ι → ℝ) → ℕ → ι → ℝ)
    (adv : ∀ t : ℕ, (∀ s < t, ι → ℝ) → (ι → ℝ) → ι → ℝ) : ℕ → ι → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun t prev ↦
    let rPre : ℕ → ι → ℝ := fun s ↦ if hs : s < t then prev s hs else 0
    adv t prev (alg rPre t)

/-- Against a `[0, B]`-bounded strong adaptive adversary, `adaptiveReward` stays in `[0, B]` and
satisfies `adaptiveReward alg adv t = adv t (history) (alg (adaptiveReward alg adv) t)`. -/
theorem adaptiveReward_spec {B : ℝ} {alg : (ℕ → ι → ℝ) → ℕ → ι → ℝ}
    (halg : IsCausalOnlineAlg B alg)
    (adv : ∀ t : ℕ, (∀ s < t, ι → ℝ) → (ι → ℝ) → ι → ℝ)
    (hadv : ∀ t hist p, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      ∀ i, adv t hist p i ∈ Set.Icc (0 : ℝ) B) :
    ∀ t, (∀ i, adaptiveReward alg adv t i ∈ Set.Icc (0 : ℝ) B) ∧
      adaptiveReward alg adv t =
        adv t (fun s _ ↦ adaptiveReward alg adv s) (alg (adaptiveReward alg adv) t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hpre : ∀ s < t, ∀ i, adaptiveReward alg adv s i ∈ Set.Icc (0 : ℝ) B :=
      fun s hs i ↦ (ih s hs).1 i
    let rPre : ℕ → ι → ℝ := fun s ↦ if hs : s < t then adaptiveReward alg adv s else 0
    have hrPre_mem : ∀ s < t, ∀ i, rPre s i ∈ Set.Icc (0 : ℝ) B := fun s hs i ↦ by
      simp only [rPre, hs, ↓reduceDIte]
      exact hpre s hs i
    have hcongr : alg rPre t = alg (adaptiveReward alg adv) t :=
      halg.congr hrPre_mem fun s hs ↦ by simp only [rPre, hs, ↓reduceDIte]
    have hfix : adaptiveReward alg adv t =
        adv t (fun s _ ↦ adaptiveReward alg adv s) (alg rPre t) := by
      dsimp only [adaptiveReward]
      rw [WellFounded.fix_eq]
      rfl
    rw [hcongr] at hfix
    refine ⟨fun i ↦ ?_, hfix⟩
    rw [hfix]
    exact hadv t _ _ (halg.nonneg hpre) (halg.sum_eq_one hpre) i

end OnlineAlg

/-! ### Section 2.2: Normal-Form Games, `ε`-Correlated Equilibria, and Lemma `lem:uncouple1` -/

section Games

/-- An `m`-player normal-form game in utility form (`sec:pre`, §2.2), where player `i` chooses
from action set `A i` and receives utility `utility i a`. -/
@[ext]
structure NormalFormGame (ι : Type*) (A : ι → Type*) where
  /-- Payoff function `u_i(a)` of player `i` at action profile `a`. -/
  utility : ι → (∀ i, A i) → ℝ

namespace NormalFormGame

variable {ι : Type*} {A : ι → Type*}

/-- Every payoff lies in `[0, 1]`. -/
def IsUnitBounded (G : NormalFormGame ι A) : Prop :=
  ∀ i a, G.utility i a ∈ Set.Icc (0 : ℝ) 1

theorem IsUnitBounded.mem_Icc {G : NormalFormGame ι A} (hG : G.IsUnitBounded)
    (i : ι) (a : ∀ j, A j) : G.utility i a ∈ Set.Icc (0 : ℝ) 1 :=
  hG i a

theorem isUnitBounded_iff {G : NormalFormGame ι A} :
    G.IsUnitBounded ↔ ∀ i a, G.utility i a ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Convert a utility-form normal-form game into `Cslib`'s cost-minimization game
`CostGame ι A` via `cost i a = -utility i a`. -/
def toCostGame (G : NormalFormGame ι A) : CostGame ι A where
  cost i a := -G.utility i a

@[simp]
theorem toCostGame_cost (G : NormalFormGame ι A) (i : ι) (a : ∀ j, A j) :
    G.toCostGame.cost i a = -G.utility i a := by
  rw [toCostGame]

/-- Definition of an `ε`-approximate correlated equilibrium (`sec:pre`, Definition):
directly reusing `Cslib.GameTheory.CostGame.IsApproxCorrelatedEquilibrium` on `G.toCostGame`. -/
abbrev IsApproxCE [DecidableEq ι] (G : NormalFormGame ι A) (ε : ℝ)
    (σ : Convexity.StdSimplex ℝ (∀ i, A i)) : Prop :=
  G.toCostGame.IsApproxCorrelatedEquilibrium (fun _ ↦ ε) σ

/-- Utility-form characterization of `ε`-approximate correlated equilibrium (`sec:pre`,
Definition): for every player `i` and swap function `φ : A i → A i`,
`E_{a ~ σ}[u_i(a)] ≥ E_{a ~ σ}[u_i(φ(a_i); a_{-i})] - ε`. -/
theorem isApproxCE_iff [DecidableEq ι] (G : NormalFormGame ι A) {ε : ℝ}
    {σ : Convexity.StdSimplex ℝ (∀ i, A i)} :
    G.IsApproxCE ε σ ↔
      ∀ i (φ : A i → A i),
        σ.weights.sum (fun a w ↦ w * G.utility i (update a i (φ (a i)))) - ε ≤
          σ.weights.sum (fun a w ↦ w * G.utility i a) := by
  simp only [IsApproxCE, CostGame.IsApproxCorrelatedEquilibrium, toCostGame_cost, mul_neg,
    Finsupp.sum_neg]
  constructor <;> intro h i φ <;> linarith [h i φ]

/-- Expected utility of player `i` playing action `a` against the mixed strategy profile `p`
(equivalently `-G.toCostGame.deviationCost p i a`). -/
def expectedUtility [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (G : NormalFormGame ι A) (p : ∀ i, A i → ℝ) (i : ι) (a : A i) : ℝ :=
  -G.toCostGame.deviationCost p i a

/-- Explicit product-weight sum formula for `expectedUtility`. -/
theorem expectedUtility_eq_sum [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (G : NormalFormGame ι A) (p : ∀ i, A i → ℝ) (i : ι) (a : A i) :
    G.expectedUtility p i a =
      ∑ s, productWeight p s * G.utility i (update s i a) := by
  simp only [expectedUtility, CostGame.deviationCost_def, toCostGame_cost, mul_neg,
    sum_neg_distrib, neg_neg]

/-- When all utilities lie in `[0, 1]` and each `p j` is a probability distribution,
`expectedUtility` lies in `[0, 1]`. -/
theorem expectedUtility_mem_Icc [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    {G : NormalFormGame ι A} (hG : G.IsUnitBounded) {p : ∀ i, A i → ℝ}
    (hp0 : ∀ j b, 0 ≤ p j b) (hp1 : ∀ j, ∑ b, p j b = 1) (i : ι) (a : A i) :
    G.expectedUtility p i a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [expectedUtility_eq_sum]
  refine ⟨sum_nonneg fun s _ ↦ mul_nonneg (productWeight_nonneg hp0 s) (hG i _).1, ?_⟩
  calc ∑ s, productWeight p s * G.utility i (update s i a)
      ≤ ∑ s, productWeight p s * 1 := sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (hG i _).2 (productWeight_nonneg hp0 s)
    _ = 1 := by simp only [mul_one, sum_productWeight hp1]

/-- Swapping player `i`'s action by `φ` under `productDist` equals averaging `expectedUtility`
along `φ` against `p i`. -/
theorem productDist_sum_update_eq [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (G : NormalFormGame ι A) {p : ∀ i, A i → ℝ} (hp0 : ∀ j b, 0 ≤ p j b)
    (hp1 : ∀ j, ∑ b, p j b = 1) (i : ι) (φ : A i → A i) :
    (productDist hp0 hp1).weights.sum (fun s w ↦ w * G.utility i (update s i (φ (s i)))) =
      ∑ a, p i a * G.expectedUtility p i (φ a) := by
  classical
  rw [productDist_sum]
  have h1 : ∀ s : ∀ j, A j,
      productWeight p s * G.utility i (update s i (φ (s i))) =
        ∑ a, productWeight p s * (if s i = a then G.utility i (update s i (φ a)) else 0) := by
    intro s
    rw [← mul_sum]
    have hs : (∑ a, if s i = a then G.utility i (update s i (φ a)) else 0) =
        G.utility i (update s i (φ (s i))) := by
      simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    rw [hs]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  have hc := CostGame.sum_ite_productWeight G.toCostGame p (hp1 i) a (φ a)
  simp only [toCostGame_cost, mul_ite, mul_neg, mul_zero] at hc
  simp only [expectedUtility, mul_ite, mul_zero, mul_neg]
  have hneg : ∑ s, (if s i = a then -(productWeight p s * G.utility i (update s i (φ a))) else 0) =
      -(∑ s, if s i = a then productWeight p s * G.utility i (update s i (φ a)) else 0) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> ring
  rw [hneg] at hc
  linarith

/-- Player `i`'s expected utility under `productDist` equals `∑ a, p i a * expectedUtility p i a`.
-/
theorem productDist_sum_eq [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (G : NormalFormGame ι A) {p : ∀ i, A i → ℝ} (hp0 : ∀ j b, 0 ≤ p j b)
    (hp1 : ∀ j, ∑ b, p j b = 1) (i : ι) :
    (productDist hp0 hp1).weights.sum (fun s w ↦ w * G.utility i s) =
      ∑ a, p i a * G.expectedUtility p i a := by
  have h := G.productDist_sum_update_eq hp0 hp1 i id
  simpa only [id_eq, update_eq_self] using h

end NormalFormGame

/-- **Lemma `lem:uncouple1` (Swap regret and correlated equilibrium)** (`arXiv:2310.19647`, §2.2;
Foster–Vohra 1997, Blum–Mansour 2007): if an `m`-player normal-form game is played repeatedly for
`T > 0` days with mixed strategies `p t` and each player `i` incurs swap regret at most `R` against
its expected reward sequence `r i t a = G.expectedUtility (p t) i a`, then the empirical
time-averaged product distribution is an `(R / T)`-approximate correlated equilibrium. -/
theorem timeAverage_productDist_isApproxCE_of_swapRegret_le
    {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : NormalFormGame ι A) {p : ℕ → ∀ i, A i → ℝ}
    (hp0 : ∀ t j b, 0 ≤ p t j b) (hp1 : ∀ t j, ∑ b, p t j b = 1)
    {T : ℕ} (hT : 0 < T) {R : ℝ}
    (hreg : ∀ i, swapRegret (fun t ↦ p t i) (fun t ↦ G.expectedUtility (p t) i) T ≤ R) :
    G.IsApproxCE (R / T) (timeAverage (fun t ↦ productDist (hp0 t) (hp1 t)) T hT) := by
  rw [NormalFormGame.isApproxCE_iff]
  intro i φ
  rw [timeAverage_sum, timeAverage_sum]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hdiff :
      (∑ t ∈ range T,
        (productDist (hp0 t) (hp1 t)).weights.sum
          (fun s w ↦ w * G.utility i (update s i (φ (s i))))) -
      (∑ t ∈ range T,
        (productDist (hp0 t) (hp1 t)).weights.sum (fun s w ↦ w * G.utility i s)) =
      swapRegretAt (fun t ↦ p t i) (fun t ↦ G.expectedUtility (p t) i) T φ := by
    simp only [swapRegretAt]
    congr 1 <;> refine sum_congr rfl fun t _ ↦ ?_
    · exact G.productDist_sum_update_eq (hp0 t) (hp1 t) i φ
    · exact G.productDist_sum_eq (hp0 t) (hp1 t) i
  have hle : swapRegretAt (fun t ↦ p t i) (fun t ↦ G.expectedUtility (p t) i) T φ ≤ R :=
    (swapRegretAt_le_swapRegret _ _ T φ).trans (hreg i)
  rw [← sub_div]
  have hdiv :
      ((∑ t ∈ range T,
        (productDist (hp0 t) (hp1 t)).weights.sum
          (fun s w ↦ w * G.utility i (update s i (φ (s i))))) - R) / T ≤
      (∑ t ∈ range T,
        (productDist (hp0 t) (hp1 t)).weights.sum (fun s w ↦ w * G.utility i s)) / T :=
    div_le_div_of_nonneg_right (by linarith) hTpos.le
  linarith

end Games

/-! ### Section 2.3: Multiplicative Weights Update (`algo:mwu` & Lemma `lem:mwu`) -/

section MWU

variable {ι : Type*} [Fintype ι]

/-- **Algorithm 1 (`algo:mwu`, MWU)** in reward form: at round `t`, plays the distribution
`p_t(i) ∝ exp (η ∑_{τ < t} r_τ(i))`, defined directly via `Cslib`'s `Experts.prob (hedgeFactor η)`
on negated rewards. -/
noncomputable def mwuProb (η : ℝ) (r : ℕ → ι → ℝ) (t : ℕ) (i : ι) : ℝ :=
  Experts.prob (Experts.hedgeFactor η) (fun s j ↦ -r s j) t i

/-- Unnormalized exponential weight formula for `mwuProb`. -/
theorem mwuProb_eq_exp_div (η : ℝ) (r : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    mwuProb η r t i =
      exp (η * ∑ s ∈ range t, r s i) / ∑ j, exp (η * ∑ s ∈ range t, r s j) := by
  have hw (j : ι) :
      Experts.weight (Experts.hedgeFactor η) (fun s k ↦ -r s k) t j =
        exp (η * ∑ s ∈ range t, r s j) := by
    simp only [Experts.weight, Experts.hedgeFactor_apply, mul_neg, neg_neg, ← exp_sum, mul_sum]
  simp only [mwuProb, Experts.prob, Experts.potential, hw]

/-- Shifting all rewards by `B` leaves `mwuProb` unchanged: reward-form MWU coincides with
loss-form Hedge on `ℓ t i = B - r t i`. -/
theorem mwuProb_eq_hedge_sub (η B : ℝ) (r : ℕ → ι → ℝ) (t : ℕ) :
    mwuProb η r t = Experts.prob (Experts.hedgeFactor η) (fun s j ↦ B - r s j) t := by
  funext i
  rw [mwuProb_eq_exp_div]
  have hw (j : ι) :
      Experts.weight (Experts.hedgeFactor η) (fun s k ↦ B - r s k) t j =
        exp (-(η * (t : ℝ) * B)) * exp (η * ∑ s ∈ range t, r s j) := by
    simp only [Experts.weight, Experts.hedgeFactor_apply, ← exp_sum, ← exp_add]
    congr 1
    have hsum : ∑ s ∈ range t, -(η * (B - r s j)) =
        -(η * (t : ℝ) * B) + η * ∑ s ∈ range t, r s j := by
      have : ∀ s ∈ range t, -(η * (B - r s j)) = -(η * B) + η * r s j := fun s _ ↦ by ring
      rw [sum_congr rfl this, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
      ring
    exact hsum
  simp only [Experts.prob, Experts.potential, hw, ← mul_sum]
  exact (mul_div_mul_left _ _ (exp_pos _).ne').symm

/-- `mwuProb` is nonnegative. -/
theorem mwuProb_nonneg (η : ℝ) (r : ℕ → ι → ℝ) (t : ℕ) (i : ι) : 0 ≤ mwuProb η r t i :=
  Experts.prob_nonneg (fun _ _ _ ↦ by rw [Experts.hedgeFactor_apply]; exact exp_pos _) i

/-- `mwuProb` sums to `1`. -/
theorem sum_mwuProb [Nonempty ι] (η : ℝ) (r : ℕ → ι → ℝ) (t : ℕ) :
    ∑ i, mwuProb η r t i = 1 :=
  Experts.sum_prob (fun _ _ _ ↦ by rw [Experts.hedgeFactor_apply]; exact exp_pos _)

/-- `mwuProb` in round `t` depends only on rounds strictly before `t`. -/
theorem mwuProb_congr (η : ℝ) {r r' : ℕ → ι → ℝ} {t : ℕ} (h : ∀ s < t, r s = r' s) :
    mwuProb η r t = mwuProb η r' t :=
  Experts.prob_congr fun s hs ↦ by funext j; simp [h s hs]

/-- MWU is a causal online algorithm for every payoff width `B`. -/
theorem mwuProb_isCausalOnlineAlg [Nonempty ι] (η B : ℝ) :
    IsCausalOnlineAlg B (mwuProb (ι := ι) η) where
  nonneg _ i := mwuProb_nonneg η _ _ i
  sum_eq_one _ := sum_mwuProb η _ _
  congr _ h := mwuProb_congr η h

/-- **External regret bound for MWU at arbitrary learning rate `η > 0`**: for any `[0, B]`-bounded
reward sequence, `externalRegret (mwuProb η r) r T ≤ log n / η + η T B^2` (even with the sharper
`η / 2` second-order coefficient via `Cslib`'s `hedge_regret_le_of_nonneg`). -/
theorem mwu_externalRegret_le_eta [Nonempty ι] {η B : ℝ} (hη : 0 < η)
    {r : ℕ → ι → ℝ} {T : ℕ} (hr : ∀ t < T, ∀ i, r t i ∈ Set.Icc (0 : ℝ) B) :
    externalRegret (mwuProb η r) r T ≤
      log (Fintype.card ι) / η + η * (T : ℝ) * B ^ 2 := by
  rw [externalRegret_le_iff]
  intro iStar
  let ℓ : ℕ → ι → ℝ := fun t i ↦ B - r t i
  have hℓ_nonneg : ∀ s < T, ∀ i, 0 ≤ ℓ s i := fun s hs i ↦ sub_nonneg.mpr (hr s hs i).2
  have hℓ_le : ∀ s < T, ∀ i, ℓ s i ≤ B := fun s hs i ↦ by linarith [(hr s hs i).1]
  have hhedge := Experts.hedge_regret_le_of_nonneg (ℓ := ℓ) (T := T) hη hℓ_nonneg iStar
  have hreg_eq : externalRegretAt (mwuProb η r) r T iStar =
      (∑ t ∈ range T, ∑ j, Experts.prob (Experts.hedgeFactor η) ℓ t j * ℓ t j) -
        ∑ t ∈ range T, ℓ t iStar := by
    simp only [externalRegretAt, mwuProb_eq_hedge_sub η B r, ℓ]
    have hsum1 (t : ℕ) :
        ∑ j, Experts.prob (Experts.hedgeFactor η) (fun s k ↦ B - r s k) t j * (B - r t j) =
          B - ∑ j, Experts.prob (Experts.hedgeFactor η) (fun s k ↦ B - r s k) t j * r t j := by
      have h1 : ∑ j, Experts.prob (Experts.hedgeFactor η) (fun s k ↦ B - r s k) t j = 1 :=
        Experts.sum_prob (fun _ _ _ ↦ by rw [Experts.hedgeFactor_apply]; exact exp_pos _)
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
    simp only [hsum1, sum_sub_distrib]
    ring
  have hsq : ∑ t ∈ range T, ∑ j, Experts.prob (Experts.hedgeFactor η) ℓ t j * ℓ t j ^ 2 ≤
      (T : ℝ) * B ^ 2 := by
    calc ∑ t ∈ range T, ∑ j, Experts.prob (Experts.hedgeFactor η) ℓ t j * ℓ t j ^ 2
        ≤ ∑ t ∈ range T, (B ^ 2 : ℝ) := sum_le_sum fun t ht ↦ by
          have ht' := mem_range.mp ht
          have hφ : ∀ s < t, ∀ j, 0 < Experts.hedgeFactor η (ℓ s j) :=
            fun _ _ _ ↦ by rw [Experts.hedgeFactor_apply]; exact exp_pos _
          calc ∑ j, Experts.prob (Experts.hedgeFactor η) ℓ t j * ℓ t j ^ 2
              ≤ ∑ j, Experts.prob (Experts.hedgeFactor η) ℓ t j * B ^ 2 :=
                sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (hℓ_nonneg t ht' j) (hℓ_le t ht' j) 2)
                  (Experts.prob_nonneg hφ j)
            _ = B ^ 2 := by rw [← sum_mul, Experts.sum_prob hφ, one_mul]
      _ = (T : ℝ) * B ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
  have hhalf : (η / 2) * ∑ t ∈ range T,
      ∑ j, Experts.prob (Experts.hedgeFactor η) ℓ t j * ℓ t j ^ 2 ≤
      η * (T : ℝ) * B ^ 2 := by
    have hnonneg : 0 ≤ ∑ t ∈ range T,
        ∑ j, Experts.prob (Experts.hedgeFactor η) ℓ t j * ℓ t j ^ 2 :=
      sum_nonneg fun t _ ↦ sum_nonneg fun j _ ↦ mul_nonneg
        (Experts.prob_nonneg (fun _ _ _ ↦ by rw [Experts.hedgeFactor_apply]; exact exp_pos _) j)
        (sq_nonneg _)
    nlinarith
  linarith

/-- Tuned learning rate `η = √(log n / T) / B` of Lemma `lem:mwu` (for `n = 1` or `T = 0` or
`B = 0`, defaults to `1` since regret is trivially `0`). -/
noncomputable def mwuTunedRate (n T : ℕ) (B : ℝ) : ℝ :=
  if 2 ≤ n ∧ 0 < T ∧ 0 < B then √(log n / T) / B else 1

/-- **Lemma `lem:mwu` (Arora–Hazan–Kale 2012, `arXiv:2310.19647` §2.3)**: for `n ≥ 1`, `T ≥ 1`,
`B ≥ 0`, and `[0, B]`-bounded rewards `r_t`, MWU with tuned learning rate
`η = √(log n / T) / B` (for `n ≥ 2, B > 0`) guarantees external regret at most
`2 B √(T log n)` against any reward sequence (hence against a strong adaptive adversary). -/
theorem mwu_externalRegret_le_tuned [Nonempty ι] {B : ℝ} (hB : 0 ≤ B)
    {r : ℕ → ι → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hr : ∀ t < T, ∀ i, r t i ∈ Set.Icc (0 : ℝ) B) :
    externalRegret (mwuProb (mwuTunedRate (Fintype.card ι) T B) r) r T ≤
      2 * B * √((T : ℝ) * log (Fintype.card ι)) := by
  by_cases hn2 : 2 ≤ Fintype.card ι
  · rcases hB.eq_or_lt with rfl | hBpos
    · rw [externalRegret_le_iff]
      intro iStar
      have hr0 : ∀ t < T, ∀ i, r t i = 0 := fun t ht i ↦
        le_antisymm (hr t ht i).2 (hr t ht i).1
      have h0 : externalRegretAt (mwuProb (mwuTunedRate (Fintype.card ι) T 0) r) r T iStar = 0 := by
        simp only [externalRegretAt]
        have hA : ∑ t ∈ range T, r t iStar = 0 :=
          sum_eq_zero fun t ht ↦ hr0 t (mem_range.mp ht) iStar
        have hB' : ∑ t ∈ range T,
            ∑ i, mwuProb (mwuTunedRate (Fintype.card ι) T 0) r t i * r t i = 0 :=
          sum_eq_zero fun t ht ↦ sum_eq_zero fun i _ ↦ by rw [hr0 t (mem_range.mp ht) i, mul_zero]
        rw [hA, hB', sub_self]
      simp [h0]
    · have hTpos : 0 < T := by omega
      have hLpos : 0 < log (Fintype.card ι) := log_pos (by exact_mod_cast hn2)
      have hTreal : (0 : ℝ) < T := Nat.cast_pos.mpr hTpos
      have hrate : mwuTunedRate (Fintype.card ι) T B = √(log (Fintype.card ι) / T) / B := by
        simp only [mwuTunedRate, hn2, hTpos, hBpos, and_self, ↓reduceIte]
      have hηpos : 0 < √(log (Fintype.card ι) / T) / B :=
        div_pos (sqrt_pos.mpr (div_pos hLpos hTreal)) hBpos
      rw [hrate]
      refine (mwu_externalRegret_le_eta hηpos hr).trans_eq ?_
      have hbal := Experts.sqrt_div_mul_add_div_sqrt_div hLpos hTreal
      have hsq : √(log (Fintype.card ι) / T) ≠ 0 := (sqrt_pos.mpr (div_pos hLpos hTreal)).ne'
      have hBne : B ≠ 0 := hBpos.ne'
      calc log (Fintype.card ι) / (√(log (Fintype.card ι) / T) / B) +
              √(log (Fintype.card ι) / T) / B * (T : ℝ) * B ^ 2
          = B * (√(log (Fintype.card ι) / T) * T +
              log (Fintype.card ι) / √(log (Fintype.card ι) / T)) := by
            field_simp [hsq, hBne]
            ring
        _ = 2 * B * √((T : ℝ) * log (Fintype.card ι)) := by rw [hbal]; ring
  · have hcard1 : Fintype.card ι = 1 := by have := Fintype.card_pos (α := ι); omega
    obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard1
    rw [externalRegret_le_iff]
    intro iStar
    have h0 : externalRegretAt (mwuProb (mwuTunedRate (Fintype.card ι) T B) r) r T iStar = 0 := by
      simp only [externalRegretAt]
      have hsum : ∀ t ∈ range T,
          ∑ i, mwuProb (mwuTunedRate (Fintype.card ι) T B) r t i * r t i = r t iStar := by
        intro t _
        have h1 : ∑ i, mwuProb (mwuTunedRate (Fintype.card ι) T B) r t i = 1 :=
          sum_mwuProb _ _ _
        rw [Fintype.sum_eq_single i₀ fun j hj ↦ absurd (hi₀ j) hj] at h1 ⊢
        rw [h1, one_mul, hi₀ iStar]
      rw [sum_congr rfl hsum, sub_self]
    rw [h0]
    positivity

/-- Explicit two-step inequality of Lemma `lem:mwu` for `n ≥ 2`, `T ≥ 1`, `B > 0`:
`externalRegret ≤ log n / η + η T B^2 = 2 B √(T log n)`. -/
theorem mwu_externalRegret_two_step [Nonempty ι] (hn : 2 ≤ Fintype.card ι) {B : ℝ} (hB : 0 < B)
    {r : ℕ → ι → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hr : ∀ t < T, ∀ i, r t i ∈ Set.Icc (0 : ℝ) B) :
    let η := √(log (Fintype.card ι) / T) / B
    externalRegret (mwuProb η r) r T ≤ log (Fintype.card ι) / η + η * (T : ℝ) * B ^ 2 ∧
      log (Fintype.card ι) / η + η * (T : ℝ) * B ^ 2 =
        2 * B * √((T : ℝ) * log (Fintype.card ι)) := by
  have hTpos : 0 < T := by omega
  have hLpos : 0 < log (Fintype.card ι) := log_pos (by exact_mod_cast hn)
  have hTreal : (0 : ℝ) < T := Nat.cast_pos.mpr hTpos
  have hηpos : 0 < √(log (Fintype.card ι) / T) / B :=
    div_pos (sqrt_pos.mpr (div_pos hLpos hTreal)) hB
  refine ⟨mwu_externalRegret_le_eta hηpos hr, ?_⟩
  have hbal := Experts.sqrt_div_mul_add_div_sqrt_div hLpos hTreal
  have hsq : √(log (Fintype.card ι) / T) ≠ 0 := (sqrt_pos.mpr (div_pos hLpos hTreal)).ne'
  have hBne : B ≠ 0 := hB.ne'
  calc log (Fintype.card ι) / (√(log (Fintype.card ι) / T) / B) +
          √(log (Fintype.card ι) / T) / B * (T : ℝ) * B ^ 2
      = B * (√(log (Fintype.card ι) / T) * T +
          log (Fintype.card ι) / √(log (Fintype.card ι) / T)) := by
        field_simp [hsq, hBne]
        ring
    _ = 2 * B * √((T : ℝ) * log (Fintype.card ι)) := by rw [hbal]; ring

end MWU

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness for `NormalFormGame`, `IsUnitBounded`, `IsApproxCE`, and
`timeAverage_productDist_isApproxCE_of_swapRegret_le` on a 2-player, 2-action Matching Pennies game
in `[0, 1]`. -/
theorem matchingPennies_witness :
    ∃ (G : NormalFormGame (Fin 2) (fun _ ↦ Fin 2))
      (σ : Convexity.StdSimplex ℝ (∀ _ : Fin 2, Fin 2)),
      G.IsUnitBounded ∧ G.IsApproxCE 0 σ := by
  let G : NormalFormGame (Fin 2) (fun _ ↦ Fin 2) :=
    ⟨fun i a ↦ if i = 0 then (if a 0 = a 1 then 1 else 0) else (if a 0 = a 1 then 0 else 1)⟩
  have hG : G.IsUnitBounded := fun i a ↦ by
    dsimp only [G]
    split_ifs <;> norm_num
  let p : ∀ _ : Fin 2, Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hp0 : ∀ j b, 0 ≤ p j b := fun _ _ ↦ by norm_num [p]
  have hp1 : ∀ j, ∑ b, p j b = 1 := fun _ ↦ by norm_num [p, Fin.sum_univ_two]
  refine ⟨G, productDist hp0 hp1, hG, ?_⟩
  rw [NormalFormGame.isApproxCE_iff]
  intro i φ
  rw [G.productDist_sum_update_eq hp0 hp1 i φ, G.productDist_sum_eq hp0 hp1 i]
  have hexp : ∀ a : Fin 2, G.expectedUtility p i a = 1 / 2 := fun a ↦ by
    rw [NormalFormGame.expectedUtility_eq_sum]
    fin_cases i
    · change ∑ s, productWeight p s * G.utility 0 (update s 0 a) = 1 / 2
      have hfn : ∀ s : Fin 2 → Fin 2,
          G.utility 0 (update s 0 a) = if a = s 1 then (1 : ℝ) else 0 := fun s ↦ by
        change (if (0 : Fin 2) = 0 then if update s 0 a 0 = update s 0 a 1 then (1 : ℝ) else 0
          else if update s 0 a 0 = update s 0 a 1 then 0 else 1) = _
        simp only [↓reduceIte, update_self, update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      simp_rw [hfn]
      rw [sum_productWeight_mul_apply (i := (1 : Fin 2)) (fun j _ ↦ hp1 j)
        (fun b ↦ if a = b then (1 : ℝ) else 0)]
      fin_cases a <;> simp only [p, Fin.sum_univ_two, Fin.isValue] <;> norm_num
    · change ∑ s, productWeight p s * G.utility 1 (update s 1 a) = 1 / 2
      have hfn : ∀ s : Fin 2 → Fin 2,
          G.utility 1 (update s 1 a) = if s 0 = a then (0 : ℝ) else 1 := fun s ↦ by
        change (if (1 : Fin 2) = 0 then if update s 1 a 0 = update s 1 a 1 then (1 : ℝ) else 0
          else if update s 1 a 0 = update s 1 a 1 then 0 else 1) = _
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, update_self,
          update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      simp_rw [hfn]
      rw [sum_productWeight_mul_apply (i := (0 : Fin 2)) (fun j _ ↦ hp1 j)
        (fun b ↦ if b = a then (0 : ℝ) else 1)]
      fin_cases a <;> simp only [p, Fin.sum_univ_two, Fin.isValue] <;> norm_num
  simp only [hexp, sub_zero, le_refl]

end Papers.arxiv_2310_19647
