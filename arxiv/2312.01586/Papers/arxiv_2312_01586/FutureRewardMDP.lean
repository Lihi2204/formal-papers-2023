module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Zhihui Yu, Peter W. Glynn, "On the
   Maximization of Long-Run Reward CVaR for Markov Decision Processes", arXiv:2312.01586,
   https://arxiv.org/abs/2312.01586. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01586.LinearProgram

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Future-State-Dependent Mean-CVaR Framework and Saddle-Point Minimax

Section 6 (`\label{exam:endow}`, framework Part 1) of Xia–Yu–Glynn (`arXiv:2312.01586v1`),
proved under standard Lean axioms: transition-triple distribution, future-state-dependent reward
interval, Cesàro mean-CVaR bounds, stationary convergence, and `futureMeanCVaRSaddleObj` minimax
(`\label{equ:max_CVaR1}`).

-/

public section

namespace Papers.arxiv_2312_01586

open Filter Finset ProbabilityTheory Set
open scoped BigOperators Matrix Topology

section FutureRewardFramework

variable {S A : Type*} [Fintype S] [Fintype A]

/-! ### Part 1: Future-State-Dependent Mean-CVaR Framework (`\label{equ:max_CVaR1}`) -/

/-- State–action–next-state triple distribution induced by `p` and `M.extKernel`. -/
noncomputable def tripleOf (M : FiniteAdmMDP S A) (p : S × A → ℝ) (q : (S × A) × S) : ℝ :=
  p q.1 * M.extKernel q.1.1 q.1.2 q.2
@[simp, grind =] lemma tripleOf_apply (M : FiniteAdmMDP S A) (p : S × A → ℝ)
    (q : (S × A) × S) : tripleOf M p q = p q.1 * M.extKernel q.1.1 q.1.2 q.2 := by rfl

/-- Joint `(s_t, a_t, s_{t+1})` triple distribution `P_s^{u,t}(i, a) * extKernel i a j`. -/
noncomputable def stepTripleDist (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) (t : ℕ)
    (q : (S × A) × S) : ℝ := stepDist M s u t q.1 * M.extKernel q.1.1 q.1.2 q.2
lemma stepTripleDist_def (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) (t : ℕ) :
    stepTripleDist M s u t = fun q ↦ stepDist M s u t q.1 * M.extKernel q.1.1 q.1.2 q.2 := by
  rfl
@[simp, grind =] lemma stepTripleDist_apply (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M)
    (t : ℕ) (q : (S × A) × S) :
    stepTripleDist M s u t q = stepDist M s u t q.1 * M.extKernel q.1.1 q.1.2 q.2 := by rfl

lemma isProbDist_triple (M : FiniteAdmMDP S A) {p : S × A → ℝ} (hp : IsProbDist p) :
    IsProbDist (tripleOf M p) := by
  refine isProbDist_iff.mpr ⟨fun q ↦ mul_nonneg (hp.nonneg q.1)
    (M.isMDPTransitionKernel_extKernel.nonneg q.1.1 q.1.2 q.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [tripleOf, ← mul_sum, M.isMDPTransitionKernel_extKernel.sum_eq_one, mul_one,
    hp.sum_eq_one]

/-- `stepTripleDist M s u t` is a probability distribution on `(S × A) × S`. -/
theorem isProbDist_stepTripleDist (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) (t : ℕ) :
    IsProbDist (stepTripleDist M s u t) := isProbDist_triple M (isProbDist_stepDist M s u t)

/-- Minimum admissible triple reward `L_{\tilde r}`. -/
noncomputable def futureMinReward [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) : ℝ :=
  (M.admPairs ×ˢ (univ : Finset S)).inf' (M.admPairs_nonempty.product univ_nonempty)
    (fun q ↦ r_tilde q.1.1 q.1.2 q.2)
lemma futureMinReward_def [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ) :
    futureMinReward M r_tilde = (M.admPairs ×ˢ (univ : Finset S)).inf'
      (M.admPairs_nonempty.product univ_nonempty) (fun q ↦ r_tilde q.1.1 q.1.2 q.2) := by rfl

/-- Maximum admissible triple reward `U_{\tilde r}`. -/
noncomputable def futureMaxReward [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) : ℝ :=
  (M.admPairs ×ˢ (univ : Finset S)).sup' (M.admPairs_nonempty.product univ_nonempty)
    (fun q ↦ r_tilde q.1.1 q.1.2 q.2)
lemma futureMaxReward_def [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ) :
    futureMaxReward M r_tilde = (M.admPairs ×ˢ (univ : Finset S)).sup'
      (M.admPairs_nonempty.product univ_nonempty) (fun q ↦ r_tilde q.1.1 q.1.2 q.2) := by rfl

/-- Bounded reward interval `[L_{\tilde r}, U_{\tilde r}]`. -/
noncomputable def futureRewardInterval [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) : Set ℝ :=
  Icc (futureMinReward M r_tilde) (futureMaxReward M r_tilde)
lemma futureRewardInterval_def [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ) :
    futureRewardInterval M r_tilde =
      Icc (futureMinReward M r_tilde) (futureMaxReward M r_tilde) := by rfl

lemma r_tilde_mem_futureRewardInterval [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) {i : S} {a : A} (ha : a ∈ M.adm i) (j : S) :
    r_tilde i a j ∈ futureRewardInterval M r_tilde := by
  have hq : ((i, a), j) ∈ M.admPairs ×ˢ (univ : Finset S) :=
    mem_product.mpr ⟨(M.mem_admPairs (i, a)).mpr ha, mem_univ j⟩
  rw [futureRewardInterval_def, futureMinReward_def, futureMaxReward_def]
  exact ⟨inf'_le (fun q ↦ r_tilde q.1.1 q.1.2 q.2) hq,
    le_sup' (fun q ↦ r_tilde q.1.1 q.1.2 q.2) hq⟩

lemma futureRewardInterval_nonempty [Nonempty S] (M : FiniteAdmMDP S A)
    (r : S → A → S → ℝ) : (futureRewardInterval M r).Nonempty :=
  let ⟨s⟩ := ‹Nonempty S›
  ⟨_, r_tilde_mem_futureRewardInterval M r (M.adm_nonempty s).choose_spec s⟩

/-- Extension of `r` outside `M.adm i` via `M.projAdm`. -/
noncomputable def extFutureReward (M : FiniteAdmMDP S A) (r : S → A → S → ℝ)
    (i : S) (a : A) (j : S) : ℝ := r i (M.projAdm i a) j
lemma extFutureReward_apply (M : FiniteAdmMDP S A) (r : S → A → S → ℝ)
    (i : S) (a : A) (j : S) : extFutureReward M r i a j = r i (M.projAdm i a) j := by rfl

lemma extFutureReward_sum_congr (M : FiniteAdmMDP S A) (r : S → A → S → ℝ)
    {p : (S × A) × S → ℝ} (hzero : ∀ q : (S × A) × S, q.1.2 ∉ M.adm q.1.1 → p q = 0)
    (f : ℝ → ℝ) : ∑ q : (S × A) × S, p q * f (r q.1.1 q.1.2 q.2) =
      ∑ q : (S × A) × S, p q * f (extFutureReward M r q.1.1 q.1.2 q.2) :=
  sum_congr rfl fun q _ ↦ by
    by_cases ha : q.1.2 ∈ M.adm q.1.1
    · dsimp only [extFutureReward]; rw [M.projAdm_eq_self ha]
    · rw [hzero q ha, zero_mul, zero_mul]

lemma finCVaR_eq_extFutureReward [Nonempty S] [Nonempty A] (M : FiniteAdmMDP S A)
    (r : S → A → S → ℝ) {p : (S × A) × S → ℝ} (hp : IsProbDist p)
    (hzero : ∀ q : (S × A) × S, q.1.2 ∉ M.adm q.1.1 → p q = 0) {α : ℝ} (hα : α < 1) :
    finCVaR p α (fun q ↦ r q.1.1 q.1.2 q.2) =
      finCVaR p α (fun q ↦ extFutureReward M r q.1.1 q.1.2 q.2) := by
  rcases le_or_gt α 0 with hα0 | hα0
  · simpa [finCVaR_of_nonpos p hα0] using extFutureReward_sum_congr M r hzero id
  · simp_rw [finCVaR_eq_sInf_rockafellarUryasev hp ⟨hα0, hα⟩]; congr 1; ext z
    simp only [Set.mem_range]
    exact exists_congr fun y ↦ by rw [extFutureReward_sum_congr M r hzero (fun v ↦ max (v - y) 0)]

lemma finCVaR_le_rockafellarUryasev {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}
    (hp : IsProbDist p) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (Z : Ω → ℝ) (y : ℝ) :
    finCVaR p α Z ≤ y + (1 - α)⁻¹ * ∑ ω : Ω, p ω * max (Z ω - y) 0 := by
  have hinv : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ (sub_pos.mpr hα.2)).mpr (by linarith [hα.1])
  have hlow (η : ℝ) : ∑ ω, p ω * Z ω ≤ η + (1 - α)⁻¹ * ∑ ω, p ω * max (Z ω - η) 0 := by
    have hpt (ω : Ω) : p ω * Z ω ≤ p ω * (η + (1 - α)⁻¹ * max (Z ω - η) 0) :=
      mul_le_mul_of_nonneg_left (by
        have h1 := le_max_left (Z ω - η) 0
        have h2 := le_mul_of_one_le_left (le_max_right (Z ω - η) 0) hinv
        linarith) (hp.nonneg ω)
    refine (sum_le_sum (s := Finset.univ) fun ω _ ↦ hpt ω).trans_eq ?_
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, hp.sum_eq_one, one_mul,
      mul_left_comm _ (1 - α)⁻¹, ← mul_sum]
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · simpa [finCVaR_of_nonpos p le_rfl] using hlow y
  · rw [finCVaR_eq_sInf_rockafellarUryasev hp ⟨hα0, hα.2⟩]
    exact csInf_le ⟨_, fun _ ⟨η, hη⟩ ↦ by dsimp only at hη; exact hη ▸ hlow η⟩ ⟨y, rfl⟩

/-- Instantaneous $t$-step future-reward CVaR `\mathrm{CVaR}_\alpha(\tilde R_t^{s, u})`. -/
noncomputable def futureCVaRStep [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ)
    (α : ℝ) (s : S) (u : HistoryPolicy M) (t : ℕ) : ℝ :=
  have _ : Nonempty A := ⟨(M.adm_nonempty s).choose⟩
  finCVaR (stepTripleDist M s u t) α (fun q ↦ r_tilde q.1.1 q.1.2 q.2)
lemma futureCVaRStep_def [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ)
    (α : ℝ) (s : S) (u : HistoryPolicy M) (t : ℕ) :
    have _ : Nonempty A := ⟨(M.adm_nonempty s).choose⟩
    futureCVaRStep M r_tilde α s u t =
      finCVaR (stepTripleDist M s u t) α (fun q ↦ r_tilde q.1.1 q.1.2 q.2) := by rfl

/-- Instantaneous $t$-step expected future reward `\mathbb{E}(\tilde R_t^{s, u})`. -/
noncomputable def futureMeanStep (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ) (s : S)
    (u : HistoryPolicy M) (t : ℕ) : ℝ :=
  ∑ q : (S × A) × S, stepTripleDist M s u t q * r_tilde q.1.1 q.1.2 q.2
lemma futureMeanStep_def (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ) (s : S)
    (u : HistoryPolicy M) (t : ℕ) : futureMeanStep M r_tilde s u t =
      ∑ q : (S × A) × S, stepTripleDist M s u t q * r_tilde q.1.1 q.1.2 q.2 := by rfl

/-- Horizon-`N` Cesàro average of `futureCVaRStep + β * futureMeanStep`. -/
noncomputable def cesaroFutureMeanCVaR [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) (α β : ℝ) (s : S) (u : HistoryPolicy M) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ t ∈ range N,
    (futureCVaRStep M r_tilde α s u t + β * futureMeanStep M r_tilde s u t)
lemma cesaroFutureMeanCVaR_def [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ)
    (α β : ℝ) (s : S) (u : HistoryPolicy M) (N : ℕ) : cesaroFutureMeanCVaR M r_tilde α β s u N =
      (1 / (N : ℝ)) * ∑ t ∈ range N,
        (futureCVaRStep M r_tilde α s u t + β * futureMeanStep M r_tilde s u t) := by rfl

lemma eventually_cesaroFutureMeanCVaR_mem_Icc [Nonempty S] (M : FiniteAdmMDP S A)
    (r : S → A → S → ℝ) {α β : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (hβ : 0 ≤ β)
    (s : S) (u : HistoryPolicy M) : ∀ᶠ N in atTop, cesaroFutureMeanCVaR M r α β s u N ∈
      Icc ((1 + β) * futureMinReward M r) ((1 + β) * futureMaxReward M r) := by
  have _ : Nonempty A := ⟨(M.adm_nonempty s).choose⟩
  have hstep (t : ℕ) : futureCVaRStep M r α s u t + β * futureMeanStep M r s u t ∈
      Icc ((1 + β) * futureMinReward M r) ((1 + β) * futureMaxReward M r) := by
    have hp := isProbDist_stepTripleDist M s u t
    have h0 (q : (S × A) × S) (hq : q.1.2 ∉ M.adm q.1.1) : stepTripleDist M s u t q = 0 := by
      rw [stepTripleDist_apply, stepDist_zero_of_notMem M s u t hq, zero_mul]
    have hc : futureCVaRStep M r α s u t ∈ Icc (futureMinReward M r) (futureMaxReward M r) := by
      rw [futureCVaRStep_def, finCVaR_eq_extFutureReward M r hp h0 hα.2]
      exact finCVaR_mem_Icc hp ⟨hα.1, hα.2.le⟩ fun q ↦
        futureRewardInterval_def M r ▸ r_tilde_mem_futureRewardInterval M r (M.projAdm_mem _ _) _
    have hmlo : futureMinReward M r ≤ futureMeanStep M r s u t := by
      rw [futureMeanStep_def, ← one_mul (futureMinReward M r), ← hp.sum_eq_one, sum_mul]
      refine sum_le_sum fun q _ ↦ ?_; by_cases ha : q.1.2 ∈ M.adm q.1.1
      · exact mul_le_mul_of_nonneg_left
          (r_tilde_mem_futureRewardInterval M r ha q.2).1 (hp.nonneg q)
      · rw [h0 q ha, zero_mul, zero_mul]
    have hmhi : futureMeanStep M r s u t ≤ futureMaxReward M r := by
      rw [futureMeanStep_def, ← one_mul (futureMaxReward M r), ← hp.sum_eq_one, sum_mul]
      refine sum_le_sum fun q _ ↦ ?_; by_cases ha : q.1.2 ∈ M.adm q.1.1
      · exact mul_le_mul_of_nonneg_left
          (r_tilde_mem_futureRewardInterval M r ha q.2).2 (hp.nonneg q)
      · rw [h0 q ha, zero_mul, zero_mul]
    exact ⟨by nlinarith [hc.1], by nlinarith [hc.2]⟩
  filter_upwards [eventually_ge_atTop 1] with N hN; have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1 : (N : ℝ) * ((1 + β) * futureMinReward M r) ≤ ∑ t ∈ range N,
      (futureCVaRStep M r α s u t + β * futureMeanStep M r s u t) := by
    simpa [nsmul_eq_mul] using sum_le_sum (s := range N) fun t _ ↦ (hstep t).1
  have h2 : ∑ t ∈ range N, (futureCVaRStep M r α s u t + β * futureMeanStep M r s u t) ≤
      (N : ℝ) * ((1 + β) * futureMaxReward M r) := by
    simpa [nsmul_eq_mul] using sum_le_sum (s := range N) fun t _ ↦ (hstep t).2
  rw [cesaroFutureMeanCVaR_def]; exact ⟨(le_of_eq (by field_simp [hNpos.ne'])).trans
    (mul_le_mul_of_nonneg_left h1 (by positivity)),
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by field_simp [hNpos.ne'])⟩

/-- Limsup long-run future-reward mean-CVaR. -/
noncomputable def futureMeanCVaRUpper [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) (α β : ℝ) (s : S) (u : HistoryPolicy M) : ℝ :=
  limsup (cesaroFutureMeanCVaR M r_tilde α β s u) atTop
lemma futureMeanCVaRUpper_def [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ)
    (α β : ℝ) (s : S) (u : HistoryPolicy M) : futureMeanCVaRUpper M r_tilde α β s u =
      limsup (cesaroFutureMeanCVaR M r_tilde α β s u) atTop := by rfl

/-- Liminf long-run future-reward mean-CVaR. -/
noncomputable def futureMeanCVaRLower [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) (α β : ℝ) (s : S) (u : HistoryPolicy M) : ℝ :=
  liminf (cesaroFutureMeanCVaR M r_tilde α β s u) atTop
lemma futureMeanCVaRLower_def [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ)
    (α β : ℝ) (s : S) (u : HistoryPolicy M) : futureMeanCVaRLower M r_tilde α β s u =
      liminf (cesaroFutureMeanCVaR M r_tilde α β s u) atTop := by rfl

/-- Predicate that the Cesàro future-reward mean-CVaR limit exists from every initial state. -/
def HasLongRunFutureMeanCVaR [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ)
    (α β : ℝ) (u : HistoryPolicy M) : Prop :=
  ∀ s : S, futureMeanCVaRUpper M r_tilde α β s u = futureMeanCVaRLower M r_tilde α β s u
lemma hasLongRunFutureMeanCVaR_def [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ)
    (α β : ℝ) (u : HistoryPolicy M) : HasLongRunFutureMeanCVaR M r_tilde α β u = (∀ s : S,
      futureMeanCVaRUpper M r_tilde α β s u = futureMeanCVaRLower M r_tilde α β s u) := by rfl
@[simp, grind =] lemma hasLongRunFutureMeanCVaR_iff [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) (α β : ℝ) (u : HistoryPolicy M) :
    HasLongRunFutureMeanCVaR M r_tilde α β u ↔ ∀ s : S,
      futureMeanCVaRUpper M r_tilde α β s u = futureMeanCVaRLower M r_tilde α β s u := Iff.rfl

/-- Long-run future-reward mean-CVaR `J_\beta^u(s)`. -/
noncomputable def longRunFutureMeanCVaR [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) (α β : ℝ) (s : S) (u : HistoryPolicy M) : ℝ :=
  futureMeanCVaRLower M r_tilde α β s u
lemma longRunFutureMeanCVaR_def [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ)
    (α β : ℝ) (s : S) (u : HistoryPolicy M) :
    longRunFutureMeanCVaR M r_tilde α β s u = futureMeanCVaRLower M r_tilde α β s u := by rfl

/-- Optimal long-run future-reward mean-CVaR `J_\beta^*(s)` over well-defined policies. -/
noncomputable def optFutureMeanCVaR [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ)
    (α β : ℝ) (s : S) : ℝ :=
  sSup ((fun u : HistoryPolicy M ↦ longRunFutureMeanCVaR M r_tilde α β s u) ''
    {u | HasLongRunFutureMeanCVaR M r_tilde α β u})
lemma optFutureMeanCVaR_def [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ)
    (α β : ℝ) (s : S) : optFutureMeanCVaR M r_tilde α β s =
      sSup ((fun u : HistoryPolicy M ↦ longRunFutureMeanCVaR M r_tilde α β s u) ''
        {u | HasLongRunFutureMeanCVaR M r_tilde α β u}) := by rfl

lemma futureMeanCVaRLower_le_upper [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ)
    {α β : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (hβ : 0 ≤ β) (s : S) (u : HistoryPolicy M) :
    futureMeanCVaRLower M r_tilde α β s u ≤ futureMeanCVaRUpper M r_tilde α β s u :=
  liminf_le_limsup_of_eventually_mem_Icc
    (eventually_cesaroFutureMeanCVaR_mem_Icc M r_tilde hα hβ s u)

lemma longRunFutureMeanCVaR_le_optFutureMeanCVaR [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) {α β : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (hβ : 0 ≤ β)
    (s : S) {u : HistoryPolicy M} (hu : HasLongRunFutureMeanCVaR M r_tilde α β u) :
    longRunFutureMeanCVaR M r_tilde α β s u ≤ optFutureMeanCVaR M r_tilde α β s := by
  refine optFutureMeanCVaR_def M r_tilde α β s ▸ le_csSup ⟨(1 + β) * futureMaxReward M r_tilde,
    ?_⟩ ⟨u, hu, rfl⟩
  rintro _ ⟨v, _, rfl⟩
  have hf := eventually_cesaroFutureMeanCVaR_mem_Icc M r_tilde hα hβ s v
  exact (liminf_le_limsup_of_eventually_mem_Icc hf).trans (limsup_le_of_eventually_mem_Icc hf)

lemma futureMeanCVaRUpper_markovPolicyOfHistory [Nonempty S] (M : FiniteAdmMDP S A)
    (r : S → A → S → ℝ) (α β : ℝ) (s : S) (u : HistoryPolicy M) (d₀ : StationaryPolicy M) :
    futureMeanCVaRUpper M r α β s (markovPolicyOfHistory M s u d₀).toHistoryPolicy =
      futureMeanCVaRUpper M r α β s u := by
  have heq (t : ℕ) : stepTripleDist M s (markovPolicyOfHistory M s u d₀).toHistoryPolicy t =
      stepTripleDist M s u t := funext fun q ↦ by simp_rw [stepTripleDist_apply,
        stepDist_markovPolicyOfHistory]
  rw [futureMeanCVaRUpper_def, futureMeanCVaRUpper_def]; congr 1; funext N
  simp_rw [cesaroFutureMeanCVaR_def, futureCVaRStep_def, futureMeanStep_def, heq]

/-- Steady-state transition-triple occupancy distribution `\pi^d(i, a) P(j | i, a)`. -/
noncomputable def stationaryTripleOccup [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (d : StationaryPolicy M) (q : (S × A) × S) : ℝ :=
  stationaryOccup M hErg d q.1 * M.extKernel q.1.1 q.1.2 q.2
lemma stationaryTripleOccup_def [DecidableEq S] (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M)
    (d : StationaryPolicy M) : stationaryTripleOccup M hErg d =
      fun q ↦ stationaryOccup M hErg d q.1 * M.extKernel q.1.1 q.1.2 q.2 := by rfl
@[simp, grind =] lemma stationaryTripleOccup_apply [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (d : StationaryPolicy M) (q : (S × A) × S) :
    stationaryTripleOccup M hErg d q =
      stationaryOccup M hErg d q.1 * M.extKernel q.1.1 q.1.2 q.2 := by rfl

lemma isProbDist_stationaryTripleOccup [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (d : StationaryPolicy M) :
    IsProbDist (stationaryTripleOccup M hErg d) :=
  isProbDist_triple M (isProbDist_stationaryOccup M hErg d)

/-- Steady-state future-reward mean-CVaR under stationary policy `d`. -/
noncomputable def stationaryFutureMeanCVaR [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (r_tilde : S → A → S → ℝ) (α β : ℝ) (d : StationaryPolicy M) : ℝ :=
  have _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
  finCVaR (stationaryTripleOccup M hErg d) α (fun q ↦ r_tilde q.1.1 q.1.2 q.2) +
    β * ∑ q : (S × A) × S, stationaryTripleOccup M hErg d q * r_tilde q.1.1 q.1.2 q.2
lemma stationaryFutureMeanCVaR_def [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (r_tilde : S → A → S → ℝ) (α β : ℝ) (d : StationaryPolicy M) :
    have _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
    stationaryFutureMeanCVaR M hErg r_tilde α β d =
      finCVaR (stationaryTripleOccup M hErg d) α (fun q ↦ r_tilde q.1.1 q.1.2 q.2) +
        β * ∑ q : (S × A) × S, stationaryTripleOccup M hErg d q * r_tilde q.1.1 q.1.2 q.2 := by
  rfl

lemma tendsto_cesaroFutureMeanCVaR_of_stepDist [Nonempty S] (M : FiniteAdmMDP S A)
    (r : S → A → S → ℝ) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (β : ℝ) (s : S)
    (u : HistoryPolicy M) {x : S × A → ℝ} (hx : IsProbDist (tripleOf M x))
    (hlim : ∀ i a, Tendsto (fun t ↦ stepDist M s u t (i, a)) atTop (𝓝 (x (i, a)))) :
    have _ : Nonempty A := ⟨(M.adm_nonempty s).choose⟩
    Tendsto (cesaroFutureMeanCVaR M r α β s u) atTop
      (𝓝 (finCVaR (tripleOf M x) α (fun q ↦ r q.1.1 q.1.2 q.2) +
        β * ∑ q : (S × A) × S, tripleOf M x q * r q.1.1 q.1.2 q.2)) := by
  have _ : Nonempty A := ⟨(M.adm_nonempty s).choose⟩
  have ht (q : (S × A) × S) :
      Tendsto (fun t ↦ stepTripleDist M s u t q) atTop (𝓝 (tripleOf M x q)) := by
    simp_rw [stepTripleDist_apply, tripleOf]; exact (hlim q.1.1 q.1.2).mul tendsto_const_nhds
  exact ((tendsto_finCVaR_of_tendsto (fun t ↦ isProbDist_stepTripleDist M s u t) hx hα
      (fun q ↦ r q.1.1 q.1.2 q.2) ht).add (tendsto_const_nhds.mul (tendsto_finsetSum _
      fun q _ ↦ (ht q).mul tendsto_const_nhds))).cesaro.congr
    fun N ↦ by simp_rw [cesaroFutureMeanCVaR_def, futureCVaRStep_def, futureMeanStep_def, one_div]

/-- Cesàro future-reward mean-CVaR under `d` converges to `stationaryFutureMeanCVaR`. -/
theorem tendsto_cesaroFutureMeanCVaR_stationary [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) (r_tilde : S → A → S → ℝ)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (β : ℝ) (s : S) (d : StationaryPolicy M) :
    Tendsto (cesaroFutureMeanCVaR M r_tilde α β s d.toHistoryPolicy) atTop
      (𝓝 (stationaryFutureMeanCVaR M hErg r_tilde α β d)) :=
  tendsto_cesaroFutureMeanCVaR_of_stepDist M r_tilde hα β s d.toHistoryPolicy
    (isProbDist_stationaryTripleOccup M hErg d) (tendsto_stepDist_stationaryOccup M hErg d s)

theorem hasLongRunFutureMeanCVaR_stationary [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (r_tilde : S → A → S → ℝ) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    (β : ℝ) (d : StationaryPolicy M) : HasLongRunFutureMeanCVaR M r_tilde α β d.toHistoryPolicy :=
  fun s ↦ by
    have ht := tendsto_cesaroFutureMeanCVaR_stationary M hErg r_tilde hα β s d
    rw [futureMeanCVaRUpper_def, futureMeanCVaRLower_def, ht.limsup_eq, ht.liminf_eq]

theorem longRunFutureMeanCVaR_stationary_eq [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (r_tilde : S → A → S → ℝ) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    (β : ℝ) (s : S) (d : StationaryPolicy M) :
    longRunFutureMeanCVaR M r_tilde α β s d.toHistoryPolicy =
      stationaryFutureMeanCVaR M hErg r_tilde α β d :=
  (tendsto_cesaroFutureMeanCVaR_stationary M hErg r_tilde hα β s d).liminf_eq

/-- Mean-CVaR saddle objective for future-state-dependent rewards (`\label{equ:max_CVaR1}`). -/
noncomputable def futureMeanCVaRSaddleObj (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ)
    (α β : ℝ) (x : S × A → ℝ) (y : ℝ) : ℝ :=
  ∑ p ∈ M.admPairs, x p * ∑ j : S, M.P p.1 p.2 j *
    (y + (1 - α)⁻¹ * max (r_tilde p.1 p.2 j - y) 0 + β * r_tilde p.1 p.2 j)
lemma futureMeanCVaRSaddleObj_def (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ) (α β : ℝ) :
    futureMeanCVaRSaddleObj M r_tilde α β = fun x y ↦ ∑ p ∈ M.admPairs, x p * ∑ j : S,
      M.P p.1 p.2 j * (y + (1 - α)⁻¹ * max (r_tilde p.1 p.2 j - y) 0 +
        β * r_tilde p.1 p.2 j) := by rfl
@[simp, grind =] lemma futureMeanCVaRSaddleObj_apply (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) (α β : ℝ) (x : S × A → ℝ) (y : ℝ) :
    futureMeanCVaRSaddleObj M r_tilde α β x y = ∑ p ∈ M.admPairs, x p * ∑ j : S,
      M.P p.1 p.2 j * (y + (1 - α)⁻¹ * max (r_tilde p.1 p.2 j - y) 0 +
        β * r_tilde p.1 p.2 j) := by rfl

lemma sum_P_lin (M : FiniteAdmMDP S A) {p : S × A} (hp : p ∈ M.admPairs) (y : ℝ)
    (f : S → ℝ) : ∑ j : S, M.P p.1 p.2 j * (y + f j) = y + ∑ j : S, M.P p.1 p.2 j * f j := by
  simp_rw [mul_add, sum_add_distrib, ← sum_mul, M.P_sum_eq_one p.1 p.2 ((M.mem_admPairs p).mp hp),
    one_mul]

lemma sum_admPairs_P_eq_triple (M : FiniteAdmMDP S A) {w : S × A → ℝ}
    (hzero : ∀ i a, a ∉ M.adm i → w (i, a) = 0) (f : S → A → S → ℝ) :
    ∑ p ∈ M.admPairs, w p * ∑ j : S, M.P p.1 p.2 j * f p.1 p.2 j =
      ∑ q : (S × A) × S, tripleOf M w q * f q.1.1 q.1.2 q.2 := by
  rw [Fintype.sum_prod_type]
  refine (sum_congr rfl fun p hp ↦ ?_).trans (sum_subset (subset_univ M.admPairs) fun p _ hp ↦ by
    rw [M.mem_admPairs] at hp; simp [tripleOf, hzero p.1 p.2 hp])
  rw [M.mem_admPairs] at hp; rw [mul_sum]
  exact sum_congr rfl fun j _ ↦ by rw [tripleOf, M.extKernel_of_mem hp, mul_assoc]

lemma futureMeanCVaRSaddleObj_eq_triple {M : FiniteAdmMDP S A} {x : S × A → ℝ}
    (hx : x ∈ occupancyPolytope M) (r : S → A → S → ℝ) (α β y : ℝ) :
    futureMeanCVaRSaddleObj M r α β x y =
      y + (1 - α)⁻¹ * ∑ q : (S × A) × S, tripleOf M x q * max (r q.1.1 q.1.2 q.2 - y) 0 +
        β * ∑ q : (S × A) × S, tripleOf M x q * r q.1.1 q.1.2 q.2 := by
  rcases (mem_occupancyPolytope_iff M).mp hx with ⟨hzero, _, hsum1, _⟩
  have hadm : ∑ p ∈ M.admPairs, x p = 1 :=
    (sum_subset (subset_univ M.admPairs) fun p _ hp ↦
      hzero p.1 p.2 (by rwa [M.mem_admPairs] at hp)).trans hsum1
  rw [futureMeanCVaRSaddleObj_apply, sum_congr rfl fun p hp ↦ show x p * ∑ j, M.P p.1 p.2 j *
      (y + (1 - α)⁻¹ * max (r p.1 p.2 j - y) 0 + β * r p.1 p.2 j) = x p * y + (1 - α)⁻¹ *
      (x p * ∑ j, M.P p.1 p.2 j * max (r p.1 p.2 j - y) 0) +
      β * (x p * ∑ j, M.P p.1 p.2 j * r p.1 p.2 j) from by
    simp_rw [add_assoc, sum_P_lin M hp, mul_add, sum_add_distrib, mul_left_comm (M.P _ _ _),
      ← mul_sum]; ring]
  simp_rw [sum_add_distrib, ← sum_mul, ← mul_sum, hadm, one_mul]
  rw [sum_admPairs_P_eq_triple M hzero (fun i a j ↦ max (r i a j - y) 0),
    sum_admPairs_P_eq_triple M hzero r]

lemma futureMeanCVaRSaddleObj_zero_min [Nonempty S] {M : FiniteAdmMDP S A}
    {x : S × A → ℝ} (hx : x ∈ occupancyPolytope M) (r : S → A → S → ℝ) (β : ℝ) :
    futureMeanCVaRSaddleObj M r 0 β x (futureMinReward M r) =
      ∑ q : (S × A) × S, tripleOf M x q * r q.1.1 q.1.2 q.2 +
        β * ∑ q : (S × A) × S, tripleOf M x q * r q.1.1 q.1.2 q.2 := by
  have hprob := isProbDist_triple M (isProbDist_of_mem_occupancyPolytope hx)
  have hzero := ((mem_occupancyPolytope_iff M).mp hx).1
  rw [futureMeanCVaRSaddleObj_eq_triple hx r 0 β (futureMinReward M r), sub_zero, inv_one, one_mul]
  have hmax : ∑ q : (S × A) × S, tripleOf M x q * max (r q.1.1 q.1.2 q.2 - futureMinReward M r) 0 =
      (∑ q, tripleOf M x q * r q.1.1 q.1.2 q.2) - (∑ q, tripleOf M x q) * futureMinReward M r := by
    rw [sum_mul, ← sum_sub_distrib]; refine sum_congr rfl fun q _ ↦ ?_
    by_cases ha : q.1.2 ∈ M.adm q.1.1
    · rw [max_eq_left (sub_nonneg.mpr (r_tilde_mem_futureRewardInterval M r ha q.2).1)]; ring
    · simp [tripleOf, hzero q.1.1 q.1.2 ha]
  rw [hmax, hprob.sum_eq_one, one_mul]; ring

lemma isLeast_futureMeanCVaRSaddleObj_rewardInterval [Nonempty S] (M : FiniteAdmMDP S A)
    (r : S → A → S → ℝ) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (β : ℝ) {x : S × A → ℝ}
    (hx : x ∈ occupancyPolytope M) :
    have _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
    IsLeast ((futureMeanCVaRSaddleObj M r α β x) '' futureRewardInterval M r)
      (finCVaR (tripleOf M x) α (fun q ↦ r q.1.1 q.1.2 q.2) +
        β * ∑ q : (S × A) × S, tripleOf M x q * r q.1.1 q.1.2 q.2) := by
  let _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩; dsimp only
  have hprob := isProbDist_triple M (isProbDist_of_mem_occupancyPolytope hx)
  have hq0 : ∀ q : (S × A) × S, q.1.2 ∉ M.adm q.1.1 → tripleOf M x q = 0 := fun q hq ↦ by
    simp [tripleOf, ((mem_occupancyPolytope_iff M).mp hx).1 q.1.1 q.1.2 hq]
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · obtain ⟨_, hne⟩ := futureRewardInterval_nonempty M r
    refine ⟨⟨futureMinReward M r, ⟨le_rfl, hne.1.trans hne.2⟩, by
      rw [finCVaR_of_nonpos _ le_rfl]; exact futureMeanCVaRSaddleObj_zero_min hx r β⟩,
      fun _ ⟨y, _, hy⟩ ↦ hy ▸ ?_⟩
    have hle := finCVaR_le_rockafellarUryasev hprob ⟨le_rfl, zero_lt_one⟩
      (fun q ↦ r q.1.1 q.1.2 q.2) y
    rw [finCVaR_of_nonpos _ le_rfl, sub_zero, inv_one, one_mul] at hle
    rw [finCVaR_of_nonpos _ le_rfl, futureMeanCVaRSaddleObj_eq_triple hx r 0 β y,
      sub_zero, inv_one, one_mul]
    exact add_le_add hle le_rfl
  · obtain ⟨⟨y₀, hy₀, hy₀_eq⟩, hmin⟩ := futureRewardInterval_def M r ▸
      isLeast_rockafellarUryasev_Icc hprob ⟨hα0, hα.2⟩ (fun q : (S × A) × S ↦
        futureRewardInterval_def M r ▸
          r_tilde_mem_futureRewardInterval M r (M.projAdm_mem q.1.1 q.1.2) q.2)
    dsimp only at hy₀_eq hmin
    have hy₀_eq' : y₀ + (1 - α)⁻¹ *
        ∑ q : (S × A) × S, tripleOf M x q * max (extFutureReward M r q.1.1 q.1.2 q.2 - y₀) 0 =
        finCVaR (tripleOf M x) α (fun q ↦ extFutureReward M r q.1.1 q.1.2 q.2) := hy₀_eq
    rw [finCVaR_eq_extFutureReward M r hprob hq0 hα.2]
    refine ⟨⟨y₀, hy₀, by rw [futureMeanCVaRSaddleObj_eq_triple hx r α β y₀,
      extFutureReward_sum_congr M r hq0 (fun v ↦ max (v - y₀) 0), hy₀_eq']⟩,
      fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ ?_⟩
    rw [futureMeanCVaRSaddleObj_eq_triple hx r α β y,
      extFutureReward_sum_congr M r hq0 (fun v ↦ max (v - y) 0)]
    exact add_le_add (hmin ⟨y, futureRewardInterval_def M r ▸ hy, rfl⟩) le_rfl

theorem stationaryFutureMeanCVaR_eq_sInf_saddleObj [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) (r_tilde : S → A → S → ℝ)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (β : ℝ) (d : StationaryPolicy M) :
    stationaryFutureMeanCVaR M hErg r_tilde α β d =
      sInf ((futureMeanCVaRSaddleObj M r_tilde α β (stationaryOccup M hErg d)) ''
        futureRewardInterval M r_tilde) := by
  have _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
  exact (isLeast_futureMeanCVaRSaddleObj_rewardInterval M r_tilde hα β
    (stationaryOccup_mem_occupancyPolytope M hErg d)).csInf_eq.symm

/-- Saddle point for the future-state-dependent mean-CVaR minimax problem. -/
def IsFutureMeanCVaRSaddlePoint [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ)
    (α β : ℝ) (xstar : S × A → ℝ) (ystar : ℝ) : Prop :=
  xstar ∈ occupancyPolytope M ∧ ystar ∈ futureRewardInterval M r_tilde ∧
    (∀ x ∈ occupancyPolytope M, futureMeanCVaRSaddleObj M r_tilde α β x ystar ≤
      futureMeanCVaRSaddleObj M r_tilde α β xstar ystar) ∧
    (∀ y ∈ futureRewardInterval M r_tilde, futureMeanCVaRSaddleObj M r_tilde α β xstar ystar ≤
      futureMeanCVaRSaddleObj M r_tilde α β xstar y)
lemma isFutureMeanCVaRSaddlePoint_def [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) (α β : ℝ) : IsFutureMeanCVaRSaddlePoint M r_tilde α β =
      fun xstar ystar ↦ xstar ∈ occupancyPolytope M ∧ ystar ∈ futureRewardInterval M r_tilde ∧
        (∀ x ∈ occupancyPolytope M, futureMeanCVaRSaddleObj M r_tilde α β x ystar ≤
          futureMeanCVaRSaddleObj M r_tilde α β xstar ystar) ∧
        (∀ y ∈ futureRewardInterval M r_tilde, futureMeanCVaRSaddleObj M r_tilde α β xstar ystar ≤
          futureMeanCVaRSaddleObj M r_tilde α β xstar y) := by rfl
@[simp, grind =] lemma isFutureMeanCVaRSaddlePoint_iff [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) (α β : ℝ) (xstar : S × A → ℝ) (ystar : ℝ) :
    IsFutureMeanCVaRSaddlePoint M r_tilde α β xstar ystar ↔
      xstar ∈ occupancyPolytope M ∧ ystar ∈ futureRewardInterval M r_tilde ∧
        (∀ x ∈ occupancyPolytope M, futureMeanCVaRSaddleObj M r_tilde α β x ystar ≤
          futureMeanCVaRSaddleObj M r_tilde α β xstar ystar) ∧
        (∀ y ∈ futureRewardInterval M r_tilde, futureMeanCVaRSaddleObj M r_tilde α β xstar ystar ≤
          futureMeanCVaRSaddleObj M r_tilde α β xstar y) := by exact Iff.rfl

/-- Saddle value `v^*` of the future-state-dependent mean-CVaR game. -/
noncomputable def futureMeanCVaRSaddleValue [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) (α β : ℝ) : ℝ :=
  GameTheory.maximinValue (futureRewardInterval M r_tilde) (occupancyPolytope M)
    (fun y x ↦ futureMeanCVaRSaddleObj M r_tilde α β x y)
lemma futureMeanCVaRSaddleValue_def [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ)
    (α β : ℝ) : futureMeanCVaRSaddleValue M r_tilde α β =
      GameTheory.maximinValue (futureRewardInterval M r_tilde) (occupancyPolytope M)
        (fun y x ↦ futureMeanCVaRSaddleObj M r_tilde α β x y) := by rfl

private lemma continuous_uncurry_futureMeanCVaRSaddleObj_swap (M : FiniteAdmMDP S A)
    (r : S → A → S → ℝ) (α β : ℝ) : Continuous (Function.uncurry fun (y : ℝ)
      (x : S × A → ℝ) ↦ futureMeanCVaRSaddleObj M r α β x y) := by
  change Continuous (fun q : ℝ × (S × A → ℝ) ↦ ∑ p ∈ M.admPairs, q.2 p * ∑ j : S, M.P p.1 p.2 j *
    (q.1 + (1 - α)⁻¹ * max (r p.1 p.2 j - q.1) 0 + β * r p.1 p.2 j)); fun_prop

lemma futureMeanCVaRSaddleObj_linear (M : FiniteAdmMDP S A) (r : S → A → S → ℝ)
    (α β y a b : ℝ) (u₁ u₂ : S × A → ℝ) : futureMeanCVaRSaddleObj M r α β (a • u₁ + b • u₂) y =
      a * futureMeanCVaRSaddleObj M r α β u₁ y + b * futureMeanCVaRSaddleObj M r α β u₂ y := by
  simp only [futureMeanCVaRSaddleObj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

private lemma convexOn_futureMeanCVaRSaddleObj_snd [Nonempty S] (M : FiniteAdmMDP S A)
    (r : S → A → S → ℝ) {α : ℝ} (hα : α < 1) (β : ℝ) {x : S × A → ℝ}
    (hx : x ∈ occupancyPolytope M) :
    ConvexOn ℝ (futureRewardInterval M r) (futureMeanCVaRSaddleObj M r α β x) := by
  have hx_nn := ((mem_occupancyPolytope_iff M).mp hx).2.1
  have hinv : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hα.le)
  refine ⟨convex_Icc _ _, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [futureMeanCVaRSaddleObj_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ sum_le_sum fun j _ ↦ ?_
  have hlin : r p.1 p.2 j - (a * y₁ + b * y₂) =
      a * (r p.1 p.2 j - y₁) + b * (r p.1 p.2 j - y₂) := by linear_combination -hab * r p.1 p.2 j
  have hmax : max (r p.1 p.2 j - (a * y₁ + b * y₂)) 0 ≤
      a * max (r p.1 p.2 j - y₁) 0 + b * max (r p.1 p.2 j - y₂) 0 :=
    max_le (hlin ▸ add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) (by positivity)
  have hstep : (a * y₁ + b * y₂) + (1 - α)⁻¹ * max (r p.1 p.2 j - (a * y₁ + b * y₂)) 0 +
      β * r p.1 p.2 j ≤ a * (y₁ + (1 - α)⁻¹ * max (r p.1 p.2 j - y₁) 0 + β * r p.1 p.2 j) +
      b * (y₂ + (1 - α)⁻¹ * max (r p.1 p.2 j - y₂) 0 + β * r p.1 p.2 j) := by
    nlinarith [mul_le_mul_of_nonneg_left hmax hinv,
      show β * r p.1 p.2 j = a * (β * r p.1 p.2 j) + b * (β * r p.1 p.2 j) by
        linear_combination -hab * (β * r p.1 p.2 j)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep
    (M.P_nonneg p.1 p.2 ((M.mem_admPairs p).mp hp) j)) (hx_nn p)).trans_eq (by ring)

private lemma saddle_quasiconvex_quasiconcave [Nonempty S] (M : FiniteAdmMDP S A)
    (r : S → A → S → ℝ) {α : ℝ} (hα : α < 1) (β : ℝ) :
    (∀ x ∈ occupancyPolytope M, QuasiconvexOn ℝ (futureRewardInterval M r)
      (fun y ↦ futureMeanCVaRSaddleObj M r α β x y)) ∧
    (∀ y ∈ futureRewardInterval M r, QuasiconcaveOn ℝ (occupancyPolytope M)
      (fun x ↦ futureMeanCVaRSaddleObj M r α β x y)) :=
  ⟨fun _ hx ↦ (convexOn_futureMeanCVaRSaddleObj_snd M r hα β hx).quasiconvexOn,
   fun y _ ↦ ConcaveOn.quasiconcaveOn ⟨convex_occupancyPolytope M,
    fun _ _ _ _ a b _ _ _ ↦ le_of_eq (futureMeanCVaRSaddleObj_linear M r α β y a b _ _).symm⟩⟩

/-- Existence of a saddle point `(xstar, ystar)` attaining `futureMeanCVaRSaddleValue`. -/
theorem exists_isFutureMeanCVaRSaddlePoint [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) {α : ℝ} (hα : α < 1) (β : ℝ) :
    ∃ xstar ystar, IsFutureMeanCVaRSaddlePoint M r_tilde α β xstar ystar ∧
      futureMeanCVaRSaddleObj M r_tilde α β xstar ystar =
        futureMeanCVaRSaddleValue M r_tilde α β := by
  have hq := saddle_quasiconvex_quasiconcave M r_tilde hα β
  obtain ⟨ystar, hy, xstar, hx, hsaddle, hval₁, _⟩ :=
    GameTheory.exists_isSaddlePointOn_and_value_of_quasiconvexOn_quasiconcaveOn
      (futureRewardInterval_nonempty M r_tilde) (futureRewardInterval_def M r_tilde ▸ isCompact_Icc)
      (occupancyPolytope_nonempty M) (isCompact_occupancyPolytope M)
      (continuous_uncurry_futureMeanCVaRSaddleObj_swap M r_tilde α β).continuousOn hq.1 hq.2
  exact ⟨xstar, ystar, (isFutureMeanCVaRSaddlePoint_iff M r_tilde α β xstar ystar).mpr
    ⟨hx, hy, fun x hx' ↦ hsaddle ystar hy x hx', fun y hy' ↦ hsaddle y hy' xstar hx⟩,
    by rw [futureMeanCVaRSaddleValue_def, hval₁]⟩

/-- Minimax equality for `futureMeanCVaRSaddleObj`. -/
theorem maximin_futureMeanCVaRSaddleObj_eq_minimax [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) {α : ℝ} (hα : α < 1) (β : ℝ) :
    sSup ((fun x ↦ sInf ((futureMeanCVaRSaddleObj M r_tilde α β x) ''
      futureRewardInterval M r_tilde)) '' occupancyPolytope M) =
      sInf ((fun y ↦ sSup ((fun x ↦ futureMeanCVaRSaddleObj M r_tilde α β x y) ''
        occupancyPolytope M)) '' futureRewardInterval M r_tilde) := by
  have hq := saddle_quasiconvex_quasiconcave M r_tilde hα β
  have heq := GameTheory.maximinValue_eq_minimaxValue_of_quasiconvexOn_quasiconcaveOn
    (futureRewardInterval_nonempty M r_tilde) (futureRewardInterval_def M r_tilde ▸ isCompact_Icc)
    (occupancyPolytope_nonempty M) (isCompact_occupancyPolytope M)
    (continuous_uncurry_futureMeanCVaRSaddleObj_swap M r_tilde α β).continuousOn hq.1 hq.2
  rwa [GameTheory.maximinValue_def, GameTheory.minimaxValue_def] at heq


end FutureRewardFramework

end Papers.arxiv_2312_01586
