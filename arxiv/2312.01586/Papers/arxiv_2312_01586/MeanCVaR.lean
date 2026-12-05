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
import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost
import PaperLib.Probability.MarkovChain.Unichain

/-!
# Long-Run Mean-CVaR Criteria and Saddle-Point Reduction

Section 5 (`\label{sec:exten}`, first half) of Xia–Yu–Glynn (`arXiv:2312.01586v1`), proved under
standard Lean axioms: long-run average reward, mean-CVaR metric (`\label{equ:mean_cvar}`),
saddle-point reduction (`\label{equ:mean_saddle}`), minimax equality, and existence of optimal
stationary randomized policies for mean-CVaR.

## Main declarations

* `Papers.«arxiv-2312.01586».meanStep`, `Papers.«arxiv-2312.01586».cesaroMean`,
  `Papers.«arxiv-2312.01586».longRunMean`, `Papers.«arxiv-2312.01586».stationaryMean`.
* `Papers.«arxiv-2312.01586».cesaroMeanCVaR`, `Papers.«arxiv-2312.01586».longRunMeanCVaR`,
  `Papers.«arxiv-2312.01586».optMeanCVaR`, `Papers.«arxiv-2312.01586».stationaryMeanCVaR`.
* `Papers.«arxiv-2312.01586».meanSaddleObj`, `Papers.«arxiv-2312.01586».IsMeanCVaRSaddlePoint`,
  `Papers.«arxiv-2312.01586».meanSaddleValue`,
  `Papers.«arxiv-2312.01586».exists_isMeanCVaRSaddlePoint`,
  `Papers.«arxiv-2312.01586».maximin_meanSaddleObj_eq_minimax_meanSaddleObj`.
* `Papers.«arxiv-2312.01586».meanCVaRUpper_le_meanSaddleValue`,
  `Papers.«arxiv-2312.01586».optMeanCVaR_eq_meanSaddleValue`,
  `Papers.«arxiv-2312.01586».stationaryPolicy_optimal_meanCVaR_of_eq`,
  `Papers.«arxiv-2312.01586».exists_stationaryPolicy_optimal_meanCVaR`,
  `Papers.«arxiv-2312.01586».forall_isMaxOn_stationaryMeanCVaR_attains_optMeanCVaR`.
-/

public section

open Filter Finset ProbabilityTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2312_01586

variable {S A : Type*} [Fintype S] [Fintype A]

/-! ### Part 1: Long-Run Average Reward and Mean-CVaR Criteria -/

/-- Instantaneous `t`-step expected reward `E[R_t^{s, u}]`. -/
noncomputable def meanStep (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) (t : ℕ) : ℝ :=
  ∑ p : S × A, stepDist M s u t p * M.extReward p.1 p.2
lemma meanStep_def (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) :
    meanStep M s u = fun t ↦ ∑ p : S × A, stepDist M s u t p * M.extReward p.1 p.2 := by rfl
@[simp, grind =] lemma meanStep_apply (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M)
    (t : ℕ) : meanStep M s u t = ∑ p : S × A, stepDist M s u t p * M.extReward p.1 p.2 := by rfl
lemma meanStep_mem_rewardInterval [Nonempty S] (M : FiniteAdmMDP S A) (s : S)
    (u : HistoryPolicy M) (t : ℕ) : meanStep M s u t ∈ M.rewardInterval := by
  have hp := isProbDist_stepDist M s u t; rw [meanStep_apply, M.rewardInterval_def]
  have hr (p : S × A) := M.rewardInterval_def ▸ M.extReward_mem_rewardInterval p.1 p.2
  have hb (c : ℝ) : ∑ p : S × A, stepDist M s u t p * c = c := by
    rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
  exact ⟨(hb _).symm.le.trans (Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hr p).1
      (hp.nonneg p)),
    (Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hr p).2 (hp.nonneg p)).trans_eq
      (hb _)⟩

/-- Horizon-`N` Cesàro average reward `(1 / N) * ∑_{t < N} E[R_t^{s, u}]`. -/
noncomputable def cesaroMean (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, meanStep M s u t
lemma cesaroMean_def (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) (N : ℕ) :
    cesaroMean M s u N = (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, meanStep M s u t := by rfl

private lemma cesaro_mem_Icc_of_step {f : ℕ → ℝ} {a b : ℝ} (hf : ∀ t, f t ∈ Set.Icc a b) :
    ∀ᶠ N : ℕ in atTop, (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, f t ∈ Set.Icc a b := by
  filter_upwards [eventually_ge_atTop 1] with N hN; have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : (N : ℝ) * a ≤ ∑ t ∈ Finset.range N, f t := by
    simpa [Finset.card_range, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range N) fun t _ ↦ (hf t).1
  have h2 : ∑ t ∈ Finset.range N, f t ≤ (N : ℝ) * b := by
    simpa [Finset.card_range, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range N) fun t _ ↦ (hf t).2
  rw [one_div, inv_mul_eq_div]
  exact ⟨(le_div_iff₀ hNp).mpr (by linarith), (div_le_iff₀ hNp).mpr (by linarith)⟩

lemma eventually_cesaroMean_mem_rewardInterval [Nonempty S] (M : FiniteAdmMDP S A) (s : S)
    (u : HistoryPolicy M) : ∀ᶠ N in atTop, cesaroMean M s u N ∈ M.rewardInterval :=
  M.rewardInterval_def ▸ cesaro_mem_Icc_of_step fun t ↦
    M.rewardInterval_def ▸ meanStep_mem_rewardInterval M s u t

/-- Upper long-run average reward `\eta_+^u(s)`. -/
noncomputable def etaUpper (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) : ℝ :=
  Filter.limsup (cesaroMean M s u) Filter.atTop
lemma etaUpper_def (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) :
    etaUpper M s u = Filter.limsup (cesaroMean M s u) Filter.atTop := by rfl
/-- Lower long-run average reward `\eta_-^u(s)`. -/
noncomputable def etaLower (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) : ℝ :=
  Filter.liminf (cesaroMean M s u) Filter.atTop
lemma etaLower_def (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) :
    etaLower M s u = Filter.liminf (cesaroMean M s u) Filter.atTop := by rfl
/-- Predicate that `cesaroMean M s u` converges (`etaUpper = etaLower`) for all `s`. -/
def HasLongRunMean (M : FiniteAdmMDP S A) (u : HistoryPolicy M) : Prop :=
  ∀ s : S, etaUpper M s u = etaLower M s u
lemma hasLongRunMean_def (M : FiniteAdmMDP S A) (u : HistoryPolicy M) :
    HasLongRunMean M u = (∀ s : S, etaUpper M s u = etaLower M s u) := by rfl
@[simp, grind =] lemma hasLongRunMean_iff (M : FiniteAdmMDP S A) (u : HistoryPolicy M) :
    HasLongRunMean M u ↔ ∀ s : S, etaUpper M s u = etaLower M s u := by rfl
/-- Well-defined long-run average reward `\eta^u(s)`. -/
noncomputable def longRunMean (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) : ℝ :=
  etaLower M s u
lemma longRunMean_def (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) :
    longRunMean M s u = etaLower M s u := by rfl
theorem tendsto_cesaroMean_longRunMean [Nonempty S] (M : FiniteAdmMDP S A) {u : HistoryPolicy M}
    (hu : HasLongRunMean M u) (s : S) :
    Tendsto (cesaroMean M s u) atTop (𝓝 (longRunMean M s u)) := by
  have hf := M.rewardInterval_def ▸ eventually_cesaroMean_mem_rewardInterval M s u
  have huc := (hasLongRunMean_iff M u).mp hu s; rw [etaUpper_def, etaLower_def] at huc
  rw [longRunMean_def, etaLower_def]; exact tendsto_of_le_liminf_of_limsup_le le_rfl huc.le
    (Filter.isBoundedUnder_le_of_eventually_mem_Icc hf)
    (Filter.isBoundedUnder_ge_of_eventually_mem_Icc hf)

/-- Steady-state average reward under stationary randomized policy `d`. -/
noncomputable def stationaryMean [DecidableEq S] (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M)
    (d : StationaryPolicy M) : ℝ := ∑ p : S × A, stationaryOccup M hErg d p * M.extReward p.1 p.2
lemma stationaryMean_def [DecidableEq S] (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M)
    (d : StationaryPolicy M) : stationaryMean M hErg d =
      ∑ p : S × A, stationaryOccup M hErg d p * M.extReward p.1 p.2 := by rfl
theorem tendsto_cesaroMean_stationaryMean [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (s : S) (d : StationaryPolicy M) :
    Tendsto (cesaroMean M s d.toHistoryPolicy) atTop (𝓝 (stationaryMean M hErg d)) := by
  have _ : Nonempty S := (hErg.isUnichain d).nonempty
  have _ : Nonempty A := ⟨(M.adm_nonempty s).choose⟩
  rw [show cesaroMean M s d.toHistoryPolicy = cesaroCVaR M 0 s d.toHistoryPolicy from
      funext fun _ ↦ by
        rw [cesaroMean_def, cesaroCVaR_def]; congr 2; ext _
        rw [meanStep_apply, cvarStep_def, finCVaR_of_nonpos _ le_rfl]; rfl,
    show stationaryMean M hErg d = stationaryCVaR M hErg 0 d from
      by rw [stationaryMean_def, stationaryCVaR_def, finCVaR_of_nonpos _ le_rfl]; rfl]
  exact tendsto_cesaroCVaR_stationaryCVaR M hErg (by norm_num : (0 : ℝ) ∈ Set.Ico 0 1) s d
theorem hasLongRunMean_stationary [DecidableEq S] (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M)
    (d : StationaryPolicy M) : HasLongRunMean M d.toHistoryPolicy := fun s ↦ by
  have h := tendsto_cesaroMean_stationaryMean M hErg s d
  rw [etaUpper_def, etaLower_def, h.limsup_eq, h.liminf_eq]
theorem longRunMean_stationary_eq [DecidableEq S] (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M)
    (s : S) (d : StationaryPolicy M) :
    longRunMean M s d.toHistoryPolicy = stationaryMean M hErg d :=
  (tendsto_cesaroMean_stationaryMean M hErg s d).liminf_eq

/-- Horizon-`N` Cesàro mean-CVaR average `(1 / N) * ∑_{t < N} (cvarStep + β * meanStep)`. -/
noncomputable def cesaroMeanCVaR [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) (s : S)
    (u : HistoryPolicy M) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, (cvarStep M α s u t + β * meanStep M s u t)
lemma cesaroMeanCVaR_def [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) (s : S)
    (u : HistoryPolicy M) (N : ℕ) : cesaroMeanCVaR M α β s u N =
      (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, (cvarStep M α s u t + β * meanStep M s u t) := by rfl
lemma cesaroMeanCVaR_eq_add [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) (s : S)
    (u : HistoryPolicy M) (N : ℕ) :
    cesaroMeanCVaR M α β s u N = cesaroCVaR M α s u N + β * cesaroMean M s u N := by
  rw [cesaroMeanCVaR_def, cesaroCVaR_def, cesaroMean_def, Finset.sum_add_distrib,
    ← Finset.mul_sum]; ring

private lemma eventually_cesaroMeanCVaR_mem_Icc [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) (s : S) (u : HistoryPolicy M) :
    ∀ᶠ N in atTop, cesaroMeanCVaR M α β s u N ∈
      Set.Icc (M.minReward + min (β * M.minReward) (β * M.maxReward))
        (M.maxReward + max (β * M.minReward) (β * M.maxReward)) := by
  refine cesaro_mem_Icc_of_step fun t ↦ ?_
  have hc := M.rewardInterval_def ▸ cvarStep_mem_rewardInterval M hα s u t
  have hm := M.rewardInterval_def ▸ meanStep_mem_rewardInterval M s u t
  rcases le_total 0 β with hβ | hβ
  · exact ⟨add_le_add hc.1 ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left hm.1 hβ)),
      add_le_add hc.2 ((mul_le_mul_of_nonneg_left hm.2 hβ).trans (le_max_right _ _))⟩
  · exact ⟨add_le_add hc.1 ((min_le_right _ _).trans (mul_le_mul_of_nonpos_left hm.2 hβ)),
      add_le_add hc.2 ((mul_le_mul_of_nonpos_left hm.1 hβ).trans (le_max_left _ _))⟩

/-- Limsup long-run mean-CVaR value. -/
noncomputable def meanCVaRUpper [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) (s : S)
    (u : HistoryPolicy M) : ℝ := Filter.limsup (cesaroMeanCVaR M α β s u) Filter.atTop
lemma meanCVaRUpper_def [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) (s : S)
    (u : HistoryPolicy M) :
    meanCVaRUpper M α β s u = Filter.limsup (cesaroMeanCVaR M α β s u) Filter.atTop := by rfl
/-- Liminf long-run mean-CVaR value. -/
noncomputable def meanCVaRLower [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) (s : S)
    (u : HistoryPolicy M) : ℝ := Filter.liminf (cesaroMeanCVaR M α β s u) Filter.atTop
lemma meanCVaRLower_def [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) (s : S)
    (u : HistoryPolicy M) :
    meanCVaRLower M α β s u = Filter.liminf (cesaroMeanCVaR M α β s u) Filter.atTop := by rfl
lemma meanCVaRLower_le_meanCVaRUpper [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) (s : S) (u : HistoryPolicy M) :
    meanCVaRLower M α β s u ≤ meanCVaRUpper M α β s u :=
  Filter.liminf_le_limsup_of_eventually_mem_Icc (eventually_cesaroMeanCVaR_mem_Icc M hα β s u)
/-- Policy set `\tilde{U}` where `meanCVaRUpper = meanCVaRLower` at all states. -/
def HasLongRunMeanCVaR [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ)
    (u : HistoryPolicy M) : Prop := ∀ s : S, meanCVaRUpper M α β s u = meanCVaRLower M α β s u
lemma hasLongRunMeanCVaR_def [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ)
    (u : HistoryPolicy M) : HasLongRunMeanCVaR M α β u =
      (∀ s : S, meanCVaRUpper M α β s u = meanCVaRLower M α β s u) := by rfl
@[simp, grind =] lemma hasLongRunMeanCVaR_iff [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ)
    (u : HistoryPolicy M) : HasLongRunMeanCVaR M α β u ↔
      ∀ s : S, meanCVaRUpper M α β s u = meanCVaRLower M α β s u := by rfl
/-- Long-run mean-CVaR objective `J^u_β(s)` (`\label{equ:mean_cvar}`). -/
noncomputable def longRunMeanCVaR [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) (s : S)
    (u : HistoryPolicy M) : ℝ := meanCVaRLower M α β s u
lemma longRunMeanCVaR_def [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) (s : S)
    (u : HistoryPolicy M) : longRunMeanCVaR M α β s u = meanCVaRLower M α β s u := by rfl

/-- Optimal limsup long-run mean-CVaR value. -/
noncomputable def optMeanCVaRUpper [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) (s : S) : ℝ :=
  sSup ((fun u : HistoryPolicy M ↦ meanCVaRUpper M α β s u) '' Set.univ)
lemma optMeanCVaRUpper_def [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) (s : S) :
    optMeanCVaRUpper M α β s =
      sSup ((fun u : HistoryPolicy M ↦ meanCVaRUpper M α β s u) '' Set.univ) := by rfl
/-- Optimal liminf long-run mean-CVaR value. -/
noncomputable def optMeanCVaRLower [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) (s : S) : ℝ :=
  sSup ((fun u : HistoryPolicy M ↦ meanCVaRLower M α β s u) '' Set.univ)
lemma optMeanCVaRLower_def [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) (s : S) :
    optMeanCVaRLower M α β s =
      sSup ((fun u : HistoryPolicy M ↦ meanCVaRLower M α β s u) '' Set.univ) := by rfl
/-- Optimal limit long-run mean-CVaR value `J^*_β(s) = sup_{u ∈ \tilde{U}} J^u_β(s)`. -/
noncomputable def optMeanCVaR [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) (s : S) : ℝ :=
  sSup ((fun u : HistoryPolicy M ↦ longRunMeanCVaR M α β s u) '' {u | HasLongRunMeanCVaR M α β u})
lemma optMeanCVaR_def [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) (s : S) :
    optMeanCVaR M α β s = sSup ((fun u : HistoryPolicy M ↦ longRunMeanCVaR M α β s u) ''
      {u | HasLongRunMeanCVaR M α β u}) := by rfl

private lemma bddAbove_meanCVaR [Nonempty S] (M : FiniteAdmMDP S A) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) (s : S) (P : Set (HistoryPolicy M)) :
    BddAbove ((fun u : HistoryPolicy M ↦ meanCVaRUpper M α β s u) '' P) ∧
      BddAbove ((fun u : HistoryPolicy M ↦ meanCVaRLower M α β s u) '' P) := by
  let ub := M.maxReward + max (β * M.minReward) (β * M.maxReward)
  refine ⟨⟨ub, ?_⟩, ⟨ub, ?_⟩⟩ <;> rintro _ ⟨v, _, rfl⟩
  · exact Filter.limsup_le_of_eventually_mem_Icc (eventually_cesaroMeanCVaR_mem_Icc M hα β s v)
  · exact (meanCVaRLower_le_meanCVaRUpper M hα β s v).trans
      (Filter.limsup_le_of_eventually_mem_Icc (eventually_cesaroMeanCVaR_mem_Icc M hα β s v))
lemma meanCVaRUpper_le_optMeanCVaRUpper [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) (s : S) (u : HistoryPolicy M) :
    meanCVaRUpper M α β s u ≤ optMeanCVaRUpper M α β s :=
  le_csSup (bddAbove_meanCVaR M hα β s Set.univ).1 ⟨u, trivial, rfl⟩
lemma meanCVaRLower_le_optMeanCVaRLower [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) (s : S) (u : HistoryPolicy M) :
    meanCVaRLower M α β s u ≤ optMeanCVaRLower M α β s :=
  le_csSup (bddAbove_meanCVaR M hα β s Set.univ).2 ⟨u, trivial, rfl⟩
lemma longRunMeanCVaR_le_optMeanCVaR [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) (s : S) {u : HistoryPolicy M}
    (hu : HasLongRunMeanCVaR M α β u) : longRunMeanCVaR M α β s u ≤ optMeanCVaR M α β s :=
  le_csSup (bddAbove_meanCVaR M hα β s _).2 ⟨u, hu, rfl⟩

/-- Whenever `longRunCVaR` and `longRunMean` exist, `J^u_β(s) = CVaR^u(s) + β * η^u(s)`. -/
theorem longRunMeanCVaR_eq_add [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (β : ℝ) {u : HistoryPolicy M}
    (hcvar : HasLongRunCVaR M α u) (hmean : HasLongRunMean M u) : HasLongRunMeanCVaR M α β u ∧
      ∀ s : S, longRunMeanCVaR M α β s u = longRunCVaR M α s u + β * longRunMean M s u := by
  have ht (s : S) : Tendsto (cesaroMeanCVaR M α β s u) atTop
      (𝓝 (longRunCVaR M α s u + β * longRunMean M s u)) := by
    change Tendsto (fun N ↦ cesaroMeanCVaR M α β s u N) atTop _; simp_rw [cesaroMeanCVaR_eq_add]
    exact (tendsto_cesaroCVaR_longRunCVaR M hα hcvar s).add
      ((tendsto_cesaroMean_longRunMean M hmean s).const_mul β)
  exact ⟨fun s ↦ by rw [meanCVaRUpper_def, meanCVaRLower_def, (ht s).limsup_eq, (ht s).liminf_eq],
    fun s ↦ (ht s).liminf_eq⟩

/-- Steady-state mean-CVaR value `CVaR^d + β * η^d` under stationary randomized policy `d`. -/
noncomputable def stationaryMeanCVaR [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (α β : ℝ) (d : StationaryPolicy M) : ℝ :=
  stationaryCVaR M hErg α d + β * ∑ p : S × A, stationaryOccup M hErg d p * M.extReward p.1 p.2
lemma stationaryMeanCVaR_def [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (α β : ℝ) (d : StationaryPolicy M) :
    stationaryMeanCVaR M hErg α β d = stationaryCVaR M hErg α d +
      β * ∑ p : S × A, stationaryOccup M hErg d p * M.extReward p.1 p.2 := by rfl
theorem tendsto_cesaroMeanCVaR_stationaryMeanCVaR [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (β : ℝ) (s : S) (d : StationaryPolicy M) : Tendsto (cesaroMeanCVaR M α β s d.toHistoryPolicy)
      atTop (𝓝 (stationaryMeanCVaR M hErg α β d)) := by
  change Tendsto (fun N ↦ cesaroMeanCVaR M α β s d.toHistoryPolicy N) atTop _
  simp_rw [cesaroMeanCVaR_eq_add]; rw [stationaryMeanCVaR_def, ← stationaryMean_def]
  exact (tendsto_cesaroCVaR_stationaryCVaR M hErg hα s d).add
    ((tendsto_cesaroMean_stationaryMean M hErg s d).const_mul β)
theorem hasLongRunMeanCVaR_stationary [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (β : ℝ)
    (d : StationaryPolicy M) : HasLongRunMeanCVaR M α β d.toHistoryPolicy := fun s ↦ by
  have h := tendsto_cesaroMeanCVaR_stationaryMeanCVaR M hErg hα β s d
  rw [meanCVaRUpper_def, meanCVaRLower_def, h.limsup_eq, h.liminf_eq]
theorem meanCVaRUpper_stationary_eq [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (β : ℝ) (s : S)
    (d : StationaryPolicy M) : meanCVaRUpper M α β s d.toHistoryPolicy =
      stationaryMeanCVaR M hErg α β d :=
  (tendsto_cesaroMeanCVaR_stationaryMeanCVaR M hErg hα β s d).limsup_eq
theorem meanCVaRLower_stationary_eq [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (β : ℝ) (s : S)
    (d : StationaryPolicy M) : meanCVaRLower M α β s d.toHistoryPolicy =
      stationaryMeanCVaR M hErg α β d :=
  (tendsto_cesaroMeanCVaR_stationaryMeanCVaR M hErg hα β s d).liminf_eq
theorem longRunMeanCVaR_stationary_eq [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (β : ℝ) (s : S)
    (d : StationaryPolicy M) : longRunMeanCVaR M α β s d.toHistoryPolicy =
      stationaryMeanCVaR M hErg α β d := meanCVaRLower_stationary_eq M hErg hα β s d
/-- At `β = 0`, `longRunMeanCVaR` specializes identically to `longRunCVaR`. -/
theorem longRunMeanCVaR_zero_eq_longRunCVaR [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ)
    (s : S) (u : HistoryPolicy M) : longRunMeanCVaR M α 0 s u = longRunCVaR M α s u := by
  rw [longRunMeanCVaR_def, meanCVaRLower_def, longRunCVaR_def, cvarLower_def]
  congr 1; ext N; rw [cesaroMeanCVaR_eq_add, zero_mul, add_zero]

/-! ### Part 2: Mean-CVaR Saddle-Point Reduction -/

/-- Mean-CVaR saddle objective `v_β(x, y)`. -/
noncomputable def meanSaddleObj (M : FiniteAdmMDP S A) (α β : ℝ) (x : S × A → ℝ) (y : ℝ) : ℝ :=
  ∑ p ∈ M.admPairs, x p * (y + (1 - α)⁻¹ * max (M.r p.1 p.2 - y) 0 + β * M.r p.1 p.2)
lemma meanSaddleObj_def (M : FiniteAdmMDP S A) (α β : ℝ) : meanSaddleObj M α β = fun x y ↦
    ∑ p ∈ M.admPairs, x p * (y + (1 - α)⁻¹ * max (M.r p.1 p.2 - y) 0 + β * M.r p.1 p.2) := by rfl
@[simp, grind =] lemma meanSaddleObj_apply (M : FiniteAdmMDP S A) (α β : ℝ) (x : S × A → ℝ)
    (y : ℝ) : meanSaddleObj M α β x y = ∑ p ∈ M.admPairs,
      x p * (y + (1 - α)⁻¹ * max (M.r p.1 p.2 - y) 0 + β * M.r p.1 p.2) := by rfl
theorem meanSaddleObj_eq_add_mean (M : FiniteAdmMDP S A) (α β : ℝ) (x : S × A → ℝ) (y : ℝ) :
    meanSaddleObj M α β x y = saddleObj M α x y + β * ∑ p ∈ M.admPairs, x p * M.r p.1 p.2 := by
  rw [meanSaddleObj_apply, saddleObj_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma sum_admPairs_mul_r_eq_sum_extReward {M : FiniteAdmMDP S A} {x : S × A → ℝ}
    (hx : x ∈ occupancyPolytope M) :
    ∑ p ∈ M.admPairs, x p * M.r p.1 p.2 = ∑ p : S × A, x p * M.extReward p.1 p.2 := by
  have hz := ((mem_occupancyPolytope_iff M).mp hx).1
  exact (Finset.sum_congr rfl fun p hp ↦ by
    rw [M.mem_admPairs] at hp; rw [M.extReward_of_mem hp]).trans (Finset.sum_subset
      (Finset.subset_univ _) fun p _ hp ↦ by rw [M.mem_admPairs] at hp; rw [hz _ _ hp, zero_mul])

private lemma isLeast_meanSaddleObj_rewardInterval [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (β : ℝ) {x : S × A → ℝ}
    (hx : x ∈ occupancyPolytope M) :
    have _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
    IsLeast ((meanSaddleObj M α β x) '' M.rewardInterval)
      (finCVaR x α (Function.uncurry M.extReward) +
        β * ∑ p : S × A, x p * M.extReward p.1 p.2) := by
  have hb := isLeast_saddleObj_rewardInterval M hα hx
  have he := congrArg (β * ·) (sum_admPairs_mul_r_eq_sum_extReward hx)
  rcases hb.1 with ⟨y, hy, heq⟩
  exact ⟨⟨y, hy, by rw [meanSaddleObj_eq_add_mean, heq, he]⟩, fun _ ⟨y', hy', h⟩ ↦
    h ▸ by rw [meanSaddleObj_eq_add_mean, he]; exact add_le_add (hb.2 ⟨y', hy', rfl⟩) le_rfl⟩

lemma sInf_meanSaddleObj_eq_stationaryMeanCVaR [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (β : ℝ) (d : StationaryPolicy M) : stationaryMeanCVaR M hErg α β d =
      sInf ((meanSaddleObj M α β (stationaryOccup M hErg d)) '' M.rewardInterval) := by
  rw [stationaryMeanCVaR_def, stationaryCVaR_def]
  exact (isLeast_meanSaddleObj_rewardInterval M hα β
    (stationaryOccup_mem_occupancyPolytope M hErg d)).csInf_eq.symm

/-- Saddle-point predicate for `meanSaddleObj` on `occupancyPolytope M × M.rewardInterval`. -/
def IsMeanCVaRSaddlePoint [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ)
    (xstar : S × A → ℝ) (ystar : ℝ) : Prop :=
  xstar ∈ occupancyPolytope M ∧ ystar ∈ M.rewardInterval ∧
    (∀ x ∈ occupancyPolytope M, meanSaddleObj M α β x ystar ≤ meanSaddleObj M α β xstar ystar) ∧
    (∀ y ∈ M.rewardInterval, meanSaddleObj M α β xstar ystar ≤ meanSaddleObj M α β xstar y)
lemma isMeanCVaRSaddlePoint_def [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) :
    IsMeanCVaRSaddlePoint M α β = fun x₀ y₀ ↦ x₀ ∈ occupancyPolytope M ∧ y₀ ∈ M.rewardInterval ∧
      (∀ x ∈ occupancyPolytope M, meanSaddleObj M α β x y₀ ≤ meanSaddleObj M α β x₀ y₀) ∧
      (∀ y ∈ M.rewardInterval, meanSaddleObj M α β x₀ y₀ ≤ meanSaddleObj M α β x₀ y) := by rfl
@[simp, grind =] lemma isMeanCVaRSaddlePoint_iff [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ)
    (x₀ : S × A → ℝ) (y₀ : ℝ) : IsMeanCVaRSaddlePoint M α β x₀ y₀ ↔
      x₀ ∈ occupancyPolytope M ∧ y₀ ∈ M.rewardInterval ∧
      (∀ x ∈ occupancyPolytope M, meanSaddleObj M α β x y₀ ≤ meanSaddleObj M α β x₀ y₀) ∧
      (∀ y ∈ M.rewardInterval, meanSaddleObj M α β x₀ y₀ ≤ meanSaddleObj M α β x₀ y) := by rfl
theorem isMeanCVaRSaddlePoint_iff_isSaddlePointOn [Nonempty S] (M : FiniteAdmMDP S A)
    (α β : ℝ) (x₀ : S × A → ℝ) (y₀ : ℝ) : IsMeanCVaRSaddlePoint M α β x₀ y₀ ↔
      x₀ ∈ occupancyPolytope M ∧ y₀ ∈ M.rewardInterval ∧ IsSaddlePointOn M.rewardInterval
        (occupancyPolytope M) (fun y x ↦ meanSaddleObj M α β x y) y₀ x₀ := by
  rw [isMeanCVaRSaddlePoint_iff]; exact and_congr_right fun hx ↦ and_congr_right fun hy ↦
    ⟨fun ⟨hmax, hmin⟩ y hy' x hx' ↦ (hmax x hx').trans (hmin y hy'),
     fun hs ↦ ⟨fun x hx' ↦ hs y₀ hy x hx', fun y hy' ↦ hs y hy' x₀ hx⟩⟩
/-- Minimax saddle value `v^*_β` for `meanSaddleObj`. -/
noncomputable def meanSaddleValue [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) : ℝ :=
  GameTheory.maximinValue M.rewardInterval (occupancyPolytope M)
    (fun y x ↦ meanSaddleObj M α β x y)
lemma meanSaddleValue_def [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) :
    meanSaddleValue M α β = GameTheory.maximinValue M.rewardInterval (occupancyPolytope M)
      (fun y x ↦ meanSaddleObj M α β x y) := by rfl

private lemma continuous_uncurry_meanSaddleObj_swap (M : FiniteAdmMDP S A) (α β : ℝ) :
    Continuous (Function.uncurry fun (y : ℝ) (x : S × A → ℝ) ↦ meanSaddleObj M α β x y) := by
  change Continuous fun q : ℝ × (S × A → ℝ) ↦ ∑ p ∈ M.admPairs,
    q.2 p * (q.1 + (1 - α)⁻¹ * max (M.r p.1 p.2 - q.1) 0 + β * M.r p.1 p.2); fun_prop
lemma meanSaddleObj_smul_add (M : FiniteAdmMDP S A) (α β y a b : ℝ)
    (x₁ x₂ : S × A → ℝ) : meanSaddleObj M α β (a • x₁ + b • x₂) y =
      a * meanSaddleObj M α β x₁ y + b * meanSaddleObj M α β x₂ y := by
  simp only [meanSaddleObj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)
private lemma convexOn_meanSaddleObj_snd [Nonempty S] (M : FiniteAdmMDP S A) {α : ℝ} (hα : α < 1)
    (β : ℝ) {x : S × A → ℝ} (hx : x ∈ occupancyPolytope M) :
    ConvexOn ℝ M.rewardInterval (meanSaddleObj M α β x) := by
  have hx_nn := ((mem_occupancyPolytope_iff M).mp hx).2.1
  refine ⟨M.convex_rewardInterval, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [meanSaddleObj_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hmax : max (M.r p.1 p.2 - (a * y₁ + b * y₂)) 0 ≤
      a * max (M.r p.1 p.2 - y₁) 0 + b * max (M.r p.1 p.2 - y₂) 0 :=
    max_le ((by linear_combination -hab * M.r p.1 p.2 : M.r p.1 p.2 - (a * y₁ + b * y₂) =
        a * (M.r p.1 p.2 - y₁) + b * (M.r p.1 p.2 - y₂)) ▸ add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have hstep : a * y₁ + b * y₂ + (1 - α)⁻¹ * max (M.r p.1 p.2 - (a * y₁ + b * y₂)) 0 +
      β * M.r p.1 p.2 ≤ a * (y₁ + (1 - α)⁻¹ * max (M.r p.1 p.2 - y₁) 0 + β * M.r p.1 p.2) +
      b * (y₂ + (1 - α)⁻¹ * max (M.r p.1 p.2 - y₂) 0 + β * M.r p.1 p.2) := by
    nlinarith [mul_le_mul_of_nonneg_left hmax (inv_nonneg.mpr (sub_nonneg.mpr hα.le)),
      show β * M.r p.1 p.2 = a * (β * M.r p.1 p.2) + b * (β * M.r p.1 p.2) by
        linear_combination -(β * M.r p.1 p.2) * hab]
  exact (mul_le_mul_of_nonneg_left hstep (hx_nn p)).trans_eq (by ring)

theorem meanSaddleObj_eq_meanSaddleValue_of_isMeanCVaRSaddlePoint [Nonempty S]
    (M : FiniteAdmMDP S A) {α β : ℝ} {xstar : S × A → ℝ} {ystar : ℝ}
    (hs : IsMeanCVaRSaddlePoint M α β xstar ystar) :
    meanSaddleObj M α β xstar ystar = meanSaddleValue M α β := by
  rcases (isMeanCVaRSaddlePoint_iff_isSaddlePointOn M α β xstar ystar).mp hs with
    ⟨hx, hy, hsaddle⟩
  exact (GameTheory.maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn
    M.isCompact_rewardInterval (isCompact_occupancyPolytope M)
    (continuous_uncurry_meanSaddleObj_swap M α β).continuousOn hy hx hsaddle).1.symm
theorem exists_isMeanCVaRSaddlePoint [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (β : ℝ) : ∃ xstar ystar,
      IsMeanCVaRSaddlePoint M α β xstar ystar ∧
      meanSaddleObj M α β xstar ystar = meanSaddleValue M α β := by
  obtain ⟨ystar, hy, xstar, hx, hsaddle, hval₁, _⟩ :=
    GameTheory.exists_isSaddlePointOn_and_value_of_quasiconvexOn_quasiconcaveOn
      M.rewardInterval_nonempty M.isCompact_rewardInterval (occupancyPolytope_nonempty M)
      (isCompact_occupancyPolytope M) (continuous_uncurry_meanSaddleObj_swap M α β).continuousOn
      (fun _ hx ↦ (convexOn_meanSaddleObj_snd M hα.2 β hx).quasiconvexOn)
      (fun y _ ↦ ConcaveOn.quasiconcaveOn ⟨convex_occupancyPolytope M,
        fun _ _ _ _ _ _ _ _ _ ↦ (meanSaddleObj_smul_add M α β y _ _ _ _).ge⟩)
  exact ⟨xstar, ystar, (isMeanCVaRSaddlePoint_iff_isSaddlePointOn M α β xstar ystar).mpr
    ⟨hx, hy, hsaddle⟩, by rw [meanSaddleValue_def, hval₁]⟩
theorem maximin_meanSaddleObj_eq_minimax_meanSaddleObj [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (β : ℝ) :
    sSup ((fun x ↦ sInf ((meanSaddleObj M α β x) '' M.rewardInterval)) '' occupancyPolytope M) =
      sInf ((fun y ↦ sSup ((fun x ↦ meanSaddleObj M α β x y) '' occupancyPolytope M)) ''
        M.rewardInterval) := by
  have heq := GameTheory.maximinValue_eq_minimaxValue_of_quasiconvexOn_quasiconcaveOn
    M.rewardInterval_nonempty M.isCompact_rewardInterval (occupancyPolytope_nonempty M)
    (isCompact_occupancyPolytope M) (continuous_uncurry_meanSaddleObj_swap M α β).continuousOn
    (fun _ hx ↦ (convexOn_meanSaddleObj_snd M hα.2 β hx).quasiconvexOn)
    (fun y _ ↦ ConcaveOn.quasiconcaveOn ⟨convex_occupancyPolytope M,
      fun _ _ _ _ _ _ _ _ _ ↦ (meanSaddleObj_smul_add M α β y _ _ _ _).ge⟩)
  rwa [GameTheory.maximinValue_def, GameTheory.minimaxValue_def] at heq
theorem isMeanCVaRSaddlePoint_iff_eq_meanSaddleValue [Nonempty S] (M : FiniteAdmMDP S A)
    {α β : ℝ} {xstar : S × A → ℝ} {ystar : ℝ} (hx : xstar ∈ occupancyPolytope M)
    (hy : ystar ∈ M.rewardInterval) :
    (IsMeanCVaRSaddlePoint M α β xstar ystar ∧
        meanSaddleObj M α β xstar ystar = meanSaddleValue M α β) ↔
      ∀ x ∈ occupancyPolytope M, ∀ y ∈ M.rewardInterval,
        meanSaddleObj M α β x ystar ≤ meanSaddleValue M α β ∧
          meanSaddleValue M α β ≤ meanSaddleObj M α β xstar y := by
  rw [isMeanCVaRSaddlePoint_iff]; refine ⟨fun ⟨⟨_, _, hmax, hmin⟩, hval⟩ x hx' y hy' ↦
    ⟨(hmax x hx').trans_eq hval, hval.symm.trans_le (hmin y hy')⟩, fun h ↦ ?_⟩
  have hval := le_antisymm (h xstar hx ystar hy).1 (h xstar hx ystar hy).2
  exact ⟨⟨hx, hy, fun x hx' ↦ (h x hx' ystar hy).1.trans_eq hval.symm,
    fun y hy' ↦ hval.trans_le (h xstar hx y hy').2⟩, hval⟩
theorem isGreatest_stationaryMeanCVaR_meanSaddleValue [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (β : ℝ) :
    IsGreatest ((stationaryMeanCVaR M hErg α β) '' Set.univ) (meanSaddleValue M α β) := by
  obtain ⟨xstar, ystar, hs, hval⟩ := exists_isMeanCVaRSaddlePoint M hα β
  rcases (isMeanCVaRSaddlePoint_iff M α β xstar ystar).mp hs with ⟨hxstar, hystar, hmax, hmin⟩
  let dstar := policyOfOccupancy M (defaultStationaryPolicy M) xstar
  have hd_val : stationaryMeanCVaR M hErg α β dstar = meanSaddleValue M α β := by
    rw [sInf_meanSaddleObj_eq_stationaryMeanCVaR M hErg hα β dstar,
      stationaryOccup_policyOfOccupancy M hErg (defaultStationaryPolicy M) hxstar]
    exact IsLeast.csInf_eq ⟨⟨ystar, hystar, hval⟩, fun _ ⟨y, hy, e⟩ ↦
      e ▸ hval.symm.trans_le (hmin y hy)⟩
  refine ⟨⟨dstar, Set.mem_univ dstar, hd_val⟩, fun _ ⟨d, _, hd_eq⟩ ↦ hd_eq ▸ ?_⟩
  have hx := stationaryOccup_mem_occupancyPolytope M hErg d
  rw [sInf_meanSaddleObj_eq_stationaryMeanCVaR M hErg hα β d]
  exact (csInf_le (isLeast_meanSaddleObj_rewardInterval M hα β hx).bddBelow
    ⟨ystar, hystar, rfl⟩).trans ((hmax _ hx).trans_eq hval)

lemma optimalAverageCost_eq_stationaryOccup_dot [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) (c : S → A → ℝ)
    (hc : ∀ i a, c i (M.projAdm i a) = c i a) :
    have _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
    ∃ d : DeterministicPolicy M, optimalAverageCost hErg.isUnichainMDP_extKernel c =
      Function.uncurry c ⬝ᵥ stationaryOccup M hErg d.toStationary := by
  let _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
  let hU := hErg.isUnichainMDP_extKernel; let d_raw := optimalAvgGreedyRule hU c
  let d : DeterministicPolicy M := ⟨fun i ↦ M.projAdm i (d_raw i), fun i ↦ M.projAdm_mem i _⟩
  have hmat : mdpPolicyTransitionMatrix M.extKernel d.toStationary.toMatrix =
      mdpPolicyTransitionMatrix M.extKernel (deterministicPolicyMatrix d_raw) := by
    rw [d.toStationary_toMatrix]; ext i j
    simp only [mdpPolicyTransitionMatrix_deterministicPolicyMatrix, d]
    exact M.extKernel_projAdm _ _ _
  have hcost : mdpPolicyCost c d.toStationary.toMatrix =
      mdpPolicyCost c (deterministicPolicyMatrix d_raw) := by
    rw [d.toStationary_toMatrix]; ext i
    simp only [mdpPolicyCost_deterministicPolicyMatrix, d, hc]
  have hUd : (mdpPolicyTransitionMatrix M.extKernel d.toStationary.toMatrix).IsUnichain := by
    rw [← d.toStationary.transitionMatrix_eq_extKernel]; exact hErg.isUnichain d.toStationary
  refine ⟨d, ?_⟩; rw [← policyAverageCost_optimalAvgGreedyRule hU c]
  change policyAverageCost c (hU.isUnichain_deterministic d_raw) = _
  rw [stationaryOccup_eq_policyStateActionOccupancy M hErg d.toStationary,
    dotProduct_policyStateActionOccupancy c hUd, policyAverageCost_def, policyAverageCost_def,
    eq_policyStationary (hU.isUnichain_deterministic d_raw) (isProbDist_policyStationary hUd)
      (hmat ▸ isStationaryMeasure_policyStationary hUd), hcost]

private lemma cvarStep_le_rockafellarUryasev_markov [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (s : S) (u' : MarkovPolicy M) {y : ℝ}
    (hy : y ∈ M.rewardInterval) (t : ℕ) : cvarStep M α s u'.toHistoryPolicy t ≤ y +
      (1 - α)⁻¹ * ∑ p : S × A, stepDist M s u'.toHistoryPolicy t p *
        max (M.extReward p.1 p.2 - y) 0 := by
  let _ : Nonempty A := ⟨(M.adm_nonempty s).choose⟩
  have hp := isProbDist_stepDist M s u'.toHistoryPolicy t
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · rw [cvarStep_def, finCVaR_of_nonpos _ le_rfl, sub_zero, inv_one, one_mul]
    calc ∑ p : S × A, stepDist M s u'.toHistoryPolicy t p * M.extReward p.1 p.2
        ≤ ∑ p : S × A, stepDist M s u'.toHistoryPolicy t p *
            (y + max (M.extReward p.1 p.2 - y) 0) := Finset.sum_le_sum fun p _ ↦
          mul_le_mul_of_nonneg_left (by linarith [le_max_left (M.extReward p.1 p.2 - y) 0])
            (hp.nonneg p)
      _ = y + ∑ p : S × A, stepDist M s u'.toHistoryPolicy t p *
            max (M.extReward p.1 p.2 - y) 0 := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
  · rw [cvarStep_def]
    exact (isLeast_rockafellarUryasev_Icc hp ⟨hα0, hα.2⟩ fun p ↦
      M.rewardInterval_def ▸ M.extReward_mem_rewardInterval p.1 p.2).2
      ⟨y, M.rewardInterval_def ▸ hy, rfl⟩

/-- Upper long-run mean-CVaR of any history-dependent policy is bounded by `meanSaddleValue`. -/
theorem meanCVaRUpper_le_meanSaddleValue [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (β : ℝ) (s : S)
    (u : HistoryPolicy M) : meanCVaRUpper M α β s u ≤ meanSaddleValue M α β := by
  let u' := markovPolicyOfHistory M s u (defaultStationaryPolicy M)
  rw [show meanCVaRUpper M α β s u = meanCVaRUpper M α β s u'.toHistoryPolicy from by
    rw [meanCVaRUpper_def, meanCVaRUpper_def]; congr 1; ext N
    simp_rw [cesaroMeanCVaR_def, u', cvarStep_markovPolicyOfHistory, meanStep_apply,
      stepDist_markovPolicyOfHistory]]
  let _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
  let hU := hErg.isUnichainMDP_extKernel
  have hy_bound : ∀ y ∈ M.rewardInterval, meanCVaRUpper M α β s u'.toHistoryPolicy ≤
      sSup ((fun x ↦ meanSaddleObj M α β x y) '' occupancyPolytope M) := fun y hy ↦ by
    let c_y' : S → A → ℝ := fun i a ↦
      -(max (M.extReward i a - y) 0 + (1 - α) * β * M.extReward i a)
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
    have hinv_nn : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hα.2).le
    have hcesaro_le : ∀ᶠ N : ℕ in atTop, cesaroMeanCVaR M α β s u'.toHistoryPolicy N ≤
        y + (1 - α)⁻¹ * (-optimalAverageCost hU c_y' +
          2 * ‖optimalAverageBias hU c_y'‖ / (N : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hstep (t : ℕ) : cvarStep M α s u'.toHistoryPolicy t +
          β * meanStep M s u'.toHistoryPolicy t ≤ y + (1 - α)⁻¹ * (-mdpStrategyTransitionOp
          M.extKernel u'.toMatrix t (mdpPolicyCost c_y' (u'.toMatrix t)) s) := by
        have hrew : (1 - α)⁻¹ * ∑ p : S × A, stepDist M s u'.toHistoryPolicy t p *
              max (M.extReward p.1 p.2 - y) 0 + β * meanStep M s u'.toHistoryPolicy t =
            (1 - α)⁻¹ * (-mdpStrategyTransitionOp M.extKernel u'.toMatrix t
              (mdpPolicyCost c_y' (u'.toMatrix t)) s) := by
          rw [← sum_stepDist_mul_eq_mdpStrategyTransitionOp M s u' c_y' t, meanStep_apply,
            ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [c_y']; field_simp [h1α]
        linarith [cvarStep_le_rockafellarUryasev_markov M hα s u' hy t, hrew]
      have hsum : ∑ t ∈ Finset.range N, (cvarStep M α s u'.toHistoryPolicy t +
            β * meanStep M s u'.toHistoryPolicy t) ≤ (N : ℝ) * y + (1 - α)⁻¹ *
          (-∑ t ∈ Finset.range N, mdpStrategyTransitionOp M.extKernel u'.toMatrix t
            (mdpPolicyCost c_y' (u'.toMatrix t)) s) :=
        (Finset.sum_le_sum fun t _ ↦ hstep t).trans_eq (by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum, Finset.sum_neg_distrib, mul_neg])
      have havg := cesaro_mdpStrategyTransitionOp_ge_sub_div hU c_y' u'.isMarkovStrategy_toMatrix
        hN s
      rw [cesaroMeanCVaR_def]
      exact ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by
        field_simp [hNpos.ne'] : (1 / (N : ℝ)) * _ = y + (1 - α)⁻¹ * (-((1 / (N : ℝ)) *
          ∑ t ∈ Finset.range N, mdpStrategyTransitionOp M.extKernel u'.toMatrix t
            (mdpPolicyCost c_y' (u'.toMatrix t)) s)))).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hinv_nn))
    have htend : Tendsto (fun N : ℕ ↦ y + (1 - α)⁻¹ * (-optimalAverageCost hU c_y' +
        2 * ‖optimalAverageBias hU c_y'‖ / (N : ℝ))) atTop
        (𝓝 (y + (1 - α)⁻¹ * (-optimalAverageCost hU c_y'))) := by
      simpa only [add_zero] using tendsto_const_nhds.add ((tendsto_const_nhds.add
        (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖optimalAverageBias hU c_y'‖))).const_mul _)
    have hlimsup_le : meanCVaRUpper M α β s u'.toHistoryPolicy ≤
        y + (1 - α)⁻¹ * (-optimalAverageCost hU c_y') := by
      rw [meanCVaRUpper_def, ← htend.limsup_eq]
      exact Filter.limsup_le_limsup hcesaro_le (Filter.isCoboundedUnder_le_of_eventually_mem_Icc
        (eventually_cesaroMeanCVaR_mem_Icc M ⟨hα.1, hα.2.le⟩ β s u'.toHistoryPolicy))
        htend.isBoundedUnder_le
    obtain ⟨d, hopt⟩ := optimalAverageCost_eq_stationaryOccup_dot M hErg c_y'
      fun i a ↦ by simp [c_y', M.extReward_projAdm]
    let occ := stationaryOccup M hErg d.toStationary
    have hocc := stationaryOccup_mem_occupancyPolytope M hErg d.toStationary
    have hdot : (1 - α)⁻¹ * (-(Function.uncurry c_y' ⬝ᵥ occ)) = (1 - α)⁻¹ * ∑ p : S × A,
        occ p * max (Function.uncurry M.extReward p - y) 0 +
        β * ∑ p : S × A, occ p * M.extReward p.1 p.2 := by
      rw [dotProduct, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        dsimp only [Function.uncurry, c_y']; field_simp [h1α]
    have hd_eq : y + (1 - α)⁻¹ * (-optimalAverageCost hU c_y') = meanSaddleObj M α β occ y := by
      rw [hopt, hdot, ← add_assoc, ← saddleObj_eq_rockafellarUryasev hocc α y,
        ← sum_admPairs_mul_r_eq_sum_extReward hocc, ← meanSaddleObj_eq_add_mean]
    exact (hlimsup_le.trans_eq hd_eq).trans (le_csSup ((isCompact_occupancyPolytope M).image
      (by simp_rw [meanSaddleObj_apply]; fun_prop :
        Continuous (fun x ↦ meanSaddleObj M α β x y))).bddAbove ⟨_, hocc, rfl⟩)
  have hminimax : meanCVaRUpper M α β s u'.toHistoryPolicy ≤ sInf ((fun y ↦
      sSup ((fun x ↦ meanSaddleObj M α β x y) '' occupancyPolytope M)) '' M.rewardInterval) :=
    le_csInf (M.rewardInterval_nonempty.image _) fun _ ⟨y, hy, h⟩ ↦ h ▸ hy_bound y hy
  rwa [← maximin_meanSaddleObj_eq_minimax_meanSaddleObj M hα β, ← GameTheory.maximinValue_def,
    ← meanSaddleValue_def] at hminimax

/-- Optimal upper, lower, and limit mean-CVaR values all equal `meanSaddleValue M α β`. -/
theorem optMeanCVaR_eq_meanSaddleValue [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (β : ℝ) (s : S) :
    optMeanCVaRUpper M α β s = meanSaddleValue M α β ∧
      optMeanCVaRLower M α β s = meanSaddleValue M α β ∧
      optMeanCVaR M α β s = meanSaddleValue M α β := by
  have hαc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1, hα.2.le⟩
  obtain ⟨dstar, _, hdstar⟩ := (isGreatest_stationaryMeanCVaR_meanSaddleValue M hErg hα β).1
  have hst := hasLongRunMeanCVaR_stationary M hErg hα β dstar
  have hlow (u : HistoryPolicy M) : meanCVaRLower M α β s u ≤ meanSaddleValue M α β :=
    (meanCVaRLower_le_meanCVaRUpper M hαc β s u).trans
      (meanCVaRUpper_le_meanSaddleValue M hErg hα β s u)
  exact ⟨le_antisymm (csSup_le ⟨_, ⟨dstar.toHistoryPolicy, Set.mem_univ _, rfl⟩⟩
      fun _ ⟨u, _, h⟩ ↦ h ▸ meanCVaRUpper_le_meanSaddleValue M hErg hα β s u)
      ((meanCVaRUpper_le_optMeanCVaRUpper M hαc β s _).trans'
        (by rw [meanCVaRUpper_stationary_eq M hErg hα β s, hdstar])),
    le_antisymm (csSup_le ⟨_, ⟨dstar.toHistoryPolicy, Set.mem_univ _, rfl⟩⟩ fun _ ⟨u, _, h⟩ ↦
      h ▸ hlow u) ((meanCVaRLower_le_optMeanCVaRLower M hαc β s _).trans'
        (by rw [meanCVaRLower_stationary_eq M hErg hα β s, hdstar])),
    le_antisymm (csSup_le ⟨_, ⟨dstar.toHistoryPolicy, hst, rfl⟩⟩ fun _ ⟨u, _, h⟩ ↦ h ▸ hlow u)
      ((longRunMeanCVaR_le_optMeanCVaR M hαc β s hst).trans'
        (by rw [longRunMeanCVaR_stationary_eq M hErg hα β s, hdstar]))⟩

lemma stationaryPolicy_optimal_meanCVaR_of_eq [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (β : ℝ) {dstar : StationaryPolicy M}
    (hdstar : stationaryMeanCVaR M hErg α β dstar = meanSaddleValue M α β) :
    IsMaxOn (stationaryMeanCVaR M hErg α β) Set.univ dstar ∧
      HasLongRunMeanCVaR M α β dstar.toHistoryPolicy ∧ ∀ s : S,
        optMeanCVaRUpper M α β s = longRunMeanCVaR M α β s dstar.toHistoryPolicy ∧
        optMeanCVaRLower M α β s = longRunMeanCVaR M α β s dstar.toHistoryPolicy ∧
        optMeanCVaR M α β s = longRunMeanCVaR M α β s dstar.toHistoryPolicy ∧
        longRunMeanCVaR M α β s dstar.toHistoryPolicy = stationaryMeanCVaR M hErg α β dstar := by
  have hG := isGreatest_stationaryMeanCVaR_meanSaddleValue M hErg hα β
  refine ⟨fun d _ ↦ (hG.2 ⟨d, Set.mem_univ d, rfl⟩).trans_eq hdstar.symm,
    hasLongRunMeanCVaR_stationary M hErg hα β dstar, fun s ↦ ?_⟩
  rcases optMeanCVaR_eq_meanSaddleValue M hErg hα β s with ⟨h1, h2, h3⟩
  have hl := longRunMeanCVaR_stationary_eq M hErg hα β s dstar
  exact ⟨h1.trans (hdstar.symm.trans hl.symm), h2.trans (hdstar.symm.trans hl.symm),
    h3.trans (hdstar.symm.trans hl.symm), hl⟩

/-- Existence of an optimal stationary randomized policy for mean-CVaR
(`\label{equ:mean_saddle}`). -/
theorem exists_stationaryPolicy_optimal_meanCVaR [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (β : ℝ) :
    ∃ dstar : StationaryPolicy M, IsMaxOn (stationaryMeanCVaR M hErg α β) Set.univ dstar ∧
      HasLongRunMeanCVaR M α β dstar.toHistoryPolicy ∧ ∀ s : S,
        optMeanCVaRUpper M α β s = longRunMeanCVaR M α β s dstar.toHistoryPolicy ∧
        optMeanCVaRLower M α β s = longRunMeanCVaR M α β s dstar.toHistoryPolicy ∧
        optMeanCVaR M α β s = longRunMeanCVaR M α β s dstar.toHistoryPolicy ∧
        longRunMeanCVaR M α β s dstar.toHistoryPolicy = stationaryMeanCVaR M hErg α β dstar := by
  obtain ⟨dstar, _, hdstar⟩ := (isGreatest_stationaryMeanCVaR_meanSaddleValue M hErg hα β).1
  exact ⟨dstar, stationaryPolicy_optimal_meanCVaR_of_eq M hErg hα β hdstar⟩

/-- Every maximizer of `stationaryMeanCVaR` attains `optMeanCVaRUpper`, `optMeanCVaRLower`, and
`optMeanCVaR`. -/
theorem forall_isMaxOn_stationaryMeanCVaR_attains_optMeanCVaR [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (β : ℝ) {dstar : StationaryPolicy M}
    (hdstar : IsMaxOn (stationaryMeanCVaR M hErg α β) Set.univ dstar) :
    HasLongRunMeanCVaR M α β dstar.toHistoryPolicy ∧
      ∀ s : S,
        optMeanCVaRUpper M α β s = longRunMeanCVaR M α β s dstar.toHistoryPolicy ∧
        optMeanCVaRLower M α β s = longRunMeanCVaR M α β s dstar.toHistoryPolicy ∧
        optMeanCVaR M α β s = longRunMeanCVaR M α β s dstar.toHistoryPolicy ∧
        longRunMeanCVaR M α β s dstar.toHistoryPolicy = stationaryMeanCVaR M hErg α β dstar := by
  have hG := isGreatest_stationaryMeanCVaR_meanSaddleValue M hErg hα β
  obtain ⟨d₀, _, hd₀⟩ := hG.1
  have heq : stationaryMeanCVaR M hErg α β dstar = meanSaddleValue M α β :=
    le_antisymm (hG.2 ⟨dstar, Set.mem_univ dstar, rfl⟩) (hd₀ ▸ hdstar (Set.mem_univ d₀))
  exact (stationaryPolicy_optimal_meanCVaR_of_eq M hErg hα β heq).2

end Papers.arxiv_2312_01586
