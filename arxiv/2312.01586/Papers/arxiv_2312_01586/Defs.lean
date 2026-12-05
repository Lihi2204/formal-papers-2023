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

public import Papers.arxiv_2312_01586.RiskCriteria
public import Papers.arxiv_2312_01586.TrajectoryLaw
public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainLP

import PaperLib.Order.Filter.LiminfLimsup

/-!
# Long-Run CVaR Criteria, Ergodic Assumption, and Occupancy Polytope

Sections 2.3 and 3 foundational definitions for Xia–Yu–Glynn (*On the Maximization of Long-Run
Reward CVaR for Markov Decision Processes*, `arXiv:2312.01586v1`), connecting `RiskCriteria` and
`TrajectoryLaw` to `UnichainLP`:

* Instantaneous CVaR `cvarStep`, finite-horizon Cesàro CVaR `cesaroCVaR`, upper/lower/well-defined
  long-run CVaR (`cvarUpper`, `cvarLower`, `HasLongRunCVaR`, `longRunCVaR`), and optimal values
  (`optCVaRUpper`, `optCVaRLower`, `optCVaR`, `\label{def:lrcvr}`, `\label{def:optimal}`).
* Assumption 1 (`IsErgodicMDP`, `\label{ass:ergo}`): unichain and aperiodic closed class for every
  stationary randomized policy $d \in \mathbb{D}$, implying `IsUnichainMDP M.extKernel`.
* Limiting occupancy distribution `stationaryOccup` ($\pi^d$, `\label{equ:steady}`) and steady-state
  occupancy polytope `occupancyPolytope` ($\mathbb{X}$, `\label{equ:con}`).

## Main declarations

* `Papers.«arxiv-2312.01586».cvarStep`, `Papers.«arxiv-2312.01586».cvarStep_eq_finCVaR_r`,
  `Papers.«arxiv-2312.01586».cesaroCVaR`, `Papers.«arxiv-2312.01586».cvarUpper`,
  `Papers.«arxiv-2312.01586».cvarLower`, `Papers.«arxiv-2312.01586».HasLongRunCVaR`,
  `Papers.«arxiv-2312.01586».longRunCVaR`, `Papers.«arxiv-2312.01586».optCVaRUpper`,
  `Papers.«arxiv-2312.01586».optCVaRLower`, `Papers.«arxiv-2312.01586».optCVaR`.
* `Papers.«arxiv-2312.01586».IsErgodicMDP`, `Papers.«arxiv-2312.01586».stationaryOccup`,
  `Papers.«arxiv-2312.01586».tendsto_stepDist_stationaryOccup`,
  `Papers.«arxiv-2312.01586».occupancyPolytope`,
  `Papers.«arxiv-2312.01586».mem_occupancyPolytope_iff_isPrimalFeasible`.

## Source correspondence

* Section 2.3 (`\label{sec:lr_cvr}`): `\label{def:lrcvr}`, `\label{def:optimal}`.
* Section 3 (`\label{sec:exi}`): `\label{ass:ergo}`, `\label{equ:steady}`, `\label{equ:con}`.

-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2312_01586

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Instantaneous $t$-step reward CVaR `\mathrm{CVaR}_\alpha(R_t^{s, u})`. Uses `M.extReward` so
all values lie in `[L_r, U_r]`, agreeing identically with `M.r` on `stepDist` support. -/
noncomputable def cvarStep [Nonempty S] (M : FiniteAdmMDP S A)
    (α : ℝ) (s : S) (u : HistoryPolicy M) (t : ℕ) : ℝ :=
  have _ : Nonempty A := ⟨(M.adm_nonempty s).choose⟩
  finCVaR (stepDist M s u t) α (Function.uncurry M.extReward)

/-- Definitional equality for `cvarStep`. -/
lemma cvarStep_def [Nonempty S] (M : FiniteAdmMDP S A)
    (α : ℝ) (s : S) (u : HistoryPolicy M) (t : ℕ) :
    have _ : Nonempty A := ⟨(M.adm_nonempty s).choose⟩
    cvarStep M α s u t = finCVaR (stepDist M s u t) α (Function.uncurry M.extReward) := by
  rfl

/-- Agreement between `cvarStep` and `finCVaR` on raw `M.r` for `α < 1`. -/
theorem cvarStep_eq_finCVaR_r [Nonempty S] [Nonempty A] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α < 1) (s : S) (u : HistoryPolicy M) (t : ℕ) :
    cvarStep M α s u t = finCVaR (stepDist M s u t) α (Function.uncurry M.r) := by
  have hprob := isProbDist_stepDist M s u t
  rcases le_or_gt α 0 with hα0 | hα0
  · rw [cvarStep_def, finCVaR_of_nonpos _ hα0, finCVaR_of_nonpos _ hα0]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases ha : p.2 ∈ M.adm p.1
    · rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, M.extReward_of_mem ha]
    · rw [stepDist_zero_of_notMem M s u t ha, zero_mul, zero_mul]
  · rw [cvarStep_def, finCVaR_eq_sInf_rockafellarUryasev hprob ⟨hα0, hα⟩,
      finCVaR_eq_sInf_rockafellarUryasev hprob ⟨hα0, hα⟩]
    congr 1
    ext z
    simp only [Set.mem_range]
    refine exists_congr fun y ↦ ?_
    have hsum : ∑ p : S × A, stepDist M s u t p * max (Function.uncurry M.extReward p - y) 0 =
        ∑ p : S × A, stepDist M s u t p * max (Function.uncurry M.r p - y) 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases ha : p.2 ∈ M.adm p.1
      · rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, M.extReward_of_mem ha]
      · rw [stepDist_zero_of_notMem M s u t ha, zero_mul, zero_mul]
    rw [hsum]

/-- Every instantaneous `cvarStep` lies in `M.rewardInterval = [L_r, U_r]`. -/
lemma cvarStep_mem_rewardInterval [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (s : S) (u : HistoryPolicy M) (t : ℕ) :
    cvarStep M α s u t ∈ M.rewardInterval := by
  have _ : Nonempty A := ⟨(M.adm_nonempty s).choose⟩
  rw [cvarStep_def, M.rewardInterval_def]
  exact finCVaR_mem_Icc (isProbDist_stepDist M s u t) hα fun p ↦ by
    rw [← M.rewardInterval_def]
    exact M.extReward_mem_rewardInterval p.1 p.2

/-- Cesàro average CVaR up to horizon `N`: `(1 / N) * ∑_{t < N} CVaR_α(R_t^{s, u})`. -/
noncomputable def cesaroCVaR [Nonempty S] (M : FiniteAdmMDP S A)
    (α : ℝ) (s : S) (u : HistoryPolicy M) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, cvarStep M α s u t

/-- Definitional equality for `cesaroCVaR`. -/
lemma cesaroCVaR_def [Nonempty S] (M : FiniteAdmMDP S A)
    (α : ℝ) (s : S) (u : HistoryPolicy M) (N : ℕ) :
    cesaroCVaR M α s u N = (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, cvarStep M α s u t := by
  rfl

lemma cesaroCVaR_mem_rewardInterval [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (s : S) (u : HistoryPolicy M)
    {N : ℕ} (hN : 1 ≤ N) :
    cesaroCVaR M α s u N ∈ M.rewardInterval := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [cesaroCVaR_def, M.rewardInterval_def]
  refine ⟨?_, ?_⟩
  · have hsum : (N : ℝ) * M.minReward ≤ ∑ t ∈ Finset.range N, cvarStep M α s u t := by
      calc (N : ℝ) * M.minReward = ∑ _t ∈ Finset.range N, M.minReward := by simp [nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.range N, cvarStep M α s u t := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hmem := cvarStep_mem_rewardInterval M hα s u t
          rw [M.rewardInterval_def] at hmem
          exact hmem.1
    calc M.minReward = (1 / (N : ℝ)) * ((N : ℝ) * M.minReward) := by field_simp [hNpos.ne']
      _ ≤ (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, cvarStep M α s u t :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
  · have hsum : ∑ t ∈ Finset.range N, cvarStep M α s u t ≤ (N : ℝ) * M.maxReward := by
      have hle : ∑ t ∈ Finset.range N, cvarStep M α s u t ≤ ∑ _t ∈ Finset.range N, M.maxReward := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hmem := cvarStep_mem_rewardInterval M hα s u t
        rw [M.rewardInterval_def] at hmem
        exact hmem.2
      simpa [nsmul_eq_mul] using hle
    calc (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, cvarStep M α s u t
        ≤ (1 / (N : ℝ)) * ((N : ℝ) * M.maxReward) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = M.maxReward := by field_simp [hNpos.ne']

lemma eventually_cesaroCVaR_mem_rewardInterval [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (s : S) (u : HistoryPolicy M) :
    ∀ᶠ N in atTop, cesaroCVaR M α s u N ∈ M.rewardInterval :=
  (eventually_ge_atTop 1).mono fun _ hN ↦ cesaroCVaR_mem_rewardInterval M hα s u hN

/-- Limsup long-run CVaR `\mathrm{CVaR}_+^u(s)` (`\label{equ:lrc+}`). -/
noncomputable def cvarUpper [Nonempty S] (M : FiniteAdmMDP S A)
    (α : ℝ) (s : S) (u : HistoryPolicy M) : ℝ :=
  Filter.limsup (cesaroCVaR M α s u) Filter.atTop

/-- Liminf long-run CVaR `\mathrm{CVaR}_-^u(s)` (`\label{equ:lrc-}`). -/
noncomputable def cvarLower [Nonempty S] (M : FiniteAdmMDP S A)
    (α : ℝ) (s : S) (u : HistoryPolicy M) : ℝ :=
  Filter.liminf (cesaroCVaR M α s u) Filter.atTop

lemma cvarUpper_def [Nonempty S] (M : FiniteAdmMDP S A)
    (α : ℝ) (s : S) (u : HistoryPolicy M) :
    cvarUpper M α s u = Filter.limsup (cesaroCVaR M α s u) Filter.atTop := by
  rfl

lemma cvarLower_def [Nonempty S] (M : FiniteAdmMDP S A)
    (α : ℝ) (s : S) (u : HistoryPolicy M) :
    cvarLower M α s u = Filter.liminf (cesaroCVaR M α s u) Filter.atTop := by
  rfl

lemma cvarLower_le_cvarUpper [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (s : S) (u : HistoryPolicy M) :
    cvarLower M α s u ≤ cvarUpper M α s u := by
  have hf := eventually_cesaroCVaR_mem_rewardInterval M hα s u
  rw [M.rewardInterval_def] at hf
  rw [cvarLower_def, cvarUpper_def]
  exact Filter.liminf_le_limsup_of_eventually_mem_Icc hf

lemma cvarUpper_mem_rewardInterval [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (s : S) (u : HistoryPolicy M) :
    cvarUpper M α s u ∈ M.rewardInterval := by
  have hf := eventually_cesaroCVaR_mem_rewardInterval M hα s u
  have hlu := cvarLower_le_cvarUpper M hα s u
  rw [M.rewardInterval_def] at hf ⊢
  rw [cvarUpper_def] at hlu ⊢
  rw [cvarLower_def] at hlu
  exact ⟨(Filter.le_liminf_of_eventually_mem_Icc hf).trans hlu,
    Filter.limsup_le_of_eventually_mem_Icc hf⟩

lemma cvarLower_mem_rewardInterval [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (s : S) (u : HistoryPolicy M) :
    cvarLower M α s u ∈ M.rewardInterval := by
  have hf := eventually_cesaroCVaR_mem_rewardInterval M hα s u
  have hlu := cvarLower_le_cvarUpper M hα s u
  rw [M.rewardInterval_def] at hf ⊢
  rw [cvarLower_def] at hlu ⊢
  rw [cvarUpper_def] at hlu
  exact ⟨Filter.le_liminf_of_eventually_mem_Icc hf,
    hlu.trans (Filter.limsup_le_of_eventually_mem_Icc hf)⟩

/-- Policy set `\hat{U}` where the long-run CVaR limit is well defined:
`cvarUpper M α s u = cvarLower M α s u` for all `s : S` (`\label{def:lrcvr}`). -/
def HasLongRunCVaR [Nonempty S] (M : FiniteAdmMDP S A)
    (α : ℝ) (u : HistoryPolicy M) : Prop :=
  ∀ s : S, cvarUpper M α s u = cvarLower M α s u

lemma hasLongRunCVaR_def [Nonempty S] (M : FiniteAdmMDP S A)
    (α : ℝ) (u : HistoryPolicy M) :
    HasLongRunCVaR M α u = (∀ s : S, cvarUpper M α s u = cvarLower M α s u) := by
  rfl

@[simp, grind =]
lemma hasLongRunCVaR_iff [Nonempty S] (M : FiniteAdmMDP S A)
    (α : ℝ) (u : HistoryPolicy M) :
    HasLongRunCVaR M α u ↔ ∀ s : S, cvarUpper M α s u = cvarLower M α s u := by
  rfl

/-- Well-defined long-run CVaR `\mathrm{CVaR}^u(s)` (`\label{equ:lrc}`). -/
noncomputable def longRunCVaR [Nonempty S] (M : FiniteAdmMDP S A)
    (α : ℝ) (s : S) (u : HistoryPolicy M) : ℝ :=
  cvarLower M α s u

lemma longRunCVaR_def [Nonempty S] (M : FiniteAdmMDP S A)
    (α : ℝ) (s : S) (u : HistoryPolicy M) :
    longRunCVaR M α s u = cvarLower M α s u := by
  rfl

lemma longRunCVaR_eq_cvarUpper [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} {u : HistoryPolicy M} (hu : HasLongRunCVaR M α u) (s : S) :
    longRunCVaR M α s u = cvarUpper M α s u := by
  rw [longRunCVaR_def]
  exact ((hasLongRunCVaR_iff M α u).mp hu s).symm

theorem tendsto_cesaroCVaR_longRunCVaR [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {u : HistoryPolicy M}
    (hu : HasLongRunCVaR M α u) (s : S) :
    Tendsto (cesaroCVaR M α s u) atTop (𝓝 (longRunCVaR M α s u)) := by
  have hf := eventually_cesaroCVaR_mem_rewardInterval M hα s u
  rw [M.rewardInterval_def] at hf
  have huc : cvarUpper M α s u = cvarLower M α s u := (hasLongRunCVaR_iff M α u).mp hu s
  rw [cvarUpper_def, cvarLower_def] at huc
  rw [longRunCVaR_def, cvarLower_def]
  exact tendsto_of_le_liminf_of_limsup_le le_rfl huc.le
    (Filter.isBoundedUnder_le_of_eventually_mem_Icc hf)
    (Filter.isBoundedUnder_ge_of_eventually_mem_Icc hf)

lemma hasLongRunCVaR_iff_tendsto [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (u : HistoryPolicy M) :
    HasLongRunCVaR M α u ↔ ∀ s : S, ∃ l : ℝ, Tendsto (cesaroCVaR M α s u) atTop (𝓝 l) := by
  refine ⟨fun hu s ↦ ⟨longRunCVaR M α s u, tendsto_cesaroCVaR_longRunCVaR M hα hu s⟩,
    fun h ↦ (hasLongRunCVaR_iff M α u).mpr fun s ↦ ?_⟩
  obtain ⟨l, hl⟩ := h s
  rw [cvarUpper_def, cvarLower_def, hl.limsup_eq, hl.liminf_eq]

/-- Limsup optimal value `\mathrm{CVaR}_+^*(s) = \sup_{u \in U} \mathrm{CVaR}_+^u(s)`
(`\label{def:supmaxoptim}`). -/
noncomputable def optCVaRUpper [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) (s : S) : ℝ :=
  sSup ((fun u : HistoryPolicy M ↦ cvarUpper M α s u) '' Set.univ)

/-- Liminf optimal value `\mathrm{CVaR}_-^*(s) = \sup_{u \in U} \mathrm{CVaR}_-^u(s)`
(`\label{def:infmaxoptim}`). -/
noncomputable def optCVaRLower [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) (s : S) : ℝ :=
  sSup ((fun u : HistoryPolicy M ↦ cvarLower M α s u) '' Set.univ)

/-- Limit optimal value `\mathrm{CVaR}^*(s) = \sup_{u \in \hat{U}} \mathrm{CVaR}^u(s)`
(`\label{def:maxoptim}`). -/
noncomputable def optCVaR [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) (s : S) : ℝ :=
  sSup ((fun u : HistoryPolicy M ↦ longRunCVaR M α s u) '' {u | HasLongRunCVaR M α u})

lemma optCVaRUpper_def [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) (s : S) :
    optCVaRUpper M α s = sSup ((fun u : HistoryPolicy M ↦ cvarUpper M α s u) '' Set.univ) := by
  rfl

lemma optCVaRLower_def [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) (s : S) :
    optCVaRLower M α s = sSup ((fun u : HistoryPolicy M ↦ cvarLower M α s u) '' Set.univ) := by
  rfl

lemma optCVaR_def [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) (s : S) :
    optCVaR M α s =
      sSup ((fun u : HistoryPolicy M ↦ longRunCVaR M α s u) '' {u | HasLongRunCVaR M α u}) := by
  rfl

lemma cvarLower_le_optCVaRLower [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (s : S) (u : HistoryPolicy M) :
    cvarLower M α s u ≤ optCVaRLower M α s := by
  rw [optCVaRLower_def]
  refine le_csSup ⟨M.maxReward, ?_⟩ ⟨u, Set.mem_univ u, rfl⟩
  rintro _ ⟨v, _, rfl⟩
  have hmem := cvarLower_mem_rewardInterval M hα s v
  rw [M.rewardInterval_def] at hmem
  exact hmem.2

lemma cvarUpper_le_optCVaRUpper [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (s : S) (u : HistoryPolicy M) :
    cvarUpper M α s u ≤ optCVaRUpper M α s := by
  rw [optCVaRUpper_def]
  refine le_csSup ⟨M.maxReward, ?_⟩ ⟨u, Set.mem_univ u, rfl⟩
  rintro _ ⟨v, _, rfl⟩
  have hmem := cvarUpper_mem_rewardInterval M hα s v
  rw [M.rewardInterval_def] at hmem
  exact hmem.2

lemma longRunCVaR_le_optCVaR [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (s : S) {u : HistoryPolicy M}
    (hu : HasLongRunCVaR M α u) :
    longRunCVaR M α s u ≤ optCVaR M α s := by
  rw [optCVaR_def]
  refine le_csSup ⟨M.maxReward, ?_⟩ ⟨u, hu, rfl⟩
  rintro _ ⟨v, _, rfl⟩
  have hmem := cvarLower_mem_rewardInterval M hα s v
  rw [M.rewardInterval_def] at hmem
  exact hmem.2

/-- **Assumption 1 (`\label{ass:ergo}`):** for every stationary randomized policy `d ∈ D`, the
induced Markov chain is unichain and aperiodic on its unique closed communicating class. -/
def IsErgodicMDP [DecidableEq S] (M : FiniteAdmMDP S A) : Prop :=
  ∀ d : StationaryPolicy M,
    d.transitionMatrix.IsUnichain ∧
      ∀ hU : d.transitionMatrix.IsUnichain,
        ∀ x ∈ hU.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
          0 < (d.transitionMatrix ^ k) x x

lemma isErgodicMDP_def [DecidableEq S] (M : FiniteAdmMDP S A) :
    IsErgodicMDP M = (∀ d : StationaryPolicy M,
      d.transitionMatrix.IsUnichain ∧
        ∀ hU : d.transitionMatrix.IsUnichain,
          ∀ x ∈ hU.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
            0 < (d.transitionMatrix ^ k) x x) := by
  rfl

lemma IsErgodicMDP.isUnichain [DecidableEq S] {M : FiniteAdmMDP S A} (hErg : IsErgodicMDP M)
    (d : StationaryPolicy M) : d.transitionMatrix.IsUnichain :=
  (hErg d).1

lemma IsErgodicMDP.aperiodic [DecidableEq S] {M : FiniteAdmMDP S A} (hErg : IsErgodicMDP M)
    (d : StationaryPolicy M) :
    ∀ x ∈ (hErg.isUnichain d).uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      0 < (d.transitionMatrix ^ k) x x :=
  (hErg d).2 (hErg.isUnichain d)

/-- `IsErgodicMDP` implies `IsUnichainMDP M.extKernel`. -/
theorem IsErgodicMDP.isUnichainMDP_extKernel [DecidableEq S] {M : FiniteAdmMDP S A}
    (hErg : IsErgodicMDP M) : IsUnichainMDP M.extKernel := by
  refine ⟨M.isMDPTransitionKernel_extKernel, fun d_raw ↦ ?_⟩
  let d : DeterministicPolicy M := ⟨fun s ↦ M.projAdm s (d_raw s), fun s ↦ M.projAdm_mem s _⟩
  have hmat : mdpPolicyTransitionMatrix M.extKernel (deterministicPolicyMatrix d_raw) =
      d.toStationary.transitionMatrix := by
    rw [StationaryPolicy.transitionMatrix_eq_extKernel, d.toStationary_toMatrix]
    ext s s'
    simp only [mdpPolicyTransitionMatrix_deterministicPolicyMatrix, d]
    exact (M.extKernel_projAdm s (d_raw s) s').symm
  rw [hmat]
  exact hErg.isUnichain d.toStationary

/-- Steady-state state–action occupancy distribution `π^d` under stationary policy `d`
(`\label{equ:steady}`). -/
noncomputable def stationaryOccup [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (d : StationaryPolicy M) : S × A → ℝ :=
  fun p ↦ (hErg.isUnichain d).stationary p.1 * d.act p.1 p.2

lemma stationaryOccup_def [DecidableEq S] (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M)
    (d : StationaryPolicy M) :
    stationaryOccup M hErg d = fun p ↦ (hErg.isUnichain d).stationary p.1 * d.act p.1 p.2 := by
  rfl

@[simp, grind =]
lemma stationaryOccup_apply [DecidableEq S] (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M)
    (d : StationaryPolicy M) (i : S) (a : A) :
    stationaryOccup M hErg d (i, a) = (hErg.isUnichain d).stationary i * d.act i a := by
  rfl

lemma stationaryOccup_eq_policyStateActionOccupancy [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (d : StationaryPolicy M) :
    stationaryOccup M hErg d = policyStateActionOccupancy
      (show (mdpPolicyTransitionMatrix M.extKernel d.toMatrix).IsUnichain from by
        rw [← d.transitionMatrix_eq_extKernel]; exact hErg.isUnichain d) := by
  have hU' : (mdpPolicyTransitionMatrix M.extKernel d.toMatrix).IsUnichain := by
    rw [← d.transitionMatrix_eq_extKernel]
    exact hErg.isUnichain d
  have hstat : (hErg.isUnichain d).stationary = policyStationary hU' := by
    symm
    refine (hErg.isUnichain d).eq_stationary hU'.isProbDist_stationary ?_
    rw [d.transitionMatrix_eq_extKernel]
    exact hU'.isStationaryMeasure_stationary
  ext ⟨i, a⟩
  simp [policyStateActionOccupancy_apply, hstat]

lemma isProbDist_stationaryOccup [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (d : StationaryPolicy M) :
    IsProbDist (stationaryOccup M hErg d) := by
  have hU := hErg.isUnichain d
  have hprob := hU.isProbDist_stationary
  rw [isProbDist_iff]
  refine ⟨fun ⟨i, a⟩ ↦ mul_nonneg (hprob.nonneg i) (d.nonneg i a), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [stationaryOccup_apply, ← Finset.mul_sum, d.sum_univ_eq_one, mul_one, hprob.sum_eq_one]

lemma stationaryOccup_zero_of_notMem [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (d : StationaryPolicy M) {i : S} {a : A} (ha : a ∉ M.adm i) :
    stationaryOccup M hErg d (i, a) = 0 := by
  rw [stationaryOccup_apply, d.zero_of_notMem i a ha, mul_zero]

/-- Convergence of `t`-step state–action marginals to `stationaryOccup M hErg d`
(`\label{equ:steady}`). -/
theorem tendsto_stepDist_stationaryOccup [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (d : StationaryPolicy M) (s : S) (i : S) (a : A) :
    Tendsto (fun t : ℕ ↦ stepDist M s d.toHistoryPolicy t (i, a)) atTop
      (𝓝 (stationaryOccup M hErg d (i, a))) := by
  classical
  let ν : S → ℝ := Pi.single s 1
  have hν : IsProbDist ν := isProbDist_iff.mpr ⟨fun j ↦ by
    dsimp only [ν]; rw [Pi.single_apply]; split_ifs <;> norm_num, by simp [ν]⟩
  have hstate : ∀ t : ℕ, ∀ j : S,
      ∑ b : A, stepDist M s d.toHistoryPolicy t (j, b) = (ν ᵥ* d.transitionMatrix ^ t) j := by
    intro t
    induction t with
    | zero =>
      intro j
      simp_rw [stepDist_zero]
      by_cases hj : j = s
      · subst hj
        simp [ν, d.sum_univ_eq_one j]
      · simp [ν, hj]
    | succ t ih =>
      intro j
      rw [stepDist_fst_succ, pow_succ, ← Matrix.vecMul_vecMul]
      have hfactor : ∀ (k : S) (b : A),
          stepDist M s d.toHistoryPolicy t (k, b) =
            (∑ c : A, stepDist M s d.toHistoryPolicy t (k, c)) * d.act k b := by
        cases t with
        | zero =>
          intro k b
          rw [stepDist_zero]
          by_cases hk : k = s
          · subst hk
            have hsum1 : ∑ c : A, stepDist M k d.toHistoryPolicy 0 (k, c) = 1 := by
              simp [stepDist_zero, d.sum_univ_eq_one k]
            simp [hsum1]
          · have hsum0 : ∑ c : A, stepDist M s d.toHistoryPolicy 0 (k, c) = 0 := by
              simp [stepDist_zero, hk]
            simp [hsum0, hk]
        | succ m =>
          intro k b
          rw [← d.toMarkovPolicy_toHistoryPolicy]
          simpa using stepDist_succ_of_markov M s d.toMarkovPolicy m k b
      rw [Fintype.sum_prod_type]
      have hrow : ∀ k : S, ∑ b : A, stepDist M s d.toHistoryPolicy t (k, b) *
          M.extKernel k b j = (ν ᵥ* d.transitionMatrix ^ t) k *
          ∑ b : A, M.extKernel k b j * d.act k b := fun k ↦ by
        rw [← ih k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hfactor k b]
        ring
      simp_rw [hrow]
      rw [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [StationaryPolicy.transitionMatrix_eq_extKernel, mdpPolicyTransitionMatrix_apply]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ by
        rw [StationaryPolicy.toMatrix_apply]
  have hstep : ∀ t : ℕ, stepDist M s d.toHistoryPolicy t (i, a) =
      (ν ᵥ* d.transitionMatrix ^ t) i * d.act i a := by
    intro t
    have hfactor : stepDist M s d.toHistoryPolicy t (i, a) =
        (∑ b : A, stepDist M s d.toHistoryPolicy t (i, b)) * d.act i a := by
      cases t with
      | zero =>
        rw [stepDist_zero]
        by_cases hi : i = s
        · subst hi
          have hsum1 : ∑ b : A, stepDist M i d.toHistoryPolicy 0 (i, b) = 1 := by
            simp [stepDist_zero, d.sum_univ_eq_one i]
          simp [hsum1]
        · have hsum0 : ∑ b : A, stepDist M s d.toHistoryPolicy 0 (i, b) = 0 := by
            simp [stepDist_zero, hi]
          simp [hsum0, hi]
      | succ m =>
        rw [← d.toMarkovPolicy_toHistoryPolicy]
        simpa using stepDist_succ_of_markov M s d.toMarkovPolicy m i a
    rw [hfactor, hstate]
  simp_rw [hstep, stationaryOccup_apply]
  exact ((hErg.isUnichain d).tendsto_vecMul_pow_of_isAperiodic_on_closedClass
    (hErg.aperiodic d) hν i).mul tendsto_const_nhds

/-- Feasibility set `X` of steady-state state–action occupancy vectors (`\label{equ:con}`). -/
def occupancyPolytope (M : FiniteAdmMDP S A) : Set (S × A → ℝ) :=
  {x | (∀ i a, a ∉ M.adm i → x (i, a) = 0) ∧
    (∀ p : S × A, 0 ≤ x p) ∧
    (∑ p : S × A, x p = 1) ∧
    (∀ j : S, ∑ a ∈ M.adm j, x (j, a) = ∑ p ∈ M.admPairs, M.P p.1 p.2 j * x p)}

lemma occupancyPolytope_def (M : FiniteAdmMDP S A) :
    occupancyPolytope M =
      {x | (∀ i a, a ∉ M.adm i → x (i, a) = 0) ∧
        (∀ p : S × A, 0 ≤ x p) ∧
        (∑ p : S × A, x p = 1) ∧
        (∀ j : S, ∑ a ∈ M.adm j, x (j, a) = ∑ p ∈ M.admPairs, M.P p.1 p.2 j * x p)} := by
  rfl

@[simp, grind =]
lemma mem_occupancyPolytope_iff (M : FiniteAdmMDP S A) {x : S × A → ℝ} :
    x ∈ occupancyPolytope M ↔
      (∀ i a, a ∉ M.adm i → x (i, a) = 0) ∧
      (∀ p : S × A, 0 ≤ x p) ∧
      (∑ p : S × A, x p = 1) ∧
      (∀ j : S, ∑ a ∈ M.adm j, x (j, a) = ∑ p ∈ M.admPairs, M.P p.1 p.2 j * x p) := by
  rw [occupancyPolytope_def, Set.mem_ofPred_eq]

/-- Bridge characterizing `occupancyPolytope M` as admissible-supported primal-feasible vectors of
`unichainOccupancyLPMatrix M.extKernel`. -/
theorem mem_occupancyPolytope_iff_isPrimalFeasible [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (x : S × A → ℝ) :
    x ∈ occupancyPolytope M ↔
      (∀ i a, a ∉ M.adm i → x (i, a) = 0) ∧
      LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix M.extKernel) (1 : S → ℝ) x := by
  rw [mem_occupancyPolytope_iff,
    isPrimalFeasible_unichainOccupancyLPMatrix_iff M.isMDPTransitionKernel_extKernel x]
  refine and_congr_right fun hzero ↦ ?_
  have hrow : ∀ j : S, ∑ a ∈ M.adm j, x (j, a) = ∑ a : A, x (j, a) := fun j ↦
    Finset.sum_subset (Finset.subset_univ (M.adm j)) fun a _ ha ↦ hzero j a ha
  have hcol : ∀ j : S, ∑ p ∈ M.admPairs, M.P p.1 p.2 j * x p =
      ∑ s : S, ∑ a : A, M.extKernel s a j * x (s, a) := fun j ↦ by
    rw [← Fintype.sum_prod_type (f := fun p : S × A ↦ M.extKernel p.1 p.2 j * x p)]
    have h1 : ∑ p ∈ M.admPairs, M.P p.1 p.2 j * x p =
        ∑ p ∈ M.admPairs, M.extKernel p.1 p.2 j * x p :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [M.mem_admPairs] at hp
        rw [M.extKernel_of_mem hp]
    have h2 : ∑ p ∈ M.admPairs, M.extKernel p.1 p.2 j * x p =
        ∑ p : S × A, M.extKernel p.1 p.2 j * x p :=
      Finset.sum_subset (Finset.subset_univ M.admPairs) fun p _ hp ↦ by
        rw [M.mem_admPairs] at hp
        rw [hzero p.1 p.2 hp, mul_zero]
    exact h1.trans h2
  constructor
  · rintro ⟨hnn, hsum1, hflow⟩
    refine ⟨hnn, fun j ↦ ?_, hsum1⟩
    rw [← hrow j, ← hcol j, hflow j]
  · rintro ⟨hnn, hflow, hsum1⟩
    refine ⟨hnn, hsum1, fun j ↦ ?_⟩
    rw [hrow j, hcol j, hflow j]

/-- Every point `x ∈ occupancyPolytope M` is a probability distribution on `S × A`. -/
lemma isProbDist_of_mem_occupancyPolytope {M : FiniteAdmMDP S A} {x : S × A → ℝ}
    (hx : x ∈ occupancyPolytope M) : IsProbDist x := by
  rw [mem_occupancyPolytope_iff] at hx
  exact isProbDist_iff.mpr ⟨hx.2.1, hx.2.2.1⟩

/-- Every steady-state occupancy `stationaryOccup M hErg d` belongs to `occupancyPolytope M`. -/
theorem stationaryOccup_mem_occupancyPolytope [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (d : StationaryPolicy M) :
    stationaryOccup M hErg d ∈ occupancyPolytope M := by
  have _ : Nonempty S := (hErg.isUnichain d).nonempty
  rw [mem_occupancyPolytope_iff_isPrimalFeasible]
  refine ⟨fun i a ha ↦ stationaryOccup_zero_of_notMem M hErg d ha, ?_⟩
  rw [stationaryOccup_eq_policyStateActionOccupancy]
  exact isPrimalFeasible_policyStateActionOccupancy M.isMDPTransitionKernel_extKernel
    d.isStochasticMatrix_toMatrix _

/-- Convexity of `occupancyPolytope M`. -/
theorem convex_occupancyPolytope (M : FiniteAdmMDP S A) :
    Convex ℝ (occupancyPolytope M) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_occupancyPolytope_iff] at hx₁ hx₂ ⊢
  refine ⟨fun i act hact ↦ by simp [hx₁.1 i act hact, hx₂.1 i act hact],
    fun p ↦ add_nonneg (mul_nonneg ha (hx₁.2.1 p)) (mul_nonneg hb (hx₂.2.1 p)), ?_, fun j ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx₁.2.2.1, hx₂.2.2.1, mul_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [hx₁.2.2.2 j, hx₂.2.2.2 j, Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun p _ ↦ by ring)
      (Finset.sum_congr rfl fun p _ ↦ by ring)

/-- Compactness of `occupancyPolytope M`. -/
theorem isCompact_occupancyPolytope (M : FiniteAdmMDP S A) :
    IsCompact (occupancyPolytope M) := by
  have hclosed : IsClosed (occupancyPolytope M) := by
    have h0 : IsClosed {x : S × A → ℝ | ∀ i a, a ∉ M.adm i → x (i, a) = 0} := by
      rw [show {x : S × A → ℝ | ∀ i a, a ∉ M.adm i → x (i, a) = 0} =
          ⋂ i : S, ⋂ a : A, ⋂ _ : a ∉ M.adm i, {x : S × A → ℝ | x (i, a) = 0} by ext x; simp]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply _) continuous_const
    have h1 : IsClosed {x : S × A → ℝ | ∀ p : S × A, 0 ≤ x p} := by
      rw [show {x : S × A → ℝ | ∀ p : S × A, 0 ≤ x p} =
          ⋂ p : S × A, {x : S × A → ℝ | 0 ≤ x p} by ext x; simp]
      exact isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p)
    have h2 : IsClosed {x : S × A → ℝ | ∑ p : S × A, x p = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have h3 : IsClosed {x : S × A → ℝ |
        ∀ j : S, ∑ a ∈ M.adm j, x (j, a) = ∑ p ∈ M.admPairs, M.P p.1 p.2 j * x p} := by
      rw [show {x : S × A → ℝ |
          ∀ j : S, ∑ a ∈ M.adm j, x (j, a) = ∑ p ∈ M.admPairs, M.P p.1 p.2 j * x p} =
          ⋂ j : S, {x : S × A → ℝ |
            ∑ a ∈ M.adm j, x (j, a) = ∑ p ∈ M.admPairs, M.P p.1 p.2 j * x p} by ext x; simp]
      exact isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) (by fun_prop)
    rw [occupancyPolytope_def]
    exact h0.inter (h1.inter (h2.inter h3))
  have hsub : occupancyPolytope M ⊆ Set.Icc (0 : S × A → ℝ) (fun _ ↦ 1) := fun x hx ↦ by
    rw [mem_occupancyPolytope_iff] at hx
    exact ⟨hx.2.1, fun p ↦ (Finset.single_le_sum (fun q _ ↦ hx.2.1 q)
      (Finset.mem_univ p)).trans_eq hx.2.2.1⟩
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

end Papers.arxiv_2312_01586
