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

public import PaperLib.Probability.Control.BellmanDuality
public import PaperLib.Probability.Decision.MarkovDecisionProcess.FeasibleAction
public import PaperLib.Probability.Decision.MarkovDecisionProcess.FeasibleHistoryPolicy
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Finite MDP Structure and Policy Hierarchy

Foundational finite-state/action MDP structure and policy spaces for Xia–Yu–Glynn (*On the
Maximization of Long-Run Reward CVaR for Markov Decision Processes*, `arXiv:2312.01586v1`),
Section 2.2 (`\label{sec:mdp}`):

* `FiniteAdmMDP`: finite MDP $\langle \mathcal{S}, \mathcal{A}, (\mathcal{A}(s))_{s \in
  \mathcal{S}}, \bm{P}, \bm{r} \rangle$ with nonempty admissible action sets $\mathcal{A}(s)$,
  reward bounds `minReward` ($L_r$), `maxReward` ($U_r$), `rewardInterval` ($[L_r, U_r]$), and
  canonical admissible extensions `projAdm`, `extKernel`, and `extReward` specializing
  `ProbabilityTheory.actionProjection`, `ProbabilityTheory.feasibleKernel`, and
  `ProbabilityTheory.feasibleCost` (`FeasibleAction`).
* Policy hierarchy: `HistoryPolicy` ($\mathbb{U}$), `MarkovPolicy` ($\mathbb{U}^{\mathrm{MR}}$),
  `StationaryPolicy` ($\mathbb{D}$), and `DeterministicPolicy`, together with embeddings
  `.toHistoryPolicy`, `.toMarkovPolicy`, `.toStationary`, stochastic policy matrix `.toMatrix`,
  one-step transition matrix `StationaryPolicy.transitionMatrix`, and canonical `.equivSubtype`
  bridges to `IsFeasibleHistoryPolicy`, `IsFeasibleStochasticPolicy`, and `IsFeasibleRule`
  (`FeasibleAction`, `FeasibleHistoryPolicy`).

## Main declarations

* `Papers.«arxiv-2312.01586».FiniteAdmMDP`, `Papers.«arxiv-2312.01586».FiniteAdmMDP.admPairs`,
  `Papers.«arxiv-2312.01586».FiniteAdmMDP.minReward`,
  `Papers.«arxiv-2312.01586».FiniteAdmMDP.maxReward`,
  `Papers.«arxiv-2312.01586».FiniteAdmMDP.rewardInterval`,
  `Papers.«arxiv-2312.01586».FiniteAdmMDP.isFeasibleMDPKernel`,
  `Papers.«arxiv-2312.01586».FiniteAdmMDP.projAdm`,
  `Papers.«arxiv-2312.01586».FiniteAdmMDP.extKernel`,
  `Papers.«arxiv-2312.01586».FiniteAdmMDP.extReward`.
* `Papers.«arxiv-2312.01586».HistoryPolicy`, `Papers.«arxiv-2312.01586».MarkovPolicy`,
  `Papers.«arxiv-2312.01586».MarkovPolicy.equivSubtype`,
  `Papers.«arxiv-2312.01586».StationaryPolicy`,
  `Papers.«arxiv-2312.01586».DeterministicPolicy`, and their `.equivSubtype` equivalences.

## Source correspondence

* Section 2.2 (`\label{sec:mdp}`): MDP tuple, $\mathcal{K}$, $[L_r, U_r]$, $\mathbb{U}$,
  $\mathbb{U}^{\mathrm{MR}}$, $\mathbb{D}$, and deterministic policies.

-/

public section

open Finset ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2312_01586

/-- Discrete-time finite MDP `⟨S, A, (A(s))_{s ∈ S}, P, r⟩` with state-dependent nonempty finite
admissible action sets `adm s`, stochastic transition probabilities `P s a ·` for `a ∈ adm s`,
and reward function `r`. -/
@[ext]
structure FiniteAdmMDP (S A : Type*) [Fintype S] [Fintype A] where
  /-- State-dependent nonempty finite set of admissible actions. -/
  adm : S → Finset A
  /-- Admissible action set at every state is nonempty. -/
  adm_nonempty : ∀ s : S, (adm s).Nonempty
  /-- Transition kernel `P s a s'`, valid for admissible actions `a ∈ adm s`. -/
  P : S → A → S → ℝ
  /-- Transition probabilities on admissible pairs are nonnegative. -/
  P_nonneg : ∀ s : S, ∀ a ∈ adm s, ∀ s' : S, 0 ≤ P s a s'
  /-- Transition probabilities on admissible pairs sum to `1`. -/
  P_sum_eq_one : ∀ s : S, ∀ a ∈ adm s, ∑ s' : S, P s a s' = 1
  /-- One-step reward function `r s a`. -/
  r : S → A → ℝ

variable {S A : Type*} [Fintype S] [Fintype A]

namespace FiniteAdmMDP

/-- Finite set `K = {(s, a) | a ∈ adm s}` of admissible state–action pairs. -/
noncomputable def admPairs (M : FiniteAdmMDP S A) : Finset (S × A) := by
  classical
  exact Finset.univ.filter fun p : S × A ↦ p.2 ∈ M.adm p.1

/-- Membership in `FiniteAdmMDP.admPairs`. -/
@[simp, grind =]
lemma mem_admPairs (M : FiniteAdmMDP S A) (p : S × A) :
    p ∈ M.admPairs ↔ p.2 ∈ M.adm p.1 := by
  classical simp [admPairs]

/-- `admPairs` is nonempty whenever the state space `S` is nonempty. -/
lemma admPairs_nonempty [Nonempty S] (M : FiniteAdmMDP S A) : M.admPairs.Nonempty := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨a, ha⟩ := M.adm_nonempty s
  exact ⟨(s, a), (mem_admPairs M (s, a)).mpr ha⟩

/-- Minimum reward `L_r = min_{(i,a) ∈ K} r(i, a)` over admissible pairs. -/
noncomputable def minReward [Nonempty S] (M : FiniteAdmMDP S A) : ℝ :=
  M.admPairs.inf' M.admPairs_nonempty (Function.uncurry M.r)

/-- Maximum reward `U_r = max_{(i,a) ∈ K} r(i, a)` over admissible pairs. -/
noncomputable def maxReward [Nonempty S] (M : FiniteAdmMDP S A) : ℝ :=
  M.admPairs.sup' M.admPairs_nonempty (Function.uncurry M.r)

/-- Bounded reward interval `Y = [L_r, U_r]`. -/
noncomputable def rewardInterval [Nonempty S] (M : FiniteAdmMDP S A) : Set ℝ :=
  Set.Icc M.minReward M.maxReward

/-- Definitional equality for `FiniteAdmMDP.minReward`. -/
lemma minReward_def [Nonempty S] (M : FiniteAdmMDP S A) :
    M.minReward = M.admPairs.inf' M.admPairs_nonempty (Function.uncurry M.r) := by
  rfl

/-- Definitional equality for `FiniteAdmMDP.maxReward`. -/
lemma maxReward_def [Nonempty S] (M : FiniteAdmMDP S A) :
    M.maxReward = M.admPairs.sup' M.admPairs_nonempty (Function.uncurry M.r) := by
  rfl

/-- Definitional equality for `FiniteAdmMDP.rewardInterval`. -/
lemma rewardInterval_def [Nonempty S] (M : FiniteAdmMDP S A) :
    M.rewardInterval = Set.Icc M.minReward M.maxReward := by
  rfl

/-- `M.minReward ≤ M.maxReward`. -/
lemma minReward_le_maxReward [Nonempty S] (M : FiniteAdmMDP S A) :
    M.minReward ≤ M.maxReward := by
  obtain ⟨p, hp⟩ := M.admPairs_nonempty
  exact (Finset.inf'_le (Function.uncurry M.r) hp).trans
    (Finset.le_sup' (Function.uncurry M.r) hp)

/-- Every admissible reward `M.r s a` lies in `M.rewardInterval`. -/
lemma r_mem_rewardInterval [Nonempty S] (M : FiniteAdmMDP S A) {s : S} {a : A}
    (ha : a ∈ M.adm s) : M.r s a ∈ M.rewardInterval := by
  have hp : (s, a) ∈ M.admPairs := (mem_admPairs M (s, a)).mpr ha
  exact ⟨Finset.inf'_le (Function.uncurry M.r) hp,
    Finset.le_sup' (Function.uncurry M.r) hp⟩

/-- `M.rewardInterval` is compact. -/
lemma isCompact_rewardInterval [Nonempty S] (M : FiniteAdmMDP S A) :
    IsCompact M.rewardInterval := by
  rw [rewardInterval_def]
  exact isCompact_Icc

/-- `M.rewardInterval` is convex. -/
lemma convex_rewardInterval [Nonempty S] (M : FiniteAdmMDP S A) :
    Convex ℝ M.rewardInterval := by
  rw [rewardInterval_def]
  exact convex_Icc _ _

/-- `M.rewardInterval` is nonempty. -/
lemma rewardInterval_nonempty [Nonempty S] (M : FiniteAdmMDP S A) :
    M.rewardInterval.Nonempty :=
  ⟨M.minReward, le_rfl, M.minReward_le_maxReward⟩

/-- `M.P` is a feasible MDP transition kernel for `M.adm`. -/
lemma isFeasibleMDPKernel (M : FiniteAdmMDP S A) : IsFeasibleMDPKernel M.adm M.P :=
  (isFeasibleMDPKernel_iff M.adm M.P).mpr fun s a ha ↦ ⟨M.P_nonneg s a ha, M.P_sum_eq_one s a ha⟩

/-- Projection onto `M.adm s`, returning `a` when `a ∈ M.adm s` and the chosen admissible
fallback otherwise. -/
noncomputable def projAdm (M : FiniteAdmMDP S A) (s : S) (a : A) : A :=
  ProbabilityTheory.actionProjection M.adm M.adm_nonempty s a

/-- Bridge identifying `M.projAdm` with `ProbabilityTheory.actionProjection`. -/
lemma projAdm_eq_actionProjection (M : FiniteAdmMDP S A) (s : S) (a : A) :
    M.projAdm s a = ProbabilityTheory.actionProjection M.adm M.adm_nonempty s a := by
  rfl

/-- `M.projAdm s a` is always admissible at `s`. -/
lemma projAdm_mem (M : FiniteAdmMDP S A) (s : S) (a : A) :
    M.projAdm s a ∈ M.adm s :=
  ProbabilityTheory.actionProjection_mem M.adm M.adm_nonempty s a

/-- `M.projAdm` is the identity on admissible actions. -/
@[simp, grind =]
lemma projAdm_eq_self (M : FiniteAdmMDP S A) {s : S} {a : A} (ha : a ∈ M.adm s) :
    M.projAdm s a = a :=
  ProbabilityTheory.actionProjection_of_mem M.adm M.adm_nonempty ha

/-- Totalized transition kernel `extKernel : S → A → S → ℝ` agreeing with `M.P` on
`M.adm s` and satisfying `IsMDPTransitionKernel M.extKernel`. -/
noncomputable def extKernel (M : FiniteAdmMDP S A) (s : S) (a : A) (s' : S) : ℝ :=
  ProbabilityTheory.feasibleKernel M.adm M.adm_nonempty M.P s a s'

/-- Bridge identifying `M.extKernel` with `ProbabilityTheory.feasibleKernel`. -/
lemma extKernel_eq_feasibleKernel (M : FiniteAdmMDP S A) (s : S) (a : A) (s' : S) :
    M.extKernel s a s' = ProbabilityTheory.feasibleKernel M.adm M.adm_nonempty M.P s a s' := by
  rfl

/-- Definitional equality for `FiniteAdmMDP.extKernel`. -/
lemma extKernel_def (M : FiniteAdmMDP S A) (s : S) (a : A) (s' : S) :
    M.extKernel s a s' = M.P s (M.projAdm s a) s' := by
  rw [extKernel_eq_feasibleKernel, projAdm_eq_actionProjection]
  exact ProbabilityTheory.feasibleKernel_apply M.adm M.adm_nonempty M.P s a s'

/-- `M.extKernel` agrees with `M.P` on admissible actions. -/
@[simp, grind =]
lemma extKernel_of_mem (M : FiniteAdmMDP S A) {s : S} {a : A} (ha : a ∈ M.adm s) (s' : S) :
    M.extKernel s a s' = M.P s a s' :=
  ProbabilityTheory.feasibleKernel_of_mem M.adm M.adm_nonempty M.P ha s'

/-- `M.extKernel` is invariant under projecting `a` via `M.projAdm`. -/
lemma extKernel_projAdm (M : FiniteAdmMDP S A) (s : S) (a : A) (s' : S) :
    M.extKernel s (M.projAdm s a) s' = M.extKernel s a s' := by
  rw [extKernel_of_mem M (M.projAdm_mem s a), extKernel_def]

/-- `M.extKernel` is an `IsMDPTransitionKernel`. -/
theorem isMDPTransitionKernel_extKernel (M : FiniteAdmMDP S A) :
    IsMDPTransitionKernel M.extKernel :=
  ProbabilityTheory.isMDPTransitionKernel_feasibleKernel M.adm_nonempty M.isFeasibleMDPKernel

/-- Totalized reward function `extReward : S → A → ℝ` projecting off-admissible actions into
`M.adm s` so all values remain in `[M.minReward, M.maxReward]`. -/
noncomputable def extReward (M : FiniteAdmMDP S A) (s : S) (a : A) : ℝ :=
  ProbabilityTheory.feasibleCost M.adm M.adm_nonempty M.r s a

/-- Bridge identifying `M.extReward` with `ProbabilityTheory.feasibleCost`. -/
lemma extReward_eq_feasibleCost (M : FiniteAdmMDP S A) (s : S) (a : A) :
    M.extReward s a = ProbabilityTheory.feasibleCost M.adm M.adm_nonempty M.r s a := by
  rfl

/-- Definitional equality for `FiniteAdmMDP.extReward`. -/
lemma extReward_def (M : FiniteAdmMDP S A) (s : S) (a : A) :
    M.extReward s a = M.r s (M.projAdm s a) := by
  rw [extReward_eq_feasibleCost, projAdm_eq_actionProjection]
  exact ProbabilityTheory.feasibleCost_apply M.adm M.adm_nonempty M.r s a

/-- `M.extReward` agrees with `M.r` on admissible actions. -/
@[simp, grind =]
lemma extReward_of_mem (M : FiniteAdmMDP S A) {s : S} {a : A} (ha : a ∈ M.adm s) :
    M.extReward s a = M.r s a :=
  ProbabilityTheory.feasibleCost_of_mem M.adm M.adm_nonempty M.r ha

/-- `M.extReward` is invariant under projecting `a` via `M.projAdm`. -/
lemma extReward_projAdm (M : FiniteAdmMDP S A) (s : S) (a : A) :
    M.extReward s (M.projAdm s a) = M.extReward s a := by
  rw [extReward_of_mem M (M.projAdm_mem s a), extReward_def]

/-- Every value of `M.extReward` lies in `M.rewardInterval = [L_r, U_r]`. -/
lemma extReward_mem_rewardInterval [Nonempty S] (M : FiniteAdmMDP S A) (s : S) (a : A) :
    M.extReward s a ∈ M.rewardInterval := by
  rw [extReward_def]
  exact M.r_mem_rewardInterval (M.projAdm_mem s a)

end FiniteAdmMDP

/-- History-dependent randomized policy `u ∈ U`, prescribing a probability distribution
`act t hist s` supported on `M.adm s` at each stage `t : ℕ`, given history
`hist : Fin t → S × A` and current state `s : S`. -/
@[ext]
structure HistoryPolicy (M : FiniteAdmMDP S A) where
  /-- Action probabilities `u_t(a | h_t)` given prefix pairs `(s_0, a_0), ..., (s_{t-1}, a_{t-1})`
  and current state `s_t`. -/
  act : (t : ℕ) → (Fin t → S × A) → S → A → ℝ
  /-- Nonnegativity of action probabilities. -/
  nonneg : ∀ t hist s a, 0 ≤ act t hist s a
  /-- Zero mass outside the admissible action set `M.adm s`. -/
  zero_of_notMem : ∀ t hist s a, a ∉ M.adm s → act t hist s a = 0
  /-- Total probability mass over `M.adm s` equals `1`. -/
  sum_eq_one : ∀ t hist s, ∑ a ∈ M.adm s, act t hist s a = 1

namespace HistoryPolicy

lemma sum_univ_eq_one {M : FiniteAdmMDP S A} (u : HistoryPolicy M)
    (t : ℕ) (hist : Fin t → S × A) (s : S) : ∑ a : A, u.act t hist s a = 1 := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (M.adm s))
    fun a _ ha ↦ u.zero_of_notMem t hist s a ha]
  exact u.sum_eq_one t hist s

lemma isProbDist {M : FiniteAdmMDP S A} (u : HistoryPolicy M)
    (t : ℕ) (hist : Fin t → S × A) (s : S) : IsProbDist (u.act t hist s) :=
  isProbDist_iff.mpr ⟨u.nonneg t hist s, u.sum_univ_eq_one t hist s⟩

omit [Fintype S] [Fintype A] in
private def toMdpHistory : ∀ {t : ℕ}, MdpHistory S A t → Fin t → S × A
  | 0, .init _ => Fin.elim0
  | _ + 1, .step h a _ => Fin.snoc (α := fun _ ↦ S × A) (toMdpHistory h) (h.last, a)

omit [Fintype S] [Fintype A] in
private def ofMdpHistory : ∀ (t : ℕ), (Fin t → S × A) → S → MdpHistory S A t
  | 0, _, s => .init s
  | t + 1, hist, s =>
      .step (ofMdpHistory t (fun k ↦ hist k.castSucc) (hist ⟨t, Nat.lt_succ_self t⟩).1)
        (hist ⟨t, Nat.lt_succ_self t⟩).2 s

omit [Fintype S] [Fintype A] in
private lemma last_ofMdpHistory (t : ℕ) (hist : Fin t → S × A) (s : S) :
    (ofMdpHistory t hist s).last = s := by
  cases t <;> rfl

omit [Fintype S] [Fintype A] in
private lemma ofMdpHistory_toMdpHistory :
    ∀ {t : ℕ} (h : MdpHistory S A t), ofMdpHistory t (toMdpHistory h) h.last = h
  | 0, .init _ => rfl
  | t + 1, .step h a s => by
    have hcast :
        (fun k : Fin t ↦
          Fin.snoc (α := fun _ ↦ S × A) (toMdpHistory h) (h.last, a) k.castSucc) =
          toMdpHistory h := by
      funext k
      exact @Fin.snoc_castSucc t (fun _ ↦ S × A) (h.last, a) (toMdpHistory h) k
    have hlast :
        Fin.snoc (α := fun _ ↦ S × A) (toMdpHistory h) (h.last, a)
          ⟨t, Nat.lt_succ_self t⟩ = (h.last, a) :=
      @Fin.snoc_last t (fun _ ↦ S × A) (h.last, a) (toMdpHistory h)
    change MdpHistory.step
      (ofMdpHistory t
        (fun k ↦ Fin.snoc (α := fun _ ↦ S × A) (toMdpHistory h) (h.last, a) k.castSucc)
        (Fin.snoc (α := fun _ ↦ S × A) (toMdpHistory h) (h.last, a)
          ⟨t, Nat.lt_succ_self t⟩).1)
      (Fin.snoc (α := fun _ ↦ S × A) (toMdpHistory h) (h.last, a)
        ⟨t, Nat.lt_succ_self t⟩).2 s =
      MdpHistory.step h a s
    rw [hcast, hlast, ofMdpHistory_toMdpHistory h]

omit [Fintype S] [Fintype A] in
private lemma toMdpHistory_ofMdpHistory :
    ∀ (t : ℕ) (hist : Fin t → S × A) (s : S),
      toMdpHistory (ofMdpHistory t hist s) = hist
  | 0, hist, _ => by
    funext i
    exact Fin.elim0 i
  | t + 1, hist, s => by
    change Fin.snoc (α := fun _ ↦ S × A)
      (toMdpHistory (ofMdpHistory t (fun k ↦ hist k.castSucc)
        (hist ⟨t, Nat.lt_succ_self t⟩).1))
      ((ofMdpHistory t (fun k ↦ hist k.castSucc) (hist ⟨t, Nat.lt_succ_self t⟩).1).last,
        (hist ⟨t, Nat.lt_succ_self t⟩).2) = hist
    rw [toMdpHistory_ofMdpHistory t, last_ofMdpHistory]
    funext i
    induction i using Fin.lastCases with
    | last => exact @Fin.snoc_last t (fun _ ↦ S × A) _ _
    | cast j => exact @Fin.snoc_castSucc t (fun _ ↦ S × A) _ _ j

/-- Canonical embedding of `HistoryPolicy M` into `ProbabilityTheory.MdpHistoryPolicy S A`. -/
def toMdpHistoryPolicy {M : FiniteAdmMDP S A} (u : HistoryPolicy M) :
    MdpHistoryPolicy S A where
  actDist t h a := u.act t (toMdpHistory h) h.last a
  nonneg t h a := u.nonneg t (toMdpHistory h) h.last a
  sum_eq_one t h := u.sum_univ_eq_one t (toMdpHistory h) h.last

@[simp, grind =]
lemma toMdpHistoryPolicy_actDist_init {M : FiniteAdmMDP S A} (u : HistoryPolicy M)
    (s : S) (a : A) :
    u.toMdpHistoryPolicy.actDist 0 (MdpHistory.init s) a = u.act 0 Fin.elim0 s a := by
  rfl

/-- Every `u : HistoryPolicy M` embeds as a feasible `MdpHistoryPolicy` for `M.adm`. -/
lemma isFeasibleHistoryPolicy_toMdpHistoryPolicy {M : FiniteAdmMDP S A}
    (u : HistoryPolicy M) :
    IsFeasibleHistoryPolicy M.adm u.toMdpHistoryPolicy :=
  fun t h a ha ↦ u.zero_of_notMem t (toMdpHistory h) h.last a ha

/-- Recover a `HistoryPolicy M` from a feasible `ProbabilityTheory.MdpHistoryPolicy S A`. -/
def ofMdpHistoryPolicy {M : FiniteAdmMDP S A} (π : MdpHistoryPolicy S A)
    (hπ : IsFeasibleHistoryPolicy M.adm π) : HistoryPolicy M where
  act t hist s a := π.actDist t (ofMdpHistory t hist s) a
  nonneg t hist s a := π.nonneg t (ofMdpHistory t hist s) a
  zero_of_notMem t hist s a ha :=
    hπ t (ofMdpHistory t hist s) a (by rw [last_ofMdpHistory]; exact ha)
  sum_eq_one t hist s := by
    classical
    rw [Finset.sum_subset (Finset.subset_univ (M.adm s))
      fun a _ ha ↦ hπ t (ofMdpHistory t hist s) a (by rw [last_ofMdpHistory]; exact ha)]
    exact π.sum_eq_one t (ofMdpHistory t hist s)

/-- Round-trip identity `ofMdpHistoryPolicy u.toMdpHistoryPolicy _ = u`. -/
@[simp]
lemma ofMdpHistoryPolicy_toMdpHistoryPolicy {M : FiniteAdmMDP S A} (u : HistoryPolicy M) :
    ofMdpHistoryPolicy u.toMdpHistoryPolicy u.isFeasibleHistoryPolicy_toMdpHistoryPolicy = u := by
  ext t hist s a
  change u.act t (toMdpHistory (ofMdpHistory t hist s)) (ofMdpHistory t hist s).last a =
    u.act t hist s a
  rw [toMdpHistory_ofMdpHistory, last_ofMdpHistory]

/-- Round-trip identity `(ofMdpHistoryPolicy π hπ).toMdpHistoryPolicy = π`. -/
@[simp]
lemma toMdpHistoryPolicy_ofMdpHistoryPolicy {M : FiniteAdmMDP S A} (π : MdpHistoryPolicy S A)
    (hπ : IsFeasibleHistoryPolicy M.adm π) :
    (ofMdpHistoryPolicy π hπ).toMdpHistoryPolicy = π := by
  ext t h a
  change π.actDist t (ofMdpHistory t (toMdpHistory h) h.last) a = π.actDist t h a
  rw [ofMdpHistory_toMdpHistory]

/-- Canonical equivalence between `HistoryPolicy M` and feasible
`ProbabilityTheory.MdpHistoryPolicy S A` instances. -/
def equivSubtype (M : FiniteAdmMDP S A) :
    HistoryPolicy M ≃ {π : MdpHistoryPolicy S A // IsFeasibleHistoryPolicy M.adm π} where
  toFun u := ⟨u.toMdpHistoryPolicy, u.isFeasibleHistoryPolicy_toMdpHistoryPolicy⟩
  invFun π := ofMdpHistoryPolicy π.1 π.2
  left_inv u := ofMdpHistoryPolicy_toMdpHistoryPolicy u
  right_inv π := Subtype.ext (toMdpHistoryPolicy_ofMdpHistoryPolicy π.1 π.2)

lemma toMdpHistoryPolicy_injective {M : FiniteAdmMDP S A} :
    Function.Injective (toMdpHistoryPolicy (M := M)) := by
  intro u₁ u₂ h
  have h' : equivSubtype M u₁ = equivSubtype M u₂ := Subtype.ext h
  exact (equivSubtype M).injective h'

/-- A `HistoryPolicy M` whose stage action distributions depend only on `s` embeds via
`toMdpHistoryPolicy` as `MdpHistoryPolicy.ofStochastic`. -/
lemma toMdpHistoryPolicy_eq_ofStochastic {M : FiniteAdmMDP S A} (u : HistoryPolicy M)
    (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π)
    (hact : ∀ t hist s a, u.act t hist s a = π s a) :
    u.toMdpHistoryPolicy = MdpHistoryPolicy.ofStochastic π hπ := by
  ext t h a
  exact hact t (toMdpHistory h) h.last a

end HistoryPolicy

/-- Markov randomized policy `u ∈ U^{MR}`, depending only on time `t` and current state `s`. -/
@[ext]
structure MarkovPolicy (M : FiniteAdmMDP S A) where
  /-- Time- and state-dependent action probabilities `u_t(a | s)`. -/
  act : ℕ → S → A → ℝ
  /-- Nonnegativity of action probabilities. -/
  nonneg : ∀ t s a, 0 ≤ act t s a
  /-- Zero mass outside `M.adm s`. -/
  zero_of_notMem : ∀ t s a, a ∉ M.adm s → act t s a = 0
  /-- Total probability mass over `M.adm s` equals `1`. -/
  sum_eq_one : ∀ t s, ∑ a ∈ M.adm s, act t s a = 1

namespace MarkovPolicy

/-- Canonical embedding `U^{MR} ↪ U`. -/
def toHistoryPolicy {M : FiniteAdmMDP S A} (u : MarkovPolicy M) : HistoryPolicy M where
  act t _ s a := u.act t s a
  nonneg t _ s a := u.nonneg t s a
  zero_of_notMem t _ s a ha := u.zero_of_notMem t s a ha
  sum_eq_one t _ s := u.sum_eq_one t s

@[simp, grind =]
lemma toHistoryPolicy_act {M : FiniteAdmMDP S A} (u : MarkovPolicy M)
    (t : ℕ) (hist : Fin t → S × A) (s : S) (a : A) :
    u.toHistoryPolicy.act t hist s a = u.act t s a := by
  rfl

lemma toHistoryPolicy_injective {M : FiniteAdmMDP S A} :
    Function.Injective (toHistoryPolicy (M := M)) := by
  intro u₁ u₂ h
  ext t s a
  have hhist : Fin t → S × A := fun _ ↦ (s, (M.adm_nonempty s).choose)
  exact congr_fun (congr_fun (congr_fun (congrArg HistoryPolicy.act h) t) hhist) s |>
    fun h' ↦ congr_fun h' a

/-- Time-indexed stochastic policy matrix `σ_t : Matrix S A ℝ`. -/
def toMatrix {M : FiniteAdmMDP S A} (u : MarkovPolicy M) (t : ℕ) : Matrix S A ℝ :=
  Matrix.of (u.act t)

@[simp, grind =]
lemma toMatrix_apply {M : FiniteAdmMDP S A} (u : MarkovPolicy M) (t : ℕ) (s : S) (a : A) :
    u.toMatrix t s a = u.act t s a := by
  rfl

lemma sum_univ_eq_one {M : FiniteAdmMDP S A} (u : MarkovPolicy M) (t : ℕ) (s : S) :
    ∑ a : A, u.act t s a = 1 := by
  have hhist : Fin t → S × A := fun _ ↦ (s, (M.adm_nonempty s).choose)
  simpa using u.toHistoryPolicy.sum_univ_eq_one t hhist s

lemma isMarkovStrategy_toMatrix {M : FiniteAdmMDP S A} (u : MarkovPolicy M) :
    IsMarkovStrategy u.toMatrix := by
  intro t
  rw [isStochasticMatrix_iff]
  refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
  · rw [toMatrix_apply]; exact u.nonneg t s a
  · simp_rw [toMatrix_apply]; exact u.sum_univ_eq_one t s

/-- `u.toMatrix t` is a feasible stochastic policy for `M.adm` at stage `t`. -/
lemma isFeasibleStochasticPolicy_toMatrix {M : FiniteAdmMDP S A} (u : MarkovPolicy M) (t : ℕ) :
    IsFeasibleStochasticPolicy M.adm (u.toMatrix t) :=
  (isFeasibleStochasticPolicy_iff M.adm (u.toMatrix t)).mpr
    ⟨u.isMarkovStrategy_toMatrix t, fun s a ha ↦ u.zero_of_notMem t s a ha⟩

/-- Canonical equivalence between `MarkovPolicy M` and sequences of feasible stochastic policy
matrices `{σ : ℕ → Matrix S A ℝ // ∀ t : ℕ, IsFeasibleStochasticPolicy M.adm (σ t)}`. -/
def equivSubtype (M : FiniteAdmMDP S A) :
    MarkovPolicy M ≃ {σ : ℕ → Matrix S A ℝ // ∀ t : ℕ, IsFeasibleStochasticPolicy M.adm (σ t)} where
  toFun u := ⟨u.toMatrix, u.isFeasibleStochasticPolicy_toMatrix⟩
  invFun σ := {
    act := fun t s a ↦ σ.1 t s a
    nonneg := fun t s a ↦ (σ.2 t).isStochasticMatrix.nonneg s a
    zero_of_notMem := fun t s a ha ↦ (σ.2 t).eq_zero_of_notMem ha
    sum_eq_one := fun t s ↦ by
      classical
      rw [Finset.sum_subset (Finset.subset_univ (M.adm s))
        fun a _ ha ↦ (σ.2 t).eq_zero_of_notMem ha]
      exact (σ.2 t).isStochasticMatrix.row_sum s }
  left_inv u := by
    ext t s a
    rfl
  right_inv σ := by
    ext t s a
    rfl

@[simp, grind =]
lemma equivSubtype_coe {M : FiniteAdmMDP S A} (u : MarkovPolicy M) (t : ℕ) :
    ((equivSubtype M u).1 t : Matrix S A ℝ) = u.toMatrix t := by
  rfl

lemma toHistoryPolicy_toMdpHistoryPolicy_actDist {M : FiniteAdmMDP S A} (u : MarkovPolicy M)
    (t : ℕ) (h : MdpHistory S A t) (a : A) :
    u.toHistoryPolicy.toMdpHistoryPolicy.actDist t h a = u.act t h.last a := by
  rfl

end MarkovPolicy

/-- Stationary randomized policy `d ∈ D`, prescribing a time-independent distribution `d.act s`
supported on `M.adm s`. -/
@[ext]
structure StationaryPolicy (M : FiniteAdmMDP S A) where
  /-- Stationary action probabilities `d(a | s)`. -/
  act : S → A → ℝ
  /-- Nonnegativity of action probabilities. -/
  nonneg : ∀ s a, 0 ≤ act s a
  /-- Zero mass outside `M.adm s`. -/
  zero_of_notMem : ∀ s a, a ∉ M.adm s → act s a = 0
  /-- Total probability mass over `M.adm s` equals `1`. -/
  sum_eq_one : ∀ s, ∑ a ∈ M.adm s, act s a = 1

namespace StationaryPolicy

/-- Canonical embedding `D ↪ U^{MR}`. -/
def toMarkovPolicy {M : FiniteAdmMDP S A} (d : StationaryPolicy M) : MarkovPolicy M where
  act _ s a := d.act s a
  nonneg _ s a := d.nonneg s a
  zero_of_notMem _ s a ha := d.zero_of_notMem s a ha
  sum_eq_one _ s := d.sum_eq_one s

/-- Canonical embedding `D ↪ U`. -/
def toHistoryPolicy {M : FiniteAdmMDP S A} (d : StationaryPolicy M) : HistoryPolicy M :=
  d.toMarkovPolicy.toHistoryPolicy

@[simp, grind =]
lemma toMarkovPolicy_toHistoryPolicy {M : FiniteAdmMDP S A} (d : StationaryPolicy M) :
    d.toMarkovPolicy.toHistoryPolicy = d.toHistoryPolicy := by
  rfl

@[simp, grind =]
lemma toMarkovPolicy_act {M : FiniteAdmMDP S A} (d : StationaryPolicy M) (t : ℕ) (s : S) (a : A) :
    d.toMarkovPolicy.act t s a = d.act s a := by
  rfl

@[simp, grind =]
lemma toHistoryPolicy_act {M : FiniteAdmMDP S A} (d : StationaryPolicy M)
    (t : ℕ) (hist : Fin t → S × A) (s : S) (a : A) :
    d.toHistoryPolicy.act t hist s a = d.act s a := by
  rw [toHistoryPolicy, MarkovPolicy.toHistoryPolicy_act, toMarkovPolicy_act]

lemma toMarkovPolicy_injective {M : FiniteAdmMDP S A} :
    Function.Injective (toMarkovPolicy (M := M)) := by
  intro d₁ d₂ h
  ext s a
  have h' := congr_fun (congr_fun (congr_fun (congrArg MarkovPolicy.act h) 0) s) a
  simpa using h'

/-- Row-stochastic policy matrix `π : Matrix S A ℝ`. -/
def toMatrix {M : FiniteAdmMDP S A} (d : StationaryPolicy M) : Matrix S A ℝ :=
  Matrix.of d.act

@[simp, grind =]
lemma toMatrix_apply {M : FiniteAdmMDP S A} (d : StationaryPolicy M) (s : S) (a : A) :
    d.toMatrix s a = d.act s a := by
  rfl

lemma toMarkovPolicy_toMatrix {M : FiniteAdmMDP S A} (d : StationaryPolicy M) (t : ℕ) :
    d.toMarkovPolicy.toMatrix t = d.toMatrix := by
  ext s a
  simp

lemma sum_univ_eq_one {M : FiniteAdmMDP S A} (d : StationaryPolicy M) (s : S) :
    ∑ a : A, d.act s a = 1 := by
  simpa using d.toMarkovPolicy.sum_univ_eq_one 0 s

lemma isStochasticMatrix_toMatrix {M : FiniteAdmMDP S A} (d : StationaryPolicy M) :
    IsStochasticMatrix d.toMatrix := by
  rw [← d.toMarkovPolicy_toMatrix 0]
  exact d.toMarkovPolicy.isMarkovStrategy_toMatrix 0

/-- `d.toMatrix` is a feasible stochastic policy for `M.adm`. -/
lemma isFeasibleStochasticPolicy_toMatrix {M : FiniteAdmMDP S A} (d : StationaryPolicy M) :
    IsFeasibleStochasticPolicy M.adm d.toMatrix :=
  (isFeasibleStochasticPolicy_iff M.adm d.toMatrix).mpr
    ⟨d.isStochasticMatrix_toMatrix, fun s a ha ↦ d.zero_of_notMem s a ha⟩

/-- Canonical equivalence between `StationaryPolicy M` and feasible stochastic policy matrices
`{π : Matrix S A ℝ // IsFeasibleStochasticPolicy M.adm π}`. -/
def equivSubtype (M : FiniteAdmMDP S A) :
    StationaryPolicy M ≃ {π : Matrix S A ℝ // IsFeasibleStochasticPolicy M.adm π} where
  toFun d := ⟨d.toMatrix, d.isFeasibleStochasticPolicy_toMatrix⟩
  invFun π := {
    act := fun s a ↦ π.1 s a
    nonneg := fun s a ↦ π.2.isStochasticMatrix.nonneg s a
    zero_of_notMem := fun s a ha ↦ π.2.eq_zero_of_notMem ha
    sum_eq_one := fun s ↦ by
      classical
      rw [Finset.sum_subset (Finset.subset_univ (M.adm s))
        fun a _ ha ↦ π.2.eq_zero_of_notMem ha]
      exact π.2.isStochasticMatrix.row_sum s }
  left_inv d := by
    ext s a
    rfl
  right_inv π := by
    ext s a
    rfl

@[simp, grind =]
lemma equivSubtype_coe {M : FiniteAdmMDP S A} (d : StationaryPolicy M) :
    (equivSubtype M d : Matrix S A ℝ) = d.toMatrix := by
  rfl

lemma toHistoryPolicy_toMdpHistoryPolicy {M : FiniteAdmMDP S A} (d : StationaryPolicy M) :
    d.toHistoryPolicy.toMdpHistoryPolicy =
      MdpHistoryPolicy.ofStochastic d.toMatrix d.isStochasticMatrix_toMatrix :=
  HistoryPolicy.toMdpHistoryPolicy_eq_ofStochastic d.toHistoryPolicy d.toMatrix
    d.isStochasticMatrix_toMatrix fun _ _ _ _ ↦ rfl

/-- Induced one-step state transition matrix `P^d(s, s') = ∑_{a ∈ A(s)} P(s'|s,a) d(a|s)`. -/
noncomputable def transitionMatrix {M : FiniteAdmMDP S A} (d : StationaryPolicy M) :
    Matrix S S ℝ :=
  mdpPolicyTransitionMatrix M.P d.toMatrix

lemma transitionMatrix_def {M : FiniteAdmMDP S A} (d : StationaryPolicy M) :
    d.transitionMatrix = mdpPolicyTransitionMatrix M.P d.toMatrix := by
  rfl

lemma transitionMatrix_eq_extKernel {M : FiniteAdmMDP S A} (d : StationaryPolicy M) :
    d.transitionMatrix = mdpPolicyTransitionMatrix M.extKernel d.toMatrix :=
  (mdpPolicyTransitionMatrix_feasibleKernel_eq M.adm M.adm_nonempty M.P
    d.isFeasibleStochasticPolicy_toMatrix).symm

lemma isStochasticMatrix_transitionMatrix {M : FiniteAdmMDP S A} (d : StationaryPolicy M) :
    IsStochasticMatrix d.transitionMatrix := by
  rw [d.transitionMatrix_eq_extKernel]
  exact isStochasticMatrix_mdpPolicyTransitionMatrix M.isMDPTransitionKernel_extKernel
    d.isStochasticMatrix_toMatrix

end StationaryPolicy

/-- Stationary deterministic policy selecting one admissible action `act s ∈ M.adm s` per state.
-/
@[ext]
structure DeterministicPolicy (M : FiniteAdmMDP S A) where
  /-- Chosen action at each state. -/
  act : S → A
  /-- Admissibility at every state. -/
  mem_adm : ∀ s : S, act s ∈ M.adm s

namespace DeterministicPolicy

/-- `d.act` is a feasible deterministic decision rule for `M.adm`. -/
lemma isFeasibleRule_act {M : FiniteAdmMDP S A} (d : DeterministicPolicy M) :
    IsFeasibleRule M.adm d.act :=
  (isFeasibleRule_iff M.adm d.act).mpr d.mem_adm

/-- Canonical equivalence between `DeterministicPolicy M` and feasible deterministic decision
rules `{d : S → A // IsFeasibleRule M.adm d}`. -/
def equivSubtype (M : FiniteAdmMDP S A) :
    DeterministicPolicy M ≃ {d : S → A // IsFeasibleRule M.adm d} where
  toFun d := ⟨d.act, d.isFeasibleRule_act⟩
  invFun d := ⟨d.1, fun s ↦ (isFeasibleRule_iff M.adm d.1).mp d.2 s⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma equivSubtype_coe {M : FiniteAdmMDP S A} (d : DeterministicPolicy M) :
    (equivSubtype M d : S → A) = d.act := by
  rfl

/-- Canonical embedding of deterministic policies into `StationaryPolicy M`. -/
noncomputable def toStationary {M : FiniteAdmMDP S A} (d : DeterministicPolicy M) :
    StationaryPolicy M where
  act s a := by classical exact if d.act s = a then 1 else 0
  nonneg s a := by classical split_ifs <;> norm_num
  zero_of_notMem s a ha := by
    classical
    split_ifs with h
    · exact absurd (h ▸ d.mem_adm s) ha
    · rfl
  sum_eq_one s := by
    classical
    rw [Finset.sum_eq_single (d.act s)]
    · simp
    · intro a _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd (d.mem_adm s) hnot

@[simp, grind =]
lemma toStationary_act {M : FiniteAdmMDP S A} [DecidableEq A] (d : DeterministicPolicy M)
    (s : S) (a : A) : d.toStationary.act s a = if d.act s = a then 1 else 0 := by
  by_cases h : d.act s = a <;> simp [toStationary, h]

lemma toStationary_toMatrix {M : FiniteAdmMDP S A} (d : DeterministicPolicy M) :
    d.toStationary.toMatrix = deterministicPolicyMatrix d.act := by
  ext s a
  classical
  simp [StationaryPolicy.toMatrix_apply, toStationary_act,
    deterministicPolicyMatrix_apply]

lemma toHistoryPolicy_toMdpHistoryPolicy {M : FiniteAdmMDP S A} (d : DeterministicPolicy M) :
    d.toStationary.toHistoryPolicy.toMdpHistoryPolicy = MdpHistoryPolicy.ofRule d.act := by
  ext t h a
  simp [StationaryPolicy.toHistoryPolicy_toMdpHistoryPolicy, MdpHistoryPolicy.ofRule_def,
    d.toStationary_toMatrix]

lemma toStationary_injective {M : FiniteAdmMDP S A} :
    Function.Injective (toStationary (M := M)) := by
  intro d₁ d₂ h
  ext s
  classical
  have h1 := congr_fun (congr_fun (congrArg StationaryPolicy.act h) s) (d₁.act s)
  simp only [toStationary_act, ↓reduceIte] at h1
  split_ifs at h1 with h2
  · exact h2.symm
  · norm_num at h1

/-- Equivalence between `DeterministicPolicy M` and dependent functions
`Π s, {a // a ∈ M.adm s}`. -/
def equivPiAdm (M : FiniteAdmMDP S A) :
    DeterministicPolicy M ≃ ∀ s : S, {a : A // a ∈ M.adm s} where
  toFun d s := ⟨d.act s, d.mem_adm s⟩
  invFun f := ⟨fun s ↦ (f s).1, fun s ↦ (f s).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma equivPiAdm_def (M : FiniteAdmMDP S A) (d : DeterministicPolicy M) (s : S) :
    (equivPiAdm M d s).1 = d.act s := by
  rfl

lemma finite_deterministicPolicy (M : FiniteAdmMDP S A) :
    Finite (DeterministicPolicy M) :=
  Finite.of_equiv _ (equivPiAdm M).symm

end DeterministicPolicy

end Papers.arxiv_2312_01586
