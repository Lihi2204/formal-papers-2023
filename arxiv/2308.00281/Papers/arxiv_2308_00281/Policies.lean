module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilin Zhang, Wang Chi Cheung, "Online
   Stochastic Allocation of Reusable Resources", arXiv:2308.00281,
   https://arxiv.org/abs/2308.00281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00281.Concentration
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Analysis.MeanInequalities

/-!
# Step Independence, Offline Static Benchmark `S`, and Causal Algorithm 1 Penalty Weights

Formalizes the full step-level independence structure of Section 2 with
separate payoff `(W, A)` and duration `D` atomic components, the auxiliary offline static
randomized policy `S` (`\label{sec:alg}`, line 322), and the causal primal-dual penalty weights
`\phi^{(r)}_{i,s,t_0}` and `\psi^{(r)}_{i,s}` of Algorithm 1 (`\label{alg:one}`, lines 240–315)
of Zhang and Cheung (`arXiv:2308.00281`).

## Main declarations

- `AtomKind`, `AtomVal`, `atomBlock`, `ProcessIndependence`: step-by-step mutual independence
  of arrivals, external randomization coins, payoffs `(W(t), A(t))`, and usage durations `D(t)`.
- `histBlockSet`, `noDurHistBlockSet`, `pastCoinBlockSet`, `outcomeBlockSet`: block-sigma sets
  and inclusion lemmas bridging `causalObsSigma` and `blockSigma`.
- `nonAnticipatoryPolicyOfMeasurableHist`, `nonAnticipatoryPolicyOfNoDurHist`: causal
  measurability criteria constructing a valid `NonAnticipatoryPolicy`.
- `staticDist`, `staticAction`, `prob_staticAction_eq`, `staticActionAt`, `staticPolicy`:
  auxiliary offline static policy `S` selecting action `k \neq k_{\mathrm{null}}` with
  probability `x^*_{jk} / (1 + \epsilon)` during the active window `s + \bar{d}(\delta) < t^{(r)}`
  of each stage `r`.
- `epsZ`, `epsZEff`, `stageY`, `stageZ`, `mgfFactor`, `phiWeight`, `psiWeight`, `actionScore`,
  `chooseMinAction`: realized stage consumptions/rewards, conditional-MGF carryover weights,
  and greedy action selection in Algorithm 1.

## Source correspondence

- `ieee_revision.tex`:
  - Section 2 (`\label{sec:model}`, lines 117, 134–156): `ProcessIndependence`,
    `nonAnticipatoryPolicyOfMeasurableHist`.
  - Algorithm 1 (`\label{alg:one}`, lines 240–315): `epsZ`, `stageY`, `stageZ`, `mgfFactor`,
    `phiWeight`, `psiWeight`, `actionScore`, `chooseMinAction`.
  - Section 3 (`\label{sec:alg}`, lines 322–342): `staticDist`, `staticPolicy`.

## Formalization Notes

- Algorithm 1 Line 307 (`\label{alg:one}`, line 307) updates `Y^{(r)}_{ist}` and `Z^{(r)}_{is}`
  using deterministic means `a_{ijk} \Pr(D_i \ge t - s + 1)` and `w_{ijk}`, whereas line 240
  and the potential analysis (`\label{olem:3.5}`, lines 798–832) rely on stochastic realized
  outcomes. However, realized `Y^{(r)}_{i\tau t_0}` for future `t_0 > s` depends on unobserved
  durations `D_i(\tau)` before return (`\label{sec:model}`, line 117). `phiWeight` and
  `actionScore` support causal conditional-MGF product weights `mgfFactor` (conditioning out
  unreturned durations at `s`).
- `oeq:unionZ` (line 817) omits `1 / (1 + \epsilon)` in the reward threshold
  `(1 - \epsilon^{(r)}_z) t^{(r)} \lambda^{(r)} / (1 + \epsilon)` required by Lemma A.2;
  `psiWeight` includes the `1 / (1 + \epsilon)` factor.
-/

public section

namespace Papers.arxiv_2308_00281

open MeasureTheory ProbabilityTheory TauCeti.Probability

section OnlinePolicies

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

/-- Index tags for the four independent components at each time step `t`: customer arrival `j(t)`,
external randomization coin `U(t)`, realized payoffs `(W(t), A(t))`, and realized usage
durations `D(t)`. -/
inductive AtomKind
  | arrival
  | coin
  | payoff
  | duration
  deriving DecidableEq

/-- Value type of each atomic random component at time `t`. -/
inductive AtomVal (Ir Ic J K : Type*)
  | arrival (j : J)
  | coin (u : ℝ)
  | payoff (w : Ir → J → K → ℝ) (a : Ic → J → K → ℝ)
  | duration (d : Ic → ℕ)

/-- Equivalence between `AtomVal` and a nested sum type for inducing its canonical Borel
`MeasurableSpace`. -/
def atomValToSum {Ir Ic J K : Type*} :
    AtomVal Ir Ic J K ≃
      J ⊕ ℝ ⊕ ((Ir → J → K → ℝ) × (Ic → J → K → ℝ)) ⊕ (Ic → ℕ) where
  toFun
    | .arrival j => Sum.inl j
    | .coin u => Sum.inr (Sum.inl u)
    | .payoff w a => Sum.inr (Sum.inr (Sum.inl (w, a)))
    | .duration d => Sum.inr (Sum.inr (Sum.inr d))
  invFun
    | Sum.inl j => .arrival j
    | Sum.inr (Sum.inl u) => .coin u
    | Sum.inr (Sum.inr (Sum.inl (w, a))) => .payoff w a
    | Sum.inr (Sum.inr (Sum.inr d)) => .duration d
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | ⟨_, _⟩ | _ <;> rfl

/-- Canonical measurable space structure on `AtomVal` induced by `atomValToSum`. -/
scoped instance instMeasurableSpaceAtomVal (Ir Ic J K : Type*) [MeasurableSpace J] :
    MeasurableSpace (AtomVal Ir Ic J K) :=
  MeasurableSpace.comap atomValToSum inferInstance

lemma measurable_atomVal_arrival {Ir Ic J K : Type*} [MeasurableSpace J] :
    Measurable (AtomVal.arrival : J → AtomVal Ir Ic J K) :=
  Measurable.of_comap_le (by
    dsimp only [instMeasurableSpaceAtomVal]
    rw [MeasurableSpace.comap_comp]
    exact measurable_inl.comap_le)

lemma measurable_atomVal_coin {Ir Ic J K : Type*} [MeasurableSpace J] :
    Measurable (AtomVal.coin : ℝ → AtomVal Ir Ic J K) :=
  Measurable.of_comap_le (by
    dsimp only [instMeasurableSpaceAtomVal]
    rw [MeasurableSpace.comap_comp]
    exact (measurable_inr.comp measurable_inl).comap_le)

lemma measurable_atomVal_payoff {Ir Ic J K : Type*} [MeasurableSpace J]
    {α : Type*} [MeasurableSpace α]
    {w : α → Ir → J → K → ℝ} {a : α → Ic → J → K → ℝ}
    (hw : Measurable w) (ha : Measurable a) :
    Measurable (fun x ↦ AtomVal.payoff (w x) (a x)) :=
  Measurable.of_comap_le (by
    dsimp only [instMeasurableSpaceAtomVal]
    rw [MeasurableSpace.comap_comp]
    exact (measurable_inr.comp (measurable_inr.comp
      (measurable_inl.comp (hw.prodMk ha)))).comap_le)

lemma measurable_atomVal_duration {Ir Ic J K : Type*} [MeasurableSpace J]
    {α : Type*} [MeasurableSpace α] {d : α → Ic → ℕ} (hd : Measurable d) :
    Measurable (fun x ↦ AtomVal.duration (d x) : α → AtomVal Ir Ic J K) :=
  Measurable.of_comap_le (by
    dsimp only [instMeasurableSpaceAtomVal]
    rw [MeasurableSpace.comap_comp]
    exact (measurable_inr.comp (measurable_inr.comp (measurable_inr.comp hd))).comap_le)

/-- Extract the customer arrival type from an `AtomVal`, defaulting to `jNull`. -/
def atomValArrival {Ir Ic J K : Type*} (jNull : J) : AtomVal Ir Ic J K → J
  | .arrival j => j
  | _ => jNull

/-- Extract the uniform randomization coin from an `AtomVal`, defaulting to `0`. -/
def atomValCoin {Ir Ic J K : Type*} : AtomVal Ir Ic J K → ℝ
  | .coin u => u
  | _ => 0

/-- Extract the realized reward outcome from an `AtomVal`, defaulting to `0`. -/
def atomValReward {Ir Ic J K : Type*} : AtomVal Ir Ic J K → Ir → J → K → ℝ
  | .payoff w _ => w
  | _ => 0

/-- Extract the realized resource consumption outcome from an `AtomVal`, defaulting to `0`. -/
def atomValUsage {Ir Ic J K : Type*} : AtomVal Ir Ic J K → Ic → J → K → ℝ
  | .payoff _ a => a
  | _ => 0

/-- Extract the realized usage duration outcome from an `AtomVal`, defaulting to `0`. -/
def atomValDuration {Ir Ic J K : Type*} : AtomVal Ir Ic J K → Ic → ℕ
  | .duration d => d
  | _ => 0

lemma measurable_atomValArrival {Ir Ic J K : Type*} [MeasurableSpace J] (jNull : J) :
    Measurable (atomValArrival jNull : AtomVal Ir Ic J K → J) := by
  have heq : (atomValArrival jNull : AtomVal Ir Ic J K → J) =
      (Sum.elim id (fun _ ↦ jNull)) ∘ atomValToSum := by
    ext x; cases x <;> rfl
  rw [heq]
  exact (Measurable.sumElim measurable_id measurable_const).comp
    (Measurable.of_comap_le (le_rfl : instMeasurableSpaceAtomVal Ir Ic J K ≤ _))

lemma measurable_atomValCoin {Ir Ic J K : Type*} [MeasurableSpace J] :
    Measurable (atomValCoin : AtomVal Ir Ic J K → ℝ) := by
  have heq : (atomValCoin : AtomVal Ir Ic J K → ℝ) =
      (Sum.elim (fun _ ↦ 0) (Sum.elim id (fun _ ↦ 0))) ∘ atomValToSum := by
    ext x; cases x <;> rfl
  rw [heq]
  exact (Measurable.sumElim measurable_const
    (Measurable.sumElim measurable_id measurable_const)).comp
    (Measurable.of_comap_le (le_rfl : instMeasurableSpaceAtomVal Ir Ic J K ≤ _))

lemma measurable_atomValReward {Ir Ic J K : Type*} [MeasurableSpace J] :
    Measurable (atomValReward : AtomVal Ir Ic J K → Ir → J → K → ℝ) := by
  have heq : (atomValReward : AtomVal Ir Ic J K → Ir → J → K → ℝ) =
      (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (Sum.elim Prod.fst (fun _ ↦ 0)))) ∘
        atomValToSum := by
    ext x; cases x <;> rfl
  rw [heq]
  exact (Measurable.sumElim measurable_const
    (Measurable.sumElim measurable_const
      (Measurable.sumElim measurable_fst measurable_const))).comp
    (Measurable.of_comap_le (le_rfl : instMeasurableSpaceAtomVal Ir Ic J K ≤ _))

lemma measurable_atomValUsage {Ir Ic J K : Type*} [MeasurableSpace J] :
    Measurable (atomValUsage : AtomVal Ir Ic J K → Ic → J → K → ℝ) := by
  have heq : (atomValUsage : AtomVal Ir Ic J K → Ic → J → K → ℝ) =
      (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (Sum.elim Prod.snd (fun _ ↦ 0)))) ∘
        atomValToSum := by
    ext x; cases x <;> rfl
  rw [heq]
  exact (Measurable.sumElim measurable_const
    (Measurable.sumElim measurable_const
      (Measurable.sumElim measurable_snd measurable_const))).comp
    (Measurable.of_comap_le (le_rfl : instMeasurableSpaceAtomVal Ir Ic J K ≤ _))

lemma measurable_atomValDuration {Ir Ic J K : Type*} [MeasurableSpace J] :
    Measurable (atomValDuration : AtomVal Ir Ic J K → Ic → ℕ) := by
  have heq : (atomValDuration : AtomVal Ir Ic J K → Ic → ℕ) =
      (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) id))) ∘
        atomValToSum := by
    ext x; cases x <;> rfl
  rw [heq]
  exact (Measurable.sumElim measurable_const
    (Measurable.sumElim measurable_const
      (Measurable.sumElim measurable_const measurable_id))).comp
    (Measurable.of_comap_le (le_rfl : instMeasurableSpaceAtomVal Ir Ic J K ≤ _))

/-- Atomic random variable family indexed by `(t, kind) : Fin M.T × AtomKind`. -/
def atomBlock {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    (idx : Fin M.T × AtomKind) (ω : Ω) : AtomVal Ir Ic J K :=
  match idx with
  | (t, .arrival) => .arrival (inst.arrival t ω)
  | (t, .coin) => .coin (coin t ω)
  | (t, .payoff) =>
      .payoff (fun i j k ↦ inst.reward t i j k ω) (fun i j k ↦ inst.usage t i j k ω)
  | (t, .duration) => .duration (fun i ↦ inst.duration t i ω)

theorem atomBlock_arrival {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    (t : Fin M.T) (ω : Ω) :
    atomBlock inst coin (t, .arrival) ω = .arrival (inst.arrival t ω) := by rfl

theorem atomBlock_coin {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    (t : Fin M.T) (ω : Ω) :
    atomBlock inst coin (t, .coin) ω = .coin (coin t ω) := by rfl

theorem atomBlock_payoff {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    (t : Fin M.T) (ω : Ω) :
    atomBlock inst coin (t, .payoff) ω =
      .payoff (fun i j k ↦ inst.reward t i j k ω) (fun i j k ↦ inst.usage t i j k ω) := by
  rfl

theorem atomBlock_duration {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    (t : Fin M.T) (ω : Ω) :
    atomBlock inst coin (t, .duration) ω = .duration (fun i ↦ inst.duration t i ω) := by rfl

lemma measurable_atomBlock {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) {coin : Fin M.T → Ω → ℝ}
    (hcoin : ∀ t, Measurable (coin t)) (idx : Fin M.T × AtomKind) :
    Measurable (atomBlock inst coin idx) := by
  rcases idx with ⟨t, kind⟩
  cases kind with
  | arrival => exact measurable_atomVal_arrival.comp (inst.arrival_meas t)
  | coin => exact measurable_atomVal_coin.comp (hcoin t)
  | payoff =>
      exact measurable_atomVal_payoff
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
          measurable_pi_iff.mpr fun k ↦ inst.reward_meas t i j k)
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
          measurable_pi_iff.mpr fun k ↦ inst.usage_meas t i j k)
  | duration =>
      exact measurable_atomVal_duration (measurable_pi_iff.mpr fun i ↦ inst.duration_meas t i)

/-- Full step-by-step independence across time steps `t : Fin M.T` of customer arrivals,
payoff realizations, usage durations, and external uniform randomization coins. -/
structure ProcessIndependence {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) where
  /-- Independent uniform `[0, 1]` randomization variables for randomized policies. -/
  coin : Fin M.T → Ω → ℝ
  coin_meas : ∀ t, Measurable (coin t)
  coin_bounds : ∀ t ω, 0 ≤ coin t ω ∧ coin t ω ≤ 1
  coin_law : ∀ t u, u ∈ Set.Icc (0 : ℝ) 1 → P.real {ω | coin t ω ≤ u} = u
  atom_indep : iIndepFun (atomBlock inst coin) P

/-- Information set containing all atoms strictly before `t` plus arrival and coin at `t`. -/
def histBlockSet (T : ℕ) (t : Fin T) : Set (Fin T × AtomKind) :=
  {idx | idx.1 < t ∨ (idx.1 = t ∧ (idx.2 = .arrival ∨ idx.2 = .coin))}

/-- Information set strictly before time `t`. -/
def strictPastBlockSet (T : ℕ) (t : Fin T) : Set (Fin T × AtomKind) :=
  {idx | idx.1 < t}

/-- Information set at time `t` itself. -/
def stepBlockSet (T : ℕ) (t : Fin T) : Set (Fin T × AtomKind) :=
  {idx | idx.1 = t}

/-- Realized payoff and duration atoms at time `t`. -/
def outcomeBlockSet (T : ℕ) (t : Fin T) : Set (Fin T × AtomKind) :=
  {(t, .payoff), (t, .duration)}

/-- External randomization coin atoms across the whole horizon. -/
def coinBlockSet (_T : ℕ) : Set (Fin _T × AtomKind) :=
  {idx | idx.2 = .coin}

/-- External randomization coin atoms up to and including time `t`. -/
def pastCoinBlockSet (T : ℕ) (t : Fin T) : Set (Fin T × AtomKind) :=
  {idx | idx.1 ≤ t ∧ idx.2 = .coin}

/-- All stochastic instance atoms (arrivals, payoffs, durations), excluding external coins. -/
def nonCoinBlockSet (_T : ℕ) : Set (Fin _T × AtomKind) :=
  {idx | idx.2 ≠ .coin}

/-- Duration-free history atoms up to time `t`: arrivals and coins up to `t` and payoffs
strictly before `t`. -/
def noDurHistBlockSet (T : ℕ) (t : Fin T) : Set (Fin T × AtomKind) :=
  {idx | (idx.1 < t ∧ idx.2 ≠ .duration) ∨ (idx.1 = t ∧ (idx.2 = .arrival ∨ idx.2 = .coin))}

/-- Duration-free atoms strictly before time `t`. -/
def noDurStrictPastBlockSet (T : ℕ) (t : Fin T) : Set (Fin T × AtomKind) :=
  {idx | idx.1 < t ∧ idx.2 ≠ .duration}

/-- All non-duration atoms across the horizon. -/
def nonDurBlockSet (_T : ℕ) : Set (Fin _T × AtomKind) :=
  {idx | idx.2 ≠ .duration}

@[simp]
theorem mem_histBlockSet (T : ℕ) (t : Fin T) (idx : Fin T × AtomKind) :
    idx ∈ histBlockSet T t ↔
      idx.1 < t ∨ (idx.1 = t ∧ (idx.2 = .arrival ∨ idx.2 = .coin)) := by exact Iff.rfl

@[simp]
theorem mem_strictPastBlockSet (T : ℕ) (t : Fin T) (idx : Fin T × AtomKind) :
    idx ∈ strictPastBlockSet T t ↔ idx.1 < t := by exact Iff.rfl

@[simp]
theorem mem_outcomeBlockSet (T : ℕ) (t : Fin T) (idx : Fin T × AtomKind) :
    idx ∈ outcomeBlockSet T t ↔ idx = (t, .payoff) ∨ idx = (t, .duration) := by exact Iff.rfl

@[simp]
theorem mem_coinBlockSet (T : ℕ) (idx : Fin T × AtomKind) :
    idx ∈ coinBlockSet T ↔ idx.2 = .coin := by exact Iff.rfl

@[simp]
theorem mem_pastCoinBlockSet (T : ℕ) (t : Fin T) (idx : Fin T × AtomKind) :
    idx ∈ pastCoinBlockSet T t ↔ idx.1 ≤ t ∧ idx.2 = .coin := by exact Iff.rfl

@[simp]
theorem mem_nonCoinBlockSet (T : ℕ) (idx : Fin T × AtomKind) :
    idx ∈ nonCoinBlockSet T ↔ idx.2 ≠ .coin := by exact Iff.rfl

@[simp]
theorem mem_noDurHistBlockSet (T : ℕ) (t : Fin T) (idx : Fin T × AtomKind) :
    idx ∈ noDurHistBlockSet T t ↔
      (idx.1 < t ∧ idx.2 ≠ .duration) ∨ (idx.1 = t ∧ (idx.2 = .arrival ∨ idx.2 = .coin)) := by
  exact Iff.rfl

@[simp]
theorem mem_noDurStrictPastBlockSet (T : ℕ) (t : Fin T) (idx : Fin T × AtomKind) :
    idx ∈ noDurStrictPastBlockSet T t ↔ idx.1 < t ∧ idx.2 ≠ .duration := by exact Iff.rfl

@[simp]
theorem mem_nonDurBlockSet (T : ℕ) (idx : Fin T × AtomKind) :
    idx ∈ nonDurBlockSet T ↔ idx.2 ≠ .duration := by exact Iff.rfl

lemma strictPastBlockSet_subset_histBlockSet (T : ℕ) (t : Fin T) :
    strictPastBlockSet T t ⊆ histBlockSet T t := fun _ h ↦ Or.inl h

lemma noDurStrictPastBlockSet_subset_noDurHistBlockSet (T : ℕ) (t : Fin T) :
    noDurStrictPastBlockSet T t ⊆ noDurHistBlockSet T t := fun _ h ↦ Or.inl h

lemma noDurHistBlockSet_subset_histBlockSet (T : ℕ) (t : Fin T) :
    noDurHistBlockSet T t ⊆ histBlockSet T t := by
  intro idx h
  rcases h with ⟨h1, _⟩ | h2
  · exact Or.inl h1
  · exact Or.inr h2

lemma noDurHistBlockSet_subset_nonDurBlockSet (T : ℕ) (t : Fin T) :
    noDurHistBlockSet T t ⊆ nonDurBlockSet T := by
  intro idx h
  rw [mem_nonDurBlockSet]
  rcases h with ⟨_, hnd⟩ | ⟨_, hkind⟩
  · exact hnd
  · rcases hkind with h1 | h1 <;> simp [h1]

lemma noDurStrictPastBlockSet_subset_strictPastBlockSet (T : ℕ) (t : Fin T) :
    noDurStrictPastBlockSet T t ⊆ strictPastBlockSet T t := fun _ h ↦ h.1

lemma pastCoinBlockSet_subset_coinBlockSet (T : ℕ) (t : Fin T) :
    pastCoinBlockSet T t ⊆ coinBlockSet T := fun _ h ↦ h.2

lemma pastCoinBlockSet_subset_histBlockSet (T : ℕ) (t : Fin T) :
    pastCoinBlockSet T t ⊆ histBlockSet T t := by
  intro idx h
  rw [mem_pastCoinBlockSet] at h
  rw [mem_histBlockSet]
  rcases lt_or_eq_of_le h.1 with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Or.inr h.2⟩

lemma pastCoinBlockSet_subset_noDurHistBlockSet (T : ℕ) (t : Fin T) :
    pastCoinBlockSet T t ⊆ noDurHistBlockSet T t := by
  intro idx h
  rw [mem_pastCoinBlockSet] at h
  rw [mem_noDurHistBlockSet]
  rcases lt_or_eq_of_le h.1 with hlt | heq
  · exact Or.inl ⟨hlt, by simp [h.2]⟩
  · exact Or.inr ⟨heq, Or.inr h.2⟩

lemma histBlockSet_subset_strictPastBlockSet_of_lt {T : ℕ} {t₁ t₂ : Fin T} (hlt : t₁ < t₂) :
    histBlockSet T t₁ ⊆ strictPastBlockSet T t₂ := by
  intro idx h
  simp only [mem_histBlockSet, mem_strictPastBlockSet] at h ⊢
  rcases h with h1 | ⟨h1, _⟩ <;> omega

lemma noDurHistBlockSet_subset_noDurStrictPastBlockSet_of_lt {T : ℕ} {t₁ t₂ : Fin T}
    (hlt : t₁ < t₂) :
    noDurHistBlockSet T t₁ ⊆ noDurStrictPastBlockSet T t₂ := by
  intro idx h
  simp only [mem_noDurHistBlockSet, mem_noDurStrictPastBlockSet] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by omega, h2⟩
  · refine ⟨by omega, ?_⟩
    rcases h2 with h2 | h2 <;> simp [h2]

lemma disjoint_strictPastBlockSet_stepBlockSet (T : ℕ) (t : Fin T) :
    Disjoint (strictPastBlockSet T t) (stepBlockSet T t) := by
  rw [Set.disjoint_left]
  intro idx h1 h2
  simp only [mem_strictPastBlockSet, stepBlockSet, Set.mem_ofPred_eq] at h1 h2
  omega

lemma disjoint_outcomeBlockSet_histBlockSet (T : ℕ) (t : Fin T) :
    Disjoint (outcomeBlockSet T t) (histBlockSet T t) := by
  rw [Set.disjoint_left]
  intro idx h1 h2
  simp only [mem_outcomeBlockSet] at h1
  rcases h1 with rfl | rfl <;> simp at h2

lemma disjoint_payoff_histBlockSet (T : ℕ) (t : Fin T) :
    Disjoint ({(t, AtomKind.payoff)} : Set (Fin T × AtomKind)) (histBlockSet T t) := by
  rw [Set.disjoint_left]
  intro idx h1 h2
  simp only [Set.mem_singleton_iff] at h1
  subst h1
  simp at h2

lemma disjoint_payoff_noDurHistBlockSet (T : ℕ) (t : Fin T) :
    Disjoint ({(t, AtomKind.payoff)} : Set (Fin T × AtomKind)) (noDurHistBlockSet T t) :=
  (disjoint_payoff_histBlockSet T t).mono_right (noDurHistBlockSet_subset_histBlockSet T t)

lemma disjoint_coinBlockSet_nonCoinBlockSet (T : ℕ) :
    Disjoint (coinBlockSet T) (nonCoinBlockSet T) := by
  rw [Set.disjoint_left]
  intro idx h1 h2
  exact h2 h1

lemma disjoint_singleton_duration_nonDurBlockSet (T : ℕ) (t : Fin T) :
    Disjoint ({(t, AtomKind.duration)} : Set (Fin T × AtomKind)) (nonDurBlockSet T) := by
  rw [Set.disjoint_left]
  intro idx h1 h2
  simp only [Set.mem_singleton_iff] at h1
  subst h1
  simp at h2

lemma measurable_arrival_blockSigma {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    {S : Set (Fin M.T × AtomKind)} {t : Fin M.T} (hmem : (t, AtomKind.arrival) ∈ S) :
    Measurable[blockSigma (atomBlock inst coin) S] (inst.arrival t) :=
  (measurable_atomValArrival M.jNull).comp
    (measurable_blockSigma_of_mem (Z := atomBlock inst coin) hmem)

lemma measurable_coin_blockSigma {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    {S : Set (Fin M.T × AtomKind)} {t : Fin M.T} (hmem : (t, AtomKind.coin) ∈ S) :
    Measurable[blockSigma (atomBlock inst coin) S] (coin t) :=
  measurable_atomValCoin.comp (measurable_blockSigma_of_mem (Z := atomBlock inst coin) hmem)

lemma measurable_reward_blockSigma {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    {S : Set (Fin M.T × AtomKind)} {t : Fin M.T} (hmem : (t, AtomKind.payoff) ∈ S)
    (i : Ir) (j : J) (k : K) :
    Measurable[blockSigma (atomBlock inst coin) S] (inst.reward t i j k) :=
  (measurable_pi_apply k).comp ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
    (measurable_atomValReward.comp
      (measurable_blockSigma_of_mem (Z := atomBlock inst coin) hmem))))

lemma measurable_usage_blockSigma {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    {S : Set (Fin M.T × AtomKind)} {t : Fin M.T} (hmem : (t, AtomKind.payoff) ∈ S)
    (i : Ic) (j : J) (k : K) :
    Measurable[blockSigma (atomBlock inst coin) S] (inst.usage t i j k) :=
  (measurable_pi_apply k).comp ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
    (measurable_atomValUsage.comp
      (measurable_blockSigma_of_mem (Z := atomBlock inst coin) hmem))))

lemma measurable_duration_blockSigma {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    {S : Set (Fin M.T × AtomKind)} {t : Fin M.T} (hmem : (t, AtomKind.duration) ∈ S)
    (i : Ic) :
    Measurable[blockSigma (atomBlock inst coin) S] (inst.duration t i) :=
  (measurable_pi_apply i).comp (measurable_atomValDuration.comp
    (measurable_blockSigma_of_mem (Z := atomBlock inst coin) hmem))

lemma causalObsSigma_le_histBlockSigma {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    (t : Fin M.T) :
    causalObsSigma inst t ≤ blockSigma (atomBlock inst coin) (histBlockSet M.T t) := by
  rw [causalObsSigma_def]
  refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
  · refine iSup₂_le fun τ hτ ↦ ?_
    have hτ' : τ ≤ t := hτ
    have hmem : (τ, AtomKind.arrival) ∈ histBlockSet M.T t := by
      rw [mem_histBlockSet]
      rcases lt_or_eq_of_le hτ' with hlt | rfl
      · exact Or.inl hlt
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
    exact (measurable_arrival_blockSigma inst coin hmem).comap_le
  · refine iSup₂_le fun τ hτ ↦ iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun k ↦ ?_
    have hτ' : τ < t := hτ
    have hmem : (τ, AtomKind.payoff) ∈ histBlockSet M.T t := by
      rw [mem_histBlockSet]; exact Or.inl hτ'
    exact (measurable_reward_blockSigma inst coin hmem i j k).comap_le
  · refine iSup₂_le fun τ hτ ↦ iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun k ↦ ?_
    have hτ' : τ < t := hτ
    have hmem : (τ, AtomKind.payoff) ∈ histBlockSet M.T t := by
      rw [mem_histBlockSet]; exact Or.inl hτ'
    exact (measurable_usage_blockSigma inst coin hmem i j k).comap_le
  · refine iSup₂_le fun τ hτ ↦ iSup_le fun i ↦ ?_
    have hτ' : τ < t := hτ
    have hmem : (τ, AtomKind.duration) ∈ histBlockSet M.T t := by
      rw [mem_histBlockSet]; exact Or.inl hτ'
    have hmeas : Measurable[blockSigma (atomBlock inst coin) (histBlockSet M.T t)]
        (fun ω ↦ min (inst.duration τ i ω) (t.val - τ.val + 1)) :=
      (measurable_from_top : Measurable (fun d : ℕ ↦ min d (t.val - τ.val + 1))).comp
        (measurable_duration_blockSigma inst coin hmem i)
    exact hmeas.comap_le

lemma causal_sup_pastCoin_le_histBlockSigma {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    (t : Fin M.T) :
    causalObsSigma inst t ⊔
        blockSigma (atomBlock inst coin) (pastCoinBlockSet M.T t) ≤
      blockSigma (atomBlock inst coin) (histBlockSet M.T t) :=
  sup_le (causalObsSigma_le_histBlockSigma inst coin t)
    (blockSigma_mono (pastCoinBlockSet_subset_histBlockSet M.T t))

private lemma measurable_pi3 {Ω α β γ δ : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace δ] {f : Ω → α → β → γ → δ}
    (hf : ∀ a b c, @Measurable Ω δ m _ (fun ω ↦ f ω a b c)) :
    @Measurable Ω (α → β → γ → δ) m _ f := by
  let : MeasurableSpace Ω := m
  exact measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦
    measurable_pi_iff.mpr fun c ↦ hf a b c

lemma noDurHistBlockSigma_le_causalObs {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ)
    (t : Fin M.T) :
    blockSigma (atomBlock inst coin) (noDurHistBlockSet M.T t) ≤
      causalObsSigma inst t ⊔
        blockSigma (atomBlock inst coin) (pastCoinBlockSet M.T t) := by
  rw [blockSigma_le_iff]
  rintro ⟨τ, kind⟩ hmem
  rw [mem_noDurHistBlockSet] at hmem
  cases kind with
  | arrival =>
      have hτ_le : τ ≤ t := by
        rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1.le
        · exact h1.le
      have hsub : atomBlock inst coin (τ, AtomKind.arrival) = AtomVal.arrival ∘ inst.arrival τ := by
        ext ω; exact atomBlock_arrival inst coin τ ω
      rw [hsub]
      exact (measurable_atomVal_arrival.comp (measurable_arrival_causalObs inst hτ_le)).mono
        le_sup_left le_rfl
  | coin =>
      have hτ_le : τ ≤ t := by
        rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1.le
        · exact h1.le
      have hpc : (τ, AtomKind.coin) ∈ pastCoinBlockSet M.T t := ⟨hτ_le, rfl⟩
      exact (measurable_blockSigma_of_mem (Z := atomBlock inst coin) hpc).mono
        le_sup_right le_rfl
  | payoff =>
      have hτ_lt : τ < t := by
        rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · rcases h2 with h | h <;> simp at h
      have hsub : atomBlock inst coin (τ, AtomKind.payoff) =
          fun ω ↦ AtomVal.payoff (fun i j k ↦ inst.reward τ i j k ω)
            (fun i j k ↦ inst.usage τ i j k ω) := by
        ext ω; exact atomBlock_payoff inst coin τ ω
      rw [hsub]
      have hw := measurable_pi3 (causalObsSigma inst t)
        (fun i j k ↦ measurable_reward_causalObs inst hτ_lt i j k)
      have ha := measurable_pi3 (causalObsSigma inst t)
        (fun i j k ↦ measurable_usage_causalObs inst hτ_lt i j k)
      exact (@measurable_atomVal_payoff Ir Ic J K _ Ω (causalObsSigma inst t) _ _ hw ha).mono
        le_sup_left le_rfl
  | duration =>
      exfalso
      rcases hmem with ⟨_, hnd⟩ | ⟨_, h2⟩
      · exact hnd rfl
      · rcases h2 with h | h <;> simp at h

lemma instSigma_le_nonCoinBlockSigma {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (coin : Fin M.T → Ω → ℝ) :
    instSigma inst ≤ blockSigma (atomBlock inst coin) (nonCoinBlockSet M.T) := by
  rw [instSigma_def]
  refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
  · exact iSup_le fun t ↦ (measurable_arrival_blockSigma inst coin
      (by simp [nonCoinBlockSet] : (t, AtomKind.arrival) ∈ nonCoinBlockSet M.T)).comap_le
  · exact iSup_le fun t ↦ iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun k ↦
      (measurable_reward_blockSigma inst coin
        (by simp [nonCoinBlockSet] : (t, AtomKind.payoff) ∈ nonCoinBlockSet M.T)
        i j k).comap_le
  · exact iSup_le fun t ↦ iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun k ↦
      (measurable_usage_blockSigma inst coin
        (by simp [nonCoinBlockSet] : (t, AtomKind.payoff) ∈ nonCoinBlockSet M.T)
        i j k).comap_le
  · exact iSup_le fun t ↦ iSup_le fun i ↦
      (measurable_duration_blockSigma inst coin
        (by simp [nonCoinBlockSet] : (t, AtomKind.duration) ∈ nonCoinBlockSet M.T)
        i).comap_le

lemma indep_coinBlockSigma_instSigma {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst) :
    Indep (blockSigma (atomBlock inst pIndep.coin) (coinBlockSet M.T)) (instSigma inst) P := by
  have hind := indep_blockSigma_of_disjoint pIndep.atom_indep
    (fun idx ↦ measurable_atomBlock inst pIndep.coin_meas idx)
    (disjoint_coinBlockSet_nonCoinBlockSet M.T)
  exact indep_of_indep_of_le_right hind (instSigma_le_nonCoinBlockSigma inst pIndep.coin)

lemma indep_pastCoinBlockSigma_instSigma {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (t : Fin M.T) :
    Indep (blockSigma (atomBlock inst pIndep.coin) (pastCoinBlockSet M.T t))
      (instSigma inst) P :=
  indep_of_indep_of_le_left (indep_coinBlockSigma_instSigma inst pIndep)
    (blockSigma_mono (pastCoinBlockSet_subset_coinBlockSet M.T t))

/-- Any binary action indicator summing to `1` and measurable with respect to
`causalObsSigma inst t ⊔ blockSigma ... (pastCoinBlockSet M.T t)` is a valid causal
`NonAnticipatoryPolicy`. -/
def nonAnticipatoryPolicyOfMeasurableHist
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (X : Fin M.T → Ω → K → ℝ)
    (hX_causal : ∀ t k,
      Measurable[causalObsSigma inst t ⊔
          blockSigma (atomBlock inst pIndep.coin) (pastCoinBlockSet M.T t)]
        (fun ω ↦ X t ω k))
    (hX_binary : ∀ t ω k, X t ω k = 0 ∨ X t ω k = 1)
    (hX_sum_one : ∀ t ω, ∑ k : K, X t ω k = 1) :
    NonAnticipatoryPolicy inst where
  X := X
  randSigma t := blockSigma (atomBlock inst pIndep.coin) (pastCoinBlockSet M.T t)
  rand_le t := blockSigma_le _ fun idx _ ↦ measurable_atomBlock inst pIndep.coin_meas idx
  rand_indep t := indep_pastCoinBlockSigma_instSigma inst pIndep t
  X_causal := hX_causal
  X_meas t k := (hX_causal t k).mono
    (sup_le ((causalObsSigma_le_instSigma inst t).trans (instSigma_le inst))
      (blockSigma_le _ fun idx _ ↦ measurable_atomBlock inst pIndep.coin_meas idx)) le_rfl
  X_binary := hX_binary
  X_sum_one := hX_sum_one
  nonanticipatory_usage t i j k := by
    have hpay : (t, AtomKind.payoff) ∈ outcomeBlockSet M.T t := by simp
    have hdur : (t, AtomKind.duration) ∈ outcomeBlockSet M.T t := by simp
    have harr : (t, AtomKind.arrival) ∈ histBlockSet M.T t := by simp
    have hX_hist : Measurable[blockSigma (atomBlock inst pIndep.coin) (histBlockSet M.T t)]
        (fun ω ↦ X t ω k) :=
      (hX_causal t k).mono (causal_sup_pastCoin_le_histBlockSigma inst pIndep.coin t) le_rfl
    exact indepFun_of_measurable_blockSigma
      (pIndep.atom_indep.precomp Subtype.val_injective)
      (fun idx _ ↦ measurable_atomBlock inst pIndep.coin_meas idx)
      (disjoint_outcomeBlockSet_histBlockSet M.T t)
      ((measurable_duration_blockSigma inst pIndep.coin hdur i).prodMk
        (measurable_usage_blockSigma inst pIndep.coin hpay i j k))
      ((measurable_arrival_blockSigma inst pIndep.coin harr).prodMk hX_hist)
  nonanticipatory_reward t i j k := by
    have hpay : (t, AtomKind.payoff) ∈ ({(t, AtomKind.payoff)} : Set (Fin M.T × AtomKind)) :=
      Set.mem_singleton _
    have harr : (t, AtomKind.arrival) ∈ histBlockSet M.T t := by simp
    have hX_hist : Measurable[blockSigma (atomBlock inst pIndep.coin) (histBlockSet M.T t)]
        (fun ω ↦ X t ω k) :=
      (hX_causal t k).mono (causal_sup_pastCoin_le_histBlockSigma inst pIndep.coin t) le_rfl
    exact indepFun_of_measurable_blockSigma
      (pIndep.atom_indep.precomp Subtype.val_injective)
      (fun idx _ ↦ measurable_atomBlock inst pIndep.coin_meas idx)
      (disjoint_payoff_histBlockSet M.T t)
      (measurable_reward_blockSigma inst pIndep.coin hpay i j k)
      ((measurable_arrival_blockSigma inst pIndep.coin harr).prodMk hX_hist)

@[simp]
theorem nonAnticipatoryPolicyOfMeasurableHist_X
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (X : Fin M.T → Ω → K → ℝ)
    (hX_causal : ∀ t k,
      Measurable[causalObsSigma inst t ⊔
          blockSigma (atomBlock inst pIndep.coin) (pastCoinBlockSet M.T t)]
        (fun ω ↦ X t ω k))
    (hX_binary : ∀ t ω k, X t ω k = 0 ∨ X t ω k = 1)
    (hX_sum_one : ∀ t ω, ∑ k : K, X t ω k = 1)
    (t : Fin M.T) (ω : Ω) (k : K) :
    (nonAnticipatoryPolicyOfMeasurableHist inst pIndep X hX_causal hX_binary hX_sum_one).X t ω k =
      X t ω k := by rfl

/-- Construct a causal `NonAnticipatoryPolicy` from action indicators measurable with respect to
the duration-free history `noDurHistBlockSet M.T t`. -/
def nonAnticipatoryPolicyOfNoDurHist
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (X : Fin M.T → Ω → K → ℝ)
    (hX_noDur : ∀ t k,
      Measurable[blockSigma (atomBlock inst pIndep.coin) (noDurHistBlockSet M.T t)]
        (fun ω ↦ X t ω k))
    (hX_binary : ∀ t ω k, X t ω k = 0 ∨ X t ω k = 1)
    (hX_sum_one : ∀ t ω, ∑ k : K, X t ω k = 1) :
    NonAnticipatoryPolicy inst :=
  nonAnticipatoryPolicyOfMeasurableHist inst pIndep X
    (fun t k ↦ (hX_noDur t k).mono (noDurHistBlockSigma_le_causalObs inst pIndep.coin t) le_rfl)
    hX_binary hX_sum_one

@[simp]
theorem nonAnticipatoryPolicyOfNoDurHist_X
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (X : Fin M.T → Ω → K → ℝ)
    (hX_noDur : ∀ t k,
      Measurable[blockSigma (atomBlock inst pIndep.coin) (noDurHistBlockSet M.T t)]
        (fun ω ↦ X t ω k))
    (hX_binary : ∀ t ω k, X t ω k = 0 ∨ X t ω k = 1)
    (hX_sum_one : ∀ t ω, ∑ k : K, X t ω k = 1)
    (t : Fin M.T) (ω : Ω) (k : K) :
    (nonAnticipatoryPolicyOfNoDurHist inst pIndep X hX_noDur hX_binary hX_sum_one).X t ω k =
      X t ω k := by rfl

/-! ### Auxiliary Offline Static Policy `S` -/

/-- Action distribution `q_j` used by the offline static policy `S` (`\label{sec:alg}`, line 322):
selects `k \neq k_{\mathrm{null}}` with probability `x^*_{jk} / (1 + \epsilon)` and
`k_{\mathrm{null}}` with probability
`1 - \sum_{k' \neq k_{\mathrm{null}}} x^*_{jk'} / (1 + \epsilon)`. -/
noncomputable def staticDist [DecidableEq K] (M : ReusableResourceModel Ir Ic J K)
    (xStar : J → K → ℝ) (eps : ℝ) (j : J) (k : K) : ℝ :=
  if k = M.kNull then
    1 - ∑ k' ∈ Finset.univ.erase M.kNull, xStar j k' / (1 + eps)
  else
    xStar j k / (1 + eps)

theorem staticDist_def [DecidableEq K] (M : ReusableResourceModel Ir Ic J K)
    (xStar : J → K → ℝ) (eps : ℝ) (j : J) (k : K) :
    staticDist M xStar eps j k =
      if k = M.kNull then
        1 - ∑ k' ∈ Finset.univ.erase M.kNull, xStar j k' / (1 + eps)
      else
        xStar j k / (1 + eps) := by rfl

lemma staticDist_isProbDist [DecidableEq K] (M : ReusableResourceModel Ir Ic J K)
    {xStar : J → K → ℝ} (hx_nn : ∀ j k, 0 ≤ xStar j k) (hx_sum : ∀ j, ∑ k : K, xStar j k ≤ 1)
    {eps : ℝ} (heps : 0 < eps) (j : J) :
    IsProbDist (staticDist M xStar eps j) := by
  rw [isProbDist_iff]
  have h1eps : 0 < 1 + eps := by linarith
  refine ⟨fun k ↦ ?_, ?_⟩
  · dsimp only [staticDist]
    split_ifs with hk
    · have hsub : ∑ k' ∈ Finset.univ.erase M.kNull, xStar j k' / (1 + eps) ≤ 1 := by
        calc ∑ k' ∈ Finset.univ.erase M.kNull, xStar j k' / (1 + eps)
            ≤ ∑ k' : K, xStar j k' / (1 + eps) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun k' _ _ ↦ div_nonneg (hx_nn j k') h1eps.le
          _ = (∑ k' : K, xStar j k') / (1 + eps) := by rw [← Finset.sum_div]
          _ ≤ 1 / 1 := div_le_div₀ zero_le_one (hx_sum j) zero_lt_one (by linarith)
          _ = 1 := div_one 1
      linarith
    · exact div_nonneg (hx_nn j k) h1eps.le
  · have hsplit := Finset.add_sum_erase Finset.univ (staticDist M xStar eps j)
      (Finset.mem_univ M.kNull)
    rw [← hsplit]
    dsimp only [staticDist]
    simp only [↓reduceIte]
    have herase : ∑ x ∈ Finset.univ.erase M.kNull,
        (if x = M.kNull then 1 - ∑ k' ∈ Finset.univ.erase M.kNull, xStar j k' / (1 + eps)
         else xStar j x / (1 + eps)) =
        ∑ k' ∈ Finset.univ.erase M.kNull, xStar j k' / (1 + eps) := by
      refine Finset.sum_congr rfl fun k' hk' ↦ ?_
      simp only [Finset.ne_of_mem_erase hk', ↓reduceIte]
    rw [herase]
    ring

/-- Cumulative probability prefix over `Fin (Fintype.card K)` used to sample an action from a
uniform `[0, 1]` random variable. -/
noncomputable def actionCumProb (q : K → ℝ) (m : ℕ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin (Fintype.card K) ↦ r.val < m),
    q ((Fintype.equivFin K).symm r)

lemma actionCumProb_zero (q : K → ℝ) : actionCumProb q 0 = 0 := by
  simp [actionCumProb]

lemma actionCumProb_succ (q : K → ℝ) {m : ℕ} (hm : m < Fintype.card K) :
    actionCumProb q (m + 1) = actionCumProb q m + q ((Fintype.equivFin K).symm ⟨m, hm⟩) := by
  dsimp only [actionCumProb]
  have hfilter : Finset.univ.filter (fun r : Fin (Fintype.card K) ↦ r.val < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun r : Fin (Fintype.card K) ↦ r.val < m)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨m, hm⟩ : Fin (Fintype.card K)) ∉
      Finset.univ.filter (fun r : Fin (Fintype.card K) ↦ r.val < m) := by
    simp
  rw [hfilter, Finset.sum_insert hnot, add_comm]

lemma actionCumProb_card {q : K → ℝ} (hq : IsProbDist q) :
    actionCumProb q (Fintype.card K) = 1 := by
  dsimp only [actionCumProb]
  have hfilter : Finset.univ.filter (fun r : Fin (Fintype.card K) ↦ r.val < Fintype.card K) =
      Finset.univ := by
    ext r; simp
  rw [hfilter, Equiv.sum_comp (Fintype.equivFin K).symm q, hq.sum_eq_one]

lemma actionCumProb_mono {q : K → ℝ} (hq : IsProbDist q) : Monotone (actionCumProb q) := by
  intro a b hab
  dsimp only [actionCumProb]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ ↦ hq.nonneg _
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  omega

/-- Linear inverse-CDF scan over a list of `Fin (Fintype.card K)` indices. -/
noncomputable def staticScan (q : K → ℝ) (kNull : K) :
    List (Fin (Fintype.card K)) → ℝ → K
  | [], _ => kNull
  | m :: tl, u =>
      if actionCumProb q m.val < u ∧ u ≤ actionCumProb q (m.val + 1) then
        (Fintype.equivFin K).symm m
      else
        staticScan q kNull tl u

/-- Deterministic inverse-CDF sampler mapping `u \in [0, 1]` to an action `k \in K` according to
distribution `q` via linear scan over `List.finRange (Fintype.card K)`. -/
noncomputable def staticAction (M : ReusableResourceModel Ir Ic J K)
    (q : K → ℝ) (u : ℝ) : K :=
  staticScan q M.kNull (List.finRange (Fintype.card K)) u

lemma measurable_staticAction_eq_ind [DecidableEq K]
    (M : ReusableResourceModel Ir Ic J K) (q : K → ℝ) (k : K) :
    Measurable (fun u : ℝ ↦ if staticAction M q u = k then (1 : ℝ) else 0) := by
  have haux : ∀ L : List (Fin (Fintype.card K)),
      Measurable (fun u : ℝ ↦ if staticScan q M.kNull L u = k then (1 : ℝ) else 0) := by
    intro L
    induction L with
    | nil =>
      dsimp only [staticScan]
      exact (measurable_const : Measurable (fun _ : ℝ ↦ if M.kNull = k then (1 : ℝ) else 0))
    | cons m tl ih =>
      have hset : MeasurableSet
          {u : ℝ | actionCumProb q m.val < u ∧ u ≤ actionCumProb q (m.val + 1)} :=
        measurableSet_Ioc
      have hite : (fun u : ℝ ↦ if staticScan q M.kNull (m :: tl) u = k then (1 : ℝ) else 0) =
          fun u : ℝ ↦
            if u ∈ {u : ℝ | actionCumProb q m.val < u ∧ u ≤ actionCumProb q (m.val + 1)} then
              (if (Fintype.equivFin K).symm m = k then (1 : ℝ) else 0)
            else
              (if staticScan q M.kNull tl u = k then (1 : ℝ) else 0) := by
        ext u
        dsimp only [staticScan]
        simp only [Set.mem_ofPred_eq]
        split_ifs <;> rfl
      rw [hite]
      exact Measurable.ite hset measurable_const ih
  exact haux (List.finRange (Fintype.card K))

lemma staticAction_eq_iff_of_mem_Ioc (M : ReusableResourceModel Ir Ic J K)
    {q : K → ℝ} (hq : IsProbDist q) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (k : K) :
    staticAction M q u = k ↔
      actionCumProb q ((Fintype.equivFin K k).val) < u ∧
        u ≤ actionCumProb q ((Fintype.equivFin K k).val + 1) := by
  let e := Fintype.equivFin K
  have hex : ∃ m : Fin (Fintype.card K),
      actionCumProb q m.val < u ∧ u ≤ actionCumProb q (m.val + 1) := by
    have hcover : ∀ n : ℕ, n ≤ Fintype.card K → u ≤ actionCumProb q n →
        ∃ m : Fin (Fintype.card K),
          actionCumProb q m.val < u ∧ u ≤ actionCumProb q (m.val + 1) := by
      intro n
      induction n with
      | zero =>
        intro _ hle
        rw [actionCumProb_zero] at hle
        linarith
      | succ n ih =>
        intro hn hle
        by_cases hprev : u ≤ actionCumProb q n
        · exact ih (by omega) hprev
        · push Not at hprev
          exact ⟨⟨n, by omega⟩, hprev, hle⟩
    exact hcover (Fintype.card K) le_rfl (by rwa [actionCumProb_card hq])
  have huniq : ∀ m₁ m₂ : Fin (Fintype.card K),
      (actionCumProb q m₁.val < u ∧ u ≤ actionCumProb q (m₁.val + 1)) →
      (actionCumProb q m₂.val < u ∧ u ≤ actionCumProb q (m₂.val + 1)) → m₁ = m₂ := by
    intro m₁ m₂ h1 h2
    by_contra hne
    rcases lt_trichotomy m₁.val m₂.val with hlt | heq | hgt
    · have := actionCumProb_mono hq (show m₁.val + 1 ≤ m₂.val by omega)
      linarith
    · exact hne (Fin.ext heq)
    · have := actionCumProb_mono hq (show m₂.val + 1 ≤ m₁.val by omega)
      linarith
  have hscan : ∀ (L : List (Fin (Fintype.card K))) (m : Fin (Fintype.card K)),
      m ∈ L → actionCumProb q m.val < u → u ≤ actionCumProb q (m.val + 1) →
      staticScan q M.kNull L u = e.symm m := by
    intro L
    induction L with
    | nil => intro m hm; simp at hm
    | cons hd tl ih =>
      intro m hm hlo hhi
      dsimp only [staticScan]
      split_ifs with hcond
      · rw [huniq hd m hcond ⟨hlo, hhi⟩]
      · rcases List.mem_cons.mp hm with rfl | hmem
        · exact absurd ⟨hlo, hhi⟩ hcond
        · exact ih m hmem hlo hhi
  constructor
  · intro hact
    obtain ⟨m₀, hlo, hhi⟩ := hex
    dsimp only [staticAction] at hact
    rw [hscan (List.finRange (Fintype.card K)) m₀ (List.mem_finRange m₀) hlo hhi] at hact
    have hm_eq : m₀ = e k := by
      have := congrArg e hact
      simpa [e] using this
    rw [← hm_eq]
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    dsimp only [staticAction]
    rw [hscan (List.finRange (Fintype.card K)) (e k) (List.mem_finRange _) hlo hhi]
    simp [e]

/-- Under `ProcessIndependence`, `staticAction M q (coin t ω)` selects action `k` with exact
probability `q k`. -/
lemma prob_staticAction_eq {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} {inst : StochasticInstance M Ω P} (pIndep : ProcessIndependence inst)
    {q : K → ℝ} (hq : IsProbDist q) (t : Fin M.T) (k : K) :
    P.real {ω | staticAction M q (pIndep.coin t ω) = k} = q k := by
  have _ : IsProbabilityMeasure P := inst.hP
  let e := Fintype.equivFin K
  set a : ℝ := actionCumProb q (e k).val
  set b : ℝ := actionCumProb q ((e k).val + 1)
  have ha0 : 0 ≤ a := by
    rw [← actionCumProb_zero q]
    exact actionCumProb_mono hq (Nat.zero_le _)
  have hb1 : b ≤ 1 := by
    rw [← actionCumProb_card hq]
    exact actionCumProb_mono hq (Nat.succ_le_of_lt (e k).2)
  have hab : a ≤ b := actionCumProb_mono hq (Nat.le_succ _)
  have hb_sub_a : b - a = q k := by
    dsimp only [a, b]
    rw [actionCumProb_succ q (e k).2, Equiv.symm_apply_apply]
    ring
  have hnull0 : P.real {ω | pIndep.coin t ω ≤ 0} = 0 :=
    pIndep.coin_law t 0 ⟨le_rfl, zero_le_one⟩
  have hdiff : P.real {ω | a < pIndep.coin t ω ∧ pIndep.coin t ω ≤ b} = b - a := by
    have hunion : {ω | pIndep.coin t ω ≤ b} =
        {ω | pIndep.coin t ω ≤ a} ∪ {ω | a < pIndep.coin t ω ∧ pIndep.coin t ω ≤ b} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro h
        by_cases hle : pIndep.coin t ω ≤ a
        · exact Or.inl hle
        · push Not at hle; exact Or.inr ⟨hle, h⟩
      · rintro (h | ⟨_, h⟩)
        · exact h.trans hab
        · exact h
    have hdisj : Disjoint {ω | pIndep.coin t ω ≤ a}
        {ω | a < pIndep.coin t ω ∧ pIndep.coin t ω ≤ b} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      linarith
    have hm := measureReal_union (μ := P) hdisj
      (measurableSet_Ioc.preimage (pIndep.coin_meas t))
      (measure_ne_top P _) (measure_ne_top P _)
    rw [← hunion, pIndep.coin_law t b ⟨ha0.trans hab, hb1⟩,
      pIndep.coin_law t a ⟨ha0, hab.trans hb1⟩] at hm
    linarith
  have hae_eq : {ω | staticAction M q (pIndep.coin t ω) = k} =ᵐ[P]
      {ω | a < pIndep.coin t ω ∧ pIndep.coin t ω ≤ b} := by
    have hpos_ae : ∀ᵐ ω ∂P, 0 < pIndep.coin t ω := by
      rw [ae_iff]
      have hsub : {ω | ¬ 0 < pIndep.coin t ω} ⊆ {ω | pIndep.coin t ω ≤ 0} := by
        intro ω hω; simp only [Set.mem_ofPred_eq, not_lt] at hω ⊢; exact hω
      refine measure_mono_null hsub ?_
      have h0 : P.real {ω | pIndep.coin t ω ≤ 0} = 0 := hnull0
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top P _)
    filter_upwards [hpos_ae] with ω hpos
    exact staticAction_eq_iff_of_mem_Ioc M hq hpos (pIndep.coin_bounds t ω).2 k
  rw [measureReal_congr hae_eq, hdiff, hb_sub_a]

/-- Action chosen by the static policy `S` at time `t : Fin M.T`: selects from `staticDist`
during the active window `s + dBar < S.stageLen r` of active stages `r < S.l`, and `M.kNull`
during stage `-1` and the `dBar` end-of-stage buffer steps (`\label{olem:A.2}`, line 748). -/
noncomputable def staticActionAt [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (dBar : ℕ) (xStar : J → K → ℝ)
    (t : Fin M.T) (ω : Ω) : K :=
  by
    classical
    exact if ∃ (r : ℕ) (hr : r < S.l) (s : Fin (S.stageLen r)),
        S.stageTime hr s = t ∧ s.val + dBar < S.stageLen r then
      staticAction M (staticDist M xStar S.eps (inst.arrival t ω)) (pIndep.coin t ω)
    else
      M.kNull

theorem staticActionAt_def [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (dBar : ℕ) (xStar : J → K → ℝ)
    (t : Fin M.T) (ω : Ω) :
    staticActionAt inst pIndep S dBar xStar t ω =
      if ∃ (r : ℕ) (hr : r < S.l) (s : Fin (S.stageLen r)),
          S.stageTime hr s = t ∧ s.val + dBar < S.stageLen r then
        staticAction M (staticDist M xStar S.eps (inst.arrival t ω)) (pIndep.coin t ω)
      else
        M.kNull := by
  classical
  dsimp only [staticActionAt]

/-- Auxiliary offline static randomized policy `S` (`\label{sec:alg}`, line 322). -/
noncomputable def staticPolicy [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (dBar : ℕ) (xStar : J → K → ℝ) :
    NonAnticipatoryPolicy inst :=
  nonAnticipatoryPolicyOfNoDurHist inst pIndep
    (fun t ω k ↦ if staticActionAt inst pIndep S dBar xStar t ω = k then (1 : ℝ) else 0)
    (fun t k ↦ by
      dsimp only [staticActionAt]
      by_cases hwin : ∃ (r : ℕ) (hr : r < S.l) (s : Fin (S.stageLen r)),
          S.stageTime hr s = t ∧ s.val + dBar < S.stageLen r
      · simp only [hwin, ↓reduceIte]
        have hm_arr :
            Measurable[blockSigma (atomBlock inst pIndep.coin) (noDurHistBlockSet M.T t)]
              (inst.arrival t) :=
          measurable_arrival_blockSigma inst pIndep.coin
            (by simp [noDurHistBlockSet] : (t, AtomKind.arrival) ∈ noDurHistBlockSet M.T t)
        have hm_coin :
            Measurable[blockSigma (atomBlock inst pIndep.coin) (noDurHistBlockSet M.T t)]
              (pIndep.coin t) :=
          measurable_coin_blockSigma inst pIndep.coin
            (by simp [noDurHistBlockSet] : (t, AtomKind.coin) ∈ noDurHistBlockSet M.T t)
        have heq : (fun ω ↦ if staticAction M (staticDist M xStar S.eps (inst.arrival t ω))
              (pIndep.coin t ω) = k then (1 : ℝ) else 0) =
            fun ω ↦ ∑ j : J, if inst.arrival t ω = j then
              (if staticAction M (staticDist M xStar S.eps j) (pIndep.coin t ω) = k
               then (1 : ℝ) else 0) else 0 := by
          ext ω
          rw [Finset.sum_eq_single (inst.arrival t ω)]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [heq]
        refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        exact Measurable.ite (hm_arr (measurableSet_singleton j))
          ((measurable_staticAction_eq_ind M (staticDist M xStar S.eps j) k).comp hm_coin)
          measurable_const
      · simp only [hwin, ↓reduceIte]
        exact measurable_const)
    (fun t ω k ↦ by split_ifs <;> simp)
    (fun t ω ↦ by
      rw [Finset.sum_eq_single (staticActionAt inst pIndep S dBar xStar t ω)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem)

lemma staticPolicy_X_eq [DecidableEq J] [DecidableEq K]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (pIndep : ProcessIndependence inst)
    (S : StageSchedule M.T) (dBar : ℕ) (xStar : J → K → ℝ)
    (t : Fin M.T) (ω : Ω) (k : K) :
    (staticPolicy inst pIndep S dBar xStar).X t ω k =
      if staticActionAt inst pIndep S dBar xStar t ω = k then (1 : ℝ) else 0 := by rfl

/-! ### Online Adaptive Weighing Algorithm `A` -/

/-- Reward concentration parameter
`\epsilon^{(r)}_z = \sqrt{2 w_{\max} (1 + \epsilon) \log(2 |\mathcal{I}| l / \eta) /
(t^{(r)} \lambda^{(r)})}` defined in Line 5 of Algorithm 1 (`\label{alg:one}`, line 286). -/
noncomputable def epsZ
    (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (η : ℝ) (r : ℕ) (lam : ℝ) : ℝ :=
  if 0 < lam then
    Real.sqrt (2 * M.wMax * (1 + S.eps) *
      Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ) / η) /
      ((S.stageLen r : ℝ) * lam))
  else
    0

theorem epsZ_def
    (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (η : ℝ) (r : ℕ) (lam : ℝ) :
    epsZ M S η r lam =
      if 0 < lam then
        Real.sqrt (2 * M.wMax * (1 + S.eps) *
          Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) * (S.l : ℝ) / η) /
          ((S.stageLen r : ℝ) * lam))
      else 0 := by rfl

lemma epsZ_nonneg
    (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (η : ℝ) (r : ℕ) (lam : ℝ) : 0 ≤ epsZ M S η r lam := by
  dsimp only [epsZ]
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- Clamped effective parameter `\min(1/2, \epsilon^{(r)}_z)` ensuring
`1 - \epsilon_{z,\mathrm{eff}} \ge 1/2 > 0` globally while agreeing identically with
`\epsilon^{(r)}_z` on the high-probability event of Lemma 3.3. -/
noncomputable def epsZEff
    (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (η : ℝ) (r : ℕ) (lam : ℝ) : ℝ :=
  min (1 / 2) (epsZ M S η r lam)

theorem epsZEff_def
    (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (η : ℝ) (r : ℕ) (lam : ℝ) :
    epsZEff M S η r lam = min (1 / 2) (epsZ M S η r lam) := by rfl

lemma epsZEff_nonneg
    (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (η : ℝ) (r : ℕ) (lam : ℝ) : 0 ≤ epsZEff M S η r lam :=
  le_min (by norm_num) (epsZ_nonneg M S η r lam)

lemma epsZEff_le_half
    (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (η : ℝ) (r : ℕ) (lam : ℝ) : epsZEff M S η r lam ≤ 1 / 2 :=
  min_le_left _ _

/-- Realized stage-`r` resource `i` consumption at stage step `t₀` from stage step `τ`:
`Y^{(r)}_{i, \tau, t_0} = \mathbf{1}(D_i(\tau) \ge t_0 - \tau + 1) A_{i, j^{(r)}(\tau), k(\tau)}`
(line 240). -/
noncomputable def stageY {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (i : Ic) (τ t₀ : Fin (S.stageLen r)) (ω : Ω) : ℝ :=
  if t₀.val - τ.val + 1 ≤ inst.duration (S.stageTime hr τ) i ω then
    inst.usage (S.stageTime hr τ) i (inst.arrival (S.stageTime hr τ) ω) (actHist τ) ω
  else
    0

theorem stageY_def {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (i : Ic) (τ t₀ : Fin (S.stageLen r)) (ω : Ω) :
    stageY inst S hr actHist i τ t₀ ω =
      if t₀.val - τ.val + 1 ≤ inst.duration (S.stageTime hr τ) i ω then
        inst.usage (S.stageTime hr τ) i (inst.arrival (S.stageTime hr τ) ω) (actHist τ) ω
      else 0 := by rfl

/-- Realized stage-`r` reward `i` earned at stage step `τ`:
`Z^{(r)}_{i, \tau} = W_{i, j^{(r)}(\tau), k(\tau)}(\tau)` (line 240). -/
noncomputable def stageZ {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (i : Ir) (τ : Fin (S.stageLen r)) (ω : Ω) : ℝ :=
  inst.reward (S.stageTime hr τ) i (inst.arrival (S.stageTime hr τ) ω) (actHist τ) ω

theorem stageZ_def {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) {r : ℕ} (hr : r < S.l)
    (actHist : Fin (S.stageLen r) → K) (i : Ir) (τ : Fin (S.stageLen r)) (ω : Ω) :
    stageZ inst S hr actHist i τ ω =
      inst.reward (S.stageTime hr τ) i (inst.arrival (S.stageTime hr τ) ω) (actHist τ) ω := by rfl

/-- Conditional-MGF factor `1 + \Pr(D_i \ge \mathrm{gap}) ((1 + \epsilon)^{(\gamma / c_i) a} - 1)`
obtained by marginalizing unobserved usage durations while conditioning on realized step usage
`a = A_{i, j(\tau), k(\tau)}`. -/
noncomputable def mgfFactor (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (γ : ℝ) (i : Ic) (gap : ℕ) (aVal : ℝ) : ℝ :=
  1 + M.tailProb i gap * ((1 + S.eps) ^ ((γ / M.c i) * aVal) - 1)

theorem mgfFactor_def (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (γ : ℝ) (i : Ic) (gap : ℕ) (aVal : ℝ) :
    mgfFactor M S γ i gap aVal =
      1 + M.tailProb i gap * ((1 + S.eps) ^ ((γ / M.c i) * aVal) - 1) := by rfl

@[simp]
lemma mgfFactor_zero (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (γ : ℝ) (i : Ic) (gap : ℕ) : mgfFactor M S γ i gap 0 = 1 := by
  simp [mgfFactor]

lemma mgfFactor_ge_one (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    {γ aVal : ℝ} (hγ0 : 0 ≤ γ) (i : Ic) (gap : ℕ) (ha0 : 0 ≤ aVal) :
    1 ≤ mgfFactor M S γ i gap aVal := by
  have h1eps : 1 ≤ 1 + S.eps := by linarith [S.eps_pos]
  have hexp_nn : 0 ≤ (γ / M.c i) * aVal := mul_nonneg (div_nonneg hγ0 (M.hc_pos i).le) ha0
  have hrp : 1 ≤ (1 + S.eps) ^ ((γ / M.c i) * aVal) := Real.one_le_rpow h1eps hexp_nn
  dsimp only [mgfFactor]
  have hmul : 0 ≤ M.tailProb i gap * ((1 + S.eps) ^ ((γ / M.c i) * aVal) - 1) :=
    mul_nonneg (M.htail_nonneg i gap) (by linarith)
  linarith

lemma mgfFactor_nonneg (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    {γ aVal : ℝ} (hγ0 : 0 ≤ γ) (i : Ic) (gap : ℕ) (ha0 : 0 ≤ aVal) :
    0 ≤ mgfFactor M S γ i gap aVal :=
  zero_le_one.trans (mgfFactor_ge_one M S hγ0 i gap ha0)

lemma mgfFactor_le_one_add (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    {γ aVal : ℝ} (hγ0 : 0 ≤ γ) (i : Ic) (gap : ℕ) (ha0 : 0 ≤ aVal)
    (hcap : (γ / M.c i) * aVal ≤ 1) :
    mgfFactor M S γ i gap aVal ≤ 1 + M.tailProb i gap * (S.eps * ((γ / M.c i) * aVal)) := by
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  set x := (γ / M.c i) * aVal
  have hx0 : 0 ≤ x := mul_nonneg (div_nonneg hγ0 (M.hc_pos i).le) ha0
  have h1x : 0 ≤ 1 - x := by linarith
  have hsum : (1 - x) + x = 1 := by ring
  have hgeom := Real.geom_mean_le_arith_mean2_weighted h1x hx0 zero_le_one h1eps.le hsum
  rw [Real.one_rpow, one_mul] at hgeom
  have hrpow : (1 + S.eps) ^ x - 1 ≤ S.eps * x := by linarith
  dsimp only [mgfFactor]
  have hmul := mul_le_mul_of_nonneg_left hrpow (M.htail_nonneg i gap)
  linarith

lemma mgfFactor_le_one_add_tail (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    {γ aVal : ℝ} (hγ0 : 0 ≤ γ) (i : Ic) (gap : ℕ) (ha0 : 0 ≤ aVal)
    (hcap : (γ / M.c i) * aVal ≤ 1) :
    mgfFactor M S γ i gap aVal ≤ 1 + M.tailProb i gap * S.eps := by
  have h1 := mgfFactor_le_one_add M S hγ0 i gap ha0 hcap
  have hmul : M.tailProb i gap * (S.eps * ((γ / M.c i) * aVal)) ≤ M.tailProb i gap * S.eps := by
    have hle : S.eps * ((γ / M.c i) * aVal) ≤ S.eps * 1 :=
      mul_le_mul_of_nonneg_left hcap S.eps_pos.le
    exact mul_le_mul_of_nonneg_left (by linarith) (M.htail_nonneg i gap)
  linarith

lemma mgfFactor_le_rpow_one (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    {γ aVal : ℝ} (hγ0 : 0 ≤ γ) (i : Ic) (gap : ℕ) (ha0 : 0 ≤ aVal)
    (hcap : (γ / M.c i) * aVal ≤ 1) :
    mgfFactor M S γ i gap aVal ≤ 1 + S.eps := by
  have h1 := mgfFactor_le_one_add_tail M S hγ0 i gap ha0 hcap
  have hmul : M.tailProb i gap * S.eps ≤ 1 * S.eps :=
    mul_le_mul_of_nonneg_right (M.htail_le_one i gap) S.eps_pos.le
  linarith

/-- Resource penalty weight `\phi^{(r)}_{i, s, t_0}` (`\label{alg:one}`, lines 248–255, 289–294,
310) given historical conditional-MGF product `histProd = \prod_{\tau < s} \mathrm{mgfFactor}`. -/
noncomputable def phiWeight (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (δ γ : ℝ) (i : Ic) (s t₀ : ℕ) (histProd : ℝ) : ℝ :=
  (S.eps * γ / (M.c i * (1 + S.eps) ^ (γ - δ))) *
    histProd *
    ∏ τ ∈ Finset.Ico (s + 1) (t₀ + 1),
      (1 + S.eps * (γ * M.tailProb i (t₀ - τ + 1) / (M.d i * (1 + S.eps))))

theorem phiWeight_def (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (δ γ : ℝ) (i : Ic) (s t₀ : ℕ) (histProd : ℝ) :
    phiWeight M S δ γ i s t₀ histProd =
      (S.eps * γ / (M.c i * (1 + S.eps) ^ (γ - δ))) *
        histProd *
        ∏ τ ∈ Finset.Ico (s + 1) (t₀ + 1),
          (1 + S.eps * (γ * M.tailProb i (t₀ - τ + 1) / (M.d i * (1 + S.eps)))) := by rfl

lemma phiWeight_nonneg (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (δ γ : ℝ) (hγ : 0 ≤ γ) (i : Ic) (s t₀ : ℕ) {histProd : ℝ} (hhist : 0 ≤ histProd) :
    0 ≤ phiWeight M S δ γ i s t₀ histProd := by
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  dsimp only [phiWeight]
  refine mul_nonneg (mul_nonneg ?_ hhist) (Finset.prod_nonneg fun τ _ ↦ ?_)
  · exact div_nonneg (mul_nonneg S.eps_pos.le hγ)
      (mul_nonneg (M.hc_pos i).le (Real.rpow_nonneg h1eps.le _))
  · have htail := M.htail_nonneg i (t₀ - τ + 1)
    have hnum : 0 ≤ γ * M.tailProb i (t₀ - τ + 1) := mul_nonneg hγ htail
    have hden : 0 ≤ M.d i * (1 + S.eps) := mul_nonneg (M.hd_pos i).le h1eps.le
    have hq : 0 ≤ S.eps * (γ * M.tailProb i (t₀ - τ + 1) / (M.d i * (1 + S.eps))) :=
      mul_nonneg S.eps_pos.le (div_nonneg hnum hden)
    linarith

/-- Reward penalty weight `\psi^{(r)}_{i, s}` (`\label{alg:one}`, lines 259–263, 297, 314)
given cumulative stage-`r` reward `cumZ = \sum_{\tau < s} Z^{(r)}_{i, \tau}` and corrected
`1 / (1 + \epsilon)` future drift factor over the `t^{(r)} - \bar{d}` active stage steps. -/
noncomputable def psiWeight (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (dBar r : ℕ) (ez lam : ℝ) (s : ℕ) (cumZ : ℝ) : ℝ :=
  -(ez / (M.wMax * (1 - ez) ^ ((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
      (M.wMax * (1 + S.eps))))) *
    (1 - ez) ^ (cumZ / M.wMax) *
    ∏ _τ ∈ Finset.Ico (s + 1) (S.stageLen r - dBar),
      (1 - ez * (lam / (M.wMax * (1 + S.eps))))

theorem psiWeight_def (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (dBar r : ℕ) (ez lam : ℝ) (s : ℕ) (cumZ : ℝ) :
    psiWeight M S dBar r ez lam s cumZ =
      -(ez / (M.wMax * (1 - ez) ^ ((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
          (M.wMax * (1 + S.eps))))) *
        (1 - ez) ^ (cumZ / M.wMax) *
        ∏ _τ ∈ Finset.Ico (s + 1) (S.stageLen r - dBar),
          (1 - ez * (lam / (M.wMax * (1 + S.eps)))) := by rfl

lemma psiWeight_nonpos (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (dBar r : ℕ) {ez lam : ℝ} (hez0 : 0 ≤ ez) (hez1 : ez ≤ 1 / 2)
    (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ M.wMax) (s : ℕ) (cumZ : ℝ) :
    psiWeight M S dBar r ez lam s cumZ ≤ 0 := by
  have h1ez : 0 < 1 - ez := by linarith
  have h1eps : 0 < 1 + S.eps := by linarith [S.eps_pos]
  dsimp only [psiWeight]
  have hfirst : 0 ≤ ez / (M.wMax * (1 - ez) ^ ((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
      (M.wMax * (1 + S.eps)))) :=
    div_nonneg hez0 (mul_nonneg M.hwMax.le (Real.rpow_nonneg h1ez.le _))
  have hsecond : 0 ≤ (1 - ez) ^ (cumZ / M.wMax) := Real.rpow_nonneg h1ez.le _
  have hthird : 0 ≤ ∏ _τ ∈ Finset.Ico (s + 1) (S.stageLen r - dBar),
      (1 - ez * (lam / (M.wMax * (1 + S.eps)))) := by
    refine Finset.prod_nonneg fun _ _ ↦ ?_
    have hfrac : lam / (M.wMax * (1 + S.eps)) ≤ 1 := by
      rw [div_le_one (mul_pos M.hwMax h1eps)]
      nlinarith [S.eps_pos, M.hwMax]
    have hmul : ez * (lam / (M.wMax * (1 + S.eps))) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hfrac hez0).trans (by linarith)
    linarith
  have hprod : 0 ≤ (ez / (M.wMax * (1 - ez) ^ ((1 - ez) * ((S.stageLen r - dBar : ℕ) : ℝ) * lam /
      (M.wMax * (1 + S.eps))))) *
      (1 - ez) ^ (cumZ / M.wMax) *
      ∏ _τ ∈ Finset.Ico (s + 1) (S.stageLen r - dBar),
        (1 - ez * (lam / (M.wMax * (1 + S.eps)))) :=
    mul_nonneg (mul_nonneg hfirst hsecond) hthird
  linarith

/-- Objective minimized in Line 7 (`\label{oalg:k}`, lines 303–305) of Algorithm 1 at step `s`
of stage `r` when customer type `j` arrives, evaluated on causal historical MGF products
`histProd` and cumulative realized rewards `cumZ`. -/
noncomputable def actionScore
    (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (δ γ η : ℝ) (dBar r : ℕ) (lam : ℝ) (s : ℕ)
    (histProd : Ic → ℕ → ℝ) (cumZ : Ir → ℝ) (j : J) (k : K) : ℝ :=
  (∑ t₀ ∈ Finset.Ico s (S.stageLen r), ∑ i : Ic,
    M.a i j k * M.tailProb i (t₀ - s + 1) * phiWeight M S δ γ i s t₀ (histProd i t₀)) +
  (∑ i : Ir, M.w i j k * psiWeight M S dBar r (epsZEff M S η r lam) lam s (cumZ i))

theorem actionScore_def
    (M : ReusableResourceModel Ir Ic J K) (S : StageSchedule M.T)
    (δ γ η : ℝ) (dBar r : ℕ) (lam : ℝ) (s : ℕ)
    (histProd : Ic → ℕ → ℝ) (cumZ : Ir → ℝ) (j : J) (k : K) :
    actionScore M S δ γ η dBar r lam s histProd cumZ j k =
      (∑ t₀ ∈ Finset.Ico s (S.stageLen r), ∑ i : Ic,
        M.a i j k * M.tailProb i (t₀ - s + 1) * phiWeight M S δ γ i s t₀ (histProd i t₀)) +
      (∑ i : Ir, M.w i j k * psiWeight M S dBar r (epsZEff M S η r lam) lam s (cumZ i)) := by
  rfl

/-- Deterministic tie-broken minimizer `k \in \arg\min_{k \in K} \mathrm{score}(k)` via sequential
scan over `K`, breaking ties in favor of `M.kNull`. -/
noncomputable def chooseMinAction (M : ReusableResourceModel Ir Ic J K)
    (score : K → ℝ) : K :=
  ((List.finRange (Fintype.card K)).map (Fintype.equivFin K).symm).foldl
    (fun best k ↦ if score k < score best then k else best) M.kNull

theorem chooseMinAction_def (M : ReusableResourceModel Ir Ic J K) (score : K → ℝ) :
    chooseMinAction M score =
      ((List.finRange (Fintype.card K)).map (Fintype.equivFin K).symm).foldl
        (fun best k ↦ if score k < score best then k else best) M.kNull := by rfl

lemma chooseMinAction_le (M : ReusableResourceModel Ir Ic J K) (score : K → ℝ) (k : K) :
    score (chooseMinAction M score) ≤ score k := by
  have hfold : ∀ (L : List K) (init : K),
      score (L.foldl (fun best y ↦ if score y < score best then y else best) init) ≤ score init ∧
      ∀ y ∈ L,
        score (L.foldl (fun best y ↦ if score y < score best then y else best) init) ≤ score y := by
    intro L
    induction L with
    | nil =>
      intro init
      exact ⟨le_rfl, fun _ hy ↦ by simp at hy⟩
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, List.mem_cons]
      set next := if score hd < score init then hd else init
      have hnext_init : score next ≤ score init := by
        dsimp only [next]; split_ifs with hlt <;> linarith
      have hnext_hd : score next ≤ score hd := by
        dsimp only [next]; split_ifs with hlt <;> linarith
      obtain ⟨h1, h2⟩ := ih next
      refine ⟨h1.trans hnext_init, ?_⟩
      rintro y (rfl | hy)
      · exact h1.trans hnext_hd
      · exact h2 y hy
  have hmem : k ∈ (List.finRange (Fintype.card K)).map (Fintype.equivFin K).symm := by
    rw [List.mem_map]
    exact ⟨Fintype.equivFin K k, List.mem_finRange _, Equiv.symm_apply_apply _ _⟩
  exact (hfold _ M.kNull).2 k hmem

end OnlinePolicies

end Papers.arxiv_2308_00281
