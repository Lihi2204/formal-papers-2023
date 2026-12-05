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

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Independence.Integration

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Online Stochastic Allocation of Reusable Resources: Model & Expected LP Upper Bound

Formalizes the multi-objective online reusable resource allocation model of Section 2 of
Zhang and Cheung (`arXiv:2308.00281`), together with the online binary integer program `(IP-C)`,
the expected linear program `(LP-E)`, and Lemma 2.1 (`\lambda^* \ge \mathbb{E}[\hat{\lambda}^*]`).

## Main declarations

- `ReusableResourceModel`: model parameters
  `(T, c, jNull, kNull, p, w, a, d, tailProb, wMax, aMax)`.
- `IsLPEFeasible`, `lpeOptVal`: expected linear program `(LP-E)` and its optimal value `\lambda^*`.
- `StochasticInstance`, `instSigma`, `causalObsSigma`, `NonAnticipatoryPolicy`, `IsIPCFeasible`,
  `ipcObj`: stochastic arrival and outcome realization, causal observation filtration, and the
  online binary integer program `(IP-C)`.
- `expected_ipcObj_le_lpeOptVal`: Lemma 2.1 bounding the expected max-min reward of any
  `(IP-C)`-feasible non-anticipatory policy by `\lambda^*`.

## Source correspondence

- `ieee_revision.tex`:
  - `\label{oeq:res_cons}`: `IsIPCFeasible`.
  - `\label{olem:2.1}`: `expected_ipcObj_le_lpeOptVal`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2308_00281

open MeasureTheory ProbabilityTheory

/-- Parameters of a multi-objective online reusable resource allocation problem. `Ir` indexes
reward types, `Ic` indexes reusable resource types,
`J` indexes customer types (including `jNull` for no arrival), and `K` indexes allocation
actions (including `kNull` for rejection). -/
structure ReusableResourceModel (Ir Ic J K : Type*)
    [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K] where
  /-- Planning horizon length `T > 0`. -/
  T : ℕ
  hT : 0 < T
  /-- Capacities `c_i > 0` for each resource type `i ∈ Ic`. -/
  c : Ic → ℝ
  hc_pos : ∀ i, 0 < c i
  /-- Designated no-arrival customer type `j_null`. -/
  jNull : J
  /-- Designated rejection action `k_null`. -/
  kNull : K
  /-- Stationary arrival probability distribution `p` over customer types `J`. -/
  p : J → ℝ
  hp : IsProbDist p
  /-- Mean reward `w_{i,j,k} = \mathbb{E}[W_{i,j,k}]`. -/
  w : Ir → J → K → ℝ
  /-- Mean resource consumption `a_{i,j,k} = \mathbb{E}[A_{i,j,k}]`. -/
  a : Ic → J → K → ℝ
  /-- Maximum support bound `d_{\max}` on discrete usage durations. -/
  dMax : ℕ
  /-- Usage duration tail probabilities `tailProb i s = \Pr(D_i \ge s)` for `s \ge 1`. -/
  tailProb : Ic → ℕ → ℝ
  /-- Mean usage duration `d_i = \mathbb{E}[D_i] = \sum_{s=1}^{d_{\max}} \Pr(D_i \ge s)`. -/
  d : Ic → ℝ
  /-- Upper bound `w_{\max} > 0` on per-step rewards. -/
  wMax : ℝ
  hwMax : 0 < wMax
  /-- Upper bound `a_{\max} > 0` on per-step resource consumption. -/
  aMax : ℝ
  haMax : 0 < aMax
  hw_nonneg : ∀ i j k, 0 ≤ w i j k
  hw_le : ∀ i j k, w i j k ≤ wMax
  ha_nonneg : ∀ i j k, 0 ≤ a i j k
  ha_le : ∀ i j k, a i j k ≤ aMax
  hd_pos : ∀ i, 0 < d i
  hd_eq : ∀ i, d i = ∑ s ∈ Finset.Icc 1 dMax, tailProb i s
  htail_nonneg : ∀ i s, 0 ≤ tailProb i s
  htail_le_one : ∀ i s, tailProb i s ≤ 1
  htail_anti : ∀ i, Antitone (tailProb i)
  htail_zero : ∀ i s, dMax < s → tailProb i s = 0
  hw_jNull : ∀ i k, w i jNull k = 0
  ha_jNull : ∀ i k, a i jNull k = 0
  hw_kNull : ∀ i j, w i j kNull = 0
  ha_kNull : ∀ i j, a i j kNull = 0

section ExpectedLP

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

/-- Feasibility of `(y, lam)` for the expected linear program `(LP-E)`. -/
def IsLPEFeasible (M : ReusableResourceModel Ir Ic J K)
    (y : J → K → Fin M.T → ℝ) (lam : ℝ) : Prop :=
  (∀ i : Ir, (M.T : ℝ) * lam ≤
      ∑ t : Fin M.T, ∑ j : J, ∑ k : K, M.p j * M.w i j k * y j k t) ∧
  (∀ (i : Ic) (t : Fin M.T),
      ∑ τ ∈ Finset.univ.filter (· ≤ t), ∑ j : J, ∑ k : K,
        M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k * y j k τ ≤ M.c i) ∧
  (∀ (j : J) (t : Fin M.T), ∑ k : K, y j k t ≤ 1) ∧
  (∀ j k t, 0 ≤ y j k t)

theorem isLPEFeasible_def (M : ReusableResourceModel Ir Ic J K)
    (y : J → K → Fin M.T → ℝ) (lam : ℝ) :
    IsLPEFeasible M y lam =
      ((∀ i : Ir, (M.T : ℝ) * lam ≤
          ∑ t : Fin M.T, ∑ j : J, ∑ k : K, M.p j * M.w i j k * y j k t) ∧
      (∀ (i : Ic) (t : Fin M.T),
          ∑ τ ∈ Finset.univ.filter (· ≤ t), ∑ j : J, ∑ k : K,
            M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k * y j k τ ≤ M.c i) ∧
      (∀ (j : J) (t : Fin M.T), ∑ k : K, y j k t ≤ 1) ∧
      (∀ j k t, 0 ≤ y j k t)) := by rfl

theorem isLPEFeasible_iff {M : ReusableResourceModel Ir Ic J K}
    {y : J → K → Fin M.T → ℝ} {lam : ℝ} :
    IsLPEFeasible M y lam ↔
      (∀ i : Ir, (M.T : ℝ) * lam ≤
          ∑ t : Fin M.T, ∑ j : J, ∑ k : K, M.p j * M.w i j k * y j k t) ∧
      (∀ (i : Ic) (t : Fin M.T),
          ∑ τ ∈ Finset.univ.filter (· ≤ t), ∑ j : J, ∑ k : K,
            M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k * y j k τ ≤ M.c i) ∧
      (∀ (j : J) (t : Fin M.T), ∑ k : K, y j k t ≤ 1) ∧
      (∀ j k t, 0 ≤ y j k t) := by exact Iff.rfl

theorem IsLPEFeasible.reward_le {M : ReusableResourceModel Ir Ic J K}
    {y : J → K → Fin M.T → ℝ} {lam : ℝ} (h : IsLPEFeasible M y lam) (i : Ir) :
    (M.T : ℝ) * lam ≤ ∑ t : Fin M.T, ∑ j : J, ∑ k : K, M.p j * M.w i j k * y j k t :=
  h.1 i

theorem IsLPEFeasible.usage_le {M : ReusableResourceModel Ir Ic J K}
    {y : J → K → Fin M.T → ℝ} {lam : ℝ} (h : IsLPEFeasible M y lam) (i : Ic) (t : Fin M.T) :
    ∑ τ ∈ Finset.univ.filter (· ≤ t), ∑ j : J, ∑ k : K,
      M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k * y j k τ ≤ M.c i :=
  h.2.1 i t

theorem IsLPEFeasible.sum_le_one {M : ReusableResourceModel Ir Ic J K}
    {y : J → K → Fin M.T → ℝ} {lam : ℝ} (h : IsLPEFeasible M y lam) (j : J) (t : Fin M.T) :
    ∑ k : K, y j k t ≤ 1 :=
  h.2.2.1 j t

theorem IsLPEFeasible.nonneg {M : ReusableResourceModel Ir Ic J K}
    {y : J → K → Fin M.T → ℝ} {lam : ℝ} (h : IsLPEFeasible M y lam) (j : J) (k : K)
    (t : Fin M.T) : 0 ≤ y j k t :=
  h.2.2.2 j k t

/-- Optimal objective value `\lambda^*` of `(LP-E)`. -/
noncomputable def lpeOptVal (M : ReusableResourceModel Ir Ic J K) : ℝ :=
  sSup {lam : ℝ | ∃ y, IsLPEFeasible M y lam}

theorem lpeOptVal_def (M : ReusableResourceModel Ir Ic J K) :
    lpeOptVal M = sSup {lam : ℝ | ∃ y, IsLPEFeasible M y lam} := by rfl

lemma zero_isLPEFeasible (M : ReusableResourceModel Ir Ic J K) :
    IsLPEFeasible M (fun _ _ _ ↦ 0) 0 := by
  refine ⟨fun _ ↦ by simp, fun i _ ↦ ?_, fun _ _ ↦ by simp, fun _ _ _ ↦ le_rfl⟩
  simp only [mul_zero, Finset.sum_const_zero]
  exact (M.hc_pos i).le

lemma isLPEFeasible_le_wMax [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K)
    {y : J → K → Fin M.T → ℝ} {lam : ℝ} (h : IsLPEFeasible M y lam) :
    lam ≤ M.wMax := by
  obtain ⟨i₀⟩ := ‹Nonempty Ir›
  have h1 := h.1 i₀
  have hT_pos : (0 : ℝ) < M.T := Nat.cast_pos.mpr M.hT
  have hbound : ∑ t : Fin M.T, ∑ j : J, ∑ k : K, M.p j * M.w i₀ j k * y j k t ≤
      (M.T : ℝ) * M.wMax := by
    calc ∑ t : Fin M.T, ∑ j : J, ∑ k : K, M.p j * M.w i₀ j k * y j k t
        ≤ ∑ _t : Fin M.T, ∑ j : J, M.p j * M.wMax := by
          refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          calc ∑ k : K, M.p j * M.w i₀ j k * y j k t
              ≤ ∑ k : K, (M.p j * M.wMax) * y j k t := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (M.hw_le i₀ j k) (M.hp.nonneg j)) (h.2.2.2 j k t)
            _ = (M.p j * M.wMax) * ∑ k : K, y j k t := by rw [← Finset.mul_sum]
            _ ≤ (M.p j * M.wMax) * 1 := by
                gcongr
                · exact mul_nonneg (M.hp.nonneg j) M.hwMax.le
                · exact h.2.2.1 j t
            _ = M.p j * M.wMax := mul_one _
      _ = (M.T : ℝ) * M.wMax := by
          simp [← Finset.sum_mul, M.hp.sum_eq_one]
  nlinarith

lemma lpeOptVal_bddAbove [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K) :
    BddAbove {lam : ℝ | ∃ y, IsLPEFeasible M y lam} :=
  ⟨M.wMax, fun _ ⟨_, hy⟩ ↦ isLPEFeasible_le_wMax M hy⟩

lemma lpeOptVal_nonneg [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K) :
    0 ≤ lpeOptVal M :=
  le_csSup (lpeOptVal_bddAbove M) ⟨_, zero_isLPEFeasible M⟩

lemma lpeOptVal_le_wMax [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K) :
    lpeOptVal M ≤ M.wMax :=
  csSup_le ⟨0, _, zero_isLPEFeasible M⟩ fun _ ⟨_, hy⟩ ↦ isLPEFeasible_le_wMax M hy

lemma le_lpeOptVal_of_isLPEFeasible [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K)
    {y : J → K → Fin M.T → ℝ} {lam : ℝ} (h : IsLPEFeasible M y lam) :
    lam ≤ lpeOptVal M :=
  le_csSup (lpeOptVal_bddAbove M) ⟨y, h⟩

end ExpectedLP

section StochasticAndIPC

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

/-- Stochastic realization of customer arrivals, rewards, resource usages, and usage durations
over horizon `M.T` on a probability space `(Ω, P)`. -/
structure StochasticInstance (M : ReusableResourceModel Ir Ic J K)
    (Ω : Type*) [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    (P : Measure Ω) where
  hP : IsProbabilityMeasure P
  /-- Customer type `j(t)` arriving at time `t : Fin M.T`. -/
  arrival : Fin M.T → Ω → J
  /-- Realized reward `W_{i,j,k}(t)`. -/
  reward : Fin M.T → Ir → J → K → Ω → ℝ
  /-- Realized resource consumption `A_{i,j,k}(t)`. -/
  usage : Fin M.T → Ic → J → K → Ω → ℝ
  /-- Realized usage duration `D_i(t)`. -/
  duration : Fin M.T → Ic → Ω → ℕ
  arrival_meas : ∀ t, Measurable (arrival t)
  reward_meas : ∀ t i j k, Measurable (reward t i j k)
  usage_meas : ∀ t i j k, Measurable (usage t i j k)
  duration_meas : ∀ t i, Measurable (duration t i)
  arrival_indep : iIndepFun arrival P
  arrival_law : ∀ t j, P.real {ω | arrival t ω = j} = M.p j
  reward_bounds : ∀ t i j k ω, 0 ≤ reward t i j k ω ∧ reward t i j k ω ≤ M.wMax
  usage_bounds : ∀ t i j k ω, 0 ≤ usage t i j k ω ∧ usage t i j k ω ≤ M.aMax
  duration_bound : ∀ t i ω, duration t i ω ≤ M.dMax
  reward_mean : ∀ t i j k, ∫ ω, reward t i j k ω ∂P = M.w i j k
  usage_mean : ∀ t i j k, ∫ ω, usage t i j k ω ∂P = M.a i j k
  duration_tail : ∀ t i s, P.real {ω | s ≤ duration t i ω} = M.tailProb i s
  duration_indep_usage : ∀ t i j k, IndepFun (duration t i) (usage t i j k) P

/-- Full `\sigma`-algebra generated by all stochastic arrivals, rewards, usages, and durations
of `inst` across the planning horizon. -/
@[implicit_reducible]
def instSigma {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) : MeasurableSpace Ω :=
  (⨆ t : Fin M.T, MeasurableSpace.comap (inst.arrival t) inferInstance) ⊔
  (⨆ t : Fin M.T, ⨆ i : Ir, ⨆ j : J, ⨆ k : K,
    MeasurableSpace.comap (inst.reward t i j k) inferInstance) ⊔
  (⨆ t : Fin M.T, ⨆ i : Ic, ⨆ j : J, ⨆ k : K,
    MeasurableSpace.comap (inst.usage t i j k) inferInstance) ⊔
  (⨆ t : Fin M.T, ⨆ i : Ic, MeasurableSpace.comap (inst.duration t i) inferInstance)

theorem instSigma_def {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) :
    instSigma inst =
      (⨆ t : Fin M.T, MeasurableSpace.comap (inst.arrival t) inferInstance) ⊔
      (⨆ t : Fin M.T, ⨆ i : Ir, ⨆ j : J, ⨆ k : K,
        MeasurableSpace.comap (inst.reward t i j k) inferInstance) ⊔
      (⨆ t : Fin M.T, ⨆ i : Ic, ⨆ j : J, ⨆ k : K,
        MeasurableSpace.comap (inst.usage t i j k) inferInstance) ⊔
      (⨆ t : Fin M.T, ⨆ i : Ic, MeasurableSpace.comap (inst.duration t i) inferInstance) := by
  rfl

lemma instSigma_le {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) :
    instSigma inst ≤ ‹MeasurableSpace Ω› := by
  rw [instSigma_def]
  refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
  · exact iSup_le fun t ↦ (inst.arrival_meas t).comap_le
  · exact iSup_le fun t ↦ iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun k ↦
      (inst.reward_meas t i j k).comap_le
  · exact iSup_le fun t ↦ iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun k ↦
      (inst.usage_meas t i j k).comap_le
  · exact iSup_le fun t ↦ iSup_le fun i ↦ (inst.duration_meas t i).comap_le

/-- Causal online observation `\sigma`-algebra prior to selecting the action at time `t`:
generated by arrivals `j(\tau)` for `\tau \le t`, realized rewards and usages for `\tau < t`,
and right-censored return status `\min(D_i(\tau), t - \tau + 1)` for `\tau < t`
(`\label{sec:model}`, Feature 4 & Eq. `\eqref{oeq:res_cons}`). Realized durations beyond step `t`
are unobservable whenever `D_i(\tau) \ge t - \tau + 1`. -/
@[implicit_reducible]
def causalObsSigma {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (t : Fin M.T) : MeasurableSpace Ω :=
  (⨆ τ ∈ {τ : Fin M.T | τ ≤ t}, MeasurableSpace.comap (inst.arrival τ) inferInstance) ⊔
  (⨆ τ ∈ {τ : Fin M.T | τ < t}, ⨆ i : Ir, ⨆ j : J, ⨆ k : K,
    MeasurableSpace.comap (inst.reward τ i j k) inferInstance) ⊔
  (⨆ τ ∈ {τ : Fin M.T | τ < t}, ⨆ i : Ic, ⨆ j : J, ⨆ k : K,
    MeasurableSpace.comap (inst.usage τ i j k) inferInstance) ⊔
  (⨆ τ ∈ {τ : Fin M.T | τ < t}, ⨆ i : Ic,
    MeasurableSpace.comap (fun ω ↦ min (inst.duration τ i ω) (t.val - τ.val + 1)) inferInstance)

theorem causalObsSigma_def {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (t : Fin M.T) :
    causalObsSigma inst t =
      (⨆ τ ∈ {τ : Fin M.T | τ ≤ t}, MeasurableSpace.comap (inst.arrival τ) inferInstance) ⊔
      (⨆ τ ∈ {τ : Fin M.T | τ < t}, ⨆ i : Ir, ⨆ j : J, ⨆ k : K,
        MeasurableSpace.comap (inst.reward τ i j k) inferInstance) ⊔
      (⨆ τ ∈ {τ : Fin M.T | τ < t}, ⨆ i : Ic, ⨆ j : J, ⨆ k : K,
        MeasurableSpace.comap (inst.usage τ i j k) inferInstance) ⊔
      (⨆ τ ∈ {τ : Fin M.T | τ < t}, ⨆ i : Ic,
        MeasurableSpace.comap
          (fun ω ↦ min (inst.duration τ i ω) (t.val - τ.val + 1)) inferInstance) := by rfl

lemma causalObsSigma_le_instSigma {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (t : Fin M.T) :
    causalObsSigma inst t ≤ instSigma inst := by
  rw [causalObsSigma_def, instSigma_def]
  refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
  · refine iSup₂_le fun τ _ ↦ ?_
    exact (le_iSup (fun t' ↦ MeasurableSpace.comap (inst.arrival t') inferInstance) τ).trans
      (le_sup_left.trans (le_sup_left.trans le_sup_left))
  · refine iSup₂_le fun τ _ ↦ iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun k ↦ ?_
    have h1 : MeasurableSpace.comap (inst.reward τ i j k) inferInstance ≤
        ⨆ t' : Fin M.T, ⨆ i' : Ir, ⨆ j' : J, ⨆ k' : K,
          MeasurableSpace.comap (inst.reward t' i' j' k') inferInstance :=
      le_iSup_of_le τ (le_iSup_of_le i (le_iSup_of_le j
        (le_iSup (fun k' ↦ MeasurableSpace.comap (inst.reward τ i j k') inferInstance) k)))
    exact h1.trans (le_sup_right.trans (le_sup_left.trans le_sup_left))
  · refine iSup₂_le fun τ _ ↦ iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun k ↦ ?_
    have h1 : MeasurableSpace.comap (inst.usage τ i j k) inferInstance ≤
        ⨆ t' : Fin M.T, ⨆ i' : Ic, ⨆ j' : J, ⨆ k' : K,
          MeasurableSpace.comap (inst.usage t' i' j' k') inferInstance :=
      le_iSup_of_le τ (le_iSup_of_le i (le_iSup_of_le j
        (le_iSup (fun k' ↦ MeasurableSpace.comap (inst.usage τ i j k') inferInstance) k)))
    exact h1.trans (le_sup_right.trans le_sup_left)
  · refine iSup₂_le fun τ _ ↦ iSup_le fun i ↦ ?_
    have hcomp :
        MeasurableSpace.comap (fun ω ↦ min (inst.duration τ i ω) (t.val - τ.val + 1))
          inferInstance ≤ MeasurableSpace.comap (inst.duration τ i) inferInstance := by
      have hm : Measurable (fun d : ℕ ↦ min d (t.val - τ.val + 1)) := measurable_from_top
      exact Measurable.comap_le (hm.comp (Measurable.of_comap_le le_rfl))
    have h1 : MeasurableSpace.comap (inst.duration τ i) inferInstance ≤
        ⨆ t' : Fin M.T, ⨆ i' : Ic, MeasurableSpace.comap (inst.duration t' i') inferInstance :=
      le_iSup_of_le τ
        (le_iSup (fun i' ↦ MeasurableSpace.comap (inst.duration τ i') inferInstance) i)
    exact hcomp.trans (h1.trans le_sup_right)

lemma causalObsSigma_mono {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) {t₁ t₂ : Fin M.T} (hle : t₁ ≤ t₂) :
    causalObsSigma inst t₁ ≤ causalObsSigma inst t₂ := by
  rw [causalObsSigma_def, causalObsSigma_def]
  refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
  · refine iSup₂_le fun τ hτ ↦ ?_
    have hτ' : τ ≤ t₁ := hτ
    have hτ2 : τ ≤ t₂ := le_trans hτ' hle
    have h1 : MeasurableSpace.comap (inst.arrival τ) inferInstance ≤
        ⨆ τ' ∈ {τ' : Fin M.T | τ' ≤ t₂}, MeasurableSpace.comap (inst.arrival τ') inferInstance :=
      le_iSup₂ (f := fun τ' (_ : τ' ≤ t₂) ↦
        MeasurableSpace.comap (inst.arrival τ') inferInstance) τ hτ2
    exact h1.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
  · refine iSup₂_le fun τ hτ ↦ iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun k ↦ ?_
    have hτ' : τ < t₁ := hτ
    have hτ2 : τ < t₂ := lt_of_lt_of_le hτ' hle
    have h1 : MeasurableSpace.comap (inst.reward τ i j k) inferInstance ≤
        ⨆ τ' ∈ {τ' : Fin M.T | τ' < t₂}, ⨆ i' : Ir, ⨆ j' : J, ⨆ k' : K,
          MeasurableSpace.comap (inst.reward τ' i' j' k') inferInstance :=
      le_iSup₂_of_le τ hτ2 (le_iSup_of_le i (le_iSup_of_le j
        (le_iSup (fun k' ↦ MeasurableSpace.comap (inst.reward τ i j k') inferInstance) k)))
    exact h1.trans (le_sup_right.trans (le_sup_left.trans le_sup_left))
  · refine iSup₂_le fun τ hτ ↦ iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun k ↦ ?_
    have hτ' : τ < t₁ := hτ
    have hτ2 : τ < t₂ := lt_of_lt_of_le hτ' hle
    have h1 : MeasurableSpace.comap (inst.usage τ i j k) inferInstance ≤
        ⨆ τ' ∈ {τ' : Fin M.T | τ' < t₂}, ⨆ i' : Ic, ⨆ j' : J, ⨆ k' : K,
          MeasurableSpace.comap (inst.usage τ' i' j' k') inferInstance :=
      le_iSup₂_of_le τ hτ2 (le_iSup_of_le i (le_iSup_of_le j
        (le_iSup (fun k' ↦ MeasurableSpace.comap (inst.usage τ i j k') inferInstance) k)))
    exact h1.trans (le_sup_right.trans le_sup_left)
  · refine iSup₂_le fun τ hτ ↦ iSup_le fun i ↦ ?_
    have hτ' : τ < t₁ := hτ
    have hτ2 : τ < t₂ := lt_of_lt_of_le hτ' hle
    have hcap : t₁.val - τ.val + 1 ≤ t₂.val - τ.val + 1 := by
      have : t₁.val ≤ t₂.val := hle
      omega
    have hfun : (fun ω ↦ min (inst.duration τ i ω) (t₁.val - τ.val + 1)) =
        (fun d : ℕ ↦ min d (t₁.val - τ.val + 1)) ∘
          (fun ω ↦ min (inst.duration τ i ω) (t₂.val - τ.val + 1)) := by
      ext ω
      simp only [Function.comp_apply, min_assoc, min_eq_right hcap]
    have hm : Measurable (fun d : ℕ ↦ min d (t₁.val - τ.val + 1)) := measurable_from_top
    have hcomp :
        MeasurableSpace.comap (fun ω ↦ min (inst.duration τ i ω) (t₁.val - τ.val + 1))
          inferInstance ≤
          MeasurableSpace.comap
            (fun ω ↦ min (inst.duration τ i ω) (t₂.val - τ.val + 1)) inferInstance := by
      rw [hfun]
      exact Measurable.comap_le (hm.comp (Measurable.of_comap_le le_rfl))
    have h1 :
        MeasurableSpace.comap (fun ω ↦ min (inst.duration τ i ω) (t₂.val - τ.val + 1))
          inferInstance ≤
          ⨆ τ' ∈ {τ' : Fin M.T | τ' < t₂}, ⨆ i' : Ic,
            MeasurableSpace.comap
              (fun ω ↦ min (inst.duration τ' i' ω) (t₂.val - τ'.val + 1)) inferInstance :=
      le_iSup₂_of_le τ hτ2 (le_iSup (fun i' ↦
        MeasurableSpace.comap
          (fun ω ↦ min (inst.duration τ i' ω) (t₂.val - τ.val + 1)) inferInstance) i)
    exact hcomp.trans (h1.trans le_sup_right)

lemma measurable_arrival_causalObs {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) {τ t : Fin M.T} (h : τ ≤ t) :
    Measurable[causalObsSigma inst t] (inst.arrival τ) := by
  rw [causalObsSigma_def]
  have h1 : MeasurableSpace.comap (inst.arrival τ) inferInstance ≤
      ⨆ τ' ∈ {τ' : Fin M.T | τ' ≤ t}, MeasurableSpace.comap (inst.arrival τ') inferInstance :=
    le_iSup₂ (f := fun τ' (_ : τ' ≤ t) ↦
      MeasurableSpace.comap (inst.arrival τ') inferInstance) τ h
  exact Measurable.of_comap_le (h1.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))

lemma measurable_reward_causalObs {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) {τ t : Fin M.T} (h : τ < t)
    (i : Ir) (j : J) (k : K) :
    Measurable[causalObsSigma inst t] (inst.reward τ i j k) := by
  rw [causalObsSigma_def]
  have h1 : MeasurableSpace.comap (inst.reward τ i j k) inferInstance ≤
      ⨆ τ' ∈ {τ' : Fin M.T | τ' < t}, ⨆ i' : Ir, ⨆ j' : J, ⨆ k' : K,
        MeasurableSpace.comap (inst.reward τ' i' j' k') inferInstance :=
    le_iSup₂_of_le τ h (le_iSup_of_le i (le_iSup_of_le j
      (le_iSup (fun k' ↦ MeasurableSpace.comap (inst.reward τ i j k') inferInstance) k)))
  exact Measurable.of_comap_le (h1.trans (le_sup_right.trans (le_sup_left.trans le_sup_left)))

lemma measurable_usage_causalObs {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) {τ t : Fin M.T} (h : τ < t)
    (i : Ic) (j : J) (k : K) :
    Measurable[causalObsSigma inst t] (inst.usage τ i j k) := by
  rw [causalObsSigma_def]
  have h1 : MeasurableSpace.comap (inst.usage τ i j k) inferInstance ≤
      ⨆ τ' ∈ {τ' : Fin M.T | τ' < t}, ⨆ i' : Ic, ⨆ j' : J, ⨆ k' : K,
        MeasurableSpace.comap (inst.usage τ' i' j' k') inferInstance :=
    le_iSup₂_of_le τ h (le_iSup_of_le i (le_iSup_of_le j
      (le_iSup (fun k' ↦ MeasurableSpace.comap (inst.usage τ i j k') inferInstance) k)))
  exact Measurable.of_comap_le (h1.trans (le_sup_right.trans le_sup_left))

lemma measurable_censoredDuration_causalObs {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) {τ t : Fin M.T} (h : τ < t)
    (i : Ic) :
    Measurable[causalObsSigma inst t]
      (fun ω ↦ min (inst.duration τ i ω) (t.val - τ.val + 1)) := by
  rw [causalObsSigma_def]
  have h1 :
      MeasurableSpace.comap (fun ω ↦ min (inst.duration τ i ω) (t.val - τ.val + 1))
        inferInstance ≤
        ⨆ τ' ∈ {τ' : Fin M.T | τ' < t}, ⨆ i' : Ic,
          MeasurableSpace.comap
            (fun ω ↦ min (inst.duration τ' i' ω) (t.val - τ'.val + 1)) inferInstance :=
    le_iSup₂_of_le τ h (le_iSup (fun i' ↦
      MeasurableSpace.comap
        (fun ω ↦ min (inst.duration τ i' ω) (t.val - τ.val + 1)) inferInstance) i)
  exact Measurable.of_comap_le (h1.trans le_sup_right)

lemma measurableSet_duration_le_causalObs {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) {τ t : Fin M.T} (h : τ < t)
    (i : Ic) :
    MeasurableSet[causalObsSigma inst t] {ω | t.val - τ.val + 1 ≤ inst.duration τ i ω} := by
  have heq : {ω | t.val - τ.val + 1 ≤ inst.duration τ i ω} =
      (fun ω ↦ min (inst.duration τ i ω) (t.val - τ.val + 1)) ⁻¹' Set.Ici (t.val - τ.val + 1) := by
    ext ω
    simp [le_min_iff]
  rw [heq]
  exact (measurable_censoredDuration_causalObs inst h i) measurableSet_Ici

/-- Non-anticipatory online allocation policy `X^\pi_k(t) \in \{0, 1\}`.
At each time step `t`, the binary action indicator `X t` is measurable with respect to the causal
observation `\sigma`-algebra `causalObsSigma inst t` combined with external randomization
`randSigma t` independent of the entire problem realization `instSigma inst`. -/
structure NonAnticipatoryPolicy {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) where
  /-- Binary action indicator `X^\pi_k(t) \in \{0, 1\}` at time `t` and action `k`. -/
  X : Fin M.T → Ω → K → ℝ
  /-- External policy randomization `\sigma`-algebra available at step `t`. -/
  randSigma : Fin M.T → MeasurableSpace Ω
  rand_le : ∀ t, randSigma t ≤ ‹MeasurableSpace Ω›
  rand_indep : ∀ t, Indep (randSigma t) (instSigma inst) P
  X_causal : ∀ t k, Measurable[causalObsSigma inst t ⊔ randSigma t] (fun ω ↦ X t ω k)
  X_meas : ∀ t k, Measurable (fun ω ↦ X t ω k)
  X_binary : ∀ t ω k, X t ω k = 0 ∨ X t ω k = 1
  X_sum_one : ∀ t ω, ∑ k : K, X t ω k = 1
  nonanticipatory_usage : ∀ (t : Fin M.T) (i : Ic) (j : J) (k : K),
    IndepFun (fun ω ↦ (inst.duration t i ω, inst.usage t i j k ω))
      (fun ω ↦ (inst.arrival t ω, X t ω k)) P
  nonanticipatory_reward : ∀ (t : Fin M.T) (i : Ir) (j : J) (k : K),
    IndepFun (inst.reward t i j k) (fun ω ↦ (inst.arrival t ω, X t ω k)) P


/-- Capacity feasibility (`\eqref{oeq:res_cons}`) of a policy in `(IP-C)`. -/
def IsIPCFeasible {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (π : NonAnticipatoryPolicy inst) : Prop :=
  ∀ (i : Ic) (t : Fin M.T), ∀ᵐ ω ∂P,
    ∑ τ ∈ Finset.univ.filter (· ≤ t), ∑ k : K,
      (if t.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
        inst.usage τ i (inst.arrival τ ω) k ω * π.X τ ω k ≤ M.c i

lemma isIPCFeasible_def {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (π : NonAnticipatoryPolicy inst) :
    IsIPCFeasible inst π =
      (∀ (i : Ic) (t : Fin M.T), ∀ᵐ ω ∂P,
        ∑ τ ∈ Finset.univ.filter (· ≤ t), ∑ k : K,
          (if t.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
            inst.usage τ i (inst.arrival τ ω) k ω * π.X τ ω k ≤ M.c i) := by rfl

lemma isIPCFeasible_iff {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} {inst : StochasticInstance M Ω P} {π : NonAnticipatoryPolicy inst} :
    IsIPCFeasible inst π ↔
      ∀ (i : Ic) (t : Fin M.T), ∀ᵐ ω ∂P,
        ∑ τ ∈ Finset.univ.filter (· ≤ t), ∑ k : K,
          (if t.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
            inst.usage τ i (inst.arrival τ ω) k ω * π.X τ ω k ≤ M.c i := by exact Iff.rfl

/-- Expected max-min objective `\mathbb{E}[\hat{\lambda}^\pi]` of a policy in `(IP-C)`. -/
noncomputable def ipcObj [Nonempty Ir] {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (π : NonAnticipatoryPolicy inst) : ℝ :=
  (∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun i : Ir ↦
    ∑ t : Fin M.T, ∑ k : K,
      inst.reward t i (inst.arrival t ω) k ω * π.X t ω k) ∂P) / (M.T : ℝ)

lemma ipcObj_def [Nonempty Ir] {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} (inst : StochasticInstance M Ω P) (π : NonAnticipatoryPolicy inst) :
    ipcObj inst π =
      (∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun i : Ir ↦
        ∑ t : Fin M.T, ∑ k : K,
          inst.reward t i (inst.arrival t ω) k ω * π.X t ω k) ∂P) / (M.T : ℝ) := by rfl

private lemma x_nonneg_and_le_one {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} {inst : StochasticInstance M Ω P} (π : NonAnticipatoryPolicy inst)
    (t : Fin M.T) (ω : Ω) (k : K) :
    0 ≤ π.X t ω k ∧ π.X t ω k ≤ 1 := by
  rcases π.X_binary t ω k with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hsum, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measurable_finset_inf'_real {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.inf' hs (fun i ↦ f i ω)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have heq : (fun ω ↦ (Finset.cons a s ha).inf' ⟨a, Finset.mem_cons_self a s⟩ (fun i ↦ f i ω)) =
        fun ω ↦ min (f a ω) (s.inf' hs (fun i ↦ f i ω)) := by
      ext ω; exact Finset.inf'_cons hs (fun i ↦ f i ω)
    rw [heq]
    exact (hf a (Finset.mem_cons_self a s)).min
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integrable_indicator_arrival_X
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (π : NonAnticipatoryPolicy inst)
    (j : J) (k : K) (t : Fin M.T) :
    Integrable (Set.indicator {ω | inst.arrival t ω = j} (fun ω ↦ π.X t ω k)) P := by
  have hP : IsProbabilityMeasure P := inst.hP
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  · exact ((π.X_meas t k).indicator
      (inst.arrival_meas t (measurableSet_singleton j))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg
      (Set.indicator_nonneg (fun ω _ ↦ (x_nonneg_and_le_one π t ω k).1) ω)]
    exact Set.indicator_le' (fun ω _ ↦ (x_nonneg_and_le_one π t ω k).2)
      (fun _ _ ↦ zero_le_one) ω

private lemma integrable_step_usage
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (π : NonAnticipatoryPolicy inst)
    (i : Ic) (t τ : Fin M.T) (k : K) :
    Integrable (fun ω ↦
      (if t.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
        inst.usage τ i (inst.arrival τ ω) k ω * π.X τ ω k) P := by
  have hP : IsProbabilityMeasure P := inst.hP
  refine Integrable.of_bound ?_ M.aMax (Filter.Eventually.of_forall fun ω ↦ ?_)
  · have hdur : Measurable (fun ω ↦
        if t.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_Ici.preimage (inst.duration_meas τ i))
        measurable_const measurable_const
    have husg : Measurable (fun ω ↦ inst.usage τ i (inst.arrival τ ω) k ω) := by
      have hpair : Measurable (fun p : J × Ω ↦ inst.usage τ i p.1 k p.2) :=
        measurable_from_prod_countable_right fun j ↦ inst.usage_meas τ i j k
      exact hpair.comp ((inst.arrival_meas τ).prodMk measurable_id)
    exact ((hdur.mul husg).mul (π.X_meas τ k)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg]
    · have h1 : (if t.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      have h0a : 0 ≤ (if t.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have h2 := inst.usage_bounds τ i (inst.arrival τ ω) k ω
      have h3 := x_nonneg_and_le_one π τ ω k
      exact mul_le_of_le_one_right (mul_nonneg h0a h2.1) h3.2 |>.trans
        (mul_le_of_le_one_left h2.1 h1 |>.trans h2.2)
    · refine mul_nonneg (mul_nonneg ?_ (inst.usage_bounds τ i _ k ω).1)
        (x_nonneg_and_le_one π τ ω k).1
      split_ifs <;> norm_num

private lemma integrable_step_reward
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (π : NonAnticipatoryPolicy inst)
    (i : Ir) (t : Fin M.T) (k : K) :
    Integrable (fun ω ↦ inst.reward t i (inst.arrival t ω) k ω * π.X t ω k) P := by
  have hP : IsProbabilityMeasure P := inst.hP
  refine Integrable.of_bound ?_ M.wMax (Filter.Eventually.of_forall fun ω ↦ ?_)
  · have hrew : Measurable (fun ω ↦ inst.reward t i (inst.arrival t ω) k ω) := by
      have hpair : Measurable (fun p : J × Ω ↦ inst.reward t i p.1 k p.2) :=
        measurable_from_prod_countable_right fun j ↦ inst.reward_meas t i j k
      exact hpair.comp ((inst.arrival_meas t).prodMk measurable_id)
    exact (hrew.mul (π.X_meas t k)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg]
    · have h1 := inst.reward_bounds t i (inst.arrival t ω) k ω
      have h2 := x_nonneg_and_le_one π t ω k
      exact (mul_le_of_le_one_right h1.1 h2.2).trans h1.2
    · exact mul_nonneg (inst.reward_bounds t i _ k ω).1 (x_nonneg_and_le_one π t ω k).1

/-- **Lemma 2.1**: the optimal objective value `\lambda^*` of `(LP-E)` upper
bounds the expected reward `\mathbb{E}[\hat{\lambda}^\pi]` of any `(IP-C)`-feasible
non-anticipatory policy `\pi`. -/
theorem expected_ipcObj_le_lpeOptVal [Nonempty Ir]
    {M : ReusableResourceModel Ir Ic J K} {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J] {P : Measure Ω}
    (inst : StochasticInstance M Ω P) (π : NonAnticipatoryPolicy inst)
    (hfeas : IsIPCFeasible inst π) :
    ipcObj inst π ≤ lpeOptVal M := by
  have hP : IsProbabilityMeasure P := inst.hP
  classical
  let mX (j : J) (k : K) (t : Fin M.T) : ℝ :=
    ∫ ω, Set.indicator {ω | inst.arrival t ω = j} (fun ω ↦ π.X t ω k) ω ∂P
  let y (j : J) (k : K) (t : Fin M.T) : ℝ :=
    if M.p j = 0 then 0 else mX j k t / M.p j
  have hmX_nonneg : ∀ j k t, 0 ≤ mX j k t := fun j k t ↦
    integral_nonneg fun ω ↦
      Set.indicator_nonneg (fun ω _ ↦ (x_nonneg_and_le_one π t ω k).1) ω
  have hmX_le_p : ∀ j k t, mX j k t ≤ M.p j := by
    intro j k t
    have h1 : mX j k t ≤
        ∫ ω, Set.indicator (inst.arrival t ⁻¹' {j}) (fun _ ↦ (1 : ℝ)) ω ∂P := by
      refine integral_mono (integrable_indicator_arrival_X inst π j k t)
        ((integrable_const (1 : ℝ)).indicator
          (inst.arrival_meas t (measurableSet_singleton j))) (fun ω ↦ ?_)
      by_cases hω : ω ∈ inst.arrival t ⁻¹' {j}
      · have hω' : ω ∈ {ω' | inst.arrival t ω' = j} := hω
        simp [Set.indicator_of_mem hω, Set.indicator_of_mem hω',
          (x_nonneg_and_le_one π t ω k).2]
      · have hω' : ω ∉ {ω' | inst.arrival t ω' = j} := hω
        simp [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω']
    rw [integral_indicator_const (1 : ℝ) (inst.arrival_meas t (measurableSet_singleton j)),
      smul_eq_mul, mul_one] at h1
    simpa [Set.preimage, inst.arrival_law t j] using h1
  have hy_nonneg : ∀ j k t, 0 ≤ y j k t := by
    intro j k t
    dsimp only [y]
    split_ifs with hp0
    · exact le_rfl
    · exact div_nonneg (hmX_nonneg j k t) (M.hp.nonneg j)
  have hp_mul_y : ∀ j k t, M.p j * y j k t = mX j k t := by
    intro j k t
    dsimp only [y]
    split_ifs with hp0
    · simp only [hp0, zero_mul]
      have h0 := hmX_le_p j k t
      rw [hp0] at h0
      linarith [hmX_nonneg j k t]
    · exact mul_div_cancel₀ _ hp0
  have hy_sum_le_one : ∀ j t, ∑ k : K, y j k t ≤ 1 := by
    intro j t
    dsimp only [y]
    split_ifs with hp0
    · simp
    · rw [← Finset.sum_div, div_le_one (lt_of_le_of_ne (M.hp.nonneg j) (Ne.symm hp0))]
      have hsum : ∑ k : K, mX j k t =
          ∫ ω, Set.indicator (inst.arrival t ⁻¹' {j}) (fun _ ↦ (1 : ℝ)) ω ∂P := by
        rw [← integral_finset_sum_real Finset.univ
          fun k _ ↦ integrable_indicator_arrival_X inst π j k t]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        by_cases hω : inst.arrival t ω = j
        · have hmem : ω ∈ inst.arrival t ⁻¹' {j} := hω
          have hmem' : ω ∈ {ω' | inst.arrival t ω' = j} := hω
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', π.X_sum_one t ω]
        · have hmem : ω ∉ inst.arrival t ⁻¹' {j} := hω
          have hmem' : ω ∉ {ω' | inst.arrival t ω' = j} := hω
          simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
      rw [hsum, integral_indicator_const (1 : ℝ) (inst.arrival_meas t (measurableSet_singleton j)),
        smul_eq_mul, mul_one]
      simp [Set.preimage, inst.arrival_law t j]
  have h_usage_decouple : ∀ (i : Ic) (t τ : Fin M.T) (k : K),
      ∫ ω, (if t.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
        inst.usage τ i (inst.arrival τ ω) k ω * π.X τ ω k ∂P =
      ∑ j : J, M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k * y j k τ := by
    intro i t τ k
    have hsplit : (fun ω ↦ (if t.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
        inst.usage τ i (inst.arrival τ ω) k ω * π.X τ ω k) =
        fun ω ↦ ∑ j : J,
          ((if t.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
            inst.usage τ i j k ω) *
          Set.indicator {ω' | inst.arrival τ ω' = j} (fun ω' ↦ π.X τ ω' k) ω := by
      ext ω
      rw [Finset.sum_eq_single (inst.arrival τ ω)]
      · simp
      · intro j _ hj
        have hnot : ω ∉ {ω' | inst.arrival τ ω' = j} := by
          simp [Ne.symm hj]
        simp [Set.indicator_of_notMem hnot]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsplit, integral_finset_sum_real Finset.univ]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      let f : ℕ × ℝ → ℝ := fun p ↦ (if t.val - τ.val + 1 ≤ p.1 then 1 else 0) * p.2
      let g : J × ℝ → ℝ := fun p ↦ if p.1 = j then p.2 else 0
      have hf_meas : Measurable f :=
        (Measurable.ite (measurableSet_Ici.preimage measurable_fst)
          measurable_const measurable_const).mul measurable_snd
      have hg_meas : Measurable g :=
        Measurable.ite (measurableSet_singleton j |>.preimage measurable_fst)
          measurable_snd measurable_const
      have hind := (π.nonanticipatory_usage τ i j k).comp hf_meas hg_meas
      have hprod := hind.integral_mul_eq_mul_integral
        (hf_meas.comp ((inst.duration_meas τ i).prodMk
          (inst.usage_meas τ i j k))).aestronglyMeasurable
        (hg_meas.comp ((inst.arrival_meas τ).prodMk (π.X_meas τ k))).aestronglyMeasurable
      have hfg_eq : (fun ω ↦ ((if t.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
          inst.usage τ i j k ω) *
          Set.indicator {ω' | inst.arrival τ ω' = j} (fun ω' ↦ π.X τ ω' k) ω) =
          (f ∘ fun ω ↦ (inst.duration τ i ω, inst.usage τ i j k ω)) *
          (g ∘ fun ω ↦ (inst.arrival τ ω, π.X τ ω k)) := by
        ext ω
        simp only [f, g, Function.comp_apply, Pi.mul_apply, Set.indicator, Set.mem_ofPred_eq]
      rw [hfg_eq, hprod]
      have hg_int : ∫ ω, (g ∘ fun ω ↦ (inst.arrival τ ω, π.X τ ω k)) ω ∂P = mX j k τ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        simp [g, Set.indicator]
      have hdur_usg : ∫ ω, (f ∘ fun ω ↦ (inst.duration τ i ω, inst.usage τ i j k ω)) ω ∂P =
          M.tailProb i (t.val - τ.val + 1) * M.a i j k := by
        let f1 : ℕ → ℝ := fun d ↦ if t.val - τ.val + 1 ≤ d then 1 else 0
        have hf1_meas : Measurable f1 :=
          Measurable.ite measurableSet_Ici measurable_const measurable_const
        have hind2 := (inst.duration_indep_usage τ i j k).comp hf1_meas measurable_id
        have hprod2 := hind2.integral_mul_eq_mul_integral
          (hf1_meas.comp (inst.duration_meas τ i)).aestronglyMeasurable
          (inst.usage_meas τ i j k).aestronglyMeasurable
        have hf_eq2 : (f ∘ fun ω ↦ (inst.duration τ i ω, inst.usage τ i j k ω)) =
            (f1 ∘ inst.duration τ i) * (id ∘ inst.usage τ i j k) := rfl
        rw [hf_eq2, hprod2]
        have hf1_int : ∫ ω, (f1 ∘ inst.duration τ i) ω ∂P = M.tailProb i (t.val - τ.val + 1) := by
          have hset : (f1 ∘ inst.duration τ i) =
              Set.indicator (inst.duration τ i ⁻¹' Set.Ici (t.val - τ.val + 1))
                (fun _ ↦ (1 : ℝ)) := by
            ext ω
            simp [f1, Set.indicator]
          rw [hset, integral_indicator_const (1 : ℝ)
            (measurableSet_Ici.preimage (inst.duration_meas τ i)),
            smul_eq_mul, mul_one]
          exact inst.duration_tail τ i (t.val - τ.val + 1)
        rw [hf1_int, Function.id_comp, inst.usage_mean]
      rw [hdur_usg, hg_int, ← hp_mul_y]
      ring
    · intro j _
      refine Integrable.of_bound ?_ M.aMax (Filter.Eventually.of_forall fun ω ↦ ?_)
      · have hdur : Measurable (fun ω ↦
            if t.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) :=
          Measurable.ite (measurableSet_Ici.preimage (inst.duration_meas τ i))
            measurable_const measurable_const
        have hindic : Measurable
            (Set.indicator {ω' | inst.arrival τ ω' = j} (fun ω' ↦ π.X τ ω' k)) :=
          (π.X_meas τ k).indicator (inst.arrival_meas τ (measurableSet_singleton j))
        exact ((hdur.mul (inst.usage_meas τ i j k)).mul hindic).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg]
        · have h1 : (if t.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) ≤ 1 := by
            split_ifs <;> norm_num
          have h0a : 0 ≤ (if t.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num
          have h2 := inst.usage_bounds τ i j k ω
          have h3 : Set.indicator {ω' | inst.arrival τ ω' = j} (fun ω' ↦ π.X τ ω' k) ω ≤ 1 :=
            Set.indicator_le' (fun ω _ ↦ (x_nonneg_and_le_one π τ ω k).2)
              (fun _ _ ↦ zero_le_one) ω
          exact mul_le_of_le_one_right (mul_nonneg h0a h2.1) h3 |>.trans
            (mul_le_of_le_one_left h2.1 h1 |>.trans h2.2)
        · refine mul_nonneg (mul_nonneg ?_ (inst.usage_bounds τ i j k ω).1)
            (Set.indicator_nonneg (fun ω _ ↦ (x_nonneg_and_le_one π τ ω k).1) ω)
          split_ifs <;> norm_num
  have h_reward_decouple : ∀ (i : Ir) (t : Fin M.T) (k : K),
      ∫ ω, inst.reward t i (inst.arrival t ω) k ω * π.X t ω k ∂P =
      ∑ j : J, M.p j * M.w i j k * y j k t := by
    intro i t k
    have hsplit : (fun ω ↦ inst.reward t i (inst.arrival t ω) k ω * π.X t ω k) =
        fun ω ↦ ∑ j : J, inst.reward t i j k ω *
          Set.indicator {ω' | inst.arrival t ω' = j} (fun ω' ↦ π.X t ω' k) ω := by
      ext ω
      rw [Finset.sum_eq_single (inst.arrival t ω)]
      · simp
      · intro j _ hj
        have hnot : ω ∉ {ω' | inst.arrival t ω' = j} := by
          simp [Ne.symm hj]
        simp [Set.indicator_of_notMem hnot]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsplit, integral_finset_sum_real Finset.univ]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      let g : J × ℝ → ℝ := fun p ↦ if p.1 = j then p.2 else 0
      have hg_meas : Measurable g :=
        Measurable.ite (measurableSet_singleton j |>.preimage measurable_fst)
          measurable_snd measurable_const
      have hind := (π.nonanticipatory_reward t i j k).comp measurable_id hg_meas
      have hprod := hind.integral_mul_eq_mul_integral
        (inst.reward_meas t i j k).aestronglyMeasurable
        (hg_meas.comp ((inst.arrival_meas t).prodMk (π.X_meas t k))).aestronglyMeasurable
      have hfg_eq : (fun ω ↦ inst.reward t i j k ω *
          Set.indicator {ω' | inst.arrival t ω' = j} (fun ω' ↦ π.X t ω' k) ω) =
          (id ∘ inst.reward t i j k) * (g ∘ fun ω ↦ (inst.arrival t ω, π.X t ω k)) := by
        ext ω
        simp only [g, Function.comp_apply, id_eq, Pi.mul_apply, Set.indicator, Set.mem_ofPred_eq]
      rw [hfg_eq, hprod]
      have hg_int : ∫ ω, (g ∘ fun ω ↦ (inst.arrival t ω, π.X t ω k)) ω ∂P = mX j k t := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        simp [g, Set.indicator]
      rw [Function.id_comp, inst.reward_mean, hg_int, ← hp_mul_y]
      ring
    · intro j _
      refine Integrable.of_bound ?_ M.wMax (Filter.Eventually.of_forall fun ω ↦ ?_)
      · exact ((inst.reward_meas t i j k).mul
          ((π.X_meas t k).indicator
            (inst.arrival_meas t (measurableSet_singleton j)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg]
        · have h1 := inst.reward_bounds t i j k ω
          have h2 : Set.indicator {ω' | inst.arrival t ω' = j} (fun ω' ↦ π.X t ω' k) ω ≤ 1 :=
            Set.indicator_le' (fun ω _ ↦ (x_nonneg_and_le_one π t ω k).2)
              (fun _ _ ↦ zero_le_one) ω
          exact (mul_le_of_le_one_right h1.1 h2).trans h1.2
        · exact mul_nonneg (inst.reward_bounds t i j k ω).1
            (Set.indicator_nonneg (fun ω _ ↦ (x_nonneg_and_le_one π t ω k).1) ω)
  have hlpe_feas : IsLPEFeasible M y (ipcObj inst π) := by
    refine ⟨fun i ↦ ?_, fun i t ↦ ?_, hy_sum_le_one, hy_nonneg⟩
    · have hT_ne : (M.T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr M.hT.ne'
      have hmul : (M.T : ℝ) * ipcObj inst π =
          ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun i' : Ir ↦
            ∑ t : Fin M.T, ∑ k : K, inst.reward t i' (inst.arrival t ω) k ω * π.X t ω k) ∂P := by
        simp only [ipcObj, mul_div_cancel₀ _ hT_ne]
      rw [hmul]
      have hinf_int : Integrable (fun ω ↦
          Finset.univ.inf' Finset.univ_nonempty fun i' : Ir ↦
            ∑ t : Fin M.T, ∑ k : K, inst.reward t i' (inst.arrival t ω) k ω * π.X t ω k) P := by
        refine Integrable.of_bound ?_ ((M.T : ℝ) * M.wMax) (Filter.Eventually.of_forall fun ω ↦ ?_)
        · have hterm : ∀ i' ∈ (Finset.univ : Finset Ir), Measurable (fun ω ↦
              ∑ t : Fin M.T, ∑ k : K, inst.reward t i' (inst.arrival t ω) k ω * π.X t ω k) := by
            intro i' _
            refine Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun k _ ↦ ?_
            have hpair : Measurable (fun p : J × Ω ↦ inst.reward t i' p.1 k p.2) :=
              measurable_from_prod_countable_right fun j ↦ inst.reward_meas t i' j k
            exact (hpair.comp ((inst.arrival_meas t).prodMk measurable_id)).mul (π.X_meas t k)
          exact (measurable_finset_inf'_real Finset.univ Finset.univ_nonempty
            hterm).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg]
          · obtain ⟨i₀⟩ := ‹Nonempty Ir›
            refine (Finset.inf'_le _ (Finset.mem_univ i₀)).trans ?_
            calc ∑ t : Fin M.T, ∑ k : K, inst.reward t i₀ (inst.arrival t ω) k ω * π.X t ω k
                ≤ ∑ _t : Fin M.T, ∑ k : K, M.wMax * π.X _t ω k := by
                  refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
                  exact mul_le_mul_of_nonneg_right (inst.reward_bounds t i₀ _ k ω).2
                    (x_nonneg_and_le_one π t ω k).1
              _ = ∑ t : Fin M.T, M.wMax * ∑ k : K, π.X t ω k := by
                  simp [← Finset.mul_sum]
              _ = (M.T : ℝ) * M.wMax := by simp [π.X_sum_one]
          · rw [Finset.le_inf'_iff]
            intro i' _
            exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k _ ↦
              mul_nonneg (inst.reward_bounds t i' _ k ω).1 (x_nonneg_and_le_one π t ω k).1
      have hterm_int : Integrable (fun ω ↦
          ∑ t : Fin M.T, ∑ k : K, inst.reward t i (inst.arrival t ω) k ω * π.X t ω k) P :=
        integrable_finset_sum_real _ fun t _ ↦ integrable_finset_sum_real _ fun k _ ↦
          integrable_step_reward inst π i t k
      calc ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun i' : Ir ↦
              ∑ t : Fin M.T, ∑ k : K, inst.reward t i' (inst.arrival t ω) k ω * π.X t ω k) ∂P
          ≤ ∫ ω, ∑ t : Fin M.T, ∑ k : K,
              inst.reward t i (inst.arrival t ω) k ω * π.X t ω k ∂P := by
            refine integral_mono hinf_int hterm_int fun ω ↦ ?_
            exact Finset.inf'_le _ (Finset.mem_univ i)
        _ = ∑ t : Fin M.T, ∑ k : K,
              ∫ ω, inst.reward t i (inst.arrival t ω) k ω * π.X t ω k ∂P := by
            rw [integral_finset_sum_real _ fun t _ ↦ integrable_finset_sum_real _ fun k _ ↦
              integrable_step_reward inst π i t k]
            exact Finset.sum_congr rfl fun t _ ↦
              integral_finset_sum_real _ fun k _ ↦ integrable_step_reward inst π i t k
        _ = ∑ t : Fin M.T, ∑ j : J, ∑ k : K, M.p j * M.w i j k * y j k t := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp_rw [h_reward_decouple i t]
            rw [Finset.sum_comm]
    · have hlhs_int : Integrable (fun ω ↦
          ∑ τ ∈ Finset.univ.filter (· ≤ t), ∑ k : K,
            (if t.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
              inst.usage τ i (inst.arrival τ ω) k ω * π.X τ ω k) P :=
        integrable_finset_sum_real _ fun τ _ ↦ integrable_finset_sum_real _ fun k _ ↦
          integrable_step_usage inst π i t τ k
      have hint_le : ∫ ω, (∑ τ ∈ Finset.univ.filter (· ≤ t), ∑ k : K,
            (if t.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
              inst.usage τ i (inst.arrival τ ω) k ω * π.X τ ω k) ∂P ≤ M.c i := by
        have hconst : ∫ _ : Ω, M.c i ∂P = M.c i := by simp
        rw [← hconst]
        exact integral_mono_ae hlhs_int (integrable_const _) (hfeas i t)
      rw [integral_finset_sum_real _ fun τ _ ↦ integrable_finset_sum_real _ fun k _ ↦
        integrable_step_usage inst π i t τ k] at hint_le
      calc ∑ τ ∈ Finset.univ.filter (· ≤ t), ∑ j : J, ∑ k : K,
              M.p j * M.tailProb i (t.val - τ.val + 1) * M.a i j k * y j k τ
          = ∑ τ ∈ Finset.univ.filter (· ≤ t), ∑ k : K,
              ∫ ω, (if t.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
                inst.usage τ i (inst.arrival τ ω) k ω * π.X τ ω k ∂P := by
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            simp_rw [h_usage_decouple i t τ]
            rw [Finset.sum_comm]
        _ = ∑ τ ∈ Finset.univ.filter (· ≤ t), ∫ ω, ∑ k : K,
              (if t.val - τ.val + 1 ≤ inst.duration τ i ω then (1 : ℝ) else 0) *
                inst.usage τ i (inst.arrival τ ω) k ω * π.X τ ω k ∂P := by
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            rw [← integral_finset_sum_real _ fun k _ ↦ integrable_step_usage inst π i t τ k]
        _ ≤ M.c i := hint_le
  exact le_lpeOptVal_of_isLPEFeasible M hlpe_feas

end StochasticAndIPC

end Papers.arxiv_2308_00281
