module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, Peng Guan, "Bayesian Learning for
   Dynamic Inference", arXiv:2301.00032 (v1), https://arxiv.org/abs/2301.00032. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00032.OnlineDefs

/-!
# Bellman Operators, Value Functions, and Loss-to-Go Definitions

This module defines the offline and online dynamic-programming $Q^*$- and $V^*$-recursions,
Bellman selector optimality predicates, the online augmented belief-observation transition kernel,
and the conditional expected loss-to-go functionals $V_{m,i}(\pi, x; \psi_m^n)$ and
$V_i(\pi, x; \psi^n)$ for `arXiv:2301.00032v1` (*Bayesian Learning for Dynamic Inference*,
Aolin Xu and Peng Guan).

## Main declarations

* `Papers.«arxiv-2301.00032».offlineOptQ`, `Papers.«arxiv-2301.00032».offlineOptV`, and
  `Papers.«arxiv-2301.00032».IsOfflineBellmanOptimal`: offline Bellman action-value and state-value
  functions $Q^*_{m,i}$, $V^*_{m,i}$, and round-wise $\arg\min$ optimality predicate.
* `Papers.«arxiv-2301.00032».offlineLossToGo`: conditional expected tail inference loss
  $V_{m,i}(\pi, x; \psi_m^n)$ of a Markov offline-learned strategy from round $i$ onward.
* `Papers.«arxiv-2301.00032».onlineBeliefNextKernel` and
  `Papers.«arxiv-2301.00032».onlineBeliefObsKernel`: Markov transition kernels for the online
  parameter belief $\pi_{i+1}$ and augmented state $(\pi_{i+1}, X_{i+1})$.
* `Papers.«arxiv-2301.00032».onlineOptQ`, `Papers.«arxiv-2301.00032».onlineOptV`,
  `Papers.«arxiv-2301.00032».IsOnlineBellmanOptimal`, and
  `Papers.«arxiv-2301.00032».onlineLossToGo`: online Bellman value functions $Q^*_i$, $V^*_i$,
  round-wise $\arg\min$ optimality predicate, and conditional expected tail inference loss
  $V_i(\pi, x; \psi^n)$.

## Source correspondence

* `BL_DI_v1.tex`, Section 3.2 (`BL_DI_v1.tex:476-508`), Eqs. `eq:dp_LDI_V` (line 483),
  `eq:dp_LDI_Q` (line 484), `eq:dp_LDI_policy` (line 489), `eq:def_Vmi` (line 496).
* `BL_DI_v1.tex`, Section 4.1.2, Lemma 7 (`lm:controlled_MC_onLDI`, Eq. `eq:pf_controlled_MC_onLDI`,
  lines 643–650) and Section 4.2 (`BL_DI_v1.tex:804-836`), Eqs. `eq:dp_onLDI_V` (line 811),
  `eq:dp_onLDI_Q` (line 812), `eq:dp_onLDI_policy` (line 817), `eq:def_Vi_on` (line 824).

## Formalization notes

None in this module; see `Papers/arxiv-2301.00032/README.md` (`## Formalization Notes`) for
attainment of $\min$ / $\arg\min$ over non-compact estimate spaces $\widehat{Y}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_00032

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Tail kernel slicing and strategy suffixes -/

section TailSlicing

/-- Remaining observation transition kernels after round `i : Fin n` in an $n$-round problem. -/
def remKernels {X YHat : Type*} [MeasurableSpace X] [MeasurableSpace YHat] {n : ℕ}
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (i : Fin n) :
    Fin (n - 1 - i.1) → Kernel (X × YHat) X :=
  fun k ↦ K_X ⟨i.1 + k.1, by omega⟩

@[simp]
lemma remKernels_apply {X YHat : Type*} [MeasurableSpace X] [MeasurableSpace YHat] {n : ℕ}
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (i : Fin n) (k : Fin (n - 1 - i.1)) :
    remKernels K_X i k = K_X ⟨i.1 + k.1, by omega⟩ := by
  rfl

/-- Transition kernels of the $(n - i)$-round tail subproblem starting at round `i : Fin n`. -/
def subproblemKernels {X YHat : Type*} [MeasurableSpace X] [MeasurableSpace YHat] {n : ℕ}
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (i : Fin n) :
    Fin (n - i.1 - 1) → Kernel (X × YHat) X :=
  fun k ↦ K_X ⟨i.1 + k.1, by omega⟩

@[simp]
lemma subproblemKernels_apply {X YHat : Type*} [MeasurableSpace X] [MeasurableSpace YHat] {n : ℕ}
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (i : Fin n) (k : Fin (n - i.1 - 1)) :
    subproblemKernels K_X i k = K_X ⟨i.1 + k.1, by omega⟩ := by
  rfl

instance instIsMarkovKernelSubproblemKernels {X YHat : Type*} [MeasurableSpace X]
    [MeasurableSpace YHat] {n : ℕ} (K_X : Fin (n - 1) → Kernel (X × YHat) X)
    [∀ j, IsMarkovKernel (K_X j)] (i : Fin n) (k : Fin (n - i.1 - 1)) :
    IsMarkovKernel (subproblemKernels K_X i k) := by
  rw [subproblemKernels_apply]
  infer_instance

/-- Suffix of a `MarkovOfflineStrategy` from round `i : Fin n` through round `n - 1`. -/
def MarkovOfflineStrategy.dropFrom {W X YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace YHat] {n : ℕ} (i : Fin n) (ψ : MarkovOfflineStrategy W X YHat n) :
    MarkovOfflineStrategy W X YHat (n - i.1) where
  estimator k := ψ.estimator ⟨i.1 + k.1, by omega⟩
  measurable_estimator k := ψ.measurable_estimator ⟨i.1 + k.1, by omega⟩

@[simp]
lemma MarkovOfflineStrategy.dropFrom_estimator {W X YHat : Type*} [MeasurableSpace W]
    [MeasurableSpace X] [MeasurableSpace YHat] {n : ℕ} (i : Fin n)
    (ψ : MarkovOfflineStrategy W X YHat n) (k : Fin (n - i.1)) :
    (ψ.dropFrom i).estimator k = ψ.estimator ⟨i.1 + k.1, by omega⟩ := by
  rfl

/-- Suffix of a `MarkovOnlineStrategy` from round `i : Fin n` through round `n - 1`. -/
def MarkovOnlineStrategy.dropFrom {W X YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace YHat] {n : ℕ} (i : Fin n) (ψ : MarkovOnlineStrategy W X YHat n) :
    MarkovOnlineStrategy W X YHat (n - i.1) where
  estimator k := ψ.estimator ⟨i.1 + k.1, by omega⟩
  measurable_estimator k := ψ.measurable_estimator ⟨i.1 + k.1, by omega⟩

@[simp]
lemma MarkovOnlineStrategy.dropFrom_estimator {W X YHat : Type*} [MeasurableSpace W]
    [MeasurableSpace X] [MeasurableSpace YHat] {n : ℕ} (i : Fin n)
    (ψ : MarkovOnlineStrategy W X YHat n) (k : Fin (n - i.1)) :
    (ψ.dropFrom i).estimator k = ψ.estimator ⟨i.1 + k.1, by omega⟩ := by
  rfl

/-- Evaluates a `MarkovOfflineStrategy` at a fixed parameter belief $\pi \in \Delta$ as a
current-observation `OnlineStrategy` (used for Markov rollout measures at fixed $\pi$). -/
def MarkovOfflineStrategy.atFixedBelief {W X Y YHat : Type*} [MeasurableSpace W]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat] {k : ℕ}
    (ψ : MarkovOfflineStrategy W X YHat k) (π : ProbabilityMeasure W) :
    OnlineStrategy X Y YHat k where
  estimator r p := ψ.estimator r (π, p.2.2)
  measurable_estimator r :=
    (ψ.measurable_estimator r).comp (measurable_const.prodMk (measurable_snd.comp measurable_snd))

@[simp]
lemma MarkovOfflineStrategy.atFixedBelief_estimator {W X Y YHat : Type*} [MeasurableSpace W]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace YHat] {k : ℕ}
    (ψ : MarkovOfflineStrategy W X YHat k) (π : ProbabilityMeasure W) (r : Fin k)
    (p : (Fin r.1 → X × Y) × (Fin r.1 → YHat) × X) :
    (ψ.atFixedBelief (Y := Y) π).estimator r p = ψ.estimator r (π, p.2.2) := by
  rfl

end TailSlicing

/-! ### Offline Bellman recursion and loss-to-go (Section 3.2) -/

section OfflineBellman

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat]

/-- Backward Bellman $Q$-recursion indexed by the number `r` of remaining state transitions in
offline learning (`BL_DI_v1.tex`, Eqs. `eq:dp_LDI_V`–`eq:dp_LDI_Q`). -/
def offlineTailQ (P_YXW : Kernel (X × W) Y) (ℓ : X × Y × YHat → ℝ) :
    ∀ (r : ℕ), (Fin r → Kernel (X × YHat) X) → ProbabilityMeasure W → X → YHat → ℝ
  | 0, _, π, x, yhat => posteriorExpectedLoss P_YXW ℓ π x yhat
  | r + 1, K_rem, π, x, yhat =>
      posteriorExpectedLoss P_YXW ℓ π x yhat +
        ∫ x', (⨅ yhat' : YHat, offlineTailQ P_YXW ℓ r (Fin.tail K_rem) π x' yhat')
          ∂ K_rem 0 (x, yhat)

private lemma offlineTailQ_congr {P_YXW : Kernel (X × W) Y} {ℓ : X × Y × YHat → ℝ} :
    ∀ {r₁ r₂ : ℕ} (_hr : r₁ = r₂) {K₁ : Fin r₁ → Kernel (X × YHat) X}
      {K₂ : Fin r₂ → Kernel (X × YHat) X}
      (_ : ∀ (a : ℕ) (ha₁ : a < r₁) (ha₂ : a < r₂), K₁ ⟨a, ha₁⟩ = K₂ ⟨a, ha₂⟩)
      (π : ProbabilityMeasure W) (x : X) (yhat : YHat),
      offlineTailQ P_YXW ℓ r₁ K₁ π x yhat = offlineTailQ P_YXW ℓ r₂ K₂ π x yhat
  | 0, 0, _, _, _, _, _, _, _ => rfl
  | r₁ + 1, r₂ + 1, hr, K₁, K₂, hK, π, x, yhat => by
      obtain rfl : r₁ = r₂ := Nat.succ.inj hr
      have h0 : K₁ 0 = K₂ 0 := hK 0 (Nat.zero_lt_succ r₁) (Nat.zero_lt_succ r₁)
      have htail : Fin.tail K₁ = Fin.tail K₂ := by
        funext k
        exact hK (k.1 + 1) (Nat.succ_lt_succ k.2) (Nat.succ_lt_succ k.2)
      simp only [offlineTailQ, h0, htail]

/-- Optimal offline action-value function $Q^*_{m,i}(\pi, x, \hat y)$ from Eq. `eq:dp_LDI_Q`
(`BL_DI_v1.tex`, lines 480–485). -/
def offlineOptQ {n : ℕ} (P_YXW : Kernel (X × W) Y)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (i : Fin n) (π : ProbabilityMeasure W) (x : X) (yhat : YHat) : ℝ :=
  offlineTailQ P_YXW ℓ (n - 1 - i.1) (remKernels K_X i) π x yhat

/-- Optimal offline state-value function $V^*_{m,i}(\pi, x) = \inf_{\hat y \in \widehat{Y}}
Q^*_{m,i}(\pi, x, \hat y)$ from Eq. `eq:dp_LDI_V` (`BL_DI_v1.tex`, line 483). -/
def offlineOptV {n : ℕ} (P_YXW : Kernel (X × W) Y)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (i : Fin n) (π : ProbabilityMeasure W) (x : X) : ℝ :=
  ⨅ yhat : YHat, offlineOptQ P_YXW K_X ℓ i π x yhat

lemma offlineOptV_def {n : ℕ} (P_YXW : Kernel (X × W) Y)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (i : Fin n) (π : ProbabilityMeasure W) (x : X) :
    offlineOptV P_YXW K_X ℓ i π x = ⨅ yhat : YHat, offlineOptQ P_YXW K_X ℓ i π x yhat := by
  rfl

/-- Terminal Bellman equation $Q^*_{m,n}(\pi, x, \hat y) = \tilde{\ell}(\pi, x, \hat y)$. -/
theorem offlineOptQ_of_last {n : ℕ} (P_YXW : Kernel (X × W) Y)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    {i : Fin n} (hi : i.1 + 1 = n) (π : ProbabilityMeasure W) (x : X) (yhat : YHat) :
    offlineOptQ P_YXW K_X ℓ i π x yhat = posteriorExpectedLoss P_YXW ℓ π x yhat := by
  have h0 :
      offlineTailQ P_YXW ℓ (n - 1 - i.1) (remKernels K_X i) π x yhat =
        offlineTailQ P_YXW ℓ 0 Fin.elim0 π x yhat :=
    offlineTailQ_congr (by omega) (fun a _ ha₂ ↦ (Nat.not_lt_zero a ha₂).elim) π x yhat
  rw [offlineOptQ, h0]
  rfl

@[simp]
lemma offlineOptQ_last {k : ℕ} (P_YXW : Kernel (X × W) Y)
    (K_X : Fin k → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (π : ProbabilityMeasure W) (x : X) (yhat : YHat) :
    offlineOptQ (n := k + 1) P_YXW K_X ℓ (Fin.last k) π x yhat =
      posteriorExpectedLoss P_YXW ℓ π x yhat :=
  offlineOptQ_of_last (n := k + 1) P_YXW K_X ℓ (by simp) π x yhat

/-- Recursive Bellman equation $Q^*_{m,i}(\pi, x, \hat y) = \tilde{\ell}(\pi, x, \hat y) +
\int V^*_{m,i+1}(\pi, x')\, K_{X_{i+1}|X_i,\widehat{Y}_i}(\mathrm{d}x' \mid x, \hat y)$ for
$i + 1 < n$ (`BL_DI_v1.tex`, Eq. `eq:dp_LDI_Q`). -/
theorem offlineOptQ_of_lt {n : ℕ} (P_YXW : Kernel (X × W) Y)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    {i : Fin n} (hi : i.1 + 1 < n) (π : ProbabilityMeasure W) (x : X) (yhat : YHat) :
    offlineOptQ P_YXW K_X ℓ i π x yhat =
      posteriorExpectedLoss P_YXW ℓ π x yhat +
        ∫ x', offlineOptV P_YXW K_X ℓ ⟨i.1 + 1, hi⟩ π x'
          ∂ K_X ⟨i.1, Nat.lt_sub_of_add_lt hi⟩ (x, yhat) := by
  let r := n - 1 - (i.1 + 1)
  let K_step : Fin (r + 1) → Kernel (X × YHat) X :=
    fun k ↦ K_X ⟨i.1 + k.1, by omega⟩
  have hstep :
      offlineTailQ P_YXW ℓ (n - 1 - i.1) (remKernels K_X i) π x yhat =
        offlineTailQ P_YXW ℓ (r + 1) K_step π x yhat :=
    offlineTailQ_congr (by omega) (fun _ _ _ ↦ by simp [remKernels, K_step]) π x yhat
  rw [offlineOptQ, hstep]
  simp only [offlineTailQ]
  congr 1
  have h0 : K_step 0 = K_X ⟨i.1, Nat.lt_sub_of_add_lt hi⟩ := rfl
  rw [h0]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
  change (⨅ yhat' : YHat, offlineTailQ P_YXW ℓ r (Fin.tail K_step) π x' yhat') =
    ⨅ yhat' : YHat,
      offlineTailQ P_YXW ℓ (n - 1 - (i.1 + 1)) (remKernels K_X ⟨i.1 + 1, hi⟩) π x' yhat'
  refine iInf_congr fun yhat' ↦ offlineTailQ_congr rfl (fun a _ _ ↦ ?_) π x' yhat'
  simp only [Fin.tail, K_step, remKernels]
  congr 1
  ext
  simp [Nat.add_assoc, Nat.add_comm 1]

/-- Subproblem invariance of `offlineOptQ`: round `0` of the $(n - i)$-round tail subproblem
equals round `i` of the $n$-round problem. -/
theorem offlineOptQ_subproblem_zero {n : ℕ} (P_YXW : Kernel (X × W) Y)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (i : Fin n) (π : ProbabilityMeasure W) (x : X) (yhat : YHat) :
    offlineOptQ P_YXW (subproblemKernels K_X i) ℓ ⟨0, Nat.sub_pos_of_lt i.2⟩ π x yhat =
      offlineOptQ P_YXW K_X ℓ i π x yhat := by
  simp only [offlineOptQ]
  exact offlineTailQ_congr (by omega) (fun a _ _ ↦ by
    simp only [remKernels, subproblemKernels]
    congr 1
    ext
    simp) π x yhat

/-- Subproblem invariance of `offlineOptV`: round `0` of the $(n - i)$-round tail subproblem
equals round `i` of the $n$-round problem. -/
theorem offlineOptV_subproblem_zero {n : ℕ} (P_YXW : Kernel (X × W) Y)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (i : Fin n) (π : ProbabilityMeasure W) (x : X) :
    offlineOptV P_YXW (subproblemKernels K_X i) ℓ ⟨0, Nat.sub_pos_of_lt i.2⟩ π x =
      offlineOptV P_YXW K_X ℓ i π x := by
  simp only [offlineOptV, offlineOptQ_subproblem_zero]

/-- Round-wise Bellman $\arg\min$ optimality predicate for a Markov offline-learned strategy
$\psi^*_m = (\psi^*_{m,1}, \ldots, \psi^*_{m,n})$ (`BL_DI_v1.tex`, Eq. `eq:dp_LDI_policy`,
line 489): in every round $i$ and state $(\pi, x)$, $\psi^*_{m,i}(\pi, x)$ minimizes
$Q^*_{m,i}(\pi, x, \cdot)$. -/
def IsOfflineBellmanOptimal {n : ℕ} (P_YXW : Kernel (X × W) Y)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (ψ_star : MarkovOfflineStrategy W X YHat n) : Prop :=
  ∀ (i : Fin n) (π : ProbabilityMeasure W) (x : X) (yhat : YHat),
    offlineOptQ P_YXW K_X ℓ i π x (ψ_star.estimator i (π, x)) ≤
      offlineOptQ P_YXW K_X ℓ i π x yhat

@[simp]
lemma isOfflineBellmanOptimal_iff {n : ℕ} (P_YXW : Kernel (X × W) Y)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (ψ_star : MarkovOfflineStrategy W X YHat n) :
    IsOfflineBellmanOptimal P_YXW K_X ℓ ψ_star ↔
      ∀ (i : Fin n) (π : ProbabilityMeasure W) (x : X) (yhat : YHat),
        offlineOptQ P_YXW K_X ℓ i π x (ψ_star.estimator i (π, x)) ≤
          offlineOptQ P_YXW K_X ℓ i π x yhat := by
  rfl

/-- Conditional expected loss-to-go $V_{m,i}(\pi, x; \psi_m^n) =
\mathbb{E}[\sum_{j=i}^n \ell(X_j, Y_j, \widehat{Y}_j) \mid \pi_m = \pi, X_i = x]$ of a Markov
offline-learned strategy `ψ` from round `i : Fin n` onward (`BL_DI_v1.tex`, Eq. `eq:def_Vmi`,
line 496), evaluated by rolling out the tail trajectory from $W \sim \pi$ and $X_i = x$. -/
def offlineLossToGo {n : ℕ} (P_YXW : Kernel (X × W) Y)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (ψ : MarkovOfflineStrategy W X YHat n) (i : Fin n)
    (π : ProbabilityMeasure W) (x : X) : ℝ :=
  onlineInferenceLoss (π : Measure W) (Measure.dirac x) P_YXW ℓ
    ((ψ.dropFrom i).atFixedBelief (Y := Y) π) (subproblemKernels K_X i)

lemma offlineLossToGo_def {n : ℕ} (P_YXW : Kernel (X × W) Y)
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (ψ : MarkovOfflineStrategy W X YHat n) (i : Fin n)
    (π : ProbabilityMeasure W) (x : X) :
    offlineLossToGo P_YXW K_X ℓ ψ i π x =
      onlineInferenceLoss (π : Measure W) (Measure.dirac x) P_YXW ℓ
        ((ψ.dropFrom i).atFixedBelief (Y := Y) π) (subproblemKernels K_X i) := by
  rfl

end OfflineBellman

/-! ### Online augmented transition kernel, Bellman recursion, and loss-to-go (Section 4.2) -/

section OnlineBellman

variable {W X Y YHat : Type*} [MeasurableSpace W] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace YHat]

/-- Markov kernel mapping $(\pi, x) \in \Delta \times \mathsf{X}$ to the next-round parameter
belief $\pi' = f(\pi, x, Y)$ with $(Y, W) \sim \mathrm{jointYWKernel}\; P_{Y|X,W}(\pi, x)$. -/
def onlineBeliefNextKernel (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] :
    Kernel (ProbabilityMeasure W × X) (ProbabilityMeasure W) :=
  (Kernel.id ×ₖ jointYWKernel P_YXW).map
    (fun p : (ProbabilityMeasure W × X) × (Y × W) ↦
      bayesUpdate P_YXW (p.1.1, p.1.2, p.2.1))

instance instIsMarkovKernelOnlineBeliefNextKernel (P_YXW : Kernel (X × W) Y)
    [IsMarkovKernel P_YXW] [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y] :
    IsMarkovKernel (onlineBeliefNextKernel P_YXW) := by
  unfold onlineBeliefNextKernel
  have hmeas : Measurable (fun p : (ProbabilityMeasure W × X) × (Y × W) ↦
      bayesUpdate P_YXW (p.1.1, p.1.2, p.2.1)) :=
    (measurable_bayesUpdate P_YXW).comp
      ((measurable_fst.comp measurable_fst).prodMk
        (((measurable_snd.comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd)))
  exact Kernel.IsMarkovKernel.map _ hmeas

/-- Controlled Markov transition kernel mapping $((\pi_i, X_i), \widehat{Y}_i)$ to the next
augmented state $(\pi_{i+1}, X_{i+1})$ in online learning (`BL_DI_v1.tex`, Lemma 7 Eq.
`eq:pf_controlled_MC_onLDI` and Eq. `eq:dp_onLDI_Q`). -/
def onlineBeliefObsKernel (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (K_step : Kernel (X × YHat) X) :
    Kernel ((ProbabilityMeasure W × X) × YHat) (ProbabilityMeasure W × X) :=
  ((onlineBeliefNextKernel P_YXW).comap Prod.fst measurable_fst) ×ₖ
    (K_step.comap (fun p : (ProbabilityMeasure W × X) × YHat ↦ (p.1.2, p.2))
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

instance instIsMarkovKernelOnlineBeliefObsKernel (P_YXW : Kernel (X × W) Y)
    [IsMarkovKernel P_YXW] [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (K_step : Kernel (X × YHat) X) [IsMarkovKernel K_step] :
    IsMarkovKernel (onlineBeliefObsKernel P_YXW K_step) := by
  unfold onlineBeliefObsKernel
  infer_instance

/-- Pointwise evaluation of `onlineBeliefNextKernel`: pushing `jointYWKernel P_YXW (π, x)` forward
along `(y, w) ↦ bayesUpdate P_YXW (π, x, y)`. -/
theorem onlineBeliefNextKernel_apply (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (π : ProbabilityMeasure W) (x : X) :
    onlineBeliefNextKernel P_YXW (π, x) =
      (jointYWKernel P_YXW (π, x)).map (fun yw ↦ bayesUpdate P_YXW (π, x, yw.1)) := by
  have hmeas_pair : Measurable (fun p : (ProbabilityMeasure W × X) × (Y × W) ↦
      bayesUpdate P_YXW (p.1.1, p.1.2, p.2.1)) :=
    (measurable_bayesUpdate P_YXW).comp
      ((measurable_fst.comp measurable_fst).prodMk
        (((measurable_snd.comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd)))
  have hmeas_yw : Measurable (fun yw : Y × W ↦ bayesUpdate P_YXW (π, x, yw.1)) :=
    (measurable_bayesUpdate P_YXW).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_fst))
  rw [onlineBeliefNextKernel, Kernel.map_apply _ hmeas_pair, Kernel.prod_apply,
    Kernel.id_apply, Measure.dirac_prod, Measure.map_map hmeas_pair (measurable_prodMk_left)]
  rfl

/-- Pointwise evaluation of `onlineBeliefObsKernel`: independent product of the next-belief measure
`onlineBeliefNextKernel P_YXW (π, x)` and the next-observation measure `K_step (x, yhat)`. -/
@[simp]
theorem onlineBeliefObsKernel_apply (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (K_step : Kernel (X × YHat) X) [IsMarkovKernel K_step]
    (π : ProbabilityMeasure W) (x : X) (yhat : YHat) :
    onlineBeliefObsKernel P_YXW K_step ((π, x), yhat) =
      (onlineBeliefNextKernel P_YXW (π, x)).prod (K_step (x, yhat)) := by
  simp [onlineBeliefObsKernel, Kernel.prod_apply]

/-- Backward Bellman $Q$-recursion indexed by the number `r` of remaining state transitions in
online learning (`BL_DI_v1.tex`, Eqs. `eq:dp_onLDI_V`–`eq:dp_onLDI_Q`). -/
def onlineTailQ (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (ℓ : X × Y × YHat → ℝ) :
    ∀ (r : ℕ), (Fin r → Kernel (X × YHat) X) → ProbabilityMeasure W → X → YHat → ℝ
  | 0, _, π, x, yhat => posteriorExpectedLoss P_YXW ℓ π x yhat
  | r + 1, K_rem, π, x, yhat =>
      posteriorExpectedLoss P_YXW ℓ π x yhat +
        ∫ s', (⨅ yhat' : YHat, onlineTailQ P_YXW ℓ r (Fin.tail K_rem) s'.1 s'.2 yhat')
          ∂ onlineBeliefObsKernel P_YXW (K_rem 0) ((π, x), yhat)

private lemma onlineTailQ_congr (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    {ℓ : X × Y × YHat → ℝ} :
    ∀ {r₁ r₂ : ℕ} (_hr : r₁ = r₂) {K₁ : Fin r₁ → Kernel (X × YHat) X}
      {K₂ : Fin r₂ → Kernel (X × YHat) X}
      (_ : ∀ (a : ℕ) (ha₁ : a < r₁) (ha₂ : a < r₂), K₁ ⟨a, ha₁⟩ = K₂ ⟨a, ha₂⟩)
      (π : ProbabilityMeasure W) (x : X) (yhat : YHat),
      onlineTailQ P_YXW ℓ r₁ K₁ π x yhat = onlineTailQ P_YXW ℓ r₂ K₂ π x yhat
  | 0, 0, _, _, _, _, _, _, _ => rfl
  | r₁ + 1, r₂ + 1, hr, K₁, K₂, hK, π, x, yhat => by
      obtain rfl : r₁ = r₂ := Nat.succ.inj hr
      have h0 : K₁ 0 = K₂ 0 := hK 0 (Nat.zero_lt_succ r₁) (Nat.zero_lt_succ r₁)
      have htail : Fin.tail K₁ = Fin.tail K₂ := by
        funext k
        exact hK (k.1 + 1) (Nat.succ_lt_succ k.2) (Nat.succ_lt_succ k.2)
      simp only [onlineTailQ, h0, htail]

/-- Optimal online action-value function $Q^*_i(\pi, x, \hat y)$ from Eq. `eq:dp_onLDI_Q`
(`BL_DI_v1.tex`, lines 808–813). -/
def onlineOptQ {n : ℕ} (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (i : Fin n) (π : ProbabilityMeasure W) (x : X) (yhat : YHat) : ℝ :=
  onlineTailQ P_YXW ℓ (n - 1 - i.1) (remKernels K_X i) π x yhat

/-- Optimal online state-value function $V^*_i(\pi, x) = \inf_{\hat y \in \widehat{Y}}
Q^*_i(\pi, x, \hat y)$ from Eq. `eq:dp_onLDI_V` (`BL_DI_v1.tex`, line 811). -/
def onlineOptV {n : ℕ} (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (i : Fin n) (π : ProbabilityMeasure W) (x : X) : ℝ :=
  ⨅ yhat : YHat, onlineOptQ P_YXW K_X ℓ i π x yhat

lemma onlineOptV_def {n : ℕ} (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (i : Fin n) (π : ProbabilityMeasure W) (x : X) :
    onlineOptV P_YXW K_X ℓ i π x = ⨅ yhat : YHat, onlineOptQ P_YXW K_X ℓ i π x yhat := by
  rfl

/-- Terminal online Bellman equation $Q^*_n(\pi, x, \hat y) = \tilde{\ell}(\pi, x, \hat y)$. -/
theorem onlineOptQ_of_last {n : ℕ} (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    {i : Fin n} (hi : i.1 + 1 = n) (π : ProbabilityMeasure W) (x : X) (yhat : YHat) :
    onlineOptQ P_YXW K_X ℓ i π x yhat = posteriorExpectedLoss P_YXW ℓ π x yhat := by
  have h0 :
      onlineTailQ P_YXW ℓ (n - 1 - i.1) (remKernels K_X i) π x yhat =
        onlineTailQ P_YXW ℓ 0 Fin.elim0 π x yhat :=
    onlineTailQ_congr P_YXW (by omega) (fun a _ ha₂ ↦ (Nat.not_lt_zero a ha₂).elim) π x yhat
  rw [onlineOptQ, h0]
  rfl

@[simp]
lemma onlineOptQ_last {k : ℕ} (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (K_X : Fin k → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (π : ProbabilityMeasure W) (x : X) (yhat : YHat) :
    onlineOptQ (n := k + 1) P_YXW K_X ℓ (Fin.last k) π x yhat =
      posteriorExpectedLoss P_YXW ℓ π x yhat :=
  onlineOptQ_of_last (n := k + 1) P_YXW K_X ℓ (by simp) π x yhat

/-- Recursive online Bellman equation $Q^*_i(\pi, x, \hat y) = \tilde{\ell}(\pi, x, \hat y) +
\int V^*_{i+1}(\pi', x')\, \mathrm{d}P_{(\pi_{i+1}, X_{i+1}) \mid (\pi_i, X_i, \widehat{Y}_i)}$
for $i + 1 < n$ (`BL_DI_v1.tex`, Eq. `eq:dp_onLDI_Q`). -/
theorem onlineOptQ_of_lt {n : ℕ} (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    {i : Fin n} (hi : i.1 + 1 < n) (π : ProbabilityMeasure W) (x : X) (yhat : YHat) :
    onlineOptQ P_YXW K_X ℓ i π x yhat =
      posteriorExpectedLoss P_YXW ℓ π x yhat +
        ∫ s', onlineOptV P_YXW K_X ℓ ⟨i.1 + 1, hi⟩ s'.1 s'.2
          ∂ onlineBeliefObsKernel P_YXW (K_X ⟨i.1, Nat.lt_sub_of_add_lt hi⟩) ((π, x), yhat) := by
  let r := n - 1 - (i.1 + 1)
  let K_step : Fin (r + 1) → Kernel (X × YHat) X :=
    fun k ↦ K_X ⟨i.1 + k.1, by omega⟩
  have hstep :
      onlineTailQ P_YXW ℓ (n - 1 - i.1) (remKernels K_X i) π x yhat =
        onlineTailQ P_YXW ℓ (r + 1) K_step π x yhat :=
    onlineTailQ_congr P_YXW (by omega) (fun _ _ _ ↦ by simp [remKernels, K_step]) π x yhat
  rw [onlineOptQ, hstep]
  simp only [onlineTailQ]
  congr 1
  have h0 : K_step 0 = K_X ⟨i.1, Nat.lt_sub_of_add_lt hi⟩ := rfl
  rw [h0]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s' ↦ ?_)
  change (⨅ yhat' : YHat, onlineTailQ P_YXW ℓ r (Fin.tail K_step) s'.1 s'.2 yhat') =
    ⨅ yhat' : YHat,
      onlineTailQ P_YXW ℓ (n - 1 - (i.1 + 1)) (remKernels K_X ⟨i.1 + 1, hi⟩) s'.1 s'.2 yhat'
  refine iInf_congr fun yhat' ↦ onlineTailQ_congr P_YXW rfl (fun a _ _ ↦ ?_) s'.1 s'.2 yhat'
  simp only [Fin.tail, K_step, remKernels]
  congr 1
  ext
  simp [Nat.add_assoc, Nat.add_comm 1]

/-- Subproblem invariance of `onlineOptQ`: round `0` of the $(n - i)$-round tail subproblem
equals round `i` of the $n$-round problem. -/
theorem onlineOptQ_subproblem_zero {n : ℕ} (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (i : Fin n) (π : ProbabilityMeasure W) (x : X) (yhat : YHat) :
    onlineOptQ P_YXW (subproblemKernels K_X i) ℓ ⟨0, Nat.sub_pos_of_lt i.2⟩ π x yhat =
      onlineOptQ P_YXW K_X ℓ i π x yhat := by
  simp only [onlineOptQ]
  exact onlineTailQ_congr P_YXW (by omega) (fun a _ _ ↦ by
    simp only [remKernels, subproblemKernels]
    congr 1
    ext
    simp) π x yhat

/-- Subproblem invariance of `onlineOptV`: round `0` of the $(n - i)$-round tail subproblem
equals round `i` of the $n$-round problem. -/
theorem onlineOptV_subproblem_zero {n : ℕ} (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (i : Fin n) (π : ProbabilityMeasure W) (x : X) :
    onlineOptV P_YXW (subproblemKernels K_X i) ℓ ⟨0, Nat.sub_pos_of_lt i.2⟩ π x =
      onlineOptV P_YXW K_X ℓ i π x := by
  simp only [onlineOptV, onlineOptQ_subproblem_zero]

/-- Round-wise Bellman $\arg\min$ optimality predicate for a Markov online-learned strategy
$\psi^* = (\psi^*_1, \ldots, \psi^*_n)$ (`BL_DI_v1.tex`, Eq. `eq:dp_onLDI_policy`, line 817): in
every round $i$ and state $(\pi, x)$, $\psi^*_i(\pi, x)$ minimizes $Q^*_i(\pi, x, \cdot)$. -/
def IsOnlineBellmanOptimal {n : ℕ} (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (ψ_star : MarkovOnlineStrategy W X YHat n) : Prop :=
  ∀ (i : Fin n) (π : ProbabilityMeasure W) (x : X) (yhat : YHat),
    onlineOptQ P_YXW K_X ℓ i π x (ψ_star.estimator i (π, x)) ≤
      onlineOptQ P_YXW K_X ℓ i π x yhat

@[simp]
lemma isOnlineBellmanOptimal_iff {n : ℕ} (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (ψ_star : MarkovOnlineStrategy W X YHat n) :
    IsOnlineBellmanOptimal P_YXW K_X ℓ ψ_star ↔
      ∀ (i : Fin n) (π : ProbabilityMeasure W) (x : X) (yhat : YHat),
        onlineOptQ P_YXW K_X ℓ i π x (ψ_star.estimator i (π, x)) ≤
          onlineOptQ P_YXW K_X ℓ i π x yhat := by
  rfl

/-- Conditional expected loss-to-go $V_i(\pi, x; \psi^n) =
\mathbb{E}[\sum_{j=i}^n \ell(X_j, Y_j, \widehat{Y}_j) \mid \pi_i = \pi, X_i = x]$ of a Markov
online-learned strategy `ψ` from round `i : Fin n` onward (`BL_DI_v1.tex`, Eq. `eq:def_Vi_on`,
line 824), evaluated by rolling out the online tail trajectory from prior $W \sim \pi$ and
$X_i = x$. -/
def onlineLossToGo {n : ℕ} (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (ψ : MarkovOnlineStrategy W X YHat n) (i : Fin n)
    (π : ProbabilityMeasure W) (x : X) : ℝ :=
  onlineInferenceLoss (π : Measure W) (Measure.dirac x) P_YXW ℓ
    ((ψ.dropFrom i).toOnlineStrategy (π : Measure W) P_YXW) (subproblemKernels K_X i)

lemma onlineLossToGo_def {n : ℕ} (P_YXW : Kernel (X × W) Y) [IsMarkovKernel P_YXW]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace Y]
    (K_X : Fin (n - 1) → Kernel (X × YHat) X) (ℓ : X × Y × YHat → ℝ)
    (ψ : MarkovOnlineStrategy W X YHat n) (i : Fin n)
    (π : ProbabilityMeasure W) (x : X) :
    onlineLossToGo P_YXW K_X ℓ ψ i π x =
      onlineInferenceLoss (π : Measure W) (Measure.dirac x) P_YXW ℓ
        ((ψ.dropFrom i).toOnlineStrategy (π : Measure W) P_YXW) (subproblemKernels K_X i) := by
  rfl

end OnlineBellman

end Papers.arxiv_2301_00032
