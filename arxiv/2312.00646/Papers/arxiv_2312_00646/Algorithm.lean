module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Behrendt, Matthew Longmire, Zachary
   I. Bell, Matthew Hale, "Distributed Asynchronous Discrete-Time Feedback Optimization",
   arXiv:2312.00646, https://arxiv.org/abs/2312.00646. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_00646/README.md.
-/

public import Papers.arxiv_2312_00646.Defs
public import Papers.arxiv_2312_00646.AlgorithmConstants

/-!
# Asynchronous Update Law and Tracking Metrics

Timescale separation (Assumption 4), partial asynchrony (Assumption 5), Algorithm 1 execution
trajectories, and suboptimality and step-window metrics $\alpha, \beta, \delta$
(`arXiv:2312.00646v1`, Sections 4--5).

## Main declarations

- `Papers.arxiv_2312_00646.HasTimescaleSeparation`,
  `Papers.arxiv_2312_00646.HasTimescaleSeparationInf`,
  `Papers.arxiv_2312_00646.kappa`, `Papers.arxiv_2312_00646.etaBefore`,
  `Papers.arxiv_2312_00646.eta`, `Papers.arxiv_2312_00646.activeEpoch`: Assumption 4 epoch
  counters.
- `Papers.arxiv_2312_00646.AsyncSchedule`, `Papers.arxiv_2312_00646.IsPartiallyAsynchronous`:
  Assumption 5 partial asynchrony schedule.
- `Papers.arxiv_2312_00646.trueX`, `Papers.arxiv_2312_00646.trueY`,
  `Papers.arxiv_2312_00646.onboardX`, `Papers.arxiv_2312_00646.onboardY`,
  `Papers.arxiv_2312_00646.stepX`, `Papers.arxiv_2312_00646.stepY`,
  `Papers.arxiv_2312_00646.alphaMetric`, `Papers.arxiv_2312_00646.betaMetric`,
  `Papers.arxiv_2312_00646.deltaMetric`: Algorithm 1 trajectories and tracking metrics.

## Source correspondence

- `4-Update.tex`
- `5-Convergence.tex`
- `arXiv:2312.00646v1`

## Formalization notes

In `4-Update.tex:123`, Assumption 5 writes $\max\{0, k - B + 1\} \le \mu^i_j(k) \le k$, whereas
the measurement law $y^j_j(k+1) = y_j(k)$ (`4-Update.tex:170`) yields
$\max\{0, k - B\} \le \mu^i_j(k)$ (used in `Lemmas/Lemma5.tex:36` and `Lemmas/Lemma9.tex:30`, and
needed for synchronous $B = 1$). `IsPartiallyAsynchronous` enforces $k \le \mu^i_j(k) + B$
alongside $k \le \tau^i_j(k) + (B - 1)$.
-/

public section

open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_00646

/-! ### Timescale Separation, Partial Asynchrony, and Algorithm 1 Execution -/

/-- **Assumption 4** (`\label{as:timescale}`, finite horizon) with $\kappa_\ell = r_\ell B \ge 1$:
each objective epoch $\ell \le T$ executes $r_\ell \ge 1$ blocks of $B \ge 1$ ticks. -/
def HasTimescaleSeparation (T : ℕ) (r : ℕ → ℕ) (B : ℕ) : Prop :=
  0 < B ∧ ∀ ℓ ≤ T, 1 ≤ r ℓ

theorem hasTimescaleSeparation_def (T : ℕ) (r : ℕ → ℕ) (B : ℕ) :
    HasTimescaleSeparation T r B ↔ 0 < B ∧ ∀ ℓ ≤ T, 1 ≤ r ℓ := by rfl

/-- **Assumption 4** (`\label{as:timescale}`, unbounded horizon $\ell \in \mathbb{N}_0$). -/
def HasTimescaleSeparationInf (r : ℕ → ℕ) (B : ℕ) : Prop :=
  0 < B ∧ ∀ ℓ : ℕ, 1 ≤ r ℓ

theorem hasTimescaleSeparationInf_def (r : ℕ → ℕ) (B : ℕ) :
    HasTimescaleSeparationInf r B ↔ 0 < B ∧ ∀ ℓ : ℕ, 1 ≤ r ℓ := by rfl

theorem HasTimescaleSeparationInf.toFinite {r : ℕ → ℕ} {B : ℕ}
    (h : HasTimescaleSeparationInf r B) (T : ℕ) : HasTimescaleSeparation T r B := by
  exact ⟨h.1, fun ℓ _ ↦ h.2 ℓ⟩

/-- Number of iteration ticks $\kappa_\ell = r_\ell B$ executed at epoch $\ell$. -/
def kappa (r : ℕ → ℕ) (B ℓ : ℕ) : ℕ :=
  r ℓ * B

theorem kappa_def (r : ℕ → ℕ) (B ℓ : ℕ) : kappa r B ℓ = r ℓ * B := by rfl

/-- Cumulative ticks $\eta_{\ell - 1} = \sum_{j = 0}^{\ell - 1} \kappa_j$ elapsed prior to epoch
$\ell$ (with convention $\eta_{-1} = 0$ at $\ell = 0$, `4-Update.tex:135`). -/
def etaBefore (r : ℕ → ℕ) (B ℓ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ℓ, kappa r B j

theorem etaBefore_def (r : ℕ → ℕ) (B ℓ : ℕ) :
    etaBefore r B ℓ = ∑ j ∈ Finset.range ℓ, kappa r B j := by rfl

/-- Cumulative ticks $\eta_\ell = \sum_{j = 0}^\ell \kappa_j$ elapsed through the end of epoch
$\ell$ (`\eqref{eq:etadef}`). -/
def eta (r : ℕ → ℕ) (B ℓ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (ℓ + 1), kappa r B j

theorem eta_def (r : ℕ → ℕ) (B ℓ : ℕ) :
    eta r B ℓ = ∑ j ∈ Finset.range (ℓ + 1), kappa r B j := by rfl

@[simp]
theorem etaBefore_zero (r : ℕ → ℕ) (B : ℕ) : etaBefore r B 0 = 0 := by rfl

@[simp]
theorem etaBefore_succ (r : ℕ → ℕ) (B ℓ : ℕ) :
    etaBefore r B (ℓ + 1) = eta r B ℓ := by rfl

@[simp]
theorem eta_eq_etaBefore_add (r : ℕ → ℕ) (B ℓ : ℕ) :
    eta r B ℓ = etaBefore r B ℓ + r ℓ * B := by
  rw [eta_def, Finset.sum_range_succ, etaBefore_def, kappa_def]

/-- Active objective epoch $\ell$ at iteration tick $k$ under timescale sequence $r$ and block
length $B$: the unique $\ell$ with $\eta_{\ell - 1} \le k < \eta_\ell$ when $\kappa_j \ge 1$. -/
noncomputable def activeEpoch (r : ℕ → ℕ) (B k : ℕ) : ℕ :=
  @dite ℕ (∃ ℓ : ℕ, k < eta r B ℓ) (Classical.propDecidable _)
    (fun h ↦ Nat.find h) (fun _ ↦ 0)

theorem activeEpoch_def (r : ℕ → ℕ) (B k : ℕ) :
    activeEpoch r B k =
      @dite ℕ (∃ ℓ : ℕ, k < eta r B ℓ) (Classical.propDecidable _)
        (fun h ↦ Nat.find h) (fun _ ↦ 0) := by rfl

/-- Asynchronous operation and communication-delay schedule for $N$ agents executing Algorithm 1
(`4-Update.tex:72-127`). -/
structure AsyncSchedule (N : ℕ) where
  /-- Set $\mathcal{K}^i$ of iteration ticks at which agent $i$ updates $x^i_i$. -/
  compSet : Fin N → Set ℕ
  /-- Set $\mathcal{M}^i$ of iteration ticks at which agent $i$ measures $y^i_i$. -/
  measSet : Fin N → Set ℕ
  /-- Origin timestamp $\tau^i_j(k)$ at which agent $j$ computed $x^i_j(k)$ onboard agent $i$. -/
  tau : Fin N → Fin N → ℕ → ℕ
  /-- Plant-sample timestamp $\mu^i_j(k)$ at which the output value
  $y^i_j(k) = C_{j*} x(\mu^i_j(k))$ onboard agent $i$ was sampled
  (`5-Convergence.tex:51`, `Lemmas/Lemma5.tex:23`). -/
  mu : Fin N → Fin N → ℕ → ℕ
  /-- Agent $i$ always holds its own current input iterate: $\tau^i_i(k) = k$ (`\eqref{eq:3}`). -/
  tau_self : ∀ i k, tau i i k = k
  /-- Initial output measurement alignment $\mu^i_i(0) = 0$. -/
  mu_self_zero : ∀ i, mu i i 0 = 0
  /-- Output measurement law $y^i_i(k+1) = y_i(k)$ for $k \in \mathcal{M}^i$ and $y^i_i(k)$
  otherwise (`4-Update.tex:170-173`, `5-Convergence.tex:51`). -/
  mu_self_succ : ∀ i k, mu i i (k + 1) =
    @ite ℕ (k ∈ measSet i) (Classical.propDecidable _) k (mu i i k)

/-- **Assumption 5** (`\label{ass:partialAsynch}`, Partial Asynchrony): bounded computation,
measurement, and communication delays with bound $B \in \mathbb{N}$ (`0 < B`). Because output
measurements sampled at tick $k \in \mathcal{M}^j$ enter `y^j_j(k + 1)` at tick $k + 1$
(`4-Update.tex:170`), plant-sample timestamps satisfy $\max\{0, k - B\} \le \mu^i_j(k) \le k$
(`Lemmas/Lemma5.tex:36`, `Lemmas/Lemma9.tex:30`), which includes synchronous execution $B = 1$. -/
def IsPartiallyAsynchronous {N : ℕ} (sched : AsyncSchedule N) (B : ℕ) : Prop :=
  0 < B ∧
    (∀ (i : Fin N) (k : ℕ), ∃ τ ∈ Finset.Ico k (k + B), τ ∈ sched.compSet i) ∧
    (∀ (i : Fin N) (k : ℕ), ∃ τ ∈ Finset.Ico k (k + B), τ ∈ sched.measSet i) ∧
    (∀ (i j : Fin N) (k : ℕ), k ≤ sched.tau i j k + (B - 1) ∧ sched.tau i j k ≤ k) ∧
    (∀ (i j : Fin N) (k : ℕ), k ≤ sched.mu i j k + B ∧ sched.mu i j k ≤ k)

theorem isPartiallyAsynchronous_def {N : ℕ} (sched : AsyncSchedule N) (B : ℕ) :
    IsPartiallyAsynchronous sched B ↔
      0 < B ∧
        (∀ (i : Fin N) (k : ℕ), ∃ τ ∈ Finset.Ico k (k + B), τ ∈ sched.compSet i) ∧
        (∀ (i : Fin N) (k : ℕ), ∃ τ ∈ Finset.Ico k (k + B), τ ∈ sched.measSet i) ∧
        (∀ (i j : Fin N) (k : ℕ), k ≤ sched.tau i j k + (B - 1) ∧ sched.tau i j k ≤ k) ∧
        (∀ (i j : Fin N) (k : ℕ), k ≤ sched.mu i j k + B ∧ sched.mu i j k ≤ k) := by rfl

section Trajectory

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ}

private noncomputable def onboardXFrom (sched : AsyncSchedule N)
    (hist : ℕ → InputSpace nBlock) (i : Fin N) (k : ℕ) : InputSpace nBlock :=
  WithLp.toLp 2 fun j : Fin N ↦ hist (min (sched.tau i j k) k) j

private noncomputable def onboardYFrom (P : FeedbackProblem N nBlock mBlock)
    (sched : AsyncSchedule N) (hist : ℕ → InputSpace nBlock) (i : Fin N) (k : ℕ) :
    OutputSpace mBlock :=
  WithLp.toLp 2 fun j : Fin N ↦ rowBlock P.C j (hist (min (sched.mu i j k) k))

private noncomputable def nextStateFrom (P : FeedbackProblem N nBlock mBlock)
    (epochOf : ℕ → ℕ) (γ : ℕ → ℝ) (sched : AsyncSchedule N) (k : ℕ)
    (hist : ℕ → InputSpace nBlock) : InputSpace nBlock :=
  WithLp.toLp 2 fun i : Fin N ↦
    @ite (AgentInputSpace nBlock i) (k ∈ sched.compSet i) (Classical.propDecidable _)
      (P.localUpdateMap (epochOf k) (γ (epochOf k)) i
        (onboardXFrom sched hist i k) (onboardYFrom P sched hist i k))
      (hist k i)

private noncomputable def statePrefix (P : FeedbackProblem N nBlock mBlock)
    (epochOf : ℕ → ℕ) (γ : ℕ → ℝ) (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) :
    ℕ → ℕ → InputSpace nBlock
  | 0 => fun _ ↦ x₀
  | k + 1 => fun t ↦ if t ≤ k then statePrefix P epochOf γ sched x₀ k t
      else nextStateFrom P epochOf γ sched k (statePrefix P epochOf γ sched x₀ k)

private lemma statePrefix_eq_of_le (P : FeedbackProblem N nBlock mBlock)
    (epochOf : ℕ → ℕ) (γ : ℕ → ℝ) (sched : AsyncSchedule N) (x₀ : InputSpace nBlock)
    {k m t : ℕ} (htk : t ≤ k) (hkm : k ≤ m) :
    statePrefix P epochOf γ sched x₀ m t = statePrefix P epochOf γ sched x₀ k t := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    simp [statePrefix, Nat.le_trans htk hkm, ih]

/-- True aggregated network input trajectory $x(k) = (x^1_1(k), \dots, x^N_N(k))$ generated by
Algorithm 1 (`\eqref{eq:85}`), parameterized by the epoch schedule `epochOf` and stepsizes `γ`. -/
noncomputable def trueX (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (k : ℕ) : InputSpace nBlock :=
  statePrefix P epochOf γ sched x₀ k k

/-- True aggregated network output trajectory $y(k) = C x(k)$ (`\eqref{eq:86}`). -/
noncomputable def trueY (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (k : ℕ) : OutputSpace mBlock :=
  P.C (trueX P epochOf γ sched x₀ k)

theorem trueY_def (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (k : ℕ) :
    trueY P epochOf γ sched x₀ k = P.C (trueX P epochOf γ sched x₀ k) := by rfl

/-- Agent $i$'s onboard input vector $x^i(k)$ at tick $k$ (`\eqref{eq:3}`). -/
noncomputable def onboardX (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (i : Fin N) (k : ℕ) : InputSpace nBlock :=
  WithLp.toLp 2 fun j : Fin N ↦
    trueX P epochOf γ sched x₀ (min (sched.tau i j k) k) j

theorem onboardX_def (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (i : Fin N) (k : ℕ) :
    onboardX P epochOf γ sched x₀ i k =
      WithLp.toLp 2 fun j : Fin N ↦
        trueX P epochOf γ sched x₀ (min (sched.tau i j k) k) j := by rfl

/-- Agent $i$'s onboard output vector $y^i(k)$ at tick $k$ (`\eqref{eq:4}`). -/
noncomputable def onboardY (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (i : Fin N) (k : ℕ) : OutputSpace mBlock :=
  WithLp.toLp 2 fun j : Fin N ↦
    rowBlock P.C j (trueX P epochOf γ sched x₀ (min (sched.mu i j k) k))

theorem onboardY_def (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (i : Fin N) (k : ℕ) :
    onboardY P epochOf γ sched x₀ i k =
      WithLp.toLp 2 fun j : Fin N ↦
        rowBlock P.C j (trueX P epochOf γ sched x₀ (min (sched.mu i j k) k)) := by rfl

@[simp]
theorem trueX_zero (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) :
    trueX P epochOf γ sched x₀ 0 = x₀ := by rfl

theorem trueX_succ_apply (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (k : ℕ) (i : Fin N) :
    trueX P epochOf γ sched x₀ (k + 1) i =
      @ite (AgentInputSpace nBlock i) (k ∈ sched.compSet i) (Classical.propDecidable _)
        (P.localUpdateMap (epochOf k) (γ (epochOf k)) i
          (onboardX P epochOf γ sched x₀ i k) (onboardY P epochOf γ sched x₀ i k))
        (trueX P epochOf γ sched x₀ k i) := by
  have hx : onboardXFrom sched (statePrefix P epochOf γ sched x₀ k) i k =
      onboardX P epochOf γ sched x₀ i k := by
    refine PiLp.ext fun j ↦ ?_
    dsimp [onboardXFrom, onboardX, trueX]
    rw [statePrefix_eq_of_le P epochOf γ sched x₀ le_rfl (Nat.min_le_right _ _)]
  have hy : onboardYFrom P sched (statePrefix P epochOf γ sched x₀ k) i k =
      onboardY P epochOf γ sched x₀ i k := by
    refine PiLp.ext fun j ↦ ?_
    dsimp [onboardYFrom, onboardY, trueX]
    rw [statePrefix_eq_of_le P epochOf γ sched x₀ le_rfl (Nat.min_le_right _ _)]
  dsimp [trueX, statePrefix, nextStateFrom]
  rw [ite_eq_right (Nat.not_succ_le_self k)]
  change @ite (AgentInputSpace nBlock i) (k ∈ sched.compSet i) (Classical.propDecidable _)
      (P.localUpdateMap (epochOf k) (γ (epochOf k)) i
        (onboardXFrom sched (statePrefix P epochOf γ sched x₀ k) i k)
        (onboardYFrom P sched (statePrefix P epochOf γ sched x₀ k) i k))
      (statePrefix P epochOf γ sched x₀ k k i) = _
  rw [hx, hy]

@[simp]
theorem onboardX_self (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (i : Fin N) (k : ℕ) :
    onboardX P epochOf γ sched x₀ i k i = trueX P epochOf γ sched x₀ k i := by
  simp [onboardX_def, sched.tau_self]

theorem onboardX_apply_of_le (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) {i j : Fin N} {k : ℕ}
    (h : sched.tau i j k ≤ k) :
    onboardX P epochOf γ sched x₀ i k j = trueX P epochOf γ sched x₀ (sched.tau i j k) j := by
  simp [onboardX_def, Nat.min_eq_left h]

theorem onboardY_apply_of_le (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) {i j : Fin N} {k : ℕ}
    (h : sched.mu i j k ≤ k) :
    onboardY P epochOf γ sched x₀ i k j = trueY P epochOf γ sched x₀ (sched.mu i j k) j := by
  simp [onboardY_def, trueY_def, Nat.min_eq_left h]

/-- Input update increment $s(k) = x(k+1) - x(k)$ (`\eqref{eq:81}`). -/
noncomputable def stepX (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (k : ℕ) : InputSpace nBlock :=
  trueX P epochOf γ sched x₀ (k + 1) - trueX P epochOf γ sched x₀ k

theorem stepX_def (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (k : ℕ) :
    stepX P epochOf γ sched x₀ k =
      trueX P epochOf γ sched x₀ (k + 1) - trueX P epochOf γ sched x₀ k := by rfl

/-- Output measurement increment $q(k) = (y^1_1(k+1) - y^1_1(k), \dots, y^N_N(k+1) - y^N_N(k))$
(`5-Convergence.tex:46-54`). -/
noncomputable def stepY (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (k : ℕ) : OutputSpace mBlock :=
  WithLp.toLp 2 fun i : Fin N ↦
    onboardY P epochOf γ sched x₀ i (k + 1) i - onboardY P epochOf γ sched x₀ i k i

theorem stepY_def (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (k : ℕ) :
    stepY P epochOf γ sched x₀ k =
      WithLp.toLp 2 fun i : Fin N ↦
        onboardY P epochOf γ sched x₀ i (k + 1) i - onboardY P epochOf γ sched x₀ i k i := by rfl

/-- Zero-extended integer-indexed input increment $s(\tau)$ (`s(\tau) = 0` for $\tau < 0$,
`Lemmas/Lemma5.tex:8`, `Lemmas/Lemma14.tex:140`). -/
noncomputable def stepXInt (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (τ : ℤ) : InputSpace nBlock :=
  if 0 ≤ τ then stepX P epochOf γ sched x₀ τ.toNat else 0

theorem stepXInt_def (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (τ : ℤ) :
    stepXInt P epochOf γ sched x₀ τ =
      if 0 ≤ τ then stepX P epochOf γ sched x₀ τ.toNat else 0 := by rfl

@[simp]
theorem stepXInt_natCast (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (k : ℕ) :
    stepXInt P epochOf γ sched x₀ (k : ℤ) = stepX P epochOf γ sched x₀ k := by
  simp [stepXInt_def]

@[simp]
theorem stepXInt_of_neg (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) {τ : ℤ} (hτ : τ < 0) :
    stepXInt P epochOf γ sched x₀ τ = 0 := by
  simp [stepXInt_def, not_le.mpr hτ]

/-- Zero-extended integer-indexed output measurement increment $q(\tau)$ (`q(\tau) = 0` for
$\tau < 0$). -/
noncomputable def stepYInt (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (τ : ℤ) : OutputSpace mBlock :=
  if 0 ≤ τ then stepY P epochOf γ sched x₀ τ.toNat else 0

theorem stepYInt_def (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (τ : ℤ) :
    stepYInt P epochOf γ sched x₀ τ =
      if 0 ≤ τ then stepY P epochOf γ sched x₀ τ.toNat else 0 := by rfl

@[simp]
theorem stepYInt_natCast (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (k : ℕ) :
    stepYInt P epochOf γ sched x₀ (k : ℤ) = stepY P epochOf γ sched x₀ k := by
  simp [stepYInt_def]

@[simp]
theorem stepYInt_of_neg (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) {τ : ℤ} (hτ : τ < 0) :
    stepYInt P epochOf γ sched x₀ τ = 0 := by
  simp [stepYInt_def, not_le.mpr hτ]

/-- Suboptimality gap $\alpha(k; t_\ell) = J(x(k), y(k); t_\ell) - J(x^*(t_\ell), y^*(t_\ell);
t_\ell)$ (`5-Convergence.tex:57`). -/
noncomputable def alphaMetric (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (ℓ k : ℕ) : ℝ :=
  P.obj ℓ (trueX P epochOf γ sched x₀ k) (trueY P epochOf γ sched x₀ k) -
    P.obj ℓ (P.xStar ℓ) (P.yStar ℓ)

theorem alphaMetric_def (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (ℓ k : ℕ) :
    alphaMetric P epochOf γ sched x₀ ℓ k =
      P.obj ℓ (trueX P epochOf γ sched x₀ k) (trueY P epochOf γ sched x₀ k) -
        P.obj ℓ (P.xStar ℓ) (P.yStar ℓ) := by rfl

/-- Squared input-step window metric $\beta(k) = \sum_{\tau = k - B}^{k - 1} \lVert s(\tau)\rVert^2$
(`5-Convergence.tex:58`, `\eqref{eq:104}`). -/
noncomputable def betaMetric (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (B k : ℕ) : ℝ :=
  ∑ τ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ), ‖stepXInt P epochOf γ sched x₀ τ‖ ^ 2

theorem betaMetric_def (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (B k : ℕ) :
    betaMetric P epochOf γ sched x₀ B k =
      ∑ τ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ),
        ‖stepXInt P epochOf γ sched x₀ τ‖ ^ 2 := by rfl

/-- Squared output-step window metric $\delta(k) = \sum_{\tau = k - B}^{k - 1}
\lVert q(\tau)\rVert^2$ (`5-Convergence.tex:58`, `\eqref{eq:104}`). -/
noncomputable def deltaMetric (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (B k : ℕ) : ℝ :=
  ∑ τ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ), ‖stepYInt P epochOf γ sched x₀ τ‖ ^ 2

theorem deltaMetric_def (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (B k : ℕ) :
    deltaMetric P epochOf γ sched x₀ B k =
      ∑ τ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ),
        ‖stepYInt P epochOf γ sched x₀ τ‖ ^ 2 := by rfl

end Trajectory

end Papers.arxiv_2312_00646
