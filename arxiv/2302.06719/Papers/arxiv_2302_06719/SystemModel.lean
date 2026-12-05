module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongdong Liu, Yu Sang, Bin Li, Bo Ji, "A
   Worst-Case Approximate Analysis of Peak Age-of-Information Via Robust Queueing Approach",
   arXiv:2302.06719 (v1), https://arxiv.org/abs/2302.06719. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.LindleyRecursion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Source FCFS System Time, Peak Age-of-Information, and Uncertainty Sets

Formalizes the single-source First-Come-First-Served (FCFS) information-update system model,
Age-of-Information (AoI), Peak Age-of-Information (PAoI), Generalized Central Limit Theorem (GCLT)
uncertainty sets, exact worst-case system time characterization via telescoping extremal
trajectories, and second-moment variability parameter mapping.

## Main declarations

- `Papers.arxiv_2302_06719.systemTime`: FCFS system time $S_n = W_n + X_n$ defined via
  `ProbabilityTheory.lindleyWait`.
- `Papers.arxiv_2302_06719.systemTime_eq_sup'_partialSum`: backward-replacement partial-sum
  formula $S_n = \max_{1 \le k \le n} (\sum_{i=k}^n X_i - \sum_{i=k+1}^n T_i)$.
- `Papers.arxiv_2302_06719.ageOfInformation`, `Papers.arxiv_2302_06719.peakAoI`,
  `Papers.arxiv_2302_06719.peakAoI_eq_interarrival_add_systemTime`,
  `Papers.arxiv_2302_06719.integral_peakAoI_eq_add`: AoI $\Delta(t) = t - a(t)$, Peak AoI
  $P_n = f_n - a_{n-1} = T_n + S_n$, sawtooth evolution, and $\mathbb{E}[P_n] = \mathbb{E}[T_n]
  + \mathbb{E}[S_n]$.
- `Papers.arxiv_2302_06719.serviceUncertaintySet`,
  `Papers.arxiv_2302_06719.interarrivalUncertaintySet`: GCLT-motivated service and interarrival
  uncertainty sets $\mathcal{U}_s$ and $\mathcal{U}_a$.
- `Papers.arxiv_2302_06719.worstCaseSystemTime`,
  `Papers.arxiv_2302_06719.worstCaseSystemTime_eq_sSup`: exact worst-case system time
  $\hat{S}_n$ over $\mathcal{U}_a \times \mathcal{U}_s$ and its attainment by explicit telescoping
  extremal sequences.
- `Papers.arxiv_2302_06719.adaptedVariabilityInterarrival`,
  `Papers.arxiv_2302_06719.adaptedVariabilityService`: variability parameter mapping from first
  and second moments.

## Source correspondence

All references below are to `main.tex` (`arXiv:2302.06719v1`):
- `\label{sec:singlemodel}`, `\label{eq:e_paoi}` (`main.tex:305-367`,
  `main.tex:634-640`): `systemTime`, `fcfsCompletion_sub_arrival_eq_systemTime`,
  `latestDeliveredGenTime`, `ageOfInformation`, `peakAoI`,
  `peakAoI_eq_interarrival_add_systemTime`, `ageOfInformation_at_delivery`,
  `ageOfInformation_between_deliveries`, `ageOfInformation_lt_peakAoI`, `integral_peakAoI_eq_add`.
- `\label{eq:singlepeak}` (`main.tex:386-393`): `systemTime_eq_sup'_partialSum`.
- `\label{eq:service-Uset}`, `\label{eq:interarrival-Uset}` (`main.tex:428-442`):
  `serviceUncertaintySet`, `interarrivalUncertaintySet`.
- `\label{eq:singleworsttx}`, `\label{eq:exacthsn}` (`main.tex:456-464`): `worstCaseSummand`,
  `worstCaseSystemTime`, `extremalServiceSeq`, `extremalInterarrivalSeq`,
  `systemTime_extremal_eq`, `systemTime_le_worstCaseSystemTime`, `worstCaseSystemTime_eq_sSup`.
- `\label{subsec:vp}` (`main.tex:918-921`): `adaptedVariabilityInterarrival`,
  `adaptedVariabilityService`.

## Formalization Notes

None for the single-source system model and exact worst-case characterization in this file.
-/

public section

open Finset

namespace Papers.arxiv_2302_06719

/-! ### FCFS System Time and Backward-Replacement Partial-Sum Formula -/

section SystemTime

/-- Total system time $S_n = W_n + X_n$ experienced by the $n$-th update ($n \ge 1$) in a
single-server FCFS queue with initially empty buffer ($W_1 = 0$), service times $X_1, X_2, \dots$,
and interarrival times $T_2, T_3, \dots$; returns $0$ for $n = 0$. -/
noncomputable def systemTime (X T : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else ProbabilityTheory.lindleyWait 0 (fun j ↦ X (j + 1)) (fun j ↦ T (j + 2)) (n - 1) + X n

@[simp, grind =]
lemma systemTime_zero (X T : ℕ → ℝ) : systemTime X T 0 = 0 := by
  simp [systemTime]

/-- Evaluates `systemTime X T n` for `1 ≤ n` in terms of `ProbabilityTheory.lindleyWait`. -/
lemma systemTime_of_pos (X T : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    systemTime X T n =
      ProbabilityTheory.lindleyWait 0 (fun j ↦ X (j + 1)) (fun j ↦ T (j + 2)) (n - 1) + X n := by
  have hn0 : n ≠ 0 := by omega
  simp [systemTime, hn0]

@[simp, grind =]
lemma systemTime_one (X T : ℕ → ℝ) : systemTime X T 1 = X 1 := by
  simp [systemTime]

/-- Lindley recurrence for FCFS system time:
$S_{n+1} = \max(0, S_n - T_{n+1}) + X_{n+1}$ for $n \ge 1$. -/
theorem systemTime_succ (X T : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    systemTime X T (n + 1) = max 0 (systemTime X T n - T (n + 1)) + X (n + 1) := by
  rw [systemTime_of_pos X T (by omega : 1 ≤ n + 1), systemTime_of_pos X T hn]
  have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
  rw [hsub, ProbabilityTheory.lindleyWait_succ]
  congr 1
  have hidx1 : n - 1 + 1 = n := by omega
  have hidx2 : n - 1 + 2 = n + 1 := by omega
  rw [hidx1, hidx2]

/-- Nonnegativity of `systemTime X T n` when service times are nonnegative. -/
theorem systemTime_nonneg {X T : ℕ → ℝ} {n : ℕ} (hX : ∀ i, 1 ≤ i → i ≤ n → 0 ≤ X i) :
    0 ≤ systemTime X T n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn1 : 1 ≤ n := by omega
    rw [systemTime_of_pos X T hn1]
    exact add_nonneg (ProbabilityTheory.lindleyWait_nonneg le_rfl _ _ _) (hX n hn1 le_rfl)

private lemma ico_succ_right_eq_icc (a b : ℕ) : Ico a (b + 1) = Icc a b := by
  ext x
  simp only [mem_Ico, mem_Icc]
  omega

private lemma lindleyPartialSum_shift_eq (X T : ℕ → ℝ) {j n : ℕ} (hjn : j ≤ n - 1) (hn : 1 ≤ n) :
    ProbabilityTheory.lindleyPartialSum (fun r ↦ X (r + 1)) (fun r ↦ T (r + 2)) j (n - 1) + X n =
      (∑ i ∈ Icc (j + 1) n, X i) - ∑ i ∈ Icc (j + 2) n, T i := by
  rw [ProbabilityTheory.lindleyPartialSum_def, sum_sub_distrib]
  have hXsum : (∑ r ∈ Ico j (n - 1), X (r + 1)) + X n = ∑ i ∈ Icc (j + 1) n, X i := by
    have hmap : ∑ r ∈ Ico j (n - 1), X (r + 1) = ∑ i ∈ Ico (j + 1) n, X i := by
      refine sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
      · intro r hr
        rw [mem_Ico] at hr ⊢
        omega
      · intro r₁ _ r₂ _ h
        omega
      · intro i hi
        rw [mem_Ico] at hi
        refine ⟨i - 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r _; rfl
    rw [hmap, ← ico_succ_right_eq_icc, sum_Ico_succ_top (by omega : j + 1 ≤ n)]
  have hTsum : ∑ r ∈ Ico j (n - 1), T (r + 2) = ∑ i ∈ Icc (j + 2) n, T i := by
    rw [← ico_succ_right_eq_icc]
    refine sum_bij (fun r _ ↦ r + 2) ?_ ?_ ?_ ?_
    · intro r hr
      rw [mem_Ico] at hr ⊢
      omega
    · intro r₁ _ r₂ _ h
      omega
    · intro i hi
      rw [mem_Ico] at hi
      refine ⟨i - 2, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r _; rfl
  rw [hTsum, ← hXsum]
  ring

/-- **Backward-replacement system-time identity**:
for every $n \ge 1$,
$$S_n = \max_{1 \le k \le n} \left(\sum_{i=k}^n X_i - \sum_{i=k+1}^n T_i\right).$$ -/
theorem systemTime_eq_sup'_partialSum (X T : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    systemTime X T n =
      (Icc 1 n).sup' ⟨1, left_mem_Icc.mpr hn⟩
        (fun k ↦ (∑ i ∈ Icc k n, X i) - ∑ i ∈ Icc (k + 1) n, T i) := by
  rw [systemTime_of_pos X T hn, ProbabilityTheory.lindleyWait_zero_eq_sup'_partialSum]
  let g : ℕ → ℝ := fun j ↦
    ProbabilityTheory.lindleyPartialSum (fun r ↦ X (r + 1)) (fun r ↦ T (r + 2)) j (n - 1)
  change (range (n - 1 + 1)).sup' nonempty_range_add_one g + X n = _
  have hadd :
      (range (n - 1 + 1)).sup' nonempty_range_add_one g + X n =
      (range (n - 1 + 1)).sup' nonempty_range_add_one (fun j ↦ g j + X n) := by
    refine le_antisymm ?_ (sup'_le _ _ fun j hj ↦ add_le_add (le_sup' g hj) le_rfl)
    rw [← le_sub_iff_add_le, sup'_le_iff]
    intro j hj
    exact le_sub_iff_add_le.mpr (le_sup' (fun r ↦ g r + X n) hj)
  rw [hadd]
  refine le_antisymm (sup'_le _ _ fun j hj ↦ ?_) (sup'_le _ _ fun k hk ↦ ?_)
  · have hjn : j ≤ n - 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    change g j + X n ≤ _
    rw [lindleyPartialSum_shift_eq X T hjn hn]
    exact le_sup' (fun k ↦ (∑ i ∈ Icc k n, X i) - ∑ i ∈ Icc (k + 1) n, T i)
      (mem_Icc.mpr ⟨by omega, by omega⟩)
  · rw [mem_Icc] at hk
    have hk1 : k - 1 ∈ range (n - 1 + 1) := mem_range.mpr (by omega)
    have hshift : g (k - 1) + X n =
        (∑ i ∈ Icc (k - 1 + 1) n, X i) - ∑ i ∈ Icc (k - 1 + 2) n, T i :=
      lindleyPartialSum_shift_eq X T (j := k - 1) (by omega) hn
    have hidx1 : k - 1 + 1 = k := by omega
    have hidx2 : k - 1 + 2 = k + 1 := by omega
    rw [hidx1, hidx2] at hshift
    rw [← hshift]
    exact le_sup' (fun j ↦ g j + X n) hk1

/-- Every suffix net-work sum $\sum_{i=k}^n X_i - \sum_{i=k+1}^n T_i$ ($1 \le k \le n$) is at most
`systemTime X T n`. -/
theorem partialSum_sub_le_systemTime (X T : ℕ → ℝ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∑ i ∈ Icc k n, X i) - (∑ i ∈ Icc (k + 1) n, T i) ≤ systemTime X T n := by
  have hn : 1 ≤ n := le_trans hk hkn
  rw [systemTime_eq_sup'_partialSum X T hn]
  exact le_sup' (fun j ↦ (∑ i ∈ Icc j n, X i) - ∑ i ∈ Icc (j + 1) n, T i)
    (mem_Icc.mpr ⟨hk, hkn⟩)

/-- Upper-bound characterization of `systemTime X T n` over `1 ≤ k ≤ n`. -/
theorem systemTime_le_iff (X T : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (b : ℝ) :
    systemTime X T n ≤ b ↔
      ∀ k ∈ Icc 1 n, (∑ i ∈ Icc k n, X i) - (∑ i ∈ Icc (k + 1) n, T i) ≤ b := by
  rw [systemTime_eq_sup'_partialSum X T hn]
  exact sup'_le_iff _ _

/-- Any FCFS service completion process $f_n$ satisfying $f_1 = a_1 + X_1$ and
$f_{n+1} = \max(f_n, a_{n+1}) + X_{n+1}$ with interarrival times $T_{n+1} = a_{n+1} - a_n$ has
sojourn time $f_n - a_n = S_n$ (`main.tex:324-326`). -/
theorem fcfsCompletion_sub_arrival_eq_systemTime {a f X T : ℕ → ℝ}
    (hf1 : f 1 = a 1 + X 1) (hf_succ : ∀ n, 1 ≤ n → f (n + 1) = max (f n) (a (n + 1)) + X (n + 1))
    (hT : ∀ n, 1 ≤ n → T (n + 1) = a (n + 1) - a n) :
    ∀ n, 1 ≤ n → f n - a n = systemTime X T n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [hf1, systemTime_one]
    ring
  | succ m hm ih =>
    rw [hf_succ m hm, systemTime_succ X T hm, ← ih, hT m hm]
    have hmax : max (f m) (a (m + 1)) - a (m + 1) = max 0 (f m - a m - (a (m + 1) - a m)) := by
      rcases le_total (f m) (a (m + 1)) with hle | hle
      · rw [max_eq_right hle, sub_self, max_eq_left (by linarith)]
      · rw [max_eq_left hle, max_eq_right (by linarith)]
        ring
    linarith [hmax]

end SystemTime

/-! ### Age-of-Information and Peak Age-of-Information -/

section AgeOfInformation

/-- Generation time $a(t)$ of the most recently delivered update among indices $1 \le k \le n$
whose service completion satisfies $f_k \le t$, defaulting to $a_0$ before any delivery. -/
noncomputable def latestDeliveredGenTime (a f : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  a ((((Icc 1 n).filter (fun k ↦ f k ≤ t)).sup id : ℕ))

/-- Age of Information $\Delta(t) \triangleq t - a(t)$ at the monitor. -/
noncomputable def ageOfInformation (a f : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  t - latestDeliveredGenTime a f n t

/-- Peak Age of Information $P_n \triangleq f_n - a_{n-1}$ immediately preceding delivery of the
$n$-th update. -/
noncomputable def peakAoI (a f : ℕ → ℝ) (n : ℕ) : ℝ :=
  f n - a (n - 1)

lemma ageOfInformation_apply (a f : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    ageOfInformation a f n t = t - latestDeliveredGenTime a f n t := by
  simp [ageOfInformation]

lemma peakAoI_apply (a f : ℕ → ℝ) (n : ℕ) :
    peakAoI a f n = f n - a (n - 1) := by
  simp [peakAoI]

/-- Decomposition $P_n = (a_n - a_{n-1}) + (f_n - a_n) = T_n + S_n$. -/
theorem peakAoI_eq_interarrival_add_systemTime (a f : ℕ → ℝ) (n : ℕ) :
    peakAoI a f n = (a n - a (n - 1)) + (f n - a n) := by
  rw [peakAoI_apply]
  ring

/-- At the delivery epoch $t = f_k$ ($1 \le k \le n$) under strictly increasing completion times
$f_1 < \dots < f_n$, the AoI drops to the system time $\Delta(f_k) = f_k - a_k$. -/
theorem ageOfInformation_at_delivery {a f : ℕ → ℝ} {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hf : StrictMonoOn f (Icc 1 n)) :
    ageOfInformation a f n (f k) = f k - a k := by
  have hk_mem : k ∈ ((Icc 1 n : Finset ℕ) : Set ℕ) := Finset.mem_coe.mpr (mem_Icc.mpr ⟨hk1, hkn⟩)
  have hsup : (((Icc 1 n).filter (fun j ↦ f j ≤ f k)).sup id : ℕ) = k := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun j hj ↦ ?_
      rw [mem_filter] at hj
      exact (hf.le_iff_le (Finset.mem_coe.mpr hj.1) hk_mem).mp hj.2
    · exact le_sup (f := id) (mem_filter.mpr ⟨mem_Icc.mpr ⟨hk1, hkn⟩, le_rfl⟩)
  simp [ageOfInformation, latestDeliveredGenTime, hsup]

/-- Between deliveries $f_{n-1} \le t < f_n$ ($2 \le n$) under strictly increasing completion
times $f_1 < \dots < f_n$, the AoI equals $t - a_{n-1}$, increasing linearly toward
$P_n = f_n - a_{n-1}$. -/
theorem ageOfInformation_between_deliveries {a f : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hf : StrictMonoOn f (Icc 1 n)) {t : ℝ} (ht1 : f (n - 1) ≤ t) (ht2 : t < f n) :
    ageOfInformation a f n t = t - a (n - 1) := by
  have hn_mem : n ∈ ((Icc 1 n : Finset ℕ) : Set ℕ) :=
    Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hsup : (((Icc 1 n).filter (fun j ↦ f j ≤ t)).sup id : ℕ) = n - 1 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun j hj ↦ ?_
      have hjf := mem_filter.mp hj
      have hj_mem : j ∈ ((Icc 1 n : Finset ℕ) : Set ℕ) := Finset.mem_coe.mpr hjf.1
      by_cases hnj : n ≤ j
      · exact False.elim (not_lt_of_ge (le_trans (hf.monotoneOn hn_mem hj_mem hnj) hjf.2) ht2)
      · simp only [id_eq]
        omega
    · exact le_sup (f := id) (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ht1⟩)
  simp [ageOfInformation, latestDeliveredGenTime, hsup]

/-- Strict dominance of $P_n$ over $\Delta(t)$ throughout $[f_{n-1}, f_n)$. -/
theorem ageOfInformation_lt_peakAoI {a f : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hf : StrictMonoOn f (Icc 1 n)) {t : ℝ} (ht1 : f (n - 1) ≤ t) (ht2 : t < f n) :
    ageOfInformation a f n t < peakAoI a f n := by
  rw [ageOfInformation_between_deliveries hn hf ht1 ht2, peakAoI_apply]
  linarith

/-- Expectation decomposition of Peak Age-of-Information (`\label{eq:e_paoi}`, `main.tex:349`,
`main.tex:639`): for integrable sample paths of interarrival times $T_n(\omega) = a_n(\omega) -
a_{n-1}(\omega)$ and system times $S_n(\omega) = f_n(\omega) - a_n(\omega)$ on an arbitrary
measure space $(\Omega, \mu)$,
$$\mathbb{E}[P_n] = \mathbb{E}[T_n] + \mathbb{E}[S_n].$$ -/
theorem integral_peakAoI_eq_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : MeasureTheory.Measure Ω}
    {a f : Ω → ℕ → ℝ} {n : ℕ}
    (hT : MeasureTheory.Integrable (fun ω ↦ a ω n - a ω (n - 1)) μ)
    (hS : MeasureTheory.Integrable (fun ω ↦ f ω n - a ω n) μ) :
    ∫ ω, peakAoI (a ω) (f ω) n ∂μ =
      (∫ ω, a ω n - a ω (n - 1) ∂μ) + ∫ ω, f ω n - a ω n ∂μ := by
  have hfun : (fun ω ↦ peakAoI (a ω) (f ω) n) =
      fun ω ↦ (a ω n - a ω (n - 1)) + (f ω n - a ω n) := by
    ext ω
    exact peakAoI_eq_interarrival_add_systemTime (a ω) (f ω) n
  rw [hfun, MeasureTheory.integral_add hT hS]

end AgeOfInformation

/-! ### GCLT Uncertainty Sets and Exact Worst-Case System Time -/

section UncertaintySets

/-- Parameterized service-time uncertainty set $\mathcal{U}_s$:
sequences $\mathbf{X}_n$ whose suffix averages over $k \in \{1, \dots, n\}$ satisfy
$$\frac{\sum_{i=k}^n X_i - (n - k + 1)/\mu}{(n - k + 1)^{1/\alpha}} \le \Gamma_s.$$ -/
def serviceUncertaintySet (n : ℕ) (μ α Γs : ℝ) : Set (ℕ → ℝ) :=
  { X | ∀ k ∈ Icc 1 n,
      ((∑ i ∈ Icc k n, X i) - ((n - k + 1 : ℕ) : ℝ) / μ) /
        (((n - k + 1 : ℕ) : ℝ) ^ (1 / α)) ≤ Γs }

/-- Parameterized interarrival-time uncertainty set $\mathcal{U}_a$:
sequences $\mathbf{T}_n$ whose suffix averages over $k \in \{0, \dots, n - 1\}$ satisfy
$$\frac{\sum_{i=k+1}^n T_i - (n - k)/\lambda}{(n - k)^{1/\alpha}} \ge -\Gamma_a.$$ -/
def interarrivalUncertaintySet (n : ℕ) (lam α Γa : ℝ) : Set (ℕ → ℝ) :=
  { T | ∀ k ∈ Icc 0 (n - 1),
      -Γa ≤ ((∑ i ∈ Icc (k + 1) n, T i) - ((n - k : ℕ) : ℝ) / lam) /
        (((n - k : ℕ) : ℝ) ^ (1 / α)) }

lemma mem_serviceUncertaintySet_iff {n : ℕ} {μ α Γs : ℝ} {X : ℕ → ℝ} :
    X ∈ serviceUncertaintySet n μ α Γs ↔
      ∀ k ∈ Icc 1 n,
        ((∑ i ∈ Icc k n, X i) - ((n - k + 1 : ℕ) : ℝ) / μ) /
          (((n - k + 1 : ℕ) : ℝ) ^ (1 / α)) ≤ Γs := Iff.rfl

lemma mem_interarrivalUncertaintySet_iff {n : ℕ} {lam α Γa : ℝ} {T : ℕ → ℝ} :
    T ∈ interarrivalUncertaintySet n lam α Γa ↔
      ∀ k ∈ Icc 0 (n - 1),
        -Γa ≤ ((∑ i ∈ Icc (k + 1) n, T i) - ((n - k : ℕ) : ℝ) / lam) /
          (((n - k : ℕ) : ℝ) ^ (1 / α)) := Iff.rfl

/-- Upper bound on suffix service sums for any `X ∈ serviceUncertaintySet n μ α Γs`. -/
theorem sum_le_of_mem_serviceUncertaintySet {n : ℕ} {μ α Γs : ℝ}
    {X : ℕ → ℝ} (hX : X ∈ serviceUncertaintySet n μ α Γs) {k : ℕ} (hk : k ∈ Icc 1 n) :
    ∑ i ∈ Icc k n, X i ≤
      ((n - k + 1 : ℕ) : ℝ) / μ + Γs * (((n - k + 1 : ℕ) : ℝ) ^ (1 / α)) := by
  have hk' := mem_Icc.mp hk
  have hnk1 : 0 < n - k + 1 := by omega
  have hpos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) ^ (1 / α) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hnk1) _
  have h := (div_le_iff₀ hpos).mp (hX k hk)
  linarith

/-- Lower bound on suffix interarrival sums for any `T ∈ interarrivalUncertaintySet n lam α Γa`
when `1 ≤ n` and `0 ≤ k ≤ n - 1`. -/
theorem le_sum_of_mem_interarrivalUncertaintySet {n : ℕ} (hn : 1 ≤ n) {lam α Γa : ℝ}
    {T : ℕ → ℝ} (hT : T ∈ interarrivalUncertaintySet n lam α Γa) {k : ℕ} (hk : k ∈ Icc 0 (n - 1)) :
    ((n - k : ℕ) : ℝ) / lam - Γa * (((n - k : ℕ) : ℝ) ^ (1 / α)) ≤
      ∑ i ∈ Icc (k + 1) n, T i := by
  have hk' := mem_Icc.mp hk
  have hnk : 0 < n - k := by omega
  have hpos : (0 : ℝ) < ((n - k : ℕ) : ℝ) ^ (1 / α) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hnk) _
  have h := (le_div_iff₀ hpos).mp (hT k hk)
  linarith

/-- Summand indexed by $d = n - k$ in the exact worst-case system time:
$$\frac{d + 1}{\mu} - \frac{d}{\lambda} + \Gamma_s (d + 1)^{1/\alpha} + \Gamma_a d^{1/\alpha}.$$ -/
noncomputable def worstCaseSummand (μ lam α Γs Γa : ℝ) (d : ℕ) : ℝ :=
  ((d + 1 : ℕ) : ℝ) / μ - (d : ℝ) / lam +
    Γs * (((d + 1 : ℕ) : ℝ) ^ (1 / α)) + Γa * ((d : ℝ) ^ (1 / α))

lemma worstCaseSummand_apply (μ lam α Γs Γa : ℝ) (d : ℕ) :
    worstCaseSummand μ lam α Γs Γa d =
      ((d + 1 : ℕ) : ℝ) / μ - (d : ℝ) / lam +
        Γs * (((d + 1 : ℕ) : ℝ) ^ (1 / α)) + Γa * ((d : ℝ) ^ (1 / α)) := by
  simp [worstCaseSummand]

/-- Exact worst-case system time $\hat{S}_n$ over $\mathcal{U}_a \times \mathcal{U}_s$:
$$\hat{S}_n = \max_{1 \le k \le n} \left\{ \frac{n - k + 1}{\mu} - \frac{n - k}{\lambda} +
\Gamma_s (n - k + 1)^{1/\alpha} + \Gamma_a (n - k)^{1/\alpha} \right\}$$
for $n \ge 1$, and $0$ for $n = 0$. -/
noncomputable def worstCaseSystemTime (n : ℕ) (μ lam α Γs Γa : ℝ) : ℝ :=
  if hn : 1 ≤ n then
    (Icc 1 n).sup' ⟨1, left_mem_Icc.mpr hn⟩ (fun k ↦ worstCaseSummand μ lam α Γs Γa (n - k))
  else 0

@[simp, grind =]
lemma worstCaseSystemTime_zero (μ lam α Γs Γa : ℝ) :
    worstCaseSystemTime 0 μ lam α Γs Γa = 0 := by
  simp [worstCaseSystemTime]

/-- Evaluates `worstCaseSystemTime` for `1 ≤ n`. -/
lemma worstCaseSystemTime_of_pos {n : ℕ} (hn : 1 ≤ n) (μ lam α Γs Γa : ℝ) :
    worstCaseSystemTime n μ lam α Γs Γa =
      (Icc 1 n).sup' ⟨1, left_mem_Icc.mpr hn⟩ (fun k ↦ worstCaseSummand μ lam α Γs Γa (n - k)) := by
  simp [worstCaseSystemTime, hn]

/-- Upper bound `systemTime X T n ≤ worstCaseSystemTime n μ lam α Γs Γa` for all
`(X, T) ∈ serviceUncertaintySet × interarrivalUncertaintySet`. -/
theorem systemTime_le_worstCaseSystemTime {n : ℕ} (hn : 1 ≤ n) {μ lam α Γs Γa : ℝ} (hα : 0 < α)
    {X T : ℕ → ℝ} (hX : X ∈ serviceUncertaintySet n μ α Γs)
    (hT : T ∈ interarrivalUncertaintySet n lam α Γa) :
    systemTime X T n ≤ worstCaseSystemTime n μ lam α Γs Γa := by
  rw [systemTime_le_iff X T hn, worstCaseSystemTime_of_pos hn]
  intro k hk
  have hk' := mem_Icc.mp hk
  have hXbound := sum_le_of_mem_serviceUncertaintySet hX hk
  have hTbound : ((n - k : ℕ) : ℝ) / lam - Γa * (((n - k : ℕ) : ℝ) ^ (1 / α)) ≤
      ∑ i ∈ Icc (k + 1) n, T i := by
    by_cases hkn : k = n
    · subst hkn
      rw [Nat.sub_self, Nat.cast_zero, Real.zero_rpow (one_div_ne_zero (ne_of_gt hα))]
      simp
    · exact le_sum_of_mem_interarrivalUncertaintySet hn hT (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hterm : (∑ i ∈ Icc k n, X i) - (∑ i ∈ Icc (k + 1) n, T i) ≤
      worstCaseSummand μ lam α Γs Γa (n - k) := by
    rw [worstCaseSummand_apply]
    linarith
  exact hterm.trans (le_sup' (fun j ↦ worstCaseSummand μ lam α Γs Γa (n - j)) hk)

private noncomputable def serviceEnvelope (μ α Γs : ℝ) (r : ℕ) : ℝ :=
  (r : ℝ) / μ + Γs * ((r : ℝ) ^ (1 / α))

private noncomputable def interarrivalEnvelope (lam α Γa : ℝ) (r : ℕ) : ℝ :=
  (r : ℝ) / lam - Γa * ((r : ℝ) ^ (1 / α))

private lemma sum_Icc_telescoping (g : ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n) :
    ∑ i ∈ Icc k n, (g (n - i + 1) - g (n - i)) = g (n - k + 1) - g 0 := by
  induction n, hkn using Nat.le_induction with
  | base =>
    simp [Icc_self]
  | succ m hkm ih =>
    have hsplit : Icc k (m + 1) = insert k (Icc (k + 1) (m + 1)) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hk_not_mem : k ∉ Icc (k + 1) (m + 1) := by
      simp [mem_Icc]
    rw [hsplit, sum_insert hk_not_mem]
    have hshift : ∑ i ∈ Icc (k + 1) (m + 1), (g (m + 1 - i + 1) - g (m + 1 - i)) =
        ∑ i ∈ Icc k m, (g (m - i + 1) - g (m - i)) := by
      refine sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        have hi' := mem_Icc.mp hi
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := mem_Icc.mp hi₁
        have h2 := mem_Icc.mp hi₂
        omega
      · intro j hj
        have hj' := mem_Icc.mp hj
        refine ⟨j + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        have hi' := mem_Icc.mp hi
        have ha : m + 1 - i + 1 = m - (i - 1) + 1 := by omega
        have hb : m + 1 - i = m - (i - 1) := by omega
        rw [ha, hb]
    rw [hshift, ih]
    have hsub : m + 1 - k = m - k + 1 := by omega
    rw [hsub]
    ring

/-- Explicit telescoping extremal service-time sequence $\hat{\mathbf{X}}_n \in \mathcal{U}_s$
achieving equality in all partial-sum constraints. -/
noncomputable def extremalServiceSeq (n : ℕ) (μ α Γs : ℝ) (i : ℕ) : ℝ :=
  serviceEnvelope μ α Γs (n - i + 1) - serviceEnvelope μ α Γs (n - i)

/-- Explicit telescoping extremal interarrival-time sequence $\hat{\mathbf{T}}_n \in \mathcal{U}_a$
achieving equality in all partial-sum constraints. -/
noncomputable def extremalInterarrivalSeq (n : ℕ) (lam α Γa : ℝ) (i : ℕ) : ℝ :=
  interarrivalEnvelope lam α Γa (n - i + 1) - interarrivalEnvelope lam α Γa (n - i)

/-- Exact partial-sum identity for `extremalServiceSeq` over `Icc k n` (`k ≤ n`). -/
theorem sum_extremalServiceSeq_eq (n : ℕ) {μ α Γs : ℝ} (hα : 0 < α) {k : ℕ} (hkn : k ≤ n) :
    ∑ i ∈ Icc k n, extremalServiceSeq n μ α Γs i =
      ((n - k + 1 : ℕ) : ℝ) / μ + Γs * (((n - k + 1 : ℕ) : ℝ) ^ (1 / α)) := by
  have htel := sum_Icc_telescoping (serviceEnvelope μ α Γs) hkn
  have h0 : serviceEnvelope μ α Γs 0 = 0 := by
    rw [serviceEnvelope, Nat.cast_zero, zero_div,
      Real.zero_rpow (one_div_ne_zero (ne_of_gt hα)), mul_zero, add_zero]
  rw [h0, sub_zero] at htel
  simpa [extremalServiceSeq, serviceEnvelope] using htel

/-- Exact partial-sum identity for `extremalInterarrivalSeq` over `Icc (k + 1) n` (`k ≤ n`). -/
theorem sum_extremalInterarrivalSeq_eq (n : ℕ) {lam α Γa : ℝ} (hα : 0 < α) {k : ℕ} (hkn : k ≤ n) :
    ∑ i ∈ Icc (k + 1) n, extremalInterarrivalSeq n lam α Γa i =
      ((n - k : ℕ) : ℝ) / lam - Γa * (((n - k : ℕ) : ℝ) ^ (1 / α)) := by
  by_cases hkeq : k = n
  · subst hkeq
    rw [Nat.sub_self, Nat.cast_zero, zero_div,
      Real.zero_rpow (one_div_ne_zero (ne_of_gt hα)), mul_zero, sub_zero]
    simp
  · have hk1 : k + 1 ≤ n := by omega
    have htel := sum_Icc_telescoping (interarrivalEnvelope lam α Γa) hk1
    have h0 : interarrivalEnvelope lam α Γa 0 = 0 := by
      rw [interarrivalEnvelope, Nat.cast_zero, zero_div,
        Real.zero_rpow (one_div_ne_zero (ne_of_gt hα)), mul_zero, sub_zero]
    have hidx : n - (k + 1) + 1 = n - k := by omega
    rw [hidx, h0, sub_zero] at htel
    simpa [extremalInterarrivalSeq, interarrivalEnvelope] using htel

/-- Membership `extremalServiceSeq n μ α Γs ∈ serviceUncertaintySet n μ α Γs` for `0 < α`. -/
theorem extremalServiceSeq_mem (n : ℕ) {μ α Γs : ℝ} (hα : 0 < α) :
    extremalServiceSeq n μ α Γs ∈ serviceUncertaintySet n μ α Γs := by
  intro k hk
  have hk' := mem_Icc.mp hk
  rw [sum_extremalServiceSeq_eq n hα hk'.2]
  have hnk1 : 0 < n - k + 1 := by omega
  have hpos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) ^ (1 / α) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hnk1) _
  rw [div_le_iff₀ hpos]
  linarith

/-- Membership `extremalInterarrivalSeq n lam α Γa ∈ interarrivalUncertaintySet n lam α Γa`
for `1 ≤ n` and `0 < α`. -/
theorem extremalInterarrivalSeq_mem {n : ℕ} (hn : 1 ≤ n) {lam α Γa : ℝ} (hα : 0 < α) :
    extremalInterarrivalSeq n lam α Γa ∈ interarrivalUncertaintySet n lam α Γa := by
  intro k hk
  have hk' := mem_Icc.mp hk
  rw [sum_extremalInterarrivalSeq_eq n hα (by omega : k ≤ n)]
  have hnk : 0 < n - k := by omega
  have hpos : (0 : ℝ) < ((n - k : ℕ) : ℝ) ^ (1 / α) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hnk) _
  rw [le_div_iff₀ hpos]
  linarith

/-- Attainment of `worstCaseSystemTime` by `(extremalServiceSeq, extremalInterarrivalSeq)`. -/
theorem systemTime_extremal_eq {n : ℕ} (hn : 1 ≤ n) {μ lam α Γs Γa : ℝ} (hα : 0 < α) :
    systemTime (extremalServiceSeq n μ α Γs) (extremalInterarrivalSeq n lam α Γa) n =
      worstCaseSystemTime n μ lam α Γs Γa := by
  rw [systemTime_eq_sup'_partialSum _ _ hn, worstCaseSystemTime_of_pos hn]
  refine sup'_congr _ rfl fun k hk ↦ ?_
  have hk' := mem_Icc.mp hk
  rw [sum_extremalServiceSeq_eq n hα hk'.2, sum_extremalInterarrivalSeq_eq n hα hk'.2,
    worstCaseSummand_apply]
  ring

/-- **Exact worst-case system time characterization**: for every $n \ge 1$ and $\alpha > 0$,
$$\sup_{\mathbf{T}_n \in \mathcal{U}_a} \sup_{\mathbf{X}_n \in \mathcal{U}_s}
S_n(\mathbf{X}_n, \mathbf{T}_n) = \hat{S}_n.$$ -/
theorem worstCaseSystemTime_eq_sSup {n : ℕ} (hn : 1 ≤ n) {μ lam α Γs Γa : ℝ} (hα : 0 < α) :
    sSup { v : ℝ | ∃ T ∈ interarrivalUncertaintySet n lam α Γa,
      ∃ X ∈ serviceUncertaintySet n μ α Γs, v = systemTime X T n } =
      worstCaseSystemTime n μ lam α Γs Γa := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · exact ⟨_, ⟨_, extremalInterarrivalSeq_mem hn hα, _, extremalServiceSeq_mem n hα, rfl⟩⟩
    · rintro v ⟨T, hT, X, hX, rfl⟩
      exact systemTime_le_worstCaseSystemTime hn hα hX hT
  · refine le_csSup ?_ ?_
    · refine ⟨worstCaseSystemTime n μ lam α Γs Γa, ?_⟩
      rintro v ⟨T, hT, X, hX, rfl⟩
      exact systemTime_le_worstCaseSystemTime hn hα hX hT
    · exact ⟨_, extremalInterarrivalSeq_mem hn hα, _, extremalServiceSeq_mem n hα,
        (systemTime_extremal_eq hn hα).symm⟩

end UncertaintySets

/-! ### Second-Moment Variability Parameter Mapping -/

section VariabilityParameters

/-- Interarrival variability parameter $\Gamma_a \triangleq \sigma_a$. -/
noncomputable def adaptedVariabilityInterarrival (σa : ℝ) : ℝ := σa

/-- Service variability parameter
$\Gamma_s \triangleq \sqrt{\theta_0 + \theta_1 \sigma_s^2 + \theta_2 \sigma_a^2 \rho^2} -
\sigma_a$. -/
noncomputable def adaptedVariabilityService (θ₀ θ₁ θ₂ σa σs ρ : ℝ) : ℝ :=
  Real.sqrt (θ₀ + θ₁ * σs ^ 2 + θ₂ * σa ^ 2 * ρ ^ 2) - σa

lemma adaptedVariabilityInterarrival_apply (σa : ℝ) :
    adaptedVariabilityInterarrival σa = σa := by
  simp [adaptedVariabilityInterarrival]

lemma adaptedVariabilityService_apply (θ₀ θ₁ θ₂ σa σs ρ : ℝ) :
    adaptedVariabilityService θ₀ θ₁ θ₂ σa σs ρ =
      Real.sqrt (θ₀ + θ₁ * σs ^ 2 + θ₂ * σa ^ 2 * ρ ^ 2) - σa := by
  simp [adaptedVariabilityService]

end VariabilityParameters

/-! ### Intended-Domain Non-Vacuity Witness -/

section SanityChecks

/-- Intended-domain inhabitation witness: for $\lambda = 1/2, \mu = 1, \alpha = 2, \Gamma_s = 1,
\Gamma_a = 1, n = 4$, both uncertainty sets are jointly inhabited by extremal trajectories and
`worstCaseSystemTime` is strictly positive. -/
theorem singleSource_systemModel_nonvacuous_witness :
    ∃ (X T : ℕ → ℝ),
      X ∈ serviceUncertaintySet 4 1 2 1 ∧
      T ∈ interarrivalUncertaintySet 4 (1 / 2) 2 1 ∧
      systemTime X T 4 = worstCaseSystemTime 4 1 (1 / 2) 2 1 1 ∧
      0 < worstCaseSystemTime 4 1 (1 / 2) 2 1 1 := by
  refine ⟨extremalServiceSeq 4 1 2 1, extremalInterarrivalSeq 4 (1 / 2) 2 1,
    extremalServiceSeq_mem 4 (by norm_num), extremalInterarrivalSeq_mem (by omega) (by norm_num),
    systemTime_extremal_eq (by omega) (by norm_num), ?_⟩
  rw [worstCaseSystemTime_of_pos (by omega)]
  have h1 : worstCaseSummand 1 (1 / 2) 2 1 1 (4 - 4) ≤
      (Icc 1 4).sup' ⟨1, left_mem_Icc.mpr (by omega)⟩
        (fun k ↦ worstCaseSummand 1 (1 / 2) 2 1 1 (4 - k)) :=
    le_sup' (fun k ↦ worstCaseSummand 1 (1 / 2) 2 1 1 (4 - k)) (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hpos : 0 < worstCaseSummand 1 (1 / 2) 2 1 1 (4 - 4) := by
    rw [worstCaseSummand_apply]
    norm_num
  linarith

end SanityChecks

end Papers.arxiv_2302_06719
