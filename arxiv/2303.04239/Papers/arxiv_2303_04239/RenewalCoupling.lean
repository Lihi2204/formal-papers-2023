module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher DuPre, "Yet Another
   Quantitative Harris Theorem", arXiv:2303.04239v1, https://arxiv.org/abs/2303.04239v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04239.TransferTools
public import TauCeti.Probability.Kernel.Composition.ParallelComp
public import TauCeti.Probability.MarkovChain.Coupling.Basic

/-!
# Discrete Renewal Coupling and Stationary Delay (Appendix B of `arXiv:2303.04239`)

Formalization of the renewal-theoretic bridge and coupling bound in Appendix B (L133–171) of
Christopher DuPre, *Yet Another Quantitative Harris Theorem* (`arXiv:2303.04239`):

* `predMeasure`, `ennreal_ofReal_renewalSeq_eq_countdownKernel_pow`: identification of
  `renewalSeq` with the zero-state return probabilities of `forwardRecurrenceKernel p` via
  TauCeti's `countdownKernel`.
* `eMeasure`, `isProbabilityMeasure_eMeasure`, `invariant_eMeasure`,
  `delayedRenewalSeq_stationaryDelay_eq`: construction of the stationary delay distribution `e(n)`
  from TauCeti's `countdownInvariantMeasure`, proof that it is an invariant probability measure
  for `forwardRecurrenceKernel p`, and proof that `e * u = π(1)`.
* `markovChainLaw_map_splicedCoord`, `abs_renewalSeq_sub_stationaryLimit_le`,
  `tsum_abs_renewalSeq_sub_mul_pow_le`: path-coupling theorem for `splicedCoord` and the
  geometric tail bound on `∑' n, |u(n + 1) - π(1)| * r₂ ^ (n + 1)`.
-/

noncomputable section

namespace Papers.arxiv_2303_04239

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

public section

/-! ### 1. Countdown Kernel Bridge and Stationary Delay Measure `eMeasure` -/

section CountdownBridge

/-- Shifted increment measure `(incrementMeasure p).map Nat.pred` serving as the reset law of
`forwardRecurrenceKernel p`. -/
def predMeasure (p : ℕ → ℝ) : Measure ℕ :=
  (incrementMeasure p).map Nat.pred

/-- Definitional unfolding of `predMeasure`. -/
theorem predMeasure_def (p : ℕ → ℝ) :
    predMeasure p = (incrementMeasure p).map Nat.pred := by rfl

/-- Evaluation of `predMeasure p` on any set `s : Set ℕ`. -/
@[simp]
theorem predMeasure_apply (p : ℕ → ℝ) (s : Set ℕ) :
    predMeasure p s = incrementMeasure p (Nat.pred ⁻¹' s) := by
  rw [predMeasure_def,
    Measure.map_apply (measurable_of_countable _) (to_countable s).measurableSet]

/-- Identification of `forwardRecurrenceKernel p` with `(predMeasure p).countdownKernel`. -/
theorem forwardRecurrenceKernel_eq_countdownKernel (p : ℕ → ℝ) :
    forwardRecurrenceKernel p = (predMeasure p).countdownKernel := by
  rw [forwardRecurrenceKernel_def, predMeasure_def]

/-- Singleton masses of `predMeasure p` under `IsIncrementDist p`:
`predMeasure p {k} = p (k + 1)`. -/
theorem predMeasure_singleton {p : ℕ → ℝ} (hp : IsIncrementDist p) (k : ℕ) :
    predMeasure p {k} = ENNReal.ofReal (p (k + 1)) := by
  rw [predMeasure_apply]
  rcases k with _ | k
  · have hpre : Nat.pred ⁻¹' ({0} : Set ℕ) = ({0} : Set ℕ) ∪ {1} := by
      ext m
      simp only [mem_preimage, mem_singleton_iff, mem_union, Nat.pred_eq_sub_one]
      omega
    rw [hpre, measure_union (by simp) (measurableSet_singleton 1), hp.incrementMeasure_zero,
      zero_add, incrementMeasure_singleton]
  · have hpre : Nat.pred ⁻¹' ({k + 1} : Set ℕ) = {k + 2} := by
      ext m
      simp only [mem_preimage, mem_singleton_iff, Nat.pred_eq_sub_one]
      omega
    rw [hpre, incrementMeasure_singleton]

/-- Tail masses of `predMeasure p`: `predMeasure p [j, ∞) = ∑' m, p (j + 1 + m)`. -/
theorem predMeasure_Ici {p : ℕ → ℝ} (hp : IsIncrementDist p) (j : ℕ) :
    predMeasure p (Ici j) = ENNReal.ofReal (∑' m : ℕ, p (j + 1 + m)) := by
  have hpos : ∀ᵐ n ∂incrementMeasure p, n ≠ 0 := by
    rw [ae_iff]
    simpa using hp.incrementMeasure_zero
  have hcongr : incrementMeasure p (Nat.pred ⁻¹' Ici j) = incrementMeasure p (Ici (j + 1)) := by
    refine measure_congr ?_
    filter_upwards [hpos] with n hn
    change n.pred ∈ Ici j ↔ n ∈ Ici (j + 1)
    simp only [mem_Ici, Nat.pred_eq_sub_one]
    omega
  have hIci : Ici (j + 1) = ⋃ m : ℕ, ({j + 1 + m} : Set ℕ) := by
    ext n
    simp only [mem_Ici, mem_iUnion, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨n - (j + 1), by omega⟩, fun ⟨m, hm⟩ ↦ by omega⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ ↦ ({j + 1 + m} : Set ℕ)) := by
    intro a b hab
    simp only [Function.onFun, Set.disjoint_singleton, ne_eq]
    omega
  have hsumm : Summable fun m : ℕ ↦ p (j + 1 + m) :=
    hp.summable.comp_injective (add_right_injective (j + 1))
  rw [predMeasure_apply, hcongr, hIci, measure_iUnion hdisj fun _ ↦ measurableSet_singleton _]
  simp_rw [incrementMeasure_singleton]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hp.nonneg _) hsumm).symm

/-- `predMeasure p` is a probability measure whenever `IsIncrementDist p`. -/
theorem isProbabilityMeasure_predMeasure {p : ℕ → ℝ} (hp : IsIncrementDist p) :
    IsProbabilityMeasure (predMeasure p) := by
  have : IsProbabilityMeasure (incrementMeasure p) := hp.isProbabilityMeasure_incrementMeasure
  refine ⟨?_⟩
  rw [predMeasure_def, Measure.map_apply (measurable_of_countable _) .univ, Set.preimage_univ,
    measure_univ]

/-- Every value of the zero-delay renewal sequence `renewalSeq p n` is nonnegative. -/
theorem renewalSeq_nonneg {p : ℕ → ℝ} (hp : IsIncrementDist p) (n : ℕ) :
    0 ≤ renewalSeq p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [renewalSeq_zero]; exact zero_le_one
    | succ n =>
      rw [renewalSeq_succ]
      exact Finset.sum_nonneg fun k hk ↦
        mul_nonneg (hp.nonneg _) (ih (n - k) (by have := Finset.mem_range.mp hk; omega))

/-- Identification of `ENNReal.ofReal (renewalSeq p n)` with the `n`-step zero-to-zero
transition probability of `forwardRecurrenceKernel p`. -/
theorem ennreal_ofReal_renewalSeq_eq_countdownKernel_pow {p : ℕ → ℝ} (hp : IsIncrementDist p)
    (n : ℕ) :
    ENNReal.ofReal (renewalSeq p n) = ((forwardRecurrenceKernel p) ^ n) 0 {0} := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [renewalSeq_zero, ENNReal.ofReal_one, pow_zero, Kernel.one_def, Kernel.id_apply]
      simp
    | succ n =>
      rw [renewalSeq_succ, ENNReal.ofReal_sum_of_nonneg fun k hk ↦ mul_nonneg (hp.nonneg _)
        (renewalSeq_nonneg hp (n - k)), forwardRecurrenceKernel_eq_countdownKernel,
        Measure.countdownKernel_pow_succ_apply_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt : n - k < n + 1 := by have := Finset.mem_range.mp hk; omega
      rw [ENNReal.ofReal_mul (hp.nonneg _), predMeasure_singleton hp k, ih (n - k) hlt,
        forwardRecurrenceKernel_eq_countdownKernel]

/-- Every value of `renewalSeq p n` is at most `1` under `IsIncrementDist p`. -/
theorem renewalSeq_le_one {p : ℕ → ℝ} (hp : IsIncrementDist p) (n : ℕ) :
    renewalSeq p n ≤ 1 := by
  have : IsMarkovKernel (forwardRecurrenceKernel p) := hp.isMarkovKernel_forwardRecurrenceKernel
  have hle : ENNReal.ofReal (renewalSeq p n) ≤ ENNReal.ofReal 1 := by
    rw [ennreal_ofReal_renewalSeq_eq_countdownKernel_pow hp n, ENNReal.ofReal_one]
    exact prob_le_one
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle

/-- Exponential moment integrability `∑' n, p n * r ^ n < ∞` (`1 < r`) implies finite mean
`∑' n, n * p n < ∞`, with mean at least `1`. -/
theorem summable_nat_mul_increment {p : ℕ → ℝ} (hp : IsIncrementDist p) {r : ℝ} (hr : 1 < r)
    (hsumm : Summable (fun n ↦ p n * r ^ n)) :
    Summable (fun n : ℕ ↦ (n : ℝ) * p n) ∧ 1 ≤ ∑' n : ℕ, (n : ℝ) * p n := by
  have hrm : 0 < r - 1 := sub_pos.mpr hr
  have hle (n : ℕ) : (n : ℝ) * p n ≤ (r - 1)⁻¹ * (p n * r ^ n) := by
    have hbern : 1 + (n : ℝ) * (r - 1) ≤ r ^ n := by
      simpa [add_sub_cancel] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) n
    have hn_le : (n : ℝ) ≤ (r - 1)⁻¹ * r ^ n := by
      have hmul : (n : ℝ) * (r - 1) ≤ r ^ n := by linarith
      calc (n : ℝ) = ((n : ℝ) * (r - 1)) * (r - 1)⁻¹ := by field_simp [hrm.ne']
        _ ≤ r ^ n * (r - 1)⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hrm.le)
        _ = (r - 1)⁻¹ * r ^ n := mul_comm _ _
    calc (n : ℝ) * p n ≤ ((r - 1)⁻¹ * r ^ n) * p n :=
          mul_le_mul_of_nonneg_right hn_le (hp.nonneg n)
      _ = (r - 1)⁻¹ * (p n * r ^ n) := by ring
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) * p n) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hp.nonneg n)) hle
      (hsumm.mul_left (r - 1)⁻¹)
  have h1 : ∀ n : ℕ, p n ≤ (n : ℝ) * p n := fun n ↦ by
    cases n with
    | zero => simp [hp.zero]
    | succ k =>
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      simpa using mul_le_mul_of_nonneg_right hk1 (hp.nonneg (k + 1))
  refine ⟨hs, ?_⟩
  rw [← hp.tsum_eq_one]
  exact hp.summable.tsum_le_tsum h1 hs

/-- For any increment distribution with summable mean, `1 ≤ ∑' n, n * p n`. -/
theorem one_le_tsum_nat_mul_increment {p : ℕ → ℝ} (hp : IsIncrementDist p)
    (hmean : Summable (fun n : ℕ ↦ (n : ℝ) * p n)) :
    1 ≤ ∑' n : ℕ, (n : ℝ) * p n := by
  have h1 : ∀ n : ℕ, p n ≤ (n : ℝ) * p n := fun n ↦ by
    cases n with
    | zero => simp [hp.zero]
    | succ k =>
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      simpa using mul_le_mul_of_nonneg_right hk1 (hp.nonneg (k + 1))
  rw [← hp.tsum_eq_one]
  exact hp.summable.tsum_le_tsum h1 hmean

/-- Positivity of `stationaryLimit p` when the mean increment is finite. -/
theorem stationaryLimit_pos {p : ℕ → ℝ} (hp : IsIncrementDist p)
    (hmean : Summable (fun n : ℕ ↦ (n : ℝ) * p n)) :
    0 < stationaryLimit p := by
  rw [stationaryLimit_def]
  exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_tsum_nat_mul_increment hp hmean))

/-- Upper bound `stationaryLimit p ≤ 1` when the mean increment is finite. -/
theorem stationaryLimit_le_one {p : ℕ → ℝ} (hp : IsIncrementDist p)
    (hmean : Summable (fun n : ℕ ↦ (n : ℝ) * p n)) :
    stationaryLimit p ≤ 1 := by
  rw [stationaryLimit_def]
  exact inv_le_one_of_one_le₀ (one_le_tsum_nat_mul_increment hp hmean)

/-- Nonnegativity of `stationaryDelay p n` for any `p : ℕ → ℝ` and `n : ℕ`. -/
theorem stationaryDelay_nonneg {p : ℕ → ℝ} (hp : IsIncrementDist p) (n : ℕ) :
    0 ≤ stationaryDelay p n := by
  rw [stationaryDelay_def]
  exact div_nonneg (tsum_nonneg fun j ↦ hp.nonneg _)
    (tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg k) (hp.nonneg k))

/-- At `n = 0`, `stationaryDelay p 0 = stationaryLimit p`. -/
theorem stationaryDelay_zero {p : ℕ → ℝ} (hp : IsIncrementDist p) :
    stationaryDelay p 0 = stationaryLimit p := by
  rw [stationaryDelay_def, stationaryLimit_def]
  have hsum : (∑' j : ℕ, p (0 + 1 + j)) = 1 := by
    simpa [Nat.zero_add, Nat.add_comm] using hp.tsum_succ_eq_one
  rw [hsum, one_div]

/-- Stationary forward-recurrence delay measure `eMeasure p` obtained by normalizing
`(predMeasure p).countdownInvariantMeasure`. -/
def eMeasure (p : ℕ → ℝ) : Measure ℕ :=
  ((predMeasure p).countdownInvariantMeasure Set.univ)⁻¹ •
    (predMeasure p).countdownInvariantMeasure

/-- Definitional unfolding of `eMeasure`. -/
theorem eMeasure_def (p : ℕ → ℝ) :
    eMeasure p =
      ((predMeasure p).countdownInvariantMeasure Set.univ)⁻¹ •
        (predMeasure p).countdownInvariantMeasure := by rfl

/-- Evaluation of `eMeasure p` on any set `s : Set ℕ`. -/
@[simp]
theorem eMeasure_apply (p : ℕ → ℝ) (s : Set ℕ) :
    eMeasure p s =
      ((predMeasure p).countdownInvariantMeasure Set.univ)⁻¹ *
        (predMeasure p).countdownInvariantMeasure s := by
  rw [eMeasure_def, _root_.smul_apply, smul_eq_mul]

/-- The total mass of `(predMeasure p).countdownInvariantMeasure` equals `ENNReal.ofReal` of
the mean increment `∑' n, n * p n`. -/
theorem countdownInvariantMeasure_predMeasure_univ {p : ℕ → ℝ} (hp : IsIncrementDist p)
    (hmean : Summable (fun n : ℕ ↦ (n : ℝ) * p n)) :
    (predMeasure p).countdownInvariantMeasure Set.univ =
      ENNReal.ofReal (∑' n : ℕ, (n : ℝ) * p n) := by
  rw [predMeasure_def,
    Measure.countdownInvariantMeasure_map_pred_univ (incrementMeasure p) hp.incrementMeasure_zero,
    lintegral_countable']
  simp_rw [incrementMeasure_singleton]
  have hterm (n : ℕ) : (n : ℝ≥0∞) * ENNReal.ofReal (p n) = ENNReal.ofReal ((n : ℝ) * p n) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  simp_rw [hterm]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hp.nonneg n)) hmean).symm

/-- Singleton masses of `eMeasure p` equal `ENNReal.ofReal (stationaryDelay p j)`. -/
theorem eMeasure_singleton {p : ℕ → ℝ} (hp : IsIncrementDist p)
    (hmean : Summable (fun n : ℕ ↦ (n : ℝ) * p n)) (j : ℕ) :
    eMeasure p {j} = ENNReal.ofReal (stationaryDelay p j) := by
  have hm_ge1 : 1 ≤ ∑' k : ℕ, (k : ℝ) * p k := one_le_tsum_nat_mul_increment hp hmean
  have hm_pos : 0 < ∑' k : ℕ, (k : ℝ) * p k := zero_lt_one.trans_le hm_ge1
  rw [eMeasure_apply, countdownInvariantMeasure_predMeasure_univ hp hmean,
    Measure.countdownInvariantMeasure_singleton, predMeasure_Ici hp j,
    ← ENNReal.ofReal_inv_of_pos hm_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le),
    stationaryDelay_def, div_eq_inv_mul]

/-- At `0`, `eMeasure p {0} = ENNReal.ofReal (stationaryLimit p)`. -/
theorem eMeasure_zero {p : ℕ → ℝ} (hp : IsIncrementDist p)
    (hmean : Summable (fun n : ℕ ↦ (n : ℝ) * p n)) :
    eMeasure p {0} = ENNReal.ofReal (stationaryLimit p) := by
  rw [eMeasure_singleton hp hmean 0, stationaryDelay_zero hp]

/-- `eMeasure p` is a probability measure whenever `IsIncrementDist p` and the mean is finite. -/
theorem isProbabilityMeasure_eMeasure {p : ℕ → ℝ} (hp : IsIncrementDist p)
    (hmean : Summable (fun n : ℕ ↦ (n : ℝ) * p n)) :
    IsProbabilityMeasure (eMeasure p) := by
  have : IsProbabilityMeasure (predMeasure p) := isProbabilityMeasure_predMeasure hp
  have huniv : ∫⁻ j, (j + 1 : ℝ≥0∞) ∂(predMeasure p) ≠ ⊤ := by
    rw [← Measure.countdownInvariantMeasure_univ,
      countdownInvariantMeasure_predMeasure_univ hp hmean]
    exact ENNReal.ofReal_ne_top
  have hprob :=
    (Measure.isProbabilityMeasure_inv_mean_smul_countdownInvariantMeasure_iff (predMeasure p)).mpr
      huniv
  rwa [← Measure.countdownInvariantMeasure_univ, ← eMeasure_def] at hprob

/-- The stationary delay weights `stationaryDelay p` sum to `1`. -/
theorem hasSum_stationaryDelay {p : ℕ → ℝ} (hp : IsIncrementDist p)
    (hmean : Summable (fun n : ℕ ↦ (n : ℝ) * p n)) :
    HasSum (stationaryDelay p) 1 := by
  have : IsProbabilityMeasure (eMeasure p) := isProbabilityMeasure_eMeasure hp hmean
  have htsum_enn : (∑' j : ℕ, ENNReal.ofReal (stationaryDelay p j)) = 1 := by
    have huniv : (⋃ j : ℕ, ({j} : Set ℕ)) = Set.univ := by ext j; simp
    have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ ↦ ({j} : Set ℕ)) := by
      intro a b hab
      simp [Function.onFun, hab]
    have hm := measure_iUnion (μ := eMeasure p) hdisj fun j ↦ measurableSet_singleton j
    rw [huniv, measure_univ] at hm
    simp_rw [eMeasure_singleton hp hmean] at hm
    exact hm.symm
  have hrange (N : ℕ) : ∑ j ∈ Finset.range N, stationaryDelay p j ≤ 1 := by
    have hle : ENNReal.ofReal (∑ j ∈ Finset.range N, stationaryDelay p j) ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ stationaryDelay_nonneg hp j, ENNReal.ofReal_one,
        ← htsum_enn]
      exact sum_le_tsum (Finset.range N)
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle
  have hsumm : Summable (stationaryDelay p) :=
    summable_of_sum_range_le (stationaryDelay_nonneg hp) hrange
  have hreal_eq : ENNReal.ofReal (∑' j : ℕ, stationaryDelay p j) = ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (stationaryDelay_nonneg hp) hsumm,
      htsum_enn, ENNReal.ofReal_one]
  have hsum_one : ∑' j : ℕ, stationaryDelay p j = 1 :=
    (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun j ↦ stationaryDelay_nonneg hp j)
      zero_le_one).mp hreal_eq
  exact hsum_one ▸ hsumm.hasSum

/-- `eMeasure p` is an invariant probability measure for `forwardRecurrenceKernel p`. -/
theorem invariant_eMeasure {p : ℕ → ℝ} (hp : IsIncrementDist p) :
    (forwardRecurrenceKernel p).Invariant (eMeasure p) := by
  have : IsProbabilityMeasure (predMeasure p) := isProbabilityMeasure_predMeasure hp
  have hinv := Measure.invariant_inv_mean_smul_countdownInvariantMeasure (predMeasure p)
  rwa [← Measure.countdownInvariantMeasure_univ, ← eMeasure_def,
    ← forwardRecurrenceKernel_eq_countdownKernel] at hinv

/-- Nonnegativity of `delayedRenewalSeq p d n` for nonnegative `d` under `IsIncrementDist p`. -/
theorem delayedRenewalSeq_nonneg {p d : ℕ → ℝ} (hp : IsIncrementDist p) (hd : ∀ n, 0 ≤ d n)
    (n : ℕ) :
    0 ≤ delayedRenewalSeq p d n := by
  rw [delayedRenewalSeq_def, seqConv_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hd k) (renewalSeq_nonneg hp (n - k))

/-- Equilibrium renewal identity: `(e * u)(n) = π(1)` for every `n : ℕ`. -/
theorem delayedRenewalSeq_stationaryDelay_eq {p : ℕ → ℝ} (hp : IsIncrementDist p)
    (hmean : Summable (fun n : ℕ ↦ (n : ℝ) * p n)) (n : ℕ) :
    delayedRenewalSeq p (stationaryDelay p) n = stationaryLimit p := by
  have hinv : (forwardRecurrenceKernel p).Invariant (eMeasure p) := invariant_eMeasure hp
  have hpow := hinv.pow_comp n
  have hcomp : (((forwardRecurrenceKernel p) ^ n) ∘ₘ eMeasure p) {0} = eMeasure p {0} := by
    rw [hpow]
  rw [Measure.bind_apply (measurableSet_singleton 0)
      ((forwardRecurrenceKernel p) ^ n).measurable.aemeasurable,
    lintegral_countable', eMeasure_zero hp hmean] at hcomp
  have hzero_out : ∀ j ∉ Finset.range (n + 1),
      ((forwardRecurrenceKernel p) ^ n) j {0} * eMeasure p {j} = 0 := by
    intro j hj
    have hlt : n < j := by simpa [Finset.mem_range] using hj
    rw [forwardRecurrenceKernel_eq_countdownKernel,
      Measure.countdownKernel_pow_apply_zero_of_lt (predMeasure p) hlt, zero_mul]
  rw [tsum_eq_sum hzero_out] at hcomp
  have hterm (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      ((forwardRecurrenceKernel p) ^ n) j {0} * eMeasure p {j} =
        ENNReal.ofReal (stationaryDelay p j * renewalSeq p (n - j)) := by
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hadd : n = j + (n - j) := by omega
    conv_lhs =>
      rw [forwardRecurrenceKernel_eq_countdownKernel, hadd,
        Measure.countdownKernel_pow_add_apply (predMeasure p) j (n - j),
        ← forwardRecurrenceKernel_eq_countdownKernel]
    rw [← ennreal_ofReal_renewalSeq_eq_countdownKernel_pow hp (n - j),
      eMeasure_singleton hp hmean j, mul_comm,
      ENNReal.ofReal_mul (stationaryDelay_nonneg hp j)]
  have hsum_eq :
      ENNReal.ofReal (delayedRenewalSeq p (stationaryDelay p) n) =
        ENNReal.ofReal (stationaryLimit p) := by
    rw [delayedRenewalSeq_def, seqConv_def,
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦
        mul_nonneg (stationaryDelay_nonneg hp j) (renewalSeq_nonneg hp (n - j))]
    rw [Finset.sum_congr rfl hterm] at hcomp
    exact hcomp
  exact (ENNReal.ofReal_eq_ofReal_iff
    (delayedRenewalSeq_nonneg hp (stationaryDelay_nonneg hp) n)
    (stationaryLimit_pos hp hmean).le).mp hsum_eq

end CountdownBridge

/-! ### 2. Path-Coupling Inequality and Geometric Tail Bound -/

section CouplingInequality

/-- At time `0`, `splicedCoord ω 0 = (ω 0).1`, even if `ω 0 = (0, 0)`. -/
@[simp]
theorem splicedCoord_zero (ω : ℕ → ℕ × ℕ) :
    splicedCoord ω 0 = (ω 0).1 := by
  rw [splicedCoord_def, Nat.cast_zero]
  by_cases h0 : ω 0 = (0, 0)
  · have hct : couplingTime ω = 0 := by
      rw [couplingTime_def]
      exact firstEntryTime_eq_zero_of_mem (Set.mem_singleton_iff.mpr h0)
    simp [hct, h0]
  · have hne : couplingTime ω ≠ 0 := by
      rw [couplingTime_def, ne_eq, firstEntryTime_eq_zero_iff]
      exact h0
    have hpos : (0 : WithTop ℕ) < couplingTime ω := bot_lt_iff_ne_bot.mpr hne
    simp [hpos]

/-- Once `couplingTime ω ≤ n`, `splicedCoord ω n` follows the second coordinate. -/
theorem splicedCoord_of_couplingTime_le {ω : ℕ → ℕ × ℕ} {n : ℕ}
    (h : couplingTime ω ≤ (n : WithTop ℕ)) :
    splicedCoord ω n = (ω n).2 := by
  rw [splicedCoord_def]
  simp [not_lt_of_ge h]

/-- Strictly before `couplingTime ω`, `splicedCoord ω n` follows the first coordinate. -/
theorem splicedCoord_of_lt_couplingTime {ω : ℕ → ℕ × ℕ} {n : ℕ}
    (h : (n : WithTop ℕ) < couplingTime ω) :
    splicedCoord ω n = (ω n).1 := by
  rw [splicedCoord_def]
  simp [h]

/-- If `(n : WithTop ℕ) < couplingTime ω`, then `splicedCoord ω (n + 1) = (ω (n + 1)).1` even
when coupling happens at step `n + 1` (since `ω (n + 1) = (0, 0)` there). -/
theorem splicedCoord_succ_of_lt_couplingTime {ω : ℕ → ℕ × ℕ} {n : ℕ}
    (h : (n : WithTop ℕ) < couplingTime ω) :
    splicedCoord ω (n + 1) = (ω (n + 1)).1 := by
  by_cases hsucc : ((n + 1 : ℕ) : WithTop ℕ) < couplingTime ω
  · exact splicedCoord_of_lt_couplingTime hsucc
  · have hle : couplingTime ω ≤ ((n + 1 : ℕ) : WithTop ℕ) := le_of_not_gt hsucc
    rw [couplingTime_def, firstEntryTime_le_iff] at hle
    obtain ⟨k, hk_le, hk_mem⟩ := hle
    have h00 : ω k = (0, 0) := Set.mem_singleton_iff.mp hk_mem
    have hkn : n < k := by
      by_contra hle_n
      have hk_le' : couplingTime ω ≤ (n : WithTop ℕ) := by
        rw [couplingTime_def, firstEntryTime_le_iff]
        exact ⟨k, not_lt.mp hle_n, hk_mem⟩
      exact not_le_of_gt h hk_le'
    have hkeq : k = n + 1 := by omega
    rw [hkeq] at h00
    have hle' : couplingTime ω ≤ ((n + 1 : ℕ) : WithTop ℕ) := by
      rw [couplingTime_def, firstEntryTime_le_iff]
      exact ⟨n + 1, le_rfl, by rw [h00]; exact Set.mem_singleton _⟩
    rw [splicedCoord_of_couplingTime_le hle', h00]

private theorem measurableSet_piLE_couplingTime_le (n : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℕ × ℕ) n]
      {ω : ℕ → ℕ × ℕ | couplingTime ω ≤ (n : WithTop ℕ)} := by
  have hstop := isStoppingTime_firstEntryTime (C := ({(0, 0)} : Set (ℕ × ℕ)))
    (measurableSet_singleton _)
  simpa only [couplingTime_def, Nat.cast_withTop] using hstop.measurableSet_le n

/-- `splicedCoord` is adapted to the natural coordinate filtration `Filtration.piLE`. -/
theorem adapted_splicedCoord :
    Adapted (Filtration.piLE (X := fun _ : ℕ ↦ ℕ × ℕ)) (fun n ω ↦ splicedCoord ω n) := by
  intro n
  have hset : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℕ × ℕ) n]
      {ω : ℕ → ℕ × ℕ | (n : WithTop ℕ) < couplingTime ω} := by
    have hcomp : {ω : ℕ → ℕ × ℕ | (n : WithTop ℕ) < couplingTime ω} =
        {ω : ℕ → ℕ × ℕ | couplingTime ω ≤ (n : WithTop ℕ)}ᶜ := by
      ext ω
      simp
    rw [hcomp]
    exact (measurableSet_piLE_couplingTime_le n).compl
  have heq : (fun ω : ℕ → ℕ × ℕ ↦ splicedCoord ω n) =
      fun ω ↦ if (n : WithTop ℕ) < couplingTime ω then (ω n).1 else (ω n).2 :=
    funext fun ω ↦ splicedCoord_def ω n
  dsimp only
  rw [heq]
  exact Measurable.ite hset (measurable_fst.comp (Filtration.adapted_piLE n))
    (measurable_snd.comp (Filtration.adapted_piLE n))

/-- `splicedCoord` is measurable as a map `(ℕ → ℕ × ℕ) → (ℕ → ℕ)`. -/
theorem measurable_splicedCoord : Measurable splicedCoord :=
  measurable_pi_iff.2 fun n ↦ (adapted_splicedCoord n).mono (Filtration.le _ n) le_rfl

/-- **Spliced-path coupling law**: under `coupledForwardKernel p` started from any finite
initial law `ρ`, the spliced path `splicedCoord` has law
`markovChainLaw ρ.fst (forwardRecurrenceKernel p)`. -/
theorem markovChainLaw_map_splicedCoord (ρ : Measure (ℕ × ℕ)) [IsFiniteMeasure ρ]
    (p : ℕ → ℝ) [IsMarkovKernel (forwardRecurrenceKernel p)]
    [IsMarkovKernel (coupledForwardKernel p)] :
    (markovChainLaw ρ (coupledForwardKernel p)).map splicedCoord =
      markovChainLaw ρ.fst (forwardRecurrenceKernel p) := by
  set κ := forwardRecurrenceKernel p
  set η := coupledForwardKernel p
  have hη : ∀ z : ℕ × ℕ, IsCoupling (η z) (κ z.1) (κ z.2) := fun z ↦ by
    rw [show η = coupledForwardKernel p from rfl, coupledForwardKernel_def,
      Kernel.parallelComp_apply]
    exact isCoupling_prod _ _
  set Z : ℕ → (ℕ → ℕ × ℕ) → ℕ := fun n ω ↦ splicedCoord ω n
  have hZ : ∀ n, Measurable (Z n) := fun n ↦
    (adapted_splicedCoord n).mono (Filtration.le _ n) le_rfl
  refine ((hasLaw_markovChainLaw_iff ρ.fst κ (X := Z) fun n ↦ (hZ n).aemeasurable).2
    ⟨?_, fun n ↦ ?_⟩).map_eq
  · have h0 : Z 0 = Prod.fst ∘ fun ω : ℕ → ℕ × ℕ ↦ ω 0 := funext splicedCoord_zero
    rw [h0, ← Measure.map_map measurable_fst (measurable_pi_apply 0),
      markovChainLaw_map_eval_zero, Measure.fst]
  refine Measure.ext_prod fun {A C} hA hC ↦ ?_
  set M : Set (ℕ → ℕ × ℕ) := {ω | couplingTime ω ≤ (n : WithTop ℕ)}
  set B : Set (ℕ → ℕ × ℕ) := (fun ω (i : Fin (n + 1)) ↦ Z i ω) ⁻¹' A
  have hpre : Measurable[Filtration.piLE n] fun ω (i : Fin (n + 1)) ↦ Z i ω :=
    @Measurable.of_eval _ _ _ (Filtration.piLE n) _ _ fun i ↦
      (adapted_splicedCoord i.1).mono (Filtration.piLE.mono (Nat.lt_succ_iff.1 i.2)) le_rfl
  have hBn : MeasurableSet[Filtration.piLE n] B := hpre hA
  have hMn : MeasurableSet[Filtration.piLE n] M := measurableSet_piLE_couplingTime_le n
  have hB : MeasurableSet B := Filtration.le _ n _ hBn
  have hM : MeasurableSet M := Filtration.le _ n _ hMn
  have hfib : (fun ω ↦ ((fun i : Fin (n + 1) ↦ Z i ω), Z (n + 1) ω)) ⁻¹' (A ×ˢ C) =
      B ∩ Z (n + 1) ⁻¹' C := rfl
  have hin : B ∩ Z (n + 1) ⁻¹' C ∩ M =
      B ∩ M ∩ (fun ω : ℕ → ℕ × ℕ ↦ ω (n + 1)) ⁻¹' (Prod.snd ⁻¹' C) := by
    rw [inter_right_comm]
    have hEq : EqOn (fun ω : ℕ → ℕ × ℕ ↦ Z (n + 1) ω) (fun ω ↦ (ω (n + 1)).2) (B ∩ M) :=
      fun ω hω ↦ splicedCoord_of_couplingTime_le (hω.2.trans (by exact_mod_cast Nat.le_succ n))
    exact hEq.inter_preimage_eq C
  have hout : (B ∩ Z (n + 1) ⁻¹' C) \ M =
      (B \ M) ∩ (fun ω : ℕ → ℕ × ℕ ↦ ω (n + 1)) ⁻¹' (Prod.fst ⁻¹' C) := by
    rw [sdiff_eq, inter_right_comm, ← sdiff_eq]
    have hEq : EqOn (fun ω : ℕ → ℕ × ℕ ↦ Z (n + 1) ω) (fun ω ↦ (ω (n + 1)).1) (B \ M) :=
      fun ω hω ↦ splicedCoord_succ_of_lt_couplingTime (lt_of_not_ge hω.2)
    exact hEq.inter_preimage_eq C
  rw [prefixLaw_compProd_apply_prod κ hZ n hA hC, Measure.map_apply
    ((measurable_pi_iff.2 fun i ↦ hZ i.1).prodMk (hZ _)) (hA.prod hC), hfib,
    ← measure_inter_add_sdiff _ hM, hin, hout,
    Measure.markovChainLaw_inter_preimage_eval_succ ρ η n (hBn.inter hMn) (measurable_snd hC),
    Measure.markovChainLaw_inter_preimage_eval_succ ρ η n (hBn.diff hMn) (measurable_fst hC),
    ← lintegral_inter_add_sdiff (fun ω ↦ κ (Z n ω) C) B hM]
  congr 1
  · refine setLIntegral_congr_fun (hB.inter hM) fun ω hω ↦ ?_
    rw [← Measure.snd_apply hC, (hη _).snd_eq]
    exact congrArg (κ · C) (splicedCoord_of_couplingTime_le hω.2).symm
  · refine setLIntegral_congr_fun (hB.diff hM) fun ω hω ↦ ?_
    rw [← Measure.fst_apply hC, (hη _).fst_eq]
    exact congrArg (κ · C) (splicedCoord_of_lt_couplingTime (lt_of_not_ge hω.2)).symm

/-- **Coupling inequality for the renewal sequence** (Appendix B, L160–165):
`|u(n) - π(1)| ≤ ℙ_{0, e}(T_{0, e} > n)`. -/
theorem abs_renewalSeq_sub_stationaryLimit_le {p : ℕ → ℝ} (hp : IsIncrementDist p)
    (hmean : Summable (fun n : ℕ ↦ (n : ℝ) * p n))
    [IsMarkovKernel (coupledForwardKernel p)] (n : ℕ) :
    |renewalSeq p n - stationaryLimit p| ≤
      (markovChainLaw ((Measure.dirac 0).prod (eMeasure p)) (coupledForwardKernel p)).real
        {ω | (n : WithTop ℕ) < couplingTime ω} := by
  have : IsMarkovKernel (forwardRecurrenceKernel p) := hp.isMarkovKernel_forwardRecurrenceKernel
  have : IsProbabilityMeasure (eMeasure p) := isProbabilityMeasure_eMeasure hp hmean
  set ρ := (Measure.dirac (0 : ℕ)).prod (eMeasure p)
  set P := markovChainLaw ρ (coupledForwardKernel p)
  have hη : ∀ z : ℕ × ℕ, IsCoupling ((coupledForwardKernel p) z)
      (forwardRecurrenceKernel p z.1) (forwardRecurrenceKernel p z.2) := fun z ↦ by
    rw [coupledForwardKernel_def, Kernel.parallelComp_apply]
    exact isCoupling_prod _ _
  have hZ_law : P.map (fun ω ↦ splicedCoord ω n) = ((forwardRecurrenceKernel p) ^ n) 0 := by
    rw [show (fun ω ↦ splicedCoord ω n) = (fun w : ℕ → ℕ ↦ w n) ∘ splicedCoord from rfl,
      ← Measure.map_map (measurable_pi_apply n) measurable_splicedCoord,
      markovChainLaw_map_splicedCoord ρ p, Measure.fst_prod, Measure.markovChainLaw_map_eval,
      Measure.dirac_bind ((forwardRecurrenceKernel p) ^ n).measurable]
  have hY_law : P.map (fun ω ↦ (ω n).2) = eMeasure p := by
    have hcomp : (fun ω : ℕ → ℕ × ℕ ↦ (ω n).2) =
        (fun w : ℕ → ℕ ↦ w n) ∘ (fun ω k ↦ (ω k).2) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply n) (by fun_prop),
      Measure.markovChainLaw_map_snd_of_isCoupling ρ hη, Measure.snd_prod,
      Measure.markovChainLaw_map_eval, (invariant_eMeasure hp).pow_comp n]
  let A : Set (ℕ → ℕ × ℕ) := {ω | splicedCoord ω n = 0}
  let B : Set (ℕ → ℕ × ℕ) := {ω | (ω n).2 = 0}
  let E : Set (ℕ → ℕ × ℕ) := {ω | (n : WithTop ℕ) < couplingTime ω}
  have hPA : P.real A = renewalSeq p n := by
    have h1 : P A = ENNReal.ofReal (renewalSeq p n) := by
      have hmZ : Measurable fun ω : ℕ → ℕ × ℕ ↦ splicedCoord ω n :=
        (measurable_pi_apply n).comp measurable_splicedCoord
      have hmap : P A = (P.map fun ω ↦ splicedCoord ω n) {0} := by
        rw [Measure.map_apply hmZ (measurableSet_singleton 0)]
        rfl
      rw [hmap, hZ_law, ennreal_ofReal_renewalSeq_eq_countdownKernel_pow hp n]
    rw [measureReal_def, h1, ENNReal.toReal_ofReal (renewalSeq_nonneg hp n)]
  have hPB : P.real B = stationaryLimit p := by
    have h1 : P B = ENNReal.ofReal (stationaryLimit p) := by
      have hmap : P B = (P.map fun ω ↦ (ω n).2) {0} := by
        rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
        rfl
      rw [hmap, hY_law, eMeasure_zero hp hmean]
    rw [measureReal_def, h1, ENNReal.toReal_ofReal (stationaryLimit_pos hp hmean).le]
  have hAB : P.real A ≤ P.real B + P.real E := by
    have hsub : A ⊆ B ∪ E := fun ω hω ↦ by
      by_cases hE : ω ∈ E
      · exact Or.inr hE
      · refine Or.inl ?_
        have hle : couplingTime ω ≤ (n : WithTop ℕ) := not_lt.mp hE
        simpa [A, B, splicedCoord_of_couplingTime_le hle] using hω
    have hle : P A ≤ P B + P E := (measure_mono hsub).trans (measure_union_le B E)
    have hnt : P B + P E ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
    have htr := ENNReal.toReal_mono hnt hle
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
  have hBA : P.real B ≤ P.real A + P.real E := by
    have hsub : B ⊆ A ∪ E := fun ω hω ↦ by
      by_cases hE : ω ∈ E
      · exact Or.inr hE
      · refine Or.inl ?_
        have hle : couplingTime ω ≤ (n : WithTop ℕ) := not_lt.mp hE
        simpa [A, B, splicedCoord_of_couplingTime_le hle] using hω
    have hle : P B ≤ P A + P E := (measure_mono hsub).trans (measure_union_le A E)
    have hnt : P A + P E ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
    have htr := ENNReal.toReal_mono hnt hle
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
  rw [← hPA, ← hPB]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Geometric renewal convergence from coupling-time exponential moments**
(Appendix B, eq. L169): if `r₂ > 1` and `𝔼_{0, e}[r₂^{T_{0,e}}] ≤ M_T < ∞`, then
`∑' n, |u(n + 1) - π(1)| * r₂ ^ (n + 1)` is summable and bounded by `(r₂ / (r₂ - 1)) * M_T`. -/
theorem tsum_abs_renewalSeq_sub_mul_pow_le {p : ℕ → ℝ} (hp : IsIncrementDist p)
    (hmean : Summable (fun n : ℕ ↦ (n : ℝ) * p n))
    [IsMarkovKernel (coupledForwardKernel p)] {r₂ M_T : ℝ} (hr₂ : 1 < r₂)
    (hae_fin : ∀ᵐ ω ∂markovChainLaw ((Measure.dirac 0).prod (eMeasure p))
      (coupledForwardKernel p), couplingTime ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ r₂ ^ (couplingTime ω).untopD 0)
      (markovChainLaw ((Measure.dirac 0).prod (eMeasure p)) (coupledForwardKernel p)))
    (hbound : ∫ ω, r₂ ^ (couplingTime ω).untopD 0
      ∂markovChainLaw ((Measure.dirac 0).prod (eMeasure p)) (coupledForwardKernel p) ≤ M_T) :
    Summable (fun n : ℕ ↦ |renewalSeq p (n + 1) - stationaryLimit p| * r₂ ^ (n + 1)) ∧
      ∑' n : ℕ, |renewalSeq p (n + 1) - stationaryLimit p| * r₂ ^ (n + 1) ≤
        (r₂ / (r₂ - 1)) * M_T := by
  have : IsProbabilityMeasure (eMeasure p) := isProbabilityMeasure_eMeasure hp hmean
  set P := markovChainLaw ((Measure.dirac (0 : ℕ)).prod (eMeasure p)) (coupledForwardKernel p)
  have hr₂0 : 0 ≤ r₂ := zero_le_one.trans hr₂.le
  have hr₂m : 0 < r₂ - 1 := sub_pos.mpr hr₂
  have hct_meas : Measurable couplingTime := by
    have heq : couplingTime = firstEntryTime ({(0, 0)} : Set (ℕ × ℕ)) :=
      funext couplingTime_def
    rw [heq]
    exact measurable_firstEntryTime (measurableSet_singleton _)
  let E : ℕ → Set (ℕ → ℕ × ℕ) := fun n ↦ {ω | ((n + 1 : ℕ) : WithTop ℕ) < couplingTime ω}
  have hEm (n : ℕ) : MeasurableSet (E n) := measurableSet_Ioi.preimage hct_meas
  let f : ℕ → (ℕ → ℕ × ℕ) → ℝ≥0∞ := fun n ω ↦
    (E n).indicator (fun _ ↦ (ENNReal.ofReal r₂) ^ (n + 1)) ω
  have hfm (n : ℕ) : Measurable (f n) := measurable_const.indicator (hEm n)
  have hterm_le (n : ℕ) :
      ENNReal.ofReal (|renewalSeq p (n + 1) - stationaryLimit p| * r₂ ^ (n + 1)) ≤
        ∫⁻ ω, f n ω ∂P := by
    rw [lintegral_indicator (hEm n), setLIntegral_const, ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_pow hr₂0, mul_comm ((ENNReal.ofReal r₂) ^ (n + 1)) (P (E n))]
    refine mul_le_mul_left ?_ ((ENNReal.ofReal r₂) ^ (n + 1))
    have hreal := abs_renewalSeq_sub_stationaryLimit_le hp hmean (n + 1)
    have hle := ENNReal.ofReal_le_ofReal hreal
    rwa [ofReal_measureReal] at hle
  have hpath_le : ∀ᵐ ω ∂P,
      (∑' n : ℕ, f n ω) ≤ ENNReal.ofReal (r₂ / (r₂ - 1)) *
        ENNReal.ofReal (r₂ ^ (couplingTime ω).untopD 0) := by
    filter_upwards [hae_fin] with ω hfin
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hu : (couplingTime ω).untopD 0 = k := by rw [← hk]; rfl
    have hzero_out : ∀ n ∉ Finset.range k, f n ω = 0 := by
      intro n hn
      have hkn : k ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
      have hnot : ω ∉ E n := by
        change ¬ ((n + 1 : ℕ) : WithTop ℕ) < couplingTime ω
        rw [← hk, Nat.cast_withTop, WithTop.coe_lt_coe]
        omega
      exact Set.indicator_of_notMem hnot _
    rw [tsum_eq_sum hzero_out]
    have hfin_le : (∑ n ∈ Finset.range k, f n ω) ≤
        ∑ n ∈ Finset.range k, ENNReal.ofReal (r₂ ^ (n + 1)) := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      dsimp only [f]
      rw [← ENNReal.ofReal_pow hr₂0 (n + 1)]
      exact Set.indicator_le_self _ _ _
    have hreal_geom : (∑ n ∈ Finset.range k, r₂ ^ (n + 1)) ≤ (r₂ / (r₂ - 1)) * r₂ ^ k := by
      have hmul : (∑ n ∈ Finset.range k, r₂ ^ (n + 1)) = r₂ * ∑ n ∈ Finset.range k, r₂ ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [pow_succ']
      have hgeom : (r₂ - 1) * ∑ n ∈ Finset.range k, r₂ ^ n = r₂ ^ k - 1 := by
        simpa [mul_comm] using mul_geom_sum r₂ k
      have hsum_le : ∑ n ∈ Finset.range k, r₂ ^ n ≤ r₂ ^ k / (r₂ - 1) := by
        rw [le_div_iff₀ hr₂m, mul_comm, hgeom]
        linarith
      calc ∑ n ∈ Finset.range k, r₂ ^ (n + 1)
          = r₂ * ∑ n ∈ Finset.range k, r₂ ^ n := hmul
        _ ≤ r₂ * (r₂ ^ k / (r₂ - 1)) := mul_le_mul_of_nonneg_left hsum_le hr₂0
        _ = (r₂ / (r₂ - 1)) * r₂ ^ k := by ring
    calc (∑ n ∈ Finset.range k, f n ω)
        ≤ ∑ n ∈ Finset.range k, ENNReal.ofReal (r₂ ^ (n + 1)) := hfin_le
      _ = ENNReal.ofReal (∑ n ∈ Finset.range k, r₂ ^ (n + 1)) :=
          (ENNReal.ofReal_sum_of_nonneg fun n _ ↦ pow_nonneg hr₂0 _).symm
      _ ≤ ENNReal.ofReal ((r₂ / (r₂ - 1)) * r₂ ^ k) := ENNReal.ofReal_le_ofReal hreal_geom
      _ = ENNReal.ofReal (r₂ / (r₂ - 1)) * ENNReal.ofReal (r₂ ^ (couplingTime ω).untopD 0) := by
          rw [hu, ENNReal.ofReal_mul (div_nonneg hr₂0 hr₂m.le)]
  have hMT_nn : 0 ≤ M_T := by
    have hint_nn : 0 ≤ ∫ ω, r₂ ^ (couplingTime ω).untopD 0 ∂P :=
      integral_nonneg fun ω ↦ pow_nonneg hr₂0 _
    exact hint_nn.trans hbound
  have htsum_enn :
      (∑' n : ℕ, ENNReal.ofReal (|renewalSeq p (n + 1) - stationaryLimit p| * r₂ ^ (n + 1))) ≤
        ENNReal.ofReal ((r₂ / (r₂ - 1)) * M_T) := by
    calc (∑' n : ℕ, ENNReal.ofReal (|renewalSeq p (n + 1) - stationaryLimit p| * r₂ ^ (n + 1)))
        ≤ ∑' n : ℕ, ∫⁻ ω, f n ω ∂P := tsum_le_tsum hterm_le
      _ = ∫⁻ ω, ∑' n : ℕ, f n ω ∂P := (lintegral_tsum fun n ↦ (hfm n).aemeasurable).symm
      _ ≤ ∫⁻ ω, ENNReal.ofReal (r₂ / (r₂ - 1)) *
            ENNReal.ofReal (r₂ ^ (couplingTime ω).untopD 0) ∂P := lintegral_mono_ae hpath_le
      _ = ENNReal.ofReal (r₂ / (r₂ - 1)) *
            ∫⁻ ω, ENNReal.ofReal (r₂ ^ (couplingTime ω).untopD 0) ∂P :=
          lintegral_const_mul _ ((measurable_of_countable fun t : WithTop ℕ ↦
            r₂ ^ t.untopD 0).comp hct_meas).ennreal_ofReal
      _ = ENNReal.ofReal (r₂ / (r₂ - 1)) *
            ENNReal.ofReal (∫ ω, r₂ ^ (couplingTime ω).untopD 0 ∂P) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦ pow_nonneg hr₂0 _)]
      _ ≤ ENNReal.ofReal (r₂ / (r₂ - 1)) * ENNReal.ofReal M_T :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal hbound) _
      _ = ENNReal.ofReal ((r₂ / (r₂ - 1)) * M_T) :=
          (ENNReal.ofReal_mul (div_nonneg hr₂0 hr₂m.le)).symm
  have ha_nn (n : ℕ) : 0 ≤ |renewalSeq p (n + 1) - stationaryLimit p| * r₂ ^ (n + 1) :=
    mul_nonneg (abs_nonneg _) (pow_nonneg hr₂0 _)
  have hrange (N : ℕ) :
      ∑ n ∈ Finset.range N, |renewalSeq p (n + 1) - stationaryLimit p| * r₂ ^ (n + 1) ≤
        (r₂ / (r₂ - 1)) * M_T := by
    have hle :
        ENNReal.ofReal (∑ n ∈ Finset.range N,
            |renewalSeq p (n + 1) - stationaryLimit p| * r₂ ^ (n + 1)) ≤
          ENNReal.ofReal ((r₂ / (r₂ - 1)) * M_T) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ ha_nn n]
      exact (sum_le_tsum (Finset.range N)).trans htsum_enn
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (div_nonneg hr₂0 hr₂m.le) hMT_nn)).mp hle
  have hsumm : Summable fun n : ℕ ↦ |renewalSeq p (n + 1) - stationaryLimit p| * r₂ ^ (n + 1) :=
    summable_of_sum_range_le ha_nn hrange
  refine ⟨hsumm, ?_⟩
  exact Real.tsum_le_of_sum_range_le ha_nn hrange

end CouplingInequality

end

end Papers.arxiv_2303_04239
