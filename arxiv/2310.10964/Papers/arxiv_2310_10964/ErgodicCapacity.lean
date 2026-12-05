module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Feng, Zheng Shi, Yaru Fu, Hong Wang,
   Guanghua Yang, Shaodan Ma, "Spectral-Efficiency and Energy-Efficiency of Variable-Length
   XP-HARQ", arXiv:2310.10964 (v1), https://arxiv.org/abs/2310.10964. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10964.RenewalThroughput
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Ergodic Capacity Upper Bound and Achievability for VL-XP-HARQ
Section III.A and equal-power Section IV.A results of `arXiv:2310.10964v1` under standard Lean
axioms: `cycleRoundsRV`/`stoppingRoundProb`/`pOut` bridges, Rayleigh `ergodicCapacity`, exact Wald
overshoot sandwich and `pOut` squeeze, variable-blocklength bounded-bit achievability, and Section
III.A counterexamples (`lines 649–671`, `701–704`).
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_10964
private abbrev exp1 : Measure ℝ := expMeasure 1
private abbrev gainPi (K : ℕ) : Measure (Fin K → ℝ) := Measure.pi (fun _ : Fin K ↦ exp1)
/-! ### Section III.A: Stopping-Round Distribution and Cycle Expectation Identities -/
/-- Stopping condition for an HARQ cycle at 0-indexed round `κ` ($\mathcal{K} = \kappa + 1$). -/
def cycleStopsAtRound (b N γ : ℕ → ℝ) (κ : ℕ) : Prop := (∀ k < κ, accumMutualInfo N γ (k + 1) <
  accumBits b (k + 1)) ∧ accumBits b (κ + 1) ≤ accumMutualInfo N γ (κ + 1)
/-- Definitional expansion of `cycleStopsAtRound`. -/
theorem cycleStopsAtRound_def (b N γ : ℕ → ℝ) (κ : ℕ) : cycleStopsAtRound b N γ κ = ((∀ k < κ,
  accumMutualInfo N γ (k + 1) < accumBits b (k + 1)) ∧ accumBits b (κ + 1) ≤ accumMutualInfo N γ (κ
  + 1)) := by rfl
/-- Logical characterization of `cycleStopsAtRound`. -/
@[simp, grind =] theorem cycleStopsAtRound_iff (b N γ : ℕ → ℝ) (κ : ℕ) : cycleStopsAtRound b N γ κ
  ↔ (∀ k < κ, accumMutualInfo N γ (k + 1) < accumBits b (k + 1)) ∧ accumBits b (κ + 1) ≤
  accumMutualInfo N γ (κ + 1) := Iff.rfl
/-- Symbol-level expansion of accumulated mutual information on integer-length blocks `N_nat k`. -/
theorem sum_symbol_logb_eq_accumMutualInfo (N_nat : ℕ → ℕ) (γ x : ℕ → ℝ) (m : ℕ) (hx : ∀ k < m, ∀ l
  ∈ Finset.Ico (∑ j ∈ Finset.range k, N_nat j) (∑ j ∈ Finset.range (k + 1), N_nat j), x l = γ k) :
  (∑ l ∈ Finset.range (∑ j ∈ Finset.range m, N_nat j), Real.logb 2 (1 + x l)) = accumMutualInfo
  (fun k ↦ (N_nat k : ℝ)) γ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ N_nat m, Finset.sum_range_add, accumMutualInfo_succ,
      ih (fun k hk l hl ↦ hx k (Nat.lt_succ_of_lt hk) l hl)]; congr 1
    have hblock : (∑ l ∈ Finset.range (N_nat m), Real.logb 2 (1 + x ((∑ j ∈ Finset.range m,
        N_nat j) + l))) = ∑ _l ∈ Finset.range (N_nat m), Real.logb 2 (1 + γ m) :=
      Finset.sum_congr rfl fun l hl ↦ by
        rw [hx m (Nat.lt_succ_self m)]; rw [Finset.mem_Ico, Finset.sum_range_succ]
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Finset.mem_range.mp hl) _⟩
    rw [hblock, Finset.sum_const, Finset.card_range, nsmul_eq_mul, roundMutualInfo_def]
/-- Equivalence between the round-level stopping condition and the symbol-level expanded form. -/
theorem cycleStopsAtRound_iff_symbolSum (b : ℕ → ℝ) (N_nat : ℕ → ℕ) (γ x : ℕ → ℝ) (κ : ℕ) (hx : ∀ k
  < κ + 1, ∀ l ∈ Finset.Ico (∑ j ∈ Finset.range k, N_nat j) (∑ j ∈ Finset.range (k + 1), N_nat j),
  x l = γ k) : cycleStopsAtRound b (fun k ↦ (N_nat k : ℝ)) γ κ ↔ (∀ k < κ, (∑ l ∈ Finset.range (∑ j
  ∈ Finset.range (k + 1), N_nat j), Real.logb 2 (1 + x l)) < accumBits b (k + 1)) ∧ accumBits b (κ
  + 1) ≤ ∑ l ∈ Finset.range (∑ j ∈ Finset.range (κ + 1), N_nat j), Real.logb 2 (1 + x l) := by
  rw [cycleStopsAtRound_iff]; refine and_congr ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩ (by
    rw [sum_symbol_logb_eq_accumMutualInfo N_nat γ x (κ + 1) hx])
  · rw [sum_symbol_logb_eq_accumMutualInfo N_nat γ x (k + 1) (fun j hj l hl ↦ hx j (Nat.lt_trans hj
      (Nat.succ_lt_succ hk)) l hl)]; exact h k hk
  · rw [← sum_symbol_logb_eq_accumMutualInfo N_nat γ x (k + 1) (fun j hj l hl ↦ hx j (Nat.lt_trans
      hj (Nat.succ_lt_succ hk)) l hl)]; exact h k hk
/-- Stopping-round PMF of $\mathcal{K} = k + 1 \in \{1, \dots, K\}$ (0-indexed by `k < K`). -/
def stoppingRoundProb (p_out : ℕ → ℝ) (K k : ℕ) : ℝ := if k + 1 < K then p_out k - p_out (k + 1)
  else if k + 1 = K then p_out k else 0
/-- Definitional expansion of `stoppingRoundProb`. -/
theorem stoppingRoundProb_def (p_out : ℕ → ℝ) (K k : ℕ) : stoppingRoundProb p_out K k = if k + 1 <
  K then p_out k - p_out (k + 1) else if k + 1 = K then p_out k else 0 := by rfl
/-- Value of `stoppingRoundProb` at a pre-terminal round `k + 1 < K`. -/
theorem stoppingRoundProb_of_lt (p_out : ℕ → ℝ) {K k : ℕ} (hk : k + 1 < K) : stoppingRoundProb
  p_out K k = p_out k - p_out (k + 1) := by simp [stoppingRoundProb, hk]
/-- Value of `stoppingRoundProb` at the terminal round `k + 1 = K`. -/
theorem stoppingRoundProb_of_eq (p_out : ℕ → ℝ) {K k : ℕ} (hk : k + 1 = K) : stoppingRoundProb
  p_out K k = p_out k := by simp [stoppingRoundProb, hk]
/-- Value of `stoppingRoundProb` outside the cycle horizon (`K ≤ k`). -/
theorem stoppingRoundProb_of_ge (p_out : ℕ → ℝ) {K k : ℕ} (hk : K ≤ k) : stoppingRoundProb p_out K
  k = 0 := by rw [stoppingRoundProb_def]; split_ifs <;> [omega; omega; rfl]
/-- The stopping-round PMF is non-negative when `p_out` is antitone and non-negative at `K - 1`. -/
theorem stoppingRoundProb_nonneg {p_out : ℕ → ℝ} {K : ℕ} (hant : Antitone p_out) (hp : 0 ≤ p_out (K
  - 1)) (k : ℕ) : 0 ≤ stoppingRoundProb p_out K k := by
  rw [stoppingRoundProb_def]; split_ifs with h1 h2
  exacts [sub_nonneg.mpr (hant (Nat.le_succ k)), (by omega : k = K - 1) ▸ hp, le_rfl]
/-- The stopping-round probabilities over `k ∈ Finset.range K` sum to `p_out 0` for `0 < K`. -/
theorem sum_stoppingRoundProb_eq_pOut_zero (p_out : ℕ → ℝ) {K : ℕ} (hK : 0 < K) : ∑ k ∈
  Finset.range K, stoppingRoundProb p_out K k = p_out 0 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [Finset.sum_range_succ, stoppingRoundProb_of_eq p_out rfl]
  have hinit : ∑ k ∈ Finset.range M, stoppingRoundProb p_out (M + 1) k = ∑ k ∈ Finset.range M,
    (p_out k - p_out (k + 1)) := Finset.sum_congr rfl fun k hk ↦ stoppingRoundProb_of_lt p_out
    (Nat.succ_lt_succ (Finset.mem_range.mp hk))
  rw [hinit, Finset.sum_range_sub', sub_add_cancel]
/-- When `p_out 0 = 1` and `0 < K`, the stopping-round probabilities form a normalized PMF. -/
theorem sum_stoppingRoundProb_eq_one {p_out : ℕ → ℝ} {K : ℕ} (hK : 0 < K) (hp0 : p_out 0 = 1) : ∑ k
  ∈ Finset.range K, stoppingRoundProb p_out K k = 1 := hp0 ▸ sum_stoppingRoundProb_eq_pOut_zero
  p_out hK
/-- Expected number of symbols $\mathbb{E}\{N_{\mathcal{K}}\}$ in the final round of a cycle. -/
def expectedLastSymbols (N p_out : ℕ → ℝ) (K : ℕ) : ℝ := ∑ k ∈ Finset.range K, N k *
  stoppingRoundProb p_out K k
/-- Definitional expansion of `expectedLastSymbols`. -/
theorem expectedLastSymbols_def (N p_out : ℕ → ℝ) (K : ℕ) : expectedLastSymbols N p_out K = ∑ k ∈
  Finset.range K, N k * stoppingRoundProb p_out K k := rfl
/-- Expected number of information bits $\mathbb{E}\{b_{\mathcal{K}}\}$ in the final round. -/
def expectedLastBits (b p_out : ℕ → ℝ) (K : ℕ) : ℝ := ∑ k ∈ Finset.range K, b k * stoppingRoundProb
  p_out K k
/-- Definitional expansion of `expectedLastBits`. -/
theorem expectedLastBits_def (b p_out : ℕ → ℝ) (K : ℕ) : expectedLastBits b p_out K = ∑ k ∈
  Finset.range K, b k * stoppingRoundProb p_out K k := rfl
/-- Abel identity relating `stoppingRoundProb` prefix sums to `expectedRewardFromSuc`. -/
theorem sum_accumBits_succ_mul_stoppingRoundProb_eq_fromSuc (a p_out : ℕ → ℝ) (K : ℕ) : ∑ k ∈
  Finset.range K, accumBits a (k + 1) * stoppingRoundProb p_out K k = expectedRewardFromSuc a p_out
  K + p_out K * accumBits a K := by
  rcases K with _ | M
  · simp [expectedRewardFromSuc_def]
  · rw [Finset.sum_range_succ, expectedRewardFromSuc_def, Finset.sum_range_succ,
      stoppingRoundProb_of_eq p_out rfl]
    have hinit : ∑ k ∈ Finset.range M, accumBits a (k + 1) * stoppingRoundProb p_out (M + 1) k = ∑
      k ∈ Finset.range M, accumBits a (k + 1) * pSuc p_out k := Finset.sum_congr rfl fun k hk ↦ by
      rw [stoppingRoundProb_of_lt p_out (Nat.succ_lt_succ (Finset.mem_range.mp hk)), pSuc_def]
    rw [hinit, pSuc_def]; ring
/-- Expectation identity for `accumBits b (k + 1)` under `stoppingRoundProb`. -/
theorem sum_accumBits_succ_mul_stoppingRoundProb (b p_out : ℕ → ℝ) (K : ℕ) : ∑ k ∈ Finset.range K,
  accumBits b (k + 1) * stoppingRoundProb p_out K k = expectedReward b p_out K + p_out K *
  accumBits b K := by
  rw [sum_accumBits_succ_mul_stoppingRoundProb_eq_fromSuc, expectedRewardFromSuc_eq_expectedReward]
/-- Cycle expectation $\mathbb{E}\{\sum_{l=1}^{\mathcal{K}} N_l\} = \mathbb{E}\{T\}$. -/
theorem sum_prefixSymbols_mul_stoppingRoundProb (N p_out : ℕ → ℝ) (K : ℕ) : ∑ k ∈ Finset.range K,
  (∑ l ∈ Finset.range (k + 1), N l) * stoppingRoundProb p_out K k = expectedTime N p_out K := by
  simp_rw [← accumBits_def N]; rw [sum_accumBits_succ_mul_stoppingRoundProb, expectedReward_def,
    accumBits_def, expectedTime_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
/-- Cycle expectation of symbols strictly before the stopping round. -/
theorem sum_strictPrefixSymbols_mul_stoppingRoundProb (N p_out : ℕ → ℝ) (K : ℕ) : ∑ k ∈
  Finset.range K, (∑ l ∈ Finset.range k, N l) * stoppingRoundProb p_out K k = expectedTime N p_out
  K - expectedLastSymbols N p_out K := by
  rw [← sum_prefixSymbols_mul_stoppingRoundProb N p_out K, expectedLastSymbols_def, ←
    Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_range_succ, add_mul, add_sub_cancel_right]
/-- Cycle expectation of accumulated bits strictly before the stopping round. -/
theorem sum_accumBits_mul_stoppingRoundProb (b p_out : ℕ → ℝ) (K : ℕ) : ∑ k ∈ Finset.range K,
  accumBits b k * stoppingRoundProb p_out K k = expectedReward b p_out K + p_out K * accumBits b K
  - expectedLastBits b p_out K := by
  rw [← sum_accumBits_succ_mul_stoppingRoundProb b p_out K, expectedLastBits_def, ←
    Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [accumBits_succ, add_mul, add_sub_cancel_right]

/-! ### Measure-Theoretic Bridges Between `cycleRoundsRV`, `stoppingRoundProb`, and `pOut` -/
private theorem setOf_cycleRoundsRV_eq_lt (b N P : ℕ → ℝ) (σ_sq : ℝ) {K k : ℕ} (hk : k + 1 < K) :
  {g : Fin K → ℝ | cycleRoundsRV b N P σ_sq K g = k + 1} = roundTransmittedEvent b N P σ_sq K ⟨k,
  Nat.lt_of_succ_lt hk⟩ \ roundTransmittedEvent b N P σ_sq K ⟨k + 1, hk⟩ := by
  ext g; simp only [Set.mem_ofPred_eq, Set.mem_sdiff,
    mem_roundTransmittedEvent_iff_lt_cycleRoundsRV]; omega
private theorem setOf_cycleRoundsRV_eq_last (b N P : ℕ → ℝ) (σ_sq : ℝ) {K k : ℕ} (hK : 0 < K) (hk :
  k + 1 = K) : {g : Fin K → ℝ | cycleRoundsRV b N P σ_sq K g = k + 1} = roundTransmittedEvent b N P
  σ_sq K ⟨k, by omega⟩ := by
  ext g; have hbnd := cycleRoundsRV_bounds b N P σ_sq hK g
  simp only [Set.mem_ofPred_eq, mem_roundTransmittedEvent_iff_lt_cycleRoundsRV]; omega
private theorem setOf_cycleRoundsRV_eq_of_ge (b N P : ℕ → ℝ) (σ_sq : ℝ) {K k : ℕ} (hK : 0 < K) (hk
  : K ≤ k) : {g : Fin K → ℝ | cycleRoundsRV b N P σ_sq K g = k + 1} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun g hg ↦ by
    have hbnd := (cycleRoundsRV_bounds b N P σ_sq hK g).2; rw [Set.mem_ofPred_eq] at hg; omega
/-- Measurability of the stopping-round level set `{g | cycleRoundsRV b N P σ_sq K g = k + 1}`. -/
theorem measurableSet_cycleRoundsRV_eq (b N P : ℕ → ℝ) (σ_sq : ℝ) {K : ℕ} (hK : 0 < K) (k : ℕ) :
  MeasurableSet {g : Fin K → ℝ | cycleRoundsRV b N P σ_sq K g = k + 1} := by
  rcases lt_trichotomy (k + 1) K with hk_lt | hk_eq | hk_gt
  · rw [setOf_cycleRoundsRV_eq_lt b N P σ_sq hk_lt]
    exact (measurableSet_roundTransmittedEvent b N P σ_sq K ⟨k, Nat.lt_of_succ_lt hk_lt⟩).diff
      (measurableSet_roundTransmittedEvent b N P σ_sq K ⟨k + 1, hk_lt⟩)
  · exact setOf_cycleRoundsRV_eq_last b N P σ_sq hK hk_eq ▸ measurableSet_roundTransmittedEvent b N
      P σ_sq K ⟨k, by omega⟩
  · exact setOf_cycleRoundsRV_eq_of_ge b N P σ_sq hK (Nat.lt_succ_iff.mp hk_gt) ▸ .empty
/-- Stopping-round PMF of `cycleRoundsRV` under `Measure.pi (fun _ : Fin K ↦ expMeasure 1)`. -/
theorem measureReal_cycleRoundsRV_eq_stoppingRoundProb (b N P : ℕ → ℝ) (σ_sq : ℝ) {K : ℕ} (hK : 0 <
  K) (k : ℕ) : (Measure.pi (fun _ : Fin K ↦ expMeasure 1)).real {g | cycleRoundsRV b N P σ_sq K g =
  k + 1} = stoppingRoundProb (pOut b N P σ_sq) K k := by
  have : IsProbabilityMeasure exp1 := isProbabilityMeasure_expMeasure zero_lt_one
  rcases lt_trichotomy (k + 1) K with hk_lt | hk_eq | hk_gt
  · rw [setOf_cycleRoundsRV_eq_lt b N P σ_sq hk_lt, stoppingRoundProb_of_lt _ hk_lt,
      measureReal_sdiff (roundTransmittedEvent_anti b N P σ_sq (Nat.le_succ k))
      (measurableSet_roundTransmittedEvent b N P σ_sq K ⟨k + 1, hk_lt⟩) (measure_ne_top _ _),
      measureReal_roundTransmittedEvent, measureReal_roundTransmittedEvent]
  · rw [setOf_cycleRoundsRV_eq_last b N P σ_sq hK hk_eq, stoppingRoundProb_of_eq _ hk_eq,
      measureReal_roundTransmittedEvent]
  · rw [setOf_cycleRoundsRV_eq_of_ge b N P σ_sq hK (Nat.lt_succ_iff.mp hk_gt),
      stoppingRoundProb_of_ge _ (Nat.lt_succ_iff.mp hk_gt), measureReal_empty]
private theorem integral_comp_cycleRoundsRV_pred (b N P : ℕ → ℝ) (σ_sq : ℝ) {K : ℕ} (hK : 0 < K) (φ
  : ℕ → ℝ) : Integrable (fun g ↦ φ (cycleRoundsRV b N P σ_sq K g - 1)) (gainPi K) ∧ ∫ g, φ
  (cycleRoundsRV b N P σ_sq K g - 1) ∂(gainPi K) = ∑ k ∈ Finset.range K, φ k * stoppingRoundProb
  (pOut b N P σ_sq) K k := by
  have : IsProbabilityMeasure exp1 := isProbabilityMeasure_expMeasure zero_lt_one
  let S : ℕ → Set (Fin K → ℝ) := fun k ↦ {g' | cycleRoundsRV b N P σ_sq K g' = k + 1}
  have heq : (fun g ↦ φ (cycleRoundsRV b N P σ_sq K g - 1)) = fun g ↦ ∑ k ∈ Finset.range K, (S
    k).indicator (fun _ ↦ φ k) g := by
    ext g; symm; have hbnd := cycleRoundsRV_bounds b N P σ_sq hK g
    let κ := cycleRoundsRV b N P σ_sq K g - 1; rw [Finset.sum_eq_single κ]
    · exact Set.indicator_of_mem (by simp [S, κ]; omega) _
    · exact fun k _ hk_ne ↦ Set.indicator_of_notMem
        (by simp only [S, Set.mem_ofPred_eq]; intro h; apply hk_ne; omega) _
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega : κ < K)) hnot
  have hint_term : ∀ k ∈ Finset.range K, Integrable ((S k).indicator (fun _ ↦ φ k)) (gainPi K) :=
    fun k _ ↦ (integrable_const (φ k)).indicator (measurableSet_cycleRoundsRV_eq b N P σ_sq hK k)
  rw [heq]; refine ⟨integrable_finsetSum (Finset.range K) hint_term, ?_⟩
  rw [integral_finsetSum (Finset.range K) hint_term]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_indicator (measurableSet_cycleRoundsRV_eq b N P σ_sq hK k), setIntegral_const,
    smul_eq_mul, mul_comm, measureReal_cycleRoundsRV_eq_stoppingRoundProb b N P σ_sq hK k]
/-- Expectation of `N (cycleRoundsRV ... - 1)` equals `expectedLastSymbols` on `pOut`. -/
theorem integral_lastSymbols_eq_expectedLastSymbols (b N P : ℕ → ℝ) (σ_sq : ℝ) {K : ℕ} (hK : 0 < K)
  : ∫ g, N (cycleRoundsRV b N P σ_sq K g - 1) ∂(Measure.pi (fun _ : Fin K ↦ expMeasure 1)) =
  expectedLastSymbols N (pOut b N P σ_sq) K := (integral_comp_cycleRoundsRV_pred b N P σ_sq hK N).2
/-- Expectation of `b (cycleRoundsRV b N P σ_sq K g - 1)` equals `expectedLastBits` on `pOut`. -/
theorem integral_lastBits_eq_expectedLastBits (b N P : ℕ → ℝ) (σ_sq : ℝ) {K : ℕ} (hK : 0 < K) : ∫
  g, b (cycleRoundsRV b N P σ_sq K g - 1) ∂(Measure.pi (fun _ : Fin K ↦ expMeasure 1)) =
  expectedLastBits b (pOut b N P σ_sq) K := (integral_comp_cycleRoundsRV_pred b N P σ_sq hK b).2
/-- Expectation of `accumBits b (cycleRoundsRV ...)` on `Measure.pi (fun _ ↦ expMeasure 1)`. -/
theorem integral_accumBits_cycleRoundsRV (b N P : ℕ → ℝ) (σ_sq : ℝ) {K : ℕ} (hK : 0 < K) : ∫ g,
  accumBits b (cycleRoundsRV b N P σ_sq K g) ∂(Measure.pi (fun _ : Fin K ↦ expMeasure 1)) =
  expectedReward b (pOut b N P σ_sq) K + pOut b N P σ_sq K * accumBits b K := by
  have heq : (fun g ↦ accumBits b (cycleRoundsRV b N P σ_sq K g)) = fun g ↦ accumBits b
    ((cycleRoundsRV b N P σ_sq K g - 1) + 1) := by
    ext g; have hbnd := cycleRoundsRV_bounds b N P σ_sq hK g; congr 1; omega
  rw [heq, (integral_comp_cycleRoundsRV_pred b N P σ_sq hK (fun k ↦ accumBits b (k + 1))).2,
    sum_accumBits_succ_mul_stoppingRoundProb]
private theorem expectedLastSymbols_bounds {N p_out : ℕ → ℝ} {N_min N_max : ℝ} {K : ℕ} (hK : 0 < K)
  (hp0 : p_out 0 = 1) (hant : Antitone p_out) (hpK : 0 ≤ p_out (K - 1)) (hN : ∀ k < K, N_min ≤ N k
  ∧ N k ≤ N_max) : N_min ≤ expectedLastSymbols N p_out K ∧ expectedLastSymbols N p_out K ≤ N_max :=
  by
  have hsum := sum_stoppingRoundProb_eq_one hK hp0; rw [expectedLastSymbols_def]; refine ⟨?_, ?_⟩
  · refine (?_ : N_min = ∑ k ∈ Finset.range K, N_min * stoppingRoundProb p_out K k).le.trans
      (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hN k (Finset.mem_range.mp hk)).1
      (stoppingRoundProb_nonneg hant hpK k)); rw [← Finset.mul_sum, hsum, mul_one]
  · refine (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hN k (Finset.mem_range.mp
      hk)).2 (stoppingRoundProb_nonneg hant hpK k)).trans_eq ?_
    rw [← Finset.mul_sum, hsum, mul_one]
/-- Two-sided bounds on $\mathbb{E}\{N_{\mathcal{K}}\}$ on `pOut` when `N k ∈ [N_min, N_max]`. -/
theorem expectedLastSymbols_pOut_bounds (b : ℕ → ℝ) {N : ℕ → ℝ} (P : ℕ → ℝ) (σ_sq : ℝ) {N_min N_max
  : ℝ} {K : ℕ} (hK : 0 < K) (hN : ∀ k < K, N_min ≤ N k ∧ N k ≤ N_max) : N_min ≤ expectedLastSymbols
  N (pOut b N P σ_sq) K ∧ expectedLastSymbols N (pOut b N P σ_sq) K ≤ N_max :=
  expectedLastSymbols_bounds hK (pOut_zero b N P σ_sq) (pOut_antitone b N P σ_sq) (pOut_nonneg b N
  P σ_sq (K - 1)) hN
/-- Two-sided bounds on $\mathbb{E}\{b_{\mathcal{K}}\}$ on `pOut` when `b k ∈ [b_min, b_max]`. -/
theorem expectedLastBits_pOut_bounds {b : ℕ → ℝ} (N P : ℕ → ℝ) (σ_sq : ℝ) {b_min b_max : ℝ} {K : ℕ}
  (hK : 0 < K) (hb : ∀ k < K, b_min ≤ b k ∧ b k ≤ b_max) : b_min ≤ expectedLastBits b (pOut b N P
  σ_sq) K ∧ expectedLastBits b (pOut b N P σ_sq) K ≤ b_max := expectedLastSymbols_bounds hK
  (pOut_zero b N P σ_sq) (pOut_antitone b N P σ_sq) (pOut_nonneg b N P σ_sq (K - 1)) hb

/-! ### Rayleigh-Fading Ergodic Capacity and Equal-Power Rate-Per-Joule Properties -/
@[local fun_prop] private theorem measurable_logb (b : ℝ) : Measurable (Real.logb b) := by
  unfold Real.logb; fun_prop
private theorem integrable_id_exp1 : Integrable (fun g : ℝ ↦ g) exp1 := by
  simpa using TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1
/-- Rayleigh-fading ergodic capacity $\bar{C} = \mathbb{E}\{\log_2(1 + |h|^2 P / \sigma^2)\}$. -/
def ergodicCapacity (P σ_sq : ℝ) : ℝ := ∫ g, Real.logb 2 (1 + roundSNR P σ_sq g) ∂(expMeasure 1)
/-- Definitional expansion of `ergodicCapacity`. -/
theorem ergodicCapacity_def (P σ_sq : ℝ) : ergodicCapacity P σ_sq = ∫ g, Real.logb 2 (1 + roundSNR
  P σ_sq g) ∂(expMeasure 1) := rfl
/-- At zero transmit power (`P = 0`), the ergodic capacity is `0`. -/
@[simp] theorem ergodicCapacity_zero_left (σ_sq : ℝ) : ergodicCapacity 0 σ_sq = 0 := by
  simp [ergodicCapacity]
private theorem div_le_log_one_add_and_le {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ Real.log (1 + x) ∧
  Real.log (1 + x) ≤ x := by
  have h1x : 0 < 1 + x := by linarith
  refine ⟨?_, by simpa [add_sub_cancel_left] using Real.log_le_sub_one_of_pos h1x⟩
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x); rw [Real.log_inv] at hinv
  linarith [show (1 + x)⁻¹ - 1 = -(x / (1 + x)) by field_simp [h1x.ne']; ring]
private theorem log_one_add_lt_self {x : ℝ} (hx : 0 < x) : Real.log (1 + x) < x := by
  simpa [add_sub_cancel_left] using Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + x) (by
    linarith : 1 + x ≠ 1)
private theorem logb_one_add_roundSNR_bounds {P σ_sq g : ℝ} (hP : 0 ≤ P) (hσ : 0 < σ_sq) (hg : 0 ≤
  g) : 0 ≤ Real.logb 2 (1 + roundSNR P σ_sq g) ∧ Real.logb 2 (1 + roundSNR P σ_sq g) ≤ (P / (σ_sq *
  Real.log 2)) * g := by
  have hsnr := roundSNR_nonneg hP hσ.le hg; refine ⟨Real.logb_nonneg (by norm_num) (by linarith),
    ?_⟩
  rw [Real.logb]; refine (div_le_div_of_nonneg_right (div_le_log_one_add_and_le hsnr).2
    (Real.log_pos (by norm_num)).le).trans_eq (by rw [roundSNR_def]; ring)
/-- Integrability of `g ↦ logb 2 (1 + roundSNR P σ_sq g)` under `expMeasure 1`. -/
theorem integrable_logb_one_add_roundSNR {P σ_sq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σ_sq) : Integrable
  (fun g : ℝ ↦ Real.logb 2 (1 + roundSNR P σ_sq g)) (expMeasure 1) := by
  refine (integrable_id_exp1.const_mul (P / (σ_sq * Real.log 2))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with g hg
  obtain ⟨h0, hle⟩ := logb_one_add_roundSNR_bounds hP hσ hg.le; rwa [Real.norm_of_nonneg h0]
/-- Square-integrability of `g ↦ (logb 2 (1 + roundSNR P σ_sq g)) ^ 2` under `expMeasure 1`. -/
theorem integrable_sq_logb_one_add_roundSNR {P σ_sq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σ_sq) : Integrable
  (fun g : ℝ ↦ (Real.logb 2 (1 + roundSNR P σ_sq g)) ^ 2) (expMeasure 1) := by
  refine ((TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 2).const_mul ((P / (σ_sq *
    Real.log 2)) ^ 2)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with g hg
  obtain ⟨h0, hle⟩ := logb_one_add_roundSNR_bounds hP hσ hg.le
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]; exact pow_le_pow_left₀ h0 hle 2
/-- The ergodic capacity is non-negative for `0 ≤ P` and `0 < σ_sq`. -/
theorem ergodicCapacity_nonneg {P σ_sq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σ_sq) : 0 ≤ ergodicCapacity P
  σ_sq := by
  rw [ergodicCapacity_def]; refine integral_nonneg_of_ae ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with g hg
  exact (logb_one_add_roundSNR_bounds hP hσ hg.le).1
private theorem integral_exp_pos_of_pos {f : ℝ → ℝ} (hf_int : Integrable f exp1) (hf_pos : ∀ g > 0,
  0 < f g) : 0 < ∫ g, f g ∂exp1 := by
  have : IsProbabilityMeasure exp1 := isProbabilityMeasure_expMeasure zero_lt_one
  have hae_pos : ∀ᵐ g ∂exp1, 0 < f g := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with g hg using hf_pos g hg
  rw [integral_pos_iff_support_of_nonneg_ae (hae_pos.mono fun _ h ↦ h.le) hf_int]
  have hcompl : exp1 (Set.Ioi (0 : ℝ))ᶜ = 0 := ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1)
  have hIoi_pos : 0 < exp1 (Set.Ioi (0 : ℝ)) := by
    by_contra! hle; have huniv := measure_univ_le_add_compl (μ := exp1) (s := Set.Ioi (0 : ℝ))
    rw [measure_univ, nonpos_iff_eq_zero.mp hle, hcompl, add_zero] at huniv; norm_num at huniv
  exact hIoi_pos.trans_le (measure_mono fun g hg ↦ (hf_pos g hg).ne')
/-- The ergodic capacity is strictly positive for `0 < P` and `0 < σ_sq`. -/
theorem ergodicCapacity_pos {P σ_sq : ℝ} (hP : 0 < P) (hσ : 0 < σ_sq) : 0 < ergodicCapacity P σ_sq
  := integral_exp_pos_of_pos (integrable_logb_one_add_roundSNR hP.le hσ) fun _ hg ↦ Real.logb_pos
  (by norm_num) (by linarith [roundSNR_pos hP hσ hg])
private theorem logb_roundSNR_div_strictAnti {σ_sq g P₁ P₂ : ℝ} (hσ : 0 < σ_sq) (hg : 0 < g) (hP₁ :
  0 < P₁) (hP₁₂ : P₁ < P₂) : Real.logb 2 (1 + roundSNR P₂ σ_sq g) / P₂ < Real.logb 2 (1 + roundSNR
  P₁ σ_sq g) / P₁ := by
  have hP₂ : 0 < P₂ := hP₁.trans hP₁₂; let x₁ := roundSNR P₁ σ_sq g; let x₂ := roundSNR P₂ σ_sq g
  have hx₂ : 0 < x₂ := roundSNR_pos hP₂ hσ hg
  have ha : 0 < 1 - P₁ / P₂ := sub_pos.mpr ((div_lt_one hP₂).mpr hP₁₂)
  have hb : 0 < P₁ / P₂ := div_pos hP₁ hP₂
  have hcomb : (1 - P₁ / P₂) * 1 + (P₁ / P₂) * (1 + x₂) = 1 + x₁ := by
    dsimp only [x₁, x₂]; rw [roundSNR_def, roundSNR_def]; field_simp [hP₂.ne', hσ.ne']; ring
  have hconc := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by
    linarith : 0 < 1 + x₂)) (by linarith) ha hb (sub_add_cancel 1 (P₁ / P₂))
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, hcomb] at hconc
  have hdiv : Real.log (1 + x₂) / P₂ < Real.log (1 + x₁) / P₁ := by
    rw [div_lt_div_iff₀ hP₂ hP₁]; have hmul := mul_lt_mul_of_pos_right hconc hP₂
    linarith [show P₁ / P₂ * Real.log (1 + x₂) * P₂ = Real.log (1 + x₂) * P₁ by
      field_simp [hP₂.ne']]
  rw [Real.logb, Real.logb, div_div, div_div, mul_comm (Real.log 2) P₂, mul_comm (Real.log 2) P₁, ←
    div_div, ← div_div]
  exact div_lt_div_of_pos_right hdiv (Real.log_pos (by norm_num))
/-- Strict antitonicity of $P \mapsto \bar{C}(P) / P$ on $(0, \infty)$ for `0 < σ_sq`. -/
theorem strictAntiOn_ergodicCapacity_div {σ_sq : ℝ} (hσ : 0 < σ_sq) : StrictAntiOn (fun P : ℝ ↦
  ergodicCapacity P σ_sq / P) (Set.Ioi 0) := by
  intro P₁ hP₁ P₂ hP₂ hP₁₂; rw [Set.mem_Ioi] at hP₁ hP₂; dsimp only
  rw [ergodicCapacity_def, ergodicCapacity_def, ← integral_div, ← integral_div]
  have hint₁ := (integrable_logb_one_add_roundSNR hP₁.le hσ).div_const P₁
  have hint₂ := (integrable_logb_one_add_roundSNR hP₂.le hσ).div_const P₂
  rw [← sub_pos, ← integral_sub hint₁ hint₂]
  exact integral_exp_pos_of_pos (hint₁.sub hint₂) fun _ hg ↦ sub_pos.mpr
    (logb_roundSNR_div_strictAnti hσ hg hP₁ hP₁₂)
/-- For every `0 < P` and `0 < σ_sq`, $\bar{C}(P) / P < 1 / (\sigma^2 \ln 2)$. -/
theorem ergodicCapacity_div_lt_inv_mul_log_two {P σ_sq : ℝ} (hP : 0 < P) (hσ : 0 < σ_sq) :
  ergodicCapacity P σ_sq / P < 1 / (σ_sq * Real.log 2) := by
  have hrhs : 1 / (σ_sq * Real.log 2) = ∫ g, (g / (σ_sq * Real.log 2)) ∂exp1 := by
    rw [integral_div]; simp [TauCeti.Probability.integral_id_expMeasure zero_lt_one]
  have hint1 := integrable_id_exp1.div_const (σ_sq * Real.log 2)
  have hint2 := (integrable_logb_one_add_roundSNR hP.le hσ).div_const P
  rw [ergodicCapacity_def, ← integral_div, hrhs, ← sub_pos, ← integral_sub hint1 hint2]
  refine integral_exp_pos_of_pos (hint1.sub hint2) fun g hg ↦ ?_
  rw [sub_pos, Real.logb, div_div]; have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (div_lt_div_of_pos_right (log_one_add_lt_self (roundSNR_pos hP hσ hg)) (mul_pos hlog2
    hP)).trans_eq (by rw [roundSNR_def]; field_simp [hP.ne', hσ.ne', hlog2.ne'])
/-- Quantitative lower bound $1 / (\sigma^2 \ln 2) - 2 P / (\sigma^4 \ln 2) \le \bar{C}(P) / P$. -/
theorem ergodicCapacity_div_ge_sub_quadratic {P σ_sq : ℝ} (hP : 0 < P) (hσ : 0 < σ_sq) : 1 / (σ_sq
  * Real.log 2) - (2 * P) / (σ_sq ^ 2 * Real.log 2) ≤ ergodicCapacity P σ_sq / P := by
  have hsq_int := TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 2
  have hlhs : 1 / (σ_sq * Real.log 2) - (2 * P) / (σ_sq ^ 2 * Real.log 2) = ∫ g, (g / (σ_sq *
    Real.log 2) - P * g ^ 2 / (σ_sq ^ 2 * Real.log 2)) ∂exp1 := by
    rw [integral_sub (integrable_id_exp1.div_const _) ((hsq_int.const_mul P).div_const _),
      integral_div, integral_div, integral_const_mul]
    simp [TauCeti.Probability.integral_id_expMeasure zero_lt_one,
      TauCeti.Probability.integral_sq_expMeasure zero_lt_one, mul_comm P 2]
  rw [hlhs, ergodicCapacity_def, ← integral_div]
  refine integral_mono_ae ((integrable_id_exp1.div_const _).sub ((hsq_int.const_mul P).div_const
    _)) ((integrable_logb_one_add_roundSNR hP.le hσ).div_const P) ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with g hg
  let x := roundSNR P σ_sq g; have hx : 0 < x := roundSNR_pos hP hσ hg
  have hlog_ge : x - x ^ 2 ≤ Real.log (1 + x) := by
    refine (?_ : x - x ^ 2 ≤ x / (1 + x)).trans (div_le_log_one_add_and_le hx.le).1
    rw [le_div_iff₀ (by linarith : 0 < 1 + x)]
    linarith [pow_nonneg hx.le 3, show (x - x ^ 2) * (1 + x) = x - x ^ 3 by ring]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num); rw [Real.logb, div_div]
  exact (show g / (σ_sq * Real.log 2) - P * g ^ 2 / (σ_sq ^ 2 * Real.log 2) = (x - x ^ 2) /
    (Real.log 2 * P) by
    dsimp only [x]; rw [roundSNR_def]; field_simp [hP.ne', hσ.ne', hlog2.ne']).le.trans
    (div_le_div_of_nonneg_right hlog_ge (mul_pos hlog2 hP).le)
/-- Low-power limit $\lim_{P \to 0^+} \bar{C}(P) / P = 1 / (\sigma^2 \ln 2)$. -/
theorem tendsto_ergodicCapacity_div_nhdsGT_zero {σ_sq : ℝ} (hσ : 0 < σ_sq) : Tendsto (fun P : ℝ ↦
  ergodicCapacity P σ_sq / P) (𝓝[>] 0) (𝓝 (1 / (σ_sq * Real.log 2))) := by
  have h_lower : Tendsto (fun P : ℝ ↦ 1 / (σ_sq * Real.log 2) - (2 * P) / (σ_sq ^ 2 * Real.log 2))
    (𝓝[>] 0) (𝓝 (1 / (σ_sq * Real.log 2))) := by
    have hP0 : Tendsto (fun P : ℝ ↦ P) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using tendsto_const_nhds.sub ((hP0.const_mul 2).div_const (σ_sq ^ 2 * Real.log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with P hP using ergodicCapacity_div_ge_sub_quadratic hP hσ
  · filter_upwards [self_mem_nhdsWithin] with P hP using
      (ergodicCapacity_div_lt_inv_mul_log_two hP hσ).le

/-! ### Exact Wald Stopping-Time Identity, Overshoot Sandwich, and Squeeze Theorem -/
private theorem integrable_roundMI_exp1 {N_k P_k σ_sq : ℝ} (hP : 0 ≤ P_k) (hσ : 0 < σ_sq) :
  Integrable (fun x : ℝ ↦ roundMutualInfo N_k (roundSNR P_k σ_sq x)) exp1 := by
  simp_rw [roundMutualInfo_def]; exact (integrable_logb_one_add_roundSNR hP hσ).const_mul _
private theorem integral_roundTransmitted_comp (b N P : ℕ → ℝ) (σ_sq : ℝ) {K : ℕ} (k : Fin K) {f :
  ℝ → ℝ} (hf : Integrable f exp1) : Integrable ((roundTransmittedEvent b N P σ_sq K k).indicator
  (fun g' ↦ f (g' k))) (gainPi K) ∧ ∫ g, (roundTransmittedEvent b N P σ_sq K k).indicator (fun g' ↦
  f (g' k)) g ∂(gainPi K) = (∫ x, f x ∂exp1) * pOut b N P σ_sq (k : ℕ) := by
  have : IsProbabilityMeasure exp1 := isProbabilityMeasure_expMeasure zero_lt_one
  refine ⟨(integrable_comp_eval (μ := fun _ : Fin K ↦ expMeasure 1) (i := k) hf).indicator
    (measurableSet_roundTransmittedEvent b N P σ_sq K k), ?_⟩
  rcases K with _ | m
  · exact Fin.elim0 k
  · let μ : Fin (m + 1) → Measure ℝ := fun _ ↦ expMeasure 1
    let ν : Fin m → Measure ℝ := fun _ ↦ expMeasure 1
    have hk_le : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.isLt
    let E : Set (Fin m → ℝ) := prefixGainProj (k : ℕ) hk_le ⁻¹' outageEvent b N P σ_sq (k : ℕ)
    have hE_meas : MeasurableSet E := (measurableSet_outageEvent b N P σ_sq (k : ℕ)).preimage
      (measurable_prefixGainProj (k : ℕ) hk_le)
    have hproj_indep : ∀ (x : ℝ) (y : Fin m → ℝ), prefixGainProj (k : ℕ) k.isLt.le (k.insertNth x
      y) = prefixGainProj (k : ℕ) hk_le y := by
      intro x y; ext j; rw [prefixGainProj_apply, prefixGainProj_apply]
      have hsucc : k.succAbove ⟨j, j.isLt.trans_le hk_le⟩ = ⟨j, j.isLt.trans_le k.isLt.le⟩ := by
        rw [Fin.succAbove_of_castSucc_lt k ⟨j, j.isLt.trans_le hk_le⟩ j.isLt]; rfl
      rw [← hsucc, Fin.insertNth_apply_succAbove]
    have hdecomp : ∫ g, (roundTransmittedEvent b N P σ_sq (m + 1) k).indicator (fun g' ↦ f (g' k))
      g ∂(Measure.pi μ) = ∫ z : ℝ × (Fin m → ℝ), f z.1 * E.indicator (fun _ ↦ (1 : ℝ)) z.2
      ∂(exp1.prod (Measure.pi ν)) := by
      rw [← ((measurePreserving_piFinSuccAbove μ k).symm).integral_comp']
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      change (roundTransmittedEvent b N P σ_sq (m + 1) k).indicator (fun g' ↦ f (g' k))
        (k.insertNth z.1 z.2) = f z.1 * E.indicator (fun _ ↦ (1 : ℝ)) z.2
      have hmem : k.insertNth z.1 z.2 ∈ roundTransmittedEvent b N P σ_sq (m + 1) k ↔ z.2 ∈ E := by
        rw [mem_roundTransmittedEvent_iff, mem_preimage, hproj_indep]
      by_cases hz : z.2 ∈ E
      · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz, Fin.insertNth_apply_same,
          mul_one]
      · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz, mul_zero]
    rw [hdecomp, integral_prod _ (hf.mul_prod ((integrable_const (1 : ℝ)).indicator hE_meas))]
    simp_rw [integral_const_mul]; rw [integral_mul_const]
    have hmp := measurePreserving_prefixGainProj (K := m) (k : ℕ) hk_le
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one, pOut_def, ←
      hmp.map_eq, map_measureReal_apply hmp.measurable (measurableSet_outageEvent b N P σ_sq (k :
      ℕ))]
/-- Integrability of round-`k` mutual information restricted to `roundTransmittedEvent`. -/
theorem integrable_roundTransmitted_roundMutualInfo {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ} (hP : ∀ l <
  K, 0 ≤ P l) (hσ : 0 < σ_sq) (k : Fin K) : Integrable ((roundTransmittedEvent b N P σ_sq K
  k).indicator (fun g' ↦ roundMutualInfo (N k) (roundSNR (P k) σ_sq (g' k)))) (Measure.pi (fun _ :
  Fin K ↦ expMeasure 1)) := (integral_roundTransmitted_comp b N P σ_sq k (integrable_roundMI_exp1
  (hP k k.isLt) hσ)).1
/-- Exact Wald-type factorization of expected mutual information accumulated in round `k + 1`. -/
theorem integral_roundTransmitted_roundMutualInfo {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ} (hP : ∀ l < K,
  0 ≤ P l) (hσ : 0 < σ_sq) (k : Fin K) : ∫ g, (roundTransmittedEvent b N P σ_sq K k).indicator (fun
  g' ↦ roundMutualInfo (N k) (roundSNR (P k) σ_sq (g' k))) g ∂(Measure.pi (fun _ : Fin K ↦
  expMeasure 1)) = N k * ergodicCapacity (P k) σ_sq * pOut b N P σ_sq (k : ℕ) := by
  rw [(integral_roundTransmitted_comp b N P σ_sq k (integrable_roundMI_exp1 (hP k k.isLt) hσ)).2]
  congr 1; simp_rw [roundMutualInfo_def]; rw [integral_const_mul, ← ergodicCapacity_def]
/-- Unconditional multi-power cycle-reward upper bound over `Finset.range K`. -/
theorem expectedReward_pOut_le_sum_ergodicCapacity {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ} (hN : ∀ l <
  K, 0 ≤ N l) (hP : ∀ l < K, 0 ≤ P l) (hσ : 0 < σ_sq) : expectedReward b (pOut b N P σ_sq) K ≤ ∑ k
  ∈ Finset.range K, N k * ergodicCapacity (P k) σ_sq * pOut b N P σ_sq k := by
  have : IsProbabilityMeasure exp1 := isProbabilityMeasure_expMeasure zero_lt_one
  let μK := gainPi K
  have hae_nonneg : ∀ᵐ g ∂μK, ∀ l : Fin K, 0 ≤ g l := eventually_all.mpr fun l ↦
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin K ↦ expMeasure 1) (i := l)).eventually
    ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le)
  have hle : cycleRewardRV b N P σ_sq K ≤ᵐ[μK] fun g ↦ ∑ k : Fin K, (roundTransmittedEvent b N P
    σ_sq K k).indicator (fun g' ↦ roundMutualInfo (N k) (roundSNR (P k) σ_sq (g' k))) g :=
    hae_nonneg.mono fun _ hg ↦ cycleRewardRV_le_stoppedMutualInfo hN hP hσ.le hg
  have hint_rhs := integrable_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
    integrable_roundTransmitted_roundMutualInfo (b := b) (N := N) hP hσ k
  have hint_le := integral_mono_ae (integrable_cycleRewardRV b N P σ_sq K) hint_rhs hle
  rw [integral_cycleRewardRV] at hint_le; refine hint_le.trans_eq ?_
  rw [integral_finsetSum Finset.univ (fun k _ ↦ integrable_roundTransmitted_roundMutualInfo hP hσ
    k), ← Fin.sum_univ_eq_sum_range (fun k ↦ N k * ergodicCapacity (P k) σ_sq * pOut b N P σ_sq k)
    K]
  exact Finset.sum_congr rfl fun k _ ↦ integral_roundTransmitted_roundMutualInfo hP hσ k
/-- Unconditional equal-power bound `expectedReward ≤ expectedTime * ergodicCapacity` on `pOut`. -/
theorem expectedReward_pOut_const_power_le {b N : ℕ → ℝ} {P_const σ_sq : ℝ} {K : ℕ} (hN : ∀ l < K,
  0 ≤ N l) (hP : 0 ≤ P_const) (hσ : 0 < σ_sq) : expectedReward b (pOut b N (fun _ ↦ P_const) σ_sq)
  K ≤ expectedTime N (pOut b N (fun _ ↦ P_const) σ_sq) K * ergodicCapacity P_const σ_sq := by
  refine (expectedReward_pOut_le_sum_ergodicCapacity hN (fun _ _ ↦ hP) hσ).trans_eq ?_
  rw [expectedTime_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Unconditional equal-power bound `spectralEfficiency ≤ ergodicCapacity` on `pOut`. -/
theorem spectralEfficiency_pOut_le_ergodicCapacity {b N : ℕ → ℝ} {P_const σ_sq : ℝ} {K : ℕ} (hN : ∀
  l < K, 0 ≤ N l) (hP : 0 ≤ P_const) (hσ : 0 < σ_sq) : spectralEfficiency b N (pOut b N (fun _ ↦
  P_const) σ_sq) K ≤ ergodicCapacity P_const σ_sq := by
  rw [spectralEfficiency_def]
  rcases eq_or_lt_of_le (expectedTime_nonneg hN fun k _ ↦ pOut_nonneg b N (fun _ ↦ P_const) σ_sq k)
    with hT_zero | hT_pos
  · rw [← hT_zero, div_zero]; exact ergodicCapacity_nonneg hP hσ
  · rw [div_le_iff₀ hT_pos, mul_comm]; exact expectedReward_pOut_const_power_le hN hP hσ
/-- Expected mutual information $\mathbb{E}\{I_{\mathcal{K}}\}$ in the stopping round. -/
def expectedLastMutualInfo (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) : ℝ :=
  if hK : 0 < K then ∫ g, roundMutualInfo (N (cycleRoundsRV b N P σ_sq K g - 1))
    (roundSNR (P (cycleRoundsRV b N P σ_sq K g - 1)) σ_sq (g ⟨cycleRoundsRV b N P σ_sq K g - 1,
      by have := cycleRoundsRV_bounds b N P σ_sq hK g; omega⟩))
    ∂(Measure.pi (fun _ : Fin K ↦ expMeasure 1)) else 0
/-- Definitional expansion of `expectedLastMutualInfo`. -/
theorem expectedLastMutualInfo_def (b N P : ℕ → ℝ) (σ_sq : ℝ) (K : ℕ) :
    expectedLastMutualInfo b N P σ_sq K = if hK : 0 < K then ∫ g,
      roundMutualInfo (N (cycleRoundsRV b N P σ_sq K g - 1))
        (roundSNR (P (cycleRoundsRV b N P σ_sq K g - 1)) σ_sq (g ⟨cycleRoundsRV b N P σ_sq K g - 1,
          by have := cycleRoundsRV_bounds b N P σ_sq hK g; omega⟩))
        ∂(Measure.pi (fun _ : Fin K ↦ expMeasure 1)) else 0 := rfl
/-- With zero maximum rounds (`K = 0`), `expectedLastMutualInfo` is `0`. -/
@[simp] theorem expectedLastMutualInfo_zero (b N P : ℕ → ℝ) (σ_sq : ℝ) :
    expectedLastMutualInfo b N P σ_sq 0 = 0 := by simp [expectedLastMutualInfo]
private theorem sum_fin_ite_lt_prefix {K m : ℕ} (hm : m ≤ K) (g : Fin K → ℝ) (f : ℕ → ℝ → ℝ) : (∑ l
  : Fin K, if (l : ℕ) < m then f l (g l) else 0) = ∑ l : Fin m, f l (prefixGainProj m hm g l) := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun (l : Fin K) hl ↦ ⟨l, (Finset.mem_filter.mp hl).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun l _ ↦ ⟨⟨l, l.isLt.trans_le hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩, rfl⟩)
    (fun _ _ ↦ by simp [prefixGainProj_apply])
private theorem expectedLastMutualInfo_eq_integral_sum (b N P : ℕ → ℝ) (σ_sq : ℝ) {K : ℕ} (hK : 0 <
  K) : expectedLastMutualInfo b N P σ_sq K = ∫ g, (∑ k : Fin K, ({g' : Fin K → ℝ | cycleRoundsRV b
  N P σ_sq K g' = (k : ℕ) + 1}).indicator (fun g' ↦ roundMutualInfo (N k) (roundSNR (P k) σ_sq (g'
  k))) g) ∂(gainPi K) := by
  rw [expectedLastMutualInfo_def, dite_eq_left hK]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  dsimp only; have hbnd := cycleRoundsRV_bounds b N P σ_sq hK g
  let κ : Fin K := ⟨cycleRoundsRV b N P σ_sq K g - 1, by omega⟩; symm; rw [Fintype.sum_eq_single κ]
  · rw [Set.indicator_of_mem (by simp [κ]; omega)]
  · exact fun k hk_ne ↦ Set.indicator_of_notMem
      (by simp only [Set.mem_ofPred_eq]; intro h; apply hk_ne; ext; dsimp only [κ]; omega) _
private theorem integrable_stop_roundMI {b N P : ℕ → ℝ} {σ_sq : ℝ} {K : ℕ} (hK : 0 < K) (hP : ∀ l <
  K, 0 ≤ P l) (hσ : 0 < σ_sq) (k : Fin K) : Integrable (({g' : Fin K → ℝ | cycleRoundsRV b N P σ_sq
  K g' = (k : ℕ) + 1}).indicator (fun g' ↦ roundMutualInfo (N k) (roundSNR (P k) σ_sq (g' k))))
  (gainPi K) := by
  have : IsProbabilityMeasure exp1 := isProbabilityMeasure_expMeasure zero_lt_one
  exact (integrable_comp_eval (μ := fun _ : Fin K ↦ expMeasure 1) (i := k) (integrable_roundMI_exp1
    (hP k k.isLt) hσ)).indicator (measurableSet_cycleRoundsRV_eq b N P σ_sq hK k)
private theorem stoppedMI_sub_lastMI_le_accumBits (b N P : ℕ → ℝ) (σ_sq : ℝ) {K : ℕ} (hK : 0 < K)
  (g : Fin K → ℝ) : (∑ k : Fin K, (roundTransmittedEvent b N P σ_sq K k).indicator (fun g' ↦
  roundMutualInfo (N k) (roundSNR (P k) σ_sq (g' k))) g) - (∑ k : Fin K, ({g' : Fin K → ℝ |
  cycleRoundsRV b N P σ_sq K g' = (k : ℕ) + 1}).indicator (fun g' ↦ roundMutualInfo (N k) (roundSNR
  (P k) σ_sq (g' k))) g) ≤ accumBits b (cycleRoundsRV b N P σ_sq K g - 1) := by
  have hbnd := cycleRoundsRV_bounds b N P σ_sq hK g; let κ := cycleRoundsRV b N P σ_sq K g - 1
  refine le_trans (le_of_eq (b := ∑ k : Fin K, if (k : ℕ) < κ then roundMutualInfo (N k) (roundSNR
    (P k) σ_sq (g k)) else 0) ?_) ?_
  · rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk_lt : (k : ℕ) < κ
    · have htr := (mem_roundTransmittedEvent_iff_lt_cycleRoundsRV b N P σ_sq K k g).mpr (by omega)
      have hne : g ∉ {g' : Fin K → ℝ | cycleRoundsRV b N P σ_sq K g' = (k : ℕ) + 1} := by
        simp only [Set.mem_ofPred_eq]; omega
      rw [Set.indicator_of_mem htr, Set.indicator_of_notMem hne, ite_eq_left hk_lt, sub_zero]
    · rw [ite_eq_right hk_lt]; by_cases hk_eq : cycleRoundsRV b N P σ_sq K g = (k : ℕ) + 1
      · have htr := (mem_roundTransmittedEvent_iff_lt_cycleRoundsRV b N P σ_sq K k g).mpr (by
          omega)
        rw [Set.indicator_of_mem htr, Set.indicator_of_mem hk_eq, sub_self]
      · have hntr : g ∉ roundTransmittedEvent b N P σ_sq K k := by
          rw [mem_roundTransmittedEvent_iff_lt_cycleRoundsRV]; omega
        rw [Set.indicator_of_notMem hntr, Set.indicator_of_notMem hk_eq, sub_zero]
  · change _ ≤ accumBits b κ; rcases eq_zero_or_pos κ with hκ0 | hκ_pos
    · simp [hκ0]
    · have hκ_lt_K : κ < K := by omega
      have htr : prefixGainProj κ hκ_lt_K.le g ∈ outageEvent b N P σ_sq κ :=
        (mem_roundTransmittedEvent_iff b N P σ_sq K ⟨κ, hκ_lt_K⟩ g).mp
        ((mem_roundTransmittedEvent_iff_lt_cycleRoundsRV b N P σ_sq K ⟨κ, hκ_lt_K⟩ g).mpr (by
        dsimp [κ]; omega))
      have hlt := ((mem_outageEvent_iff_Icc b N P σ_sq κ _).mp htr).2 κ le_rfl hκ_pos
      rw [sum_fin_ite_lt_prefix hκ_lt_K.le g (fun l x ↦ roundMutualInfo (N l) (roundSNR (P l) σ_sq
        x))]
      exact (Finset.sum_congr rfl fun l _ ↦ (ite_eq_left l.isLt).symm).le.trans hlt.le
/-- Exact equal-power Wald overshoot lower bound on `pOut`. -/
theorem expectedTime_mul_ergodicCapacity_sub_expectedLastMutualInfo_le {b N : ℕ → ℝ} {P_const σ_sq
  : ℝ} {K : ℕ} (hK : 0 < K) (hP : 0 ≤ P_const) (hσ : 0 < σ_sq) : expectedTime N (pOut b N (fun _ ↦
  P_const) σ_sq) K * ergodicCapacity P_const σ_sq - expectedLastMutualInfo b N (fun _ ↦ P_const)
  σ_sq K ≤ expectedReward b (pOut b N (fun _ ↦ P_const) σ_sq) K + pOut b N (fun _ ↦ P_const) σ_sq K
  * accumBits b K - expectedLastBits b (pOut b N (fun _ ↦ P_const) σ_sq) K := by
  let P : ℕ → ℝ := fun _ ↦ P_const; let μK := gainPi K
  have hint_stopped := integrable_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
    integrable_roundTransmitted_roundMutualInfo (b := b) (N := N) (P := P) (fun _ _ ↦ hP) hσ k
  have hint_last := integrable_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
    integrable_stop_roundMI (b := b) (N := N) (P := P) hK (fun _ _ ↦ hP) hσ k
  obtain ⟨hint_acc, hval_acc⟩ := integral_comp_cycleRoundsRV_pred b N P σ_sq hK (accumBits b)
  have hle := integral_mono (μ := μK) (hint_stopped.sub hint_last) hint_acc
    (stoppedMI_sub_lastMI_le_accumBits b N P σ_sq hK)
  simp only [Pi.sub_apply] at hle
  rw [integral_sub hint_stopped hint_last, hval_acc, sum_accumBits_mul_stoppingRoundProb, ←
    expectedLastMutualInfo_eq_integral_sum b N P σ_sq hK] at hle
  have hstopped : (∫ g, (∑ k : Fin K, (roundTransmittedEvent b N P σ_sq K k).indicator (fun g' ↦
    roundMutualInfo (N k) (roundSNR (P k) σ_sq (g' k))) g) ∂μK) = expectedTime N (pOut b N P σ_sq)
    K * ergodicCapacity P_const σ_sq := by
    rw [integral_finsetSum Finset.univ (fun k _ ↦ integrable_roundTransmitted_roundMutualInfo (fun
      _ _ ↦ hP) hσ k), expectedTime_def, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun k ↦ N k *
      pOut b N P σ_sq k * ergodicCapacity P_const σ_sq) K]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_roundTransmitted_roundMutualInfo (fun _ _ ↦ hP) hσ k]; dsimp only [P]; ring
  rwa [hstopped] at hle
/-- Uniform-integrability tail bound on `expectedLastMutualInfo` for bounded `0 ≤ N l ≤ N_max`. -/
theorem expectedLastMutualInfo_le_sqrt_expectedTime {b N : ℕ → ℝ} {N_max P_const σ_sq : ℝ} {K : ℕ}
  (hK : 0 < K) (hN : ∀ l < K, 0 ≤ N l ∧ N l ≤ N_max) (hP : 0 ≤ P_const) (hσ : 0 < σ_sq) :
  expectedLastMutualInfo b N (fun _ ↦ P_const) σ_sq K ≤ (N_max + ∫ x, (Real.logb 2 (1 + roundSNR
  P_const σ_sq x)) ^ 2 ∂(expMeasure 1)) * Real.sqrt (expectedTime N (pOut b N (fun _ ↦ P_const)
  σ_sq) K) := by
  have : IsProbabilityMeasure exp1 := isProbabilityMeasure_expMeasure zero_lt_one
  let P : ℕ → ℝ := fun _ ↦ P_const; let p := pOut b N P σ_sq; let μK := gainPi K
  let Y : ℝ → ℝ := fun x ↦ Real.logb 2 (1 + roundSNR P_const σ_sq x)
  have hint_k := fun k : Fin K ↦ integrable_stop_roundMI (b := b) (N := N) (P := P) hK (fun _ _ ↦
    hP) hσ k
  have hlast_eq := expectedLastMutualInfo_eq_integral_sum b N P σ_sq hK
  rcases eq_or_lt_of_le
    (expectedTime_nonneg (fun l hl ↦ (hN l hl).1) fun k _ ↦ pOut_nonneg b N P σ_sq k)
    with hT_zero | hT_pos
  · rw [← hT_zero, Real.sqrt_zero, mul_zero, hlast_eq, integral_finsetSum Finset.univ fun k _ ↦
      hint_k k]
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ mul_nonneg (hN k
      (Finset.mem_range.mp hk)).1 (pOut_nonneg b N P σ_sq k)).mp (by rw [← expectedTime_def]; exact
      hT_zero.symm)
    refine le_of_eq (Finset.sum_eq_zero fun k _ ↦ ?_)
    rcases mul_eq_zero.mp (hterm_zero k (Finset.mem_range.mpr k.isLt)) with hNk | hpk
    · simp [hNk]
    · have hr := measureReal_roundTransmittedEvent b N P σ_sq K k
      rw [show pOut b N P σ_sq k = 0 from hpk, measureReal_eq_zero_iff] at hr
      have hsub : {g' : Fin K → ℝ | cycleRoundsRV b N P σ_sq K g' = (k : ℕ) + 1} ⊆
        roundTransmittedEvent b N P σ_sq K k := fun g' hg' ↦
        (mem_roundTransmittedEvent_iff_lt_cycleRoundsRV b N P σ_sq K k g').mpr (by
        simp only [Set.mem_ofPred_eq] at hg'; omega)
      rw [integral_indicator (measurableSet_cycleRoundsRV_eq b N P σ_sq hK k),
        setIntegral_measure_zero _ (measure_mono_null hsub hr)]
  · let M := Real.sqrt (expectedTime N p K); have hM_pos : 0 < M := Real.sqrt_pos.mpr hT_pos
    have htr_sq := fun k : Fin K ↦ integral_roundTransmitted_comp b N P σ_sq k
      ((integrable_sq_logb_one_add_roundSNR hP hσ).const_mul (N k / M))
    have hdom_int : Integrable (fun g : Fin K → ℝ ↦ N_max * M + ∑ k : Fin K, (roundTransmittedEvent
      b N P σ_sq K k).indicator (fun g' ↦ (N k / M) * (Y (g' k)) ^ 2) g) μK := (integrable_const
      _).add (integrable_finsetSum Finset.univ fun k _ ↦ (htr_sq k).1)
    have hpw : ∀ g : Fin K → ℝ, (∑ k : Fin K, ({g' : Fin K → ℝ | cycleRoundsRV b N P σ_sq K g' = (k
      : ℕ) + 1}).indicator (fun g' ↦ roundMutualInfo (N k) (roundSNR (P k) σ_sq (g' k))) g) ≤ N_max
      * M + ∑ k : Fin K, (roundTransmittedEvent b N P σ_sq K k).indicator (fun g' ↦ (N k / M) * (Y
      (g' k)) ^ 2) g := fun g ↦ by
      have hbnd := cycleRoundsRV_bounds b N P σ_sq hK g
      let κ : Fin K := ⟨cycleRoundsRV b N P σ_sq K g - 1, by omega⟩
      have hκ_mem : g ∈ {g' : Fin K → ℝ | cycleRoundsRV b N P σ_sq K g' = (κ : ℕ) + 1} := by
        simp [κ]; omega
      have hκ_tr := (mem_roundTransmittedEvent_iff_lt_cycleRoundsRV b N P σ_sq K κ g).mpr
        (by dsimp [κ]; omega)
      have hnot : ∀ k ≠ κ, ({g' : Fin K → ℝ | cycleRoundsRV b N P σ_sq K g' = (k : ℕ) +
          1}).indicator (fun g' ↦ roundMutualInfo (N k) (roundSNR (P k) σ_sq (g' k))) g = 0 :=
        fun k hk ↦ Set.indicator_of_notMem
          (by simp only [Set.mem_ofPred_eq]; intro h; apply hk; ext; dsimp [κ]; omega) _
      rw [Fintype.sum_eq_single κ hnot, Set.indicator_of_mem hκ_mem, roundMutualInfo_def]
      have hy_bound : Y (g κ) ≤ M + (Y (g κ)) ^ 2 / M := by
        rw [add_div' _ _ _ hM_pos.ne', le_div_iff₀ hM_pos]
        nlinarith [sq_nonneg (Y (g κ) - M / 2), sq_nonneg M]
      have hκ_single : (N κ / M) * (Y (g κ)) ^ 2 ≤ ∑ k : Fin K, (roundTransmittedEvent b N P σ_sq K
        k).indicator (fun g' ↦ (N k / M) * (Y (g' k)) ^ 2) g := by
        refine (Finset.single_le_sum (f := fun k : Fin K ↦ (roundTransmittedEvent b N P σ_sq K
          k).indicator (fun g' ↦ (N k / M) * (Y (g' k)) ^ 2) g) (fun k _ ↦
          Set.indicator_apply_nonneg fun _ ↦ mul_nonneg (div_nonneg (hN k k.isLt).1 hM_pos.le)
          (sq_nonneg _)) (Finset.mem_univ κ)).trans' ?_
        rw [Set.indicator_of_mem hκ_tr]
      linarith [mul_le_mul_of_nonneg_left hy_bound (hN κ κ.isLt).1, mul_le_mul_of_nonneg_right (hN
        κ κ.isLt).2 hM_pos.le, show N κ * (M + (Y (g κ)) ^ 2 / M) = N κ * M + (N κ / M) * (Y (g κ))
        ^ 2 by ring]
    rw [hlast_eq]; refine (integral_mono (integrable_finsetSum Finset.univ fun k _ ↦ hint_k k)
      hdom_int hpw).trans_eq ?_
    rw [integral_add (integrable_const _) (integrable_finsetSum Finset.univ fun k _ ↦ (htr_sq
      k).1), integral_const, probReal_univ, one_smul, integral_finsetSum Finset.univ (fun k _ ↦
      (htr_sq k).1)]
    have hsum_sq : (∑ k : Fin K, ∫ g, (roundTransmittedEvent b N P σ_sq K k).indicator (fun g' ↦ (N
      k / M) * (Real.logb 2 (1 + roundSNR P_const σ_sq (g' k))) ^ 2) g ∂μK) = expectedTime N p K *
      ((∫ x, (Y x) ^ 2 ∂exp1) / M) := by
      rw [expectedTime_def, ← Fin.sum_univ_eq_sum_range (fun k ↦ N k * p k) K, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(htr_sq k).2, integral_const_mul]; dsimp only [p, Y]; ring
    have hTM : expectedTime N p K / M = M := (div_eq_iff hM_pos.ne').mpr (Real.mul_self_sqrt
      hT_pos.le).symm
    rw [hsum_sq, show expectedTime N p K * ((∫ x, (Y x) ^ 2 ∂exp1) / M) = (∫ x, (Y x) ^ 2 ∂exp1) *
      (expectedTime N p K / M) by ring, hTM]
    dsimp only [M, Y, p, P]; ring
/-- Equal-power `pOut` squeeze theorem: `spectralEfficiency → ergodicCapacity`. -/
theorem tendsto_spectralEfficiency_pOut_ergodicCapacity {b N : ℕ → ℕ → ℝ} {K_seq : ℕ → ℕ} {N_max
  P_const σ_sq : ℝ} (hP : 0 ≤ P_const) (hσ : 0 < σ_sq) (hK_pos : ∀ n, 0 < K_seq n) (hN : ∀ n, ∀ l <
  K_seq n, 0 ≤ N n l ∧ N n l ≤ N_max) (hb : ∀ n, ∀ l < K_seq n, 0 ≤ b n l) (hT_top : Tendsto (fun n
  ↦ expectedTime (N n) (pOut (b n) (N n) (fun _ ↦ P_const) σ_sq) (K_seq n)) atTop atTop) (hrem_zero
  : Tendsto (fun n ↦ pOut (b n) (N n) (fun _ ↦ P_const) σ_sq (K_seq n) * accumBits (b n) (K_seq n)
  / expectedTime (N n) (pOut (b n) (N n) (fun _ ↦ P_const) σ_sq) (K_seq n)) atTop (𝓝 0)) : Tendsto
  (fun n ↦ spectralEfficiency (b n) (N n) (pOut (b n) (N n) (fun _ ↦ P_const) σ_sq) (K_seq n))
  atTop (𝓝 (ergodicCapacity P_const σ_sq)) := by
  let P0 : ℕ → ℝ := fun _ ↦ P_const; let C := ergodicCapacity P_const σ_sq
  let A := N_max + ∫ x, (Real.logb 2 (1 + roundSNR P_const σ_sq x)) ^ 2 ∂exp1
  let T : ℕ → ℝ := fun n ↦ expectedTime (N n) (pOut (b n) (N n) P0 σ_sq) (K_seq n)
  let rem : ℕ → ℝ := fun n ↦ pOut (b n) (N n) P0 σ_sq (K_seq n) * accumBits (b n) (K_seq n) / T n
  have hsqrt_top : Tendsto (fun n ↦ Real.sqrt (T n)) atTop atTop := tendsto_atTop.mpr fun B ↦ by
    filter_upwards [hT_top.eventually_ge_atTop ((max B 0) ^ 2)] with n hn
    exact (le_max_left B 0).trans ((Real.sqrt_sq (le_max_right B 0)).symm.le.trans
      (Real.sqrt_le_sqrt hn))
  have hlower_lim : Tendsto (fun n ↦ C - A / Real.sqrt (T n) - rem n) atTop (𝓝 C) := by
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hsqrt_top)).sub hrem_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ spectralEfficiency_pOut_le_ergodicCapacity (fun l hl ↦ (hN n l
    hl).1) hP hσ)
  filter_upwards [hT_top.eventually_gt_atTop 0] with n hTn_pos
  have hwald := expectedTime_mul_ergodicCapacity_sub_expectedLastMutualInfo_le (b := b n) (N := N
    n) (hK_pos n) hP hσ
  have htail := expectedLastMutualInfo_le_sqrt_expectedTime (b := b n) (hK_pos n) (hN n) hP hσ
  have hblast_nn : 0 ≤ expectedLastBits (b n) (pOut (b n) (N n) P0 σ_sq) (K_seq n) := by
    rw [expectedLastBits_def]; exact Finset.sum_nonneg fun k hk ↦ mul_nonneg (hb n k
      (Finset.mem_range.mp hk)) (stoppingRoundProb_nonneg (pOut_antitone _ _ _ _) (pOut_nonneg _ _
      _ _ _) k)
  have hdiv_sqrt : A * Real.sqrt (T n) / T n = A / Real.sqrt (T n) := by
    rw [div_eq_div_iff hTn_pos.ne' (Real.sqrt_pos.mpr hTn_pos).ne', mul_assoc, Real.mul_self_sqrt
      hTn_pos.le]
  rw [spectralEfficiency_def, le_div_iff₀ hTn_pos]
  have hmul : (C - A / Real.sqrt (T n) - rem n) * T n = T n * C - A * Real.sqrt (T n) - pOut (b n)
    (N n) P0 σ_sq (K_seq n) * accumBits (b n) (K_seq n) := by
    dsimp only [rem]
    rw [← hdiv_sqrt, sub_mul, sub_mul, div_mul_cancel₀ _ hTn_pos.ne', div_mul_cancel₀ _
      hTn_pos.ne']; ring
  dsimp only [T, C, A, P0] at *; linarith

/-! ### Growing-Prefix Divergence and Vanishing-Ratio Limits on `pOut` -/
private theorem mul_le_accumBits_of_lowerBound {b : ℕ → ℝ} {b_min : ℝ} (hb : ∀ k, b_min ≤ b k) (K :
  ℕ) : (K : ℝ) * b_min ≤ accumBits b K := by
  rw [accumBits_def]; simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun k (_ : k ∈
    Finset.range K) ↦ hb k
/-- When per-round information bits are bounded below by `b_min > 0`, $b_K^\Sigma \to \infty$. -/
theorem tendsto_accumBits_atTop_of_lowerBound {b : ℕ → ℝ} {b_min : ℝ} (hb_pos : 0 < b_min) (hb : ∀
  k, b_min ≤ b k) : Tendsto (accumBits b) atTop atTop := tendsto_atTop_mono
  (mul_le_accumBits_of_lowerBound hb) (tendsto_natCast_atTop_atTop.atTop_mul_const hb_pos)
/-- Growing-prefix outage lower bound forces `expectedTime → ∞` on `pOut`. -/
theorem tendsto_expectedTime_pOut_atTop_of_prefix_lowerBound {b : ℕ → ℕ → ℝ} {N P : ℕ → ℝ} {σ_sq
  N_min c : ℝ} {M_seq K_seq : ℕ → ℕ} (hN_pos : 0 < N_min) (hc_pos : 0 < c) (hN : ∀ k, N_min ≤ N k)
  (hMK : ∀ n, M_seq n ≤ K_seq n) (hM_top : Tendsto M_seq atTop atTop) (hp : ∀ n, ∀ k < M_seq n, c ≤
  pOut (b n) N P σ_sq k) : Tendsto (fun n ↦ expectedTime N (pOut (b n) N P σ_sq) (K_seq n)) atTop
  atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) ((tendsto_natCast_atTop_atTop.comp hM_top).atTop_mul_const
    (mul_pos hN_pos hc_pos))
  rw [expectedTime_def]
  exact ((Finset.sum_le_sum fun k hk ↦ mul_le_mul (hN k) (hp n k (Finset.mem_range.mp hk))
    hc_pos.le (hN_pos.le.trans (hN k))).trans_eq' (by simp [Finset.sum_const, nsmul_eq_mul])).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hMK n)) fun k _ _ ↦ mul_nonneg
    (hN_pos.le.trans (hN k)) (pOut_nonneg _ _ _ _ k))
/-- Growing-prefix outage lower bound plus `pOut ... (K_seq n) → 0` forces `expectedReward → ∞`. -/
theorem tendsto_expectedReward_pOut_atTop_of_prefix_lowerBound {b : ℕ → ℕ → ℝ} {N P : ℕ → ℝ} {σ_sq
  b_min c : ℝ} {M_seq K_seq : ℕ → ℕ} (hb_pos : 0 < b_min) (hc_pos : 0 < c) (hb : ∀ n k, b_min ≤ b n
  k) (hMK : ∀ n, M_seq n ≤ K_seq n) (hM_top : Tendsto M_seq atTop atTop) (hp : ∀ n, ∀ k < M_seq n,
  c ≤ pOut (b n) N P σ_sq k) (hpK : Tendsto (fun n ↦ pOut (b n) N P σ_sq (K_seq n)) atTop (𝓝 0)) :
  Tendsto (fun n ↦ expectedReward (b n) (pOut (b n) N P σ_sq) (K_seq n)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_natCast_atTop_atTop.comp hM_top).atTop_mul_const
    (mul_pos hb_pos (half_pos hc_pos)))
  filter_upwards [hpK.eventually (gt_mem_nhds (half_pos hc_pos))] with n hn_lt
  rw [expectedReward_def]
  have hsum : ∑ _k ∈ Finset.range (M_seq n), b_min * (c / 2) ≤ ∑ k ∈ Finset.range (M_seq n), b n k
    * (pOut (b n) N P σ_sq k - pOut (b n) N P σ_sq (K_seq n)) := Finset.sum_le_sum fun k hk ↦
    mul_le_mul (hb n k) (by linarith [hp n k (Finset.mem_range.mp hk)]) (half_pos hc_pos).le
    (hb_pos.le.trans (hb n k))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  exact hsum.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hMK n)) fun k hk _ ↦
    mul_nonneg (hb_pos.le.trans (hb n k)) (sub_nonneg.mpr (pOut_antitone _ _ _ _ (Nat.le_of_lt
    (Finset.mem_range.mp hk)))))
/-- Growing-prefix outage lower bound yields `expectedLastSymbols / expectedTime → 0` on `pOut`. -/
theorem tendsto_lastSymbols_div_expectedTime_pOut_zero {b : ℕ → ℕ → ℝ} {N P : ℕ → ℝ} {σ_sq N_min
  N_max c : ℝ} {M_seq K_seq : ℕ → ℕ} (hN_pos : 0 < N_min) (hc_pos : 0 < c) (hN : ∀ k, N_min ≤ N k ∧
  N k ≤ N_max) (hMK : ∀ n, M_seq n ≤ K_seq n) (hM_top : Tendsto M_seq atTop atTop) (hp : ∀ n, ∀ k <
  M_seq n, c ≤ pOut (b n) N P σ_sq k) : Tendsto (fun n ↦ expectedLastSymbols N (pOut (b n) N P
  σ_sq) (K_seq n) / expectedTime N (pOut (b n) N P σ_sq) (K_seq n)) atTop (𝓝 0) := by
  have hT_top := tendsto_expectedTime_pOut_atTop_of_prefix_lowerBound hN_pos hc_pos (fun k ↦ (hN
    k).1) hMK hM_top hp
  have hT_nn := fun n ↦ expectedTime_nonneg (p_out := pOut (b n) N P σ_sq) (K := K_seq n) (fun k _
    ↦ hN_pos.le.trans (hN k).1) (fun k _ ↦ pOut_nonneg _ _ _ _ k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((tendsto_const_nhds (x :=
    N_max)).div_atTop hT_top) ?_ ?_
  · filter_upwards [hM_top.eventually_gt_atTop 0] with n hMn using div_nonneg
      (hN_pos.le.trans (expectedLastSymbols_pOut_bounds (b n) P σ_sq
        (hMn.trans_le (hMK n)) fun k _ ↦ hN k).1) (hT_nn n)
  · filter_upwards [hM_top.eventually_gt_atTop 0] with n hMn using div_le_div_of_nonneg_right
      (expectedLastSymbols_pOut_bounds (b n) P σ_sq (hMn.trans_le (hMK n)) fun k _ ↦ hN k).2
      (hT_nn n)
/-- Growing-prefix lower bound and `pOut → 0` give `expectedLastBits / expectedReward → 0`. -/
theorem tendsto_lastBits_div_expectedReward_pOut_zero {b : ℕ → ℕ → ℝ} {N P : ℕ → ℝ} {σ_sq b_min
  b_max c : ℝ} {M_seq K_seq : ℕ → ℕ} (hb_pos : 0 < b_min) (hc_pos : 0 < c) (hb : ∀ n k, b_min ≤ b n
  k ∧ b n k ≤ b_max) (hMK : ∀ n, M_seq n ≤ K_seq n) (hM_top : Tendsto M_seq atTop atTop) (hp : ∀ n,
  ∀ k < M_seq n, c ≤ pOut (b n) N P σ_sq k) (hpK : Tendsto (fun n ↦ pOut (b n) N P σ_sq (K_seq n))
  atTop (𝓝 0)) : Tendsto (fun n ↦ expectedLastBits (b n) (pOut (b n) N P σ_sq) (K_seq n) /
  expectedReward (b n) (pOut (b n) N P σ_sq) (K_seq n)) atTop (𝓝 0) := by
  have hR_top := tendsto_expectedReward_pOut_atTop_of_prefix_lowerBound hb_pos hc_pos (fun n k ↦
    (hb n k).1) hMK hM_top hp hpK
  have hR_nn := fun n ↦ expectedReward_nonneg (p_out := pOut (b n) N P σ_sq) (K := K_seq n) (fun k
    _ ↦ hb_pos.le.trans (hb n k).1) (fun k hk ↦ pOut_antitone _ _ _ _ (Nat.le_of_lt hk))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((tendsto_const_nhds (x :=
    b_max)).div_atTop hR_top) ?_ ?_
  · filter_upwards [hM_top.eventually_gt_atTop 0] with n hMn using div_nonneg
      (hb_pos.le.trans (expectedLastBits_pOut_bounds N P σ_sq
        (hMn.trans_le (hMK n)) fun k _ ↦ hb n k).1) (hR_nn n)
  · filter_upwards [hM_top.eventually_gt_atTop 0] with n hMn using div_le_div_of_nonneg_right
      (expectedLastBits_pOut_bounds N P σ_sq (hMn.trans_le (hMK n)) fun k _ ↦ hb n k).2 (hR_nn n)

/-! ### Fourth-Moment Weighted Concentration and Bounded-Bit Achievability of Ergodic Capacity -/
private theorem integrable_pow_centered_logb {P σ_sq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σ_sq) (p : ℕ) :
  Integrable (fun x : ℝ ↦ (Real.logb 2 (1 + roundSNR P σ_sq x) - ergodicCapacity P σ_sq) ^ p) exp1
  := by
  have : IsProbabilityMeasure exp1 := isProbabilityMeasure_expMeasure zero_lt_one
  let C := ergodicCapacity P σ_sq; have hC : 0 ≤ C := ergodicCapacity_nonneg hP hσ
  let A := P / (σ_sq * Real.log 2)
  have hA : 0 ≤ A := div_nonneg hP (mul_pos hσ (Real.log_pos (by norm_num))).le
  refine (((TauCeti.Probability.integrable_pow_expMeasure zero_lt_one p).const_mul ((2 : ℝ) ^ p * A
    ^ p)).add (integrable_const ((2 : ℝ) ^ p * C ^ p))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
  obtain ⟨h0, hle⟩ := logb_one_add_roundSNR_bounds hP hσ hx.le; rw [Real.norm_eq_abs, abs_pow]
  have habs : |Real.logb 2 (1 + roundSNR P σ_sq x) - C| ≤ A * x + C :=
    abs_le.mpr ⟨by linarith [mul_nonneg hA hx.le], by linarith⟩
  have h2 : A * x + C ≤ 2 * max (A * x) C := by
    linarith [le_max_left (A * x) C, le_max_right (A * x) C]
  have hpow := (pow_le_pow_left₀ (by positivity) h2 p).trans_eq (mul_pow 2 _ p)
  dsimp only [Pi.add_apply]; refine (pow_le_pow_left₀ (abs_nonneg _) habs p).trans ?_
  rcases max_choice (A * x) C with hmx | hmx
  · rw [hmx, mul_pow, ← mul_assoc] at hpow; linarith [(by positivity : 0 ≤ (2 : ℝ) ^ p * C ^ p)]
  · rw [hmx] at hpow; linarith [(by positivity : 0 ≤ (2 : ℝ) ^ p * A ^ p * x ^ p)]
private theorem sq_moment2_le_moment4 {Z : ℝ → ℝ} (hZ2 : Integrable (fun x ↦ (Z x) ^ 2) exp1) (hZ4
  : Integrable (fun x ↦ (Z x) ^ 4) exp1) : (∫ x, (Z x) ^ 2 ∂exp1) ^ 2 ≤ ∫ x, (Z x) ^ 4 ∂exp1 := by
  have : IsProbabilityMeasure exp1 := isProbabilityMeasure_expMeasure zero_lt_one
  let μ2 := ∫ x, (Z x) ^ 2 ∂exp1
  have hnn : 0 ≤ ∫ x, ((Z x) ^ 2 - μ2) ^ 2 ∂exp1 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [show (fun x ↦ ((Z x) ^ 2 - μ2) ^ 2) = fun x ↦ ((Z x) ^ 4 - (2 * μ2) * (Z x) ^ 2) + μ2 ^ 2 by
      ext x; ring,
    integral_add (f := fun x ↦ (Z x) ^ 4 - (2 * μ2) * (Z x) ^ 2) (g := fun _ ↦ μ2 ^ 2) (hZ4.sub
      (hZ2.const_mul _)) (integrable_const _),
    integral_sub hZ4 (hZ2.const_mul _), integral_const_mul, integral_const, probReal_univ,
    one_smul] at hnn
  dsimp only [μ2] at hnn; nlinarith
private def weightedGainSum (w : ℕ → ℝ) (Z : ℝ → ℝ) (m : ℕ) (g : Fin m → ℝ) : ℝ := ∑ l : Fin m, w l
  * Z (g l)
private theorem moments4_weighted_sum_pi {w : ℕ → ℝ} {W : ℝ} {Z : ℝ → ℝ} (hw : ∀ l, |w l| ≤ W)
  (hZ_meas : Measurable Z) (hZ : ∀ p ≤ 4, Integrable (fun x ↦ (Z x) ^ p) exp1) (hZ_mean : ∫ x, Z x
  ∂exp1 = 0) (m : ℕ) : (∀ p ≤ 4, Integrable (fun g ↦ (weightedGainSum w Z m g) ^ p) (gainPi m)) ∧ ∫
  g, weightedGainSum w Z m g ∂(gainPi m) = 0 ∧ ∫ g, (weightedGainSum w Z m g) ^ 2 ∂(gainPi m) ≤ (m
  : ℝ) * W ^ 2 * (∫ x, (Z x) ^ 2 ∂exp1) ∧ ∫ g, (weightedGainSum w Z m g) ^ 4 ∂(gainPi m) ≤ 3 * (m :
  ℝ) ^ 2 * W ^ 4 * (∫ x, (Z x) ^ 4 ∂exp1) := by
  have : IsProbabilityMeasure exp1 := isProbabilityMeasure_expMeasure zero_lt_one
  have hμ2_nn : 0 ≤ ∫ x, (Z x) ^ 2 ∂exp1 := integral_nonneg fun _ ↦ sq_nonneg _
  have hμ4_nn : 0 ≤ ∫ x, (Z x) ^ 4 ∂exp1 := integral_nonneg fun _ ↦ by positivity
  have hcs := sq_moment2_le_moment4 (hZ 2 (by decide)) (hZ 4 le_rfl)
  induction m with
  | zero => simp [weightedGainSum]
  | succ m ih =>
    obtain ⟨hS_int, hS1_val, hS2_le, hS4_le⟩ := ih; let B : ℝ → ℝ := fun x ↦ w m * Z x
    let e := (MeasurableEquiv.piFinSuccAbove (α := fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ expMeasure 1) (Fin.last m)).symm
    have hsplit : ∀ z : ℝ × (Fin m → ℝ),
        weightedGainSum w Z (m + 1) (e z) = B z.1 + weightedGainSum w Z m z.2 := fun z ↦ by
      change (∑ l : Fin (m + 1), w l * Z ((Fin.last m).insertNth (α := fun _ ↦ ℝ) z.1 z.2 l)) = w m
        * Z z.1 + ∑ j : Fin m, w j * Z (z.2 j)
      rw [Fin.sum_univ_castSucc, Fin.insertNth_apply_same, Fin.val_last, add_comm]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Fin.val_castSucc, ← congrFun Fin.succAbove_last j, Fin.insertNth_apply_succAbove]
    have hB_int : ∀ j ≤ 4, Integrable (fun x ↦ (B x) ^ j) exp1 := fun j hj ↦ by
      simp_rw [B, mul_pow]; exact (hZ j hj).const_mul _
    have hB_pow : ∀ j, ∫ x, (B x) ^ j ∂exp1 = (w m) ^ j * ∫ x, (Z x) ^ j ∂exp1 := fun j ↦ by
      simp_rw [B, mul_pow, integral_const_mul]
    have hB_mean : ∫ x, B x ∂exp1 = 0 := by dsimp [B]; rw [integral_const_mul, hZ_mean, mul_zero]
    have hbinom : ∀ p ≤ 4, Integrable (fun g ↦ (weightedGainSum w Z (m + 1) g) ^ p) (gainPi (m +
      1)) ∧ ∫ g, (weightedGainSum w Z (m + 1) g) ^ p ∂(gainPi (m + 1)) = ∑ j ∈ Finset.range (p +
      1), (∫ x, (B x) ^ j ∂exp1) * (∫ y, (weightedGainSum w Z m y) ^ (p - j) ∂(gainPi m)) *
      (p.choose j : ℝ) := by
      intro p hp
      let term : ℕ → (ℝ × (Fin m → ℝ)) → ℝ := fun j z ↦
        ((B z.1) ^ j * (weightedGainSum w Z m z.2) ^ (p - j)) * (p.choose j : ℝ)
      have ht_int : ∀ j ∈ Finset.range (p + 1), Integrable (term j) (exp1.prod (gainPi m)) := fun j
        hj ↦ ((hB_int j (by have := Finset.mem_range.mp hj; omega)).mul_prod
          (hS_int (p - j) (by omega))).mul_const _
      have hexp : ((fun g ↦ (weightedGainSum w Z (m + 1) g) ^ p) ∘ e) = fun z ↦ ∑ j ∈ Finset.range
        (p + 1), term j z := by ext z; simp only [Function.comp_apply, hsplit z, add_pow, term]
      have hmeas : AEStronglyMeasurable (fun g ↦ (weightedGainSum w Z (m + 1) g) ^ p) (gainPi (m +
        1)) := (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul (hZ_meas.comp
        (measurable_pi_apply l))).pow_const p
          |>.aestronglyMeasurable
      refine ⟨(hmp.integrable_comp hmeas).mp (hexp ▸ integrable_finsetSum (Finset.range (p + 1))
        ht_int), ?_⟩
      dsimp only [gainPi, exp1]; rw [← hmp.integral_comp',
        show (fun z ↦ (weightedGainSum w Z (m + 1) (e z)) ^ p) = _ from hexp,
        integral_finsetSum (Finset.range (p + 1)) ht_int]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      dsimp only [term]; rw [integral_mul_const, integral_prod _
        ((hB_int j (by have := Finset.mem_range.mp hj; omega)).mul_prod
          (hS_int (p - j) (by omega)))]
      simp_rw [integral_const_mul]; rw [integral_mul_const]
    have hwm_sq : (w m) ^ 2 ≤ W ^ 2 := (sq_abs (w m)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg
      _) (hw m) 2)
    have hwm_4 : (w m) ^ 4 ≤ W ^ 4 := (Even.pow_abs (by decide : Even 4) (w m)).symm.le.trans
      (pow_le_pow_left₀ (abs_nonneg _) (hw m) 4)
    refine ⟨fun p hp ↦ (hbinom p hp).1,
      by simpa [Finset.sum_range_succ, hB_mean, hS1_val] using (hbinom 1 (by decide)).2, ?_, ?_⟩
    · have hv2 : ∫ g, (weightedGainSum w Z (m + 1) g) ^ 2 ∂(gainPi (m + 1)) = ∫ y, (weightedGainSum
        w Z m y) ^ 2 ∂(gainPi m) + (w m) ^ 2 * ∫ x, (Z x) ^ 2 ∂exp1 := by
        simpa [Finset.sum_range_succ, hB_mean, hB_pow 2] using (hbinom 2 (by decide)).2
      rw [hv2, Nat.cast_succ]; nlinarith [mul_le_mul_of_nonneg_right hwm_sq hμ2_nn]
    · have hc42 : (Nat.choose 4 2 : ℝ) = 6 := by exact_mod_cast (by decide : Nat.choose 4 2 = 6)
      have hv4 : ∫ g, (weightedGainSum w Z (m + 1) g) ^ 4 ∂(gainPi (m + 1)) = ∫ y, (weightedGainSum
        w Z m y) ^ 4 ∂(gainPi m) + (w m) ^ 2 * (∫ x, (Z x) ^ 2 ∂exp1) * (∫ y, (weightedGainSum w Z
        m y) ^ 2 ∂(gainPi m)) * 6 + (w m) ^ 4 * ∫ x, (Z x) ^ 4 ∂exp1 := by
        simpa [Finset.sum_range_succ, hB_mean, hS1_val, hB_pow 2, hB_pow 4, hc42] using (hbinom 4
          le_rfl).2
      rw [hv4, Nat.cast_succ]
      have hS2_nn : 0 ≤ ∫ g, (weightedGainSum w Z m g) ^ 2 ∂(gainPi m) := integral_nonneg fun _ ↦
        sq_nonneg _
      have hprod := mul_le_mul (mul_le_mul_of_nonneg_right hwm_sq hμ2_nn) hS2_le hS2_nn (mul_nonneg
        (sq_nonneg W) hμ2_nn)
      have hcs_m := mul_le_mul_of_nonneg_left hcs (mul_nonneg (Nat.cast_nonneg m) (by positivity :
        0 ≤ W ^ 4))
      nlinarith [mul_le_mul_of_nonneg_right hwm_4 hμ4_nn, Nat.cast_nonneg (α := ℝ) m, mul_nonneg
        (by positivity : 0 ≤ W ^ 4) hμ4_nn]
private theorem measureReal_weighted_sum_ge_le {N : ℕ → ℝ} {N_max P σ_sq δ : ℝ} {m : ℕ} (hN : ∀ l,
  |N l| ≤ N_max) (hP : 0 < P) (hσ : 0 < σ_sq) (hδ : 0 < δ) {E : Set (Fin m → ℝ)} (hE_meas :
  MeasurableSet E) (hE_sub : ∀ g ∈ E, δ ≤
      |∑ l : Fin m, N l * (Real.logb 2 (1 + roundSNR P σ_sq (g l)) - ergodicCapacity P σ_sq)|) :
    (gainPi m).real E ≤ (3 * N_max ^ 4 * (∫ x, (Real.logb 2 (1 + roundSNR P σ_sq x) -
      ergodicCapacity P σ_sq) ^ 4 ∂exp1) + 1) * (m : ℝ) ^ 2 / δ ^ 4 := by
  have : IsProbabilityMeasure exp1 := isProbabilityMeasure_expMeasure zero_lt_one
  let Z : ℝ → ℝ := fun x ↦ Real.logb 2 (1 + roundSNR P σ_sq x) - ergodicCapacity P σ_sq
  have hZ_mean : ∫ x, Z x ∂exp1 = 0 := by
    dsimp only [Z]; rw [integral_sub (integrable_logb_one_add_roundSNR hP.le hσ) (integrable_const
      _), integral_const, probReal_univ, one_smul, ← ergodicCapacity_def, sub_self]
  obtain ⟨hS_int, _, _, hS4_le⟩ := moments4_weighted_sum_pi hN (by fun_prop) (fun p _ ↦
    integrable_pow_centered_logb hP.le hσ p) hZ_mean m
  have hpw : ∀ g : Fin m → ℝ,
      δ ^ 4 * E.indicator (fun _ ↦ (1 : ℝ)) g ≤ (weightedGainSum N Z m g) ^ 4 := fun g ↦ by
    by_cases hg : g ∈ E
    · rw [Set.indicator_of_mem hg, mul_one]
      exact (pow_le_pow_left₀ hδ.le (hE_sub g hg) 4).trans_eq (Even.pow_abs (by decide : Even 4) _)
    · rw [Set.indicator_of_notMem hg, mul_zero]; positivity
  have hint_le := integral_mono (((integrable_const (1 : ℝ)).indicator hE_meas).const_mul (δ ^ 4))
    (hS_int 4 le_rfl) hpw
  rw [integral_const_mul, integral_indicator hE_meas, setIntegral_const, smul_eq_mul,
    mul_one] at hint_le
  rw [le_div_iff₀' (pow_pos hδ 4)]
  exact hint_le.trans (hS4_le.trans (by nlinarith [sq_nonneg (m : ℝ)]))
private theorem pOut_le_of_accumBits_le {b N : ℕ → ℝ} {N_min N_max P σ_sq ε : ℝ} {K : ℕ} (hK : 1 ≤
  K) (hN_pos : 0 < N_min) (hN : ∀ l, N_min ≤ N l ∧ N l ≤ N_max) (hP : 0 < P) (hσ : 0 < σ_sq) (hε :
  0 < ε) (hacc : accumBits b K ≤ (∑ l ∈ Finset.range K, N l) * (ergodicCapacity P σ_sq - ε)) : pOut
  b N (fun _ ↦ P) σ_sq K ≤ (3 * N_max ^ 4 * (∫ x, (Real.logb 2 (1 + roundSNR P σ_sq x) -
  ergodicCapacity P σ_sq) ^ 4 ∂exp1) + 1) / ((N_min * ε) ^ 4 * (K : ℝ) ^ 2) := by
  have hN_abs : ∀ l, |N l| ≤ N_max := fun l ↦ (abs_of_nonneg (hN_pos.le.trans (hN l).1)).trans_le
    (hN l).2
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast hK
  let δ := (K : ℝ) * (N_min * ε); have hδ_pos : 0 < δ := mul_pos hK_pos (mul_pos hN_pos hε)
  rw [pOut_def]; refine (measureReal_weighted_sum_ge_le hN_abs hP hσ hδ_pos
    (measurableSet_outageEvent _ _ _ _ K) ?_).trans_eq ?_
  · intro g hg; have hm := ((mem_outageEvent_iff_Icc _ _ _ _ K g).mp hg).2 K le_rfl hK
    have hinfo : (∑ l : Fin K, if (l : ℕ) < K then roundMutualInfo (N l) (roundSNR P σ_sq (g l))
      else 0) = (∑ l : Fin K, N l * (Real.logb 2 (1 + roundSNR P σ_sq (g l)) - ergodicCapacity P
      σ_sq)) + (∑ l ∈ Finset.range K, N l) * ergodicCapacity P σ_sq := by
      rw [← Fin.sum_univ_eq_sum_range N K, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [ite_eq_left l.isLt, roundMutualInfo_def]; ring
    have hlt := (hinfo ▸ hm).trans_le hacc
    have hsumN := accumBits_def N K ▸ mul_le_accumBits_of_lowerBound (fun l ↦ (hN l).1) K
    exact (by dsimp only [δ]; linarith [mul_le_mul_of_nonneg_right hsumN hε.le] : δ ≤ -(∑ l : Fin
      K, N l * (Real.logb 2 (1 + roundSNR P σ_sq (g l)) - ergodicCapacity P σ_sq))).trans
      (neg_le_abs _)
  · have hNε_ne : N_min * ε ≠ 0 := (mul_pos hN_pos hε).ne'
    dsimp only [δ]; field_simp [hNε_ne, hK_pos.ne']
private theorem measureReal_biUnion_finset_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (A : ι → Set α) : μ.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ.real (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le (A a) _).trans (add_le_add_right ih _)
private theorem sum_inv_succ_sq_le_two (k : ℕ) :
    ∑ m ∈ Finset.range k, (1 / ((m : ℝ) + 1) ^ 2) ≤ 2 := by
  rcases k with _ | j
  · simp
  · suffices h : ∑ m ∈ Finset.range (j + 1), (1 / ((m : ℝ) + 1) ^ 2) ≤ 2 - 1 / ((j : ℝ) + 1) from
      h.trans (sub_le_self 2 (by positivity))
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]; have hj1 : 0 < (j : ℝ) + 1 := by positivity
      have hj2 : 0 < (j : ℝ) + 1 + 1 := by positivity
      have hstep : 1 / ((j : ℝ) + 1 + 1) ^ 2 ≤ 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 1 + 1) := by
        rw [div_sub_div _ _ hj1.ne' hj2.ne', div_le_div_iff₀ (sq_pos_of_pos hj2) (mul_pos hj1 hj2)]
        nlinarith
      linarith
/-- Variable-blocklength, bounded-bit achievability of `ergodicCapacity` via VL-XP-HARQ. -/
theorem exists_vl_xp_harq_tendsto_ergodicCapacity {N : ℕ → ℝ} {N_min N_max P σ_sq : ℝ} (hN_pos : 0
  < N_min) (hN : ∀ k, N_min ≤ N k ∧ N k ≤ N_max) (hP : 0 < P) (hσ : 0 < σ_sq) : ∃ (b_seq : ℕ → ℕ →
  ℝ) (M_seq K_seq : ℕ → ℕ) (b_min b_max : ℝ), 0 < b_min ∧ (∀ n k, b_min ≤ b_seq n k ∧ b_seq n k ≤
  b_max) ∧ (∀ n, M_seq n ≤ K_seq n) ∧ Tendsto M_seq atTop atTop ∧ Tendsto K_seq atTop atTop ∧ (∀ n,
  ∀ k < M_seq n, (1 / 2 : ℝ) ≤ pOut (b_seq n) N (fun _ ↦ P) σ_sq k) ∧ Tendsto (fun n ↦ accumBits
  (b_seq n) (K_seq n)) atTop atTop ∧ Tendsto (fun n ↦ pOut (b_seq n) N (fun _ ↦ P) σ_sq (K_seq n))
  atTop (𝓝 0) ∧ Tendsto (fun n ↦ expectedLastSymbols N (pOut (b_seq n) N (fun _ ↦ P) σ_sq) (K_seq
  n) / expectedTime N (pOut (b_seq n) N (fun _ ↦ P) σ_sq) (K_seq n)) atTop (𝓝 0) ∧ Tendsto (fun n ↦
  expectedLastBits (b_seq n) (pOut (b_seq n) N (fun _ ↦ P) σ_sq) (K_seq n) / expectedReward (b_seq
  n) (pOut (b_seq n) N (fun _ ↦ P) σ_sq) (K_seq n)) atTop (𝓝 0) ∧ Tendsto (fun n ↦
  spectralEfficiency (b_seq n) N (pOut (b_seq n) N (fun _ ↦ P) σ_sq) (K_seq n)) atTop (𝓝
  (ergodicCapacity P σ_sq)) := by
  have : IsProbabilityMeasure exp1 := isProbabilityMeasure_expMeasure zero_lt_one
  let P0 : ℕ → ℝ := fun _ ↦ P; have hN_nn : ∀ k, 0 ≤ N k := fun k ↦ hN_pos.le.trans (hN k).1
  have hN_max_pos : 0 < N_max := hN_pos.trans_le ((hN 0).1.trans (hN 0).2)
  have hN_abs : ∀ k, |N k| ≤ N_max := fun k ↦ (abs_of_nonneg (hN_nn k)).trans_le (hN k).2
  let C := ergodicCapacity P σ_sq; have hC_pos : 0 < C := ergodicCapacity_pos hP hσ
  let Z : ℝ → ℝ := fun x ↦ Real.logb 2 (1 + roundSNR P σ_sq x) - C
  let K4 := 3 * N_max ^ 4 * (∫ x, (Z x) ^ 4 ∂exp1) + 1
  have hK4_ge1 : 1 ≤ K4 := by
    have : 0 ≤ ∫ x, (Z x) ^ 4 ∂exp1 := integral_nonneg fun _ ↦ by positivity
    dsimp only [K4]; nlinarith [pow_pos hN_max_pos 4]
  have hK4_pos : 0 < K4 := zero_lt_one.trans_le hK4_ge1
  let B := (4 * K4 + 1) / N_min; have hB_pos : 0 < B := div_pos (by linarith) hN_pos
  let M_seq : ℕ → ℕ := fun n ↦ n + 1; let ε : ℕ → ℝ := fun n ↦ C / (4 * ((n : ℝ) + 1))
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ div_pos hC_pos (by positivity)
  have hε_le : ∀ n, ε n ≤ C / 4 := fun n ↦ by
    dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  let b_min := N_min * (C / 2); let b_max := N_max * (C + B)
  have hb_min_pos : 0 < b_min := mul_pos hN_pos (half_pos hC_pos)
  have hb_max_pos : 0 < b_max := mul_pos hN_max_pos (add_pos hC_pos hB_pos)
  let b_seq : ℕ → ℕ → ℝ := fun n k ↦ if k < M_seq n then N k * (C + B) else N k * (C - 2 * ε n)
  let K_seq : ℕ → ℕ := fun n ↦ Nat.ceil (max (M_seq n : ℝ) (max
    ((M_seq n : ℝ) * N_max * (B + C) / (N_min * ε n))
    (((n : ℝ) + 1) * (K4 * (b_max + 1)) / (N_min * ε n) ^ 4)))
  have hb_bounds : ∀ n k, b_min ≤ b_seq n k ∧ b_seq n k ≤ b_max := fun n k ↦ by
    dsimp only [b_seq, b_min, b_max]; split_ifs
    · exact ⟨mul_le_mul (hN k).1 (by linarith) (half_pos hC_pos).le (hN_nn k),
        mul_le_mul_of_nonneg_right (hN k).2 (add_pos hC_pos hB_pos).le⟩
    · exact ⟨mul_le_mul (hN k).1 (by linarith [hε_le n]) (half_pos hC_pos).le (hN_nn k), mul_le_mul
        (hN k).2 (by linarith [hε_pos n]) (by linarith [hε_le n]) hN_max_pos.le⟩
  have hMK (n : ℕ) : M_seq n ≤ K_seq n := Nat.cast_le.mp ((le_max_left _ _).trans (Nat.le_ceil _))
  have hM_top : Tendsto M_seq atTop atTop := tendsto_atTop_mono Nat.le_succ tendsto_id
  have hK_top : Tendsto K_seq atTop atTop := tendsto_atTop_mono hMK hM_top
  have hp_prefix : ∀ n, ∀ k < M_seq n, (1 / 2 : ℝ) ≤ pOut (b_seq n) N P0 σ_sq k := by
    intro n k hkM; rcases eq_zero_or_pos k with rfl | hk_pos
    · rw [pOut_zero]; norm_num
    · let μk := gainPi k; let E := outageEvent (b_seq n) N P0 σ_sq k
      suffices hEc : μk.real Eᶜ ≤ 1 / 2 by
        have hc := measureReal_compl (μ := μk) (s := E) (measurableSet_outageEvent _ _ _ _ k)
        rw [probReal_univ] at hc; rw [pOut_def]; change (1 / 2 : ℝ) ≤ μk.real E; linarith
      let Gpos : Set (Fin k → ℝ) := {g | ∀ l : Fin k, 0 ≤ g l}
      let Fm : ∀ m : Fin k, Set (Fin ((m : ℕ) + 1) → ℝ) := fun m ↦
        {h | (((m : ℕ) + 1 : ℕ) : ℝ) * (N_min * B) ≤ ∑ l : Fin ((m : ℕ) + 1), N l * Z (h l)}
      let Bm : Fin k → Set (Fin k → ℝ) := fun m ↦
        prefixGainProj ((m : ℕ) + 1) (Nat.succ_le_of_lt m.isLt) ⁻¹' Fm m
      have hsub : Eᶜ ⊆ Gposᶜ ∪ ⋃ m ∈ (Finset.univ : Finset (Fin k)), Bm m := by
        intro g hg; by_cases hg_pos : ∀ l : Fin k, 0 ≤ g l
        · rw [mem_compl_iff, mem_outageEvent_iff, not_and_or] at hg
          obtain ⟨m, hm⟩ : ∃ m : Fin k, accumBits (b_seq n) ((m : ℕ) + 1) ≤ ∑ l : Fin k, if (l : ℕ)
            ≤ (m : ℕ) then roundMutualInfo (N l) (roundSNR P σ_sq (g l)) else 0 := by
            simpa only [not_forall, not_lt] using hg.resolve_left (not_not.mpr hg_pos)
          refine Or.inr (Set.mem_biUnion (Finset.mem_univ m) ?_)
          let m1 := (m : ℕ) + 1; have hm1_le : m1 ≤ k := Nat.succ_le_of_lt m.isLt
          have hacc_eq : accumBits (b_seq n) m1 = (∑ l : Fin m1, N l) * (C + B) := by
            rw [accumBits_def, Fin.sum_univ_eq_sum_range N m1, Finset.sum_mul]
            exact Finset.sum_congr rfl fun l hl ↦ ite_eq_left (((Finset.mem_range.mp hl).trans_le
              hm1_le).trans hkM)
          have hinfo_eq : (∑ l : Fin k, if (l : ℕ) ≤ (m : ℕ) then roundMutualInfo (N l) (roundSNR P
            σ_sq (g l)) else 0) = (∑ l : Fin m1, N l * Z (prefixGainProj m1 hm1_le g l)) + (∑ l :
            Fin m1, N l) * C := by
            simp_rw [← Nat.lt_succ_iff (n := (m : ℕ))]
            rw [sum_fin_ite_lt_prefix hm1_le g (fun l x ↦ roundMutualInfo (N l) (roundSNR P σ_sq
              x)), Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [roundMutualInfo_def]; dsimp [Z]; ring
          have hsum_N : (m1 : ℝ) * N_min ≤ ∑ l : Fin m1, N l := by
            rw [Fin.sum_univ_eq_sum_range N m1, ← accumBits_def]
            exact mul_le_accumBits_of_lowerBound (fun l ↦ (hN l).1) m1
          have hNB_le := mul_le_mul_of_nonneg_right hsum_N hB_pos.le
          change (m1 : ℝ) * (N_min * B) ≤ ∑ l : Fin m1, N l * Z (prefixGainProj m1 hm1_le g l)
          dsimp only [m1] at hacc_eq hinfo_eq hNB_le ⊢; linarith
        · exact Or.inl hg_pos
      have hG_zero : μk.real Gposᶜ = 0 := by
        rw [measureReal_def]; convert ENNReal.toReal_zero; exact ae_iff.mp (eventually_all.mpr fun
          l ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k ↦ expMeasure 1) (i := l))
            |>.eventually ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le))
      have hBm_le : ∀ m : Fin k, μk.real (Bm m) ≤ (K4 / (N_min * B) ^ 4) * (1 / ((m : ℝ) + 1) ^ 2)
        := fun m ↦ by
        let m1 := (m : ℕ) + 1
        have hm1_pos : 0 < (m1 : ℝ) := by exact_mod_cast Nat.succ_pos (m : ℕ)
        have hδ_pos : 0 < (m1 : ℝ) * (N_min * B) := mul_pos hm1_pos (mul_pos hN_pos hB_pos)
        have hFm_meas : MeasurableSet (Fm m) := measurableSet_le measurable_const
          (Finset.measurable_sum Finset.univ fun l _ ↦ by dsimp only [Z]; fun_prop)
        have hmp := measurePreserving_prefixGainProj m1 (Nat.succ_le_of_lt m.isLt)
        have hpre : μk.real (Bm m) = (gainPi m1).real (Fm m) := by
          dsimp only [Bm, μk, gainPi, exp1]
          rw [← hmp.map_eq, map_measureReal_apply hmp.measurable hFm_meas]
        rw [hpre]; refine (measureReal_weighted_sum_ge_le hN_abs hP hσ hδ_pos hFm_meas (fun h hh ↦
          hh.trans (le_abs_self _))).trans_eq ?_
        have hm1_cast : (m1 : ℝ) = (m : ℝ) + 1 := by dsimp [m1]; push_cast; ring
        dsimp only [K4, Z, C, m1] at hm1_cast ⊢; rw [hm1_cast]
        field_simp [(mul_pos hN_pos hB_pos).ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
      have hunion : μk.real Eᶜ ≤ ∑ m : Fin k, μk.real (Bm m) := by
        refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
        rw [hG_zero, zero_add]; exact measureReal_biUnion_finset_le μk _ _
      have hsum_Bm : ∑ m : Fin k, μk.real (Bm m) ≤ (K4 / (N_min * B) ^ 4) * 2 := by
        refine (Finset.sum_le_sum fun m _ ↦ hBm_le m).trans ?_
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2) k]
        exact mul_le_mul_of_nonneg_left (sum_inv_succ_sq_le_two k) (by positivity)
      have hNB_eq : N_min * B = 4 * K4 + 1 := by dsimp only [B]; field_simp [hN_pos.ne']
      have hNB_pow : 4 * K4 ≤ (N_min * B) ^ 4 := by
        linarith [pow_le_pow_right₀ (by linarith : 1 ≤ N_min * B) (by decide : 1 ≤ 4), pow_one
          (N_min * B)]
      refine hunion.trans (hsum_Bm.trans ?_)
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos (mul_pos hN_pos hB_pos) 4) (by norm_num)]
      linarith
  have hp_term : ∀ n, pOut (b_seq n) N P0 σ_sq (K_seq n) ≤ 1 / ((n : ℝ) + 1) ∧ pOut (b_seq n) N P0
    σ_sq (K_seq n) * accumBits (b_seq n) (K_seq n) ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    let K := K_seq n; have hK_ge1 : 1 ≤ K := (Nat.succ_pos n).trans_le (hMK n)
    have hK_pos_r : 0 < (K : ℝ) := by exact_mod_cast hK_ge1
    have hK_le_sq : (K : ℝ) ≤ K ^ 2 := by nlinarith [(by exact_mod_cast hK_ge1 : (1 : ℝ) ≤ K)]
    have hK_drift : (M_seq n : ℝ) * N_max * (B + C) / (N_min * ε n) ≤ (K : ℝ) := ((le_max_left _
      _).trans (le_max_right _ _)).trans (Nat.le_ceil _)
    have hK_tail : ((n : ℝ) + 1) * (K4 * (b_max + 1)) / (N_min * ε n) ^ 4 ≤ (K : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_ceil _)
    have hacc_le : accumBits (b_seq n) K ≤ (∑ l ∈ Finset.range K, N l) * (C - ε n) := by
      have hsplit : accumBits (b_seq n) K = (∑ l ∈ Finset.range K, N l) * (C - 2 * ε n) + ∑ l ∈
        Finset.range (M_seq n), N l * (B + 2 * ε n) := by
        have hrew : accumBits (b_seq n) K = ∑ l ∈ Finset.range K, (N l * (C - 2 * ε n) + if l <
          M_seq n then N l * (B + 2 * ε n) else 0) := by
          rw [accumBits_def]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          dsimp only [b_seq]; split_ifs <;> ring
        rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter]; congr 1
        exact Finset.sum_congr
          (by ext l; simp only [Finset.mem_filter, Finset.mem_range]; have := hMK n; omega)
          fun _ _ ↦ rfl
      have hBC : 0 ≤ B + 2 * ε n ∧ B + 2 * ε n ≤ B + C :=
        ⟨by linarith [hε_pos n], by linarith [hε_le n]⟩
      have hextra : ∑ l ∈ Finset.range (M_seq n), N l * (B + 2 * ε n) ≤ (M_seq n : ℝ) * N_max * (B
        + C) := (Finset.sum_le_sum fun l _ ↦ mul_le_mul (hN l).2 hBC.2 hBC.1
        hN_max_pos.le).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
      have hsumN := accumBits_def N K ▸ mul_le_accumBits_of_lowerBound (fun l ↦ (hN l).1) K
      linarith [(div_le_iff₀ (mul_pos hN_pos (hε_pos n))).mp hK_drift, mul_le_mul_of_nonneg_right
        hsumN (hε_pos n).le]
    have hpK_raw := pOut_le_of_accumBits_le hK_ge1 hN_pos hN hP hσ (hε_pos n) hacc_le
    have htail_mul := (div_le_iff₀ (pow_pos (mul_pos hN_pos (hε_pos n)) 4)).mp hK_tail
    have hden_pos : 0 < (N_min * ε n) ^ 4 * (K : ℝ) := mul_pos (pow_pos (mul_pos hN_pos (hε_pos n))
      4) hK_pos_r
    refine ⟨(hpK_raw.trans (div_le_div_of_nonneg_left hK4_pos.le hden_pos
      (mul_le_mul_of_nonneg_left hK_le_sq (by positivity)))).trans ?_, ?_⟩
    · rw [div_le_div_iff₀ hden_pos (by positivity)]
      nlinarith [hb_max_pos.le, hK4_pos.le, (by positivity : 0 ≤ (n : ℝ) + 1)]
    · have hacc_bmax : accumBits (b_seq n) K ≤ (K : ℝ) * b_max := by
        rw [accumBits_def]; simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun l (_
          : l ∈ Finset.range K) ↦ (hb_bounds n l).2
      have hprod := mul_le_mul hpK_raw hacc_bmax (accumBits_nonneg fun l _ ↦ hb_min_pos.le.trans
        (hb_bounds n l).1) (by positivity)
      have hNε_ne : (N_min * ε n) ^ 4 ≠ 0 := (pow_pos (mul_pos hN_pos (hε_pos n)) 4).ne'
      refine (hprod.trans_eq (show (K4 / ((N_min * ε n) ^ 4 * (K : ℝ) ^ 2)) * ((K : ℝ) * b_max) =
        (K4 * b_max) / ((N_min * ε n) ^ 4 * (K : ℝ)) by field_simp [hNε_ne, hK_pos_r.ne'])).trans
        ?_
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      nlinarith [hK4_pos.le, (by positivity : 0 ≤ (n : ℝ) + 1)]
  have hinv_zero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hpK_zero : Tendsto (fun n ↦ pOut (b_seq n) N P0 σ_sq (K_seq n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_zero (fun _ ↦ pOut_nonneg _ _
    _ _ _) (fun n ↦ (hp_term n).1)
  have hacc_top : Tendsto (fun n ↦ accumBits (b_seq n) (K_seq n)) atTop atTop := tendsto_atTop_mono
    (fun n ↦ mul_le_accumBits_of_lowerBound (fun k ↦ (hb_bounds n k).1) _)
    ((tendsto_natCast_atTop_atTop.comp hK_top).atTop_mul_const hb_min_pos)
  have hT_top := tendsto_expectedTime_pOut_atTop_of_prefix_lowerBound hN_pos (by norm_num : (0 : ℝ)
    < 1 / 2) (fun k ↦ (hN k).1) hMK hM_top hp_prefix
  have hrem_zero : Tendsto (fun n ↦ pOut (b_seq n) N P0 σ_sq (K_seq n) * accumBits (b_seq n) (K_seq
    n) / expectedTime N (pOut (b_seq n) N P0 σ_sq) (K_seq n)) atTop (𝓝 0) := by
    have hnum_zero := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_zero (fun n
      ↦ mul_nonneg (pOut_nonneg _ _ _ _ _) (accumBits_nonneg fun l _ ↦ hb_min_pos.le.trans
      (hb_bounds n l).1)) (fun n ↦ (hp_term n).2)
    simpa [div_eq_mul_inv] using hnum_zero.mul ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      hT_top)
  exact ⟨b_seq, M_seq, K_seq, b_min, b_max, hb_min_pos, hb_bounds, hMK, hM_top, hK_top, hp_prefix,
    hacc_top, hpK_zero, tendsto_lastSymbols_div_expectedTime_pOut_zero hN_pos (by norm_num) hN hMK
    hM_top hp_prefix, tendsto_lastBits_div_expectedReward_pOut_zero hb_min_pos (by norm_num)
    hb_bounds hMK hM_top hp_prefix hpK_zero, tendsto_spectralEfficiency_pOut_ergodicCapacity (N :=
    fun _ ↦ N) hP.le hσ (fun n ↦ (Nat.succ_pos n).trans_le (hMK n)) (fun _ l _ ↦ ⟨hN_nn l, (hN
    l).2⟩) (fun n l _ ↦ hb_min_pos.le.trans (hb_bounds n l).1) hT_top hrem_zero⟩

/-! ### Section III.A Source Discrepancy Counterexamples and Product-Measure Lower Bound -/
private theorem measureReal_Ico_exp_one {t : ℝ} (ht : 0 ≤ t) : exp1.real (Set.Ico 0 t) = 1 -
  Real.exp (-t) := by
  have : IsProbabilityMeasure exp1 := isProbabilityMeasure_expMeasure zero_lt_one
  have : NullSingletonClass exp1 := TauCeti.Probability.nullSingletonClass_expMeasure 1
  have hae_ne : ∀ᵐ x ∂expMeasure 1, x ≠ t := by
    rw [ae_iff, show {x : ℝ | ¬x ≠ t} = {t} by ext x; simp]; exact measure_singleton t
  have hae : (Set.Ico 0 t : Set ℝ) =ᵐ[expMeasure 1] Set.Iic t := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1, hae_ne] with x hx0 hxt
    exact ⟨fun (h : x ∈ Set.Ico 0 t) ↦ h.2.le,
      fun (h : x ∈ Set.Iic t) ↦ ⟨hx0.le, lt_of_le_of_ne h hxt⟩⟩
  rw [measureReal_def, measure_congr hae, ← measureReal_def, ← cdf_eq_real, cdf_expMeasure_eq
    zero_lt_one t, ite_eq_left ht, one_mul]
/-- One-step product-measure lower bound on `pOut` under equal transmit power. -/
theorem pOut_succ_ge_mul {b N : ℕ → ℝ} {P σ_sq b_min N_max : ℝ} {k : ℕ} (hP : 0 < P) (hσ : 0 <
  σ_sq) (hb_min : 0 ≤ b_min) (hbk : b_min ≤ b k) (hNk_pos : 0 < N k) (hNk_le : N k ≤ N_max) : pOut
  b N (fun _ ↦ P) σ_sq k * (1 - Real.exp (-((2 : ℝ) ^ (b_min / N_max) - 1) * σ_sq / P)) ≤ pOut b N
  (fun _ ↦ P) σ_sq (k + 1) := by
  have : IsProbabilityMeasure exp1 := isProbabilityMeasure_expMeasure zero_lt_one
  let P0 : ℕ → ℝ := fun _ ↦ P; have hN_max : 0 < N_max := hNk_pos.trans_le hNk_le
  let t : ℝ := ((2 : ℝ) ^ (b_min / N_max) - 1) * σ_sq / P
  have ht_nn : 0 ≤ t := div_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by norm_num)
    (div_nonneg hb_min hN_max.le))) hσ.le) hP.le
  let e := (MeasurableEquiv.piFinSuccAbove (α := fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ expMeasure 1) (Fin.last
    k)).symm
  have hsub : Set.Ico 0 t ×ˢ outageEvent b N P0 σ_sq k ⊆ e ⁻¹' outageEvent b N P0 σ_sq (k + 1) :=
    by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [Set.mem_Ico] at hx; rw [mem_outageEvent_iff] at hy; rw [mem_preimage, mem_outageEvent_iff]
    have hx_mi : roundMutualInfo (N k) (roundSNR P σ_sq x) < b k := by
      have htP : t * P = ((2 : ℝ) ^ (b_min / N_max) - 1) * σ_sq := by
        dsimp [t]; field_simp [hP.ne']
      have hlt_t : roundSNR P σ_sq x < (2 : ℝ) ^ (b_min / N_max) - 1 := by
        rw [roundSNR_def, div_lt_iff₀ hσ]; linarith [mul_lt_mul_of_pos_right hx.2 hP]
      have hsnr := hlt_t.trans_le (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_div₀ (hb_min.trans hbk) hbk hNk_pos hNk_le)) 1)
      have hlog : Real.logb 2 (1 + roundSNR P σ_sq x) < b k / N k := (Real.logb_lt_logb (by
        norm_num) (by linarith [roundSNR_nonneg hP.le hσ.le hx.1]) (by linarith)).trans_eq
        (Real.logb_rpow (by norm_num) (by norm_num))
      rw [roundMutualInfo_def]
      exact (mul_lt_mul_of_pos_left hlog hNk_pos).trans_eq (mul_div_cancel₀ _ hNk_pos.ne')
    refine ⟨fun l ↦ ?_, fun m ↦ ?_⟩
    · change 0 ≤ (Fin.last k).insertNth (α := fun _ ↦ ℝ) x y l
      refine Fin.lastCases (by rw [Fin.insertNth_apply_same]; exact hx.1) (fun j ↦ ?_) l
      rw [← congrFun Fin.succAbove_last j, Fin.insertNth_apply_succAbove]; exact hy.1 j
    · change (∑ l : Fin (k + 1), if (l : ℕ) ≤ (m : ℕ) then roundMutualInfo (N l) (roundSNR P σ_sq
        ((Fin.last k).insertNth (α := fun _ ↦ ℝ) x y l)) else 0) < accumBits b ((m : ℕ) + 1)
      rw [Fin.sum_univ_castSucc, Fin.insertNth_apply_same, Fin.val_last]
      have hcast (j : Fin k) : (if (Fin.castSucc j : ℕ) ≤ (m : ℕ) then roundMutualInfo (N
        (Fin.castSucc j)) (roundSNR P σ_sq ((Fin.last k).insertNth (α := fun _ ↦ ℝ) x y
        (Fin.castSucc j))) else 0) = if (j : ℕ) ≤ (m : ℕ) then roundMutualInfo (N j) (roundSNR P
        σ_sq (y j)) else 0 := by
        rw [Fin.val_castSucc, ← congrFun Fin.succAbove_last j, Fin.insertNth_apply_succAbove]
      simp_rw [hcast]; refine Fin.lastCases ?_ (fun m' ↦ ?_) m
      · simp only [Fin.val_last, le_rfl, ↓reduceIte, accumBits_succ]
        rcases k with _ | k'
        · simp [hx_mi]
        · have hprev : (∑ j : Fin (k' + 1), if (j : ℕ) ≤ k' then roundMutualInfo (N j) (roundSNR P
            σ_sq (y j)) else 0) < accumBits b (k' + 1) := hy.2 (Fin.last k')
          refine add_lt_add (lt_of_eq_of_lt (Finset.sum_congr rfl fun j _ ↦ ?_) hprev) hx_mi
          rw [ite_eq_left j.isLt.le, ite_eq_left (Nat.lt_succ_iff.mp j.isLt)]
      · simp only [Fin.val_castSucc, not_le.mpr m'.isLt, ↓reduceIte, add_zero]; exact hy.2 m'
  have hrhs : (exp1.prod (gainPi k)).real (e ⁻¹' outageEvent b N P0 σ_sq (k + 1)) = pOut b N P0
    σ_sq (k + 1) := by
    dsimp only [exp1, gainPi]; rw [pOut_def, ← hmp.map_eq, map_measureReal_apply hmp.measurable
      (measurableSet_outageEvent _ _ _ _ (k + 1))]
  have hprod_le := measureReal_mono (μ := exp1.prod (gainPi k)) hsub
  rw [measureReal_prod_prod, measureReal_Ico_exp_one ht_nn, ← pOut_def, hrhs] at hprod_le
  rwa [show -((2 : ℝ) ^ (b_min / N_max) - 1) * σ_sq / P = -t by dsimp [t]; ring, mul_comm]
/-- Impossibility on `pOut` of `∀ k < K, c ≤ pOut ... k` (`0 < c`) with `pOut ... K → 0`. -/
theorem not_uniform_preterminal_pOut_lowerBound_and_tendsto_zero (b N : ℕ → ℕ → ℝ) {P σ_sq b_min
  N_max c : ℝ} (hP : 0 < P) (hσ : 0 < σ_sq) (hb_min : 0 < b_min) (hN_max : 0 < N_max) (hc : 0 < c)
  (hbound : ∀ K ≥ 1, b_min ≤ b K (K - 1) ∧ 0 < N K (K - 1) ∧ N K (K - 1) ≤ N_max) : ¬((∀ K ≥ 1, ∀ k
  < K, c ≤ pOut (b K) (N K) (fun _ ↦ P) σ_sq k) ∧ Tendsto (fun K ↦ pOut (b K) (N K) (fun _ ↦ P)
  σ_sq K) atTop (𝓝 0)) := by
  rintro ⟨hp_lo, hp_zero⟩; let δ := 1 - Real.exp (-((2 : ℝ) ^ (b_min / N_max) - 1) * σ_sq / P)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; rw [sub_pos, Real.exp_lt_one_iff]
    have hpos := div_pos (mul_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2)
      (div_pos hb_min hN_max))) hσ) hP
    linarith [show -((2 : ℝ) ^ (b_min / N_max) - 1) * σ_sq / P = -(((2 : ℝ) ^ (b_min / N_max) - 1)
      * σ_sq / P) by ring]
  obtain ⟨K, hK1, hK_lt⟩ := ((eventually_ge_atTop 1).and (hp_zero.eventually (gt_mem_nhds (mul_pos
    hc hδ_pos)))).exists
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hK1)
  obtain ⟨hbk, hNk_pos, hNk_le⟩ := hbound (k + 1) hK1
  simp only [Nat.add_sub_cancel] at hbk hNk_pos hNk_le
  linarith [pOut_succ_ge_mul (b := b (k + 1)) (N := N (k + 1)) hP hσ hb_min.le hbk hNk_pos hNk_le,
    mul_le_mul_of_nonneg_right (hp_lo (k + 1) hK1 k (Nat.lt_succ_self k)) hδ_pos.le]
/-- Counterexample on `pOut` to `\eqref{ineqn:ergodic}`a and `\eqref{ineqn:EAC}` (ll. 649–671). -/
theorem heuristic_ergodic_lower_and_eac_upper_counterexample :
    let b : ℕ → ℝ := fun _ ↦ 1 / 10; let N : ℕ → ℝ := fun _ ↦ 1; let P : ℕ → ℝ := fun _ ↦ 1
    Tendsto (fun K ↦ pOut b N P 1 K) atTop (𝓝 0) ∧ ∀ K ≥ 2,
      0 < expectedTime N (pOut b N P 1) K - expectedLastSymbols N (pOut b N P 1) K ∧
      0 < expectedReward b (pOut b N P 1) K ∧
      ¬((expectedTime N (pOut b N P 1) K - expectedLastSymbols N (pOut b N P 1) K) *
        ergodicCapacity 1 1 < expectedReward b (pOut b N P 1) K -
          expectedLastBits b (pOut b N P 1) K) ∧
      ¬(ergodicCapacity 1 1 < spectralEfficiency b N (pOut b N P 1) K *
        (1 - expectedLastBits b (pOut b N P 1) K / expectedReward b (pOut b N P 1) K) *
        (1 - expectedLastSymbols N (pOut b N P 1) K / expectedTime N (pOut b N P 1) K)⁻¹) := by
  have : IsProbabilityMeasure exp1 := isProbabilityMeasure_expMeasure zero_lt_one
  intro b N P; let p := pOut b N P 1; have hp0 : p 0 = 1 := pOut_zero b N P 1
  have hexp_ge : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hh : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
    have hm := mul_le_mul hh hh (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add] at hm; norm_num at hm; exact hm
  have hge1 : ∀ x ∈ Set.Ioi (1 : ℝ), 1 ≤ Real.logb 2 (1 + roundSNR 1 1 x) := fun x hx1 ↦ by
    rw [Set.mem_Ioi] at hx1; have hsnr : 2 ≤ 1 + roundSNR 1 1 x := by rw [roundSNR_def]; linarith
    exact (Real.logb_self_eq_one (by norm_num)).symm.le.trans
      ((Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr hsnr)
  have hEC_gt : (1 / 10 : ℝ) < ergodicCapacity 1 1 := by
    have hint := integral_mono_ae ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
      (integrable_logb_one_add_roundSNR zero_le_one zero_lt_one)
      ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun x hx ↦ by
        by_cases hx1 : x ∈ Set.Ioi (1 : ℝ)
        · rw [Set.indicator_of_mem hx1]; exact hge1 x hx1
        · rw [Set.indicator_of_notMem hx1]
          exact (logb_one_add_roundSNR_bounds zero_le_one zero_lt_one hx.le).1)
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
      TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one 1, ite_eq_left zero_le_one, ←
      ergodicCapacity_def] at hint; norm_num at hint; linarith
  have hp_tendsto : Tendsto (fun K ↦ pOut b N P 1 K) atTop (𝓝 0) := by
    let ε := ergodicCapacity 1 1 - 1 / 10; have hε_pos : 0 < ε := sub_pos.mpr hEC_gt
    let K4 := 3 * (1 : ℝ) ^ 4 *
      (∫ x, (Real.logb 2 (1 + roundSNR 1 1 x) - ergodicCapacity 1 1) ^ 4 ∂exp1) + 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((tendsto_const_nhds (x :=
      K4)).div_atTop (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (pow_pos (mul_pos zero_lt_one hε_pos) 4)))
      (Eventually.of_forall fun K ↦ pOut_nonneg _ _ _ _ K) ?_
    filter_upwards [eventually_ge_atTop 1] with K hK1
    refine pOut_le_of_accumBits_le hK1 zero_lt_one (fun _ ↦ ⟨le_rfl, le_rfl⟩) zero_lt_one
      zero_lt_one hε_pos ?_
    rw [accumBits_def]; dsimp only [b, N, ε]; simp [sub_sub_cancel]
  have hp1_pos : 0 < p 1 := by
    have hstep := pOut_succ_ge_mul (b := b) (N := N) (P := 1) (σ_sq := 1) (b_min := 1 / 10) (N_max
      := 1) (k := 0) zero_lt_one zero_lt_one (by norm_num) le_rfl zero_lt_one le_rfl
    change p 0 * _ ≤ p 1 at hstep; rw [hp0, one_mul] at hstep
    refine lt_of_lt_of_le (sub_pos.mpr (Real.exp_lt_one_iff.mpr ?_)) hstep
    linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < (1 / 10) / 1)]
  have hp1_lt_one : p 1 < 1 := by
    dsimp only [p]; rw [pOut_one_eq]
    have hsub : {x : ℝ | 0 ≤ x ∧ roundMutualInfo (N 0) (roundSNR (P 0) 1 x) < b 0} ⊆ (Set.Ioi (1 :
      ℝ))ᶜ := fun x ⟨_, hx_lt⟩ hx1 ↦ by
      rw [roundMutualInfo_def] at hx_lt; dsimp [N, P, b] at hx_lt; linarith [hge1 x hx1]
    have hle := measureReal_mono (μ := exp1) hsub
    rw [measureReal_compl measurableSet_Ioi, probReal_univ,
      TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one 1,
      ite_eq_left zero_le_one] at hle; norm_num at hle; linarith
  refine ⟨hp_tendsto, fun K hK2 ↦ ?_⟩
  have hK_pos : 0 < K := by omega
  have hN_last : expectedLastSymbols N p K = 1 := by
    rw [expectedLastSymbols_def]; simpa [N] using sum_stoppingRoundProb_eq_one hK_pos hp0
  have hb_last : expectedLastBits b p K = 1 / 10 := by
    rw [expectedLastBits_def]; simp_rw [show ∀ k, b k = 1 / 10 from fun _ ↦ rfl, ← Finset.mul_sum,
      sum_stoppingRoundProb_eq_one hK_pos hp0, mul_one]
  have hT_ge : 1 + p 1 ≤ expectedTime N p K := by
    rw [expectedTime_def]; have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k ↦ N k * p k) (Finset.range_mono hK2) fun k _ _ ↦
        mul_nonneg (by dsimp [N]; norm_num) (pOut_nonneg _ _ _ _ k)
    simpa [Finset.sum_range_succ, N, hp0] using hle
  have hT_sub_pos : 0 < expectedTime N p K - expectedLastSymbols N p K := by linarith
  have hT_pos : 0 < expectedTime N p K := by linarith
  have hpK_lt_one : p K < 1 := (pOut_antitone b N P 1 (by omega : 1 ≤ K)).trans_lt hp1_lt_one
  have hR_pos : 0 < expectedReward b p K := by
    rw [expectedReward_def]; refine Finset.sum_pos' (fun k hk ↦ mul_nonneg (by dsimp [b]; norm_num)
      (sub_nonneg.mpr (pOut_antitone b N P 1 (Nat.le_of_lt (Finset.mem_range.mp hk))))) ⟨0,
      Finset.mem_range.mpr hK_pos, by rw [hp0]; dsimp only [b]; linarith⟩
  have hR_le : expectedReward b p K ≤ (1 / 10) * expectedTime N p K := by
    rw [expectedReward_def, expectedTime_def, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have := pOut_nonneg b N P 1 K; dsimp only [b, N]; linarith
  have hrev : expectedReward b p K - expectedLastBits b p K < (expectedTime N p K -
    expectedLastSymbols N p K) * ergodicCapacity 1 1 := (by linarith : expectedReward b p K -
    expectedLastBits b p K ≤ (expectedTime N p K - expectedLastSymbols N p K) * (1 / 10)).trans_lt
    (mul_lt_mul_of_pos_left hEC_gt hT_sub_pos)
  have hfrac : spectralEfficiency b N p K * (1 - expectedLastBits b p K / expectedReward b p K) *
    (1 - expectedLastSymbols N p K / expectedTime N p K)⁻¹ < ergodicCapacity 1 1 := by
    have hfeq : spectralEfficiency b N p K * (1 - expectedLastBits b p K / expectedReward b p K) *
      (1 - expectedLastSymbols N p K / expectedTime N p K)⁻¹ = (expectedReward b p K -
      expectedLastBits b p K) / (expectedTime N p K - expectedLastSymbols N p K) := by
      rw [spectralEfficiency_def]; field_simp [hR_pos.ne', hT_pos.ne', hT_sub_pos.ne']
    rw [hfeq, div_lt_iff₀ hT_sub_pos]; linarith
  exact ⟨hT_sub_pos, hR_pos, not_lt_of_gt hrev, not_lt_of_gt hfrac⟩
end Papers.arxiv_2310_10964
