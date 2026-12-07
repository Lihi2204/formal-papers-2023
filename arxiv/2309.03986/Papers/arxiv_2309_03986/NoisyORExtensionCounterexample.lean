module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banghua Zhu, Ziao Wang, Nadim Ghaddar,
   Jiantao Jiao, Lele Wang, "Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions",
   arXiv:2309.03986 (v1), https://arxiv.org/abs/2309.03986. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03986.NoisyMax
public import Papers.arxiv_2309_03986.NoisyMaxKnockout
public import Papers.arxiv_2309_03986.NoisyMaxSmallPLower
public import Papers.arxiv_2309_03986.NoisyORExtension
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Section 5 Counterexamples to Literal Single-Query and `n`-Query Converse Bounds

Formalizes Section 5 (lines 699, 707, 717 of `journal_paper.tex`)
counterexamples (`arXiv:2309.03986v1`), under standard Lean axioms.

## Main declarations

- **Fixed-`δ < 1/2` early-stopping counterexamples (line 707)**:
  - `earlyStopTwoBitTree`, `earlyStopTwoBitSeq`,
    `noisyOr_all_bits_queried_literal_one_counterexample`,
    `noisyOr_all_bits_queried_literal_one_counterexample_seq`.
- **Single-shot $\mathsf{OR}$ and skip-coin mixing infrastructure**:
  - `singleShotBitSeq`, `singleShotOrSeq`, `boolBernoulliPMF`, `coinSkipWeight`,
    `boolCoinPolicy`, `coinSkipPolicy`, `maxCoinSkipPolicy`, `maxKnockoutCoinSkipPolicy`.
- **Asymptotic small-$p$, $o(1)$-ratio counterexamples (lines 699,
  707, 717)**:
  - `noisyOr_small_p_o_one_literal_n_counterexample_seq` ($n_k = k + 2 \to \infty$ noisy
    $\mathsf{OR}$ counterexample to literal $n \le \mathbb{E}[M]$).
  - `noisyMax_small_p_literal_sub_counterexample_seq` (fixed $n = 2$ noisy $\mathsf{MAX}$
    counterexample to literal $n - 1 \le \mathbb{E}[M]$ and $n \le \mathbb{E}[M]$).
  - `noisyMax_small_p_o_one_literal_n_counterexample_seq` ($n_k = k + 2 \to \infty$ noisy
    $\mathsf{MAX}$ counterexample to literal $n_k - 1 \le \mathbb{E}[M]$ and
    $n_k \le \mathbb{E}[M]$).

## Formalization Notes

- **Section 5, fixed-`δ < 1/2` literal single-query / `n`-query converse (`journal_paper.tex`,
  line 707, `arXiv:2309.03986v1`)**:
  The text asserts that each of the $n$ bits must be queried at least once to achieve any error
  probability $\delta < 1/2$. Even deterministically at fixed $\delta = 1/4 < 1/2$ ($p = 1/10$,
  $n = 2$), early-stopping on observing `true` (`earlyStopTwoBitTree`, `earlyStopTwoBitSeq`)
  achieves worst-case error $\le 1/4$ while querying bit `1` strictly fewer than $1$ time and
  all bits strictly fewer than $2$ times in expectation under the all-zero input
  (`noisyOr_all_bits_queried_literal_one_counterexample`,
  `noisyOr_all_bits_queried_literal_one_counterexample_seq`).
- **Section 5, small-$p$ $o(1)$-ratio and $\Theta(1)$-ratio literal $n$ / $n - 1$ lower bounds
  (`journal_paper.tex`, lines 699, 707, 717, `arXiv:2309.03986v1`)**:
  In the vanishing-$\delta_k$, small-$p_k$ regime with $\log(1/\delta_k)/\log(1/p_k) \to 0$,
  a randomized policy skipping all queries with probability $\delta_k / 2$ (`coinSkipPolicy`
  for noisy $\mathsf{OR}$; `maxCoinSkipPolicy` for $n = 2$ noisy $\mathsf{MAX}$;
  `maxKnockoutCoinSkipPolicy` for $n_k = k + 2 \to \infty$ noisy $\mathsf{MAX}$) achieves
  worst-case error $\le \delta_k$ (and `maxIndices` mass $\ge 1 - \delta_k$) with expected
  queries strictly below $n_k$ for $\mathsf{OR}$ and equal to
  $(1 - \delta_k / 2)(n_k - 1) < n_k - 1 < n_k$ for $\mathsf{MAX}$
  (`noisyOr_small_p_o_one_literal_n_counterexample_seq`,
  `noisyMax_small_p_literal_sub_counterexample_seq`,
  `noisyMax_small_p_o_one_literal_n_counterexample_seq`).
- **Sharp repairs (`NoisyORExtension`, `NoisyMaxSmallPLower`, `NoisyMaxExtension`)**:
  The tight non-asymptotic and asymptotic converse lower bounds are $(1 - 2\delta)n$ /
  $(1 - o(1)) n_k$ for noisy $\mathsf{OR}$ (`NoisyORExtension`:
  `noisyOr_all_bits_queried_lower_bound_seq`, `noisyOr_small_p_o_one_lower_seq`,
  `varyingP_theta_one_sandwich_seq`, `noisyOr_small_p_theta_one_asymptotic_seq`) and
  $(n - 1)(1 - 2\delta)$ / $(1 - o(1)) n_k$ for noisy $\mathsf{MAX}$ (`NoisyMaxSmallPLower`
  and `NoisyMaxExtension`: `RandSeqPolicy.noisyMax_small_p_expectedTotalQueries_lower_bound`,
  `noisyMax_varyingP_small_p_o_one_lower`, `noisyMax_varyingP_theta_one_sandwich`,
  `noisyMax_varyingP_theta_one_asymptotic`), preserving all Section 5 conclusions.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2309_03986

/-! ### Part 1: Deterministic Fixed-`δ < 1/2` Early-Stopping Counterexample -/

/-- Two-bit early-stopping tree: queries `0`, returns `true` on `true`, else queries `1`. -/
def earlyStopTwoBitTree : QueryTree (Fin 2) Bool := QueryTree.node 0
  (QueryTree.node 1 (QueryTree.leaf false) (QueryTree.leaf true)) (QueryTree.leaf true)

theorem earlyStopTwoBitTree_def : earlyStopTwoBitTree = QueryTree.node 0 (QueryTree.node 1
    (QueryTree.leaf false) (QueryTree.leaf true)) (QueryTree.leaf true) := (rfl)

/-- Deterministic sequential strategy corresponding to `earlyStopTwoBitTree`. -/
def earlyStopTwoBitSeq : SeqStrategy (Fin 2) Bool where
  step | [] => Sum.inl 0 | [(0, true)] => Sum.inr true | [(0, false)] => Sum.inl 1
       | [_, (_, b)] => Sum.inr b | _ => Sum.inr false

/-- For `k + 3 ≥ 3`, `earlyStopTwoBitSeq.evalTree (k + 3)` equals lifted `earlyStopTwoBitTree`. -/
theorem earlyStopTwoBitSeq_evalTree_succ_succ_succ (k : ℕ) :
    earlyStopTwoBitSeq.evalTree (k + 3) = QueryTree.node 0 (QueryTree.node 1
      (QueryTree.leaf (some false)) (QueryTree.leaf (some true))) (QueryTree.leaf (some true)) := by
  rw [SeqStrategy.evalTree_def, SeqStrategy.evalTreeAux_succ]
  simp only [earlyStopTwoBitSeq, List.nil_append, SeqStrategy.evalTreeAux_succ,
    List.singleton_append]

private lemma ce_orEnv {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → Bool) (q) :
    orQueryEnv p x q ∈ Set.Icc 0 1 := by rw [orQueryEnv_def]; exact bscBitParam_mem_Icc hp0 hp1 _

private lemma ce_maxEnv {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → ℝ) (q) :
    maxQueryEnv p x q ∈ Set.Icc 0 1 := by rw [maxQueryEnv_def]; exact bscBitParam_mem_Icc hp0 hp1 _

/-- **Deterministic fixed-`δ < 1/2` counterexample on `QueryTree`** (Section 5, line 707). -/
theorem noisyOr_all_bits_queried_literal_one_counterexample :
    let p : ℝ := 1 / 10; let δ : ℝ := 1 / 4
    0 < p ∧ p < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 2 ∧
      (∀ x : Fin 2 → Bool, earlyStopTwoBitTree.errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ) ∧
      earlyStopTwoBitTree.expectedQueryCount (orQueryEnv p (orZeroVec 2)) 1 < 1 ∧
      earlyStopTwoBitTree.expectedTotalQueries (orQueryEnv p (orZeroVec 2)) < 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun x ↦ ?_,
    by simp [earlyStopTwoBitTree_def, QueryTree.expectedQueryCount_node],
    by simp only [earlyStopTwoBitTree_def, QueryTree.expectedTotalQueries_node,
      orQueryEnv_apply]; norm_num⟩
  rw [show noisyOrFun x = (x 0 || x 1) by cases h0 : x 0 <;> cases h1 : x 1 <;>
    simp [noisyOrFun_def, Fin.exists_fin_two, h0, h1], earlyStopTwoBitTree_def]
  simp only [QueryTree.errorProb_node, QueryTree.errorProb_leaf, orQueryEnv_apply]
  cases h0 : x 0 <;> cases h1 : x 1 <;> norm_num [h0, h1]

/-- **Deterministic fixed-`δ < 1/2` counterexample on `RandSeqPolicy`**. -/
theorem noisyOr_all_bits_queried_literal_one_counterexample_seq :
    let p : ℝ := 1 / 10; let δ : ℝ := 1 / 4
    let pol := RandSeqPolicy.deterministic earlyStopTwoBitSeq
    0 < p ∧ p < 1 / 2 ∧ 0 < δ ∧ δ < 1 / 2 ∧
      (∀ x : Fin 2 → Bool, pol.errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ) ∧
      pol.ennrealExpectedQueryCount (orQueryEnv p (orZeroVec 2)) 1 ≠ ⊤ ∧
      pol.expectedQueryCount (orQueryEnv p (orZeroVec 2)) 1 < 1 ∧
      pol.ennrealExpectedTotalQueries (orQueryEnv p (orZeroVec 2)) ≠ ⊤ ∧
      pol.expectedTotalQueries (orQueryEnv p (orZeroVec 2)) < 2 := by
  have hce := noisyOr_all_bits_queried_literal_one_counterexample
  let ν₀ := orQueryEnv (1 / 10) (orZeroVec 2); let t := earlyStopTwoBitTree
  have hν0 := ce_orEnv (p := 1 / 10) (by norm_num) (by norm_num) (orZeroVec 2)
  have hev : ∀ k, 3 ≤ k → earlyStopTwoBitSeq.evalTree k = QueryTree.node 0 (QueryTree.node 1
      (QueryTree.leaf (some false)) (QueryTree.leaf (some true))) (QueryTree.leaf (some true)) :=
    fun _ hk ↦ by
      obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact earlyStopTwoBitSeq_evalTree_succ_succ_succ _
  have hq1 : earlyStopTwoBitSeq.ennrealExpectedQueryCount ν₀ 1 ≤
      ENNReal.ofReal (t.expectedQueryCount ν₀ 1) := by
    rw [SeqStrategy.ennrealExpectedQueryCount_def]
    refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal <|
      (earlyStopTwoBitSeq.evalTree_expectedQueryCount_mono hν0 1 (Nat.le_add_right n 3)).trans_eq
        (by dsimp only; rw [hev (n + 3) (by omega)]
            simp [t, earlyStopTwoBitTree_def, QueryTree.expectedQueryCount_node, ν₀])
  have htot : Tendsto (fun k ↦ (earlyStopTwoBitSeq.evalTree k).expectedTotalQueries ν₀) atTop
      (nhds (t.expectedTotalQueries ν₀)) := tendsto_atTop_of_eventually_const (i₀ := 3)
    fun k hk ↦ by
      rw [hev k hk]; simp [t, earlyStopTwoBitTree_def, QueryTree.expectedTotalQueries_node]
  have herr : ∀ x, earlyStopTwoBitSeq.errorProb (orQueryEnv (1 / 10) x) (noisyOrFun x) =
      t.errorProb (orQueryEnv (1 / 10) x) (noisyOrFun x) := fun x ↦ tendsto_nhds_unique
    (earlyStopTwoBitSeq.tendsto_evalTree_errorProb
      (ce_orEnv (p := 1 / 10) (by norm_num) (by norm_num) x) _)
    (tendsto_atTop_of_eventually_const (i₀ := 3) fun k hk ↦ by
      rw [hev k hk]; simp [t, earlyStopTwoBitTree_def, QueryTree.errorProb_node])
  obtain ⟨hce1, hce2, hce3, hce4, hce_err, hce_q1, hce_tot⟩ := hce
  refine ⟨hce1, hce2, hce3, hce4,
    fun x ↦ by rw [RandSeqPolicy.deterministic_errorProb, herr]; exact hce_err x,
    by rw [RandSeqPolicy.deterministic_ennrealExpectedQueryCount]
       exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq1,
    by rw [RandSeqPolicy.deterministic_expectedQueryCount, SeqStrategy.expectedQueryCount_def]
       exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hq1).trans_eq
         (ENNReal.toReal_ofReal (t.expectedQueryCount_nonneg hν0 1))).trans_lt hce_q1,
    by rw [RandSeqPolicy.deterministic_ennrealExpectedTotalQueries,
         earlyStopTwoBitSeq.ennrealExpectedTotalQueries_eq_of_tendsto hν0 htot]
       exact ENNReal.ofReal_ne_top,
    by rw [RandSeqPolicy.deterministic_expectedTotalQueries,
         earlyStopTwoBitSeq.expectedTotalQueries_eq_of_tendsto hν0
           (t.expectedTotalQueries_nonneg hν0) htot]
       exact hce_tot⟩

/-! ### Part 2: Single-Shot OR and Bernoulli Skip-Mixing Infrastructure -/

/-- Single-query strategy querying `q` once and returning its boolean response. -/
def singleShotBitSeq {Q : Type*} (q : Q) : SeqStrategy Q Bool where
  step | [] => Sum.inl q | (_, b) :: _ => Sum.inr b

/-- Single-shot sequential $\mathsf{OR}$ querying $0, \ldots, n - 1$ once each. -/
def singleShotOrSeq (n : ℕ) : SeqStrategy (Fin n) Bool :=
  (SeqStrategy.seqFinM n fun i ↦ singleShotBitSeq i).bind fun v ↦ SeqStrategy.pure (noisyOrFun v)

theorem singleShotOrSeq_def (n : ℕ) : singleShotOrSeq n = (SeqStrategy.seqFinM n fun i ↦
    singleShotBitSeq i).bind fun v ↦ SeqStrategy.pure (noisyOrFun v) := (rfl)

/-- Binary Bernoulli PMF on `Bool` with `true` weight `w`. -/
noncomputable def boolBernoulliPMF (w : unitInterval) : PMF Bool := PMF.ofFintype (fun b : Bool ↦
  ENNReal.ofReal (if b then (w : ℝ) else 1 - (w : ℝ))) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add (unitInterval.nonneg w) (sub_nonneg.mpr (unitInterval.le_one w))]
    simp)

/-- Skip weight `w_k = δ_k / 2 = 1 / (2 * (k + 4))` in `unitInterval`. -/
noncomputable def coinSkipWeight (k : ℕ) : unitInterval := ⟨1 / (2 * ((k : ℝ) + 4)),
  by positivity, (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩

@[simp, grind =] theorem coinSkipWeight_coe (k : ℕ) :
    ((coinSkipWeight k : unitInterval) : ℝ) = 1 / (2 * ((k : ℝ) + 4)) := (rfl)

/-- Binary Bernoulli mixture policy running `sT` w.p. `w` and `sF` otherwise. -/
noncomputable def boolCoinPolicy {Q α : Type*} (w : unitInterval) (sT sF : SeqStrategy Q α) :
    RandSeqPolicy Bool Q α where
  μ := (boolBernoulliPMF w).toMeasure; isProb := PMF.toMeasure.isProbabilityMeasure _
  strategy := fun b ↦ if b then sT else sF; measurable_step := fun _ _ ↦ MeasurableSet.of_discrete

/-- Randomized policy for noisy $\mathsf{OR}$ skipping all queries with probability `w`. -/
noncomputable def coinSkipPolicy (n : ℕ) (w : unitInterval) : RandSeqPolicy Bool (Fin n) Bool :=
  boolCoinPolicy w (SeqStrategy.pure false) (singleShotOrSeq n)

theorem coinSkipPolicy_def (n : ℕ) (w : unitInterval) : coinSkipPolicy n w =
    boolCoinPolicy w (SeqStrategy.pure false) (singleShotOrSeq n) := (rfl)

/-- Randomized policy for $n = 2$ noisy $\mathsf{MAX}$ skipping all queries with prob. `w`. -/
noncomputable def maxCoinSkipPolicy (w : unitInterval) : RandSeqPolicy Bool (Fin 2 × Fin 2)
    (Fin 2) := boolCoinPolicy w (SeqStrategy.pure 0) singleComparisonSeq

theorem maxCoinSkipPolicy_def (w : unitInterval) : maxCoinSkipPolicy w =
    boolCoinPolicy w (SeqStrategy.pure 0) singleComparisonSeq := (rfl)

private lemma singleShotBitSeq_props {Q : Type*} (q : Q) {ν : Q → ℝ}
    (hν : ∀ q', ν q' ∈ Set.Icc 0 1) : (singleShotBitSeq q).ennrealExpectedTotalQueries ν = 1 ∧
    ∀ b : Bool, (singleShotBitSeq q).outputProb ν b = if b then ν q else 1 - ν q := by
  have hev : ∀ k, 2 ≤ k → (singleShotBitSeq q).evalTree k = QueryTree.node q
      (QueryTree.leaf (some false)) (QueryTree.leaf (some true)) := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [SeqStrategy.evalTree_def, SeqStrategy.evalTreeAux_succ]
    simp only [singleShotBitSeq, List.nil_append, SeqStrategy.evalTreeAux_succ]
  refine ⟨?_, fun b ↦ (singleShotBitSeq q).outputProb_eq_of_tendsto hν b
    (tendsto_atTop_of_eventually_const (i₀ := 2) fun k hk ↦ by
      rw [hev k hk]; cases b <;> simp [QueryTree.outputProb_node])⟩
  have htot : Tendsto (fun k ↦ ((singleShotBitSeq q).evalTree k).expectedTotalQueries ν) atTop
      (nhds 1) := tendsto_atTop_of_eventually_const (i₀ := 2) fun k hk ↦ by
    rw [hev k hk, QueryTree.expectedTotalQueries_node]
    simp
  simpa using (singleShotBitSeq q).ennrealExpectedTotalQueries_eq_of_tendsto hν htot

private lemma singleShotOrSeq_props (n : ℕ) {ν : Fin n → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) :
    (singleShotOrSeq n).ennrealExpectedTotalQueries ν ≠ ⊤ ∧
    (singleShotOrSeq n).expectedTotalQueries ν ≤ (n : ℝ) ∧
    (singleShotOrSeq n).outputProb ν false = ∏ i : Fin n, (1 - ν i) ∧
    (singleShotOrSeq n).outputProb ν true = 1 - ∏ i : Fin n, (1 - ν i) := by
  obtain ⟨hseq_fin, hseq_le⟩ := SeqStrategy.expectedTotalQueries_seqFinM_le n
    (fun i ↦ singleShotBitSeq i) hν
    fun i ↦ by rw [(singleShotBitSeq_props i hν).left]; exact ENNReal.one_ne_top
  obtain ⟨hbind_fin, hbind_eq⟩ := SeqStrategy.expectedTotalQueries_bind
    (SeqStrategy.seqFinM n fun i ↦ singleShotBitSeq i)
    (fun v ↦ SeqStrategy.pure (noisyOrFun v)) hν hseq_fin
    fun _ ↦ by rw [SeqStrategy.ennrealExpectedTotalQueries_pure]; exact ENNReal.zero_ne_top
  have hout : ∀ b, (singleShotOrSeq n).outputProb ν b = ∑ v : Fin n → Bool,
      if noisyOrFun v = b then ∏ i : Fin n, (if v i then ν i else 1 - ν i) else 0 := fun b ↦ by
    rw [singleShotOrSeq_def, SeqStrategy.outputProb_bind _ _ hν]
    refine Finset.sum_congr rfl fun v _ ↦ by
      rw [SeqStrategy.outputProb_pure, SeqStrategy.outputProb_seqFinM _ _ hν,
        Finset.prod_congr rfl fun i _ ↦ (singleShotBitSeq_props i hν).right (v i)]
      split_ifs <;> simp
  have houtF : (singleShotOrSeq n).outputProb ν false = ∏ i : Fin n, (1 - ν i) := by
    rw [hout false, Finset.sum_eq_single (fun _ ↦ false) (fun v _ hv ↦ by
      have hne : noisyOrFun v ≠ false := by
        intro h
        apply hv
        ext i
        exact (noisyOrFun_eq_false_iff.mp h) i
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [noisyOrFun_const_false, ↓reduceIte, Bool.false_eq_true]
  have hsum : (singleShotOrSeq n).outputProb ν false + (singleShotOrSeq n).outputProb ν true =
      1 := by
    rw [hout false, hout true, ← Finset.sum_add_distrib]
    have h1 : ∀ v : Fin n → Bool, (if noisyOrFun v = false then ∏ i, if v i then ν i else 1 - ν i
        else 0) + (if noisyOrFun v = true then ∏ i, if v i then ν i else 1 - ν i else 0) =
        ∏ i, if v i then ν i else 1 - ν i := fun v ↦ by cases noisyOrFun v <;> simp
    simp_rw [h1, ← Fintype.prod_sum (fun i (b : Bool) ↦ if b then ν i else 1 - ν i)]; simp
  refine ⟨hbind_fin, ?_, houtF, by linarith⟩
  rw [singleShotOrSeq_def, hbind_eq]; simp_rw [SeqStrategy.expectedTotalQueries_pure, mul_zero,
    Finset.sum_const_zero, add_zero]
  exact hseq_le.trans_eq (by simp [SeqStrategy.expectedTotalQueries_def,
    fun i ↦ (singleShotBitSeq_props i hν).left])

private lemma lintegral_boolCoin {Q α : Type*} (w : unitInterval) (sT sF : SeqStrategy Q α)
    (g : SeqStrategy Q α → ℝ≥0∞) (hT : g sT ≠ ⊤) (hF : g sF ≠ ⊤) :
    ∫⁻ b, g ((boolCoinPolicy w sT sF).strategy b) ∂(boolCoinPolicy w sT sF).μ ≠ ⊤ ∧
    (∫⁻ b, g ((boolCoinPolicy w sT sF).strategy b) ∂(boolCoinPolicy w sT sF).μ).toReal =
      (w : ℝ) * (g sT).toReal + (1 - (w : ℝ)) * (g sF).toReal := by
  have heq : ∫⁻ b, g ((boolCoinPolicy w sT sF).strategy b) ∂(boolCoinPolicy w sT sF).μ =
      ENNReal.ofReal (w : ℝ) * g sT + ENNReal.ofReal (1 - (w : ℝ)) * g sF := by
    change ∫⁻ b, g (if b then sT else sF) ∂(boolBernoulliPMF w).toMeasure = _
    rw [MeasureTheory.lintegral_fintype, Fintype.sum_bool]
    simp [PMF.toMeasure_apply_singleton _ _ .of_discrete, boolBernoulliPMF, mul_comm]
  have h1 : ENNReal.ofReal (w : ℝ) * g sT ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT
  have h2 : ENNReal.ofReal (1 - (w : ℝ)) * g sF ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF
  exact ⟨heq ▸ ENNReal.add_ne_top.mpr ⟨h1, h2⟩, by simp [heq, ENNReal.toReal_add h1 h2,
    ENNReal.toReal_ofReal (unitInterval.nonneg w),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (unitInterval.le_one w))]⟩

private lemma boolCoinPolicy_outputProb {Q α : Type*} [DecidableEq α] (w : unitInterval)
    (sT sF : SeqStrategy Q α) {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) (a : α) :
    (boolCoinPolicy w sT sF).outputProb ν a =
      (w : ℝ) * sT.outputProb ν a + (1 - (w : ℝ)) * sF.outputProb ν a := by
  obtain ⟨_, hcoin⟩ := lintegral_boolCoin w sT sF (·.ennrealOutputProb ν a)
    (sT.ennrealOutputProb_ne_top hν a) (sF.ennrealOutputProb_ne_top hν a)
  rw [RandSeqPolicy.outputProb_def, RandSeqPolicy.ennrealOutputProb_def, hcoin]
  simp only [← SeqStrategy.outputProb_def]

private lemma boolCoinPolicy_expectedTotalQueries_pure {Q α : Type*} (w : unitInterval)
    (a₀ : α) (sF : SeqStrategy Q α) (ν : Q → ℝ) (hF : sF.ennrealExpectedTotalQueries ν ≠ ⊤) :
    (boolCoinPolicy w (SeqStrategy.pure a₀) sF).ennrealExpectedTotalQueries ν ≠ ⊤ ∧
    (boolCoinPolicy w (SeqStrategy.pure a₀) sF).expectedTotalQueries ν =
      (1 - (w : ℝ)) * sF.expectedTotalQueries ν := by
  obtain ⟨hp_fin, hp_eq⟩ := lintegral_boolCoin w (SeqStrategy.pure a₀) sF
    (·.ennrealExpectedTotalQueries ν)
    (by rw [SeqStrategy.ennrealExpectedTotalQueries_pure]; exact ENNReal.zero_ne_top) hF
  refine ⟨by rw [RandSeqPolicy.ennrealExpectedTotalQueries_def]; exact hp_fin, ?_⟩
  rw [RandSeqPolicy.expectedTotalQueries_def, RandSeqPolicy.ennrealExpectedTotalQueries_def,
    hp_eq, ← SeqStrategy.expectedTotalQueries_def, ← SeqStrategy.expectedTotalQueries_def,
    SeqStrategy.expectedTotalQueries_pure, mul_zero, zero_add]

/-! ### Part 3: Asymptotic Small-`p`, `o(1)`-Ratio Counterexamples for OR and `n = 2` MAX -/

private noncomputable def ceδ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 4)

private noncomputable def cep (k : ℕ) : ℝ := (1 / ((k : ℝ) + 4)) ^ (k + 3)

private lemma ce_params : (∀ k, 0 < ceδ k ∧ ceδ k < 1 / 2) ∧ Tendsto ceδ atTop (nhds 0) ∧
    (∀ k, 0 < cep k ∧ cep k < 1 / 2) ∧ Tendsto cep atTop (nhds 0) ∧
    Tendsto (fun k ↦ Real.log (1 / ceδ k) / Real.log (1 / cep k)) atTop (nhds 0) ∧
    (∀ k, cep k ≤ (ceδ k) ^ 2 ∧ cep k ≤ ceδ k / 2) := by
  have hδ : ∀ k, 0 < ceδ k ∧ ceδ k < 1 / 2 := fun k ↦ ⟨by unfold ceδ; positivity,
    div_lt_div_of_pos_left one_pos zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have hδ0 : Tendsto ceδ atTop (nhds 0) := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_atTop_add_const_right atTop (4 : ℝ) tendsto_natCast_atTop_atTop)
  have hsq : ∀ k, cep k ≤ (ceδ k) ^ 2 :=
    fun k ↦ pow_le_pow_of_le_one (hδ k).left.le (by linarith [(hδ k).right]) (by omega)
  have hhf : ∀ k, cep k ≤ ceδ k / 2 :=
    fun k ↦ (hsq k).trans (by rw [sq]; nlinarith [(hδ k).left, (hδ k).right])
  have hp : ∀ k, 0 < cep k ∧ cep k < 1 / 2 :=
    fun k ↦ ⟨pow_pos (hδ k).left _, (hhf k).trans_lt (by linarith [(hδ k).right])⟩
  refine ⟨hδ, hδ0, hp, squeeze_zero (fun k ↦ (hp k).left.le)
    (fun k ↦ (hhf k).trans (by linarith [(hδ k).left])) hδ0, ?_, fun k ↦ ⟨hsq k, hhf k⟩⟩
  refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_atTop_add_const_right atTop (3 : ℝ) tendsto_natCast_atTop_atTop)).congr fun k ↦ ?_
  rw [ceδ, cep, one_div_pow, one_div_one_div, one_div_one_div, Real.log_pow, Nat.cast_add]
  push_cast; field_simp [(Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] :
    (1 : ℝ) < (k : ℝ) + 4)).ne']

private lemma coinSkipWeight_eq_half_ceδ (k : ℕ) : (coinSkipWeight k : ℝ) = ceδ k / 2 := by
  rw [coinSkipWeight_coe, ceδ]; field_simp [(by positivity : (0 : ℝ) < (k : ℝ) + 4).ne']

private lemma one_sub_nat_mul_le_one_sub_pow (n : ℕ) {p : ℝ} (hp1 : p ≤ 1) :
    1 - (n : ℝ) * p ≤ (1 - p) ^ n := by
  induction n with | zero => simp | succ m ih =>
    have := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp1)
    rw [pow_succ]; push_cast; nlinarith [sq_nonneg p]

private lemma prod_le_apply_of_mem_Icc {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, a i ∈ Set.Icc 0 1)
    (i₀ : Fin n) : (∏ i : Fin n, a i) ≤ a i₀ := by
  have hle : ∀ s : Finset (Fin n), ∏ i ∈ s, a i ≤ 1 := Finset.induction (by simp) fun i t hi ih ↦
    by rw [Finset.prod_insert hi]
       exact (mul_le_of_le_one_left
         (Finset.prod_nonneg fun j _ ↦ (ha j).left) (ha i).right).trans ih
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i₀)]
  exact mul_le_of_le_one_right (ha i₀).left (hle _)

private lemma coinSkipPolicy_errorProb_le (k : ℕ) (x : Fin (k + 2) → Bool) :
    (coinSkipPolicy (k + 2) (coinSkipWeight k)).errorProb (orQueryEnv (cep k) x)
      (noisyOrFun x) ≤ ceδ k := by
  obtain ⟨_, _, hp, _, _, hbd⟩ := ce_params
  have hp0 : 0 ≤ cep k := (hp k).left.le
  have hp1 : cep k ≤ 1 := (hp k).right.le.trans (by norm_num)
  have hν := ce_orEnv hp0 hp1 x
  obtain ⟨_, _, hss_F, hss_T⟩ := singleShotOrSeq_props (k + 2) hν
  rw [coinSkipPolicy_def, RandSeqPolicy.errorProb_def, boolCoinPolicy_outputProb _ _ _ hν,
    SeqStrategy.outputProb_pure]
  cases hor : noisyOrFun x with
  | false =>
    have hnp : ((k + 2 : ℕ) : ℝ) * cep k ≤ ceδ k := by
      have : ((k + 2 : ℕ) : ℝ) * ceδ k ≤ 1 := by
        rw [ceδ, mul_one_div, div_le_one (by positivity)]; push_cast; linarith
      nlinarith [(hbd k).left, show 0 ≤ ceδ k from by rw [ceδ]; positivity]
    simp only [↓reduceIte, mul_one, hss_F, orQueryEnv_apply, (noisyOrFun_eq_false_iff).mp hor,
      Bool.false_eq_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    linarith [one_sub_nat_mul_le_one_sub_pow (k + 2) hp1, mul_le_of_le_one_left (sub_nonneg.mpr
      (pow_le_one₀ (n := k + 2) (sub_nonneg.mpr hp1) (sub_le_self _ hp0)))
      (sub_le_self (1 : ℝ) (unitInterval.nonneg (coinSkipWeight k)))]
  | true =>
    obtain ⟨i₀, hi₀⟩ := (noisyOrFun_eq_true_iff).mp hor
    have hple : (∏ i : Fin (k + 2), (1 - orQueryEnv (cep k) x i)) ≤ cep k :=
      (prod_le_apply_of_mem_Icc (fun i ↦ ⟨sub_nonneg.mpr (hν i).right, by linarith [(hν i).left]⟩)
        i₀).trans_eq (by simp [orQueryEnv_apply, hi₀])
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, hss_T]
    rw [coinSkipWeight_eq_half_ceδ] at *; nlinarith [(hbd k).right,
      unitInterval.nonneg (coinSkipWeight k),
      Finset.prod_nonneg (s := Finset.univ) fun i _ ↦ sub_nonneg.mpr (hν i).right]

/-- **Asymptotic small-`p`, `o(1)`-ratio counterexample to literal `n ≤ E[M]` for noisy
$\mathsf{OR}$** (Section 5, lines 707–717): $(1 - 2\delta_k) n_k \le \mathbb{E}[M] < n_k$. -/
theorem noisyOr_small_p_o_one_literal_n_counterexample_seq :
    let n : ℕ → ℕ := fun k ↦ k + 2
    let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 4)
    let p : ℕ → ℝ := fun k ↦ (1 / ((k : ℝ) + 4)) ^ (k + 3)
    let pol : ∀ k : ℕ, RandSeqPolicy Bool (Fin (n k)) Bool :=
      fun k ↦ coinSkipPolicy (n k) (coinSkipWeight k)
    Tendsto n atTop atTop ∧ (∀ k, 0 < δ k ∧ δ k < 1 / 2) ∧ Tendsto δ atTop (nhds 0) ∧
    (∀ k, 0 < p k ∧ p k < 1 / 2) ∧ Tendsto p atTop (nhds 0) ∧
    Tendsto (fun k ↦ Real.log (1 / δ k) / Real.log (1 / p k)) atTop (nhds 0) ∧
    ∀ k (x : Fin (n k) → Bool),
      (pol k).errorProb (orQueryEnv (p k) x) (noisyOrFun x) ≤ δ k ∧
      (pol k).ennrealExpectedTotalQueries (orQueryEnv (p k) x) ≠ ⊤ ∧
      (pol k).expectedTotalQueries (orQueryEnv (p k) x) < (n k : ℝ) ∧
      (1 - 2 * δ k) * (n k : ℝ) ≤
        (pol k).expectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k))) := by
  obtain ⟨hδ, hδ_lim, hp, hp_lim, hlog_lim, _⟩ := ce_params
  refine ⟨tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩,
    hδ, hδ_lim, hp, hp_lim, hlog_lim, fun k x ↦ ?_⟩
  let q := coinSkipPolicy (k + 2) (coinSkipWeight k)
  have hq : ∀ y, q.ennrealExpectedTotalQueries (orQueryEnv (cep k) y) ≠ ⊤ ∧
      q.expectedTotalQueries (orQueryEnv (cep k) y) < ((k + 2 : ℕ) : ℝ) := fun y ↦ by
    obtain ⟨hss_fin, hss_le, _⟩ := singleShotOrSeq_props (k + 2)
      (ce_orEnv (hp k).left.le ((hp k).right.le.trans (by norm_num)) y)
    obtain ⟨hm_fin, hm_eq⟩ := boolCoinPolicy_expectedTotalQueries_pure (coinSkipWeight k) false
      (singleShotOrSeq (k + 2)) (orQueryEnv (cep k) y) hss_fin
    rw [← coinSkipPolicy_def] at hm_eq
    have hw : (0 : ℝ) < (coinSkipWeight k : ℝ) := by rw [coinSkipWeight_coe]; positivity
    exact ⟨hm_fin, by rw [hm_eq]; nlinarith [hss_le, unitInterval.le_one (coinSkipWeight k),
      show (0 : ℝ) < ((k + 2 : ℕ) : ℝ) by positivity]⟩
  obtain ⟨hq_fin, hq_lt⟩ := hq x
  exact ⟨coinSkipPolicy_errorProb_le k x, hq_fin, hq_lt,
    (noisyOr_all_bits_queried_lower_bound_seq q (hp k).left.le ((hp k).right.le.trans (by norm_num))
      (coinSkipPolicy_errorProb_le k) (hq (orZeroVec (k + 2))).left).right⟩

private lemma maxCoinSkipPolicy_successProb_ge (k : ℕ) (x : Fin 2 → ℝ) :
    1 - ceδ k ≤ ∑ a ∈ maxIndices x,
      (maxCoinSkipPolicy (coinSkipWeight k)).outputProb (maxQueryEnv (cep k) x) a := by
  obtain ⟨hδ, _, hp, _, _, hp_bds⟩ := ce_params
  have hp0 : 0 ≤ cep k := (hp k).left.le
  have hp1 : cep k ≤ 1 := (hp k).right.le.trans (by norm_num)
  have hν := ce_maxEnv hp0 hp1 x
  rw [maxCoinSkipPolicy_def]; rcases eq_or_ne (x 0) (x 1) with h01 | hne
  · have huniv : maxIndices x = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦
      mem_maxIndices_iff.mpr fun j ↦ by fin_cases i <;> fin_cases j <;> simp [h01]
    have ht : ∀ b : Fin 2, singleComparisonSeq.outputProb (maxQueryEnv (cep k) x) b =
        if b = 1 then maxQueryEnv (cep k) x (0, 1) else 1 - maxQueryEnv (cep k) x (0, 1) :=
      fun b ↦ singleComparisonSeq.outputProb_eq_of_tendsto hν b (tendsto_atTop_of_eventually_const
        (i₀ := 2) fun m hm ↦ by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
                                rw [singleComparisonSeq_evalTree_succ_succ]
                                fin_cases b <;> simp [QueryTree.outputProb_node])
    rw [huniv, Fin.sum_univ_two]; simp_rw [boolCoinPolicy_outputProb _ _ _ hν,
      SeqStrategy.outputProb_pure]; rw [ht 0, ht 1]; simp only [↓reduceIte, zero_ne_one]
    linarith [(hδ k).left]
  · have hx : Function.Injective x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
    rw [sum_maxIndices_eq_of_strictMaxIndex (strictMaxIndex_maxIndex_of_injective hx),
      boolCoinPolicy_outputProb _ _ _ hν]
    have h0 : 0 ≤ (SeqStrategy.pure (0 : Fin 2)).outputProb (maxQueryEnv (cep k) x)
        (maxIndex x) := by rw [SeqStrategy.outputProb_pure]; split_ifs <;> norm_num
    have hsc := singleComparisonSeq_errorProb_of_ne hp0 hp1 hne
    rw [RandSeqPolicy.deterministic_errorProb, SeqStrategy.errorProb_def] at hsc
    rw [coinSkipWeight_eq_half_ceδ]; nlinarith [(hp_bds k).right, (hδ k).left, h0]

/-- **Asymptotic small-`p`, `o(1)`-ratio counterexample to `n - 1 ≤ E[M]` and `n ≤ E[M]` for
noisy $\mathsf{MAX}$** (Section 5, lines 699, 707). -/
theorem noisyMax_small_p_literal_sub_counterexample_seq :
    let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 4)
    let p : ℕ → ℝ := fun k ↦ (1 / ((k : ℝ) + 4)) ^ (k + 3)
    let pol : ℕ → RandSeqPolicy Bool (Fin 2 × Fin 2) (Fin 2) :=
      fun k ↦ maxCoinSkipPolicy (coinSkipWeight k)
    (∀ k, 0 < δ k ∧ δ k < 1 / 2) ∧ Tendsto δ atTop (nhds 0) ∧
    (∀ k, 0 < p k ∧ p k < 1 / 2) ∧ Tendsto p atTop (nhds 0) ∧
    Tendsto (fun k ↦ Real.log (1 / δ k) / Real.log (1 / p k)) atTop (nhds 0) ∧
    ∀ k (x : Fin 2 → ℝ),
      1 - δ k ≤ ∑ a ∈ maxIndices x, (pol k).outputProb (maxQueryEnv (p k) x) a ∧
      (Function.Injective x →
        (pol k).errorProb (maxQueryEnv (p k) x) (maxIndex x) ≤ δ k ∧
        ((2 : ℝ) - 1) * (1 - 2 * δ k) ≤ (pol k).expectedTotalQueries (maxQueryEnv (p k) x)) ∧
      (pol k).ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ≠ ⊤ ∧
      (pol k).expectedTotalQueries (maxQueryEnv (p k) x) = 1 - δ k / 2 ∧
      (pol k).expectedTotalQueries (maxQueryEnv (p k) x) < (2 : ℝ) - 1 ∧
      ((2 : ℝ) - 1) < (2 : ℝ) := by
  obtain ⟨hδ, hδ_lim, hp, hp_lim, hlog_lim, _⟩ := ce_params
  refine ⟨hδ, hδ_lim, hp, hp_lim, hlog_lim, fun k x ↦ ?_⟩; dsimp only
  let q := maxCoinSkipPolicy (coinSkipWeight k)
  have hp0 : 0 ≤ cep k := (hp k).left.le
  have hp1 : cep k ≤ 1 := (hp k).right.le.trans (by norm_num)
  obtain ⟨hq_sc_fin, hq_sc_eq⟩ := singleComparisonSeq_expectedTotalQueries (ce_maxEnv hp0 hp1 x)
  obtain ⟨hq_mix_fin, hq_mix_eq⟩ := boolCoinPolicy_expectedTotalQueries_pure (coinSkipWeight k) 0
    singleComparisonSeq (maxQueryEnv (cep k) x)
    (by rw [← RandSeqPolicy.deterministic_ennrealExpectedTotalQueries, hq_sc_fin]
        exact ENNReal.one_ne_top)
  rw [← maxCoinSkipPolicy_def] at hq_mix_eq hq_mix_fin
  have hq_val : q.expectedTotalQueries (maxQueryEnv (cep k) x) = 1 - ceδ k / 2 := by
    rw [hq_mix_eq, ← RandSeqPolicy.deterministic_expectedTotalQueries, hq_sc_eq, mul_one,
      coinSkipWeight_eq_half_ceδ]
  have hmax := maxCoinSkipPolicy_successProb_ge k x
  refine ⟨hmax, fun hx ↦ ⟨q.errorProb_le_of_strictMaxIndex_of_sum_maxIndices_ge
      (strictMaxIndex_maxIndex_of_injective hx) hmax,
    q.noisyMax_small_p_expectedTotalQueries_lower_bound (by decide : 2 ≤ 2) hp0 hp1
      (fun y hy ↦ q.errorProb_le_of_strictMaxIndex_of_sum_maxIndices_ge
        (strictMaxIndex_maxIndex_of_injective hy) (maxCoinSkipPolicy_successProb_ge k y))
      hx hq_mix_fin⟩, hq_mix_fin, hq_val,
    by rw [show (1 / ((k : ℝ) + 4)) ^ (k + 3) = cep k from rfl, hq_val]; linarith [(hδ k).left],
    by norm_num⟩

/-! ### Part 4: Asymptotic `n_k = k + 2 → ∞` Small-`p`, `o(1)`-Ratio MAX Counterexample -/

private noncomputable def ceMaxP (k : ℕ) : ℝ :=
  (1 / (2 * ((k : ℝ) + 4) * ((k : ℝ) + 1))) ^ (k + 3)

/-- Randomized policy for $n_k = k + 2$ noisy $\mathsf{MAX}$ skipping all queries with
probability `coinSkipWeight k = δ_k / 2` and otherwise running `naiveKnockoutSeq` with
tolerance `δ_k / 2` and noise `ceMaxP k`. -/
noncomputable def maxKnockoutCoinSkipPolicy (k : ℕ) :
    RandSeqPolicy Bool (Fin (k + 2) × Fin (k + 2)) (Fin (k + 2)) :=
  boolCoinPolicy (coinSkipWeight k) (SeqStrategy.pure 0)
    (naiveKnockoutSeq (k + 2) (ceδ k / 2) (ceMaxP k))

/-- Definitional unfolding of `maxKnockoutCoinSkipPolicy`. -/
theorem maxKnockoutCoinSkipPolicy_def (k : ℕ) :
    maxKnockoutCoinSkipPolicy k =
      boolCoinPolicy (coinSkipWeight k) (SeqStrategy.pure 0)
        (naiveKnockoutSeq (k + 2) ((1 / ((k : ℝ) + 4)) / 2)
          ((1 / (2 * ((k : ℝ) + 4) * ((k : ℝ) + 1))) ^ (k + 3))) := (rfl)

private lemma ceMaxP_params :
    (∀ k, 0 < ceMaxP k ∧ ceMaxP k < 1 / 2) ∧
    Tendsto ceMaxP atTop (nhds 0) ∧
    Tendsto (fun k ↦ Real.log (1 / ceδ k) / Real.log (1 / ceMaxP k)) atTop (nhds 0) ∧
    (∀ k, ceMaxP k ≤ (ceδ k / 2) / (((k + 2 - 1 : ℕ) : ℝ))) := by
  obtain ⟨hδ, hδ_lim, _, _, _, _⟩ := ce_params
  have hbase_eq : ∀ k : ℕ,
      1 / (2 * ((k : ℝ) + 4) * ((k : ℝ) + 1)) = (ceδ k / 2) / (((k + 2 - 1 : ℕ) : ℝ)) := by
    intro k
    rw [ceδ, show k + 2 - 1 = k + 1 by omega, Nat.cast_add, Nat.cast_one]
    field_simp
  have hbase_le : ∀ k : ℕ, 1 / (2 * ((k : ℝ) + 4) * ((k : ℝ) + 1)) ≤ 1 / 8 := fun k ↦
    one_div_le_one_div_of_le (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have hp_le_base : ∀ k : ℕ, ceMaxP k ≤ 1 / (2 * ((k : ℝ) + 4) * ((k : ℝ) + 1)) := fun k ↦
    (pow_le_pow_of_le_one (by positivity) ((hbase_le k).trans (by norm_num))
      (by omega : 1 ≤ k + 3)).trans_eq (pow_one _)
  have hp_bds : ∀ k, 0 < ceMaxP k ∧ ceMaxP k < 1 / 2 := fun k ↦
    ⟨pow_pos (by positivity) _, (hp_le_base k).trans_lt ((hbase_le k).trans_lt (by norm_num))⟩
  have hp_le_δ : ∀ k, ceMaxP k ≤ ceδ k := fun k ↦ by
    refine (hp_le_base k).trans ?_
    rw [ceδ]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have hp_lim : Tendsto ceMaxP atTop (nhds 0) :=
    squeeze_zero (fun k ↦ (hp_bds k).left.le) hp_le_δ hδ_lim
  have hlog_lim :
      Tendsto (fun k ↦ Real.log (1 / ceδ k) / Real.log (1 / ceMaxP k)) atTop (nhds 0) := by
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_)
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right atTop (3 : ℝ) tendsto_natCast_atTop_atTop))
    · have h1δ : 1 < 1 / ceδ k := (one_lt_div (hδ k).left).mpr (by linarith [(hδ k).right])
      have h1p : 1 < 1 / ceMaxP k :=
        (one_lt_div (hp_bds k).left).mpr (by linarith [(hp_bds k).right])
      exact div_nonneg (Real.log_pos h1δ).le (Real.log_pos h1p).le
    · have hk4_gt1 : (1 : ℝ) < (k : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hlog_k4 : 0 < Real.log ((k : ℝ) + 4) := Real.log_pos hk4_gt1
      have hlog_num : Real.log (1 / ceδ k) = Real.log ((k : ℝ) + 4) := by
        rw [ceδ, one_div_one_div]
      have hlog_den : Real.log (1 / ceMaxP k) =
          (((k + 3 : ℕ) : ℝ)) * Real.log (2 * ((k : ℝ) + 4) * ((k : ℝ) + 1)) := by
        rw [ceMaxP, one_div_pow, one_div_one_div, Real.log_pow]
      have hlog_mono : Real.log ((k : ℝ) + 4) ≤ Real.log (2 * ((k : ℝ) + 4) * ((k : ℝ) + 1)) :=
        Real.log_le_log (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      have hden_ge : ((k : ℝ) + 3) * Real.log ((k : ℝ) + 4) ≤ Real.log (1 / ceMaxP k) := by
        rw [hlog_den, Nat.cast_add, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left hlog_mono (by positivity)
      calc Real.log (1 / ceδ k) / Real.log (1 / ceMaxP k)
        _ = Real.log ((k : ℝ) + 4) / Real.log (1 / ceMaxP k) := by rw [hlog_num]
        _ ≤ Real.log ((k : ℝ) + 4) / (((k : ℝ) + 3) * Real.log ((k : ℝ) + 4)) :=
            div_le_div_of_nonneg_left hlog_k4.le (by positivity) hden_ge
        _ = 1 / ((k : ℝ) + 3) := by field_simp [hlog_k4.ne']
  exact ⟨hp_bds, hp_lim, hlog_lim, fun k ↦ (hp_le_base k).trans_eq (hbase_eq k)⟩

private lemma maxKnockoutCoinSkipPolicy_props (k : ℕ) (x : Fin (k + 2) → ℝ) :
    1 - ceδ k ≤ ∑ a ∈ maxIndices x,
      (maxKnockoutCoinSkipPolicy k).outputProb (maxQueryEnv (ceMaxP k) x) a ∧
    (maxKnockoutCoinSkipPolicy k).ennrealExpectedTotalQueries (maxQueryEnv (ceMaxP k) x) ≠ ⊤ ∧
    (maxKnockoutCoinSkipPolicy k).expectedTotalQueries (maxQueryEnv (ceMaxP k) x) =
      (1 - ceδ k / 2) * (((k + 2 : ℕ) : ℝ) - 1) := by
  obtain ⟨hδ, _, _, _, _, _⟩ := ce_params
  obtain ⟨hp, _, _, hple⟩ := ceMaxP_params
  have hdef : maxKnockoutCoinSkipPolicy k =
      boolCoinPolicy (coinSkipWeight k) (SeqStrategy.pure 0)
        (naiveKnockoutSeq (k + 2) (ceδ k / 2) (ceMaxP k)) := rfl
  have hδ2_pos : 0 < ceδ k / 2 := div_pos (hδ k).left (by norm_num)
  have hδ2_lt : ceδ k / 2 < 1 / 2 := by linarith [(hδ k).right]
  have hp0 : 0 < ceMaxP k := (hp k).left
  have hp12 : ceMaxP k < 1 / 2 := (hp k).right
  have hν := ce_maxEnv hp0.le (hp12.le.trans (by norm_num)) x
  have hn2 : 2 ≤ k + 2 := by omega
  have hK1 : checkBitThreshold ((ceδ k / 2) / (((k + 2 - 1 : ℕ) : ℝ))) (ceMaxP k) = 1 := by
    refine checkBitThreshold_eq_one_of_le hp0 (hple k) ?_
    have hn1 : (1 : ℝ) ≤ ((k + 2 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2 - 1)
    exact (div_le_self hδ2_pos.le hn1).trans_lt hδ2_lt
  have hcb1 : checkBitExpectedQueries ((ceδ k / 2) / (((k + 2 - 1 : ℕ) : ℝ))) (ceMaxP k) = 1 :=
    checkBitExpectedQueries_eq_one_of_threshold_eq_one hp0 hp12 hK1
  obtain ⟨hnk_q_fin, hnk_q_eq⟩ :=
    naiveKnockoutSeq_expectedTotalQueries_eq hn2 hδ2_pos hδ2_lt hp0 hp12 x
  have hnk_q_val : (naiveKnockoutSeq (k + 2) (ceδ k / 2) (ceMaxP k)).expectedTotalQueries
      (maxQueryEnv (ceMaxP k) x) = ((k + 2 : ℕ) : ℝ) - 1 := by
    rw [hnk_q_eq, naiveKnockoutExpectedQueries_def, hcb1, mul_one,
      Nat.cast_sub (by omega : 1 ≤ k + 2), Nat.cast_one]
  obtain ⟨hmix_q_fin, hmix_q_eq⟩ := boolCoinPolicy_expectedTotalQueries_pure (coinSkipWeight k)
    (0 : Fin (k + 2)) (naiveKnockoutSeq (k + 2) (ceδ k / 2) (ceMaxP k))
    (maxQueryEnv (ceMaxP k) x) hnk_q_fin
  rw [← hdef] at hmix_q_fin hmix_q_eq
  have hq_val : (maxKnockoutCoinSkipPolicy k).expectedTotalQueries (maxQueryEnv (ceMaxP k) x) =
      (1 - ceδ k / 2) * (((k + 2 : ℕ) : ℝ) - 1) := by
    rw [hmix_q_eq, hnk_q_val, coinSkipWeight_eq_half_ceδ]
  have hnk_err := naiveKnockoutSeq_sum_maxIndices_ge hn2 hδ2_pos hδ2_lt hp0 hp12 x
  obtain ⟨_, hnk_bd, _⟩ := naiveKnockout_error_and_queries_bounds hn2 hδ2_pos hδ2_lt hp0 hp12
  have hnk_good : 1 - ceδ k / 2 ≤ ∑ a ∈ maxIndices x,
      (naiveKnockoutSeq (k + 2) (ceδ k / 2) (ceMaxP k)).outputProb (maxQueryEnv (ceMaxP k) x) a :=
    by linarith
  have hsum_ge : (1 - (coinSkipWeight k : ℝ)) * ∑ a ∈ maxIndices x,
        (naiveKnockoutSeq (k + 2) (ceδ k / 2) (ceMaxP k)).outputProb
          (maxQueryEnv (ceMaxP k) x) a ≤
      ∑ a ∈ maxIndices x,
        (maxKnockoutCoinSkipPolicy k).outputProb (maxQueryEnv (ceMaxP k) x) a := by
    rw [Finset.mul_sum, hdef]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [boolCoinPolicy_outputProb _ _ _ hν]
    have h0 : 0 ≤ (coinSkipWeight k : ℝ) *
        (SeqStrategy.pure (0 : Fin (k + 2))).outputProb (maxQueryEnv (ceMaxP k) x) a :=
      mul_nonneg (unitInterval.nonneg (coinSkipWeight k)) (SeqStrategy.outputProb_nonneg _ _ _)
    linarith
  have h1w : 0 ≤ 1 - (coinSkipWeight k : ℝ) :=
    sub_nonneg.mpr (unitInterval.le_one (coinSkipWeight k))
  have hmul := mul_le_mul_of_nonneg_left hnk_good h1w
  rw [coinSkipWeight_eq_half_ceδ] at hmul hsum_ge
  have hsq : 1 - ceδ k ≤ (1 - ceδ k / 2) * (1 - ceδ k / 2) := by nlinarith
  exact ⟨hsq.trans (hmul.trans hsum_ge), hmix_q_fin, hq_val⟩

/-- **Asymptotic $n_k \to \infty$, small-$p$, $o(1)$-ratio counterexample to literal
$n_k - 1 \le \mathbb{E}[M]$ and $n_k \le \mathbb{E}[M]$ for noisy $\mathsf{MAX}$**
(Section 5, lines 699, 707): for $n_k = k + 2 \to \infty$, $\delta_k \to 0^+$, $p_k \to 0^+$,
and $\log(1/\delta_k)/\log(1/p_k) \to 0$, `maxKnockoutCoinSkipPolicy k` achieves worst-case
error $\le \delta_k$ (and `maxIndices` mass $\ge 1 - \delta_k$) with exact expected queries
$(1 - \delta_k/2)(n_k - 1) < n_k - 1 < n_k$, matching the sharp `(n_k - 1)(1 - 2\delta_k)`
lower bound. -/
theorem noisyMax_small_p_o_one_literal_n_counterexample_seq :
    let n : ℕ → ℕ := fun k ↦ k + 2
    let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 4)
    let p : ℕ → ℝ := fun k ↦ (1 / (2 * ((k : ℝ) + 4) * ((k : ℝ) + 1))) ^ (k + 3)
    let pol : ∀ k : ℕ, RandSeqPolicy Bool (Fin (n k) × Fin (n k)) (Fin (n k)) :=
      fun k ↦ maxKnockoutCoinSkipPolicy k
    Tendsto n atTop atTop ∧ (∀ k, 0 < δ k ∧ δ k < 1 / 2) ∧ Tendsto δ atTop (nhds 0) ∧
    (∀ k, 0 < p k ∧ p k < 1 / 2) ∧ Tendsto p atTop (nhds 0) ∧
    Tendsto (fun k ↦ Real.log (1 / δ k) / Real.log (1 / p k)) atTop (nhds 0) ∧
    ∀ k (x : Fin (n k) → ℝ),
      1 - δ k ≤ ∑ a ∈ maxIndices x, (pol k).outputProb (maxQueryEnv (p k) x) a ∧
      (Function.Injective x →
        (pol k).errorProb (maxQueryEnv (p k) x) (maxIndex x) ≤ δ k ∧
        ((n k : ℝ) - 1) * (1 - 2 * δ k) ≤
          (pol k).expectedTotalQueries (maxQueryEnv (p k) x)) ∧
      (pol k).ennrealExpectedTotalQueries (maxQueryEnv (p k) x) ≠ ⊤ ∧
      (pol k).expectedTotalQueries (maxQueryEnv (p k) x) =
        (1 - δ k / 2) * ((n k : ℝ) - 1) ∧
      (pol k).expectedTotalQueries (maxQueryEnv (p k) x) < (n k : ℝ) - 1 ∧
      (n k : ℝ) - 1 < (n k : ℝ) := by
  obtain ⟨hδ, hδ_lim, _, _, _, _⟩ := ce_params
  obtain ⟨hp, hp_lim, hlog_lim, _⟩ := ceMaxP_params
  refine ⟨tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩,
    hδ, hδ_lim, hp, hp_lim, hlog_lim, fun k x ↦ ?_⟩
  dsimp only
  let q := maxKnockoutCoinSkipPolicy k
  obtain ⟨hmax, hfin, hq_val⟩ := maxKnockoutCoinSkipPolicy_props k x
  have hp0 : 0 ≤ ceMaxP k := (hp k).left.le
  have hp1 : ceMaxP k ≤ 1 := (hp k).right.le.trans (by norm_num)
  have herr_all : ∀ y : Fin (k + 2) → ℝ, Function.Injective y →
      q.errorProb (maxQueryEnv (ceMaxP k) y) (maxIndex y) ≤ ceδ k := fun y hy ↦
    q.errorProb_le_of_strictMaxIndex_of_sum_maxIndices_ge
      (strictMaxIndex_maxIndex_of_injective hy) (maxKnockoutCoinSkipPolicy_props k y).left
  refine ⟨hmax, fun hx ↦ ⟨herr_all x hx,
    q.noisyMax_small_p_expectedTotalQueries_lower_bound (by omega : 2 ≤ k + 2) hp0 hp1
      herr_all hx hfin⟩, hfin, hq_val, ?_, by linarith⟩
  rw [show (1 / (2 * ((k : ℝ) + 4) * ((k : ℝ) + 1))) ^ (k + 3) = ceMaxP k from rfl, hq_val]
  have hnk1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_add, Nat.cast_ofNat]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hδ2_pos : 0 < ceδ k / 2 := div_pos (hδ k).left (by norm_num)
  nlinarith

end Papers.arxiv_2309_03986
