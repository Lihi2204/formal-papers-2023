module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathima Zarin Faizal, Adway Girish, Manjesh
   Kumar Hanawal, Nikhil Karamchandani, "ICQ: A Quantization Scheme for Best-Arm Identification
   Over Bit-Constrained Channels", arXiv:2305.00528 (v1), https://arxiv.org/abs/2305.00528v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Problem Setup, Batch Schedules, and Midpoint Quantizer

Formalizes the distributed fixed-confidence best-arm identification model, batch pull schedules,
and the $B$-bit uniform midpoint interval quantizer (`enc` / `dec`) from `arXiv:2305.00528v1`
(Sections 3 and 4).

## Main declarations

* `Papers.arxiv_2305_00528.StochasticBandit`: $K$-arm stochastic bandit on a probability space
  `(Ω, P)` with independent bounded `[a, b]` rewards and centered `σ²`-subgaussian MGF bounds.
* `Papers.arxiv_2305_00528.IsSoundBAIStrategy`: fixed-confidence soundness condition
  `P.real {ω | τ ω ≠ ⊤ ∧ J ω ≠ 0} ≤ δ`.
* `Papers.arxiv_2305_00528.cumPulls`, `Papers.arxiv_2305_00528.expBatch`: general and
  exponentially sparse (`t_i = α^i`) batch pull schedules.
* `Papers.arxiv_2305_00528.BitWord`, `Papers.arxiv_2305_00528.icqEnc`,
  `Papers.arxiv_2305_00528.icqDec`: explicit $B$-bit binary codewords and uniform midpoint
  interval encoder/decoder.

## Source correspondence

* `sections/setup.tex`: distributed $K$-arm stochastic bandit,
  $\sigma^2$-subgaussian bounded rewards, suboptimality gaps $\Delta_j$, and fixed-confidence
  soundness.
* `sections/algo.tex` (`\label{sec: algo}`, `pics/quantscheme.tex`): batch schedules and $B$-bit
  uniform midpoint quantization scheme.

## Formalization Notes

None in this module (uses the centered subgaussian moment-generating-function condition of
Lattimore and Szepesvári (2020) cited at `sections/algo.tex:60`, which implies Footnote 1 via
`StochasticBandit.measureReal_abs_reward_sub_armMean_gt_le`).
-/

public section

namespace Papers.arxiv_2305_00528

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u

/-! ### Distributed stochastic multi-armed bandit carrier -/

/-- A $K$-arm stochastic bandit on `(Ω, P)` whose reward samples `reward j t` are jointly
independent across arms and pull indices, identically distributed across pulls for each fixed arm,
pointwise supported in `[a, b]`, and centered `σ²`-subgaussian in moment-generating-function
sense. Arm `0 : Fin K` represents arm $1$ of $\{1, \ldots, K\}$. -/
structure StochasticBandit (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℕ) (a b σ : ℝ) where
  /-- Reward process `reward j t ω` for arm `j` at pull index `t`. -/
  reward : Fin K → ℕ → Ω → ℝ
  /-- Joint independence of all reward samples across arms and pull indices. -/
  indep_rewards : iIndepFun (fun p : Fin K × ℕ ↦ reward p.1 p.2) P
  /-- Identical distribution across pull indices for each fixed arm. -/
  identDistrib_pulls : ∀ (j : Fin K) (t : ℕ), IdentDistrib (reward j t) (reward j 0) P P
  /-- Measurability of every reward sample. -/
  measurable_reward : ∀ (j : Fin K) (t : ℕ), Measurable (reward j t)
  /-- Pointwise support bound in `[a, b]`. -/
  reward_mem_Icc : ∀ (j : Fin K) (t : ℕ) (ω : Ω), reward j t ω ∈ Set.Icc a b
  /-- Centered `σ²`-subgaussian moment-generating-function bound on the first sample of each
  arm. -/
  subgaussian : ∀ j : Fin K,
    HasSubgaussianMGF (fun ω ↦ reward j 0 ω - ∫ ω', reward j 0 ω' ∂P)
      (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P

section BanditAPI

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {K : ℕ} {a b σ : ℝ}

/-- Marginal reward distribution $\nu_j$ of arm `j`. -/
noncomputable def StochasticBandit.armLaw (M : StochasticBandit Ω P K a b σ) (j : Fin K) :
    Measure ℝ :=
  P.map (M.reward j 0)

lemma StochasticBandit.armLaw_def (M : StochasticBandit Ω P K a b σ) (j : Fin K) :
    M.armLaw j = P.map (M.reward j 0) := by
  rfl

/-- Mean reward $\mu_j = \mathbb{E}[r_{j, 0}]$ of arm `j`. -/
noncomputable def StochasticBandit.armMean (M : StochasticBandit Ω P K a b σ) (j : Fin K) : ℝ :=
  ∫ ω, M.reward j 0 ω ∂P

lemma StochasticBandit.armMean_def (M : StochasticBandit Ω P K a b σ) (j : Fin K) :
    M.armMean j = ∫ ω, M.reward j 0 ω ∂P := by
  rfl

/-- Suboptimality gap $\Delta_j = \mu_0 - \mu_j$ relative to arm `0`. -/
noncomputable def StochasticBandit.suboptimalityGap [NeZero K]
    (M : StochasticBandit Ω P K a b σ) (j : Fin K) : ℝ :=
  M.armMean 0 - M.armMean j

lemma StochasticBandit.suboptimalityGap_def [NeZero K]
    (M : StochasticBandit Ω P K a b σ) (j : Fin K) :
    M.suboptimalityGap j = M.armMean 0 - M.armMean j := by
  rfl

@[simp]
lemma StochasticBandit.suboptimalityGap_zero [NeZero K] (M : StochasticBandit Ω P K a b σ) :
    M.suboptimalityGap 0 = 0 := by
  simp [StochasticBandit.suboptimalityGap]

/-- Every pull `t` of arm `j` has expectation equal to `M.armMean j`. -/
theorem StochasticBandit.integral_reward_eq_armMean (M : StochasticBandit Ω P K a b σ)
    (j : Fin K) (t : ℕ) :
    ∫ ω, M.reward j t ω ∂P = M.armMean j :=
  (M.identDistrib_pulls j t).integral_eq

/-- Pulls of a fixed arm `j` form an independent sequence. -/
theorem StochasticBandit.iIndepFun_arm (M : StochasticBandit Ω P K a b σ) (j : Fin K) :
    iIndepFun (M.reward j) P := by
  have hinj : Function.Injective (fun t : ℕ ↦ (j, t)) := fun _ _ h ↦ (Prod.mk.inj h).2
  simpa using M.indep_rewards.precomp hinj

/-- Every pull `t` of arm `j` is centered `σ²`-subgaussian. -/
theorem StochasticBandit.hasSubgaussianMGF_reward (M : StochasticBandit Ω P K a b σ)
    (j : Fin K) (t : ℕ) :
    HasSubgaussianMGF (fun ω ↦ M.reward j t ω - M.armMean j)
      (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P := by
  have hid : IdentDistrib (fun ω ↦ M.reward j 0 ω - M.armMean j)
      (fun ω ↦ M.reward j t ω - M.armMean j) P P :=
    (M.identDistrib_pulls j t).symm.comp (measurable_id.sub measurable_const)
  exact (M.subgaussian j).congr_identDistrib hid

/-- Every reward sample satisfies the two-sided tail inequality from Footnote 1 of the source
setup: $\mathbb{P}(|r_{j,t} - \mu_j| > \varepsilon) \le 2 \exp(-\varepsilon^2 / (2 \sigma^2))$. -/
theorem StochasticBandit.measureReal_abs_reward_sub_armMean_gt_le
    (M : StochasticBandit Ω P K a b σ) (j : Fin K) (t : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε < |M.reward j t ω - M.armMean j|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * σ ^ 2)) := by
  have hsub := M.hasSubgaussianMGF_reward j t
  have hfin : IsFiniteMeasure P :=
    (integrable_const_iff_isFiniteMeasure (c := (1 : ℝ)) one_ne_zero).1
      (by simpa using hsub.integrable_exp_mul 0)
  have hincl : {ω | ε < |M.reward j t ω - M.armMean j|} ⊆
      {ω | ε ≤ |M.reward j t ω - M.armMean j|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    exact le_of_lt hω
  calc
    P.real {ω | ε < |M.reward j t ω - M.armMean j|}
      ≤ P.real {ω | ε ≤ |M.reward j t ω - M.armMean j|} := measureReal_mono hincl
    _ ≤ P.real {ω | ε ≤ M.reward j t ω - M.armMean j} +
          P.real {ω | ε ≤ -(M.reward j t ω - M.armMean j)} :=
        TauCeti.measureReal_le_abs_le_add (f := fun ω ↦ M.reward j t ω - M.armMean j)
    _ ≤ Real.exp (-ε ^ 2 / (2 * σ ^ 2)) + Real.exp (-ε ^ 2 / (2 * σ ^ 2)) :=
        add_le_add (by simpa using hsub.measure_ge_le hε)
          (by simpa using hsub.neg.measure_ge_le hε)
    _ = 2 * Real.exp (-ε ^ 2 / (2 * σ ^ 2)) := by ring

private lemma nonempty_of_isProbabilityMeasure [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact IsProbabilityMeasure.ne_zero P (Subsingleton.elim _ _)

/-- On a probability space with at least one arm, the support bounds satisfy `a ≤ b`. -/
theorem StochasticBandit.lower_le_upper [IsProbabilityMeasure P]
    (M : StochasticBandit Ω P K a b σ) (j : Fin K) : a ≤ b := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (P := P)
  exact (M.reward_mem_Icc j 0 ω₀).1.trans (M.reward_mem_Icc j 0 ω₀).2

/-- Every arm mean lies in the reward support interval `[a, b]`. -/
theorem StochasticBandit.armMean_mem_Icc [IsProbabilityMeasure P]
    (M : StochasticBandit Ω P K a b σ) (j : Fin K) :
    M.armMean j ∈ Set.Icc a b := by
  have hint : Integrable (M.reward j 0) P := by
    refine Integrable.of_mem_Icc a b (M.measurable_reward j 0).aemeasurable ?_
    exact Filter.Eventually.of_forall (M.reward_mem_Icc j 0)
  constructor
  · calc
      a = ∫ _, a ∂P := by simp
      _ ≤ ∫ ω, M.reward j 0 ω ∂P :=
        integral_mono (integrable_const a) hint (fun ω ↦ (M.reward_mem_Icc j 0 ω).1)
  · calc
      ∫ ω, M.reward j 0 ω ∂P ≤ ∫ _, b ∂P :=
        integral_mono hint (integrable_const b) (fun ω ↦ (M.reward_mem_Icc j 0 ω).2)
      _ = b := by simp

/-- Hoeffding constructor: any i.i.d. `[a, b]`-bounded reward family is centered `σ²`-subgaussian
whenever `(b - a) / 2 ≤ σ` and `0 ≤ σ`. -/
def StochasticBandit.ofBounded [IsProbabilityMeasure P]
    (reward : Fin K → ℕ → Ω → ℝ)
    (indep_rewards : iIndepFun (fun p : Fin K × ℕ ↦ reward p.1 p.2) P)
    (identDistrib_pulls : ∀ (j : Fin K) (t : ℕ), IdentDistrib (reward j t) (reward j 0) P P)
    (measurable_reward : ∀ (j : Fin K) (t : ℕ), Measurable (reward j t))
    (reward_mem_Icc : ∀ (j : Fin K) (t : ℕ) (ω : Ω), reward j t ω ∈ Set.Icc a b)
    (hσ_nonneg : 0 ≤ σ) (hσ : (b - a) / 2 ≤ σ) :
    StochasticBandit Ω P K a b σ where
  reward := reward
  indep_rewards := indep_rewards
  identDistrib_pulls := identDistrib_pulls
  measurable_reward := measurable_reward
  reward_mem_Icc := reward_mem_Icc
  subgaussian := fun j ↦ by
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (P := P)
    have hab : a ≤ b := (reward_mem_Icc j 0 ω₀).1.trans (reward_mem_Icc j 0 ω₀).2
    have hbase := hasSubgaussianMGF_of_mem_Icc (μ := P) (a := a) (b := b)
      (measurable_reward j 0).aemeasurable
      (Filter.Eventually.of_forall (reward_mem_Icc j 0))
    set c₀ : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
    set c₁ : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
    have hc : (c₀ : ℝ) ≤ (c₁ : ℝ) := by
      have hnorm : (‖b - a‖₊ : ℝ) = b - a := by
        rw [coe_nnNorm, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
      change ((‖b - a‖₊ : ℝ) / 2) ^ 2 ≤ σ ^ 2
      rw [hnorm]
      nlinarith
    exact ⟨hbase.integrable_exp_mul, fun t ↦ (hbase.mgf_le t).trans <| by
      gcongr⟩

/-- Fixed-confidence best-arm identification soundness: the probability of terminating in finitely
many samples and recommending a suboptimal arm is at most `δ`. -/
def IsSoundBAIStrategy [NeZero K] (P : Measure Ω) (τ : Ω → ℕ∞) (J : Ω → Fin K) (δ : ℝ) : Prop :=
  P.real {ω | τ ω ≠ ⊤ ∧ J ω ≠ 0} ≤ δ

@[simp]
lemma isSoundBAIStrategy_iff [NeZero K] {P : Measure Ω} {τ : Ω → ℕ∞} {J : Ω → Fin K} {δ : ℝ} :
    IsSoundBAIStrategy P τ J δ ↔ P.real {ω | τ ω ≠ ⊤ ∧ J ω ≠ 0} ≤ δ := by
  rfl

lemma isSoundBAIStrategy_def [NeZero K] (P : Measure Ω) (τ : Ω → ℕ∞) (J : Ω → Fin K) (δ : ℝ) :
    IsSoundBAIStrategy P τ J δ = (P.real {ω | τ ω ≠ ⊤ ∧ J ω ≠ 0} ≤ δ) := by
  rfl

end BanditAPI

/-! ### Batch pull schedules -/

/-- Cumulative pulls $t_i = \sum_{m=1}^i b_m$ per active arm through communication round `i`. -/
def cumPulls (batch : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 i, batch m

lemma cumPulls_def (batch : ℕ → ℕ) (i : ℕ) :
    cumPulls batch i = ∑ m ∈ Finset.Icc 1 i, batch m := by
  rfl

@[simp]
lemma cumPulls_zero (batch : ℕ → ℕ) : cumPulls batch 0 = 0 := by
  simp [cumPulls]

lemma cumPulls_succ (batch : ℕ → ℕ) (i : ℕ) :
    cumPulls batch (i + 1) = cumPulls batch i + batch (i + 1) := by
  rw [cumPulls, Finset.sum_Icc_succ_top (Nat.le_add_left 1 i), cumPulls]

lemma cumPulls_mono (batch : ℕ → ℕ) : Monotone (cumPulls batch) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hij)

lemma le_cumPulls_of_pos {batch : ℕ → ℕ} (hb : ∀ m, 1 ≤ m → 1 ≤ batch m) (i : ℕ) :
    i ≤ cumPulls batch i := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [cumPulls_succ]
    have hk := hb (k + 1) (Nat.le_add_left 1 k)
    omega

/-- Exponentially sparse batch sizes achieving $t_i = \alpha^i$ for every round $i \ge 1$. -/
def expBatch (α : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = 1 then α else α ^ i - α ^ (i - 1)

lemma expBatch_def (α i : ℕ) :
    expBatch α i = if i = 0 then 0 else if i = 1 then α else α ^ i - α ^ (i - 1) := by
  rfl

@[simp]
lemma expBatch_zero (α : ℕ) : expBatch α 0 = 0 := by
  rfl

@[simp]
lemma expBatch_one (α : ℕ) : expBatch α 1 = α := by
  rfl

/-- Under `expBatch α` (`1 ≤ α`), cumulative pulls at round `i ≥ 1` equal `α ^ i`. -/
@[simp]
theorem cumPulls_expBatch {α i : ℕ} (hα : 1 ≤ α) (hi : 1 ≤ i) :
    cumPulls (expBatch α) i = α ^ i := by
  induction i with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn
      simp [cumPulls]
    · have hn1 : 1 ≤ n := by omega
      rw [cumPulls_succ, ih hn1]
      have hne0 : n + 1 ≠ 0 := by omega
      have hne1 : n + 1 ≠ 1 := by omega
      simp only [expBatch, hne0, hne1, ↓reduceIte, Nat.add_sub_cancel]
      have hpow : α ^ n ≤ α ^ (n + 1) := Nat.pow_le_pow_right hα (by omega)
      omega

/-- Every active communication round `i ≥ 1` in `expBatch α` (`1 < α`) pulls at least once. -/
theorem one_le_expBatch {α i : ℕ} (hα : 1 < α) (hi : 1 ≤ i) : 1 ≤ expBatch α i := by
  by_cases hi1 : i = 1
  · subst hi1
    simp
    omega
  · have hi0 : i ≠ 0 := by omega
    simp only [expBatch, hi0, hi1, ↓reduceIte]
    have hlt : α ^ (i - 1) < α ^ i := by
      have hexp : i - 1 < i := by omega
      exact (Nat.pow_lt_pow_iff_right hα).2 hexp
    omega

/-! ### Explicit $B$-bit uniform midpoint quantizer (`enc` and `dec`) -/

/-- A $B$-bit binary codeword transmitted from an agent to the central learner. -/
abbrev BitWord (B : ℕ) : Type := Fin B → Bool

/-- Big-endian natural-number value of a $B$-bit codeword (`000 ↦ 0`, ..., `111 ↦ 7`). -/
def bitWordVal : ∀ {B : ℕ}, BitWord B → ℕ
  | 0, _ => 0
  | B + 1, s => (if s 0 then 2 ^ B else 0) + bitWordVal (fun r : Fin B ↦ s r.succ)

lemma bitWordVal_lt_two_pow : ∀ {B : ℕ} (s : BitWord B), bitWordVal s < 2 ^ B
  | 0, _ => by simp [bitWordVal]
  | B + 1, s => by
    have ih := bitWordVal_lt_two_pow (fun r : Fin B ↦ s r.succ)
    simp only [bitWordVal, pow_succ]
    split_ifs <;> omega

/-- Bijection from $B$-bit codewords to bin indices `Fin (2 ^ B)`. -/
def bitWordToIndex (B : ℕ) (s : BitWord B) : Fin (2 ^ B) :=
  ⟨bitWordVal s, bitWordVal_lt_two_pow s⟩

lemma bitWordToIndex_def (B : ℕ) (s : BitWord B) :
    bitWordToIndex B s = ⟨bitWordVal s, bitWordVal_lt_two_pow s⟩ := by
  rfl

/-- Inverse map encoding a bin index `k : Fin (2 ^ B)` as its big-endian $B$-bit codeword. -/
def indexToBitWord : ∀ (B : ℕ), Fin (2 ^ B) → BitWord B
  | 0, _, r => r.elim0
  | B + 1, k, r =>
    Fin.cases (decide (2 ^ B ≤ k.val))
      (fun r' ↦ indexToBitWord B ⟨k.val % 2 ^ B, Nat.mod_lt _ (Nat.two_pow_pos B)⟩ r') r

@[simp]
theorem bitWordToIndex_indexToBitWord : ∀ (B : ℕ) (k : Fin (2 ^ B)),
    bitWordToIndex B (indexToBitWord B k) = k
  | 0, ⟨k, hk⟩ => by
    ext
    simp only [bitWordToIndex, bitWordVal]
    omega
  | B + 1, ⟨k, hk⟩ => by
    ext
    simp only [bitWordToIndex, bitWordVal, indexToBitWord, Fin.cases_zero, Fin.cases_succ]
    have ih := congr_arg Fin.val
      (bitWordToIndex_indexToBitWord B ⟨k % 2 ^ B, Nat.mod_lt _ (Nat.two_pow_pos B)⟩)
    simp only [bitWordToIndex] at ih
    rw [ih]
    have hk2 : k < 2 * 2 ^ B := by
      have : 2 ^ (B + 1) = 2 * 2 ^ B := by ring
      omega
    by_cases hge : 2 ^ B ≤ k
    · simp only [decide_eq_true hge, ↓reduceIte]
      have hmod : k % 2 ^ B = k - 2 ^ B := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact Nat.mod_eq_of_lt (by omega)

@[simp]
theorem indexToBitWord_bitWordToIndex : ∀ (B : ℕ) (s : BitWord B),
    indexToBitWord B (bitWordToIndex B s) = s
  | 0, s => funext fun r ↦ r.elim0
  | B + 1, s => by
    funext r
    refine Fin.cases ?_ ?_ r
    · simp only [indexToBitWord, Fin.cases_zero, bitWordToIndex, bitWordVal]
      have hlt := bitWordVal_lt_two_pow (fun r' : Fin B ↦ s r'.succ)
      by_cases hs0 : s 0 = true
      · simp [hs0]
      · simp only [Bool.not_eq_true] at hs0
        simp [hs0]
        omega
    · intro r'
      simp only [indexToBitWord, Fin.cases_succ, bitWordToIndex, bitWordVal]
      have hlt := bitWordVal_lt_two_pow (fun q : Fin B ↦ s q.succ)
      have hmod : ((if s 0 then 2 ^ B else 0) + bitWordVal (fun q : Fin B ↦ s q.succ)) % 2 ^ B =
          bitWordVal (fun q : Fin B ↦ s q.succ) := by
        split_ifs
        · rw [Nat.add_comm, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt hlt
        · simpa using Nat.mod_eq_of_lt hlt
      have heq : (⟨((if s 0 then 2 ^ B else 0) +
          bitWordVal (fun q : Fin B ↦ s q.succ)) % 2 ^ B,
          Nat.mod_lt _ (Nat.two_pow_pos B)⟩ : Fin (2 ^ B)) =
          bitWordToIndex B (fun q : Fin B ↦ s q.succ) := by
        ext
        exact hmod
      rw [heq, indexToBitWord_bitWordToIndex B]

/-- Midpoint $\alpha + (k + \tfrac{1}{2}) \frac{\beta - \alpha}{2^B}$ of the $k$-th quantization
bin on $[\alpha, \beta]$. -/
noncomputable def binMidpoint (B : ℕ) (α β : ℝ) (k : Fin (2 ^ B)) : ℝ :=
  α + ((k.val : ℝ) + 1 / 2) * ((β - α) / (2 ^ B : ℝ))

lemma binMidpoint_def (B : ℕ) (α β : ℝ) (k : Fin (2 ^ B)) :
    binMidpoint B α β k = α + ((k.val : ℝ) + 1 / 2) * ((β - α) / (2 ^ B : ℝ)) := by
  rfl

/-- Clamped bin index selecting the nearest bin midpoint to `x` on `[α, β]`. -/
noncomputable def icqBinIndex (x : ℝ) (B : ℕ) (α β : ℝ) : Fin (2 ^ B) :=
  if α < β then
    let raw : ℤ := ⌊(x - α) / ((β - α) / (2 ^ B : ℝ))⌋
    let clamped : ℤ := min (max raw 0) ((2 ^ B : ℤ) - 1)
    ⟨clamped.toNat, by
      have hpos : (0 : ℤ) < (2 ^ B : ℤ) := by positivity
      have hle : clamped ≤ (2 ^ B : ℤ) - 1 := min_le_right _ _
      have hnn : 0 ≤ clamped := le_min (le_max_right _ _) (by omega)
      zify [hnn]
      omega⟩
  else
    ⟨0, Nat.two_pow_pos B⟩

lemma icqBinIndex_def (x : ℝ) (B : ℕ) (α β : ℝ) :
    icqBinIndex x B α β =
      if α < β then
        let raw : ℤ := ⌊(x - α) / ((β - α) / (2 ^ B : ℝ))⌋
        let clamped : ℤ := min (max raw 0) ((2 ^ B : ℤ) - 1)
        ⟨clamped.toNat, by
          have hpos : (0 : ℤ) < (2 ^ B : ℤ) := by positivity
          have hle : clamped ≤ (2 ^ B : ℤ) - 1 := min_le_right _ _
          have hnn : 0 ≤ clamped := le_min (le_max_right _ _) (by omega)
          zify [hnn]
          omega⟩
      else ⟨0, Nat.two_pow_pos B⟩ := by
  rfl

/-- Encoder $\mathsf{enc}(x, B, [\alpha, \beta])$ returning the $B$-bit codeword of the nearest bin
midpoint on $[\alpha, \beta]$. -/
noncomputable def icqEnc (x : ℝ) (B : ℕ) (α β : ℝ) : BitWord B :=
  indexToBitWord B (icqBinIndex x B α β)

lemma icqEnc_def (x : ℝ) (B : ℕ) (α β : ℝ) :
    icqEnc x B α β = indexToBitWord B (icqBinIndex x B α β) := by
  rfl

/-- Decoder $\mathsf{dec}(\mathbf{s}, B, [\alpha, \beta])$ returning the midpoint in
$[\alpha, \beta]$ associated with the $B$-bit codeword `s`. -/
noncomputable def icqDec (B : ℕ) (s : BitWord B) (α β : ℝ) : ℝ :=
  binMidpoint B α β (bitWordToIndex B s)

lemma icqDec_def (B : ℕ) (s : BitWord B) (α β : ℝ) :
    icqDec B s α β = binMidpoint B α β (bitWordToIndex B s) := by
  rfl

@[simp]
lemma icqDec_icqEnc (x : ℝ) (B : ℕ) (α β : ℝ) :
    icqDec B (icqEnc x B α β) α β = binMidpoint B α β (icqBinIndex x B α β) := by
  simp [icqDec, icqEnc]

end Papers.arxiv_2305_00528
