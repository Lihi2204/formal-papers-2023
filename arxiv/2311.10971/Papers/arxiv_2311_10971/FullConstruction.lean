module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Gidney, "Tetrationally Compact
   Entanglement Purification", arXiv:2311.10971, https://arxiv.org/abs/2311.10971. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10971.BiasStages
public import CslibFrontier.Foundations.Data.Nat.LogStar
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Full Construction, 10-Stage Benchmark, and `O(log*(1/ε))` Space Complexity

Formalization of Section 2.7 ("Full Construction", `main.tex:594-649`), the Abstract
(`main.tex:114-119`), the Introduction (`main.tex:142-155`), and the Conclusion
(`main.tex:651-656`) of Craig Gidney, *Tetrationally Compact Entanglement Purification*
(`arXiv:2311.10971`). The time-complexity analysis (refutation of the claimed `Õ(log(1/ε))` bound
and proof of the sharp `Õ((log(1/ε))²)` upper bound) is in `Papers.arxiv_2311_10971.TimeComplexity`.

## Main definitions

* `Papers.arxiv_2311_10971.StageSpec`: specification of a single purification stage (unboosted
  rep code, bias-boosting stage, or bias-busting stage), each using 1 qubit of storage.
* `Papers.arxiv_2311_10971.evalProtocol`, `storageQubits`, `idealChannelUses`,
  `expectedChannelUses`, `sumFailProbs`: exact post-selected output, qubit storage count,
  discard-free channel uses, expected channel uses with retries, and cumulative discard sum.
* `Papers.arxiv_2311_10971.initialOneThird`, `bootstrapStages`, `eightStagePrefix`,
  `tenStageProtocol`: the concrete 10-stage / 11-qubit protocol of Figure 4 (`main.tex:617-649`)
  and Abstract (`main.tex:118`).
* `Papers.arxiv_2311_10971.altRoundStages`, `altErrSeq`, `altStagesSeq`: alternating
  Bias-Boosting + Bias-Busting rounds (`main.tex:601-607`).

## Main results

* `channel_uses_lower_bound`: `Ω(log(1/ε))` lower bound on noisy channel uses (`main.tex:143-145`).
* `bootstrap_ratios_lt_one_thousandth`: the 6-stage bootstrap sequence turns infidelity `1/3` into
  all error ratios `< 0.1%` (`main.tex:597-599`).
* `tenStage_purifies_one_third_to_tetration`: the 10-stage / 11-qubit protocol purifies infidelity
  `1/3` to infidelity `< 10^(-10^28) < 10^(-10^27)` with stage 9 and 10 discard rates `< 1%`
  (`main.tex:118`, Figure 4 `main.tex:617-649`).
* `oneAlternation_infidelity_le_exp`, `twoAlternations_infidelity_le`: error reduction to
  `exp(-a^(-1/3))` in one alternation and below `exp(-1/a)` in two alternations
  (`main.tex:603-604`).
* `space_complexity_logStar` and `discard_sum_uniformly_bounded`: reaching any target infidelity
  `ε > 0` from infidelity `1/3` requires at most `4 * Nat.logStar ⌈1 / ε⌉₊ + 9` qubits of storage
  (`O(log*(1/ε))`, `main.tex:116, 152, 606-607, 655`) with uniformly bounded discard sum
  (`main.tex:610-611`).
-/

public section

namespace Papers.arxiv_2311_10971

/-! ### Staged & Boosted Protocol Model -/

/-- A single stage in a staged and boosted distance-2 repetition-code purification protocol.
Each stage requires `1` qubit of noiseless storage (`main.tex:357, 606`). -/
inductive StageSpec : Type
  /-- Unboosted stage combining two copies of the previous stage's output in basis `B`. -/
  | unboosted (B : RepBasis)
  /-- Bias-boosting stage performing `reps` sequential `Y`-boosts (`reps + 1` inputs/attempt). -/
  | biasBoost (reps : ℕ)
  /-- Bias-busting stage performing `pairs` alternating `XZ`-boost pairs (`2*pairs + 1` inputs). -/
  | biasBust (pairs : ℕ)
  deriving DecidableEq, Repr

/-- Post-selected output state of a single stage given input state `u`. -/
def StageSpec.eval (u : PosOdds) : StageSpec → PosOdds
  | .unboosted B => stageStep B u
  | .biasBoost reps => biasBoostIter u u reps
  | .biasBust pairs => biasBustIter u u pairs

@[simp] theorem StageSpec.eval_unboosted (u : PosOdds) (B : RepBasis) :
    (StageSpec.unboosted B).eval u = stageStep B u := by rw [StageSpec.eval]

@[simp] theorem StageSpec.eval_biasBoost (u : PosOdds) (reps : ℕ) :
    (StageSpec.biasBoost reps).eval u = biasBoostIter u u reps := by rw [StageSpec.eval]

@[simp] theorem StageSpec.eval_biasBust (u : PosOdds) (pairs : ℕ) :
    (StageSpec.biasBust pairs).eval u = biasBustIter u u pairs := by rw [StageSpec.eval]

/-- Exact discard probability of a single attempt of stage `s` on input state `u`. -/
noncomputable def StageSpec.failProb (u : PosOdds) : StageSpec → ℝ
  | .unboosted B => discardProb B u.toOddsVec u.toOddsVec
  | .biasBoost reps => biasBoostFailProb u u reps
  | .biasBust pairs => biasBustFailProb u u pairs

@[simp] theorem StageSpec.failProb_unboosted (u : PosOdds) (B : RepBasis) :
    (StageSpec.unboosted B).failProb u = discardProb B u.toOddsVec u.toOddsVec := by
  rw [StageSpec.failProb]

@[simp] theorem StageSpec.failProb_biasBoost (u : PosOdds) (reps : ℕ) :
    (StageSpec.biasBoost reps).failProb u = biasBoostFailProb u u reps := by
  rw [StageSpec.failProb]

@[simp] theorem StageSpec.failProb_biasBust (u : PosOdds) (pairs : ℕ) :
    (StageSpec.biasBust pairs).failProb u = biasBustFailProb u u pairs := by
  rw [StageSpec.failProb]

/-- Number of input pairs consumed per attempt of stage `s` (discard-free fan-in). -/
@[expose] def StageSpec.fanIn : StageSpec → ℕ
  | .unboosted _ => 2
  | .biasBoost reps => reps + 1
  | .biasBust pairs => 2 * pairs + 1

@[simp] theorem StageSpec.fanIn_unboosted (B : RepBasis) :
    (StageSpec.unboosted B).fanIn = 2 := by rw [StageSpec.fanIn]

@[simp] theorem StageSpec.fanIn_biasBoost (reps : ℕ) :
    (StageSpec.biasBoost reps).fanIn = reps + 1 := by rw [StageSpec.fanIn]

@[simp] theorem StageSpec.fanIn_biasBust (pairs : ℕ) :
    (StageSpec.biasBust pairs).fanIn = 2 * pairs + 1 := by rw [StageSpec.fanIn]

theorem StageSpec.failProb_nonneg (u : PosOdds) (s : StageSpec) : 0 ≤ s.failProb u := by
  cases s with
  | unboosted B => exact discardProb_nonneg B u.toOddsVec u.toOddsVec
  | biasBoost reps => exact biasBoostFailProb_nonneg u u reps
  | biasBust pairs => exact biasBustFailProb_nonneg u u pairs

theorem StageSpec.failProb_lt_one (u : PosOdds) (s : StageSpec) : s.failProb u < 1 := by
  cases s with
  | unboosted B => exact discardProb_lt_one_of_w_pos B u.w_pos u.w_pos
  | biasBoost reps => exact biasBoostFailProb_lt_one u u reps
  | biasBust pairs => exact biasBustFailProb_lt_one u u pairs

theorem StageSpec.fanIn_pos (s : StageSpec) : 0 < s.fanIn := by
  cases s <;> simp [StageSpec.fanIn]

/-- Post-selected output state of a sequential list of stages starting from `u₀`. -/
def evalProtocol (u₀ : PosOdds) (stages : List StageSpec) : PosOdds :=
  stages.foldl StageSpec.eval u₀

@[simp] theorem evalProtocol_nil (u₀ : PosOdds) : evalProtocol u₀ [] = u₀ := by
  rw [evalProtocol, List.foldl_nil]

@[simp] theorem evalProtocol_cons (u₀ : PosOdds) (s : StageSpec) (rest : List StageSpec) :
    evalProtocol u₀ (s :: rest) = evalProtocol (s.eval u₀) rest := by
  rw [evalProtocol, List.foldl_cons, evalProtocol]

theorem evalProtocol_append (u₀ : PosOdds) (s₁ s₂ : List StageSpec) :
    evalProtocol u₀ (s₁ ++ s₂) = evalProtocol (evalProtocol u₀ s₁) s₂ := by
  rw [evalProtocol, List.foldl_append, evalProtocol, evalProtocol]

/-- Storage space in qubits for a sequence of stages: 1 storage qubit per stage plus 1 qubit for
the active/output pair (`main.tex:118, 357, 606`). -/
@[expose] def storageQubits (stages : List StageSpec) : ℕ :=
  stages.length + 1

theorem storageQubits_eq_length_add_one (stages : List StageSpec) :
    storageQubits stages = stages.length + 1 := by
  rw [storageQubits]

/-- Ideal (discard-free) number of raw channel uses consumed per output pair. -/
def idealChannelUses : List StageSpec → ℕ
  | [] => 1
  | s :: rest => s.fanIn * idealChannelUses rest

@[simp] theorem idealChannelUses_nil : idealChannelUses [] = 1 := by rw [idealChannelUses]

@[simp] theorem idealChannelUses_cons (s : StageSpec) (rest : List StageSpec) :
    idealChannelUses (s :: rest) = s.fanIn * idealChannelUses rest := by rw [idealChannelUses]

theorem idealChannelUses_append (s₁ s₂ : List StageSpec) :
    idealChannelUses (s₁ ++ s₂) = idealChannelUses s₁ * idealChannelUses s₂ := by
  induction s₁ with
  | nil => simp [idealChannelUses]
  | cons s rest ih => simp [idealChannelUses, ih, mul_assoc]

theorem idealChannelUses_pos (stages : List StageSpec) : 0 < idealChannelUses stages := by
  induction stages with
  | nil => exact Nat.one_pos
  | cons s rest ih => exact Nat.mul_pos s.fanIn_pos ih

/-- Exact expected number of raw noisy EPR pairs consumed per successful output pair, accounting
for geometric retry overhead `1 / (1 - failProb)` at every stage. -/
noncomputable def expectedChannelUses (u₀ : PosOdds) : List StageSpec → ℝ
  | [] => 1
  | s :: rest =>
      ((s.fanIn : ℝ) / (1 - s.failProb u₀)) * expectedChannelUses (s.eval u₀) rest

@[simp] theorem expectedChannelUses_nil (u₀ : PosOdds) : expectedChannelUses u₀ [] = 1 := by
  rw [expectedChannelUses]

@[simp] theorem expectedChannelUses_cons (u₀ : PosOdds) (s : StageSpec) (rest : List StageSpec) :
    expectedChannelUses u₀ (s :: rest) =
      ((s.fanIn : ℝ) / (1 - s.failProb u₀)) * expectedChannelUses (s.eval u₀) rest := by
  rw [expectedChannelUses]

theorem expectedChannelUses_append (u₀ : PosOdds) (s₁ s₂ : List StageSpec) :
    expectedChannelUses u₀ (s₁ ++ s₂) =
      expectedChannelUses u₀ s₁ * expectedChannelUses (evalProtocol u₀ s₁) s₂ := by
  induction s₁ generalizing u₀ with
  | nil => simp [expectedChannelUses]
  | cons s rest ih =>
    simp only [List.cons_append, expectedChannelUses, evalProtocol_cons, ih]
    ring

/-- Expected channel uses (with retries) always dominate ideal (discard-free) channel uses. -/
theorem idealChannelUses_le_expectedChannelUses (u₀ : PosOdds) (stages : List StageSpec) :
    (idealChannelUses stages : ℝ) ≤ expectedChannelUses u₀ stages := by
  induction stages generalizing u₀ with
  | nil => simp [idealChannelUses, expectedChannelUses]
  | cons s rest ih =>
    simp only [idealChannelUses, expectedChannelUses, Nat.cast_mul]
    have h1m_pos : 0 < 1 - s.failProb u₀ := by linarith [s.failProb_lt_one u₀]
    have h1m_le : 1 - s.failProb u₀ ≤ 1 := by linarith [s.failProb_nonneg u₀]
    have hfan_nn : (0 : ℝ) ≤ (s.fanIn : ℝ) := Nat.cast_nonneg _
    have hstep : (s.fanIn : ℝ) ≤ (s.fanIn : ℝ) / (1 - s.failProb u₀) := by
      rw [le_div_iff₀ h1m_pos]
      nlinarith
    exact mul_le_mul hstep (ih (s.eval u₀)) (Nat.cast_nonneg _)
      (div_nonneg hfan_nn (le_of_lt h1m_pos))

theorem expectedChannelUses_pos (u₀ : PosOdds) (stages : List StageSpec) :
    0 < expectedChannelUses u₀ stages :=
  lt_of_lt_of_le (by exact_mod_cast idealChannelUses_pos stages)
    (idealChannelUses_le_expectedChannelUses u₀ stages)

/-- Sum of per-stage discard probabilities across a protocol (`main.tex:610-611`). -/
noncomputable def sumFailProbs (u₀ : PosOdds) : List StageSpec → ℝ
  | [] => 0
  | s :: rest => s.failProb u₀ + sumFailProbs (s.eval u₀) rest

@[simp] theorem sumFailProbs_nil (u₀ : PosOdds) : sumFailProbs u₀ [] = 0 := by
  rw [sumFailProbs]

@[simp] theorem sumFailProbs_cons (u₀ : PosOdds) (s : StageSpec) (rest : List StageSpec) :
    sumFailProbs u₀ (s :: rest) = s.failProb u₀ + sumFailProbs (s.eval u₀) rest := by
  rw [sumFailProbs]

theorem sumFailProbs_nonneg (u₀ : PosOdds) (stages : List StageSpec) :
    0 ≤ sumFailProbs u₀ stages := by
  induction stages generalizing u₀ with
  | nil => simp [sumFailProbs_nil]
  | cons s rest ih =>
    rw [sumFailProbs_cons]
    exact add_nonneg (s.failProb_nonneg u₀) (ih (s.eval u₀))

theorem sumFailProbs_append (u₀ : PosOdds) (s₁ s₂ : List StageSpec) :
    sumFailProbs u₀ (s₁ ++ s₂) = sumFailProbs u₀ s₁ + sumFailProbs (evalProtocol u₀ s₁) s₂ := by
  induction s₁ generalizing u₀ with
  | nil => simp [sumFailProbs]
  | cons s rest ih => simp only [List.cons_append, sumFailProbs, evalProtocol_cons, ih]; ring

/-- Elementary retry-overhead bound: if `∑_j p_j ≤ s ≤ 1/2` (with each `p_j ≥ 0`), then
`expectedChannelUses ≤ idealChannelUses / (1 - s)` (`main.tex:610-611`). -/
theorem expectedChannelUses_le_of_sumFailProbs (u₀ : PosOdds) (stages : List StageSpec)
    (hsum : sumFailProbs u₀ stages < 1) :
    expectedChannelUses u₀ stages ≤
      (idealChannelUses stages : ℝ) / (1 - sumFailProbs u₀ stages) := by
  -- Prove the equivalent survival-product lower bound `1 - sumFailProbs ≤ ∏ (1 - p_j)`.
  have hprod : ∀ (v : PosOdds) (l : List StageSpec),
      1 - sumFailProbs v l ≤ (idealChannelUses l : ℝ) / expectedChannelUses v l := by
    intro v l
    induction l generalizing v with
    | nil => simp [sumFailProbs, idealChannelUses, expectedChannelUses]
    | cons s rest ih =>
      simp only [sumFailProbs, idealChannelUses, expectedChannelUses, Nat.cast_mul]
      have hfan_ne : (s.fanIn : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt s.fanIn_pos)
      have h1p : 0 < 1 - s.failProb v := by linarith [s.failProb_lt_one v]
      have hexp_pos : 0 < expectedChannelUses (s.eval v) rest :=
        lt_of_lt_of_le (by exact_mod_cast idealChannelUses_pos rest)
          (idealChannelUses_le_expectedChannelUses (s.eval v) rest)
      have hsimp :
          (s.fanIn : ℝ) * (idealChannelUses rest : ℝ) /
            ((s.fanIn : ℝ) / (1 - s.failProb v) * expectedChannelUses (s.eval v) rest) =
          (1 - s.failProb v) *
            ((idealChannelUses rest : ℝ) / expectedChannelUses (s.eval v) rest) := by
        field_simp [hfan_ne, ne_of_gt h1p, ne_of_gt hexp_pos]
      rw [hsimp]
      have hih := ih (s.eval v)
      have h1 : (1 - s.failProb v) * (1 - sumFailProbs (s.eval v) rest) ≤
          (1 - s.failProb v) *
            ((idealChannelUses rest : ℝ) / expectedChannelUses (s.eval v) rest) :=
        mul_le_mul_of_nonneg_left hih (le_of_lt h1p)
      have hsum_nn : 0 ≤ sumFailProbs (s.eval v) rest := sumFailProbs_nonneg (s.eval v) rest
      nlinarith [s.failProb_nonneg v]
  have h1 := hprod u₀ stages
  have hexp_pos : 0 < expectedChannelUses u₀ stages :=
    lt_of_lt_of_le (by exact_mod_cast idealChannelUses_pos stages)
      (idealChannelUses_le_expectedChannelUses u₀ stages)
  have hden_pos : 0 < 1 - sumFailProbs u₀ stages := by linarith
  rw [le_div_iff₀ hexp_pos] at h1
  rw [le_div_iff₀ hden_pos]
  linarith

/-! ### Introduction Lower Bound on Noisy Channel Uses (`main.tex:143-145`) -/

/-- Time complexity lower bound (`main.tex:143-145`): if each shared EPR pair independently suffers
an error with probability `p ∈ (0, 1)` and fewer than `log(1/ε) / log(1/p)` pairs are shared, then
the probability `p ^ m` that every physical pair is corrupted strictly exceeds `ε`. -/
theorem channel_uses_lower_bound {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε0 : 0 < ε)
    {m : ℕ} (hm : (m : ℝ) < Real.log (1 / ε) / Real.log (1 / p)) :
    ε < p ^ m := by
  have h1p : 1 < 1 / p := (one_lt_div hp0).2 hp1
  have hlogp_pos : 0 < Real.log (1 / p) := Real.log_pos h1p
  have hmul : (m : ℝ) * Real.log (1 / p) < Real.log (1 / ε) := (lt_div_iff₀ hlogp_pos).1 hm
  rw [← Real.log_lt_log_iff hε0 (pow_pos hp0 m), Real.log_pow]
  rw [one_div, Real.log_inv, one_div, Real.log_inv] at hmul
  linarith

/-! ### Bootstrap Sequence & Concrete 10-Stage / 11-Qubit Theorem (`main.tex:118, 596-649`) -/

/-- Initial depolarizing EPR pair `[1, 1/6, 1/6, 1/6]` of infidelity `1/3` (`main.tex:118, 621`). -/
noncomputable def initialOneThird : PosOdds :=
  PosOdds.depolarizing (1 / 6) (by norm_num)

theorem initialOneThird_infidelity : initialOneThird.infidelity = 1 / 3 := by
  rw [OddsVec.infidelity_eq, OddsVec.total_eq]
  simp [initialOneThird]
  norm_num

theorem initialOneThird_coords_pos :
    0 < initialOneThird.x ∧ 0 < initialOneThird.y ∧ 0 < initialOneThird.z := by
  simp [initialOneThird]

/-- The 6-stage unboosted bootstrap sequence `X → Y → X → Y → Z → X`
(`main.tex:597-599, 622-633`). -/
def bootstrapStages : List StageSpec :=
  [.unboosted .X, .unboosted .Y, .unboosted .X, .unboosted .Y, .unboosted .Z, .unboosted .X]

private theorem stageStep_X_bounds {u : PosOdds} {x y z : ℝ}
    (hx : u.xRatio ≤ x) (hy : u.yRatio ≤ y) (hz : u.zRatio ≤ z) :
    (stageStep .X u).xRatio ≤ 2 * x ∧
    (stageStep .X u).yRatio ≤ y ^ 2 + z ^ 2 ∧
    (stageStep .X u).zRatio ≤ 2 * y * z := by
  have ⟨hx', hy', hz'⟩ := distill_X_ratio_bounds u u
  rw [stageStep_eq_distill]
  exact ⟨by linarith, by nlinarith [u.yRatio_nonneg, u.zRatio_nonneg],
    by nlinarith [u.yRatio_nonneg, u.zRatio_nonneg]⟩

private theorem stageStep_Y_bounds {u : PosOdds} {x y z : ℝ}
    (hx : u.xRatio ≤ x) (hy : u.yRatio ≤ y) (hz : u.zRatio ≤ z) :
    (stageStep .Y u).xRatio ≤ 2 * x * z ∧
    (stageStep .Y u).yRatio ≤ 2 * y ∧
    (stageStep .Y u).zRatio ≤ x ^ 2 + z ^ 2 := by
  have ⟨hx', hy', hz'⟩ := distill_Y_ratio_bounds u u
  rw [stageStep_eq_distill]
  exact ⟨by nlinarith [u.xRatio_nonneg, u.zRatio_nonneg], by linarith,
    by nlinarith [u.xRatio_nonneg, u.zRatio_nonneg]⟩

private theorem stageStep_Z_bounds {u : PosOdds} {x y z : ℝ}
    (hx : u.xRatio ≤ x) (hy : u.yRatio ≤ y) (hz : u.zRatio ≤ z) :
    (stageStep .Z u).xRatio ≤ 2 * x * y ∧
    (stageStep .Z u).yRatio ≤ x ^ 2 + y ^ 2 ∧
    (stageStep .Z u).zRatio ≤ 2 * z := by
  have ⟨hx', hy', hz'⟩ := distill_Z_ratio_bounds u u
  rw [stageStep_eq_distill]
  exact ⟨by nlinarith [u.xRatio_nonneg, u.yRatio_nonneg],
    by nlinarith [u.xRatio_nonneg, u.yRatio_nonneg], by linarith⟩

/-- Stage-by-stage verification that the 6 bootstrap stages reduce infidelity `1/3` to
`x/w ≤ 1/1100`, `y/w ≤ 1/5000`, `z/w ≤ 1/11000` (all strictly below `0.1%`, `main.tex:599`). -/
theorem bootstrap_ratios_lt_one_thousandth :
    let u₆ := evalProtocol initialOneThird bootstrapStages
    u₆.xRatio ≤ 1 / 1100 ∧ u₆.yRatio ≤ 1 / 5000 ∧ u₆.zRatio ≤ 1 / 11000 := by
  have h0x : initialOneThird.xRatio ≤ 1 / 6 := by rw [OddsVec.xRatio_eq]; simp [initialOneThird]
  have h0y : initialOneThird.yRatio ≤ 1 / 6 := by rw [OddsVec.yRatio_eq]; simp [initialOneThird]
  have h0z : initialOneThird.zRatio ≤ 1 / 6 := by rw [OddsVec.zRatio_eq]; simp [initialOneThird]
  have ⟨h1x, h1y, h1z⟩ := stageStep_X_bounds h0x h0y h0z
  have h1x' : (stageStep .X initialOneThird).xRatio ≤ 1 / 3 := le_trans h1x (by norm_num)
  have h1y' : (stageStep .X initialOneThird).yRatio ≤ 1 / 18 := le_trans h1y (by norm_num)
  have h1z' : (stageStep .X initialOneThird).zRatio ≤ 1 / 18 := le_trans h1z (by norm_num)
  have ⟨h2x, h2y, h2z⟩ := stageStep_Y_bounds h1x' h1y' h1z'
  have h2x' : (stageStep .Y _).xRatio ≤ 1 / 27 := le_trans h2x (by norm_num)
  have h2y' : (stageStep .Y _).yRatio ≤ 1 / 9 := le_trans h2y (by norm_num)
  have h2z' : (stageStep .Y _).zRatio ≤ 7 / 60 := le_trans h2z (by norm_num)
  have ⟨h3x, h3y, h3z⟩ := stageStep_X_bounds h2x' h2y' h2z'
  have h3x' : (stageStep .X _).xRatio ≤ 2 / 27 := le_trans h3x (by norm_num)
  have h3y' : (stageStep .X _).yRatio ≤ 1 / 38 := le_trans h3y (by norm_num)
  have h3z' : (stageStep .X _).zRatio ≤ 1 / 38 := le_trans h3z (by norm_num)
  have ⟨h4x, h4y, h4z⟩ := stageStep_Y_bounds h3x' h3y' h3z'
  have h4x' : (stageStep .Y _).xRatio ≤ 1 / 250 := le_trans h4x (by norm_num)
  have h4y' : (stageStep .Y _).yRatio ≤ 1 / 19 := le_trans h4y (by norm_num)
  have h4z' : (stageStep .Y _).zRatio ≤ 1 / 150 := le_trans h4z (by norm_num)
  have ⟨h5x, h5y, h5z⟩ := stageStep_Z_bounds h4x' h4y' h4z'
  have h5x' : (stageStep .Z _).xRatio ≤ 1 / 2200 := le_trans h5x (by norm_num)
  have h5y' : (stageStep .Z _).yRatio ≤ 1 / 300 := le_trans h5y (by norm_num)
  have h5z' : (stageStep .Z _).zRatio ≤ 1 / 75 := le_trans h5z (by norm_num)
  have ⟨h6x, h6y, h6z⟩ := stageStep_X_bounds h5x' h5y' h5z'
  have h6x' : (stageStep .X _).xRatio ≤ 1 / 1100 := le_trans h6x (by norm_num)
  have h6y' : (stageStep .X _).yRatio ≤ 1 / 5000 := le_trans h6y (by norm_num)
  have h6z' : (stageStep .X _).zRatio ≤ 1 / 11000 := le_trans h6z (by norm_num)
  have heq : evalProtocol initialOneThird bootstrapStages =
      stageStep .X (stageStep .Z (stageStep .Y (stageStep .X
        (stageStep .Y (stageStep .X initialOneThird))))) := by
    simp only [bootstrapStages, evalProtocol_cons, evalProtocol_nil, StageSpec.eval_unboosted]
  dsimp only
  rw [heq]
  exact ⟨h6x', h6y', h6z'⟩

/-- First 8 stages of the Figure 4 protocol (6 bootstrap stages + 24 `Y`-boosts + 15 `XZ`-boosts).
-/
def eightStagePrefix : List StageSpec :=
  bootstrapStages ++ [.biasBoost 24, .biasBust 15]

theorem eightStagePrefix_length : eightStagePrefix.length = 8 := by
  simp [eightStagePrefix, bootstrapStages]

/-- The full 10-stage / 11-qubit purification protocol of Figure 4 (`main.tex:617-649`) and
Abstract (`main.tex:118`). -/
def tenStageProtocol : List StageSpec :=
  eightStagePrefix ++ [.biasBoost (10 ^ 27), .biasBust (10 ^ 27)]

theorem tenStageProtocol_storageQubits : storageQubits tenStageProtocol = 11 := by
  simp [storageQubits, tenStageProtocol, eightStagePrefix_length]

/-- Asymmetric `Y`-boost ratio bound: when `A.xRatio ≤ ax`, `A.zRatio ≤ az`, `A.yRatio ≤ ay`,
`n` self `Y`-boosts satisfy `xRatio, zRatio ≤ (ax + az)^n * ax` and `yRatio ≤ (n + 1) * ay`. -/
private theorem biasBoostIter_asym_bounds {A : PosOdds} {ax ay az : ℝ}
    (hAx : A.xRatio ≤ ax) (hAy : A.yRatio ≤ ay) (hAz : A.zRatio ≤ az) (hza : az ≤ ax) (n : ℕ) :
    (biasBoostIter A A n).xRatio ≤ (ax + az) ^ n * ax ∧
    (biasBoostIter A A n).yRatio ≤ ((n : ℝ) + 1) * ay ∧
    (biasBoostIter A A n).zRatio ≤ (ax + az) ^ n * ax := by
  have hax0 : 0 ≤ ax := le_trans A.xRatio_nonneg hAx
  have haz0 : 0 ≤ az := le_trans A.zRatio_nonneg hAz
  induction n with
  | zero =>
    simp only [biasBoostIter_zero, pow_zero, one_mul, Nat.cast_zero, zero_add]
    exact ⟨hAx, hAy, le_trans hAz hza⟩
  | succ n ih =>
    rw [biasBoostIter_succ]
    have ⟨hx, hy, hz⟩ := distill_Y_ratio_bounds (biasBoostIter A A n) A
    have hpow_nn : 0 ≤ (ax + az) ^ n * ax := by positivity
    refine ⟨?_, ?_, ?_⟩
    · calc (PosOdds.distill .Y (biasBoostIter A A n) A).xRatio
          ≤ (biasBoostIter A A n).xRatio * A.zRatio + (biasBoostIter A A n).zRatio * A.xRatio := hx
        _ ≤ ((ax + az) ^ n * ax) * az + ((ax + az) ^ n * ax) * ax := by
            have h1 := mul_le_mul ih.1 hAz A.zRatio_nonneg hpow_nn
            have h2 := mul_le_mul ih.2.2 hAx A.xRatio_nonneg hpow_nn
            linarith
        _ = (ax + az) ^ (n + 1) * ax := by rw [pow_succ]; ring
    · push_cast
      linarith [ih.2.1, show ((n : ℝ) + 1 + 1) * ay = ((n : ℝ) + 1) * ay + ay by ring]
    · calc (PosOdds.distill .Y (biasBoostIter A A n) A).zRatio
          ≤ (biasBoostIter A A n).xRatio * A.xRatio + (biasBoostIter A A n).zRatio * A.zRatio := hz
        _ ≤ ((ax + az) ^ n * ax) * ax + ((ax + az) ^ n * ax) * az := by
            have h1 := mul_le_mul ih.1 hAx A.xRatio_nonneg hpow_nn
            have h2 := mul_le_mul ih.2.2 hAz A.zRatio_nonneg hpow_nn
            linarith
        _ = (ax + az) ^ (n + 1) * ax := by rw [pow_succ]; ring

/-- After the first 8 stages (`eightStagePrefix`, 9 storage qubits), all three error ratios drop
below `10^(-60)`. -/
theorem eightStagePrefix_ratios_le :
    let u₈ := evalProtocol initialOneThird eightStagePrefix
    u₈.xRatio ≤ (10 : ℝ) ^ (-60 : ℤ) ∧
    u₈.yRatio ≤ (10 : ℝ) ^ (-60 : ℤ) ∧
    u₈.zRatio ≤ (10 : ℝ) ^ (-60 : ℤ) := by
  set u₆ := evalProtocol initialOneThird bootstrapStages
  have ⟨h6x, h6y, h6z⟩ := bootstrap_ratios_lt_one_thousandth
  change u₆.xRatio ≤ 1 / 1100 at h6x
  change u₆.yRatio ≤ 1 / 5000 at h6y
  change u₆.zRatio ≤ 1 / 11000 at h6z
  -- Stage 7: 24 Y boosts.
  set u₇ := biasBoostIter u₆ u₆ 24
  have ⟨h7x, h7y, h7z⟩ := biasBoostIter_asym_bounds h6x h6y h6z (by norm_num) 24
  have hsum6 : (1 / 1100 : ℝ) + 1 / 11000 = 1 / 1000 := by norm_num
  rw [hsum6] at h7x h7z
  have h7x' : u₇.xRatio ≤ (10 : ℝ) ^ (-75 : ℤ) := by
    have hpow : (1 / 1000 : ℝ) ^ (24 : ℕ) * (1 / 1100 : ℝ) ≤ (10 : ℝ) ^ (-75 : ℤ) := by
      have h1000 : (1 / 1000 : ℝ) ^ (24 : ℕ) = (10 : ℝ) ^ (-72 : ℤ) := by
        rw [show (1 / 1000 : ℝ) = (10 : ℝ) ^ (-3 : ℤ) by norm_num, ← zpow_natCast, ← zpow_mul]
        norm_num
      have h1100 : (1 / 1100 : ℝ) ≤ (10 : ℝ) ^ (-3 : ℤ) := by norm_num
      calc (1 / 1000 : ℝ) ^ (24 : ℕ) * (1 / 1100 : ℝ)
          ≤ (10 : ℝ) ^ (-72 : ℤ) * (10 : ℝ) ^ (-3 : ℤ) := by rw [h1000]; gcongr
        _ = (10 : ℝ) ^ (-75 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
    exact le_trans h7x hpow
  have h7z' : u₇.zRatio ≤ (10 : ℝ) ^ (-75 : ℤ) := by
    have hpow : (1 / 1000 : ℝ) ^ (24 : ℕ) * (1 / 1100 : ℝ) ≤ (10 : ℝ) ^ (-75 : ℤ) := by
      have h1000 : (1 / 1000 : ℝ) ^ (24 : ℕ) = (10 : ℝ) ^ (-72 : ℤ) := by
        rw [show (1 / 1000 : ℝ) = (10 : ℝ) ^ (-3 : ℤ) by norm_num, ← zpow_natCast, ← zpow_mul]
        norm_num
      have h1100 : (1 / 1100 : ℝ) ≤ (10 : ℝ) ^ (-3 : ℤ) := by norm_num
      calc (1 / 1000 : ℝ) ^ (24 : ℕ) * (1 / 1100 : ℝ)
          ≤ (10 : ℝ) ^ (-72 : ℤ) * (10 : ℝ) ^ (-3 : ℤ) := by rw [h1000]; gcongr
        _ = (10 : ℝ) ^ (-75 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
    exact le_trans h7z hpow
  have h7y' : u₇.yRatio ≤ 1 / 200 := by
    have : ((24 : ℕ) : ℝ) + 1 = 25 := by norm_num
    rw [this] at h7y
    linarith
  -- Stage 8: 15 XZ boost pairs.
  set u₈ := biasBustIter u₇ u₇ 15
  have h3a : 3 * (10 : ℝ) ^ (-75 : ℤ) ≤ 1 / 200 := by
    have h75 : (10 : ℝ) ^ (-75 : ℤ) ≤ (10 : ℝ) ^ (-3 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (10 : ℝ) ^ (-3 : ℤ) = 1 / 1000 := by norm_num
    linarith
  have ⟨h8x, h8y, h8z⟩ := biasBustIter_ratio_bounds (by positivity) h3a (by norm_num)
    h7x' h7y' h7z' 15
  have h60_75 : 4 * (10 : ℝ) ^ (-75 : ℤ) ≤ (10 : ℝ) ^ (-60 : ℤ) := by
    have h1 : (10 : ℝ) ^ (-75 : ℤ) ≤ (10 : ℝ) ^ (-61 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (10 : ℝ) ^ (-60 : ℤ) = 10 * (10 : ℝ) ^ (-61 : ℤ) := by
      rw [show (-60 : ℤ) = 1 + (-61 : ℤ) by omega, zpow_add₀ (by norm_num), zpow_one]
    have hpos : (0 : ℝ) ≤ (10 : ℝ) ^ (-61 : ℤ) := by positivity
    linarith
  have h8y' : u₈.yRatio ≤ (10 : ℝ) ^ (-60 : ℤ) := by
    rw [show 2 * 15 + 1 = 31 by norm_num] at h8y
    have hpow : (1 / 200 : ℝ) ^ (31 : ℕ) ≤ (10 : ℝ) ^ (-62 : ℤ) := by
      have h1 : (1 / 200 : ℝ) ^ (31 : ℕ) ≤ (1 / 100 : ℝ) ^ (31 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) 31
      have h2 : (1 / 100 : ℝ) ^ (31 : ℕ) = (10 : ℝ) ^ (-62 : ℤ) := by
        rw [show (1 / 100 : ℝ) = (10 : ℝ) ^ (-2 : ℤ) by norm_num, ← zpow_natCast, ← zpow_mul]
        norm_num
      linarith only [h1, h2]
    have h62 : (10 : ℝ) ^ (-62 : ℤ) ≤ (10 : ℝ) ^ (-61 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h75 : (10 : ℝ) ^ (-75 : ℤ) ≤ (10 : ℝ) ^ (-61 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h60 : (10 : ℝ) ^ (-60 : ℤ) = 10 * (10 : ℝ) ^ (-61 : ℤ) := by
      rw [show (-60 : ℤ) = 1 + (-61 : ℤ) by omega, zpow_add₀ (by norm_num), zpow_one]
    have hpos : (0 : ℝ) ≤ (10 : ℝ) ^ (-61 : ℤ) := by positivity
    calc u₈.yRatio
        ≤ (1 / 200 : ℝ) ^ (31 : ℕ) + 3 * (10 : ℝ) ^ (-75 : ℤ) := h8y
      _ ≤ (10 : ℝ) ^ (-62 : ℤ) + 3 * (10 : ℝ) ^ (-61 : ℤ) :=
          add_le_add hpow (mul_le_mul_of_nonneg_left h75 (by norm_num))
      _ ≤ (10 : ℝ) ^ (-61 : ℤ) + 3 * (10 : ℝ) ^ (-61 : ℤ) := add_le_add h62 le_rfl
      _ = 4 * (10 : ℝ) ^ (-61 : ℤ) := by ring
      _ ≤ 10 * (10 : ℝ) ^ (-61 : ℤ) := mul_le_mul_of_nonneg_right (by norm_num) hpos
      _ = (10 : ℝ) ^ (-60 : ℤ) := h60.symm
  have hu₈_eq : evalProtocol initialOneThird eightStagePrefix = u₈ := by
    rw [eightStagePrefix, evalProtocol_append]
    simp only [evalProtocol_cons, evalProtocol_nil, StageSpec.eval_biasBoost,
      StageSpec.eval_biasBust, u₈, u₇, u₆]
  rw [hu₈_eq]
  exact ⟨le_trans h8x h60_75, h8y', le_trans h8z h60_75⟩

/-- Concrete 10-stage / 11-qubit benchmark theorem (Abstract `main.tex:118` and Figure 4
`main.tex:617-649`): starting from depolarizing entanglement of infidelity `1/3`,
`tenStageProtocol` uses `11` qubits of noiseless storage, has discard probability `< 1%` on both
Stage 9 and Stage 10, and produces final entanglement with infidelity strictly below
`10^(-10^28)` (and hence strictly below `10^(-10^27)`). -/
theorem tenStage_purifies_one_third_to_tetration :
    let u₈ := evalProtocol initialOneThird eightStagePrefix
    let u₉ := biasBoostIter u₈ u₈ (10 ^ 27)
    let u₁₀ := evalProtocol initialOneThird tenStageProtocol
    storageQubits tenStageProtocol = 11 ∧
    biasBoostFailProb u₈ u₈ (10 ^ 27) < 1 / 100 ∧
    biasBustFailProb u₉ u₉ (10 ^ 27) < 1 / 100 ∧
    u₁₀.infidelity < (10 : ℝ) ^ (-(10 ^ 28 : ℤ)) ∧
    u₁₀.infidelity < (10 : ℝ) ^ (-(10 ^ 27 : ℤ)) := by
  intro u₈ u₉ u₁₀
  have ⟨h8x, h8y, h8z⟩ := eightStagePrefix_ratios_le
  change u₈.xRatio ≤ (10 : ℝ) ^ (-60 : ℤ) at h8x
  change u₈.yRatio ≤ (10 : ℝ) ^ (-60 : ℤ) at h8y
  change u₈.zRatio ≤ (10 : ℝ) ^ (-60 : ℤ) at h8z
  set a₈ : ℝ := (10 : ℝ) ^ (-60 : ℤ)
  have ha₈_pos : 0 < a₈ := by positivity
  have ha₈_le : a₈ ≤ 1 / 2 := by
    have h1 : (10 : ℝ) ^ (-60 : ℤ) ≤ (10 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (10 : ℝ) ^ (-1 : ℤ) = 1 / 10 := by norm_num
    exact le_trans h1 (by linarith only [h2])
  -- Stage 9: `10^27` Y-boosts.
  have ⟨h9x, h9y, h9z⟩ := biasBoostIter_ratio_bounds h8x h8y h8z h8x h8y h8z (10 ^ 27)
  have h2a_le : 2 * a₈ ≤ (10 : ℝ) ^ (-59 : ℤ) := by
    have h60 : (10 : ℝ) ^ (-59 : ℤ) = 10 * a₈ := by
      dsimp only [a₈]
      rw [show (-59 : ℤ) = 1 + (-60 : ℤ) by omega, zpow_add₀ (by norm_num), zpow_one]
    linarith only [h60, ha₈_pos]
  have h9pow : (2 * a₈) ^ (10 ^ 27 : ℕ) * a₈ ≤ (10 : ℝ) ^ (-(5 * 10 ^ 28 : ℤ)) := by
    have ha1 : a₈ ≤ 1 := le_trans ha₈_le (by norm_num)
    have h1 : (2 * a₈) ^ (10 ^ 27 : ℕ) * a₈ ≤ ((10 : ℝ) ^ (-59 : ℤ)) ^ (10 ^ 27 : ℕ) * 1 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h2a_le _) ha1 (le_of_lt ha₈_pos) (by positivity)
    have h2 : ((10 : ℝ) ^ (-59 : ℤ)) ^ (10 ^ 27 : ℕ) * 1 = (10 : ℝ) ^ (-(59 * 10 ^ 27 : ℤ)) := by
      rw [mul_one, ← zpow_natCast, ← zpow_mul]
      congr 1
    have h3 : (10 : ℝ) ^ (-(59 * 10 ^ 27 : ℤ)) ≤ (10 : ℝ) ^ (-(5 * 10 ^ 28 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact le_trans h1 (by rw [h2]; exact h3)
  have h9x_le : u₉.xRatio ≤ (10 : ℝ) ^ (-(5 * 10 ^ 28 : ℤ)) := le_trans h9x h9pow
  have h9z_le : u₉.zRatio ≤ (10 : ℝ) ^ (-(5 * 10 ^ 28 : ℤ)) := le_trans h9z h9pow
  have h9y_le : u₉.yRatio ≤ (10 : ℝ) ^ (-32 : ℤ) := by
    have h1 : a₈ + ((10 ^ 27 : ℕ) : ℝ) * a₈ ≤ ((10 : ℝ) ^ (28 : ℤ)) * a₈ := by
      have hlt : (1 : ℝ) + ((10 ^ 27 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (28 : ℤ) := by norm_num
      have := mul_le_mul_of_nonneg_right hlt (le_of_lt ha₈_pos)
      linarith only [this]
    have h2 : (10 : ℝ) ^ (28 : ℤ) * a₈ = (10 : ℝ) ^ (-32 : ℤ) := by
      dsimp only [a₈]; rw [← zpow_add₀ (by norm_num)]; norm_num
    exact le_trans h9y (by rw [← h2]; exact h1)
  -- Stage 9 discard probability `< 1%`.
  have hfail9 : biasBoostFailProb u₈ u₈ (10 ^ 27) < 1 / 100 := by
    have h1 := biasBoostIter_failProb_le (le_of_lt ha₈_pos) ha₈_le h8x h8y h8z (10 ^ 27)
    have h2 : 4 * a₈ * ((10 ^ 27 : ℕ) : ℝ) = 4 * (10 : ℝ) ^ (-33 : ℤ) := by
      dsimp only [a₈]
      rw [show ((10 ^ 27 : ℕ) : ℝ) = (10 : ℝ) ^ (27 : ℤ) by norm_num]
      rw [mul_assoc, ← zpow_add₀ (by norm_num)]
      norm_num
    have h3 : (10 : ℝ) ^ (-33 : ℤ) ≤ (10 : ℝ) ^ (-3 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h4 : (10 : ℝ) ^ (-3 : ℤ) = 1 / 1000 := by norm_num
    have h3' : (10 : ℝ) ^ (-33 : ℤ) ≤ 1 / 1000 := h4 ▸ h3
    rw [h2] at h1
    calc biasBoostFailProb u₈ u₈ (10 ^ 27)
        ≤ 4 * (10 : ℝ) ^ (-33 : ℤ) := h1
      _ ≤ 4 * (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left h3' (by norm_num)
      _ < 1 / 100 := by norm_num
  -- Stage 10: `10^27` XZ-boost pairs.
  set α₉ : ℝ := (10 : ℝ) ^ (-(5 * 10 ^ 28 : ℤ))
  set β₉ : ℝ := (10 : ℝ) ^ (-32 : ℤ)
  have hα₉_pos : 0 < α₉ := by positivity
  have h20 : 20 * α₉ ≤ β₉ := by
    have h1 : α₉ ≤ (10 : ℝ) ^ (-34 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 : β₉ = 100 * (10 : ℝ) ^ (-34 : ℤ) := by
      dsimp only [β₉]; rw [show (-32 : ℤ) = 2 + (-34 : ℤ) by omega, zpow_add₀ (by norm_num)]
      norm_num
    have hpos : (0 : ℝ) ≤ (10 : ℝ) ^ (-34 : ℤ) := by positivity
    linarith only [h1, h2, hpos]
  have hβ3 : β₉ ≤ 1 / 3 := by
    have h1 : β₉ ≤ (10 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (10 : ℝ) ^ (-1 : ℤ) = 1 / 10 := by norm_num
    exact le_trans h1 (by linarith only [h2])
  have hfail10 : biasBustFailProb u₉ u₉ (10 ^ 27) < 1 / 100 := by
    have h1 := biasBustIter_failProb_le (le_of_lt hα₉_pos) h20 hβ3 h9x_le h9y_le h9z_le (10 ^ 27)
    have h2 : 10 * β₉ * ((10 ^ 27 : ℕ) : ℝ) = (10 : ℝ) ^ (-4 : ℤ) := by
      dsimp only [β₉]
      rw [show ((10 ^ 27 : ℕ) : ℝ) = (10 : ℝ) ^ (27 : ℤ) by norm_num, mul_assoc,
        ← zpow_add₀ (by norm_num), ← zpow_one_add₀ (by norm_num)]
      norm_num
    have h3 : (10 : ℝ) ^ (-4 : ℤ) = 1 / 10000 := by norm_num
    rw [h2, h3] at h1
    linarith only [h1]
  have hu₁₀_eq : u₁₀ = biasBustIter u₉ u₉ (10 ^ 27) := by
    simp only [u₁₀, u₉, u₈, tenStageProtocol, evalProtocol_append, evalProtocol_cons,
      evalProtocol_nil, StageSpec.eval_biasBoost, StageSpec.eval_biasBust]
  have ⟨h10x, h10y, h10z⟩ := biasBustIter_ratio_bounds (le_of_lt hα₉_pos)
    (by linarith only [h20, hα₉_pos]) hβ3 h9x_le h9y_le h9z_le (10 ^ 27)
  have hβpow : β₉ ^ (2 * 10 ^ 27 + 1) ≤ α₉ := by
    dsimp only [β₉, α₉]
    rw [← zpow_natCast, ← zpow_mul]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h10y' : (biasBustIter u₉ u₉ (10 ^ 27)).yRatio ≤ 4 * α₉ := by
    calc (biasBustIter u₉ u₉ (10 ^ 27)).yRatio
        ≤ β₉ ^ (2 * 10 ^ 27 + 1) + 3 * α₉ := h10y
      _ ≤ α₉ + 3 * α₉ := add_le_add hβpow le_rfl
      _ = 4 * α₉ := by ring
  have hinf10 : u₁₀.infidelity < (10 : ℝ) ^ (-(10 ^ 28 : ℤ)) := by
    rw [hu₁₀_eq]
    have hinf := OddsVec.infidelity_le_sum_ratios (biasBustIter u₉ u₉ (10 ^ 27)).w_pos
    have hsum : (biasBustIter u₉ u₉ (10 ^ 27)).xRatio + (biasBustIter u₉ u₉ (10 ^ 27)).yRatio +
        (biasBustIter u₉ u₉ (10 ^ 27)).zRatio ≤ 12 * α₉ := by
      linarith only [h10x, h10y', h10z]
    have h12 : 12 * α₉ < (10 : ℝ) ^ (-(10 ^ 28 : ℤ)) := by
      have h1 : α₉ ≤ (10 : ℝ) ^ (-(10 ^ 28 : ℤ) - 2) :=
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h2 : (10 : ℝ) ^ (-(10 ^ 28 : ℤ)) = 100 * (10 : ℝ) ^ (-(10 ^ 28 : ℤ) - 2) := by
        rw [show (-(10 ^ 28 : ℤ)) = 2 + (-(10 ^ 28 : ℤ) - 2) by ring, zpow_add₀ (by norm_num)]
        norm_num
      have hpos : (0 : ℝ) < (10 : ℝ) ^ (-(10 ^ 28 : ℤ) - 2) := by positivity
      linarith only [h1, h2, hpos]
    linarith only [hinf, hsum, h12]
  have hinf27 : u₁₀.infidelity < (10 : ℝ) ^ (-(10 ^ 27 : ℤ)) :=
    lt_of_lt_of_le hinf10 (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  exact ⟨tenStageProtocol_storageQubits, hfail9, hfail10, hinf10, hinf27⟩

/-! ### Alternating Boost/Bust Rounds & `O(log*(1/ε))` Space Complexity (`main.tex:601-611`) -/

/-- One alternating Bias-Boosting + Bias-Busting round parameterized by input error bound `a`
(`main.tex:443, 556, 583`). Consumes 2 stages (2 qubits of storage). -/
@[expose] noncomputable def altRoundStages (a : ℝ) : List StageSpec :=
  [.biasBoost (biasBoostReps a),
   .biasBust (biasBustReps (Real.exp (-((1 / a) ^ (1 / 3 : ℝ)))) (a ^ (2 / 3 : ℝ)))]

theorem altRoundStages_eq_pair (a : ℝ) :
    altRoundStages a =
      [.biasBoost (biasBoostReps a),
       .biasBust (biasBustReps (Real.exp (-((1 / a) ^ (1 / 3 : ℝ)))) (a ^ (2 / 3 : ℝ)))] := by
  rw [altRoundStages]

/-- One alternation error-bound recurrence `a ↦ 4 * exp(-a^(-1/3))`
(Equation 18, `main.tex:576-580`). -/
@[expose] noncomputable def altNextErr (a : ℝ) : ℝ :=
  4 * Real.exp (-((1 / a) ^ (1 / 3 : ℝ)))

theorem altNextErr_eq_four_mul_exp (a : ℝ) :
    altNextErr a = 4 * Real.exp (-((1 / a) ^ (1 / 3 : ℝ))) := by
  rw [altNextErr]

/-- Error reduction of a single Bias-Boost + Bias-Bust alternation (`main.tex:603`):
if `0 < a ≤ 1/1000` and all error ratios of `u` are `≤ a`, then after `altRoundStages a` all
error ratios are `≤ altNextErr a = 4 * exp(-a^(-1/3))`, and the total stage discard probability is
at most `14 * a^(1/3)`. -/
theorem oneAlternation_bounds {u : PosOdds} {a : ℝ} (ha0 : 0 < a) (ha1000 : a ≤ 1 / 1000)
    (hx : u.xRatio ≤ a) (hy : u.yRatio ≤ a) (hz : u.zRatio ≤ a) :
    let u' := evalProtocol u (altRoundStages a)
    u'.xRatio ≤ altNextErr a ∧ u'.yRatio ≤ altNextErr a ∧ u'.zRatio ≤ altNextErr a ∧
    sumFailProbs u (altRoundStages a) ≤ 14 * a ^ (1 / 3 : ℝ) := by
  intro u'
  have ⟨hBx, hBy, hBz⟩ := biasBoostStage_self_bounds ha0 (by linarith) hx hy hz
  have ⟨h20, hβ100⟩ := biasBoost_alpha_le_beta_div_twenty ha0 ha1000
  have hexp_pos : 0 < Real.exp (-((1 / a) ^ (1 / 3 : ℝ))) := Real.exp_pos _
  have ⟨hAx, hAy, hAz⟩ := biasBustStage_four_alpha_reps hexp_pos (by linarith)
    (by linarith) hBx hBy hBz
  have hfail1 := biasBoostStage_failProb_le ha0 (by linarith) hx hy hz
  have ⟨hfail2, _⟩ := biasBustStage_failProb_le ha0 ha1000 hBx hBy hBz
  have ha23_le : a ^ (2 / 3 : ℝ) ≤ a ^ (1 / 3 : ℝ) := by
    exact Real.rpow_le_rpow_of_exponent_ge ha0 (by linarith) (by norm_num)
  have hsum : sumFailProbs u (altRoundStages a) ≤ 14 * a ^ (1 / 3 : ℝ) := by
    simp only [altRoundStages, sumFailProbs, StageSpec.failProb, StageSpec.eval, add_zero]
    linarith
  exact ⟨hAx, hAy, hAz, hsum⟩

/-- Literal `exp(-a^(-1/3))` infidelity bound for one alternation (`main.tex:603`): using the
sharper un-decayed target `α_exact = (1/2) * (2a)^⌊a^(-1/3)⌋` in Bias Busting guarantees final
infidelity `≤ exp(-a^(-1/3))` for all `0 < a ≤ 1/1000`. -/
theorem oneAlternation_infidelity_le_exp {u : PosOdds} {a : ℝ}
    (ha0 : 0 < a) (ha1000 : a ≤ 1 / 1000)
    (hx : u.xRatio ≤ a) (hy : u.yRatio ≤ a) (hz : u.zRatio ≤ a) :
    let m := ⌊(1 / a) ^ (1 / 3 : ℝ)⌋₊
    let α := (1 / 2 : ℝ) * (2 * a) ^ m
    let β := a ^ (2 / 3 : ℝ)
    let stages : List StageSpec := [.biasBoost (biasBoostReps a), .biasBust (biasBustReps α β)]
    (evalProtocol u stages).infidelity ≤ Real.exp (-((1 / a) ^ (1 / 3 : ℝ))) := by
  intro m α β stages
  have ⟨hm4, hsharp, hy_le⟩ := biasBoost_exp_ineq_sharp ha0 (by linarith)
  have ⟨hBx, hBy0, hBz⟩ := biasBoostIter_self_bounds hx hy hz (by omega : 1 ≤ m)
  have hBy : (biasBoostIter u u (biasBoostReps a)).yRatio ≤ β := le_trans hBy0 hy_le
  have ⟨h20, hβ100⟩ := biasBoost_alpha_le_beta_div_twenty ha0 ha1000
  have hα_pos : 0 < α := by positivity
  have hα_le_exp : α ≤ Real.exp (-((1 / a) ^ (1 / 3 : ℝ))) := by
    have hpow_nn : 0 ≤ (2 * a) ^ m := by positivity
    dsimp only [α]
    linarith
  have ⟨hAx, hAy, hAz⟩ := biasBustStage_four_alpha_reps hα_pos
    (by linarith [Real.exp_pos (-((1 / a) ^ (1 / 3 : ℝ)))]) (by linarith) hBx hBy hBz
  have hinf := OddsVec.infidelity_le_sum_ratios (evalProtocol u stages).w_pos
  change (evalProtocol u stages).xRatio ≤ 4 * α at hAx
  change (evalProtocol u stages).yRatio ≤ 4 * α at hAy
  change (evalProtocol u stages).zRatio ≤ 4 * α at hAz
  have h12 : 12 * α = 6 * (2 * a) ^ m := by dsimp only [α]; ring
  linarith

/-- Analytic double-alternation bound (`main.tex:604`): for `0 < a ≤ 10^(-12)`, two applications
of `altNextErr` satisfy `altNextErr (altNextErr a) ≤ (1/3) * exp(-1/a)` and
`1 / altNextErr (altNextErr a) ≥ 2 ^ (1 / a)`. -/
theorem twoAlternations_err_le {a : ℝ} (ha0 : 0 < a) (ha12 : a ≤ (10 : ℝ) ^ (-12 : ℤ)) :
    altNextErr a ≤ a ∧
    altNextErr a ≤ (10 : ℝ) ^ (-12 : ℤ) ∧
    0 < altNextErr a ∧
    altNextErr (altNextErr a) ≤ (1 / 3 : ℝ) * Real.exp (-(1 / a)) ∧
    (2 : ℝ) ^ (1 / a) ≤ 1 / altNextErr (altNextErr a) := by
  set t := (1 / a) ^ (1 / 3 : ℝ)
  have ht_ge : (10000 : ℝ) ≤ t := by
    have h12 : (10 ^ 12 : ℝ) ≤ 1 / a := by
      rw [le_div_iff₀ ha0]
      have h1 : (10 : ℝ) ^ (12 : ℕ) * (10 : ℝ) ^ (-12 : ℤ) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      nlinarith
    have h4 : (10000 : ℝ) = ((10 ^ 12 : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [show (10 ^ 12 : ℝ) = (10000 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10000)]
      norm_num
    rw [h4]
    exact Real.rpow_le_rpow (by norm_num) h12 (by norm_num)
  have ht_pos : 0 < t := by linarith
  have ht3 : t ^ (3 : ℝ) = 1 / a := by
    dsimp only [t]; rw [← Real.rpow_mul (by positivity)]; norm_num
  have ht3_nat : t ^ 3 = 1 / a := by
    rw [← Real.rpow_natCast]; simpa using ht3
  -- First alternation bound: `altNextErr a = 4 * exp(-t) ≤ a` since `exp(t) ≥ t^4 / 24 ≥ 4 * t^3`.
  have hexp_t : 4 * t ^ 3 ≤ Real.exp t := by
    have htay : t ^ 4 / 24 ≤ Real.exp t := by
      have h := Real.sum_le_exp_of_nonneg (le_of_lt ht_pos) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h
      nlinarith
    have h96 : 96 * t ^ 3 ≤ t ^ 4 := by
      have := mul_le_mul_of_nonneg_right (by linarith : (96 : ℝ) ≤ t)
        (pow_nonneg (le_of_lt ht_pos) 3)
      linarith [show t * t ^ 3 = t ^ 4 by ring]
    linarith
  have ha1_pos : 0 < altNextErr a := by rw [altNextErr]; positivity
  have ha1_le_a : altNextErr a ≤ a := by
    rw [altNextErr, Real.exp_neg]
    have hmul : 4 * (Real.exp t)⁻¹ ≤ (t ^ 3)⁻¹ := by
      rw [mul_inv_le_iff₀ (Real.exp_pos t)]
      have h := mul_le_mul_of_nonneg_left hexp_t (inv_nonneg.2 (by positivity : 0 ≤ t ^ 3))
      rwa [mul_comm (t ^ 3)⁻¹, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one] at h
    have ha_eq : (t ^ 3)⁻¹ = a := by rw [ht3_nat, one_div, inv_inv]
    linarith
  -- Second alternation exponent `t₁ = (1 / altNextErr a)^(1/3) ≥ 2 * t^3 = 2 / a`.
  set t₁ := (1 / altNextErr a) ^ (1 / 3 : ℝ)
  have ht1_ge : 2 / a ≤ t₁ := by
    have hcube : (2 / a) ^ (3 : ℕ) ≤ 1 / altNextErr a := by
      have hthird : 4 * t ^ 3 ≤ Real.exp (t / 3) := by
        have htay : (t / 3) ^ 4 / 24 ≤ Real.exp (t / 3) := by
          have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ t / 3) 5
          simp [Finset.sum_range_succ, Nat.factorial] at h
          nlinarith
        have hpol : 4 * t ^ 3 ≤ (t / 3) ^ 4 / 24 := by
          have := mul_le_mul_of_nonneg_right (by linarith : (7776 : ℝ) ≤ t)
            (pow_nonneg (le_of_lt ht_pos) 3)
          linarith [show (t / 3) ^ 4 / 24 = t * t ^ 3 / 1944 by ring]
        linarith
      have hexp_cube : 64 * (t ^ 3) ^ 3 ≤ Real.exp t := by
        have h1 : (4 * t ^ 3) ^ 3 ≤ (Real.exp (t / 3)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hthird 3
        have h2 : (Real.exp (t / 3)) ^ 3 = Real.exp t := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [h2] at h1
        linarith [show (4 * t ^ 3) ^ 3 = 64 * (t ^ 3) ^ 3 by ring]
      change (2 / a) ^ (3 : ℕ) ≤ 1 / (4 * Real.exp (-t))
      rw [one_div, mul_inv, Real.exp_neg, inv_inv]
      have h8 : (2 / a) ^ (3 : ℕ) = 8 * (t ^ 3) ^ 3 := by
        rw [show 2 / a = 2 * (1 / a) by ring, ← ht3_nat]; ring
      rw [h8]
      linarith [pow_nonneg (pow_nonneg (le_of_lt ht_pos) 3) 3]
    have hpow_eq : 2 / a = ((2 / a) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hpow_eq]
    exact Real.rpow_le_rpow (by positivity) hcube (by norm_num)
  -- Now `altNextErr (altNextErr a) = 4 * exp(-t₁) ≤ (1/3) * exp(-1/a)`.
  have ha2_le_exp : altNextErr (altNextErr a) ≤ (1 / 3 : ℝ) * Real.exp (-(1 / a)) := by
    rw [altNextErr]
    have h1 : Real.exp (-t₁) ≤ Real.exp (-(2 / a)) := Real.exp_le_exp.2 (by linarith)
    have h12 : 12 ≤ Real.exp (1 / a) := by
      have := Real.add_one_le_exp (1 / a)
      have h1a : (100 : ℝ) ≤ 1 / a := by
        have h3 : (10000 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht_ge 3
        rw [ht3_nat] at h3
        linarith [show (100 : ℝ) ≤ (10000 : ℝ) ^ 3 by norm_num]
      linarith
    have h2 : 12 * Real.exp (-(2 / a)) ≤ Real.exp (-(1 / a)) := by
      rw [show -(2 / a) = -(1 / a) + -(1 / a) by ring, Real.exp_add]
      have hmul := mul_le_mul_of_nonneg_left h12 (inv_nonneg.2 (le_of_lt (Real.exp_pos (1 / a))))
      rw [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos (1 / a)))] at hmul
      have hinv : 12 * Real.exp (-(1 / a)) ≤ 1 := by rw [Real.exp_neg]; linarith
      have hmul2 := mul_le_mul_of_nonneg_right hinv (le_of_lt (Real.exp_pos (-(1 / a))))
      linarith
    linarith
  -- And `2^(1/a) ≤ exp(1/a) ≤ 1 / altNextErr (altNextErr a)`.
  have h2pow : (2 : ℝ) ^ (1 / a) ≤ 1 / altNextErr (altNextErr a) := by
    have h2e : (2 : ℝ) ^ (1 / a) ≤ Real.exp (1 / a) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.2
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      nlinarith [show (0 : ℝ) < 1 / a by positivity]
    have ha2_pos : 0 < altNextErr (altNextErr a) := by rw [altNextErr]; positivity
    have hexp_le : Real.exp (1 / a) ≤ 1 / altNextErr (altNextErr a) := by
      rw [le_div_iff₀ ha2_pos]
      have hmul := mul_le_mul_of_nonneg_left ha2_le_exp (le_of_lt (Real.exp_pos (1 / a)))
      have hcancel : Real.exp (1 / a) * ((1 / 3 : ℝ) * Real.exp (-(1 / a))) = 1 / 3 := by
        rw [← mul_assoc, mul_comm (Real.exp (1 / a)), mul_assoc, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, mul_one]
      linarith
    exact le_trans h2e hexp_le
  exact ⟨ha1_le_a, le_trans ha1_le_a ha12, ha1_pos, ha2_le_exp, h2pow⟩

/-- Two-alternation infidelity reduction (`main.tex:604`): starting from any `u` with error ratios
`≤ a ≤ 10^(-12)`, two alternating Bias-Boost + Bias-Bust rounds (4 stages) reduce infidelity below
`exp(-1/a)`. -/
theorem twoAlternations_infidelity_le {u : PosOdds} {a : ℝ}
    (ha0 : 0 < a) (ha12 : a ≤ (10 : ℝ) ^ (-12 : ℤ))
    (hx : u.xRatio ≤ a) (hy : u.yRatio ≤ a) (hz : u.zRatio ≤ a) :
    (evalProtocol u (altRoundStages a ++ altRoundStages (altNextErr a))).infidelity ≤
      Real.exp (-(1 / a)) := by
  have ⟨_, ha1_12, ha1_pos, ha2_exp, _⟩ := twoAlternations_err_le ha0 ha12
  have h12_1000 : (10 : ℝ) ^ (-12 : ℤ) ≤ 1 / 1000 := by
    have h1 : (10 : ℝ) ^ (-12 : ℤ) ≤ (10 : ℝ) ^ (-3 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (10 : ℝ) ^ (-3 : ℤ) = 1 / 1000 := by norm_num
    exact h2 ▸ h1
  have ha1000 : a ≤ 1 / 1000 := le_trans ha12 h12_1000
  have ha1_1000 : altNextErr a ≤ 1 / 1000 := le_trans ha1_12 h12_1000
  have ⟨h1x, h1y, h1z, _⟩ := oneAlternation_bounds ha0 ha1000 hx hy hz
  have ⟨h2x, h2y, h2z, _⟩ := oneAlternation_bounds ha1_pos ha1_1000 h1x h1y h1z
  rw [evalProtocol_append]
  have hinf := OddsVec.infidelity_le_sum_ratios
    (evalProtocol (evalProtocol u (altRoundStages a)) (altRoundStages (altNextErr a))).w_pos
  linarith

/-- Recursive sequence of error bounds after `r` single alternations starting from `10^(-60)`. -/
noncomputable def altErrSeq : ℕ → ℝ
  | 0 => (10 : ℝ) ^ (-60 : ℤ)
  | r + 1 => altNextErr (altErrSeq r)

@[simp] theorem altErrSeq_zero : altErrSeq 0 = (10 : ℝ) ^ (-60 : ℤ) := by rw [altErrSeq]

@[simp] theorem altErrSeq_succ (r : ℕ) : altErrSeq (r + 1) = altNextErr (altErrSeq r) := by
  rw [altErrSeq]

/-- Sequence of stages for `r` alternating Bias-Boost + Bias-Bust rounds starting after Stage 8. -/
noncomputable def altStagesSeq : ℕ → List StageSpec
  | 0 => []
  | r + 1 => altStagesSeq r ++ altRoundStages (altErrSeq r)

@[simp] theorem altStagesSeq_zero : altStagesSeq 0 = [] := by rw [altStagesSeq]

@[simp] theorem altStagesSeq_succ (r : ℕ) :
    altStagesSeq (r + 1) = altStagesSeq r ++ altRoundStages (altErrSeq r) := by
  rw [altStagesSeq]

theorem altStagesSeq_length (r : ℕ) : (altStagesSeq r).length = 2 * r := by
  induction r with
  | zero => simp [altStagesSeq]
  | succ r ih => simp [altStagesSeq, altRoundStages, ih]; omega

private theorem altNextErr_cubeRoot_le {a : ℝ} (ha0 : 0 < a) (ha60 : a ≤ (10 : ℝ) ^ (-60 : ℤ)) :
    (altNextErr a) ^ (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) * a ^ (1 / 3 : ℝ) := by
  set t := (1 / a) ^ (1 / 3 : ℝ)
  have ha9 : a ≤ 1 / 1000 ^ 3 := by
    have h1 : (10 : ℝ) ^ (-60 : ℤ) ≤ (10 : ℝ) ^ (-9 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (10 : ℝ) ^ (-9 : ℤ) = 1 / 1000 ^ 3 := by norm_num
    exact le_trans ha60 (h2 ▸ h1)
  have ht_ge : (1000 : ℝ) ≤ t := by
    have h9 : (1000 : ℝ) ^ (3 : ℕ) ≤ 1 / a := by
      rw [le_div_iff₀ ha0]
      have hmul := mul_le_mul_of_nonneg_left ha9 (by positivity : (0 : ℝ) ≤ 1000 ^ 3)
      linarith [show (1000 : ℝ) ^ 3 * (1 / 1000 ^ 3) = 1 by norm_num]
    have h2 : (1000 : ℝ) = ((1000 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1000)]; norm_num
    rw [h2]; exact Real.rpow_le_rpow (by positivity) h9 (by norm_num)
  have ht_pos : 0 < t := by linarith
  have ht3 : t ^ 3 = 1 / a := by
    dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hexp : 32 * t ^ 3 ≤ Real.exp t := by
    have htay : t ^ 4 / 24 ≤ Real.exp t := by
      have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ t) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h
      nlinarith
    have h768 : 768 * t ^ 3 ≤ t ^ 4 := by
      have := mul_le_mul_of_nonneg_right (by linarith : (768 : ℝ) ≤ t)
        (pow_nonneg (le_of_lt ht_pos) 3)
      linarith [show t * t ^ 3 = t ^ 4 by ring]
    linarith
  have h8 : altNextErr a ≤ (1 / 8 : ℝ) * a := by
    rw [altNextErr, Real.exp_neg]
    have hmul : 4 * (Real.exp t)⁻¹ ≤ (1 / 8 : ℝ) * (t ^ 3)⁻¹ := by
      rw [mul_inv_le_iff₀ (Real.exp_pos t)]
      have h := mul_le_mul_of_nonneg_left hexp (inv_nonneg.2 (by positivity : 0 ≤ t ^ 3))
      have hcancel : (t ^ 3)⁻¹ * (32 * t ^ 3) = 32 := by field_simp [show t ≠ 0 by linarith]
      nlinarith
    have ha_eq : (t ^ 3)⁻¹ = a := by rw [ht3, one_div, inv_inv]
    linarith
  have hpos1 : 0 < altNextErr a := by rw [altNextErr]; positivity
  have hpow : (altNextErr a) ^ (1 / 3 : ℝ) ≤ ((1 / 8 : ℝ) * a) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (le_of_lt hpos1) h8 (by norm_num)
  rw [Real.mul_rpow (by norm_num) (le_of_lt ha0)] at hpow
  have h18 : (1 / 8 : ℝ) ^ (1 / 3 : ℝ) = 1 / 2 := by
    rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  rw [h18] at hpow
  exact hpow

/-- Inductive properties of `altErrSeq`: positivity, `≤ 10^(-60)`, and geometric cube-root decay
`a_{r+1}^(1/3) ≤ (1/2) * a_r^(1/3)`. -/
theorem altErrSeq_props (r : ℕ) :
    0 < altErrSeq r ∧
    altErrSeq r ≤ (10 : ℝ) ^ (-60 : ℤ) ∧
    (altErrSeq (r + 1)) ^ (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) * (altErrSeq r) ^ (1 / 3 : ℝ) := by
  induction r with
  | zero =>
    have h0pos : (0 : ℝ) < (10 : ℝ) ^ (-60 : ℤ) := by positivity
    exact ⟨h0pos, le_rfl, altNextErr_cubeRoot_le h0pos le_rfl⟩
  | succ r ih =>
    rcases ih with ⟨hr_pos, hr_60, _⟩
    have hr12 : altErrSeq r ≤ (10 : ℝ) ^ (-12 : ℤ) :=
      le_trans hr_60 (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have ⟨hle, _, h1pos, _, _⟩ := twoAlternations_err_le hr_pos hr12
    have h1_60 : altErrSeq (r + 1) ≤ (10 : ℝ) ^ (-60 : ℤ) := le_trans hle hr_60
    exact ⟨h1pos, h1_60, altNextErr_cubeRoot_le h1pos h1_60⟩

/-- Tetration tower growth of the inverse error bound: every double alternation (4 stages)
exponentiates `1 / altErrSeq` by at least base `2` (`3 * Nat.twoTower k ≤ 1 / altErrSeq (2*k)`). -/
theorem twoTower_le_inv_altErrSeq (k : ℕ) :
    3 * (Nat.twoTower k : ℝ) ≤ 1 / altErrSeq (2 * k) := by
  induction k with
  | zero =>
    simp only [Nat.twoTower_zero, Nat.cast_one, mul_one, altErrSeq]
    rw [one_div, ← zpow_neg]
    norm_num
  | succ k ih =>
    have ⟨hpos, h60, _⟩ := altErrSeq_props (2 * k)
    have h12 : altErrSeq (2 * k) ≤ (10 : ℝ) ^ (-12 : ℤ) :=
      le_trans h60 (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have ⟨_, _, _, _, h2pow⟩ := twoAlternations_err_le hpos h12
    have hstep_eq : altErrSeq (2 * (k + 1)) = altNextErr (altNextErr (altErrSeq (2 * k))) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]; rfl
    rw [hstep_eq, Nat.twoTower_succ, Nat.cast_pow, Nat.cast_ofNat]
    have h3le : (Nat.twoTower k : ℝ) + 2 ≤ 1 / altErrSeq (2 * k) := by
      have h1 : (1 : ℝ) ≤ (Nat.twoTower k : ℝ) := by exact_mod_cast Nat.twoTower_pos k
      linarith
    have h2mon : (2 : ℝ) ^ ((Nat.twoTower k : ℝ) + 2) ≤ (2 : ℝ) ^ (1 / altErrSeq (2 * k)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h3le
    have h2split : (2 : ℝ) ^ ((Nat.twoTower k : ℝ) + 2) = 4 * (2 : ℝ) ^ (Nat.twoTower k) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
      norm_num
      ring
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (Nat.twoTower k) by positivity]

/-- Inductive correctness and uniformly bounded discard sum (`main.tex:610-611`) for
`altStagesSeq r` applied after `eightStagePrefix`. -/
theorem altStagesSeq_bounds (r : ℕ) :
    let u₈ := evalProtocol initialOneThird eightStagePrefix
    let u := evalProtocol u₈ (altStagesSeq r)
    u.xRatio ≤ altErrSeq r ∧ u.yRatio ≤ altErrSeq r ∧ u.zRatio ≤ altErrSeq r ∧
    sumFailProbs u₈ (altStagesSeq r) ≤ 28 * ((10 : ℝ) ^ (-20 : ℤ)) * (1 - (1 / 2 : ℝ) ^ r) := by
  intro u₈
  have hgeom : ∀ j : ℕ, (altErrSeq j) ^ (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) ^ j * (10 : ℝ) ^ (-20 : ℤ) := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, one_mul, altErrSeq]
      have h60 : ((10 : ℝ) ^ (-60 : ℤ)) ^ (1 / 3 : ℝ) = (10 : ℝ) ^ (-20 : ℤ) := by
        rw [show (10 : ℝ) ^ (-60 : ℤ) = ((10 : ℝ) ^ (-20 : ℤ)) ^ (3 : ℕ) by
          rw [← zpow_natCast, ← zpow_mul]; norm_num]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [h60]
    | succ j ihj =>
      have ⟨_, _, hdec⟩ := altErrSeq_props j
      calc (altErrSeq (j + 1)) ^ (1 / 3 : ℝ)
          ≤ (1 / 2 : ℝ) * (altErrSeq j) ^ (1 / 3 : ℝ) := hdec
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * (10 : ℝ) ^ (-20 : ℤ)) := by linarith
        _ = (1 / 2 : ℝ) ^ (j + 1) * (10 : ℝ) ^ (-20 : ℤ) := by rw [pow_succ']; ring
  induction r with
  | zero =>
    have ⟨h8x, h8y, h8z⟩ := eightStagePrefix_ratios_le
    simp only [altStagesSeq_zero, evalProtocol_nil, altErrSeq_zero, sumFailProbs_nil, pow_zero,
      sub_self, mul_zero, le_rfl, and_true]
    exact ⟨h8x, h8y, h8z⟩
  | succ r ih =>
    rcases ih with ⟨hx, hy, hz, hsum⟩
    have ⟨hpos, h60, _⟩ := altErrSeq_props r
    have h1000 : altErrSeq r ≤ 1 / 1000 := by
      have h1 : (10 : ℝ) ^ (-60 : ℤ) ≤ (10 : ℝ) ^ (-3 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (10 : ℝ) ^ (-3 : ℤ) = 1 / 1000 := by norm_num
      exact le_trans h60 (h2 ▸ h1)
    have ⟨hx', hy', hz', hfail⟩ := oneAlternation_bounds hpos h1000 hx hy hz
    have hfail' : sumFailProbs (evalProtocol u₈ (altStagesSeq r)) (altRoundStages (altErrSeq r)) ≤
        14 * ((1 / 2 : ℝ) ^ r * (10 : ℝ) ^ (-20 : ℤ)) := by
      linarith [hgeom r]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [altStagesSeq, evalProtocol_append, altErrSeq] using hx'
    · simpa [altStagesSeq, evalProtocol_append, altErrSeq] using hy'
    · simpa [altStagesSeq, evalProtocol_append, altErrSeq] using hz'
    · rw [altStagesSeq, sumFailProbs_append]
      have hpow : (1 / 2 : ℝ) ^ (r + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by rw [pow_succ']
      linarith

/-- Uniform discard-sum convergence across arbitrarily many alternating rounds (`main.tex:610-611`):
for every `r : ℕ`, the sum of all stage discard probabilities after the 8-stage prefix is strictly
below `1 / 100` (independent of `r`), so the retry-overhead multiplier is uniformly `O(1)`. -/
theorem discard_sum_uniformly_bounded (r : ℕ) :
    sumFailProbs (evalProtocol initialOneThird eightStagePrefix) (altStagesSeq r) < 1 / 100 := by
  have ⟨_, _, _, hsum⟩ := altStagesSeq_bounds r
  have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
  have h20 : (10 : ℝ) ^ (-20 : ℤ) ≤ 1 / 10000 := by
    have h1 : (10 : ℝ) ^ (-20 : ℤ) ≤ (10 : ℝ) ^ (-4 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h4 : (10 : ℝ) ^ (-4 : ℤ) = 1 / 10000 := by norm_num
    exact h4 ▸ h1
  have h20_nn : (0 : ℝ) ≤ (10 : ℝ) ^ (-20 : ℤ) := by positivity
  have h1m : 1 - (1 / 2 : ℝ) ^ r ≤ 1 := by linarith
  have hprod : 28 * (10 : ℝ) ^ (-20 : ℤ) * (1 - (1 / 2 : ℝ) ^ r) ≤ 28 * (1 / 10000) := by
    calc 28 * (10 : ℝ) ^ (-20 : ℤ) * (1 - (1 / 2 : ℝ) ^ r)
        ≤ 28 * (10 : ℝ) ^ (-20 : ℤ) * 1 := by nlinarith
      _ ≤ 28 * (1 / 10000) := by linarith only [h20]
  linarith only [hsum, hprod]

/-- Headline Space Complexity Theorem (Abstract `main.tex:116`, Intro `main.tex:152`, Section 2.7
`main.tex:606-607`, Conclusion `main.tex:655`): for every target infidelity `ε > 0`, starting from
depolarizing entanglement of infidelity `1/3`, there exists a staged + boosted rep-code protocol
achieving infidelity `≤ ε` using at most `4 * Nat.logStar ⌈1 / ε⌉₊ + 9` qubits of noiseless storage
(`O(log*(1/ε))`), with post-prefix discard sum `< 1/100`. -/
theorem space_complexity_logStar {ε : ℝ} (hε : 0 < ε) :
    ∃ stages : List StageSpec,
      storageQubits stages = 4 * Nat.logStar ⌈1 / ε⌉₊ + 9 ∧
      (evalProtocol initialOneThird stages).infidelity ≤ ε := by
  set k := Nat.logStar ⌈1 / ε⌉₊
  refine ⟨eightStagePrefix ++ altStagesSeq (2 * k), ?_, ?_⟩
  · simp [storageQubits, eightStagePrefix, bootstrapStages, altStagesSeq_length]
    omega
  · rw [evalProtocol_append]
    have ⟨hx, hy, hz, _⟩ := altStagesSeq_bounds (2 * k)
    have hinf := OddsVec.infidelity_le_sum_ratios
      (evalProtocol (evalProtocol initialOneThird eightStagePrefix) (altStagesSeq (2 * k))).w_pos
    have htw : (⌈1 / ε⌉₊ : ℝ) ≤ (Nat.twoTower k : ℝ) := by
      exact_mod_cast Nat.le_twoTower_logStar ⌈1 / ε⌉₊
    have hceil : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
    have hinv := twoTower_le_inv_altErrSeq k
    have ⟨hpos, _, _⟩ := altErrSeq_props (2 * k)
    have h3 : 3 * (1 / ε) ≤ 1 / altErrSeq (2 * k) := by linarith
    have h3a : 3 * altErrSeq (2 * k) ≤ ε := by
      rw [le_div_iff₀ hpos] at h3
      have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt hε)
      have hcancel : ε * (3 * (1 / ε)) = 3 := by field_simp [ne_of_gt hε]
      nlinarith
    linarith

end Papers.arxiv_2311_10971
