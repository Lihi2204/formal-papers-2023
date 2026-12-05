module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nai-Hui Chia, Ching-Yi Lai, Han-Hsuan Lin,
   "Efficient learning of $t$-doped stabilizer states with single-copy measurements",
   arXiv:2308.07014, https://arxiv.org/abs/2308.07014, DOI:
   https://doi.org/10.22331/q-2024-02-12-1250. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2308_07014.LearnStabilizer
public import Papers.arxiv_2308_07014.SuffixPostSelect

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Learning Theorem for $t$-Doped Stabilizer States (`arXiv:2308.07014`, Theorem 10)

This module assembles **Algorithm 1 / Theorem 8** (`LearnStabilizer`), **Lemma 1** and **Lemma 3**
(`DecodingAndDoped`), **Lemma 9** (`StateTomography`), and single-copy decoding + post-selection
(`SuffixPostSelect`) to prove the main result of Chia–Lai–Lin (`arXiv:2308.07014`):

* **Theorem 10** (`theorem_final_learn`, `main.tex:647-655`):
  For any $n$-qubit $t$-doped stabilizer state $|\psi\rangle$ (`n ≥ 1`, `‖ψ‖ = 1`) and any precision
  $\epsilon > 0$, `learnTDopedAlgo n t ε` uses only single-copy Clifford measurements on
  $O(n^2 2^{2t} + 2^{4t} n^2 / \epsilon^8)$ copies of $|\psi\rangle$, runs in time
  $O(n^4 2^{2t} + 2^{4t} n^4 / \epsilon^8)$, and outputs a unit state $|\psi'\rangle$ satisfying
  $D(|\psi\rangle, |\psi'\rangle) < \epsilon$ with failure probability at most $2^{-n}$.
* **Log-doped polynomial-time corollary** (`theorem_final_learn_log_doped`, `main.tex:648, 653`):
  When $t \le c \log_2 n$, both sample and time complexities are polynomial in $n$ and $1/\epsilon$
  ($O(n^{2c+2} + n^{4c+2}/\epsilon^8)$ copies and $O(n^{2c+4} + n^{4c+4}/\epsilon^8)$ time; for
  $t \le \log_2 n$, $O(n^6/\epsilon^8)$ copies and $O(n^8/\epsilon^8)$ time).

## Main definitions

* `Papers.arxiv_2308_07014.learnTDopedAlgo`: single-copy Clifford learning algorithm for
  $t$-doped stabilizer states.

## Main results

* `Papers.arxiv_2308_07014.theorem_final_learn`: **Theorem 10** (`\label{thm:final-learn}`,
  `main.tex:647-655`).
* `Papers.arxiv_2308_07014.theorem_final_learn_log_doped`: polynomial-time corollary for
  $t = O(\log n)$ (`main.tex:648, 653`).
-/

namespace Papers.arxiv_2308_07014

open InformationTheory.Coding Matrix
open scoped BigOperators Matrix InnerProductSpace

public section

/-! ### 1. Classical `m`-qubit Rademacher seed sampler embedded in `SingleCopyAlgo n` -/

private noncomputable def rademacherEquivAux (m : ℕ) :
    Fin (2 ^ (2 ^ m)) ≃ ((Fin m → ZMod 2) → ZMod 2) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin])).symm

private noncomputable def sampleOneRademacherOn (n m : ℕ) :
    SingleCopyAlgo n ((Fin m → ZMod 2) → ZMod 2) :=
  .sampleUniform (2 ^ (2 ^ m)) (by positivity) fun idx ↦ .done (rademacherEquivAux m idx) 0

private lemma sampleCount_sampleOneRademacherOn (n m : ℕ) :
    (sampleOneRademacherOn n m).sampleCount = 0 := by
  simp [sampleOneRademacherOn]

private lemma timeCost_sampleOneRademacherOn (n m : ℕ) :
    (sampleOneRademacherOn n m).timeCost = 2 ^ m + 1 := by
  simp [sampleOneRademacherOn, Nat.log_pow (by norm_num : 1 < 2)]

private lemma run_sampleOneRademacherOn (n m : ℕ) (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1)
    (b : (Fin m → ZMod 2) → ZMod 2) :
    (sampleOneRademacherOn n m).run ψ hψ b = ((2 ^ (2 ^ m) : ℕ) : ENNReal)⁻¹ := by
  simp only [sampleOneRademacherOn, SingleCopyAlgo.run_sampleUniform, SingleCopyAlgo.run_done,
    PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single ((rademacherEquivAux m).symm b)]
  · simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  · intro idx _ hidx
    have hne : rademacherEquivAux m idx ≠ b := fun h ↦
      hidx ((rademacherEquivAux m).injective (by simpa using h))
    simp [PMF.pure_apply, Ne.symm hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private noncomputable def sampleRademacherOn (n m R : ℕ) :
    SingleCopyAlgo n (Fin R → (Fin m → ZMod 2) → ZMod 2) :=
  SingleCopyAlgo.replicate R (sampleOneRademacherOn n m)

private lemma sampleCount_sampleRademacherOn (n m R : ℕ) :
    (sampleRademacherOn n m R).sampleCount = 0 := by
  have hle := SingleCopyAlgo.sampleCount_replicate_le R (sampleOneRademacherOn n m)
  rw [sampleCount_sampleOneRademacherOn, mul_zero] at hle
  exact Nat.eq_zero_of_le_zero hle

private lemma timeCost_sampleRademacherOn_le (n m R : ℕ) :
    (sampleRademacherOn n m R).timeCost ≤ R * (2 ^ m + 1) := by
  simpa [sampleRademacherOn, timeCost_sampleOneRademacherOn] using
    SingleCopyAlgo.timeCost_replicate_le R (sampleOneRademacherOn n m)

private lemma run_sampleRademacherOn (n m R : ℕ) (ψ : QubitHilbert (Fin n)) (hψ : ‖ψ‖ = 1)
    (s : Fin R → (Fin m → ZMod 2) → ZMod 2) :
    (sampleRademacherOn n m R).run ψ hψ s = ∏ _ : Fin R, ((2 ^ (2 ^ m) : ℕ) : ENNReal)⁻¹ := by
  rw [sampleRademacherOn, run_replicate_apply]
  exact Finset.prod_congr rfl fun i _ ↦ run_sampleOneRademacherOn n m ψ hψ (s i)

/-! ### 2. Single-copy $t$-doped stabilizer learning algorithm (`learnTDopedAlgo`) -/

/-- Sub-budget failure probability `δSub n = 2^{-(n + 3)} = (1/8) · 2^{-n}` for Stage 2/3. -/
noncomputable def subBudgetDelta (n : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (n + 3)

/-- Post-selected suffix sample count `M = max (tomographySamples m (ε/2) (2^{-(n+3)})) (64n + 64)`.
-/
noncomputable def postSelectSamples (n m : ℕ) (ε : ℝ) : ℕ :=
  max (tomographySamples m (ε / 2) (subBudgetDelta n)) (64 * n + 64)

private noncomputable def stage2Finish {n : ℕ} (ε : ℝ) (out : StabilizerGeneratorOutput n)
    (raw : Fin (2 * postSelectSamples n (n - out.rank) ε) →
      Fin (2 ^ (n - out.rank) + 1) × (Fin n → ZMod 2)) :
    SingleCopyAlgo n (QubitHilbert (Fin n)) :=
  (sampleRademacherOn n (n - out.rank) (tomographyRestarts (subBudgetDelta n))).bind
    fun seeds ↦
      (extractPassing out.rank out.rank_le
        (2 * postSelectSamples n (n - out.rank) ε)
        (postSelectSamples n (n - out.rank) ε) raw).elim
        (.done (ketZero n) 0)
        fun f ↦
          .done (CliffordCircuit.eval
              (CliffordCircuit.inv (decodingCircuitOfGenerators out.rank_le out.gens).val)
              (padZeroKet out.rank out.rank_le
                (tomographyPostProcess (n - out.rank)
                  (postSelectSamples n (n - out.rank) ε)
                  (tomographyRestarts (subBudgetDelta n))
                  (tomographyIterSteps (n - out.rank) (ε / 2))
                  (tomographyRestarts_pos (subBudgetDelta n)) f seeds)))
            (2 * postSelectSamples n (n - out.rank) ε * n +
              tomographyPostProcessOps (n - out.rank)
                (postSelectSamples n (n - out.rank) ε)
                (tomographyRestarts (subBudgetDelta n))
                (tomographyIterSteps (n - out.rank) (ε / 2)) +
              (decodingCircuitOfGenerators out.rank_le out.gens).val.length)

/-- Stage 2/3 continuation after Stage 1 outputs `out : StabilizerGeneratorOutput n`:
computes the decoding/encoding Clifford circuit `W`/`V = W†` (`Lemma 1`), runs `2M` single-copy
measurements of `W ++ embedSuffixCircuit (mubCircuit (n - out.rank) k)`, extracts the first `M`
prefix-zero outcomes, performs randomized power-iteration tomography (`Lemma 9`) on the
`(n - out.rank)`-qubit suffix state, and outputs `V (|0^{out.rank}⟩ ⊗ |φ'⟩)`. -/
noncomputable def learnTDopedStage2 (n t : ℕ) (ε : ℝ) (out : StabilizerGeneratorOutput n) :
    SingleCopyAlgo n (QubitHilbert (Fin n)) :=
  if n - 2 * t ≤ out.rank then
    if n - out.rank = 0 then
      .done (CliffordCircuit.eval
          (CliffordCircuit.inv (decodingCircuitOfGenerators out.rank_le out.gens).val)
          (padZeroKet out.rank out.rank_le (ketZero (n - out.rank))))
        ((decodingCircuitOfGenerators out.rank_le out.gens).ops +
          (decodingCircuitOfGenerators out.rank_le out.gens).val.length)
    else
      SingleCopyAlgo.addTime (decodingCircuitOfGenerators out.rank_le out.gens).ops
        ((SingleCopyAlgo.replicate (2 * postSelectSamples n (n - out.rank) ε)
            (postSelectMubStep out.rank out.rank_le
              (decodingCircuitOfGenerators out.rank_le out.gens).val)).bind
          (stage2Finish ε out))
  else
    .done (ketZero n) 0

/-- Single-copy Clifford learning algorithm for unknown $n$-qubit $t$-doped stabilizer states
(`Theorem 10`, `main.tex:647-655`):
1. If `n = 0` or `1 < ε`, returns `|0^n⟩` directly (`0` samples, `1` op).
2. If `n ≤ 2t`, runs single-copy MUB tomography (`tomographyAlgo n (ε / 2) (2^{-n})`) directly.
3. Otherwise (`1 ≤ n`, `ε ≤ 1`, `2t < n`), runs **Algorithm 1** (`learnStabilizerAlgo`) with
   tolerance `min (ε / 4) (1 / 4)` to learn a rank `≥ n - 2t` approximate stabilizer group `S`,
   followed by `learnTDopedStage2` (decoding + single-copy MUB post-selection + randomized power
   iteration + re-encoding). -/
noncomputable def learnTDopedAlgo (n t : ℕ) (ε : ℝ) : SingleCopyAlgo n (QubitHilbert (Fin n)) :=
  @ite _ (n = 0 ∨ 1 < ε) (Classical.propDecidable _)
    (.done (ketZero n) 1)
    (if n ≤ 2 * t then
      tomographyAlgo n (ε / 2) ((2 : ℝ)⁻¹ ^ n)
    else
      (learnStabilizerAlgo n (2 * t) (min (ε / 4) (1 / 4))).bind (learnTDopedStage2 n t ε))

/-! ### 3. Parameter bounds, sample complexity, and runtime analysis -/

private lemma subBudgetDelta_pos (n : ℕ) : 0 < subBudgetDelta n := by
  dsimp only [subBudgetDelta]; positivity

private lemma subBudgetDelta_le_one (n : ℕ) : subBudgetDelta n ≤ 1 := by
  dsimp only [subBudgetDelta]
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma four_div_subBudgetDelta (n : ℕ) :
    4 / subBudgetDelta n = (2 : ℝ) ^ (n + 5) := by
  dsimp only [subBudgetDelta]
  rw [inv_pow, div_inv_eq_mul]
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, ← pow_add]
  congr 1; omega

private lemma postSelectSamples_mono {n m₁ m₂ : ℕ} {ε : ℝ} (hm : m₁ ≤ m₂) :
    postSelectSamples n m₁ ε ≤ postSelectSamples n m₂ ε :=
  max_le_max
    (tomographySamples_mono hm (subBudgetDelta_pos n)
      ((subBudgetDelta_le_one n).trans (by norm_num)))
    le_rfl

private lemma inv_pow_le_inv_pow_eight {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {k : ℕ} (hk : k ≤ 8) :
    1 / ε ^ k ≤ 1 / ε ^ 8 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow : ε ^ 8 ≤ ε ^ k := pow_le_pow_of_le_one hε0.le hε1 hk
  linarith

private lemma postSelectSamples_le {n t m : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hm_le_n : m ≤ n) (hm_le_2t : m ≤ 2 * t) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (postSelectSamples n m ε : ℝ) ≤
      350000 * ((2 : ℝ) ^ (2 * t) * (n : ℝ) / ε ^ 4) := by
  have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hm_r : (m : ℝ) ≤ n := Nat.cast_le.mpr hm_le_n
  have h2m_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 * t) :=
    pow_le_pow_right₀ (by norm_num) hm_le_2t
  have h2t_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * t) := one_le_pow₀ (by norm_num)
  have hε4_le1 : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hunit_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * t) * (n : ℝ) / ε ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
  have hlog_4_sub : Real.log (4 / subBudgetDelta n) ≤ (n : ℝ) + 5 := by
    rw [four_div_subBudgetDelta, Real.log_pow]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog_nn : 0 ≤ Real.log (4 / subBudgetDelta n) := by
    rw [four_div_subBudgetDelta]
    exact Real.log_nonneg (one_le_pow₀ (by norm_num))
  dsimp only [postSelectSamples]
  rw [Nat.cast_max]
  refine max_le ?_ ?_
  · have htom := tomographySamples_le_add_two (n := m) (ε := ε / 2)
      (subBudgetDelta_pos n) ((subBudgetDelta_le_one n).trans (by norm_num))
    have hlin : (m : ℝ) + Real.log (4 / subBudgetDelta n) + 2 ≤ 9 * (n : ℝ) := by linarith
    have hnum : 2048 * (2 ^ m : ℝ) * ((m : ℝ) + Real.log (4 / subBudgetDelta n) + 2) ≤
        2048 * (2 : ℝ) ^ (2 * t) * (9 * (n : ℝ)) := by
      have h1 : 2048 * (2 ^ m : ℝ) ≤ 2048 * (2 : ℝ) ^ (2 * t) := by linarith
      exact mul_le_mul h1 hlin (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
    have hdiv : 2048 * (2 ^ m : ℝ) * ((m : ℝ) + Real.log (4 / subBudgetDelta n) + 2) /
        (ε / 2) ^ 4 ≤ 294912 * ((2 : ℝ) ^ (2 * t) * (n : ℝ) / ε ^ 4) := by
      have h1 := div_le_div_of_nonneg_right hnum (show (0 : ℝ) ≤ (ε / 2) ^ 4 by positivity)
      have h2 : 2048 * (2 : ℝ) ^ (2 * t) * (9 * (n : ℝ)) / (ε / 2) ^ 4 =
          294912 * ((2 : ℝ) ^ (2 * t) * (n : ℝ) / ε ^ 4) := by ring
      linarith
    linarith
  · push_cast
    have h64 : 64 * (n : ℝ) + 64 ≤ 128 * ((2 : ℝ) ^ (2 * t) * (n : ℝ) / ε ^ 4) := by
      have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (2 * t) * (n : ℝ) / ε ^ 4 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    linarith

private lemma tomographyRestarts_subBudget_le {n : ℕ} (hn : 1 ≤ n) :
    (tomographyRestarts (subBudgetDelta n) : ℝ) ≤ 125 * (n : ℝ) := by
  have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
  have heq : 2 / subBudgetDelta n = (2 : ℝ) ^ (n + 4) := by
    dsimp only [subBudgetDelta]
    rw [inv_pow, div_inv_eq_mul, pow_add, pow_add]
    ring
  have hlog_le : Real.log (2 / subBudgetDelta n) ≤ (n : ℝ) + 4 := by
    rw [heq, Real.log_pow]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have htom := tomographyRestarts_le_add_two (subBudgetDelta_pos n)
    ((subBudgetDelta_le_one n).trans (by norm_num))
  linarith

/-- Sample complexity bound of `learnTDopedAlgo n t ε`:
at most $2 \cdot 10^6 \cdot (n^2 2^{2t} + 2^{4t} n^2 / \epsilon^8) =
O(n^2 2^{2t} + 2^{4t} n^2 / \epsilon^8)$ single-copy measurements for all `n ≥ 1`, `t : ℕ`,
and `ε > 0`. -/
theorem sampleCount_learnTDopedAlgo_le {n : ℕ} (hn : 1 ≤ n) (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ((learnTDopedAlgo n t ε).sampleCount : ℝ) ≤
      2000000 * ((n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * t) + (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2 / ε ^ 8) := by
  have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h2t_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * t) := one_le_pow₀ (by norm_num)
  have h2t_sq : (2 : ℝ) ^ (4 * t) = (2 : ℝ) ^ (2 * t) * (2 : ℝ) ^ (2 * t) := by
    rw [← pow_add]; congr 1; omega
  have hbase_nn : 0 ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * t) +
      (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2 / ε ^ 8 := by positivity
  unfold learnTDopedAlgo
  split_ifs with htriv hsmall
  · simp only [SingleCopyAlgo.sampleCount_done, Nat.cast_zero]
    positivity
  · push Not at htriv
    have hε1 : ε ≤ 1 := htriv.2
    have hδ0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    have hδ1 : (2 : ℝ)⁻¹ ^ n ≤ 1 / 2 := by
      have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
      rw [inv_pow, one_div]
      exact inv_anti₀ (by norm_num) (by simpa using hpow)
    have hsc := sampleCount_tomographyAlgo_le hn (show 0 < ε / 2 by linarith)
      (by linarith) hδ0 hδ1
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    have hlog : Real.log (1 / (2 : ℝ)⁻¹ ^ n) ≤ (n : ℝ) := by
      rw [one_div, inv_pow, inv_inv, Real.log_pow]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h2n_le : (2 ^ n : ℝ) ≤ (2 : ℝ) ^ (2 * t) := pow_le_pow_right₀ (by norm_num) hsmall
    have h2t_le4t : (2 : ℝ) ^ (2 * t) ≤ (2 : ℝ) ^ (4 * t) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hinv4_le8 : 1 / ε ^ 4 ≤ 1 / ε ^ 8 := inv_pow_le_inv_pow_eight hε hε1 (by omega)
    have hmid : (2 ^ n : ℝ) * (n : ℝ) * Real.log (1 / (2 : ℝ)⁻¹ ^ n) / (ε / 2) ^ 4 ≤
        16 * ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2 / ε ^ 8) := by
      have hnum : (2 ^ n : ℝ) * (n : ℝ) * Real.log (1 / (2 : ℝ)⁻¹ ^ n) ≤
          (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2 := by
        have h1 : (2 ^ n : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ (4 * t) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (h2n_le.trans h2t_le4t) (by positivity)
        have h2 : (2 ^ n : ℝ) * (n : ℝ) * Real.log (1 / (2 : ℝ)⁻¹ ^ n) ≤
            ((2 : ℝ) ^ (4 * t) * (n : ℝ)) * (n : ℝ) :=
          mul_le_mul h1 hlog (Real.log_nonneg (by
            rw [one_div, inv_pow, inv_inv]; exact one_le_pow₀ (by norm_num))) (by positivity)
        linarith [show ((2 : ℝ) ^ (4 * t) * (n : ℝ)) * (n : ℝ) =
          (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2 by ring]
      have hdiv := div_le_div_of_nonneg_right hnum (show (0 : ℝ) ≤ (ε / 2) ^ 4 by positivity)
      have hrew : (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2 / (ε / 2) ^ 4 =
          16 * ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2) * (1 / ε ^ 4) := by ring
      have hrew2 : 16 * ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2 / ε ^ 8) =
          16 * ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2) * (1 / ε ^ 8) := by ring
      rw [hrew] at hdiv
      rw [hrew2]
      exact hdiv.trans (mul_le_mul_of_nonneg_left hinv4_le8 (by positivity))
    have hnn1 : 0 ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * t) := by positivity
    have hnn2 : 0 ≤ (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2 / ε ^ 8 := by positivity
    linarith
  · push Not at htriv hsmall
    have hε1 : ε ≤ 1 := htriv.2
    have hmin_eq : min (ε / 4) (1 / 4 : ℝ) = ε / 4 := min_eq_left (by linarith)
    -- Bound Stage 2 sample count uniformly over all `out : StabilizerGeneratorOutput n`.
    let S2 : ℕ := 2 * postSelectSamples n (2 * t) ε
    have hS2_mono : ∀ out : StabilizerGeneratorOutput n,
        (learnTDopedStage2 n t ε out).sampleCount ≤ S2 := by
      intro out
      unfold learnTDopedStage2
      split_ifs with hrank hm0
      · simp
      · simp only [SingleCopyAlgo.sampleCount_addTime]
        refine (SingleCopyAlgo.sampleCount_bind_le _ _ (S := 0) fun raw ↦ ?_).trans ?_
        · dsimp only [stage2Finish]
          refine (SingleCopyAlgo.sampleCount_bind_le _ _ (S := 0) fun seeds ↦ ?_).trans ?_
          · cases extractPassing out.rank out.rank_le
              (2 * postSelectSamples n (n - out.rank) ε)
              (postSelectSamples n (n - out.rank) ε) raw <;> simp
          · rw [sampleCount_sampleRademacherOn]
        · rw [add_zero]
          have hrep := SingleCopyAlgo.sampleCount_replicate_le
            (2 * postSelectSamples n (n - out.rank) ε)
            (postSelectMubStep out.rank out.rank_le
              (decodingCircuitOfGenerators out.rank_le out.gens).val)
          rw [sampleCount_postSelectMubStep, mul_one] at hrep
          refine hrep.trans (Nat.mul_le_mul_left 2 (postSelectSamples_mono (by omega)))
      · simp
    have hsc_nat := SingleCopyAlgo.sampleCount_bind_le
      (learnStabilizerAlgo n (2 * t) (min (ε / 4) (1 / 4))) (learnTDopedStage2 n t ε) hS2_mono
    have hsc_r : ((SingleCopyAlgo.bind (learnStabilizerAlgo n (2 * t) (min (ε / 4) (1 / 4)))
        (learnTDopedStage2 n t ε)).sampleCount : ℝ) ≤
        ((learnStabilizerAlgo n (2 * t) (min (ε / 4) (1 / 4))).sampleCount : ℝ) + (S2 : ℝ) := by
      exact_mod_cast hsc_nat
    have h1 := sampleCount_learnStabilizerAlgo_le n (2 * t) (ε := min (ε / 4) (1 / 4))
      (lt_min (by linarith) (by norm_num))
    rw [hmin_eq] at h1 hsc_r ⊢
    have h2 : (S2 : ℝ) ≤ 700000 * ((2 : ℝ) ^ (2 * t) * (n : ℝ) / ε ^ 4) := by
      dsimp only [S2]
      push_cast
      have hps := postSelectSamples_le hn (by omega : 2 * t ≤ n) le_rfl hε hε1
      linarith
    have hε2_le8 : (n : ℝ) ^ 2 / (ε / 4) ^ 2 ≤ 16 * ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2 / ε ^ 8) := by
      have hrew1 : (n : ℝ) ^ 2 / (ε / 4) ^ 2 = 16 * (n : ℝ) ^ 2 * (1 / ε ^ 2) := by ring
      have hrew2 : 16 * ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2 / ε ^ 8) =
          16 * ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2) * (1 / ε ^ 8) := by ring
      rw [hrew1, hrew2]
      have h2t4 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * t) := one_le_pow₀ (by norm_num)
      have hinv : 1 / ε ^ 2 ≤ 1 / ε ^ 8 := inv_pow_le_inv_pow_eight hε hε1 (by omega)
      exact mul_le_mul (by nlinarith [sq_nonneg (n : ℝ)]) hinv (by positivity) (by positivity)
    have hps_le_main : (2 : ℝ) ^ (2 * t) * (n : ℝ) / ε ^ 4 ≤
        (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2 / ε ^ 8 := by
      have h2le : (2 : ℝ) ^ (2 * t) ≤ (2 : ℝ) ^ (4 * t) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hnle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hinv : 1 / ε ^ 4 ≤ 1 / ε ^ 8 := inv_pow_le_inv_pow_eight hε hε1 (by omega)
      have hrew1 : (2 : ℝ) ^ (2 * t) * (n : ℝ) / ε ^ 4 =
          ((2 : ℝ) ^ (2 * t) * (n : ℝ)) * (1 / ε ^ 4) := by ring
      have hrew2 : (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2 / ε ^ 8 =
          ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2) * (1 / ε ^ 8) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul (mul_le_mul h2le hnle (by positivity) (by positivity)) hinv
        (by positivity) (by positivity)
    have hnn1 : 0 ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * t) := by positivity
    have hnn2 : 0 ≤ (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2 / ε ^ 8 := by positivity
    linarith

private lemma stage2_timeCost_arith {n t m M R T : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hm_le_n : m ≤ n) (hm_le_2t : m ≤ 2 * t) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM_le : (M : ℝ) ≤ 350000 * ((2 : ℝ) ^ (2 * t) * (n : ℝ) / ε ^ 4))
    (hR_le : (R : ℝ) ≤ 125 * (n : ℝ))
    (hT_le : (T : ℝ) + 1 ≤ 12 * (n : ℝ) / ε) :
    (50 * n * n ^ 2 +
        (2 * M * (14 * m ^ 3 + 3 * m ^ 2 + 11 * m + 3 * n * (3 * n + 9) + n + 2) +
          (R * (2 ^ m + 1) + (2 * M * n + tomographyPostProcessOps m M R T +
            3 * n * (3 * n + 9)))) : ℝ) ≤
      60000000 * ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4 / ε ^ 8) := by
  have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hm_r : (m : ℝ) ≤ n := Nat.cast_le.mpr hm_le_n
  have h2m_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 * t) := pow_le_pow_right₀ (by norm_num) hm_le_2t
  have h2t_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * t) := one_le_pow₀ (by norm_num)
  have h2t_le4t : (2 : ℝ) ^ (2 * t) ≤ (2 : ℝ) ^ (4 * t) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2t_sq : (2 : ℝ) ^ (4 * t) = (2 : ℝ) ^ (2 * t) * (2 : ℝ) ^ (2 * t) := by
    rw [← pow_add]; congr 1; omega
  set U : ℝ := (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4 / ε ^ 8
  have hU_nn : 0 ≤ U := by dsimp only [U]; positivity
  have hinv4_le8 : (1 : ℝ) / ε ^ 4 ≤ 1 / ε ^ 8 := inv_pow_le_inv_pow_eight hε0 hε1 (by omega)
  have hinv1_le8 : (1 : ℝ) / ε ≤ 1 / ε ^ 8 := by
    simpa [pow_one] using inv_pow_le_inv_pow_eight hε0 hε1 (k := 1) (by omega)
  have h1_le_inv8 : (1 : ℝ) ≤ 1 / ε ^ 8 := by
    simpa [pow_zero] using inv_pow_le_inv_pow_eight hε0 hε1 (k := 0) (by omega)
  have hstep_le : (14 * (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 + 11 * (m : ℝ) +
      3 * (n : ℝ) * (3 * (n : ℝ) + 9) + (n : ℝ) + 2) ≤ 67 * (n : ℝ) ^ 3 := by
    have hm2 : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hm3 : (m : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hm_r 3
    have hn2_le3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
    nlinarith [sq_nonneg (n : ℝ)]
  have hA_le_U : (2 : ℝ) ^ (2 * t) * (n : ℝ) ^ 4 / ε ^ 4 ≤ U := by
    dsimp only [U]
    have hs1 : (2 : ℝ) ^ (2 * t) * (n : ℝ) ^ 4 / ε ^ 4 =
        ((2 : ℝ) ^ (2 * t) * (n : ℝ) ^ 4) * (1 / ε ^ 4) := by ring
    have hs2 : (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4 / ε ^ 8 =
        ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4) * (1 / ε ^ 8) := by ring
    rw [hs1, hs2]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h2t_le4t (by positivity)) hinv4_le8
      (by positivity) (by positivity)
  have hterm0 : 50 * (n : ℝ) * (n : ℝ) ^ 2 + 3 * (n : ℝ) * (3 * (n : ℝ) + 9) ≤ 86 * U := by
    have hpoly : 50 * (n : ℝ) * (n : ℝ) ^ 2 + 3 * (n : ℝ) * (3 * (n : ℝ) + 9) ≤
        86 * (n : ℝ) ^ 4 := by
      have hn3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
        have : (n : ℝ) ^ 3 * 1 ≤ (n : ℝ) ^ 3 * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hn_r (by positivity)
        linarith [show (n : ℝ) ^ 3 * (n : ℝ) = (n : ℝ) ^ 4 by ring]
      nlinarith [sq_nonneg (n : ℝ)]
    have hn4_le_U : (n : ℝ) ^ 4 ≤ U := by
      dsimp only [U]
      have h1 : (n : ℝ) ^ 4 * 1 ≤ (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4 * (1 / ε ^ 8) :=
        mul_le_mul (by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4]) h1_le_inv8
          (by norm_num) (by positivity)
      rw [mul_one_div] at h1; linarith
    linarith
  have hterm1 : 2 * (M : ℝ) * (14 * (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 + 11 * (m : ℝ) +
      3 * (n : ℝ) * (3 * (n : ℝ) + 9) + (n : ℝ) + 2) ≤ 47000000 * U := by
    have h1 := mul_le_mul (show 2 * (M : ℝ) ≤ 700000 * ((2 : ℝ) ^ (2 * t) * (n : ℝ) / ε ^ 4) by
      linarith) hstep_le (by positivity) (by positivity)
    have hrew : 700000 * ((2 : ℝ) ^ (2 * t) * (n : ℝ) / ε ^ 4) * (67 * (n : ℝ) ^ 3) =
        46900000 * ((2 : ℝ) ^ (2 * t) * (n : ℝ) ^ 4 / ε ^ 4) := by ring
    linarith
  have hterm2 : (R : ℝ) * ((2 : ℝ) ^ m + 1) ≤ 250 * U := by
    have h1 : (R : ℝ) * ((2 : ℝ) ^ m + 1) ≤ (125 * (n : ℝ)) * (2 * (2 : ℝ) ^ (2 * t)) :=
      mul_le_mul hR_le (by linarith) (by positivity) (by positivity)
    have h2 : (n : ℝ) * (2 : ℝ) ^ (2 * t) ≤ U := by
      dsimp only [U]
      have hn4 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
        have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have h4 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by nlinarith [sq_nonneg (n : ℝ)]
        linarith
      have h3 : (2 : ℝ) ^ (2 * t) * (n : ℝ) * 1 ≤
          (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4 * (1 / ε ^ 8) :=
        mul_le_mul (mul_le_mul h2t_le4t hn4 (by positivity) (by positivity)) h1_le_inv8
          (by norm_num) (by positivity)
      rw [mul_one_div] at h3; linarith
    have hrew : (125 * (n : ℝ)) * (2 * (2 : ℝ) ^ (2 * t)) =
        250 * ((n : ℝ) * (2 : ℝ) ^ (2 * t)) := by
      ring
    linarith
  have hterm3 : 2 * (M : ℝ) * (n : ℝ) + (M : ℝ) * ((m : ℝ) + 1) ≤ 1400000 * U := by
    have h1 : 2 * (M : ℝ) * (n : ℝ) + (M : ℝ) * ((m : ℝ) + 1) ≤ (M : ℝ) * (4 * (n : ℝ)) := by
      have hlin : 2 * (n : ℝ) + ((m : ℝ) + 1) ≤ 4 * (n : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg (α := ℝ) M)
      linarith
    have h2 : (M : ℝ) * (4 * (n : ℝ)) ≤
        (350000 * ((2 : ℝ) ^ (2 * t) * (n : ℝ) / ε ^ 4)) * (4 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hM_le (by positivity)
    have h3 : (2 : ℝ) ^ (2 * t) * (n : ℝ) ^ 2 / ε ^ 4 ≤
        (2 : ℝ) ^ (2 * t) * (n : ℝ) ^ 4 / ε ^ 4 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn_r
      have hn24 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
        rw [show (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 by ring]
        nlinarith only [hn2_ge1]
      exact mul_le_mul_of_nonneg_left hn24 (by positivity)
    have hrew : (350000 * ((2 : ℝ) ^ (2 * t) * (n : ℝ) / ε ^ 4)) * (4 * (n : ℝ)) =
        1400000 * ((2 : ℝ) ^ (2 * t) * (n : ℝ) ^ 2 / ε ^ 4) := by ring
    linarith only [h1, h2, h3, hrew, hA_le_U]
  have hterm4 : (R : ℝ) * ((T : ℝ) + 1) *
      (((2 : ℝ) ^ m + 1) * (6 * (m : ℝ) ^ 2 + 20 * (m : ℝ) + 4) * (2 : ℝ) ^ m + (2 : ℝ) ^ m) ≤
      100000 * U := by
    have hmat : ((2 : ℝ) ^ m + 1) * (6 * (m : ℝ) ^ 2 + 20 * (m : ℝ) + 4) * (2 : ℝ) ^ m +
        (2 : ℝ) ^ m ≤ 61 * (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2 := by
      have hpoly : 6 * (m : ℝ) ^ 2 + 20 * (m : ℝ) + 4 ≤ 30 * (n : ℝ) ^ 2 := by
        have hm2 : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
          nlinarith only [hm_r, Nat.cast_nonneg (α := ℝ) m]
        have hn12 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r]
        linarith only [hn_r, hm_r, hm2, hn12]
      have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have h1 : ((2 : ℝ) ^ m + 1) * (6 * (m : ℝ) ^ 2 + 20 * (m : ℝ) + 4) ≤
          (2 * (2 : ℝ) ^ (2 * t)) * (30 * (n : ℝ) ^ 2) :=
        mul_le_mul (by linarith only [h2m_le, h2t_ge1]) hpoly (by positivity) (by positivity)
      have h2 := mul_le_mul h1 h2m_le (by positivity) (by positivity)
      have h3 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2 := by
        have h4 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (4 * t) := h2m_le.trans h2t_le4t
        have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn_r
        have h4_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * t) := by positivity
        nlinarith only [h4, hn2_ge1, h4_nn]
      have h2eq : (2 * (2 : ℝ) ^ (2 * t)) * (30 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (2 * t) =
          60 * (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2 := by rw [h2t_sq]; ring
      linarith only [h2, h3, h2eq]
    have hRT : (R : ℝ) * ((T : ℝ) + 1) ≤ 1500 * (n : ℝ) ^ 2 / ε := by
      have h := mul_le_mul hR_le hT_le (by positivity) (by positivity)
      have hrew : (125 * (n : ℝ)) * (12 * (n : ℝ) / ε) = 1500 * (n : ℝ) ^ 2 / ε := by ring
      linarith only [h, hrew]
    have hprod := mul_le_mul hRT hmat (by positivity) (by positivity)
    have hcomb : (1500 * (n : ℝ) ^ 2 / ε) * (61 * (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2) ≤
        100000 * U := by
      have h1 := mul_le_mul_of_nonneg_left hinv1_le8
        (show (0 : ℝ) ≤ 91500 * ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4) by positivity)
      have hs1 : (1500 * (n : ℝ) ^ 2 / ε) * (61 * (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2) =
          91500 * ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4) * (1 / ε) := by ring
      have hs2 : ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4) * (1 / ε ^ 8) = U := by
        dsimp only [U]; ring
      rw [← hs1, mul_assoc 91500, hs2] at h1
      linarith only [h1, hU_nn]
    exact hprod.trans hcomb
  have hcast :
      (50 * n * n ^ 2 +
          (2 * M * (14 * m ^ 3 + 3 * m ^ 2 + 11 * m + 3 * n * (3 * n + 9) + n + 2) +
            (R * (2 ^ m + 1) + (2 * M * n + tomographyPostProcessOps m M R T +
              3 * n * (3 * n + 9)))) : ℝ) =
        (50 * (n : ℝ) * (n : ℝ) ^ 2 + 3 * (n : ℝ) * (3 * (n : ℝ) + 9)) +
        (2 * (M : ℝ) * (14 * (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 + 11 * (m : ℝ) +
            3 * (n : ℝ) * (3 * (n : ℝ) + 9) + (n : ℝ) + 2)) +
        ((R : ℝ) * ((2 : ℝ) ^ m + 1)) +
        (2 * (M : ℝ) * (n : ℝ) + (M : ℝ) * ((m : ℝ) + 1)) +
        ((R : ℝ) * ((T : ℝ) + 1) *
          (((2 : ℝ) ^ m + 1) * (6 * (m : ℝ) ^ 2 + 20 * (m : ℝ) + 4) * (2 : ℝ) ^ m +
            (2 : ℝ) ^ m)) := by
    rw [tomographyPostProcessOps_eq]
    push_cast; ring
  rw [hcast]
  linarith only [hterm0, hterm1, hterm2, hterm3, hterm4, hU_nn]

/-- Runtime bound of `learnTDopedAlgo n t ε`:
at most $10^9 \cdot (n^4 2^{2t} + 2^{4t} n^4 / \epsilon^8) =
O(n^4 2^{2t} + 2^{4t} n^4 / \epsilon^8)$ elementary operations for all `n ≥ 1`, `t : ℕ`,
and `ε > 0`. -/
theorem timeCost_learnTDopedAlgo_le {n : ℕ} (hn : 1 ≤ n) (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ((learnTDopedAlgo n t ε).timeCost : ℝ) ≤
      1000000000 * ((n : ℝ) ^ 4 * (2 : ℝ) ^ (2 * t) + (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4 / ε ^ 8) := by
  have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h2t_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * t) := one_le_pow₀ (by norm_num)
  have h2t_le4t : (2 : ℝ) ^ (2 * t) ≤ (2 : ℝ) ^ (4 * t) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2t_sq : (2 : ℝ) ^ (4 * t) = (2 : ℝ) ^ (2 * t) * (2 : ℝ) ^ (2 * t) := by
    rw [← pow_add]; congr 1; omega
  unfold learnTDopedAlgo
  split_ifs with htriv hsmall
  · simp only [SingleCopyAlgo.timeCost_done, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 4 * (2 : ℝ) ^ (2 * t) := by
      have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn_r
      nlinarith
    have h2 : 0 ≤ (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4 / ε ^ 8 := by positivity
    linarith
  · push Not at htriv
    have hε1 : ε ≤ 1 := htriv.2
    have hδ0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    have hδ1 : (2 : ℝ)⁻¹ ^ n ≤ 1 / 2 := by
      have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
      rw [inv_pow, one_div]
      exact inv_anti₀ (by norm_num) (by simpa using hpow)
    have htc := timeCost_tomographyAlgo_le hn (show 0 < ε / 2 by linarith)
      (by linarith) hδ0 hδ1
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    have hlog : Real.log (1 / (2 : ℝ)⁻¹ ^ n) ≤ (n : ℝ) := by
      rw [one_div, inv_pow, inv_inv, Real.log_pow]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h2n_le : (2 ^ (2 * n) : ℝ) ≤ (2 : ℝ) ^ (4 * t) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hinv5_le8 : 1 / ε ^ 5 ≤ 1 / ε ^ 8 := inv_pow_le_inv_pow_eight hε hε1 (by omega)
    have hmid : (2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3 * Real.log (1 / (2 : ℝ)⁻¹ ^ n) / (ε / 2) ^ 5 ≤
        32 * ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4 / ε ^ 8) := by
      have hnum : (2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3 * Real.log (1 / (2 : ℝ)⁻¹ ^ n) ≤
          (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4 := by
        have h1 : (2 ^ (2 * n) : ℝ) * (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right h2n_le (by positivity)
        have h2 := mul_le_mul h1 hlog (Real.log_nonneg (by
          rw [one_div, inv_pow, inv_inv]; exact one_le_pow₀ (by norm_num))) (by positivity)
        linarith [show (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 3 * (n : ℝ) =
          (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4 by ring]
      have hdiv := div_le_div_of_nonneg_right hnum (show (0 : ℝ) ≤ (ε / 2) ^ 5 by positivity)
      have hrew1 : (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4 / (ε / 2) ^ 5 =
          32 * ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4) * (1 / ε ^ 5) := by ring
      have hrew2 : 32 * ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4 / ε ^ 8) =
          32 * ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4) * (1 / ε ^ 8) := by ring
      rw [hrew1] at hdiv
      rw [hrew2]
      exact hdiv.trans (mul_le_mul_of_nonneg_left hinv5_le8 (by positivity))
    have hnn1 : 0 ≤ (n : ℝ) ^ 4 * (2 : ℝ) ^ (2 * t) := by positivity
    have hnn2 : 0 ≤ (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4 / ε ^ 8 := by positivity
    linarith
  · push Not at htriv hsmall
    have hε1 : ε ≤ 1 := htriv.2
    have hmin_eq : min (ε / 4) (1 / 4 : ℝ) = ε / 4 := min_eq_left (by linarith)
    let Mmax := postSelectSamples n (2 * t) ε
    let R := tomographyRestarts (subBudgetDelta n)
    let Tmax := tomographyIterSteps (2 * t) (ε / 2)
    let B2 : ℕ :=
      50 * n * n ^ 2 +
        (2 * Mmax * (14 * (2 * t) ^ 3 + 3 * (2 * t) ^ 2 + 11 * (2 * t) +
            3 * n * (3 * n + 9) + n + 2) +
          (R * (2 ^ (2 * t) + 1) +
            (2 * Mmax * n + tomographyPostProcessOps (2 * t) Mmax R Tmax +
              3 * n * (3 * n + 9))))
    have hB2_bound : ∀ out : StabilizerGeneratorOutput n,
        (learnTDopedStage2 n t ε out).timeCost ≤ B2 := by
      intro out
      have hr_le : out.rank ≤ n := out.rank_le
      have hops := decodingCircuitOfGenerators_ops_le out.rank_le out.gens
      have hlen := decodingCircuitOfGenerators_length_le out.rank_le out.gens
      have h1 : (decodingCircuitOfGenerators out.rank_le out.gens).ops ≤ 50 * n * n ^ 2 := by
        calc (decodingCircuitOfGenerators out.rank_le out.gens).ops
            ≤ out.rank * (14 * n ^ 2) := hops
          _ ≤ n * (50 * n ^ 2) := Nat.mul_le_mul hr_le (by omega)
          _ = 50 * n * n ^ 2 := by ring
      have hW_len : (decodingCircuitOfGenerators out.rank_le out.gens).val.length ≤
          3 * n * (3 * n + 9) :=
        hlen.trans (Nat.mul_le_mul_right _ (by omega : out.rank ≤ 3 * n))
      unfold learnTDopedStage2
      split_ifs with hrank hm0
      · simp only [SingleCopyAlgo.timeCost_done]
        dsimp only [B2]; omega
      · set m := n - out.rank
        have hm_le_2t : m ≤ 2 * t := by omega
        set M := postSelectSamples n m ε
        set T := tomographyIterSteps m (ε / 2)
        have hM_le : M ≤ Mmax := postSelectSamples_mono hm_le_2t
        have hT_le : T ≤ Tmax := tomographyIterSteps_mono hm_le_2t (ε / 2)
        have hstep : (postSelectMubStep out.rank out.rank_le
            (decodingCircuitOfGenerators out.rank_le out.gens).val).timeCost ≤
            14 * (2 * t) ^ 3 + 3 * (2 * t) ^ 2 + 11 * (2 * t) + 3 * n * (3 * n + 9) + n + 2 := by
          have hs : (postSelectMubStep out.rank out.rank_le
              (decodingCircuitOfGenerators out.rank_le out.gens).val).timeCost ≤
              14 * m ^ 3 + 3 * m ^ 2 + 11 * m +
                (decodingCircuitOfGenerators out.rank_le out.gens).val.length + n + 2 :=
            timeCost_postSelectMubStep_le out.rank out.rank_le
              (decodingCircuitOfGenerators out.rank_le out.gens).val
          have hm2 : m ^ 2 ≤ (2 * t) ^ 2 := Nat.pow_le_pow_left hm_le_2t 2
          have hm3 : m ^ 3 ≤ (2 * t) ^ 3 := Nat.pow_le_pow_left hm_le_2t 3
          omega
        have hpp_mono : tomographyPostProcessOps m M R T ≤
            tomographyPostProcessOps (2 * t) Mmax R Tmax :=
          tomographyPostProcessOps_mono hm_le_2t hM_le hT_le
        simp only [SingleCopyAlgo.timeCost_addTime]
        refine Nat.add_le_add h1 ?_
        refine (SingleCopyAlgo.timeCost_bind_le _ _
          (T := R * (2 ^ (2 * t) + 1) +
            (2 * Mmax * n + tomographyPostProcessOps (2 * t) Mmax R Tmax +
              3 * n * (3 * n + 9))) fun raw ↦ ?_).trans ?_
        · dsimp only [stage2Finish]
          refine (SingleCopyAlgo.timeCost_bind_le _ _
            (T := 2 * Mmax * n + tomographyPostProcessOps (2 * t) Mmax R Tmax +
              3 * n * (3 * n + 9)) fun seeds ↦ ?_).trans ?_
          · cases extractPassing out.rank out.rank_le (2 * M) M raw with
            | none => simp
            | some f =>
                simp only [Option.elim_some, SingleCopyAlgo.timeCost_done]
                change 2 * M * n + tomographyPostProcessOps m M R T +
                  (decodingCircuitOfGenerators out.rank_le out.gens).val.length ≤ _
                have hMn : 2 * M * n ≤ 2 * Mmax * n :=
                  Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hM_le)
                omega
          · refine Nat.add_le_add_right ((timeCost_sampleRademacherOn_le n m R).trans ?_) _
            exact Nat.mul_le_mul_left R
              (Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) hm_le_2t) 1)
        · refine Nat.add_le_add_right ((SingleCopyAlgo.timeCost_replicate_le (2 * M) _).trans ?_) _
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hM_le) hstep
      · simp
    have htc_nat := SingleCopyAlgo.timeCost_bind_le
      (learnStabilizerAlgo n (2 * t) (min (ε / 4) (1 / 4))) (learnTDopedStage2 n t ε) hB2_bound
    have htc_r : ((SingleCopyAlgo.bind (learnStabilizerAlgo n (2 * t) (min (ε / 4) (1 / 4)))
        (learnTDopedStage2 n t ε)).timeCost : ℝ) ≤
        ((learnStabilizerAlgo n (2 * t) (min (ε / 4) (1 / 4))).timeCost : ℝ) + (B2 : ℝ) := by
      exact_mod_cast htc_nat
    have h1 := timeCost_learnStabilizerAlgo_le n (2 * t) (ε := min (ε / 4) (1 / 4))
      (lt_min (by linarith) (by norm_num))
    rw [hmin_eq] at h1 htc_r ⊢
    have hTmax_le : (Tmax : ℝ) + 1 ≤ 12 * (n : ℝ) / ε := by
      have htom := tomographyIterSteps_le_add_three (n := 2 * t) (show 0 < ε / 2 by linarith)
      have h2t_le : ((2 * t : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      have hn_div : (n : ℝ) ≤ (n : ℝ) / ε := by rw [le_div_iff₀ hε]; nlinarith
      have h2e : 1 / (ε / 2) ≤ 2 * ((n : ℝ) / ε) := by
        have hrew : 1 / (ε / 2) = 2 / ε := by ring
        rw [hrew, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hε.le
      have h4 : (4 : ℝ) ≤ 4 * ((n : ℝ) / ε) := by nlinarith
      have h12 : 12 * (n : ℝ) / ε = 12 * ((n : ℝ) / ε) := by ring
      dsimp only [Tmax]
      linarith
    have hB2_r : (B2 : ℝ) ≤ 60000000 * ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4 / ε ^ 8) := by
      have h := stage2_timeCost_arith (n := n) (t := t) (m := 2 * t) (M := Mmax) (R := R)
        (T := Tmax) hn (by omega) le_rfl hε hε1
        (postSelectSamples_le hn (by omega) le_rfl hε hε1)
        (tomographyRestarts_subBudget_le hn) hTmax_le
      simpa only [B2, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        using h
    have hε2_le8 : (n : ℝ) ^ 4 / (ε / 4) ^ 2 ≤ 16 * ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4 / ε ^ 8) := by
      have hrew1 : (n : ℝ) ^ 4 / (ε / 4) ^ 2 = 16 * (n : ℝ) ^ 4 * (1 / ε ^ 2) := by ring
      have hrew2 : 16 * ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4 / ε ^ 8) =
          16 * ((2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4) * (1 / ε ^ 8) := by ring
      rw [hrew1, hrew2]
      have h2t4 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * t) := one_le_pow₀ (by norm_num)
      have hinv : 1 / ε ^ 2 ≤ 1 / ε ^ 8 := inv_pow_le_inv_pow_eight hε hε1 (by omega)
      exact mul_le_mul (by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4]) hinv
        (by positivity) (by positivity)
    have hnn1 : 0 ≤ (n : ℝ) ^ 4 * (2 : ℝ) ^ (2 * t) := by positivity
    have hnn2 : 0 ≤ (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4 / ε ^ 8 := by positivity
    linarith

/-! ### 4. Correctness of `learnTDopedAlgo` and Theorem 10 -/

private lemma exp_neg_postSelect_le {n m : ℕ} {ε : ℝ} :
    Real.exp (-(postSelectSamples n m ε : ℝ) / 5) ≤ (1 / 8 : ℝ) * (2 : ℝ)⁻¹ ^ n := by
  have hM_ge : (64 * (n : ℝ) + 64) ≤ (postSelectSamples n m ε : ℝ) := by
    have hnat : 64 * n + 64 ≤ postSelectSamples n m ε := le_max_right _ _
    exact_mod_cast hnat
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp4 : (8 : ℝ) ≤ Real.exp 4 := by
    have h1 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
    rw [← Real.exp_nat_mul] at h1
    norm_num at h1 ⊢; linarith
  have hpow_le : (Real.exp 1)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ n :=
    pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (by norm_num) he) n
  calc Real.exp (-(postSelectSamples n m ε : ℝ) / 5)
      ≤ Real.exp (-((n : ℝ) + 4)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 4)⁻¹ * (Real.exp 1)⁻¹ ^ n := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, inv_pow, ← Real.exp_nat_mul,
          mul_one, mul_comm]
    _ ≤ (1 / 8 : ℝ) * (2 : ℝ)⁻¹ ^ n := by
        refine mul_le_mul ?_ hpow_le (by positivity) (by norm_num)
        rw [one_div]; exact inv_anti₀ (by norm_num) hexp4

private lemma traceDistance_pureState_eq_zero_of_zero {m : ℕ} (hm : m = 0)
    {φ₁ φ₂ : QubitHilbert (Fin m)} (h1 : ‖φ₁‖ = 1) (h2 : ‖φ₂‖ = 1) :
    Cslib.Quantum.traceDistance (Cslib.Quantum.pureState φ₁)
      (Cslib.Quantum.pureState φ₂) = 0 := by
  subst hm
  rw [traceDistance_pureState h1 h2]
  have huniv : (Finset.univ : Finset (Fin 0 → ZMod 2)) = {0} := by
    ext x
    exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim x 0),
      fun _ ↦ Finset.mem_univ x⟩
  have h10 : ‖φ₁.ofLp 0‖ = 1 := by
    have h := h1
    rw [EuclideanSpace.norm_eq, huniv, Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  have h20 : ‖φ₂.ofLp 0‖ = 1 := by
    have h := h2
    rw [EuclideanSpace.norm_eq, huniv, Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  have hinner : ‖inner ℂ φ₁ φ₂‖ = 1 := by
    rw [PiLp.inner_apply, huniv, Finset.sum_singleton, RCLike.inner_apply,
      norm_mul, Complex.norm_conj, h20, h10, mul_one]
  rw [hinner, one_pow, sub_self, Real.sqrt_zero]

private lemma pmf_bind_toOuterMeasure_le_add {α β : Type*} (p : PMF α) (k : α → PMF β)
    (Good : Set α) (Bad : Set β) {b₁ b₂ : ENNReal}
    (h1 : p.toOuterMeasure Goodᶜ ≤ b₁)
    (h2 : ∀ a ∈ Good, (k a).toOuterMeasure Bad ≤ b₂) :
    (p.bind k).toOuterMeasure Bad ≤ b₂ + b₁ := by
  classical
  rw [pmf_toOuterMeasure_bind]
  calc (∑' a, p a * (k a).toOuterMeasure Bad)
      ≤ ∑' a, (Good.indicator (fun x ↦ p x * b₂) a + Goodᶜ.indicator (fun x ↦ p x) a) := by
        refine tsum_le_tsum fun a ↦ ?_
        by_cases ha : a ∈ Good
        · have hnc : a ∉ Goodᶜ := fun h ↦ h ha
          rw [Set.indicator_of_mem ha, Set.indicator_of_notMem hnc, add_zero]
          exact mul_le_mul_right (h2 a ha) _
        · have hc : a ∈ Goodᶜ := ha
          rw [Set.indicator_of_notMem ha, Set.indicator_of_mem hc, zero_add]
          exact (mul_le_mul_right (pmf_toOuterMeasure_le_one _ _) (p a)).trans_eq (mul_one _)
    _ = p.toOuterMeasure Good * b₂ + p.toOuterMeasure Goodᶜ := by
        rw [tsum_add, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
          ← ENNReal.tsum_mul_right]
        congr 1
        refine tsum_congr fun a ↦ ?_
        by_cases ha : a ∈ Good
        · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
        · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha, zero_mul]
    _ ≤ 1 * b₂ + b₁ := add_le_add (mul_le_mul_left (pmf_toOuterMeasure_le_one _ _) _) h1
    _ = b₂ + b₁ := by rw [one_mul]

/-- General failure-probability guarantee of `learnTDopedAlgo n t ε`:
for every `n t : ℕ`, `ε > 0`, and `t`-doped stabilizer state `ψ`, `learnTDopedAlgo` outputs a
unit state `φ` with `D(|ψ⟩, |φ⟩) < ε` failing with probability at most `2^{-n}`. -/
theorem learnTDopedAlgo_correct {n t : ℕ} {ε : ℝ} (hε : 0 < ε)
    {ψ : QubitHilbert (Fin n)} (hdoped : IsTDopedStabilizerState n t ψ) :
    ((learnTDopedAlgo n t ε).run ψ hdoped.norm_eq_one).toOuterMeasure
      {φ : QubitHilbert (Fin n) |
        ‖φ‖ ≠ 1 ∨ ε ≤ Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
          (Cslib.Quantum.pureState φ)} ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := by
  classical
  have hψ : ‖ψ‖ = 1 := hdoped.norm_eq_one
  let BadOut : Set (QubitHilbert (Fin n)) :=
    {φ | ‖φ‖ ≠ 1 ∨ ε ≤ Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
      (Cslib.Quantum.pureState φ)}
  change ((learnTDopedAlgo n t ε).run ψ hψ).toOuterMeasure BadOut ≤ _
  by_cases htriv : n = 0 ∨ 1 < ε
  · simp only [learnTDopedAlgo, htriv, ↓reduceIte, SingleCopyAlgo.run_done, pmf_toOuterMeasure_pure]
    have hnot : ketZero n ∉ BadOut := by
      change ¬ (‖ketZero n‖ ≠ 1 ∨
        ε ≤ Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
          (Cslib.Quantum.pureState (ketZero n)))
      push Not
      refine ⟨norm_ketZero n, ?_⟩
      rcases htriv with rfl | hε1
      · rw [traceDistance_pureState_eq_zero_of_zero rfl hψ (norm_ketZero 0)]
        exact hε
      · rw [traceDistance_pureState hψ (norm_ketZero n)]
        exact lt_of_le_of_lt
          (Real.sqrt_le_one.mpr (by linarith [sq_nonneg ‖inner ℂ ψ (ketZero n)‖])) hε1
    rw [Set.indicator_of_notMem hnot]
    exact bot_le
  · have hntriv : ¬ (n = 0 ∨ 1 < ε) := htriv
    push Not at htriv
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr htriv.1
    have hε1 : ε ≤ 1 := htriv.2
    by_cases hsmall : n ≤ 2 * t
    · simp only [learnTDopedAlgo, hntriv, hsmall, ↓reduceIte]
      have hsub : BadOut ⊆ {φ : QubitHilbert (Fin n) |
          ‖φ‖ ≠ 1 ∨ ε / 2 < Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
            (Cslib.Quantum.pureState φ)} := by
        intro φ hφ
        rcases hφ with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by linarith)
      exact ((tomographyAlgo n (ε / 2) ((2 : ℝ)⁻¹ ^ n)).run ψ hψ).toOuterMeasure.mono hsub |>.trans
        (tomographyAlgo_correct (by linarith) (by positivity) hψ)
    · simp only [learnTDopedAlgo, hntriv, hsmall, ↓reduceIte]
      have hdim : n - 2 * t ≤ stabilizerDim ψ := lemma_doped hdoped
      let ε1 : ℝ := min (ε / 4) (1 / 4)
      have hε1_pos : 0 < ε1 := lt_min (by linarith) (by norm_num)
      let p1 := (learnStabilizerAlgo n (2 * t) ε1).run ψ hψ
      let GoodOut : Set (StabilizerGeneratorOutput n) :=
        {out | n - 2 * t ≤ stabilizerRank out.toStabilizerCode ∧
          stateGroupDist ψ out.toStabilizerCode < ε1}
      have hStage1 : p1.toOuterMeasure GoodOutᶜ ≤ ENNReal.ofReal ((3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n) :=
        learnStabilizerAlgo_fail_le_three_quarters n (2 * t) hε1_pos hψ hdim
      -- For every good Stage 1 output `out`, Stage 2+3 fails with probability `≤ (1/4) * 2^{-n}`.
      have hStage2 : ∀ out ∈ GoodOut,
          ((learnTDopedStage2 n t ε out).run ψ hψ).toOuterMeasure BadOut ≤
            ENNReal.ofReal ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
        intro out ⟨hrank, hdist⟩
        rw [StabilizerGeneratorOutput.stabilizerRank_toStabilizerCode] at hrank
        have hdist_quarter : stateGroupDist ψ out.toStabilizerCode ≤ 1 / 4 :=
          (lt_of_lt_of_le hdist (min_le_right _ _)).le
        have hdist_eps : stateGroupDist ψ out.toStabilizerCode < ε / 4 :=
          lt_of_lt_of_le hdist (min_le_left _ _)
        have hdist_lt1 : stateGroupDist ψ out.toStabilizerCode < 1 := by linarith
        unfold learnTDopedStage2
        simp only [hrank, ↓reduceIte]
        let W := (decodingCircuitOfGenerators out.rank_le out.gens).val
        let V := CliffordCircuit.inv W
        let m := n - out.rank
        let φ := decodedSuffixState out ψ
        have hφ1 : ‖φ‖ = 1 := norm_decodedSuffixState out ψ
        have hdist_Vφ : Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
            (Cslib.Quantum.pureState (CliffordCircuit.eval V (padZeroKet out.rank out.rank_le φ))) =
            stateGroupDist ψ out.toStabilizerCode :=
          decodedSuffixState_dist_eq out hψ hdist_lt1
        by_cases hm0 : n - out.rank = 0
        · simp only [hm0, ↓reduceIte, SingleCopyAlgo.run_done, pmf_toOuterMeasure_pure]
          have hnot : CliffordCircuit.eval V (padZeroKet out.rank out.rank_le (ketZero m)) ∉
              BadOut := by
            change ¬ (‖CliffordCircuit.eval V (padZeroKet out.rank out.rank_le (ketZero m))‖ ≠ 1 ∨
              ε ≤ Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
                (Cslib.Quantum.pureState
                  (CliffordCircuit.eval V (padZeroKet out.rank out.rank_le (ketZero m)))))
            push Not
            refine ⟨by rw [CliffordCircuit.norm_eval, norm_padZeroKet, norm_ketZero], ?_⟩
            have htd0 := traceDistance_pureState_eq_zero_of_zero hm0 hφ1 (norm_ketZero m)
            have htri := Cslib.Quantum.traceDistance_triangle
              (Cslib.Quantum.pureState ψ)
              (Cslib.Quantum.pureState (CliffordCircuit.eval V (padZeroKet out.rank out.rank_le φ)))
              (Cslib.Quantum.pureState
                (CliffordCircuit.eval V (padZeroKet out.rank out.rank_le (ketZero m))))
            rw [hdist_Vφ, traceDistance_reencode_eq out.rank_le V hφ1 (norm_ketZero m), htd0,
              add_zero] at htri
            linarith
          rw [Set.indicator_of_notMem hnot]
          exact bot_le
        · simp only [hm0, ↓reduceIte, SingleCopyAlgo.run_addTime]
          have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          let M := postSelectSamples n m ε
          let R := tomographyRestarts (subBudgetDelta n)
          let T := tomographyIterSteps m (ε / 2)
          let hR : 0 < R := tomographyRestarts_pos (subBudgetDelta n)
          let pRaw := (SingleCopyAlgo.replicate (2 * M)
            (postSelectMubStep out.rank out.rank_le W)).run ψ hψ
          let pSeeds := (sampleRademacherOn n m R).run ψ hψ
          let η : ℝ := (ε / 2) ^ 2 / 16
          have hη0 : 0 < η := by dsimp only [η]; positivity
          have hη1 : η ≤ 1 / 16 := by
            dsimp only [η]
            have hsq : (ε / 2) ^ 2 ≤ 1 := by nlinarith
            linarith
          have hsqrt_le : Real.sqrt (3 * η) ≤ ε / 2 := by
            rw [Real.sqrt_le_iff]
            refine ⟨by linarith, ?_⟩
            dsimp only [η]; nlinarith [sq_nonneg ε]
          let GoodRaw : Set (Fin (2 * M) → Fin (2 ^ m + 1) × (Fin n → ZMod 2)) :=
            {raw | ∃ f, extractPassing out.rank out.rank_le (2 * M) M raw = some f ∧
              ∀ x : QubitHilbert (Fin m),
                ‖(mubEmpiricalShadow m M f - Cslib.Quantum.pureState φ).toEuclideanLin x‖ ≤
                  η * ‖x‖}
          have hBadRaw : pRaw.toOuterMeasure GoodRawᶜ ≤
              ENNReal.ofReal ((3 / 16 : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
            have hsub : GoodRawᶜ ⊆ {raw |
                match extractPassing out.rank out.rank_le (2 * M) M raw with
                | none => True
                | some f => ¬ ∀ x : QubitHilbert (Fin m),
                    ‖(mubEmpiricalShadow m M f - Cslib.Quantum.pureState φ).toEuclideanLin x‖ ≤
                      η * ‖x‖} := by
              intro raw hraw
              change ¬ ∃ f, _ at hraw
              change match extractPassing out.rank out.rank_le (2 * M) M raw with
                | none => True
                | some f => ¬ ∀ x : QubitHilbert (Fin m),
                    ‖(mubEmpiricalShadow m M f - Cslib.Quantum.pureState φ).toEuclideanLin x‖ ≤
                      η * ‖x‖
              cases h : extractPassing out.rank out.rank_le (2 * M) M raw with
              | none => trivial
              | some f =>
                  intro hall
                  exact hraw ⟨f, h, hall⟩
            have hps := postSelect_mubShadow_bad_le out hm1 hψ hdist_quarter
              (show 0 < ε / 2 by linarith) (by linarith)
              (show 0 < subBudgetDelta n by dsimp only [subBudgetDelta]; positivity)
              (le_max_left _ _ : tomographySamples m (ε / 2) (subBudgetDelta n) ≤ M)
            dsimp only at hps
            refine (pRaw.toOuterMeasure.mono hsub).trans (hps.trans ?_)
            have hsub_val : subBudgetDelta n / 2 = (1 / 16 : ℝ) * (2 : ℝ)⁻¹ ^ n := by
              dsimp only [subBudgetDelta]
              rw [pow_add]
              norm_num; ring
            have hexp := exp_neg_postSelect_le (n := n) (m := m) (ε := ε)
            dsimp only [postSelectSamples] at hexp
            rw [hsub_val, ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          have hSeeds_good : ∀ raw ∈ GoodRaw,
              ((stage2Finish ε out raw).run ψ hψ).toOuterMeasure BadOut ≤
                ENNReal.ofReal ((1 / 16 : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
            rintro raw ⟨f, hf_eq, hf_close⟩
            dsimp only [stage2Finish]
            rw [SingleCopyAlgo.run_bind, pmf_toOuterMeasure_bind]
            let outState : (Fin R → (Fin m → ZMod 2) → ZMod 2) → QubitHilbert (Fin n) :=
              fun seeds ↦ CliffordCircuit.eval V (padZeroKet out.rank out.rank_le
                (tomographyPostProcess m M R T hR f seeds))
            let SBad : Set (Fin R → (Fin m → ZMod 2) → ZMod 2) :=
              {s | outState s ∈ BadOut}
            have hsum_eq :
                (∑' seeds, pSeeds seeds *
                    PMF.toOuterMeasure
                      (((extractPassing out.rank out.rank_le (2 * M) M raw).elim
                          (SingleCopyAlgo.done (ketZero n) 0) fun f' ↦
                            SingleCopyAlgo.done (CliffordCircuit.eval V
                                (padZeroKet out.rank out.rank_le
                                  (tomographyPostProcess m M R T hR f' seeds)))
                              (2 * M * n + tomographyPostProcessOps m M R T + W.length)).run ψ hψ)
                      BadOut) = pSeeds.toOuterMeasure SBad := by
              rw [PMF.toOuterMeasure_apply]
              refine tsum_congr fun s ↦ ?_
              rw [hf_eq, Option.elim_some, SingleCopyAlgo.run_done, pmf_toOuterMeasure_pure]
              by_cases hs : s ∈ SBad
              · have hs' : outState s ∈ BadOut := hs
                rw [Set.indicator_of_mem hs', mul_one, Set.indicator_of_mem hs]
              · have hs' : outState s ∉ BadOut := hs
                rw [Set.indicator_of_notMem hs', mul_zero, Set.indicator_of_notMem hs]
            rw [hsum_eq]
            have hsubS : SBad ⊆ {s | Real.sqrt (3 * η) <
                Cslib.Quantum.traceDistance (Cslib.Quantum.pureState φ)
                  (Cslib.Quantum.pureState (tomographyPostProcess m M R T hR f s))} := by
              intro s hs
              change Real.sqrt (3 * η) < _
              rcases hs with hne | hge
              · exfalso; apply hne
                dsimp only [outState]
                rw [CliffordCircuit.norm_eval, norm_padZeroKet, norm_tomographyPostProcess]
              · have htri := Cslib.Quantum.traceDistance_triangle
                  (Cslib.Quantum.pureState ψ)
                  (Cslib.Quantum.pureState
                    (CliffordCircuit.eval V (padZeroKet out.rank out.rank_le φ)))
                  (Cslib.Quantum.pureState (outState s))
                rw [hdist_Vφ, traceDistance_reencode_eq out.rank_le V hφ1
                  (norm_tomographyPostProcess m M R T hR f s)] at htri
                linarith
            have hTcond : 2 * (2 ^ m : ℝ) * ((1 / 15 : ℝ) ^ (2 * T)) ≤ η / 2 := by
              have h1 := tomographyIterSteps_cond (n := m) (show 0 < ε / 2 by linarith)
              dsimp only [η, T]; linarith
            have hpg := tomographyPostProcess_good hR hφ1 f hη0 hη1 hf_close hTcond
              pSeeds (run_sampleRademacherOn n m R ψ hψ)
            have hRcond := tomographyRestarts_cond
              (show 0 < subBudgetDelta n by dsimp only [subBudgetDelta]; positivity)
            have hsub_val : subBudgetDelta n / 2 = (1 / 16 : ℝ) * (2 : ℝ)⁻¹ ^ n := by
              dsimp only [subBudgetDelta]; rw [pow_add]; norm_num; ring
            have hle_real : (pSeeds.toOuterMeasure SBad).toReal ≤ (1 / 16 : ℝ) * (2 : ℝ)⁻¹ ^ n :=
              (ENNReal.toReal_mono
                (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one pSeeds _))
                (pSeeds.toOuterMeasure.mono hsubS)).trans (hpg.trans (hsub_val ▸ hRcond))
            have hfin : pSeeds.toOuterMeasure SBad ≠ ⊤ :=
              ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one pSeeds _)
            rw [← ENNReal.ofReal_toReal hfin]
            exact ENNReal.ofReal_le_ofReal hle_real
          rw [SingleCopyAlgo.run_bind]
          refine (pmf_bind_toOuterMeasure_le_add pRaw (fun raw ↦ (stage2Finish ε out raw).run ψ hψ)
            GoodRaw BadOut hBadRaw hSeeds_good).trans_eq ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      -- Combine Stage 1 (`≤ 3/4 · 2^{-n}`) and Stage 2+3 (`≤ 1/4 · 2^{-n}`).
      rw [SingleCopyAlgo.run_bind]
      refine (pmf_bind_toOuterMeasure_le_add p1 _ GoodOut BadOut hStage1 hStage2).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring

/-- **Theorem 10** (`\label{thm:final-learn}`, `main.tex:647-655`, main theorem of
`arXiv:2308.07014`):
For any unknown $n$-qubit $t$-doped stabilizer state $|\psi\rangle$ (`n ≥ 1`) and any precision
$\epsilon > 0$, `learnTDopedAlgo n t ε` employs single-copy Clifford measurements on at most
$2 \cdot 10^6 (n^2 2^{2t} + 2^{4t} n^2 / \epsilon^8) = O(n^2 2^{2t} + 2^{4t} n^2 / \epsilon^8)$
copies of $|\psi\rangle$, runs in time at most
$10^9 (n^4 2^{2t} + 2^{4t} n^4 / \epsilon^8) = O(n^4 2^{2t} + 2^{4t} n^4 / \epsilon^8)$, and outputs
a classical representation of a unit state $|\psi'\rangle$ satisfying
$D(|\psi\rangle, |\psi'\rangle) < \epsilon$ with failure probability at most $2^{-n}$
(exponentially small in $n$). -/
theorem theorem_final_learn {n : ℕ} (hn : 1 ≤ n) (t : ℕ) {ε : ℝ} (hε : 0 < ε)
    {ψ : QubitHilbert (Fin n)} (hdoped : IsTDopedStabilizerState n t ψ) :
    ((learnTDopedAlgo n t ε).sampleCount : ℝ) ≤
        2000000 * ((n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * t) + (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 2 / ε ^ 8) ∧
      ((learnTDopedAlgo n t ε).timeCost : ℝ) ≤
        1000000000 * ((n : ℝ) ^ 4 * (2 : ℝ) ^ (2 * t) + (2 : ℝ) ^ (4 * t) * (n : ℝ) ^ 4 / ε ^ 8) ∧
      (((learnTDopedAlgo n t ε).run ψ hdoped.norm_eq_one).toOuterMeasure
        {φ : QubitHilbert (Fin n) |
          ‖φ‖ ≠ 1 ∨ ε ≤ Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
            (Cslib.Quantum.pureState φ)}).toReal ≤
        (2 : ℝ)⁻¹ ^ n := by
  refine ⟨sampleCount_learnTDopedAlgo_le hn t hε, timeCost_learnTDopedAlgo_le hn t hε, ?_⟩
  have hENN := learnTDopedAlgo_correct hε hdoped
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

/-- **Polynomial-time log-doped corollary** (`main.tex:648, 653`, Footnote 1):
If $t \le c \log_2 n$ (for any constant $c : \mathbb{N}$), then `learnTDopedAlgo n t ε` has
polynomial sample complexity $O(n^{2c+2} + n^{4c+2}/\epsilon^8)$ and polynomial time complexity
$O(n^{2c+4} + n^{4c+4}/\epsilon^8)$ (in particular, for $t \le \log_2 n$, $O(n^6/\epsilon^8)$
samples and $O(n^8/\epsilon^8)$ time) with failure probability at most $2^{-n}$. -/
theorem theorem_final_learn_log_doped {n : ℕ} (hn : 1 ≤ n) (t c : ℕ)
    (ht : (t : ℝ) ≤ (c : ℝ) * Real.logb 2 (n : ℝ)) {ε : ℝ} (hε : 0 < ε)
    {ψ : QubitHilbert (Fin n)} (hdoped : IsTDopedStabilizerState n t ψ) :
    ((learnTDopedAlgo n t ε).sampleCount : ℝ) ≤
        2000000 * ((n : ℝ) ^ (2 * c + 2) + (n : ℝ) ^ (4 * c + 2) / ε ^ 8) ∧
      ((learnTDopedAlgo n t ε).timeCost : ℝ) ≤
        1000000000 * ((n : ℝ) ^ (2 * c + 4) + (n : ℝ) ^ (4 * c + 4) / ε ^ 8) ∧
      (((learnTDopedAlgo n t ε).run ψ hdoped.norm_eq_one).toOuterMeasure
        {φ : QubitHilbert (Fin n) |
          ‖φ‖ ≠ 1 ∨ ε ≤ Cslib.Quantum.traceDistance (Cslib.Quantum.pureState ψ)
            (Cslib.Quantum.pureState φ)}).toReal ≤
        (2 : ℝ)⁻¹ ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2t_le : (2 : ℝ) ^ t ≤ (n : ℝ) ^ c := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_le : (t : ℝ) * Real.log 2 ≤ (c : ℝ) * Real.log (n : ℝ) := by
      rw [Real.logb] at ht
      have h1 := mul_le_mul_of_nonneg_right ht hlog2.le
      rw [mul_div_assoc', div_mul_cancel₀ _ hlog2.ne'] at h1
      exact h1
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log hn_pos] at hexp
    exact hexp
  have h22t : (2 : ℝ) ^ (2 * t) ≤ (n : ℝ) ^ (2 * c) := by
    have h1 := pow_le_pow_left₀ (by positivity) h2t_le 2
    rw [← pow_mul, ← pow_mul, mul_comm t 2, mul_comm c 2] at h1
    exact h1
  have h24t : (2 : ℝ) ^ (4 * t) ≤ (n : ℝ) ^ (4 * c) := by
    have h1 := pow_le_pow_left₀ (by positivity) h2t_le 4
    rw [← pow_mul, ← pow_mul, mul_comm t 4, mul_comm c 4] at h1
    exact h1
  obtain ⟨hsc, htc, hfail⟩ := theorem_final_learn hn t hε hdoped
  refine ⟨hsc.trans ?_, htc.trans ?_, hfail⟩
  · refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
    · have h1 := mul_le_mul_of_nonneg_left h22t (show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity)
      refine h1.trans_eq ?_
      rw [← pow_add]; congr 1; omega
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 := mul_le_mul_of_nonneg_right h24t (show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity)
      refine h1.trans_eq ?_
      rw [← pow_add]
  · refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
    · have h1 := mul_le_mul_of_nonneg_left h22t (show (0 : ℝ) ≤ (n : ℝ) ^ 4 by positivity)
      refine h1.trans_eq ?_
      rw [← pow_add]; congr 1; omega
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h1 := mul_le_mul_of_nonneg_right h24t (show (0 : ℝ) ≤ (n : ℝ) ^ 4 by positivity)
      refine h1.trans_eq ?_
      rw [← pow_add]

end

end Papers.arxiv_2308_07014
