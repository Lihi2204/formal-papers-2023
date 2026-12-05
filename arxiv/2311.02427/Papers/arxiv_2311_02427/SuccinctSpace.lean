module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.SuccinctData
public import Papers.arxiv_2311_02427.RankSelectSpace
public import Papers.arxiv_2311_02427.UpperBoundObs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Space Bounds, Theorem 4 Succinctness & Remark 11 Analysis

This module establishes the asymptotic bit-space bounds for the concrete Word-RAM representation
`SuccinctGraphAt` / `succinctGraphWords` (`SuccinctData`), proves Theorem 4 (`thm:dssucc`,
`main.tex:166-169, 422-447`) under the sharp hypothesis $\log_2(t d) = o(\log_2 n)$, exhibits a
compiling counterexample at $d = 1, t(n) = \max(1, \lfloor \sqrt{n} \rfloor)$ showing that the
literal `main.tex:168` hypothesis $t d^2 = o(n / \log n)$ is insufficient for succinctness, and
analyzes Remark 11 (`main.tex:449-451`) on Lee–Wong's $O(t n \log^{2d} n)$-bit auxiliary space.

## Main results

* `Papers.arxiv_2311_02427.thm_tdintervalub_space_isLittleO`: Theorem 3 (`thm:tdintervalub`)
  bit-space bound `(2 d t - 1) n log₂ n + 2 d t n log₂ t + o(d t n log₂ n)`.
* `Papers.arxiv_2311_02427.thm_dssucc`: Theorem 4 (`thm:dssucc`) succinctness bound
  `w n * succinctGraphWords ≤ log₂ |G_{t,d}(n)| + o(log₂ |G_{t,d}(n)|)` under
  `log₂(t n * d n) = o(log₂ n)`.
* `Papers.arxiv_2311_02427.thm_dssucc_const`: specialization of Theorem 4 to fixed `t, d ≥ 1`.
* `Papers.arxiv_2311_02427.thm_dssucc_counterexample_poly_t`: compiling disproof showing that
  `d = 1, t(n) = max 1 (Nat.sqrt n)` satisfies `t d² = o(n / log₂ n)` while the Theorem 3 space
  expression exceeds `log₂ |G_{t,1}(n)|` by at least `(1/4) log₂ |G_{t,1}(n)|`.
* `Papers.arxiv_2311_02427.remark_lee_wong_not_littleO`: Remark 11 (`main.tex:449-451`) proof
  that `(log₂ n)^(2d) / (d log₂ n) → ∞` for every `d ≥ 1`.
-/

public section

namespace Papers.arxiv_2311_02427

open Asymptotics Filter

/-! ### Uniform Space Helpers for `PermAt` and `RMQAt` -/

/-- Uniform bit-space bound for a single packed `PermAt`: for all `n ≥ 1`, `w ≥ 1`,
`n * log₂ n ≤ w * permWords w π f ≤ (buildPermData π f).totalBits + 14 * w`. -/
private lemma permWords_bounds {n w f : ℕ} (π : Equiv.Perm (Fin n)) (hw1 : 1 ≤ w) (hn1 : 1 ≤ n) :
    (n : ℝ) * Real.logb 2 (n : ℝ) ≤ ((w * permWords w π f : ℕ) : ℝ) ∧
    w * permWords w π f ≤ (buildPermData π f).totalBits + 14 * w := by
  have hbr : binRankWords w n =
      8 + wordCount w (buildBinRankData (permShortcutBits π f)).bits.length := by
    have hlen := length_buildBinRankData_bits (permShortcutBits π f)
    rw [length_permShortcutBits] at hlen
    rw [binRankWords_eq, hlen]
  have hlo : n * bitWidth n ≤ w * permWords w π f := by
    have h1 := permData_arrBits_length_ge π f
    have h2 := rs_m_le_wordCount_mul (w := w) (m := (buildPermData π f).arrBits.length) hw1
    have h3 : wordCount w (buildPermData π f).arrBits.length ≤ permWords w π f := by
      rw [permWords_eq, permRankOffset_eq]; omega
    exact h1.trans (h2.trans (Nat.mul_le_mul_left w h3))
  have hloR : (n : ℝ) * Real.logb 2 (n : ℝ) ≤ ((w * permWords w π f : ℕ) : ℝ) := by
    have hbw : Real.logb 2 (n : ℝ) ≤ (bitWidth n : ℝ) := by
      rw [bitWidth_eq]; push_cast; exact le_of_lt (real_logb_lt_nat_log2_succ hn1)
    have h1 : (n : ℝ) * Real.logb 2 (n : ℝ) ≤ ((n * bitWidth n : ℕ) : ℝ) := by
      push_cast; exact mul_le_mul_of_nonneg_left hbw (by positivity)
    exact h1.trans (by exact_mod_cast hlo)
  refine ⟨hloR, ?_⟩
  rw [permWords_eq, permRankOffset_eq, hbr]
  have hwc1 := rs_wordCount_mul_le (m := (buildPermData π f).arrBits.length) hw1
  have hwc2 := rs_wordCount_mul_le
    (m := (buildBinRankData (permShortcutBits π f)).bits.length) hw1
  have htot := permData_totalBits_eq π f
  have hexp : w * (4 + wordCount w (buildPermData π f).arrBits.length +
      (8 + wordCount w (buildBinRankData (permShortcutBits π f)).bits.length)) =
      12 * w + w * wordCount w (buildPermData π f).arrBits.length +
      w * wordCount w (buildBinRankData (permShortcutBits π f)).bits.length := by ring
  rw [hexp]; omega

/-- Uniform quantitative `ε`-bound for `PermAt`: for any `ε > 0` and slope `Cw`, for all
sufficiently large `n`, `f ≥ F0`, `1 ≤ w ≤ Cw * (Nat.log 2 n + 1)`:
`|w * permWords w π f - n log₂ n| ≤ ε * (n log₂ n)`. -/
private lemma permWords_uniform_eps {ε : ℝ} (hε : 0 < ε) (Cw : ℕ) :
    ∃ N0 F0 : ℕ, ∀ (n f w : ℕ) (π : Equiv.Perm (Fin n)),
      N0 ≤ n → F0 ≤ f → 1 ≤ w → w ≤ Cw * (Nat.log 2 n + 1) →
      |((w * permWords w π f : ℕ) : ℝ) - (n : ℝ) * Real.logb 2 (n : ℝ)| ≤
        ε * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
  obtain ⟨F0, hF0⟩ := exists_nat_gt (8 / ε)
  obtain ⟨K0, hK0⟩ := exists_nat_gt ((200 + 60 * (Cw : ℝ)) / ε)
  set K := max 16 (K0 + 1)
  refine ⟨2 ^ K, max 1 (F0 + 1), fun n f w π hn hf hw1 hwU ↦ ?_⟩
  have hL_ge : K ≤ Nat.log 2 n := by
    have := Nat.log_mono_right (b := 2) hn; rwa [Nat.log_pow (by omega) K] at this
  have h16 : 16 ≤ n := le_trans (by norm_num : 16 ≤ 2 ^ 16)
    (le_trans (Nat.pow_le_pow_right (by omega) (le_max_left 16 _)) hn)
  obtain ⟨hlo, hhi⟩ := permWords_bounds π hw1 (by omega)
  rw [abs_of_nonneg (by linarith)]
  have hp := permDataBits_le π (by omega : 1 ≤ f) h16
  dsimp only at hp
  set L := Nat.log 2 n
  have hL16 : 16 ≤ L := le_trans (le_max_left 16 _) hL_ge
  have hlog_ge : (L : ℝ) ≤ Real.logb 2 (n : ℝ) := nat_log2_le_real_logb (by omega)
  have hlog_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by
    have : (16 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL16
    linarith
  have h16_n : 16 * n * (Nat.log 2 L + 2) / L ≤ 16 * n := by
    apply Nat.div_le_of_le_mul
    have hlogL : Nat.log 2 L + 2 ≤ L := by
      have h2p : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
      have hgen : ∀ k, 3 ≤ k → k + 2 ≤ 2 ^ k := by
        intro k hk3; induction k, hk3 using Nat.le_induction with
        | base => norm_num
        | succ m hm ih => rw [pow_succ]; omega
      by_cases hk : 3 ≤ Nat.log 2 L
      · exact (hgen _ hk).trans h2p
      · omega
    calc 16 * n * (Nat.log 2 L + 2) ≤ 16 * n * L := Nat.mul_le_mul_left _ hlogL
      _ = L * (16 * n) := by ring
  have hsq_n : Nat.sqrt n * (L + 2) ^ 2 ≤ 20 * n := by
    have h2h : 2 ^ (L / 2) ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt]
      calc 2 ^ (L / 2) * 2 ^ (L / 2) = 2 ^ (L / 2 + L / 2) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ n := Nat.pow_log_le_self 2 (by omega)
    calc Nat.sqrt n * (L + 2) ^ 2 ≤ Nat.sqrt n * (20 * 2 ^ (L / 2)) :=
          Nat.mul_le_mul_left _ (nat_add2_sq_le_20_two_pow_half (by omega))
      _ = 20 * (Nat.sqrt n * 2 ^ (L / 2)) := by ring
      _ ≤ 20 * (Nat.sqrt n * Nat.sqrt n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2h)
      _ ≤ 20 * n := Nat.mul_le_mul_left 20 (Nat.sqrt_le n)
  have hL_le_n : L ≤ n := Nat.log_le_self 2 n
  have hw_le : 14 * w ≤ 28 * Cw * n := by
    calc 14 * w ≤ 14 * (Cw * (L + 1)) := Nat.mul_le_mul_left 14 hwU
      _ ≤ 14 * (Cw * (2 * n)) := Nat.mul_le_mul_left 14 (Nat.mul_le_mul_left Cw (by omega))
      _ = 28 * Cw * n := by ring
  have htot_nat : w * permWords w π f ≤
      n * L + (n / f) * (L + 1) + (50 + 28 * Cw) * n := by
    have h1 : n * (L + 2) = n * L + 2 * n := by ring
    have h2 : (50 + 28 * Cw) * n = 50 * n + 28 * Cw * n := by ring
    clear * - hhi hp h16_n hsq_n hL_le_n hw_le h16 h1 h2; omega
  have htot_R : ((w * permWords w π f : ℕ) : ℝ) ≤
      (n : ℝ) * (L : ℝ) + ((n / f : ℕ) : ℝ) * ((L : ℝ) + 1) +
      (50 + 28 * (Cw : ℝ)) * (n : ℝ) :=
    (Nat.cast_le (α := ℝ).mpr htot_nat).trans_eq (by push_cast; rfl)
  have hnf_R : ((n / f : ℕ) : ℝ) * ((L : ℝ) + 1) ≤ (ε / 2) * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
    have hdiv : ((n / f : ℕ) : ℝ) * (f : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n f
    have hf_ge : 8 / ε ≤ (f : ℝ) := by
      have : (F0 : ℝ) ≤ (f : ℝ) := by
        exact_mod_cast le_trans (by omega : F0 ≤ max 1 (F0 + 1)) hf
      linarith
    have hdiv_le : ((n / f : ℕ) : ℝ) ≤ (ε / 8) * (n : ℝ) := by
      have h1 : ((n / f : ℕ) : ℝ) * (8 / ε) ≤ (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hf_ge (by positivity)).trans hdiv
      have h2 := mul_le_mul_of_nonneg_right h1 hε.le
      have h3 : ((n / f : ℕ) : ℝ) * (8 / ε) * ε = 8 * ((n / f : ℕ) : ℝ) := by field_simp
      linarith
    have hL1 : (L : ℝ) + 1 ≤ 2 * Real.logb 2 (n : ℝ) := by
      have : (16 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL16
      linarith
    calc ((n / f : ℕ) : ℝ) * ((L : ℝ) + 1)
        ≤ ((ε / 8) * (n : ℝ)) * (2 * Real.logb 2 (n : ℝ)) :=
          mul_le_mul hdiv_le hL1 (by positivity) (by positivity)
      _ = (ε / 4) * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by ring
      _ ≤ (ε / 2) * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
          have : 0 ≤ ε * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by positivity
          linarith
  have hlin_R : (50 + 28 * (Cw : ℝ)) * (n : ℝ) ≤ (ε / 2) * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
    have h1 : (200 + 60 * (Cw : ℝ)) / ε < (K0 : ℝ) := hK0
    have h2 : (K0 : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast le_trans (le_trans (by omega : K0 ≤ K0 + 1) (le_max_right 16 _)) hL_ge
    have h3 : 200 + 60 * (Cw : ℝ) ≤ ε * (L : ℝ) := by
      have := (div_lt_iff₀ hε).mp h1; clear * - this h2 hε; nlinarith
    have h4 : 50 + 28 * (Cw : ℝ) ≤ (ε / 2) * Real.logb 2 (n : ℝ) := by
      clear * - h3 hlog_ge hε; nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ (n : ℝ))
    linarith [show (ε / 2) * Real.logb 2 (n : ℝ) * (n : ℝ) =
      (ε / 2) * ((n : ℝ) * Real.logb 2 (n : ℝ)) by ring]
  have hNL : (n : ℝ) * (L : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) :=
    mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  clear * - htot_R hnf_R hlin_R hNL; linarith

/-- Uniform `O(n)` bit-space upper bound for a single `d = 1` `RMQAt` block on `2 ^ 64 ≤ n`. -/
private lemma rmqWords_linear {w : ℕ} (A : List ℕ) (hw1 : 1 ≤ w) (hA64 : 2 ^ 64 ≤ A.length) :
    w * rmqWords w A ≤ 2000 * A.length + 20 * w := by
  rw [rmqWords_eq]
  have hwc := rs_wordCount_mul_le (m := (rmqPackedBits (buildRMQData A)).length) hw1
  set n := A.length; set L := Nat.log 2 n; set t := Nat.log 2 L
  have hL64 : 64 ≤ L := by
    have := Nat.log_mono_right (b := 2) hA64
    rwa [Nat.log_pow (by omega) 64] at this
  have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by
    have : 2 ^ 64 ≤ n := hA64; omega)
  have h2t : 2 ^ t ≤ L := Nat.pow_log_le_self 2 (by omega)
  have ht6 : 6 ≤ t := by
    have := Nat.log_mono_right (b := 2) hL64
    have h64 : Nat.log 2 64 = 6 := by decide
    omega
  have ht_le_L : t ≤ L := Nat.log_le_self 2 L
  have hb := rmqPackedBits_le A (by
    have : 1 ≤ 2 ^ 64 := by norm_num
    omega)
  dsimp only at hb
  have hmaxL : max 1 (Nat.log 2 A.length) = L := max_eq_right (by change 1 ≤ L; omega)
  simp only [hmaxL] at hb
  have hpack : (rmqPackedBits (buildRMQData A)).length ≤
      2 * n + 2 * L + 8 * 2 ^ (L / 4) * L ^ 2 * (t + 3) +
      (15 * n / L + 1) * (2 * t + 4) * (3 * t + 4) +
      (343 * n / L ^ 3 + 2) * (L + 1) * (L + 2) := hb
  have hL8 : L ^ 8 ≤ 2 ^ L := nat_pow8_le_two_pow hL64
  have h1 : 2 * L ≤ n := by
    have : 2 * L ≤ L ^ 8 := by
      have : L ^ 2 ≤ L ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
      clear * - hL64 this; nlinarith
    omega
  have h2 : 8 * 2 ^ (L / 4) * L ^ 2 * (t + 3) ≤ 8 * n := by
    have hL3 : L ^ 2 * (t + 3) ≤ 2 ^ (L / 2) := by
      have h1 : L ^ 2 * (t + 3) ≤ L ^ 4 := by
        have htL2 : t + 3 ≤ L ^ 2 := by clear * - ht_le_L hL64; nlinarith
        calc L ^ 2 * (t + 3) ≤ L ^ 2 * L ^ 2 := Nat.mul_le_mul_left _ htL2
          _ = L ^ 4 := by ring
      have h2 : L ^ 4 ≤ 2 ^ (L / 2) := by
        have hm : 32 ≤ L / 2 := by omega
        have hpow_half : ∀ k, 32 ≤ k → 16 * (k + 1) ^ 4 ≤ 2 ^ k := by
          intro k hk32
          induction k, hk32 using Nat.le_induction with
          | base => norm_num
          | succ m hm ih =>
            have hst : 32 * (m + 2) ≤ 33 * (m + 1) := by omega
            have hp := Nat.pow_le_pow_left hst 4
            rw [mul_pow, mul_pow] at hp
            have hc : 33 ^ 4 ≤ 2 * 32 ^ 4 := by norm_num
            have hmul : 32 ^ 4 * (m + 2) ^ 4 ≤ 32 ^ 4 * (2 * (m + 1) ^ 4) := by
              calc 32 ^ 4 * (m + 2) ^ 4 ≤ 33 ^ 4 * (m + 1) ^ 4 := hp
                _ ≤ (2 * 32 ^ 4) * (m + 1) ^ 4 := Nat.mul_le_mul_right _ hc
                _ = 32 ^ 4 * (2 * (m + 1) ^ 4) := by ring
            have hle : (m + 2) ^ 4 ≤ 2 * (m + 1) ^ 4 :=
              Nat.le_of_mul_le_mul_left hmul (by positivity)
            calc 16 * (m + 2) ^ 4 ≤ 16 * (2 * (m + 1) ^ 4) := Nat.mul_le_mul_left 16 hle
              _ = 2 * (16 * (m + 1) ^ 4) := by ring
              _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
              _ = 2 ^ (m + 1) := by rw [pow_succ]; ring
        have hL_le : L ≤ 2 * (L / 2 + 1) := by omega
        have hL4 : L ^ 4 ≤ 16 * (L / 2 + 1) ^ 4 := by
          calc L ^ 4 ≤ (2 * (L / 2 + 1)) ^ 4 := Nat.pow_le_pow_left hL_le 4
            _ = 16 * (L / 2 + 1) ^ 4 := by ring
        exact hL4.trans (hpow_half (L / 2) hm)
      exact h1.trans h2
    calc 8 * 2 ^ (L / 4) * L ^ 2 * (t + 3)
        = 8 * (2 ^ (L / 4) * (L ^ 2 * (t + 3))) := by ring
      _ ≤ 8 * (2 ^ (L / 4) * 2 ^ (L / 2)) :=
          Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hL3)
      _ = 8 * 2 ^ (L / 4 + L / 2) := by rw [← pow_add]
      _ ≤ 8 * 2 ^ L := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ 8 * n := Nat.mul_le_mul_left 8 h2L
  have h3 : (15 * n / L + 1) * (2 * t + 4) * (3 * t + 4) ≤ 800 * n := by
    have ht2 : (2 * t + 4) * (3 * t + 4) ≤ 40 * L := by
      have hc := (nat_cube_le_four_two_pow t).trans (Nat.mul_le_mul_left 4 h2t)
      have h1 : (2 * t + 4) * (3 * t + 4) ≤ 10 * t ^ 3 := by
        have h3eq : t ^ 3 = t * t * t := by ring
        clear * - ht6 h3eq; nlinarith
      clear * - hc h1; omega
    have hdiv : (15 * n / L) * L ≤ 15 * n := Nat.div_mul_le_self _ _
    have hp1 : (15 * n / L) * ((2 * t + 4) * (3 * t + 4)) ≤ 600 * n := by
      calc (15 * n / L) * ((2 * t + 4) * (3 * t + 4))
          ≤ (15 * n / L) * (40 * L) := Nat.mul_le_mul_left _ ht2
        _ = 40 * ((15 * n / L) * L) := by ring
        _ ≤ 40 * (15 * n) := Nat.mul_le_mul_left 40 hdiv
        _ = 600 * n := by ring
    have hp2 : (2 * t + 4) * (3 * t + 4) ≤ 20 * n := by clear * - ht2 h1; omega
    have hexp : (15 * n / L + 1) * (2 * t + 4) * (3 * t + 4) =
        (15 * n / L) * ((2 * t + 4) * (3 * t + 4)) + (2 * t + 4) * (3 * t + 4) := by ring
    clear * - hp1 hp2 hexp; omega
  have h4 : (343 * n / L ^ 3 + 2) * (L + 1) * (L + 2) ≤ 1000 * n := by
    have hL12 : (L + 1) * (L + 2) ≤ 2 * L ^ 2 := by clear * - hL64; nlinarith
    have hdiv : (343 * n / L ^ 3) * L ^ 3 ≤ 343 * n := Nat.div_mul_le_self _ _
    have hL2_le_L3 : 2 * L ^ 2 ≤ L ^ 3 := by
      have : 2 ≤ L := by omega
      calc 2 * L ^ 2 ≤ L * L ^ 2 := Nat.mul_le_mul_right _ this
        _ = L ^ 3 := by ring
    have hp1 : (343 * n / L ^ 3) * ((L + 1) * (L + 2)) ≤ 343 * n := by
      calc (343 * n / L ^ 3) * ((L + 1) * (L + 2))
          ≤ (343 * n / L ^ 3) * L ^ 3 := Nat.mul_le_mul_left _ (hL12.trans hL2_le_L3)
        _ ≤ 343 * n := hdiv
    have hp2 : 2 * ((L + 1) * (L + 2)) ≤ 4 * n := by
      have hpow : 4 * L ^ 2 ≤ 4 * L ^ 8 :=
        Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) (by omega))
      clear * - hL12 hpow hL8 h2L; omega
    have hexp : (343 * n / L ^ 3 + 2) * (L + 1) * (L + 2) =
        (343 * n / L ^ 3) * ((L + 1) * (L + 2)) + 2 * ((L + 1) * (L + 2)) := by ring
    clear * - hp1 hp2 hexp; omega
  have hexp : w * (16 + wordCount w (rmqPackedBits (buildRMQData A)).length) =
      16 * w + w * wordCount w (rmqPackedBits (buildRMQData A)).length := by ring
  rw [hexp]
  clear * - hwc hpack h1 h2 h3 h4; omega

/-! ### Theorem 3 (`thm:tdintervalub`) Asymptotic Bit-Space Bound -/

/-- **Theorem 3 (`thm:tdintervalub`, `main.tex:150-153, 357-420`) — Asymptotic Space Bound**:
For any sequences `t, d, f, w : ℕ → ℕ` with `1 ≤ t n`, `1 ≤ d n`, `1 ≤ f n`, `f(n) → ∞`,
eventually `t n ≤ n ^ Ct + 1` (so `log₂ t = O(log₂ n)`), `1 ≤ w n ≤ Cw * (log₂ n + 1)`,
and any family `R n : IntTDRep n (t n) (d n)`, the total bit usage `w n * succinctGraphWords`
satisfies:
`w n * succinctGraphWords - ((2 * d n * t n - 1) * n * log₂ n + 2 * d n * t n * n * log₂ (t n))`
`= o(d n * t n * n * log₂ n)`. -/
theorem thm_tdintervalub_space_isLittleO {t d f w : ℕ → ℕ} {Ct Cw : ℕ}
    (ht : ∀ n, 1 ≤ t n) (hd : ∀ n, 1 ≤ d n)
    (hf_top : Tendsto f atTop atTop)
    (ht_poly : ∀ᶠ n in atTop, t n ≤ n ^ Ct + 1)
    (hw1 : ∀ n, 1 ≤ w n) (hwU : ∀ n, w n ≤ Cw * (Nat.log 2 n + 1))
    (R : ∀ n, IntTDRep n (t n) (d n)) :
    (fun n : ℕ ↦
      ((w n * succinctGraphWords (w n) (f n) (R n) : ℕ) : ℝ) -
      ((2 * (d n : ℝ) * (t n : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) +
        2 * (d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (t n : ℝ)))
      =o[atTop]
    (fun n : ℕ ↦ (d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
  rw [isLittleO_iff]
  intro ε hε
  set εS := ε / (8 * ((Ct : ℝ) + 2))
  have hεS : 0 < εS := by positivity
  obtain ⟨NS0, hNS0⟩ := rs_space_uniform_eps hεS Cw
  obtain ⟨NP0, FP0, hNP0⟩ := permWords_uniform_eps (by positivity : 0 < ε / 8) Cw
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((10000 + 200 * (Cw : ℝ)) / ε)
  have hf_ev : ∀ᶠ n in atTop, FP0 ≤ f n := hf_top.eventually_ge_atTop FP0
  have hln_ev : ∀ᶠ n : ℕ in atTop, max 16 ((10000 + 200 * (Cw : ℝ)) / ε) ≤ Real.logb 2 (n : ℝ) :=
    ((Real.tendsto_logb_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hf_ev, hln_ev, ht_poly,
      eventually_ge_atTop (max (max NS0 NP0) (max (2 ^ 64) (M0 + 1)))]
    with n hfn hln ht_n hn
  have hNS : NS0 ≤ 2 * t n * n := by
    have : NS0 ≤ n := le_trans (le_trans (le_max_left NS0 NP0) (le_max_left _ _)) hn
    have : 1 ≤ t n := ht n
    have : n ≤ 2 * t n * n := Nat.le_mul_of_pos_left n (by omega)
    omega
  have hNP : NP0 ≤ n := le_trans (le_trans (le_max_right NS0 NP0) (le_max_left _ _)) hn
  have hn64 : 2 ^ 64 ≤ n := le_trans (le_trans (le_max_left (2 ^ 64) _) (le_max_right _ _)) hn
  have hn256 : 256 ≤ n := le_trans (by norm_num) hn64
  have hln16 : 16 ≤ Real.logb 2 (n : ℝ) := le_trans (le_max_left _ _) hln
  have hlnM : (10000 + 200 * (Cw : ℝ)) / ε ≤ Real.logb 2 (n : ℝ) := le_trans (le_max_right _ _) hln
  have hln_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have ht1 : 1 ≤ t n := ht n
  have hd1 : 1 ≤ d n := hd n
  have hdt_pos : 1 ≤ d n * t n := Nat.mul_pos hd1 ht1
  have hwU_2tn : w n ≤ Cw * (Nat.log 2 (2 * t n * n) + 1) := by
    refine (hwU n).trans (Nat.mul_le_mul_left Cw (Nat.add_le_add_right ?_ 1))
    exact Nat.log_mono_right (Nat.le_mul_of_pos_left n (by omega))
  have hsg_eq : succinctGraphWords (w n) (f n) (R n) =
      (7 + d n + d n * t n + d n * t n + if d n = 1 then t n else 0) +
      ((List.range (d n)).map (tdSSlotWords (w n) (R n))).sum +
      ((List.range (d n * t n)).map (tdPiSlotWords (w n) (f n) (R n))).sum +
      ((List.range (d n * t n)).map (tdRhoSlotWords (w n) (f n) (R n))).sum +
      ((List.range (if d n = 1 then t n else 0)).map (tdRMQSlotWords (w n) (R n))).sum := by
    rw [succinctGraphWords_eq, sgRMQAddr_eq, sgRhoAddr_eq, sgPiAddr_eq, sgSAddr_eq,
      sgPayloadAddr_eq, sgRMQPTAddr_eq, sgRhoPTAddr_eq, sgPiPTAddr_eq, sgSPTAddr_eq]
  have hlog2t_le : Real.logb 2 ((2 * t n : ℕ) : ℝ) ≤ ((Ct : ℝ) + 2) * Real.logb 2 (n : ℝ) := by
    have hpow : ((2 * t n : ℕ) : ℝ) ≤ (n : ℝ) ^ (Ct + 2) := by
      have h1 : 2 * t n ≤ 2 * (n ^ Ct + 1) := Nat.mul_le_mul_left 2 ht_n
      have h2 : 2 * (n ^ Ct + 1) ≤ n ^ (Ct + 2) := by
        have h4 : 4 ≤ n ^ 2 := by clear * - hn256; nlinarith
        have hnp : 1 ≤ n ^ Ct := Nat.one_le_pow Ct n (by omega)
        calc 2 * (n ^ Ct + 1) ≤ 4 * n ^ Ct := by omega
          _ ≤ n ^ 2 * n ^ Ct := Nat.mul_le_mul_right _ h4
          _ = n ^ (Ct + 2) := by rw [← pow_add]; congr 1; omega
      exact_mod_cast h1.trans h2
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
    rw [Real.logb_pow] at hle
    exact hle.trans_eq (by push_cast; ring)
  have hS_each : ∀ j < d n,
      |((w n * tdSSlotWords (w n) (R n) j : ℕ) : ℝ) -
        ((2 * t n * n : ℕ) : ℝ) * Real.logb 2 ((2 * t n : ℕ) : ℝ)| ≤
        (ε / 4) * ((t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
    intro j hj
    have hslot : tdSSlotWords (w n) (R n) j =
        rsWords (w n) (2 * t n) (tdString (R n) ⟨j, hj⟩) (tdString_lt (R n) ⟨j, hj⟩) := by
      rw [tdSSlotWords_eq]; simp [hj]
    rw [hslot]
    have h1 := hNS0 (2 * t n * n) (2 * t n) (w n) (tdString (R n) ⟨j, hj⟩)
      (tdString_lt (R n) ⟨j, hj⟩) hNS (by omega) (Nat.le_mul_of_pos_right _ (by omega))
      (tdString_length (R n) ⟨j, hj⟩) (hw1 n) hwU_2tn
    refine h1.trans ?_
    calc εS * (((2 * t n * n : ℕ) : ℝ) * Real.logb 2 ((2 * t n : ℕ) : ℝ))
        ≤ εS * (((2 * t n * n : ℕ) : ℝ) * (((Ct : ℝ) + 2) * Real.logb 2 (n : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog2t_le (by positivity)) hεS.le
      _ = (ε / 4) * ((t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
          dsimp only [εS]; push_cast; field_simp; ring
  have hS_sum :
      |((w n * ((List.range (d n)).map (tdSSlotWords (w n) (R n))).sum : ℕ) : ℝ) -
        (2 * (d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (t n : ℝ) +
          2 * (d n : ℝ) * (t n : ℝ) * (n : ℝ))| ≤
        (ε / 4) * ((d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
    have hlog2t : Real.logb 2 ((2 * t n : ℕ) : ℝ) = Real.logb 2 (t n : ℝ) + 1 := by
      push_cast
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
        add_comm]
    have hsum_eq : ∀ m, ((List.range m).map (fun j ↦ w n * tdSSlotWords (w n) (R n) j)).sum =
        ∑ j ∈ Finset.range m, w n * tdSSlotWords (w n) (R n) j := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, Finset.sum_range_succ, ih]
    rw [← list_sum_map_mul_left, hsum_eq, Nat.cast_sum]
    have htarget : 2 * (d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (t n : ℝ) +
        2 * (d n : ℝ) * (t n : ℝ) * (n : ℝ) =
        ∑ _ ∈ Finset.range (d n), ((2 * t n * n : ℕ) : ℝ) * Real.logb 2 ((2 * t n : ℕ) : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hlog2t]; push_cast; ring
    rw [htarget, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ j ∈ Finset.range (d n),
          |((w n * tdSSlotWords (w n) (R n) j : ℕ) : ℝ) -
            ((2 * t n * n : ℕ) : ℝ) * Real.logb 2 ((2 * t n : ℕ) : ℝ)| ≤
        ∑ _ ∈ Finset.range (d n), (ε / 4) * ((t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) :=
      Finset.sum_le_sum fun j hj ↦ hS_each j (Finset.mem_range.mp hj)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    exact hle.trans_eq (by ring)
  have hPi_sum :
      |((w n * ((List.range (d n * t n)).map (tdPiSlotWords (w n) (f n) (R n))).sum : ℕ) : ℝ) -
        ((d n * t n - 1 : ℕ) : ℝ) * ((n : ℝ) * Real.logb 2 (n : ℝ))| ≤
        (ε / 8) * ((d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
    have hsum_eq : ∀ m,
        ((List.range m).map (fun i ↦ w n * tdPiSlotWords (w n) (f n) (R n) i)).sum =
        ∑ i ∈ Finset.range m, w n * tdPiSlotWords (w n) (f n) (R n) i := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, Finset.sum_range_succ, ih]
    rw [← list_sum_map_mul_left, hsum_eq, Nat.cast_sum]
    have hsplit : d n * t n = (d n * t n - 1) + 1 := by omega
    conv_lhs => arg 1; arg 1; rw [hsplit, Finset.sum_range_succ']
    have hzero : tdPiSlotWords (w n) (f n) (R n) 0 = 0 := by simp [tdPiSlotWords_eq]
    rw [hzero, Nat.mul_zero, Nat.cast_zero, add_zero]
    have htarget : ((d n * t n - 1 : ℕ) : ℝ) * ((n : ℝ) * Real.logb 2 (n : ℝ)) =
        ∑ _ ∈ Finset.range (d n * t n - 1), (n : ℝ) * Real.logb 2 (n : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [htarget, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ k ∈ Finset.range (d n * t n - 1),
          |((w n * tdPiSlotWords (w n) (f n) (R n) (k + 1) : ℕ) : ℝ) -
            (n : ℝ) * Real.logb 2 (n : ℝ)| ≤
        ∑ _ ∈ Finset.range (d n * t n - 1), (ε / 8) * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
      apply Finset.sum_le_sum; intro k hk
      have hk_lt : k + 1 < d n * t n := by have := Finset.mem_range.mp hk; omega
      have hcond : (k + 1) / t n < d n ∧ (k + 1) % t n < t n :=
        ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt _ (by omega)⟩
      have hslot : tdPiSlotWords (w n) (f n) (R n) (k + 1) =
          permWords (w n) (tdLeftPerm (R n) ⟨(k + 1) % t n, hcond.2⟩ ⟨(k + 1) / t n, hcond.1⟩)
            (f n) := by
        rw [tdPiSlotWords_eq]; simp [hcond]
      rw [hslot]
      exact hNP0 n (f n) (w n) _ hNP hfn (hw1 n) (hwU n)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    refine hle.trans ?_
    have hdt_le : ((d n * t n - 1 : ℕ) : ℝ) ≤ (d n : ℝ) * (t n : ℝ) := by
      exact_mod_cast Nat.sub_le (d n * t n) 1
    calc ((d n * t n - 1 : ℕ) : ℝ) * ((ε / 8) * ((n : ℝ) * Real.logb 2 (n : ℝ)))
        ≤ ((d n : ℝ) * (t n : ℝ)) * ((ε / 8) * ((n : ℝ) * Real.logb 2 (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hdt_le (by positivity)
      _ = (ε / 8) * ((d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) := by ring
  have hRho_sum :
      |((w n * ((List.range (d n * t n)).map (tdRhoSlotWords (w n) (f n) (R n))).sum : ℕ) : ℝ) -
        (d n : ℝ) * (t n : ℝ) * ((n : ℝ) * Real.logb 2 (n : ℝ))| ≤
        (ε / 8) * ((d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
    have hsum_eq : ∀ m,
        ((List.range m).map (fun i ↦ w n * tdRhoSlotWords (w n) (f n) (R n) i)).sum =
        ∑ i ∈ Finset.range m, w n * tdRhoSlotWords (w n) (f n) (R n) i := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, Finset.sum_range_succ, ih]
    rw [← list_sum_map_mul_left, hsum_eq, Nat.cast_sum]
    have htarget : (d n : ℝ) * (t n : ℝ) * ((n : ℝ) * Real.logb 2 (n : ℝ)) =
        ∑ _ ∈ Finset.range (d n * t n), (n : ℝ) * Real.logb 2 (n : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
    rw [htarget, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ k ∈ Finset.range (d n * t n),
          |((w n * tdRhoSlotWords (w n) (f n) (R n) k : ℕ) : ℝ) -
            (n : ℝ) * Real.logb 2 (n : ℝ)| ≤
        ∑ _ ∈ Finset.range (d n * t n), (ε / 8) * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
      apply Finset.sum_le_sum; intro k hk
      have hk_lt : k < d n * t n := Finset.mem_range.mp hk
      have hcond : k / t n < d n ∧ k % t n < t n :=
        ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt _ (by omega)⟩
      have hslot : tdRhoSlotWords (w n) (f n) (R n) k =
          permWords (w n) (tdRightPerm (R n) ⟨k % t n, hcond.2⟩ ⟨k / t n, hcond.1⟩) (f n) := by
        rw [tdRhoSlotWords_eq]; simp [hcond]
      rw [hslot]
      exact hNP0 n (f n) (w n) _ hNP hfn (hw1 n) (hwU n)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul] at hle
    exact hle.trans_eq (by ring)
  have hRMQ_nat : w n * ((List.range (if d n = 1 then t n else 0)).map
      (tdRMQSlotWords (w n) (R n))).sum ≤ d n * t n * (2000 * n + 20 * w n) := by
    by_cases hd_eq : d n = 1
    · simp only [hd_eq, ↓reduceIte, one_mul]
      rw [← list_sum_map_mul_left]
      have hstep := list_sum_map_le (List.range (t n))
        (fun q ↦ w n * tdRMQSlotWords (w n) (R n) q)
        (fun _ ↦ 2000 * n + 20 * w n) fun q hq ↦ by
          have hq' : q < t n := List.mem_range.mp hq
          have hslot : tdRMQSlotWords (w n) (R n) q =
              rmqWords (w n) (tdRMQArr (hd_eq ▸ R n) ⟨q, hq'⟩) := by
            rw [tdRMQSlotWords_eq]; simp [hd_eq, hq']
          rw [hslot]
          have h := rmqWords_linear (tdRMQArr (hd_eq ▸ R n) ⟨q, hq'⟩) (hw1 n)
            (by rw [tdRMQArr_length]; exact hn64)
          rwa [tdRMQArr_length] at h
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range] at hstep
      exact hstep
    · simp [hd_eq]
  have hw_le_2n : w n ≤ 2 * Cw * n := by
    calc w n ≤ Cw * (Nat.log 2 n + 1) := hwU n
      _ ≤ Cw * (2 * n) := Nat.mul_le_mul_left Cw (by have := Nat.log_le_self 2 n; omega)
      _ = 2 * Cw * n := by ring
  have hhdr_nat : w n * (7 + d n + d n * t n + d n * t n + if d n = 1 then t n else 0) ≤
      22 * Cw * (d n * t n * n) := by
    have h1 : 7 + d n + d n * t n + d n * t n + (if d n = 1 then t n else 0) ≤
        11 * (d n * t n) := by
      have hd_le : d n ≤ d n * t n := Nat.le_mul_of_pos_right (d n) ht1
      have ht_le : t n ≤ d n * t n := Nat.le_mul_of_pos_left (t n) hd1
      split_ifs <;> omega
    calc w n * (7 + d n + d n * t n + d n * t n + if d n = 1 then t n else 0)
        ≤ (2 * Cw * n) * (11 * (d n * t n)) := Nat.mul_le_mul hw_le_2n h1
      _ = 22 * Cw * (d n * t n * n) := by ring
  have hRMQ_nat' : w n * ((List.range (if d n = 1 then t n else 0)).map
      (tdRMQSlotWords (w n) (R n))).sum ≤ (2000 + 40 * Cw) * (d n * t n * n) := by
    have h20 : 2000 * n + 20 * w n ≤ (2000 + 40 * Cw) * n := by
      have : 20 * w n ≤ 40 * Cw * n := by
        calc 20 * w n ≤ 20 * (2 * Cw * n) := Nat.mul_le_mul_left 20 hw_le_2n
          _ = 40 * Cw * n := by ring
      have : (2000 + 40 * Cw) * n = 2000 * n + 40 * Cw * n := by ring
      omega
    calc w n * ((List.range (if d n = 1 then t n else 0)).map
            (tdRMQSlotWords (w n) (R n))).sum
        ≤ d n * t n * (2000 * n + 20 * w n) := hRMQ_nat
      _ ≤ d n * t n * ((2000 + 40 * Cw) * n) := Nat.mul_le_mul_left _ h20
      _ = (2000 + 40 * Cw) * (d n * t n * n) := by ring
  have hlin_tail : (2 + (2000 + 62 * (Cw : ℝ))) * ((d n : ℝ) * (t n : ℝ) * (n : ℝ)) ≤
      (ε / 2) * ((d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
    have h1 : 10000 + 200 * (Cw : ℝ) ≤ ε * Real.logb 2 (n : ℝ) := by
      have := (div_le_iff₀ hε).mp hlnM; linarith
    have h2 : 2 + (2000 + 62 * (Cw : ℝ)) ≤ (ε / 2) * Real.logb 2 (n : ℝ) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ (d n : ℝ) * (t n : ℝ) * (n : ℝ))
    linarith [show (d n : ℝ) * (t n : ℝ) * (n : ℝ) * ((ε / 2) * Real.logb 2 (n : ℝ)) =
      (ε / 2) * ((d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) by ring,
      show (d n : ℝ) * (t n : ℝ) * (n : ℝ) * (2 + (2000 + 62 * (Cw : ℝ))) =
        (2 + (2000 + 62 * (Cw : ℝ))) * ((d n : ℝ) * (t n : ℝ) * (n : ℝ)) by ring]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have hcast_dt : ((d n * t n - 1 : ℕ) : ℝ) = (d n : ℝ) * (t n : ℝ) - 1 := by
    rw [Nat.cast_sub hdt_pos, Nat.cast_mul, Nat.cast_one]
  rw [hcast_dt] at hPi_sum
  have hmul_tot : ((w n * succinctGraphWords (w n) (f n) (R n) : ℕ) : ℝ) =
      ((w n * (7 + d n + d n * t n + d n * t n + if d n = 1 then t n else 0) : ℕ) : ℝ) +
      ((w n * ((List.range (d n)).map (tdSSlotWords (w n) (R n))).sum : ℕ) : ℝ) +
      ((w n * ((List.range (d n * t n)).map (tdPiSlotWords (w n) (f n) (R n))).sum : ℕ) : ℝ) +
      ((w n * ((List.range (d n * t n)).map (tdRhoSlotWords (w n) (f n) (R n))).sum : ℕ) : ℝ) +
      ((w n * ((List.range (if d n = 1 then t n else 0)).map
        (tdRMQSlotWords (w n) (R n))).sum : ℕ) : ℝ) := by
    rw [hsg_eq]; simp only [Nat.mul_add, Nat.cast_add]
  rw [hmul_tot]
  have hhdr_R : ((w n * (7 + d n + d n * t n + d n * t n +
      if d n = 1 then t n else 0) : ℕ) : ℝ) ≤
      22 * (Cw : ℝ) * ((d n : ℝ) * (t n : ℝ) * (n : ℝ)) :=
    (Nat.cast_le (α := ℝ).mpr hhdr_nat).trans_eq (by push_cast; ring)
  have hRMQ_R : ((w n * ((List.range (if d n = 1 then t n else 0)).map
      (tdRMQSlotWords (w n) (R n))).sum : ℕ) : ℝ) ≤
      (2000 + 40 * (Cw : ℝ)) * ((d n : ℝ) * (t n : ℝ) * (n : ℝ)) :=
    (Nat.cast_le (α := ℝ).mpr hRMQ_nat').trans_eq (by push_cast; ring)
  have hhdr_nn : (0 : ℝ) ≤ ((w n * (7 + d n + d n * t n + d n * t n +
      if d n = 1 then t n else 0) : ℕ) : ℝ) := by positivity
  have hRMQ_nn : (0 : ℝ) ≤ ((w n * ((List.range (if d n = 1 then t n else 0)).map
      (tdRMQSlotWords (w n) (R n))).sum : ℕ) : ℝ) := by positivity
  rw [abs_le] at hS_sum hPi_sum hRho_sum ⊢
  constructor <;>
    linarith [show (2 * (d n : ℝ) * (t n : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) =
      ((d n : ℝ) * (t n : ℝ) - 1) * ((n : ℝ) * Real.logb 2 (n : ℝ)) +
        (d n : ℝ) * (t n : ℝ) * ((n : ℝ) * Real.logb 2 (n : ℝ)) by ring,
      show (0 : ℝ) ≤ (d n : ℝ) * (t n : ℝ) * (n : ℝ) by positivity]

/-! ### Theorem 4 (`thm:dssucc`): Succinctness & Poly-`t` Counterexample -/

/-- **Theorem 4 (`thm:dssucc`, `main.tex:166-169, 422-447`) — Succinctness**:
For any sequences `t, d, f, w : ℕ → ℕ` with `1 ≤ t n`, `1 ≤ d n`, `f(n) → ∞`,
`log₂ (t n * d n) = o(log₂ n)` (which implies `t n * d n ^ 2 = o(n / log₂ n)`), and
`1 ≤ w n ≤ Cw * (log₂ n + 1)`, the Theorem 3 Word-RAM data structure `SuccinctGraphAt` is
succinct: its bit usage is at most `log₂ |G_{t(n), d(n)}(n)| + o(log₂ |G_{t(n), d(n)}(n)|)`. -/
theorem thm_dssucc {t d f w : ℕ → ℕ} {Cw : ℕ}
    (ht : ∀ n, 1 ≤ t n) (hd : ∀ n, 1 ≤ d n)
    (hf_top : Tendsto f atTop atTop)
    (hlog_o : (fun n : ℕ ↦ Real.logb 2 ((t n : ℝ) * (d n : ℝ))) =o[atTop]
      (fun n : ℕ ↦ Real.logb 2 (n : ℝ)))
    (hw1 : ∀ n, 1 ≤ w n) (hwU : ∀ n, w n ≤ Cw * (Nat.log 2 n + 1))
    (R : ∀ n, IntTDRep n (t n) (d n)) :
    ∃ g : ℕ → ℝ,
      g =o[atTop] (fun n : ℕ ↦ Real.logb 2 (cardGtd (t n) (d n) n : ℝ)) ∧
      ∀ᶠ n in atTop,
        ((w n * succinctGraphWords (w n) (f n) (R n) : ℕ) : ℝ) ≤
          Real.logb 2 (cardGtd (t n) (d n) n : ℝ) + g n := by
  have ht_poly : ∀ᶠ n in atTop, t n ≤ n ^ 1 + 1 := by
    have h1 := hlog_o.bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h1, eventually_ge_atTop 2] with n hn hn2
    have htd_ge1 : (1 : ℝ) ≤ (t n : ℝ) * (d n : ℝ) := by
      have : 1 ≤ t n * d n := Nat.mul_pos (ht n) (hd n)
      exact_mod_cast this
    have hln_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    rw [Real.norm_of_nonneg (Real.logb_nonneg (by norm_num) htd_ge1),
      Real.norm_of_nonneg hln_nn, one_mul] at hn
    have hle : (t n : ℝ) * (d n : ℝ) ≤ (n : ℝ) :=
      (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mp hn
    have htn_le : (t n : ℝ) ≤ (n : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast hd n
      have ht0 : (0 : ℝ) ≤ (t n : ℝ) := by positivity
      nlinarith
    have hnat : t n ≤ n := by exact_mod_cast htn_le
    rw [pow_one]; omega
  have hspace := thm_tdintervalub_space_isLittleO (Ct := 1) ht hd hf_top ht_poly hw1 hwU R
  have hlb := thm_succreplbkinterval ht hd (isLittleO_td2_of_log_isLittleO ht hd hlog_o)
  have hobs := obs_range_half ht hd hlog_o
  let g : ℕ → ℝ := fun n ↦
    max 0 (((w n * succinctGraphWords (w n) (f n) (R n) : ℕ) : ℝ) -
      Real.logb 2 (cardGtd (t n) (d n) n : ℝ))
  refine ⟨g, ?_, ?_⟩
  · rw [isLittleO_iff]
    intro ε hε
    have hs_ev := hspace.bound (by positivity : 0 < ε / 8)
    have htd_ev := hlog_o.bound (by positivity : 0 < ε / 32)
    have hll_ev := isLittleO_logb_logb.bound (by positivity : 0 < ε / 32)
    have hln_ev : ∀ᶠ n : ℕ in atTop, max 16 (64 / ε) ≤ Real.logb 2 (n : ℝ) :=
      ((Real.tendsto_logb_atTop (by norm_num)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    filter_upwards [hs_ev, hlb, hobs, htd_ev, hll_ev, hln_ev, eventually_ge_atTop 100] with
      n hs hL hO htd hll hln hn100
    have hln16 : 16 ≤ Real.logb 2 (n : ℝ) := le_trans (le_max_left _ _) hln
    have hln64 : 64 / ε ≤ Real.logb 2 (n : ℝ) := le_trans (le_max_right _ _) hln
    have hln_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
    have ht_pos : (0 : ℝ) < (t n : ℝ) := by exact_mod_cast ht n
    have hd_pos : (0 : ℝ) < (d n : ℝ) := by exact_mod_cast hd n
    have hdt_ge1 : (1 : ℝ) ≤ (d n : ℝ) * (t n : ℝ) := by
      have : 1 ≤ d n * t n := Nat.mul_pos (hd n) (ht n); exact_mod_cast this
    have hlogd_nn : 0 ≤ Real.logb 2 (d n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hd n)
    have hlogt_nn : 0 ≤ Real.logb 2 (t n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast ht n)
    have hlogtd : Real.logb 2 ((t n : ℝ) * (d n : ℝ)) =
        Real.logb 2 (t n : ℝ) + Real.logb 2 (d n : ℝ) :=
      Real.logb_mul (ne_of_gt ht_pos) (ne_of_gt hd_pos)
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ Real.logb 2 ((t n : ℝ) * (d n : ℝ))),
      Real.norm_of_nonneg hln_pos.le, hlogtd] at htd
    have hll_nn : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    rw [Real.norm_of_nonneg hll_nn, Real.norm_of_nonneg hln_pos.le] at hll
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hs
    have hs_ub := (abs_le.mp hs).2
    have h64 : 64 ≤ ε * Real.logb 2 (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hln64 hε.le
      rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at this
    have hsub1 : 4 * Real.logb 2 (d n : ℝ) + 4 * Real.logb 2 (t n : ℝ) +
        2 * Real.logb 2 (Real.logb 2 (n : ℝ)) + 1 ≤ (ε / 4) * Real.logb 2 (n : ℝ) := by
      linarith
    have hsub_mul : (4 * (n : ℝ) * Real.logb 2 (d n : ℝ) + 4 * (n : ℝ) * Real.logb 2 (t n : ℝ) +
        2 * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) + (n : ℝ)) * (d n : ℝ) * (t n : ℝ) ≤
        (ε / 4) * ((d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hsub1
        (by positivity : (0 : ℝ) ≤ (d n : ℝ) * (t n : ℝ) * (n : ℝ))
      linarith [show (d n : ℝ) * (t n : ℝ) * (n : ℝ) *
        (4 * Real.logb 2 (d n : ℝ) + 4 * Real.logb 2 (t n : ℝ) +
          2 * Real.logb 2 (Real.logb 2 (n : ℝ)) + 1) =
        (4 * (n : ℝ) * Real.logb 2 (d n : ℝ) + 4 * (n : ℝ) * Real.logb 2 (t n : ℝ) +
          2 * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) + (n : ℝ)) * (d n : ℝ) * (t n : ℝ)
        by ring,
        show (d n : ℝ) * (t n : ℝ) * (n : ℝ) * ((ε / 4) * Real.logb 2 (n : ℝ)) =
          (ε / 4) * ((d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) by ring]
    have hsmall : 2 * (n : ℝ) + (Real.logb 2 (n : ℝ) / 2 + 2) ≤
        (ε / 8) * ((d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
      have hn100R : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      have hln_le_n : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
        have hlt := real_logb_lt_nat_log2_succ (by omega : 1 ≤ n)
        have hle : (Nat.log 2 n : ℝ) + 1 ≤ (n : ℝ) := by
          have h1 : Nat.log 2 n + 1 ≤ n := by
            have := Nat.log_lt_self 2 (by omega : n ≠ 0); omega
          exact_mod_cast h1
        clear * - hlt hle; linarith
      have h64n : 64 ≤ ε * (n : ℝ) := by
        have : 64 / ε ≤ (n : ℝ) := hln64.trans hln_le_n
        have := (div_le_iff₀ hε).mp this
        clear * - this; linarith
      have h3 : 2 * (n : ℝ) + 2 ≤ (3 / 64 : ℝ) * ε * (n : ℝ) * Real.logb 2 (n : ℝ) := by
        have h1 : 2 * (n : ℝ) + 2 ≤ 3 * (n : ℝ) := by clear * - hn100R; linarith
        have h2 : 3 * (n : ℝ) ≤ ((3 / 64 : ℝ) * (ε * Real.logb 2 (n : ℝ))) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by clear * - h64; linarith) (by positivity)
        clear * - h1 h2; linarith
      have h5 : Real.logb 2 (n : ℝ) / 2 ≤ (1 / 64 : ℝ) * ε * (n : ℝ) * Real.logb 2 (n : ℝ) := by
        have h2 : (1 / 2 : ℝ) * Real.logb 2 (n : ℝ) ≤
            ((1 / 64 : ℝ) * (ε * (n : ℝ))) * Real.logb 2 (n : ℝ) :=
          mul_le_mul_of_nonneg_right (by clear * - h64n; linarith) hln_pos.le
        clear * - h2; linarith
      have h4 : (n : ℝ) * Real.logb 2 (n : ℝ) ≤
          (d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_right hdt_ge1
          (by positivity : (0 : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ))
        clear * - h2; linarith
      have h6 : (1 / 16 : ℝ) * ε * ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤
          (ε / 8) * ((d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
        have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ ε / 8)
        have h8 : (0 : ℝ) ≤ ε * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by positivity
        clear * - h7 h8; linarith
      clear * - h3 h5 h6; linarith
    have hdiff : ((w n * succinctGraphWords (w n) (f n) (R n) : ℕ) : ℝ) -
        Real.logb 2 (cardGtd (t n) (d n) n : ℝ) ≤
        (ε / 2) * ((d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
      have halg : (4 * (n : ℝ) * Real.logb 2 (d n : ℝ) + 4 * (n : ℝ) * Real.logb 2 (t n : ℝ) +
          2 * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) + (n : ℝ)) * (d n : ℝ) * (t n : ℝ) =
          (4 * (n : ℝ) * Real.logb 2 (d n : ℝ) + 2 * (n : ℝ) * Real.logb 2 (t n : ℝ) +
          2 * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) + (n : ℝ)) * (d n : ℝ) * (t n : ℝ) +
          2 * (d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (t n : ℝ) := by ring
      clear * - hs_ub hL hsub_mul hsmall halg; linarith
    have hcard_nn : 0 ≤ Real.logb 2 (cardGtd (t n) (d n) n : ℝ) := by
      have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) := by
        positivity
      clear * - h0 hO; linarith
    have hg_nn : 0 ≤ g n := le_max_left 0 _
    rw [Real.norm_of_nonneg hg_nn, Real.norm_of_nonneg hcard_nn]
    apply max_le (by positivity)
    have hO_mul := mul_le_mul_of_nonneg_left hO hε.le
    clear * - hdiff hO_mul; linarith
  · filter_upwards with n
    dsimp only [g]
    have := le_max_right (0 : ℝ) (((w n * succinctGraphWords (w n) (f n) (R n) : ℕ) : ℝ) -
      Real.logb 2 (cardGtd (t n) (d n) n : ℝ))
    linarith

/-- Specialization of Theorem 4 (`thm:dssucc`) to fixed `t, d ≥ 1`. -/
theorem thm_dssucc_const {t d Cw : ℕ} {f w : ℕ → ℕ}
    (ht : 1 ≤ t) (hd : 1 ≤ d) (hf_top : Tendsto f atTop atTop)
    (hw1 : ∀ n, 1 ≤ w n) (hwU : ∀ n, w n ≤ Cw * (Nat.log 2 n + 1))
    (R : ∀ n, IntTDRep n t d) :
    ∃ g : ℕ → ℝ,
      g =o[atTop] (fun n : ℕ ↦ Real.logb 2 (cardGtd t d n : ℝ)) ∧
      ∀ᶠ n in atTop,
        ((w n * succinctGraphWords (w n) (f n) (R n) : ℕ) : ℝ) ≤
          Real.logb 2 (cardGtd t d n : ℝ) + g n := by
  refine thm_dssucc (fun _ ↦ ht) (fun _ ↦ hd) hf_top ?_ hw1 hwU R
  rw [isLittleO_iff]
  intro c hc
  have hln : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hln.eventually_ge_atTop (|Real.logb 2 ((t : ℝ) * (d : ℝ))| / c + 1)] with n hn
  have hln_nn : 0 ≤ Real.logb 2 (n : ℝ) := by
    have : 0 ≤ |Real.logb 2 ((t : ℝ) * (d : ℝ))| / c := by positivity
    linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hln_nn]
  have h1 : |Real.logb 2 ((t : ℝ) * (d : ℝ))| / c ≤ Real.logb 2 (n : ℝ) := by linarith
  linarith [(div_le_iff₀ hc).mp h1]

/-- **Counterexample to literal Theorem 4 (`main.tex:168, 422-447`) under `t d² = o(n / log n)`**:
Taking `d(n) = 1` and `t(n) = max 1 (Nat.sqrt n)` satisfies `t(n) * d(n)^2 = o(n / log₂ n)`, yet
the Theorem 3 space formula `(2 d t - 1) n log₂ n + 2 d t n log₂ t` exceeds `log₂ |G_{t,1}(n)|`
by at least `(1/4) log₂ |G_{t,1}(n)|` for all sufficiently large `n` (so the overhead is NOT
`o(log₂ |G_{t,1}(n)|)`). This establishes that the extra condition `log₂(t d) = o(log₂ n)` in
`thm_dssucc` is mathematically necessary. -/
theorem thm_dssucc_counterexample_poly_t :
    let t : ℕ → ℕ := fun n ↦ max 1 (Nat.sqrt n)
    let d : ℕ → ℕ := fun _ ↦ 1
    (∀ n, 1 ≤ t n) ∧ (∀ n, 1 ≤ d n) ∧
    ((fun n : ℕ ↦ (t n : ℝ) * (d n : ℝ) ^ 2) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 (n : ℝ))) ∧
    (∀ᶠ n in atTop,
      (1 / 4 : ℝ) * Real.logb 2 (cardGtd (t n) (d n) n : ℝ) ≤
        ((2 * (d n : ℝ) * (t n : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) +
          2 * (d n : ℝ) * (t n : ℝ) * (n : ℝ) * Real.logb 2 (t n : ℝ)) -
        Real.logb 2 (cardGtd (t n) (d n) n : ℝ)) := by
  dsimp only
  refine ⟨fun _ ↦ le_max_left 1 _, fun _ ↦ le_rfl, ?_, ?_⟩
  · -- `√n = o(n / log₂ n)` since `log n = o(n^(1/2))`.
    rw [isLittleO_iff]
    intro c hc
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (mul_pos hc hl2)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog,
      eventually_ge_atTop 4] with n hn hn4
    have hsqrt_ge1 : 1 ≤ Nat.sqrt n := by
      have : 1 * 1 ≤ n := by omega
      exact (Nat.le_sqrt).mpr this
    have hmax : max 1 (Nat.sqrt n) = Nat.sqrt n := max_eq_right hsqrt_ge1
    have hsq_le : ((Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by positivity) hn0).mpr (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hln_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    rw [hmax, Nat.cast_one, one_pow, mul_one, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (div_nonneg hn_pos.le hln_pos.le)]
    rw [mul_div_assoc', le_div_iff₀ hln_pos]
    rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))),
      Real.norm_of_nonneg (by positivity)] at hn
    have hlogb_le : Real.logb 2 (n : ℝ) ≤ c * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.logb, div_le_iff₀ hl2]
      linarith [show c * (n : ℝ) ^ (1 / 2 : ℝ) * Real.log 2 =
        c * Real.log 2 * (n : ℝ) ^ (1 / 2 : ℝ) by ring]
    have hmul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    calc ((Nat.sqrt n : ℕ) : ℝ) * Real.logb 2 (n : ℝ)
        ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (c * (n : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul hsq_le hlogb_le hln_pos.le (by positivity)
      _ = c * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = c * (n : ℝ) := by rw [hmul]
  · -- Gap `≥ 2 t n log₂ t - 2 n ≥ (1/2) t n log₂ n ≥ (1/4) log₂ |G_{t,1}(n)|`.
    have hln_ev : ∀ᶠ n : ℕ in atTop, (100 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      ((Real.tendsto_logb_atTop (by norm_num)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 100
    filter_upwards [hln_ev, eventually_ge_atTop 100] with n hln hn100
    set T : ℕ := max 1 (Nat.sqrt n)
    have ht1 : 1 ≤ T := le_max_left 1 _
    have hub : Real.logb 2 (cardGtd T 1 n : ℝ) ≤
        (2 * (T : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) + 2 * (n : ℝ) := by
      have h := logb_cardGt_le ht1 (by omega : 2 ≤ n)
      rwa [cardGt_eq] at h
    have hsq_ge : (n : ℝ) ≤ 4 * (T : ℝ) ^ 2 := by
      have h1 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      have h2 : Nat.sqrt n + 1 ≤ 2 * T := by
        have hsq1 : 1 ≤ Nat.sqrt n := (Nat.le_sqrt).mpr (by omega)
        have : T = Nat.sqrt n := max_eq_right hsq1
        omega
      have h3 : n ≤ 4 * T ^ 2 := by
        calc n ≤ (Nat.sqrt n + 1) ^ 2 := by rw [sq]; omega
          _ ≤ (2 * T) ^ 2 := Nat.pow_le_pow_left h2 2
          _ = 4 * T ^ 2 := by ring
      exact_mod_cast h3
    have hlogt_ge : Real.logb 2 (n : ℝ) / 2 - 1 ≤ Real.logb 2 (T : ℝ) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hsq_ge
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)] at h1
      norm_num at h1; linarith
    have htR : (10 : ℝ) ≤ (T : ℝ) := by
      have : 10 ≤ Nat.sqrt n := (Nat.le_sqrt).mpr (by omega)
      exact_mod_cast le_trans this (le_max_right 1 _)
    have hlogt_ge4 : (1 / 3 : ℝ) * Real.logb 2 (n : ℝ) ≤ Real.logb 2 (T : ℝ) := by linarith
    have hgap : (2 / 3 : ℝ) * (T : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) ≤
        2 * 1 * (T : ℝ) * (n : ℝ) * Real.logb 2 (T : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hlogt_ge4
        (by positivity : (0 : ℝ) ≤ 2 * (T : ℝ) * (n : ℝ))
      linarith [show 2 * (T : ℝ) * (n : ℝ) * ((1 / 3 : ℝ) * Real.logb 2 (n : ℝ)) =
        (2 / 3 : ℝ) * (T : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) by ring,
        show 2 * (T : ℝ) * (n : ℝ) * Real.logb 2 (T : ℝ) =
        2 * 1 * (T : ℝ) * (n : ℝ) * Real.logb 2 (T : ℝ) by ring]
    have h2n_small : 2 * (n : ℝ) ≤ (1 / 20 : ℝ) * (T : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) := by
      have h1000 : (1000 : ℝ) ≤ (T : ℝ) * Real.logb 2 (n : ℝ) := by
        clear * - htR hln; nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1000 (by positivity : (0 : ℝ) ≤ (n : ℝ))
      clear * - h2; linarith
    have hub_simp : (1 / 4 : ℝ) * Real.logb 2 (cardGtd T 1 n : ℝ) ≤
        (1 / 2 : ℝ) * (T : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) + (1 / 2 : ℝ) * (n : ℝ) := by
      have h1 : (2 * (T : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) ≤
          2 * (T : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) := by
        have : (0 : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by positivity
        linarith
      clear * - hub h1; linarith
    have h1 : (2 * ((1 : ℕ) : ℝ) * (T : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) =
        (2 * (T : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) := by norm_num
    have h2 : 2 * ((1 : ℕ) : ℝ) * (T : ℝ) * (n : ℝ) * Real.logb 2 (T : ℝ) =
        2 * 1 * (T : ℝ) * (n : ℝ) * Real.logb 2 (T : ℝ) := by norm_num
    rw [h1, h2]
    clear * - hub hub_simp hgap h2n_small; linarith

/-! ### Remark 11 (`main.tex:449-451`): Non-Succinctness of Lee–Wong Extra Space -/

/-- **Remark 11 (`main.tex:449-451`)**: For every fixed dimension `d ≥ 1`,
`(log₂ n) ^ (2 * d) / (d * log₂ n) → ∞` as `n → ∞`. Consequently, Lee–Wong's additional
`O(t n (log₂ n) ^ (2 * d))` bits are never `o(d t n log₂ n)` (so Remark 11's claim that this
scheme stays succinct for `t^2 = o(n / log n)` and `d = o(log log n / log log log n)` cannot hold
without changing the space term). -/
theorem remark_lee_wong_not_littleO {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ ↦ (Real.logb 2 (n : ℝ)) ^ (2 * d) / ((d : ℝ) * Real.logb 2 (n : ℝ)))
      atTop atTop := by
  have hln : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdiv : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (d : ℝ)) atTop atTop :=
    Filter.Tendsto.atTop_div_const hpos hln
  refine Filter.tendsto_atTop_mono' atTop ?_ hdiv
  filter_upwards [hln.eventually_ge_atTop 1] with n hn1
  have hln_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have hpow : (Real.logb 2 (n : ℝ)) ^ 2 ≤ (Real.logb 2 (n : ℝ)) ^ (2 * d) := by
    have : 2 ≤ 2 * d := by omega
    exact pow_le_pow_right₀ hn1 this
  rw [div_le_div_iff₀ hpos (mul_pos hpos hln_pos)]
  have hsq : Real.logb 2 (n : ℝ) * ((d : ℝ) * Real.logb 2 (n : ℝ)) =
      (d : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 := by ring
  rw [hsq]
  exact (mul_le_mul_of_nonneg_left hpow hpos.le).trans_eq (by ring)

end Papers.arxiv_2311_02427
