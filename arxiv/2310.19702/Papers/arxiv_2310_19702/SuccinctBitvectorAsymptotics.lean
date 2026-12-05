module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "Rank and Select on Degenerate Strings", arXiv:2310.19702,
   https://arxiv.org/abs/2310.19702. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19702.SuccinctBitvectorLayout
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic `o(ℓ)` Bit-Space Analysis of the Succinct Bitvector `𝒱`

This module proves that the auxiliary bit overhead `bvAuxBits ℓ (w ℓ)` of our concrete
Jacobson–Clark succinct bitvector `𝒱` (defined in `SuccinctBitvectorSpec.lean`) satisfies
`bvAuxBits ℓ (w ℓ) = o(ℓ)` as `ℓ → ∞` whenever `w(ℓ) = o(ℓ)` — in particular for any logarithmic
word size `w(ℓ) = O(log ℓ)` as assumed in Section 2 (`main.tex:74`).

## Main results

* `bvAuxBits_isLittleO`: `(fun ℓ ↦ (bvAuxBits ℓ (w ℓ) : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ))` for any
  word-size schedule `w` with `(fun ℓ ↦ (w ℓ : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ))`.
* `bvTotalBits_sub_isLittleO`:
  `(fun ℓ ↦ (bvTotalBits ℓ (w ℓ) : ℝ) - (ℓ : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ))`.
* `bvTotalBits_logWord_isLittleO`: specialization to any logarithmic word-size schedule
  `w ℓ ≤ C * (Nat.log 2 ℓ + 1) + C₀`.
-/

public section

namespace Papers.arxiv_2310_19702

open Filter Asymptotics

private theorem tendsto_natLog_atTop : Tendsto (fun ℓ : ℕ ↦ (Nat.log 2 ℓ : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨2 ^ (⌈b⌉₊ + 1), fun ℓ hℓ ↦ ?_⟩
  have h1 : ⌈b⌉₊ + 1 ≤ Nat.log 2 ℓ := by
    have := Nat.log_mono_right (b := 2) hℓ
    rw [Nat.log_pow one_lt_two] at this
    exact this
  have h2 : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
  have h3 : ((⌈b⌉₊ + 1 : ℕ) : ℝ) ≤ (Nat.log 2 ℓ : ℝ) := by exact_mod_cast h1
  push_cast at h3
  linarith

private theorem tendsto_bvL_atTop : Tendsto (fun ℓ : ℕ ↦ (bvL ℓ : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp tendsto_natLog_atTop b
  refine ⟨N, fun ℓ hℓ ↦ ?_⟩
  have := hN ℓ hℓ
  have hlt : (Nat.log 2 ℓ : ℝ) < (bvL ℓ : ℝ) := by exact_mod_cast natLog_lt_bvL ℓ
  linarith

private theorem tendsto_bvB_atTop : Tendsto (fun ℓ : ℕ ↦ (bvB ℓ : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp tendsto_natLog_atTop (2 * b + 2)
  refine ⟨N, fun ℓ hℓ ↦ ?_⟩
  have h1 := hN ℓ hℓ
  have h2 : Nat.log 2 ℓ / 2 ≤ bvB ℓ := le_max_right _ _
  have h3 : (Nat.log 2 ℓ : ℝ) - 1 ≤ 2 * (Nat.log 2 ℓ / 2 : ℕ) := by
    have hd := Nat.div_add_mod' (Nat.log 2 ℓ) 2
    have hm := Nat.mod_lt (Nat.log 2 ℓ) Nat.two_pos
    have hle : (Nat.log 2 ℓ : ℝ) ≤ 2 * (Nat.log 2 ℓ / 2 : ℕ) + 1 := by
      exact_mod_cast (show Nat.log 2 ℓ ≤ 2 * (Nat.log 2 ℓ / 2) + 1 by omega)
    linarith
  have h4 : ((Nat.log 2 ℓ / 2 : ℕ) : ℝ) ≤ (bvB ℓ : ℝ) := by exact_mod_cast h2
  linarith

private theorem tendsto_bvD_atTop : Tendsto (fun ℓ : ℕ ↦ (bvD ℓ : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp tendsto_natLog_atTop b
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp tendsto_bvL_atTop (M : ℝ)
  refine ⟨N, fun ℓ hℓ ↦ ?_⟩
  have hL : M ≤ bvL ℓ := by exact_mod_cast hN ℓ hℓ
  have h1 := hM (bvL ℓ) hL
  have hlt : (Nat.log 2 (bvL ℓ) : ℝ) < (bvD ℓ : ℝ) := by exact_mod_cast natLog_bvL_lt_bvD ℓ
  linarith

/-- Elementary growth bound: `m ^ 4 ≤ 2 ^ m` for all `m ≥ 16`. -/
private theorem pow_four_le_two_pow {m : ℕ} (hm : 16 ≤ m) : m ^ 4 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    -- `(k + 1)^4 ≤ 2 * k^4` for `k ≥ 16` since `4 k^3 + 6 k^2 + 4 k + 1 ≤ k^4`.
    have hstep : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
      have h1 : 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 ≤ k ^ 4 := by
        have hk1 : 1 ≤ k := by omega
        have h16 : 16 ≤ k := hk
        nlinarith [sq_nonneg k, sq_nonneg (k * k)]
      have hexp : (k + 1) ^ 4 = k ^ 4 + (4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1) := by ring
      omega
    calc (k + 1) ^ 4 ≤ 2 * k ^ 4 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Elementary growth bound: `m ^ 3 ≤ 2 ^ m` for all `m ≥ 10`. -/
private theorem pow_three_le_two_pow {m : ℕ} (hm : 10 ≤ m) : m ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
      have h1 : 3 * k ^ 2 + 3 * k + 1 ≤ k ^ 3 := by nlinarith
      have hexp : (k + 1) ^ 3 = k ^ 3 + (3 * k ^ 2 + 3 * k + 1) := by ring
      omega
    calc (k + 1) ^ 3 ≤ 2 * k ^ 3 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- `bvD ℓ ^ 4 ≤ 2 ^ (bvD ℓ)` once `bvD ℓ ≥ 16`, giving `d^3 / b → 0` and `L / 2^b → 0`. -/
private theorem isLittleO_bvD_cube_bvB :
    (fun ℓ : ℕ ↦ ((bvD ℓ ^ 3 : ℕ) : ℝ)) =o[atTop] (fun ℓ : ℕ ↦ (bvB ℓ : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ ℓ in atTop, max 16 (⌈16 / c⌉₊ + 1) ≤ bvD ℓ := by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp tendsto_bvD_atTop ((max 16 (⌈16 / c⌉₊ + 1) : ℕ) : ℝ)
    rw [Filter.eventually_atTop]
    exact ⟨N, fun ℓ hℓ ↦ by exact_mod_cast hN ℓ hℓ⟩
  have h2 : ∀ᶠ ℓ in atTop, 4 ≤ Nat.log 2 ℓ := by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp tendsto_natLog_atTop 4
    rw [Filter.eventually_atTop]
    exact ⟨N, fun ℓ hℓ ↦ by exact_mod_cast hN ℓ hℓ⟩
  filter_upwards [h1, h2] with ℓ hD hlog
  have hD16 : 16 ≤ bvD ℓ := le_trans (le_max_left _ _) hD
  have hDc : ⌈16 / c⌉₊ + 1 ≤ bvD ℓ := le_trans (le_max_right _ _) hD
  -- `2 ^ (bvD ℓ - 1) ≤ bvL ℓ` and `bvL ℓ ≤ 4 * bvB ℓ`, while `bvD ℓ ^ 4 ≤ 2 ^ (bvD ℓ)`.
  have hpowL : 2 ^ (bvD ℓ - 1) ≤ bvL ℓ := two_pow_bvD_pred_le_bvL ℓ
  have hL_le_4B : bvL ℓ ≤ 4 * bvB ℓ := bvL_le_four_mul_bvB hlog
  have hD4_le_8B : bvD ℓ ^ 4 ≤ 8 * bvB ℓ := by
    have hpow := pow_four_le_two_pow hD16
    have h2pow : 2 ^ bvD ℓ = 2 * 2 ^ (bvD ℓ - 1) := by
      have : bvD ℓ = (bvD ℓ - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
    omega
  have hD4r : (bvD ℓ : ℝ) ^ 4 ≤ 8 * (bvB ℓ : ℝ) := by exact_mod_cast hD4_le_8B
  have hDr_ge : 16 / c ≤ (bvD ℓ : ℝ) := by
    have hceil : 16 / c ≤ (⌈16 / c⌉₊ : ℝ) := Nat.le_ceil _
    have : (⌈16 / c⌉₊ : ℝ) ≤ (bvD ℓ : ℝ) := by exact_mod_cast (show ⌈16 / c⌉₊ ≤ bvD ℓ by omega)
    linarith
  have hgoal : (bvD ℓ : ℝ) ^ 3 ≤ c * (bvB ℓ : ℝ) := by
    have hmul : (16 / c) * (bvD ℓ : ℝ) ^ 3 ≤ (bvD ℓ : ℝ) ^ 4 := by
      have : (bvD ℓ : ℝ) ^ 4 = (bvD ℓ : ℝ) * (bvD ℓ : ℝ) ^ 3 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hDr_ge (by positivity)
    have h8 : (16 / c) * (bvD ℓ : ℝ) ^ 3 ≤ 8 * (bvB ℓ : ℝ) := le_trans hmul hD4r
    have hc_mul := mul_le_mul_of_nonneg_left h8 hc.le
    have hsimp : c * ((16 / c) * (bvD ℓ : ℝ) ^ 3) = 16 * (bvD ℓ : ℝ) ^ 3 := by
      field_simp
    have h8c : c * (8 * (bvB ℓ : ℝ)) = 8 * (c * (bvB ℓ : ℝ)) := by ring
    rw [hsimp, h8c] at hc_mul
    have hnn : (0 : ℝ) ≤ (bvD ℓ : ℝ) ^ 3 := by positivity
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  simpa using hgoal

/-- `bvKBlk ℓ = o(bvB ℓ)` since `bvKBlk ℓ ≤ Nat.log 2 (bvS ℓ) + 1 ≤ 3 * bvD ℓ` for large `ℓ`. -/
private theorem isLittleO_bvKBlk_bvB :
    (fun ℓ : ℕ ↦ (bvKBlk ℓ : ℝ)) =o[atTop] (fun ℓ : ℕ ↦ (bvB ℓ : ℝ)) := by
  have hle : ∀ ℓ : ℕ, bvKBlk ℓ ≤ 3 * bvD ℓ := by
    intro ℓ
    have hP := bvParams_bounds ℓ
    have hS_lt : bvS ℓ < 2 ^ (2 * bvD ℓ + 1) := bvS_lt_two_pow_bvD ℓ
    have hlogS : Nat.log 2 (bvS ℓ) < 2 * bvD ℓ + 1 :=
      (Nat.log_lt_iff_lt_pow one_lt_two (by have := hP.2.2.2.2.2.2.2.1; omega)).mpr hS_lt
    have hK_le : bvKBlk ℓ ≤ Nat.log 2 (bvS ℓ) + 1 := min_le_left _ _
    have hD1 : 1 ≤ bvD ℓ := hP.2.2.2.2.1
    omega
  refine IsLittleO.trans_isBigO ?_ (isBigO_refl _ _)
  have h1 : (fun ℓ : ℕ ↦ (bvKBlk ℓ : ℝ)) =O[atTop] (fun ℓ : ℕ ↦ ((bvD ℓ ^ 3 : ℕ) : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨3, Filter.Eventually.of_forall fun ℓ ↦ ?_⟩
    have hD1 : 1 ≤ bvD ℓ := (bvParams_bounds ℓ).2.2.2.2.1
    have hD_le_cube : bvD ℓ ≤ bvD ℓ ^ 3 := by
      calc bvD ℓ = bvD ℓ * 1 * 1 := by ring
        _ ≤ bvD ℓ * bvD ℓ * bvD ℓ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hD1) hD1
        _ = bvD ℓ ^ 3 := by ring
    have hcast : (bvKBlk ℓ : ℝ) ≤ 3 * ((bvD ℓ ^ 3 : ℕ) : ℝ) := by
      have : bvKBlk ℓ ≤ 3 * bvD ℓ ^ 3 := (hle ℓ).trans (Nat.mul_le_mul_left 3 hD_le_cube)
      exact_mod_cast this
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact hcast
  exact h1.trans_isLittleO isLittleO_bvD_cube_bvB

/-- `2 ^ bvB ℓ * bvB ℓ * bvKPop ℓ = o(ℓ)`. -/
private theorem isLittleO_fourRussians :
    (fun ℓ : ℕ ↦ ((bvSelTabLen ℓ * bvKPop ℓ : ℕ) : ℝ)) =o[atTop] (fun ℓ : ℕ ↦ (ℓ : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ ℓ in atTop, max 16 (⌈4 / c⌉₊ + 1) ≤ bvB ℓ := by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp tendsto_bvB_atTop ((max 16 (⌈4 / c⌉₊ + 1) : ℕ) : ℝ)
    rw [Filter.eventually_atTop]
    exact ⟨N, fun ℓ hℓ ↦ by exact_mod_cast hN ℓ hℓ⟩
  have h2 : ∀ᶠ ℓ in atTop, 4 ≤ ℓ := Filter.eventually_ge_atTop 4
  filter_upwards [h1, h2] with ℓ hB hℓ4
  have hP := bvParams_bounds ℓ
  have hB16 : 16 ≤ bvB ℓ := le_trans (le_max_left _ _) hB
  have hBc : ⌈4 / c⌉₊ + 1 ≤ bvB ℓ := le_trans (le_max_right _ _) hB
  -- `2 ^ (2 * b) ≤ ℓ` since `b = Nat.log 2 ℓ / 2` (for `b ≥ 16 > 1`).
  have hb_eq : bvB ℓ = Nat.log 2 ℓ / 2 := bvB_eq_half_log (by omega)
  have h2b_le_ℓ : 2 ^ bvB ℓ * 2 ^ bvB ℓ ≤ ℓ := by
    rw [← Nat.pow_add]
    have hexp : bvB ℓ + bvB ℓ ≤ Nat.log 2 ℓ := by omega
    exact (Nat.pow_le_pow_right Nat.two_pos hexp).trans (Nat.pow_log_le_self 2 (by omega))
  -- `bvKPop ℓ ≤ bvB ℓ` and `b ^ 3 ≤ 2 ^ b` (for `b ≥ 10`), so
  -- `2^b * b * kPop * b ≤ 2^b * b^3 ≤ 2^b * 2^b ≤ ℓ`!
  have hKP_le_B : bvKPop ℓ ≤ bvB ℓ := bvKPop_le_bvB ℓ
  have hcube : bvB ℓ ^ 3 ≤ 2 ^ bvB ℓ := pow_three_le_two_pow (by omega)
  have hprod_le : bvSelTabLen ℓ * bvKPop ℓ * bvB ℓ ≤ ℓ := by
    rw [bvSelTabLen_eq_pow_mul]
    calc 2 ^ bvB ℓ * bvB ℓ * bvKPop ℓ * bvB ℓ
        ≤ 2 ^ bvB ℓ * bvB ℓ * bvB ℓ * bvB ℓ :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hKP_le_B)
      _ = 2 ^ bvB ℓ * bvB ℓ ^ 3 := by ring
      _ ≤ 2 ^ bvB ℓ * 2 ^ bvB ℓ := Nat.mul_le_mul_left _ hcube
      _ ≤ ℓ := h2b_le_ℓ
  have hprodr : ((bvSelTabLen ℓ * bvKPop ℓ : ℕ) : ℝ) * (bvB ℓ : ℝ) ≤ (ℓ : ℝ) := by
    exact_mod_cast hprod_le
  have hBr_ge : 4 / c ≤ (bvB ℓ : ℝ) := by
    have hceil : 4 / c ≤ (⌈4 / c⌉₊ : ℝ) := Nat.le_ceil _
    have : (⌈4 / c⌉₊ : ℝ) ≤ (bvB ℓ : ℝ) := by exact_mod_cast (show ⌈4 / c⌉₊ ≤ bvB ℓ by omega)
    linarith
  have hgoal : ((bvSelTabLen ℓ * bvKPop ℓ : ℕ) : ℝ) ≤ c * (ℓ : ℝ) := by
    have h1 : (4 / c) * ((bvSelTabLen ℓ * bvKPop ℓ : ℕ) : ℝ) ≤ (ℓ : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((bvSelTabLen ℓ * bvKPop ℓ : ℕ) : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hBr_ge hnn
      linarith
    have hc_mul := mul_le_mul_of_nonneg_left h1 hc.le
    have hsimp : c * ((4 / c) * ((bvSelTabLen ℓ * bvKPop ℓ : ℕ) : ℝ)) =
        4 * ((bvSelTabLen ℓ * bvKPop ℓ : ℕ) : ℝ) := by field_simp
    rw [hsimp] at hc_mul
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact hgoal

/-- `bvL ℓ = o(ℓ)` (and hence `bvB ℓ = o(ℓ)` and `bvD ℓ = o(ℓ)`). -/
theorem isLittleO_bvL_id :
    (fun ℓ : ℕ ↦ (bvL ℓ : ℝ)) =o[atTop] (fun ℓ : ℕ ↦ (ℓ : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ ℓ in atTop, max 10 (⌈4 / c⌉₊ + 1) ≤ bvL ℓ := by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp tendsto_bvL_atTop ((max 10 (⌈4 / c⌉₊ + 1) : ℕ) : ℝ)
    rw [Filter.eventually_atTop]
    exact ⟨N, fun ℓ hℓ ↦ by exact_mod_cast hN ℓ hℓ⟩
  filter_upwards [h1] with ℓ hL
  have hL10 : 10 ≤ bvL ℓ := le_trans (le_max_left _ _) hL
  have hLc : ⌈4 / c⌉₊ + 1 ≤ bvL ℓ := le_trans (le_max_right _ _) hL
  -- `2 ^ (bvL ℓ - 1) ≤ ℓ` and `L^3 ≤ 2^L = 2 * 2^(L-1) ≤ 2 * ℓ`, so `L^2 ≤ 2 * ℓ / L`!
  have hpow_le : 2 ^ (bvL ℓ - 1) ≤ ℓ := two_pow_bvL_pred_le (by omega)
  have hcube : bvL ℓ ^ 3 ≤ 2 ^ bvL ℓ := pow_three_le_two_pow hL10
  have h2pow : 2 ^ bvL ℓ = 2 * 2 ^ (bvL ℓ - 1) := by
    have : bvL ℓ = (bvL ℓ - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
  have hL2_le : bvL ℓ * bvL ℓ ≤ 2 * ℓ := by
    have : bvL ℓ * bvL ℓ ≤ bvL ℓ ^ 3 := by
      have : 1 ≤ bvL ℓ := by omega
      calc bvL ℓ * bvL ℓ = bvL ℓ * bvL ℓ * 1 := by ring
        _ ≤ bvL ℓ * bvL ℓ * bvL ℓ := Nat.mul_le_mul_left _ this
        _ = bvL ℓ ^ 3 := by ring
    omega
  have hLr_ge : 4 / c ≤ (bvL ℓ : ℝ) := by
    have hceil : 4 / c ≤ (⌈4 / c⌉₊ : ℝ) := Nat.le_ceil _
    have : (⌈4 / c⌉₊ : ℝ) ≤ (bvL ℓ : ℝ) := by exact_mod_cast (show ⌈4 / c⌉₊ ≤ bvL ℓ by omega)
    linarith
  have hL2r : (bvL ℓ : ℝ) * (bvL ℓ : ℝ) ≤ 2 * (ℓ : ℝ) := by exact_mod_cast hL2_le
  have h1 : (4 / c) * (bvL ℓ : ℝ) ≤ 2 * (ℓ : ℝ) := by
    have := mul_le_mul_of_nonneg_right hLr_ge (by positivity : (0 : ℝ) ≤ (bvL ℓ : ℝ))
    linarith
  have hc_mul := mul_le_mul_of_nonneg_left h1 hc.le
  have hsimp : c * ((4 / c) * (bvL ℓ : ℝ)) = 4 * (bvL ℓ : ℝ) := by field_simp
  rw [hsimp] at hc_mul
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  linarith

/-- Helper: if `f ℓ = o(g ℓ)` and `0 < g ℓ`, then `(ℓ / g ℓ) * f ℓ = o(ℓ)`. -/
private theorem isLittleO_div_mul {f g : ℕ → ℕ}
    (hg : ∀ ℓ, 1 ≤ g ℓ)
    (hfg : (fun ℓ ↦ (f ℓ : ℝ)) =o[atTop] (fun ℓ ↦ (g ℓ : ℝ))) :
    (fun ℓ ↦ (((ℓ / g ℓ) * f ℓ : ℕ) : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ)) := by
  rw [Asymptotics.isLittleO_iff] at hfg ⊢
  intro c hc
  filter_upwards [hfg hc] with ℓ hℓ
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hℓ ⊢
  have hg_pos : (0 : ℝ) < (g ℓ : ℝ) := by exact_mod_cast hg ℓ
  have hdiv : ((ℓ / g ℓ : ℕ) : ℝ) * (g ℓ : ℝ) ≤ (ℓ : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self ℓ (g ℓ)
  push_cast
  calc ((ℓ / g ℓ : ℕ) : ℝ) * (f ℓ : ℝ)
      ≤ ((ℓ / g ℓ : ℕ) : ℝ) * (c * (g ℓ : ℝ)) :=
        mul_le_mul_of_nonneg_left hℓ (by positivity)
    _ = c * (((ℓ / g ℓ : ℕ) : ℝ) * (g ℓ : ℝ)) := by ring
    _ ≤ c * (ℓ : ℝ) := mul_le_mul_of_nonneg_left hdiv hc.le

/-- Helper: if `g ℓ → ∞`, then `ℓ / g ℓ = o(ℓ)`. -/
private theorem isLittleO_div_of_tendsto {g : ℕ → ℕ}
    (hg1 : ∀ ℓ, 1 ≤ g ℓ) (hg : Tendsto (fun ℓ ↦ (g ℓ : ℝ)) atTop atTop) :
    (fun ℓ ↦ ((ℓ / g ℓ : ℕ) : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ)) := by
  have h1 : (fun _ : ℕ ↦ ((1 : ℕ) : ℝ)) =o[atTop] (fun ℓ ↦ (g ℓ : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [hg.eventually_ge_atTop (1 / c)] with ℓ hℓ
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left hℓ hc.le
    rw [mul_one_div_cancel hc.ne'] at this
    simpa using this
  simpa using isLittleO_div_mul hg1 h1

/-- **Main succinctness theorem for `𝒱`**: for any word-size schedule `w : ℕ → ℕ` with
`w(ℓ) = o(ℓ)` (in particular any logarithmic word size `w(ℓ) = O(log ℓ)`), the auxiliary space
`bvAuxBits ℓ (w ℓ)` of our Jacobson–Clark bitvector `𝒱` is `o(ℓ)`. -/
theorem bvAuxBits_isLittleO {w : ℕ → ℕ}
    (hw : (fun ℓ ↦ (w ℓ : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ))) :
    (fun ℓ ↦ (bvAuxBits ℓ (w ℓ) : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ)) := by
  -- Term-by-term `=o[atTop] (fun ℓ ↦ (ℓ : ℝ))` bounds:
  have hB_o : (fun ℓ ↦ (bvB ℓ : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ)) := by
    refine IsBigO.trans_isLittleO ?_ isLittleO_bvL_id
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun ℓ ↦ ?_⟩
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact_mod_cast (bvParams_bounds ℓ).2.2.2.1
  have hD_o : (fun ℓ ↦ (bvD ℓ : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ)) := by
    refine IsBigO.trans_isLittleO ?_ isLittleO_bvL_id
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun ℓ ↦ ?_⟩
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact_mod_cast (bvParams_bounds ℓ).2.2.2.2.2.2.1
  -- Term 2: `bvSupLen ℓ * bvL ℓ = (ℓ / (2 L b) + 1) * L ≤ ℓ / b + L = o(ℓ)`.
  have hSup_o : (fun ℓ ↦ ((bvSupLen ℓ * bvL ℓ : ℕ) : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ)) := by
    have hdiv_b : (fun ℓ ↦ ((ℓ / bvB ℓ : ℕ) : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ)) :=
      isLittleO_div_of_tendsto (fun ℓ ↦ (bvParams_bounds ℓ).2.2.1) tendsto_bvB_atTop
    have hsum := hdiv_b.add isLittleO_bvL_id
    refine IsBigO.trans_isLittleO ?_ hsum
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun ℓ ↦ ?_⟩
    have hP := bvParams_bounds ℓ
    have hle : bvSupLen ℓ * bvL ℓ ≤ ℓ / bvB ℓ + bvL ℓ := bvSupLen_mul_bvL_le ℓ
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact_mod_cast hle
  -- Term 3: `bvBlkLen ℓ * bvKBlk ℓ = (ℓ / b + 1) * kBlk = o(ℓ)`.
  have hBlk_o : (fun ℓ ↦ ((bvBlkLen ℓ * bvKBlk ℓ : ℕ) : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ)) := by
    have h1 := isLittleO_div_mul (fun ℓ ↦ (bvParams_bounds ℓ).2.2.1) isLittleO_bvKBlk_bvB
    have h2 : (fun ℓ ↦ (bvKBlk ℓ : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ)) := by
      refine IsBigO.trans_isLittleO ?_ isLittleO_bvL_id
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, Filter.Eventually.of_forall fun ℓ ↦ ?_⟩
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      exact_mod_cast (bvParams_bounds ℓ).2.2.2.2.2.2.2.2.2.1
    refine IsBigO.trans_isLittleO ?_ (h1.add h2)
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun ℓ ↦ ?_⟩
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    rw [bvBlkLen_eq_div_succ]; push_cast; linarith
  -- Term 4 & 5: `bvPopLen ℓ * bvKPop ℓ ≤ bvSelTabLen ℓ * bvKPop ℓ = o(ℓ)`.
  have hPop_o : (fun ℓ ↦ ((bvPopLen ℓ * bvKPop ℓ : ℕ) : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ)) := by
    refine IsBigO.trans_isLittleO ?_ isLittleO_fourRussians
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun ℓ ↦ ?_⟩
    have h1 : bvPopLen ℓ * bvKPop ℓ ≤ bvSelTabLen ℓ * bvKPop ℓ :=
      Nat.mul_le_mul_right _ (bvPopLen_le_bvSelTabLen ℓ)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact_mod_cast h1
  -- Term 6: `bvM1Max ℓ * (3 * bvL ℓ + 1) ≤ (ℓ / L² + 1) * (4 L) ≤ 4 * (ℓ / L) + 4 L = o(ℓ)`.
  have hdiv_L : (fun ℓ ↦ ((ℓ / bvL ℓ : ℕ) : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ)) :=
    isLittleO_div_of_tendsto (fun ℓ ↦ (bvParams_bounds ℓ).1) tendsto_bvL_atTop
  have hM1_o : (fun ℓ ↦ ((bvM1Max ℓ * (3 * bvL ℓ + 1) : ℕ) : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ)) := by
    refine IsBigO.trans_isLittleO ?_ (hdiv_L.add isLittleO_bvL_id)
    rw [Asymptotics.isBigO_iff]
    refine ⟨4, Filter.Eventually.of_forall fun ℓ ↦ ?_⟩
    have hP := bvParams_bounds ℓ
    have h1 : bvM1Max ℓ ≤ ℓ / bvS1 ℓ + 1 := min_le_right _ _
    have h2 : (ℓ / bvS1 ℓ) * bvL ℓ ≤ ℓ / bvL ℓ := div_bvS1_mul_bvL_le ℓ
    have h3 : bvM1Max ℓ * (3 * bvL ℓ + 1) ≤ 4 * (ℓ / bvL ℓ + bvL ℓ) := by
      have : 3 * bvL ℓ + 1 ≤ 4 * bvL ℓ := by omega
      calc bvM1Max ℓ * (3 * bvL ℓ + 1)
          ≤ (ℓ / bvS1 ℓ + 1) * (4 * bvL ℓ) := Nat.mul_le_mul h1 this
        _ = 4 * ((ℓ / bvS1 ℓ) * bvL ℓ) + 4 * bvL ℓ := by ring
        _ ≤ 4 * (ℓ / bvL ℓ) + 4 * bvL ℓ := by omega
        _ = 4 * (ℓ / bvL ℓ + bvL ℓ) := by ring
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast h3
  -- Term 7: `bvSp1Max ℓ * bvL ℓ ≤ (ℓ / L^4) * L^2 * L ≤ ℓ / L = o(ℓ)`.
  have hSp1_o : (fun ℓ ↦ ((bvSp1Max ℓ * bvL ℓ : ℕ) : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ)) := by
    refine IsBigO.trans_isLittleO ?_ hdiv_L
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun ℓ ↦ ?_⟩
    have h1 : bvSp1Max ℓ ≤ (ℓ / bvT1 ℓ) * bvS1 ℓ := min_le_right _ _
    have h2 : (ℓ / bvT1 ℓ) * bvS1 ℓ * bvL ℓ ≤ ℓ / bvL ℓ := div_bvT1_mul_bvS1_mul_bvL_le ℓ
    have h3 : bvSp1Max ℓ * bvL ℓ ≤ ℓ / bvL ℓ :=
      (Nat.mul_le_mul_right _ h1).trans h2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact_mod_cast h3
  -- Term 8: `bvM2Max ℓ * (bvKRel ℓ + 1 + bvKPtr2 ℓ) ≤ (ℓ / d^2 + bvM1Max ℓ) * (8 d) = o(ℓ)`.
  have hdiv_D : (fun ℓ ↦ ((ℓ / bvD ℓ : ℕ) : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ)) :=
    isLittleO_div_of_tendsto (fun ℓ ↦ (bvParams_bounds ℓ).2.2.2.2.1) tendsto_bvD_atTop
  have hM2_o : (fun ℓ ↦ ((bvM2Max ℓ * (bvKRel ℓ + 1 + bvKPtr2 ℓ) : ℕ) : ℝ)) =o[atTop]
      (fun ℓ ↦ (ℓ : ℝ)) := by
    refine IsBigO.trans_isLittleO ?_ (hdiv_D.add hM1_o)
    rw [Asymptotics.isBigO_iff]
    refine ⟨8, Filter.Eventually.of_forall fun ℓ ↦ ?_⟩
    have hP := bvParams_bounds ℓ
    have h1 : bvM2Max ℓ ≤ ℓ / bvS2 ℓ + bvM1Max ℓ := min_le_right _ _
    have h2 : bvKRel ℓ + 1 + bvKPtr2 ℓ ≤ 8 * bvD ℓ := by
      have hkr : bvKRel ℓ ≤ 4 * bvD ℓ := min_le_left _ _
      have hkp : bvKPtr2 ℓ ≤ 2 * bvD ℓ + 1 := min_le_left _ _
      have hd1 : 1 ≤ bvD ℓ := hP.2.2.2.2.1
      omega
    have h3 : (ℓ / bvS2 ℓ) * bvD ℓ ≤ ℓ / bvD ℓ := div_bvS2_mul_bvD_le ℓ
    have h4 : bvM1Max ℓ * (8 * bvD ℓ) ≤ 8 * (bvM1Max ℓ * (3 * bvL ℓ + 1)) := by
      have hDL : bvD ℓ ≤ bvL ℓ := hP.2.2.2.2.2.2.1
      have : bvD ℓ ≤ 3 * bvL ℓ + 1 := by omega
      calc bvM1Max ℓ * (8 * bvD ℓ) = 8 * (bvM1Max ℓ * bvD ℓ) := by ring
        _ ≤ 8 * (bvM1Max ℓ * (3 * bvL ℓ + 1)) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ this)
    have h5 : bvM2Max ℓ * (bvKRel ℓ + 1 + bvKPtr2 ℓ) ≤
        8 * (ℓ / bvD ℓ + bvM1Max ℓ * (3 * bvL ℓ + 1)) := by
      calc bvM2Max ℓ * (bvKRel ℓ + 1 + bvKPtr2 ℓ)
          ≤ (ℓ / bvS2 ℓ + bvM1Max ℓ) * (8 * bvD ℓ) := Nat.mul_le_mul h1 h2
        _ = 8 * ((ℓ / bvS2 ℓ) * bvD ℓ) + bvM1Max ℓ * (8 * bvD ℓ) := by ring
        _ ≤ 8 * (ℓ / bvD ℓ) + 8 * (bvM1Max ℓ * (3 * bvL ℓ + 1)) := by omega
        _ = 8 * (ℓ / bvD ℓ + bvM1Max ℓ * (3 * bvL ℓ + 1)) := by ring
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast h5
  -- Term 9: `bvSp2Max ℓ * bvKRel ℓ ≤ (ℓ / b) * d^2 * 4 d = 4 * (ℓ / b) * d^3 = o(ℓ)`.
  have hSp2_o : (fun ℓ ↦ ((bvSp2Max ℓ * bvKRel ℓ : ℕ) : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ)) := by
    have hdiv_d3 := isLittleO_div_mul (fun ℓ ↦ (bvParams_bounds ℓ).2.2.1) isLittleO_bvD_cube_bvB
    refine IsBigO.trans_isLittleO ?_ hdiv_d3
    rw [Asymptotics.isBigO_iff]
    refine ⟨4, Filter.Eventually.of_forall fun ℓ ↦ ?_⟩
    have h1 : bvSp2Max ℓ ≤ (ℓ / bvB ℓ) * bvS2 ℓ := min_le_right _ _
    have h2 : bvKRel ℓ ≤ 4 * bvD ℓ := min_le_left _ _
    have h3 : bvSp2Max ℓ * bvKRel ℓ ≤ 4 * ((ℓ / bvB ℓ) * bvD ℓ ^ 3) := by
      calc bvSp2Max ℓ * bvKRel ℓ
          ≤ (ℓ / bvB ℓ) * bvS2 ℓ * (4 * bvD ℓ) := Nat.mul_le_mul h1 h2
        _ = 4 * ((ℓ / bvB ℓ) * (bvS2 ℓ * bvD ℓ)) := by ring
        _ = 4 * ((ℓ / bvB ℓ) * bvD ℓ ^ 3) := by rw [bvS2_mul_bvD]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast h3
  -- Combine all terms via linearity of `=o`:
  have hpol : (fun ℓ ↦ (((bvM1Max ℓ * (3 * bvL ℓ + 1) + bvSp1Max ℓ * bvL ℓ +
      bvM2Max ℓ * (bvKRel ℓ + 1 + bvKPtr2 ℓ) + bvSp2Max ℓ * bvKRel ℓ : ℕ) : ℝ))) =o[atTop]
      (fun ℓ ↦ (ℓ : ℝ)) := by
    have hsum := ((hM1_o.add hSp1_o).add hM2_o).add hSp2_o
    refine hsum.congr' (Filter.Eventually.of_forall fun ℓ ↦ by push_cast; ring)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hall := (((((hB_o.add hSup_o).add hBlk_o).add hPop_o).add isLittleO_fourRussians).add
    (hpol.const_mul_left 2)).add (hw.const_mul_left 111)
  refine hall.congr' (Filter.Eventually.of_forall fun ℓ ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [bvAuxBits_eq_sum]
  push_cast
  ring

/-- The bit overhead `bvTotalBits ℓ (w ℓ) - ℓ` of the succinct bitvector `𝒱` is `o(ℓ)` whenever
`w(ℓ) = o(ℓ)`. -/
theorem bvTotalBits_sub_isLittleO {w : ℕ → ℕ}
    (hw : (fun ℓ ↦ (w ℓ : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ))) :
    (fun ℓ ↦ max (0 : ℝ) ((bvTotalBits ℓ (w ℓ) : ℝ) - (ℓ : ℝ))) =o[atTop] (fun ℓ ↦ (ℓ : ℝ)) := by
  refine IsBigO.trans_isLittleO ?_ (bvAuxBits_isLittleO hw)
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.Eventually.of_forall fun ℓ ↦ ?_⟩
  have hle : (bvTotalBits ℓ (w ℓ) : ℝ) ≤ (ℓ : ℝ) + (bvAuxBits ℓ (w ℓ) : ℝ) := by
    exact_mod_cast bvTotalBits_le ℓ (w ℓ)
  rw [Real.norm_of_nonneg (le_max_left _ _), Real.norm_of_nonneg (by positivity), one_mul]
  exact max_le (by positivity) (by linarith)

/-- Specialization to any logarithmic word-size schedule `w(ℓ) ≤ C * (⌊log₂ ℓ⌋ + 1) + C₀`
(Section 2, `main.tex:74`). -/
theorem bvTotalBits_logWord_isLittleO {w : ℕ → ℕ} {C C₀ : ℕ}
    (hw : ∀ ℓ, w ℓ ≤ C * bvL ℓ + C₀) :
    (fun ℓ ↦ (bvAuxBits ℓ (w ℓ) : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ)) := by
  apply bvAuxBits_isLittleO
  have hconst : (fun _ : ℕ ↦ (C₀ : ℝ)) =o[atTop] (fun ℓ ↦ (ℓ : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    rw [Filter.eventually_atTop]
    refine ⟨⌈(C₀ : ℝ) / c⌉₊ + 1, fun ℓ hℓ ↦ ?_⟩
    have h1 : (C₀ : ℝ) / c ≤ (ℓ : ℝ) := by
      have hceil := Nat.le_ceil ((C₀ : ℝ) / c)
      have hle : (⌈(C₀ : ℝ) / c⌉₊ : ℝ) ≤ (ℓ : ℝ) := by
        exact_mod_cast (show ⌈(C₀ : ℝ) / c⌉₊ ≤ ℓ by omega)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    rw [mul_div_cancel₀ _ hc.ne'] at h2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact h2
  have hsum := (isLittleO_bvL_id.const_mul_left (C : ℝ)).add hconst
  refine IsBigO.trans_isLittleO ?_ hsum
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.Eventually.of_forall fun ℓ ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  have hcast : (w ℓ : ℝ) ≤ (C : ℝ) * (bvL ℓ : ℝ) + (C₀ : ℝ) := by exact_mod_cast hw ℓ
  exact hcast

end Papers.arxiv_2310_19702
