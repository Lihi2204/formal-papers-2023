module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Schiefer, Justin Y. Chen, Piotr
   Indyk, Shyam Narayanan, Sandeep Silwal, Tal Wagner, "Learned Interpolation for Better
   Streaming Quantile Approximation with Worst-Case Guarantees", arXiv:2304.07652,
   https://arxiv.org/abs/2304.07652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2304_07652.KllAnalysis
public import Papers.arxiv_2304_07652.KllSketch
public import Papers.arxiv_2304_07652.LinearCompactor
public import Papers.arxiv_2304_07652.LinearCompactorAnalysis
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Compactor Sketch: Main Theorem (`thm:main`)

This module formalizes the complete Linear Compactor Sketch and proves Theorem 1 (`thm:main`,
`main.tex:244-246`, proof `main.tex:404-443`) of Schiefer, Chen, Indyk, Narayanan, Silwal, and
Wagner, *"Learned Interpolation for Better Streaming Quantile Approximation with Worst-Case
Guarantees"* (`arXiv:2304.07652`):

* Explicit parameter schedule (`sketchS`, `sketchK`, `sketchH`, `sketchH'`, `sketchH''`,
  `sketchCap`, `sketchTopHalfCap`) for any integer replacement depth `t ≥ 1`, accuracy `ε ∈ (0, 1]`,
  failure probability `δ ∈ (0, 1)`, and stream length `n`.
* Genuine one-pass streaming `Cslib.Streaming.Algorithm` (`linearCompactorAlg`) and randomized
  streaming distribution `linearCompactorRandomizedAlg : Cslib.Streaming.Randomized ...` combining
  the `O(1)`-space block reservoir sampler, the `(H - t - H'')`-level cascading KLL hierarchy, and
  the top dynamic linear compactor (`DynLinearCompactor`).
* Prefix invariance (`linearCompactorSketch_prefix_eq_kll`) establishing `S'_b(X) = S_b(X)` for
  all KLL levels `b < H - t` (`main.tex:264-265`).
* Theorem `thm:main` (`linear_compactor_sketch_main` and asymptotic corollary
  `linear_compactor_sketch_main_asymptotic`): single-item `ε`-approximation with failure
  probability at most `δ` and worst-case per-step space `O((1/ε) log² log(1/δ))`.

## Main definitions

* `Papers.arxiv_2304_07652.LinearCompactorSketchState`,
  `Papers.arxiv_2304_07652.linearCompactorAlg`,
  `Papers.arxiv_2304_07652.linearCompactorRandomizedAlg`: one-pass randomized streaming
  implementation of the Linear Compactor Sketch.

## Main results

* `Papers.arxiv_2304_07652.linearCompactorSketch_prefix_eq_kll`: KLL prefix invariance
  `S'_b(X) = S_b(X)` (`main.tex:264-265`).
* `Papers.arxiv_2304_07652.linear_compactor_sketch_main`: Theorem `thm:main` for all `ε ∈ (0, 1]`
  and `δ ∈ (0, 1)`.
* `Papers.arxiv_2304_07652.linear_compactor_sketch_main_asymptotic`: Theorem `thm:main` with the
  explicit `C_t * (1 / ε) * (Real.log (Real.log (1 / δ)))^2` space bound for `δ ≤ exp(-exp 1)`.
-/

public section

namespace Papers.arxiv_2304_07652

open scoped BigOperators

/-! ### Elementary `exp` / `log` / `natClog2` Bounds -/

/-- Ceiling base-2 logarithm on `ℕ`: smallest `e` with `m ≤ 2 ^ e`. -/
@[expose] def natClog2 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m + 2 => natClog2 ((m + 3) / 2) + 1
termination_by m => m
decreasing_by omega

private theorem le_two_pow_natClog2 : ∀ m : ℕ, m ≤ 2 ^ natClog2 m
  | 0 => by simp [natClog2]
  | 1 => by simp [natClog2]
  | m + 2 => by
    rw [natClog2, pow_succ]
    have ih := le_two_pow_natClog2 ((m + 3) / 2)
    omega

private theorem two_pow_natClog2_sub_one_lt : ∀ m : ℕ, 1 ≤ natClog2 m →
    2 ^ (natClog2 m - 1) < m
  | 0, h => by simp [natClog2] at h
  | 1, h => by simp [natClog2] at h
  | m + 2, _ => by
    rw [natClog2, Nat.add_sub_cancel]
    by_cases h1 : (m + 3) / 2 ≤ 1
    · have h0 : natClog2 ((m + 3) / 2) = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with hz | ho
        · simp [hz, natClog2]
        · simp [ho, natClog2]
      rw [h0]; omega
    · have hpos : 1 ≤ natClog2 ((m + 3) / 2) := by
        cases hc : (m + 3) / 2 with
        | zero => omega
        | succ a =>
          cases a with
          | zero => omega
          | succ b => simp [natClog2]
      have ih := two_pow_natClog2_sub_one_lt ((m + 3) / 2) hpos
      have hpow : 2 ^ natClog2 ((m + 3) / 2) = 2 ^ (natClog2 ((m + 3) / 2) - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      rw [hpow]
      omega

private theorem exp_one_lt_four : Real.exp 1 < 4 := by
  have h1 : (2 : ℝ) / 3 ≤ (Real.exp ((1 : ℝ) / 3))⁻¹ := by
    rw [← Real.exp_neg, ← neg_div]; linarith [Real.add_one_le_exp (-(1 : ℝ) / 3)]
  have hpos : 0 < Real.exp ((1 : ℝ) / 3) := Real.exp_pos _
  have h2 : Real.exp ((1 : ℝ) / 3) ≤ 3 / 2 := by
    have := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at this; linarith
  have h3 : Real.exp 1 = Real.exp ((1 : ℝ) / 3) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  have hcube := pow_le_pow_left₀ hpos.le h2 3
  linarith [show ((3 : ℝ) / 2) ^ 3 < 4 by norm_num]

private theorem half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have h1 : (3 : ℝ) / 4 ≤ (Real.exp ((1 : ℝ) / 4))⁻¹ := by
    rw [← Real.exp_neg, ← neg_div]; linarith [Real.add_one_le_exp (-(1 : ℝ) / 4)]
  have hpos : 0 < Real.exp ((1 : ℝ) / 4) := Real.exp_pos _
  have h2 : Real.exp ((1 : ℝ) / 4) ≤ 4 / 3 := by
    have := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at this; linarith
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have heq : Real.exp ((1 : ℝ) / 2) = Real.exp ((1 : ℝ) / 4) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [heq]
  have hsq := pow_le_pow_left₀ hpos.le h2 2
  linarith [show ((4 : ℝ) / 3) ^ 2 < 2 by norm_num]

private theorem log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
  linarith

private theorem log_four_lt_two : Real.log 4 < 2 := by
  have h4 : (4 : ℝ) = 2 * 2 := by norm_num
  rw [h4, Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_two_lt_one]

/-! ### Explicit Parameter Schedule for the Linear Compactor Sketch -/

/-- Number of fixed-size top KLL levels `s = max t ⌈log₂ ⌈log(4 / δ)⌉⌉`. -/
@[expose] noncomputable def sketchS (t : ℕ) (δ : ℝ) : ℕ :=
  max t (natClog2 (Nat.ceil (Real.log (4 / δ))))

/-- Base capacity parameter `k` (`4 ∣ k`, `k = Θ((1/ε) log log(1/δ))` for fixed `t`). -/
@[expose] noncomputable def sketchK (t : ℕ) (ε δ : ℝ) : ℕ :=
  4 * Nat.ceil ((4 * (sketchS t δ : ℝ) + 48 * (2 : ℝ) ^ t + 16) / ε)

/-- Total conceptual height `H = max t ⌈log₂ ⌈n / k⌉⌉`. -/
@[expose] noncomputable def sketchH (t : ℕ) (ε δ : ℝ) (n : ℕ) : ℕ :=
  let k := sketchK t ε δ
  max t (natClog2 ((n + k - 1) / k))

/-- Transition height `H' = H - s` below which capacities decay geometrically with `c = 2/3`. -/
@[expose] noncomputable def sketchH' (t : ℕ) (ε δ : ℝ) (n : ℕ) : ℕ :=
  sketchH t ε δ n - sketchS t δ

/-- Largest height `j ≤ m` with `k * (2/3)^(H' - (j - 1)) ≤ 2` (or `0` if none). -/
@[expose] noncomputable def findSamplerHeight (k H' : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    if (k : ℝ) * ((2 : ℝ) / 3) ^ (H' - j) ≤ 2 then j + 1
    else findSamplerHeight k H' j

/-- Sampler height `H'' ≤ H'`: the lowest `H''` capacity-2 levels implemented in `O(1)` space. -/
@[expose] noncomputable def sketchH'' (t : ℕ) (ε δ : ℝ) (n : ℕ) : ℕ :=
  findSamplerHeight (sketchK t ε δ) (sketchH' t ε δ n) (sketchH' t ε δ n)

/-- Number of explicit non-sampling KLL levels `L = (H - t) - H''`. -/
@[expose] noncomputable def sketchNumKllLevels (t : ℕ) (ε δ : ℝ) (n : ℕ) : ℕ :=
  (sketchH t ε δ n - t) - sketchH'' t ε δ n

/-- Capacity schedule `cap : Fin L → ℕ` for the explicit KLL levels (`H'' ≤ h < H - t`). -/
@[expose] noncomputable def sketchCap (t : ℕ) (ε δ : ℝ) (n : ℕ) :
    Fin (sketchNumKllLevels t ε δ n) → ℕ :=
  let k := sketchK t ε δ
  let H' := sketchH' t ε δ n
  let H'' := sketchH'' t ε δ n
  fun l =>
    if l.val < H' - H'' then
      2 * Nat.ceil (((k : ℝ) / 2) * ((2 : ℝ) / 3) ^ (H' - (H'' + l.val)))
    else k

/-- Half-capacity `m = t * k / 2` of the top linear compactor (`2 * m = t * k`). -/
@[expose] noncomputable def sketchTopHalfCap (t : ℕ) (ε δ : ℝ) : ℕ :=
  t * (sketchK t ε δ / 2)

private theorem findSamplerHeight_le (k H' : ℕ) : ∀ m : ℕ, findSamplerHeight k H' m ≤ m
  | 0 => le_rfl
  | j + 1 => by
    unfold findSamplerHeight
    split_ifs
    · exact le_rfl
    · exact (findSamplerHeight_le k H' j).trans (Nat.le_succ j)

private theorem findSamplerHeight_spec (k H' : ℕ) :
    ∀ m : ℕ, m ≤ H' →
      (0 < findSamplerHeight k H' m →
        (k : ℝ) * ((2 : ℝ) / 3) ^ (H' - (findSamplerHeight k H' m - 1)) ≤ 2) ∧
      (∀ h : ℕ, findSamplerHeight k H' m ≤ h → h < m →
        2 < (k : ℝ) * ((2 : ℝ) / 3) ^ (H' - h))
  | 0, _ => ⟨fun h => absurd h (Nat.lt_irrefl 0), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | j + 1, hm => by
    unfold findSamplerHeight
    split_ifs with hle
    · refine ⟨fun _ => by simpa using hle, fun h h1 h2 => by omega⟩
    · push Not at hle
      obtain ⟨ih1, ih2⟩ := findSamplerHeight_spec k H' j (by omega)
      refine ⟨ih1, fun h h1 h2 => ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 h2) with hlt | rfl
      · exact ih2 h h1 hlt
      · exact hle

private theorem sketchS_ge_t (t : ℕ) (δ : ℝ) : t ≤ sketchS t δ := le_max_left _ _

private theorem log_four_div_le_two_pow_sketchS (t : ℕ) (δ : ℝ) :
    Real.log (4 / δ) ≤ (2 : ℝ) ^ sketchS t δ := by
  have h1 : Real.log (4 / δ) ≤ (Nat.ceil (Real.log (4 / δ)) : ℝ) := Nat.le_ceil _
  have h2 : Nat.ceil (Real.log (4 / δ)) ≤ 2 ^ natClog2 (Nat.ceil (Real.log (4 / δ))) :=
    le_two_pow_natClog2 _
  have h3 : 2 ^ natClog2 (Nat.ceil (Real.log (4 / δ))) ≤ 2 ^ sketchS t δ :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have h23 : (Nat.ceil (Real.log (4 / δ)) : ℝ) ≤ (2 : ℝ) ^ sketchS t δ := by
    exact_mod_cast h2.trans h3
  exact h1.trans h23

private theorem sketchS_le_linear (t : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (sketchS t δ : ℝ) ≤ ((t + 4 : ℕ) : ℝ) * max 1 (Real.log (Real.log (4 / δ))) := by
  let Lδ : ℝ := max 1 (Real.log (Real.log (4 / δ)))
  have hL1 : 1 ≤ Lδ := le_max_left _ _
  have h4δ : 4 < 4 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hexp : Real.exp 1 < 4 / δ := exp_one_lt_four.trans h4δ
  have hlog_gt1 : 1 < Real.log (4 / δ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]; exact hexp
  let u := natClog2 (Nat.ceil (Real.log (4 / δ)))
  have hu_le : (u : ℝ) ≤ 4 * Lδ := by
    by_cases hu0 : u = 0
    · rw [hu0]; simp only [Nat.cast_zero]; linarith
    · have hu1 : 1 ≤ u := Nat.pos_of_ne_zero hu0
      have hpow_lt : 2 ^ (u - 1) < Nat.ceil (Real.log (4 / δ)) :=
        two_pow_natClog2_sub_one_lt _ hu1
      have hceil_lt : (Nat.ceil (Real.log (4 / δ)) : ℝ) < Real.log (4 / δ) + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      have hpow_lt_r : (2 : ℝ) ^ (u - 1) < 2 * Real.log (4 / δ) := by
        have h1 : ((2 ^ (u - 1) : ℕ) : ℝ) < (Nat.ceil (Real.log (4 / δ)) : ℝ) := by
          exact_mod_cast hpow_lt
        push_cast at h1
        linarith
      have hlog_lt := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (u - 1)) hpow_lt_r
      rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at hlog_lt
      have hlog2 := half_lt_log_two
      have hdiv : ((u - 1 : ℕ) : ℝ) < 1 + Real.log (Real.log (4 / δ)) / Real.log 2 := by
        have hmul : ((u - 1 : ℕ) : ℝ) * Real.log 2 <
            Real.log 2 + Real.log (Real.log (4 / δ)) := hlog_lt
        have hpos2 : 0 < Real.log 2 := by linarith
        rw [← lt_div_iff₀ hpos2] at hmul
        calc
          ((u - 1 : ℕ) : ℝ) < (Real.log 2 + Real.log (Real.log (4 / δ))) / Real.log 2 := hmul
          _ = 1 + Real.log (Real.log (4 / δ)) / Real.log 2 := by
                rw [add_div, div_self hpos2.ne']
      have hlog_ll_nn : 0 ≤ Real.log (Real.log (4 / δ)) :=
        Real.log_nonneg hlog_gt1.le
      have hfrac : Real.log (Real.log (4 / δ)) / Real.log 2 ≤ 2 * Lδ := by
        have h1 : Real.log (Real.log (4 / δ)) / Real.log 2 ≤
            Real.log (Real.log (4 / δ)) / ((1 : ℝ) / 2) :=
          div_le_div_of_nonneg_left hlog_ll_nn (by norm_num) hlog2.le
        have h2 : Real.log (Real.log (4 / δ)) ≤ Lδ := le_max_right _ _
        linarith
      have hu_eq : (u : ℝ) = ((u - 1 : ℕ) : ℝ) + 1 := by
        have : u = u - 1 + 1 := (Nat.sub_add_cancel hu1).symm
        conv_lhs => rw [this]
        push_cast; rfl
      linarith
  have hmax : (sketchS t δ : ℝ) = max (t : ℝ) (u : ℝ) := by
    unfold sketchS; push_cast; rfl
  rw [hmax]
  refine max_le ?_ ?_
  · have : (t : ℝ) ≤ ((t + 4 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  · have : (4 : ℝ) ≤ ((t + 4 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith

private theorem sketchK_props (t : ℕ) {ε : ℝ} (δ : ℝ) (hε : 0 < ε) :
    4 ∣ sketchK t ε δ ∧ 4 ≤ sketchK t ε δ ∧
    4 * (sketchS t δ : ℝ) / ε ≤ (sketchK t ε δ : ℝ) ∧
    48 * (2 : ℝ) ^ t / ε ≤ (sketchK t ε δ : ℝ) ∧
    64 / ε ≤ (sketchK t ε δ : ℝ) := by
  unfold sketchK
  set q : ℝ := (4 * (sketchS t δ : ℝ) + 48 * (2 : ℝ) ^ t + 16) / ε
  have hq_pos : 0 < q := by positivity
  have hceil_pos : 1 ≤ Nat.ceil q := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hq_pos).ne'
  have hq_le : q ≤ (Nat.ceil q : ℝ) := Nat.le_ceil q
  have h2t_nn : (0 : ℝ) ≤ (2 : ℝ) ^ t := by positivity
  have hs_nn : (0 : ℝ) ≤ (sketchS t δ : ℝ) := Nat.cast_nonneg _
  refine ⟨⟨_, rfl⟩, by omega, ?_, ?_, ?_⟩
  · push_cast
    have h1 : 4 * (sketchS t δ : ℝ) / ε ≤ q :=
      div_le_div_of_nonneg_right (by linarith) hε.le
    have h2 : (Nat.ceil q : ℝ) ≥ q := hq_le
    linarith [show (0 : ℝ) ≤ 4 * (sketchS t δ : ℝ) / ε by positivity]
  · push_cast
    have h1 : 48 * (2 : ℝ) ^ t / ε ≤ q :=
      div_le_div_of_nonneg_right (by linarith) hε.le
    have h2 : (Nat.ceil q : ℝ) ≥ q := hq_le
    linarith [show (0 : ℝ) ≤ 48 * (2 : ℝ) ^ t / ε by positivity]
  · push_cast
    have h1 : 16 / ε ≤ q := div_le_div_of_nonneg_right (by linarith) hε.le
    have h2 : (Nat.ceil q : ℝ) ≥ q := hq_le
    have h64 : 64 / ε = 4 * (16 / ε) := by ring
    linarith

private theorem sketchH_bounds (t : ℕ) (ht : 1 ≤ t) {ε : ℝ} (δ : ℝ) (hε : 0 < ε) (n : ℕ) :
    t ≤ sketchH t ε δ n ∧
    n ≤ sketchK t ε δ * 2 ^ sketchH t ε δ n ∧
    (t < sketchH t ε δ n → sketchK t ε δ * 2 ^ (sketchH t ε δ n - 1) < n) := by
  have hk4 := (sketchK_props t δ hε).2.1
  set k := sketchK t ε δ
  have hkpos : 0 < k := by omega
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · have hq : (n + k - 1) / k ≤ 2 ^ natClog2 ((n + k - 1) / k) := le_two_pow_natClog2 _
    have hpow : 2 ^ natClog2 ((n + k - 1) / k) ≤ 2 ^ sketchH t ε δ n :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    have hmul : k * ((n + k - 1) / k) ≤ k * 2 ^ sketchH t ε δ n :=
      Nat.mul_le_mul_left k (hq.trans hpow)
    have hdiv : n ≤ k * ((n + k - 1) / k) := by
      have hdm := Nat.div_add_mod (n + k - 1) k
      have hmod : (n + k - 1) % k < k := Nat.mod_lt _ hkpos
      omega
    exact hdiv.trans hmul
  · intro hgt
    have heq : sketchH t ε δ n = natClog2 ((n + k - 1) / k) := by
      unfold sketchH at hgt ⊢
      change max t (natClog2 ((n + k - 1) / k)) = natClog2 ((n + k - 1) / k)
      change t < max t (natClog2 ((n + k - 1) / k)) at hgt
      exact max_eq_right (by omega)
    have hge1 : 1 ≤ natClog2 ((n + k - 1) / k) := by omega
    have hlt := two_pow_natClog2_sub_one_lt ((n + k - 1) / k) hge1
    rw [← heq] at hlt
    have hsucc : 2 ^ (sketchH t ε δ n - 1) + 1 ≤ (n + k - 1) / k := hlt
    have hmul := Nat.mul_le_mul_left k hsucc
    have hdiv : k * ((n + k - 1) / k) ≤ n + k - 1 := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    have h1 : k * (2 ^ (sketchH t ε δ n - 1) + 1) ≤ n + k - 1 := hmul.trans hdiv
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega

private theorem sketchCap_invariants (t : ℕ) {ε : ℝ} (δ : ℝ) (hε : 0 < ε) (n : ℕ) :
    let k := sketchK t ε δ
    let H' := sketchH' t ε δ n
    let H'' := sketchH'' t ε δ n
    let cap := sketchCap t ε δ n
    H'' ≤ H' ∧
    (∀ l, 2 ≤ cap l ∧ 2 ∣ cap l) ∧
    (∀ l, l.val < H' - H'' → (k : ℝ) * ((2 : ℝ) / 3) ^ (H' - (H'' + l.val)) ≤ (cap l : ℝ)) ∧
    (∀ l, H' - H'' ≤ l.val → (k : ℝ) ≤ (cap l : ℝ)) ∧
    ∑ l, cap l ≤ (sketchS t δ + 4) * k := by
  dsimp only
  have ⟨hk_dvd, hk4, _, _, _⟩ := sketchK_props t δ hε
  set k := sketchK t ε δ
  set s := sketchS t δ
  set H := sketchH t ε δ n
  set H' := sketchH' t ε δ n
  set H'' := sketchH'' t ε δ n
  set L := sketchNumKllLevels t ε δ n
  set cap := sketchCap t ε δ n
  have hH''_le : H'' ≤ H' := findSamplerHeight_le k H' H'
  have hspec := findSamplerHeight_spec k H' H' le_rfl
  have hcap_ge_geom : ∀ l : Fin L, l.val < H' - H'' →
      (k : ℝ) * ((2 : ℝ) / 3) ^ (H' - (H'' + l.val)) ≤ (cap l : ℝ) := by
    intro l hl
    have heq : cap l = 2 * Nat.ceil (((k : ℝ) / 2) * ((2 : ℝ) / 3) ^ (H' - (H'' + l.val))) := by
      simp [cap, sketchCap, hl, k, H', H'']
    rw [heq]
    push_cast
    have hceil := Nat.le_ceil (((k : ℝ) / 2) * ((2 : ℝ) / 3) ^ (H' - (H'' + l.val)))
    linarith
  have hcap_props : ∀ l : Fin L, 2 ≤ cap l ∧ 2 ∣ cap l := by
    intro l
    by_cases hl : l.val < H' - H''
    · have heq : cap l = 2 * Nat.ceil (((k : ℝ) / 2) * ((2 : ℝ) / 3) ^ (H' - (H'' + l.val))) := by
        simp [cap, sketchCap, hl, k, H', H'']
      have hgt2 : 2 < (k : ℝ) * ((2 : ℝ) / 3) ^ (H' - (H'' + l.val)) :=
        hspec.2 (H'' + l.val) (Nat.le_add_right _ _) (by omega)
      have hge : (2 : ℝ) < (cap l : ℝ) := lt_of_lt_of_le hgt2 (hcap_ge_geom l hl)
      have hge2 : 2 ≤ cap l := by
        have : (2 : ℝ) ≤ (cap l : ℝ) := hge.le
        exact_mod_cast this
      exact ⟨hge2, by rw [heq]; exact ⟨_, rfl⟩⟩
    · have heq : cap l = k := by simp [cap, sketchCap, hl, k, H', H'']
      rw [heq]
      obtain ⟨r, hr⟩ := hk_dvd
      exact ⟨by omega, ⟨2 * r, by omega⟩⟩
  have hcap_top : ∀ l : Fin L, H' - H'' ≤ l.val → (k : ℝ) ≤ (cap l : ℝ) := by
    intro l hl
    have hnot : ¬ l.val < H' - H'' := not_lt.2 hl
    have heq : cap l = k := by simp [cap, sketchCap, hnot, k, H', H'']
    rw [heq]
  -- Space sum bound: `∑ l, cap l ≤ 4 * k + s * k = (s + 4) * k`.
  have hsum_le : ∑ l : Fin L, cap l ≤ (s + 4) * k := by
    have hsum_r : ((∑ l : Fin L, cap l : ℕ) : ℝ) ≤ ((s + 4) * k : ℕ) := by
      have hsplit : ∑ l : Fin L, (cap l : ℝ) =
          (∑ l : Fin L, if l.val < H' - H'' then (cap l : ℝ) else 0) +
          (∑ l : Fin L, if H' - H'' ≤ l.val then (cap l : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l.val < H' - H''
        · have hnot : ¬ H' - H'' ≤ l.val := not_le.2 hl
          simp [hl, hnot]
        · have hge : H' - H'' ≤ l.val := not_lt.1 hl
          simp [hl, hge]
      rw [Nat.cast_sum, hsplit]
      -- Part 1: geometric levels `< H' - H''` sum to `≤ 4 * k`.
      have hgeom : (∑ l : Fin L, if l.val < H' - H'' then (cap l : ℝ) else 0) ≤ 4 * (k : ℝ) := by
        have hpt : ∀ l : Fin L,
            (if l.val < H' - H'' then (cap l : ℝ) else 0) ≤
            (2 * (k : ℝ)) *
              (if l.val < H' - H'' then ((2 : ℝ) / 3) ^ (H' - (H'' + l.val)) else 0) := by
          intro l
          split_ifs with hl
          · have heq : cap l =
                2 * Nat.ceil (((k : ℝ) / 2) * ((2 : ℝ) / 3) ^ (H' - (H'' + l.val))) := by
              simp [cap, sketchCap, hl, k, H', H'']
            rw [heq]; push_cast
            set x : ℝ := ((k : ℝ) / 2) * ((2 : ℝ) / 3) ^ (H' - (H'' + l.val))
            have hx1 : 1 < x := by
              have hgt2 : 2 < (k : ℝ) * ((2 : ℝ) / 3) ^ (H' - (H'' + l.val)) :=
                hspec.2 (H'' + l.val) (Nat.le_add_right _ _) (by omega)
              dsimp only [x]; linarith
            have hceil_lt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
            have : (Nat.ceil x : ℝ) ≤ 2 * x := by linarith
            dsimp only [x] at this ⊢
            linarith
          · simp
        have hsum1 : (∑ l : Fin L, if l.val < H' - H'' then (cap l : ℝ) else 0) ≤
            (2 * (k : ℝ)) *
              (∑ l : Fin L, if l.val < H' - H'' then
                ((2 : ℝ) / 3) ^ (H' - (H'' + l.val)) else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun l _ => hpt l
        -- Sum `∑_{l < H' - H''} (2/3)^(H' - (H'' + l)) ≤ ∑_{j=0}^{H'-H''-1} (2/3)^(j+1) ≤ 2`.
        have hgeom_sum :
            (∑ l : Fin L, if l.val < H' - H'' then ((2 : ℝ) / 3) ^ (H' - (H'' + l.val)) else 0) ≤
              2 := by
          have hL_ge : H' - H'' ≤ L := by
            have hts : t ≤ s := sketchS_ge_t t δ
            dsimp only [L, sketchNumKllLevels, H', sketchH', H'', s, H]
            omega
          have hbij : (∑ l : Fin L,
              if l.val < H' - H'' then ((2 : ℝ) / 3) ^ (H' - (H'' + l.val)) else 0) =
              ∑ j ∈ Finset.range (H' - H''), ((2 : ℝ) / 3) ^ (j + 1) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun l _ => H' - H'' - 1 - l.val) ?_ ?_ ?_ ?_
            · intro l hl
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
              exact Finset.mem_range.2 (by omega)
            · intro a ha b hb heq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              exact Fin.ext (by omega)
            · intro j hj
              have hjlt : j < H' - H'' := Finset.mem_range.1 hj
              refine ⟨⟨H' - H'' - 1 - j, by omega⟩, by simp; omega, by dsimp; omega⟩
            · intro l hl
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
              congr 1; omega
          rw [hbij]
          have hpull : ∑ j ∈ Finset.range (H' - H''), ((2 : ℝ) / 3) ^ (j + 1) =
              ((2 : ℝ) / 3) * ∑ j ∈ Finset.range (H' - H''), ((2 : ℝ) / 3) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
          rw [hpull, geom_sum_eq (by norm_num : ((2 : ℝ) / 3) ≠ 1)]
          have hpow_nn : (0 : ℝ) ≤ ((2 : ℝ) / 3) ^ (H' - H'') := by positivity
          have heq : ((2 : ℝ) / 3) * ((((2 : ℝ) / 3) ^ (H' - H'') - 1) / ((2 : ℝ) / 3 - 1)) =
              2 * (1 - ((2 : ℝ) / 3) ^ (H' - H'')) := by ring
          linarith only [hpow_nn, heq]
        calc
          (∑ l : Fin L, if l.val < H' - H'' then (cap l : ℝ) else 0)
              ≤ (2 * (k : ℝ)) *
                  (∑ l : Fin L, if l.val < H' - H'' then
                    ((2 : ℝ) / 3) ^ (H' - (H'' + l.val)) else 0) := hsum1
          _ ≤ (2 * (k : ℝ)) * 2 := mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
          _ = 4 * (k : ℝ) := by ring
      -- Part 2: top fixed levels `H' - H'' ≤ l < L` have count `≤ s` and capacity `k`.
      have htop : (∑ l : Fin L, if H' - H'' ≤ l.val then (cap l : ℝ) else 0) ≤
          (s : ℝ) * (k : ℝ) := by
        have hconst : ∀ l : Fin L,
            (if H' - H'' ≤ l.val then (cap l : ℝ) else 0) =
            if H' - H'' ≤ l.val then (k : ℝ) else 0 := by
          intro l
          split_ifs with hl
          · have hnot : ¬ l.val < H' - H'' := not_lt.2 hl
            simp [cap, sketchCap, hnot, k, H', H'']
          · rfl
        simp_rw [hconst, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter fun l : Fin L => H' - H'' ≤ l.val).card ≤ s := by
          have hbij : (Finset.univ.filter fun l : Fin L => H' - H'' ≤ l.val).card =
              L - (H' - H'') := by
            have h1 : (Finset.univ.filter fun l : Fin L => H' - H'' ≤ l.val).card =
                ((Finset.range L).filter fun j => H' - H'' ≤ j).card := by
              refine Finset.card_bij (fun l _ => l.val) (fun l hl => ?_)
                (fun a _ b _ h => Fin.ext h) (fun j hj => ?_)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hl ⊢
                exact ⟨l.isLt, hl⟩
              · simp only [Finset.mem_filter, Finset.mem_range] at hj
                exact ⟨⟨j, hj.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj.2⟩, rfl⟩
            rw [h1]
            have h2 : (Finset.range L).filter (fun j => H' - H'' ≤ j) =
                Finset.Ico (H' - H'') L := by ext j; simp [and_comm]
            rw [h2, Nat.card_Ico]
          rw [hbij]
          dsimp only [L, sketchNumKllLevels, H', sketchH', H'', s, H]
          omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
      push_cast
      linarith
    exact_mod_cast hsum_r
  exact ⟨hH''_le, hcap_props, hcap_ge_geom, hcap_top, hsum_le⟩

/-! ### Genuine One-Pass Streaming Linear Compactor Sketch (`Cslib.Streaming.Randomized`) -/

/-- One-pass streaming state of the Linear Compactor Sketch (`main.tex:255-269, 440-442`):
`O(1)` reservoir sampler counter + active sample (`≤ 2` words), `L` cascading KLL compactors
(`≤ ∑ cap l` words), and one top dynamic linear compactor (`≤ 2 * t * k` words). -/
structure LinearCompactorSketchState (H'' L m : ℕ) where
  /-- Number of stream elements processed so far (1 word). -/
  seen : ℕ
  /-- Active sample for the current block of size `2^{H''}` (`≤ 1` word). -/
  reservoir : Option ℝ
  /-- `L`-level KLL compactor hierarchy (heights `H'', ..., H'' + L - 1`). -/
  kll : Kll.KllState L
  /-- Top dynamic linear compactor of capacity `2 * m` (`= t * k`) at weight `2^{H'' + L}`. -/
  top : DynLinearCompactor m

namespace LinearCompactorSketchState

/-- Total machine words stored in the streaming state (`main.tex:440-442`). -/
@[expose] def wordCount {H'' L m : ℕ} (st : LinearCompactorSketchState H'' L m) : ℕ :=
  (if st.reservoir.isSome then 1 else 0) + 1 + Kll.kllWordCount st.kll + st.top.wordCount

end LinearCompactorSketchState

/-- Deterministic one-pass streaming algorithm for fixed randomness `(ω, h)` of the
Linear Compactor Sketch: processes one `ℝ` item at a time (`Cslib.Streaming.Algorithm`). -/
@[expose] noncomputable def linearCompactorAlg (t : ℕ) (ε δ : ℝ) (n : ℕ)
    (hm2 : 2 ≤ sketchTopHalfCap t ε δ)
    (ωh : Kll.FullKllOutcome n (sketchH'' t ε δ n) (sketchCap t ε δ n)) :
    Cslib.Streaming.Algorithm
      (LinearCompactorSketchState (sketchH'' t ε δ n) (sketchNumKllLevels t ε δ n)
        (sketchTopHalfCap t ε δ))
      ℝ (ℝ → ℝ) :=
  let H'' := sketchH'' t ε δ n
  let L := sketchNumKllLevels t ε δ n
  let cap := sketchCap t ε δ n
  let m := sketchTopHalfCap t ε δ
  let B := 2 ^ H''
  let w₀ : ℝ := (2 : ℝ) ^ (H'' + L)
  let hw₀ : 0 ≤ w₀ := by positivity
  let coins := Kll.decodeCoins cap (n / B) ωh.2
  { init := ⟨0, none, Kll.kllInit L, DynLinearCompactor.empty m⟩
    update := fun st x =>
      let idx := st.seen
      let blk := idx / B
      let off := idx % B
      if hblk : blk < Kll.samplerNumBlocks n H'' then
        let target := (ωh.1 ⟨blk, hblk⟩).val
        let res' : Option ℝ := if off = target then some x else st.reservoir
        if off + 1 = B then
          let picked := res'.getD x
          let kllRes := Kll.kllStreamStep cap coins st.kll picked
          let top' := DynLinearCompactor.pushList hm2 w₀ hw₀ st.top kllRes.2
          ⟨idx + 1, none, kllRes.1, top'⟩
        else
          ⟨idx + 1, res', st.kll, st.top⟩
      else
        ⟨idx + 1, st.reservoir, st.kll, st.top⟩
    output := fun st q => by
      classical
      exact
        (if st.seen % B = 0 then (0 : ℝ)
         else match st.reservoir with
           | none => 0
           | some r => if r ≤ q then ((st.seen % B : ℕ) : ℝ) else 0) +
        (∑ l : Fin L, (Kll.trueRank (st.kll l).buf q : ℝ) * (2 : ℝ) ^ (H'' + l.val)) +
        st.top.query w₀ q }

/-- Randomized one-pass streaming Linear Compactor Sketch (`Cslib.Streaming.Randomized`). -/
@[expose] noncomputable def linearCompactorRandomizedAlg (t : ℕ) (ht : 1 ≤ t) (ε δ : ℝ)
    (n : ℕ) (hε : 0 < ε) :
    Cslib.Streaming.Randomized
      (LinearCompactorSketchState (sketchH'' t ε δ n) (sketchNumKllLevels t ε δ n)
        (sketchTopHalfCap t ε δ))
      ℝ (ℝ → ℝ) :=
  have hm2 : 2 ≤ sketchTopHalfCap t ε δ := by
    have hk4 := (sketchK_props t δ hε).2.1
    unfold sketchTopHalfCap
    have : 2 ≤ sketchK t ε δ / 2 := by omega
    calc
      2 = 1 * 2 := by ring
      _ ≤ t * (sketchK t ε δ / 2) := Nat.mul_le_mul ht this
  (Kll.fullKllPMF n (sketchH'' t ε δ n) (sketchCap t ε δ n)).map
    (linearCompactorAlg t ε δ n hm2)

/-- Helper: `DynLinearCompactor.listStepRank` equals `Kll.trueRank * w₀`. -/
private theorem listStepRank_eq_trueRank_mul (xs : List ℝ) (w₀ q : ℝ) :
    DynLinearCompactor.listStepRank xs w₀ q = (Kll.trueRank xs q : ℝ) * w₀ := by
  induction xs with
  | nil => simp [DynLinearCompactor.listStepRank_nil, Kll.trueRank_nil]
  | cons x rest ih =>
    rw [DynLinearCompactor.listStepRank_cons, DynLinearCompactor.listStepRank_singleton, ih,
      Kll.trueRank_cons, Nat.cast_add]
    by_cases h : x ≤ q
    · simp only [h, ↓reduceIte, Nat.cast_one]; ring
    · simp only [h, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add]

private theorem linearCompactorAlg_update_eq (t : ℕ) (ε δ : ℝ) (n : ℕ)
    (hm2 : 2 ≤ sketchTopHalfCap t ε δ)
    (ωh : Kll.FullKllOutcome n (sketchH'' t ε δ n) (sketchCap t ε δ n))
    (st : LinearCompactorSketchState (sketchH'' t ε δ n) (sketchNumKllLevels t ε δ n)
      (sketchTopHalfCap t ε δ))
    (x : ℝ) (j : ℕ) (hseen : st.seen = j)
    (hblk : j / 2 ^ sketchH'' t ε δ n < Kll.samplerNumBlocks n (sketchH'' t ε δ n)) :
    (linearCompactorAlg t ε δ n hm2 ωh).update st x =
      let H'' := sketchH'' t ε δ n
      let L := sketchNumKllLevels t ε δ n
      let cap := sketchCap t ε δ n
      let B := 2 ^ H''
      let w₀ : ℝ := (2 : ℝ) ^ (H'' + L)
      let hw₀ : 0 ≤ w₀ := by positivity
      let coins := Kll.decodeCoins cap (n / B) ωh.2
      let target := (ωh.1 ⟨j / B, hblk⟩).val
      let res' : Option ℝ := if j % B = target then some x else st.reservoir
      if j % B + 1 = B then
        let picked := res'.getD x
        let kllRes := Kll.kllStreamStep cap coins st.kll picked
        let top' := DynLinearCompactor.pushList hm2 w₀ hw₀ st.top kllRes.2
        ⟨j + 1, none, kllRes.1, top'⟩
      else
        ⟨j + 1, res', st.kll, st.top⟩ := by
  cases st with | mk s res kll top =>
  dsimp only at hseen
  subst hseen
  simp only [linearCompactorAlg, hblk, ↓reduceDIte]

/-- Exact one-pass streaming state invariant for `linearCompactorAlg` on EVERY prefix `X.take j`
(`0 ≤ j ≤ X.length`): connects the online 1-item-at-a-time streaming state directly to
`samplerOutput`, `kllStreamRun`, and `DynLinearCompactor.pushList`, and bounds `wordCount` at
every step of the stream. -/
private theorem linearCompactorAlg_state_take (t : ℕ) {ε δ : ℝ} (hε : 0 < ε)
    (X : List ℝ) (hnd : X.Nodup) (hm2 : 2 ≤ sketchTopHalfCap t ε δ)
    (ωh : Kll.FullKllOutcome X.length (sketchH'' t ε δ X.length) (sketchCap t ε δ X.length)) :
    let H'' := sketchH'' t ε δ X.length
    let L := sketchNumKllLevels t ε δ X.length
    let cap := sketchCap t ε δ X.length
    let m := sketchTopHalfCap t ε δ
    let B := 2 ^ H''
    let w₀ : ℝ := (2 : ℝ) ^ (H'' + L)
    let hw₀ : 0 ≤ w₀ := by positivity
    let coins := Kll.decodeCoins cap (X.length / B) ωh.2
    let alg := linearCompactorAlg t ε δ X.length hm2 ωh
    ∀ j : ℕ, ∀ hj_le : j ≤ X.length,
      let st := alg.state (X.take j)
      let emitted := (Kll.samplerOutput X H'' ωh.1).take (j / B)
      let kllRes := Kll.kllStreamRun cap coins (Kll.kllInit L) emitted
      st.seen = j ∧
      st.kll = kllRes.1 ∧
      st.top = DynLinearCompactor.pushList hm2 w₀ hw₀ (DynLinearCompactor.empty m) kllRes.2 ∧
      (∀ hj : j % B ≠ 0,
        let blk : Fin (Kll.samplerNumBlocks X.length H'') :=
          ⟨j / B, Kll.div_lt_samplerNumBlocks hj_le (Or.inr hj)⟩
        ((ωh.1 blk).val < j % B → st.reservoir = some (Kll.samplerPick X H'' ωh.1 blk))) ∧
      st.wordCount ≤ 2 + (sketchS t δ + 2 * t + 4) * sketchK t ε δ := by
  dsimp only
  let H'' := sketchH'' t ε δ X.length
  let L := sketchNumKllLevels t ε δ X.length
  let cap := sketchCap t ε δ X.length
  let m := sketchTopHalfCap t ε δ
  let B := 2 ^ H''
  let w₀ : ℝ := (2 : ℝ) ^ (H'' + L)
  have hw₀_pos : 0 < w₀ := by positivity
  have hw₀ : 0 ≤ w₀ := hw₀_pos.le
  let coins := Kll.decodeCoins cap (X.length / B) ωh.2
  let alg := linearCompactorAlg t ε δ X.length hm2 ωh
  have hBpos : 0 < B := by positivity
  have ⟨_, hcap_props, _, _, hcap_sum⟩ := sketchCap_invariants t δ hε X.length
  have hm_even : 2 ∣ m := by
    obtain ⟨r, hr⟩ := (sketchK_props t δ hε).1
    refine ⟨t * r, ?_⟩
    dsimp only [m, sketchTopHalfCap]
    rw [hr]
    have : 4 * r / 2 = 2 * r := by omega
    rw [this]; ring
  have hstate : ∀ j : ℕ, ∀ hj_le : j ≤ X.length,
      let st := alg.state (X.take j)
      let emitted := (Kll.samplerOutput X H'' ωh.1).take (j / B)
      let kllRes := Kll.kllStreamRun cap coins (Kll.kllInit L) emitted
      st.seen = j ∧
      st.kll = kllRes.1 ∧
      st.top = DynLinearCompactor.pushList hm2 w₀ hw₀ (DynLinearCompactor.empty m) kllRes.2 ∧
      (∀ hj : j % B ≠ 0,
        let blk : Fin (Kll.samplerNumBlocks X.length H'') :=
          ⟨j / B, Kll.div_lt_samplerNumBlocks hj_le (Or.inr hj)⟩
        ((ωh.1 blk).val < j % B → st.reservoir = some (Kll.samplerPick X H'' ωh.1 blk))) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [List.take_zero, Nat.zero_div, Nat.zero_mod, ne_eq, not_true_eq_false,
        IsEmpty.forall_iff, and_true]
      refine ⟨rfl, rfl, ?_⟩
      change DynLinearCompactor.empty m =
        DynLinearCompactor.pushList hm2 w₀ hw₀ (DynLinearCompactor.empty m) []
      rw [DynLinearCompactor.pushList_nil]
    | succ j ih =>
      intro hj1
      have hjlt : j < X.length := by omega
      obtain ⟨hseen, hkll, htop, hres⟩ := ih (by omega)
      have htake_succ : X.take (j + 1) = X.take j ++ [X[j]] := List.take_succ_eq_append_getElem hjlt
      have hst_step : alg.state (X.take (j + 1)) = alg.update (alg.state (X.take j)) X[j] := by
        rw [htake_succ, Cslib.Streaming.Algorithm.state_append]
        rfl
      have hblk_lt : j / B < Kll.samplerNumBlocks X.length H'' :=
        Kll.div_lt_samplerNumBlocks (by omega) (Or.inl hjlt)
      let blk : Fin (Kll.samplerNumBlocks X.length H'') := ⟨j / B, hblk_lt⟩
      have hpick_idx : j / B * B + (ωh.1 blk).val < X.length := by
        have hsz : (ωh.1 blk).val < if j / B < X.length / B then B else X.length % B :=
          (ωh.1 blk).isLt
        have hdm := Nat.div_add_mod X.length B
        split_ifs at hsz with hdiv
        · have hmul : B * (j / B + 1) ≤ B * (X.length / B) := Nat.mul_le_mul_left B hdiv
          rw [Nat.mul_add, Nat.mul_one] at hmul
          have hcomm : j / B * B = B * (j / B) := Nat.mul_comm _ _
          omega
        · have hdiv_le : j / B ≤ X.length / B := Nat.div_le_div_right (by omega)
          have heq : j / B = X.length / B := by omega
          have hmul_eq : B * (j / B) = B * (X.length / B) := congrArg (B * ·) heq
          have hcomm : j / B * B = B * (j / B) := Nat.mul_comm _ _
          omega
      have hpick_eq : Kll.samplerPick X H'' ωh.1 blk = X[j / B * B + (ωh.1 blk).val]'hpick_idx := by
        have hlen : (ωh.1 blk).val <
            ((X.drop (j / B * B)).take (Kll.samplerBlockSize X.length H'' blk)).length := by
          change (ωh.1 blk).val < (Kll.samplerBlock X H'' blk).length
          rw [Kll.samplerBlock_length]; exact (ωh.1 blk).isLt
        change ((X.drop (j / B * B)).take (Kll.samplerBlockSize X.length H'' blk))[(ωh.1 blk).val]'
          hlen = _
        rw [List.getElem_take, List.getElem_drop]
      have hupd := hst_step.trans
        (linearCompactorAlg_update_eq t ε δ X.length hm2 ωh (alg.state (X.take j)) X[j] j
          hseen hblk_lt)
      by_cases hfull : j % B + 1 = B
      · have hupd' : alg.state (X.take (j + 1)) =
            let res' : Option ℝ :=
              if j % B = (ωh.1 blk).val then some X[j] else (alg.state (X.take j)).reservoir
            let picked := res'.getD X[j]
            let kllRes := Kll.kllStreamStep cap coins (alg.state (X.take j)).kll picked
            let top' := DynLinearCompactor.pushList hm2 w₀ hw₀ (alg.state (X.take j)).top kllRes.2
            ⟨j + 1, none, kllRes.1, top'⟩ := by
          have hfull' : j % 2 ^ sketchH'' t ε δ X.length + 1 = 2 ^ sketchH'' t ε δ X.length := hfull
          simpa only [hfull', ↓reduceIte] using hupd
        have hjeq : j + 1 = (j / B + 1) * B := by
          have := Nat.div_add_mod j B
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (j / B) B]; omega
        have hdiv_succ : (j + 1) / B = j / B + 1 := by rw [hjeq, Nat.mul_div_cancel _ hBpos]
        have hmod_succ : (j + 1) % B = 0 := by rw [hjeq, Nat.mul_mod_left]
        have hblk_div : j / B < X.length / B := by
          have := Nat.div_le_div_right (c := B) (show (j / B + 1) * B ≤ X.length by omega)
          rw [Nat.mul_div_cancel _ hBpos] at this; omega
        have hsz_blk : Kll.samplerBlockSize X.length H'' blk = B :=
          Kll.samplerBlockSize_full hblk_div
        have htar_lt : (ωh.1 blk).val < B := lt_of_lt_of_eq (ωh.1 blk).isLt hsz_blk
        have hpicked : (if j % B = (ωh.1 blk).val then some X[j]
            else (alg.state (X.take j)).reservoir).getD X[j] =
            Kll.samplerPick X H'' ωh.1 blk := by
          by_cases hhit : j % B = (ωh.1 blk).val
          · simp only [hhit, ↓reduceIte, Option.getD_some, hpick_eq]
            congr 1
            have hdm := Nat.div_add_mod j B
            have hcomm : j / B * B = B * (j / B) := Nat.mul_comm _ _
            omega
          · simp only [hhit, ↓reduceIte]
            have hlt_mod : (ωh.1 blk).val < j % B := by omega
            have hne0 : j % B ≠ 0 := by omega
            rw [hres hne0 hlt_mod, Option.getD_some]
        have hemit_succ : (Kll.samplerOutput X H'' ωh.1).take ((j + 1) / B) =
            (Kll.samplerOutput X H'' ωh.1).take (j / B) ++ [Kll.samplerPick X H'' ωh.1 blk] := by
          rw [hdiv_succ]
          have hlt_out : j / B < (Kll.samplerOutput X H'' ωh.1).length := by
            rw [Kll.samplerOutput_length]; exact hblk_div
          rw [List.take_succ_eq_append_getElem hlt_out, Kll.samplerOutput_getElem]
        have hkll_app : Kll.kllStreamRun cap coins (Kll.kllInit L)
            ((Kll.samplerOutput X H'' ωh.1).take (j / B) ++ [Kll.samplerPick X H'' ωh.1 blk]) =
            let r1 := Kll.kllStreamRun cap coins (Kll.kllInit L)
              ((Kll.samplerOutput X H'' ωh.1).take (j / B))
            let r2 := Kll.kllStreamStep cap coins r1.1 (Kll.samplerPick X H'' ωh.1 blk)
            (r2.1, r1.2 ++ r2.2) := by
          rw [Kll.kllStreamRun_eq_cascade, Kll.kllStreamRun_eq_cascade,
            Kll.kllCascade_append cap coins L 0 (by omega)]
          rfl
        rw [hupd']
        refine ⟨rfl, ?_, ?_, fun hj => absurd hmod_succ hj⟩
        · dsimp only; rw [hemit_succ, hkll_app, hkll, hpicked]
        · dsimp only
          rw [hemit_succ, hkll_app, htop, hkll, hpicked, DynLinearCompactor.pushList_append]
      · have hupd' : alg.state (X.take (j + 1)) =
            ⟨j + 1,
              if j % B = (ωh.1 blk).val then some X[j] else (alg.state (X.take j)).reservoir,
              (alg.state (X.take j)).kll, (alg.state (X.take j)).top⟩ := by
          have hfull' : ¬ j % 2 ^ sketchH'' t ε δ X.length + 1 = 2 ^ sketchH'' t ε δ X.length :=
            hfull
          simpa only [hfull', ↓reduceIte] using hupd
        have hlt_mod : j % B + 1 < B := by have := Nat.mod_lt j hBpos; omega
        have hjeq : j + 1 = B * (j / B) + (j % B + 1) := by have := Nat.div_add_mod j B; omega
        have hdiv_same : (j + 1) / B = j / B := by
          rw [hjeq, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hlt_mod, add_zero]
        have hmod_succ : (j + 1) % B = j % B + 1 := by
          rw [hjeq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_mod]
        rw [hupd']
        refine ⟨rfl, by rw [hdiv_same, hkll], by rw [hdiv_same, htop], fun hne_next hlt_tar => ?_⟩
        have hblk_eq : (⟨(j + 1) / B, Kll.div_lt_samplerNumBlocks hj1 (Or.inr hne_next)⟩ :
            Fin (Kll.samplerNumBlocks X.length H'')) = blk :=
          Fin.ext hdiv_same
        rw [hblk_eq] at hlt_tar ⊢
        rw [hmod_succ] at hlt_tar
        dsimp only
        by_cases hhit : j % B = (ωh.1 blk).val
        · simp only [hhit, ↓reduceIte, hpick_eq]
          congr 2
          have hdm := Nat.div_add_mod j B
          have hcomm : j / B * B = B * (j / B) := Nat.mul_comm _ _
          omega
        · simp only [hhit, ↓reduceIte]
          have hlt_prev : (ωh.1 blk).val < j % B := by omega
          have hne0 : j % B ≠ 0 := by omega
          exact hres hne0 hlt_prev
  intro j hj
  obtain ⟨hseen, hkll, htop, hres⟩ := hstate j hj
  refine ⟨hseen, hkll, htop, hres, ?_⟩
  let emitted := (Kll.samplerOutput X H'' ωh.1).take (j / B)
  have hemit_nd : emitted.Nodup := (Kll.samplerOutput_nodup hnd H'' ωh.1).take
  have hsum := Kll.kllStreamRun_summary cap hcap_props coins emitted H''
  have hkll_wc : Kll.kllWordCount (alg.state (X.take j)).kll ≤
      (sketchS t δ + 4) * sketchK t ε δ := by
    rw [hkll]
    exact hsum.2.1.trans hcap_sum
  have hov_nd : (Kll.kllStreamRun cap coins (Kll.kllInit L) emitted).2.Nodup :=
    hsum.2.2.2.1 hemit_nd
  have htop_wc : (alg.state (X.take j)).top.wordCount ≤ 4 * m := by
    rw [htop]
    exact DynLinearCompactor.wordCount_le_of_inv
      (DynLinearCompactor.pushList_inv hm_even hm2 hw₀_pos _ hov_nd)
  have h4m : 4 * m = 2 * t * sketchK t ε δ := by
    obtain ⟨r, hr⟩ := (sketchK_props t δ hε).1
    dsimp only [m, sketchTopHalfCap]
    rw [hr]
    have : 4 * r / 2 = 2 * r := by omega
    rw [this]; ring
  change (if (alg.state (X.take j)).reservoir.isSome then 1 else 0) + 1 +
      Kll.kllWordCount (alg.state (X.take j)).kll + (alg.state (X.take j)).top.wordCount ≤ _
  have hres_le : (if (alg.state (X.take j)).reservoir.isSome then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  have htot_eq : 2 + (sketchS t δ + 2 * t + 4) * sketchK t ε δ =
      2 + (sketchS t δ + 4) * sketchK t ε δ + 2 * t * sketchK t ε δ := by ring
  omega

/-- **KLL prefix invariance** (`main.tex:264-265`, `S'_b(X) = S_b(X)` for `b < H - t`):
the bottom `L = (H - t) - H''` explicit KLL compactors of the Linear Compactor Sketch match
pointwise the corresponding `L` compactors of a full `(H - H'')`-level non-GK KLL sketch on
identical capacities and coin flips. -/
theorem linearCompactorSketch_prefix_eq_kll (t : ℕ) (ε δ : ℝ) (X : List ℝ)
    (capFull : Fin (sketchH t ε δ X.length - sketchH'' t ε δ X.length) → ℕ)
    (hcap_eq : ∀ l : Fin (sketchNumKllLevels t ε δ X.length),
      capFull ⟨l.val, lt_of_lt_of_le l.isLt (by unfold sketchNumKllLevels; omega)⟩ =
        sketchCap t ε δ X.length l)
    (coins₁ : Fin (sketchNumKllLevels t ε δ X.length) → ℕ → Bool)
    (coins₂ : Fin (sketchH t ε δ X.length - sketchH'' t ε δ X.length) → ℕ → Bool)
    (hcoins_eq : ∀ l : Fin (sketchNumKllLevels t ε δ X.length),
      coins₂ ⟨l.val, lt_of_lt_of_le l.isLt (by unfold sketchNumKllLevels; omega)⟩ = coins₁ l)
    (ω : Kll.SamplerOutcome X.length (sketchH'' t ε δ X.length)) :
    let xs := Kll.samplerOutput X (sketchH'' t ε δ X.length) ω
    ∀ l : Fin (sketchNumKllLevels t ε δ X.length),
      (Kll.kllStreamRun capFull coins₂
        (Kll.kllInit (sketchH t ε δ X.length - sketchH'' t ε δ X.length)) xs).1
          ⟨l.val, lt_of_lt_of_le l.isLt (by unfold sketchNumKllLevels; omega)⟩ =
        (Kll.kllStreamRun (sketchCap t ε δ X.length) coins₁
          (Kll.kllInit (sketchNumKllLevels t ε δ X.length)) xs).1 l := by
  have hle : sketchNumKllLevels t ε δ X.length ≤
      sketchH t ε δ X.length - sketchH'' t ε δ X.length := by
    unfold sketchNumKllLevels; omega
  exact (Kll.kllStreamRun_prefix_eq hle (sketchCap t ε δ X.length) capFull hcap_eq
    coins₁ coins₂ hcoins_eq _).1

/-! ### Main Theorem (`thm:main`, `main.tex:244-246, 404-443`) -/

/-- Explicit leading constant `C_t` in the `O((1/ε) log² log(1/δ))` space bound for fixed `t`. -/
@[expose] def mainSpaceConst (t : ℕ) : ℝ :=
  (3 * (t : ℝ) + 10) * (16 * (t : ℝ) + 192 * (2 : ℝ) ^ t + 132)

/-- **Theorem 1 (`thm:main`, `main.tex:244-246`) — Worst-Case Accuracy and Space of the Linear
Compactor Sketch**:
For any integer replacement depth `t ≥ 1`, accuracy `ε ∈ (0, 1]`, failure probability `δ ∈ (0, 1)`,
duplicate-free input stream `X : List ℝ`, and query `q : ℝ`, the randomized one-pass streaming
algorithm `linearCompactorRandomizedAlg t ht ε δ X.length hε`:
1. Computes a single-item `ε`-approximation to `Kll.realRank X q` with failure probability at most
   `δ` (via `Cslib.Streaming.Randomized.errorProb`).
2. Uses at most `mainSpaceConst t * (1 / ε) * (max 1 (Real.log (Real.log (4 / δ))))^2` words at
   EVERY prefix `X.take j` (`j ≤ X.length`) of the stream, for EVERY algorithm in its support. -/
theorem linear_compactor_sketch_main (t : ℕ) (ht : 1 ≤ t) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (X : List ℝ) (hnd : X.Nodup) (q : ℝ) :
    let μ := linearCompactorRandomizedAlg t ht ε δ X.length hε0
    μ.errorProb (fun s f => |f q - Kll.realRank s q| ≤ ε * (s.length : ℝ)) X ≤ δ ∧
    ∀ A ∈ μ.support, ∀ j ≤ X.length,
      ((A.state (X.take j)).wordCount : ℝ) ≤
        mainSpaceConst t * (1 / ε) * (max 1 (Real.log (Real.log (4 / δ)))) ^ 2 := by
  dsimp only
  let n := X.length
  let s := sketchS t δ
  let k := sketchK t ε δ
  let H := sketchH t ε δ n
  let H' := sketchH' t ε δ n
  let H'' := sketchH'' t ε δ n
  let L := sketchNumKllLevels t ε δ n
  let cap := sketchCap t ε δ n
  let m := sketchTopHalfCap t ε δ
  have ⟨hk_dvd, hk4, hk_s, hk_t, hk_64⟩ := sketchK_props t δ hε0
  have ⟨hH_ge_t, hn_le_k2H, hH_lower⟩ := sketchH_bounds t ht δ hε0 n
  have ⟨hH''_le_H', hcap_props, hcap_geom, hcap_top, hcap_sum⟩ :=
    sketchCap_invariants t δ hε0 n
  have hm2 : 2 ≤ m := by
    dsimp only [m, sketchTopHalfCap]
    have : 2 ≤ k / 2 := by omega
    calc
      2 = 1 * 2 := by ring
      _ ≤ t * (k / 2) := Nat.mul_le_mul ht this
  have hm_even : 2 ∣ m := by
    obtain ⟨r, hr⟩ := hk_dvd
    refine ⟨t * r, ?_⟩
    dsimp only [m, sketchTopHalfCap]
    rw [hr]
    have : 4 * r / 2 = 2 * r := by omega
    rw [this]; ring
  have h2m_eq : 2 * m = t * k := by
    obtain ⟨r, hr⟩ := hk_dvd
    dsimp only [m, k, sketchTopHalfCap]
    rw [hr]
    have : 4 * r / 2 = 2 * r := by omega
    rw [this]; ring
  have hts : t ≤ s := sketchS_ge_t t δ
  have hH'_le : H' ≤ H - t := by dsimp only [H', sketchH']; omega
  have hH''_le_Ht : H'' ≤ H - t := hH''_le_H'.trans hH'_le
  have hHL_eq : H'' + L = H - t := by dsimp only [L, sketchNumKllLevels]; omega
  -- Part 2: worst-case per-step space bound `O((1/ε) log² log(1/δ))` for every `A ∈ μ.support`.
  have hspace : ∀ A ∈ (linearCompactorRandomizedAlg t ht ε δ n hε0).support, ∀ j ≤ n,
      ((A.state (X.take j)).wordCount : ℝ) ≤
        mainSpaceConst t * (1 / ε) * (max 1 (Real.log (Real.log (4 / δ)))) ^ 2 := by
    intro A hA j hj
    unfold linearCompactorRandomizedAlg at hA
    obtain ⟨ωh, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hA
    have hwc_nat := (linearCompactorAlg_state_take t hε0 X hnd hm2 ωh j hj).2.2.2.2
    have hwc_r : (((linearCompactorAlg t ε δ n hm2 ωh).state (X.take j)).wordCount : ℝ) ≤
        2 + ((s : ℝ) + 2 * (t : ℝ) + 4) * (k : ℝ) := by
      have : (((linearCompactorAlg t ε δ n hm2 ωh).state (X.take j)).wordCount : ℝ) ≤
          ((2 + (s + 2 * t + 4) * k : ℕ) : ℝ) := by exact_mod_cast hwc_nat
      push_cast at this
      exact this
    let Lδ : ℝ := max 1 (Real.log (Real.log (4 / δ)))
    have hL1 : 1 ≤ Lδ := le_max_left _ _
    have hs_le : (s : ℝ) ≤ ((t + 4 : ℕ) : ℝ) * Lδ := sketchS_le_linear t hδ0 hδ1
    have h1ε : 1 ≤ 1 / ε := (one_le_div hε0).2 hε1
    have hk_le : (k : ℝ) ≤ (16 * (t : ℝ) + 192 * (2 : ℝ) ^ t + 132) * (1 / ε) * Lδ := by
      have hceil_lt : (Nat.ceil ((4 * (s : ℝ) + 48 * (2 : ℝ) ^ t + 16) / ε) : ℝ) ≤
          (4 * (s : ℝ) + 48 * (2 : ℝ) ^ t + 16) / ε + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hk_def : (k : ℝ) = 4 * (Nat.ceil ((4 * (s : ℝ) + 48 * (2 : ℝ) ^ t + 16) / ε) : ℝ) := by
        dsimp only [k, sketchK]; push_cast; rfl
      rw [hk_def]
      have h2t1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast Nat.one_le_two_pow
      have h1 : 4 * (s : ℝ) + 48 * (2 : ℝ) ^ t + 16 ≤
          (4 * (t : ℝ) + 48 * (2 : ℝ) ^ t + 32) * Lδ := by
        push_cast at hs_le
        nlinarith only [hs_le, hL1, h2t1]
      have hdiv : (4 * (s : ℝ) + 48 * (2 : ℝ) ^ t + 16) / ε ≤
          (4 * (t : ℝ) + 48 * (2 : ℝ) ^ t + 32) * (1 / ε) * Lδ := by
        rw [div_eq_mul_inv]
        calc
          (4 * (s : ℝ) + 48 * (2 : ℝ) ^ t + 16) * ε⁻¹
              ≤ (4 * (t : ℝ) + 48 * (2 : ℝ) ^ t + 32) * Lδ * ε⁻¹ :=
                mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hε0.le)
          _ = (4 * (t : ℝ) + 48 * (2 : ℝ) ^ t + 32) * (1 / ε) * Lδ := by ring
      have h1le : (1 : ℝ) ≤ (1 / ε) * Lδ := by nlinarith only [h1ε, hL1]
      linarith only [hceil_lt, hdiv, h1le]
    have hfac1 : (s : ℝ) + 2 * (t : ℝ) + 4 ≤ (3 * (t : ℝ) + 8) * Lδ := by
      push_cast at hs_le; nlinarith only [hs_le, hL1, Nat.cast_nonneg (α := ℝ) t]
    have h2le : (2 : ℝ) ≤ 2 * ((16 * (t : ℝ) + 192 * (2 : ℝ) ^ t + 132) * (1 / ε) * Lδ) * Lδ := by
      have h2t1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast Nat.one_le_two_pow
      have h1 : (1 : ℝ) ≤ 16 * (t : ℝ) + 192 * (2 : ℝ) ^ t + 132 := by
        linarith only [h2t1, Nat.cast_nonneg (α := ℝ) t]
      have h2 : (1 : ℝ) ≤ (16 * (t : ℝ) + 192 * (2 : ℝ) ^ t + 132) * (1 / ε) := by
        nlinarith only [h1, h1ε]
      have hbig : (1 : ℝ) ≤ (16 * (t : ℝ) + 192 * (2 : ℝ) ^ t + 132) * (1 / ε) * Lδ := by
        nlinarith only [h2, hL1]
      nlinarith only [hbig, hL1]
    have hprod : ((s : ℝ) + 2 * (t : ℝ) + 4) * (k : ℝ) ≤
        ((3 * (t : ℝ) + 8) * Lδ) *
          ((16 * (t : ℝ) + 192 * (2 : ℝ) ^ t + 132) * (1 / ε) * Lδ) :=
      mul_le_mul hfac1 hk_le (Nat.cast_nonneg _) (by positivity)
    unfold mainSpaceConst
    have hident : (3 * (t : ℝ) + 10) * (16 * (t : ℝ) + 192 * (2 : ℝ) ^ t + 132) * (1 / ε) *
        Lδ ^ 2 = 2 * ((16 * (t : ℝ) + 192 * (2 : ℝ) ^ t + 132) * (1 / ε) * Lδ) * Lδ +
        ((3 * (t : ℝ) + 8) * Lδ) *
          ((16 * (t : ℝ) + 192 * (2 : ℝ) ^ t + 132) * (1 / ε) * Lδ) := by ring
    linarith only [hwc_r, h2le, hprod, hident]
  refine ⟨?_, hspace⟩
  -- Part 1: accuracy bound `errorProb ≤ δ`.
  unfold Cslib.Streaming.Randomized.errorProb linearCompactorRandomizedAlg
  rw [PMF.toOuterMeasure_map_apply]
  have herr_decomp : ∀ ωh : Kll.FullKllOutcome n H'' cap,
      |(linearCompactorAlg t ε δ n hm2 ωh).run X q - Kll.realRank X q| ≤
        |Kll.totalPrefixErr cap H'' X (H' - H'') ωh.1 ωh.2 q| +
        (ε / 2) * (n : ℝ) := by
    intro ωh
    have hst := linearCompactorAlg_state_take t hε0 X hnd hm2 ωh n le_rfl
    rw [List.take_length] at hst
    have htake_out : (Kll.samplerOutput X H'' ωh.1).take (n / 2 ^ H'') =
        Kll.samplerOutput X H'' ωh.1 :=
      List.take_of_length_le (by rw [Kll.samplerOutput_length])
    rw [htake_out] at hst
    obtain ⟨hseen, hkll, htop, hres, _⟩ := hst
    have htail_eq :
        (if ((linearCompactorAlg t ε δ n hm2 ωh).state X).seen % 2 ^ H'' = 0 then (0 : ℝ)
         else match ((linearCompactorAlg t ε δ n hm2 ωh).state X).reservoir with
           | none => 0
           | some r => if r ≤ q then
               ((((linearCompactorAlg t ε δ n hm2 ωh).state X).seen % 2 ^ H'' : ℕ) : ℝ)
             else 0) =
        Kll.samplerTailRank X H'' ωh.1 q := by
      rw [hseen]
      by_cases hmod : n % 2 ^ H'' = 0
      · simp only [hmod, ↓reduceIte]
        rw [Kll.samplerTailRank_of_mod_zero X H'' ωh.1 q hmod]
      · simp only [hmod, ↓reduceIte]
        rw [Kll.samplerTailRank_of_mod_ne_zero X H'' ωh.1 q hmod]
        let blkLast : Fin (Kll.samplerNumBlocks n H'') :=
          ⟨n / 2 ^ H'', by rw [Kll.samplerNumBlocks_eq_of_mod_ne_zero hmod]; omega⟩
        have hblk_sz : Kll.samplerBlockSize n H'' blkLast = n % 2 ^ H'' :=
          Kll.samplerBlockSize_tail le_rfl
        have hlt_tar : (ωh.1 blkLast).val < n % 2 ^ H'' :=
          lt_of_lt_of_eq (ωh.1 blkLast).isLt hblk_sz
        rw [hres hmod hlt_tar]
    let coins := Kll.decodeCoins cap (n / 2 ^ H'') ωh.2
    let kllRes := Kll.kllStreamRun cap coins (Kll.kllInit L) (Kll.samplerOutput X H'' ωh.1)
    let w₀ : ℝ := (2 : ℝ) ^ (H'' + L)
    have hout_eq : (linearCompactorAlg t ε δ n hm2 ωh).run X q =
        Kll.samplerTailRank X H'' ωh.1 q +
        (∑ l : Fin L, (Kll.trueRank (kllRes.1 l).buf q : ℝ) * (2 : ℝ) ^ (H'' + l.val)) +
        (DynLinearCompactor.pushList hm2 w₀ (by positivity)
          (DynLinearCompactor.empty m) kllRes.2).query w₀ q := by
      change (if _ then _ else _) + _ + _ = _
      rw [htail_eq, hkll, htop]
    have hsum := Kll.kllStreamRun_summary cap hcap_props coins (Kll.samplerOutput X H'' ωh.1) H''
    have htele := hsum.2.2.2.2 q
    have hsplit_kll := Kll.sum_singleLevelErr_eq_prefix_add_top cap H''
      (Kll.samplerOutput X H'' ωh.1) (H' - H'') coins q
    have hdiff_eq : (linearCompactorAlg t ε δ n hm2 ωh).run X q - Kll.realRank X q =
        Kll.totalPrefixErr cap H'' X (H' - H'') ωh.1 ωh.2 q +
        (∑ l : Fin L, if H' - H'' ≤ l.val then
          (2 : ℝ) ^ (H'' + l.val) *
            Kll.singleLevelErr (cap l) (coins l) ⟨[], 0⟩
              (Kll.levelStream cap coins (Kll.samplerOutput X H'' ωh.1) l.val) q
        else 0) +
        ((DynLinearCompactor.pushList hm2 w₀ (by positivity)
          (DynLinearCompactor.empty m) kllRes.2).query w₀ q -
          DynLinearCompactor.listStepRank kllRes.2 w₀ q) := by
      rw [hout_eq, listStepRank_eq_trueRank_mul, Kll.totalPrefixErr_eq_add,
        Kll.samplerRank_eq_output_add_tail]
      dsimp only [w₀]
      linarith only [htele, hsplit_kll]
    -- Bound Part B (top `L - (H' - H'') ≤ s` fixed-capacity KLL levels): `≤ (ε / 4) * n`.
    have hN_le : ((Kll.samplerOutput X H'' ωh.1).length : ℝ) * (2 : ℝ) ^ H'' ≤ (n : ℝ) := by
      rw [Kll.samplerOutput_length]
      exact_mod_cast Nat.div_mul_le_self n (2 ^ H'')
    have htop_kll_le :
        |∑ l : Fin L, if H' - H'' ≤ l.val then
          (2 : ℝ) ^ (H'' + l.val) *
            Kll.singleLevelErr (cap l) (coins l) ⟨[], 0⟩
              (Kll.levelStream cap coins (Kll.samplerOutput X H'' ωh.1) l.val) q
        else 0| ≤ (ε / 4) * (n : ℝ) := by
      have hkpos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have h1 := Kll.kll_top_levels_det_le cap hcap_props H'' (H' - H'')
        (Kll.samplerOutput X H'' ωh.1) coins q hkpos_r hN_le hcap_top
      have hsub_le : L - (H' - H'') ≤ s := by
        dsimp only [L, sketchNumKllLevels, H', sketchH', H'', s]; omega
      have hdiv_le : (s : ℝ) / (k : ℝ) ≤ ε / 4 := by
        rw [div_le_iff₀ hkpos_r]
        have hmul := (div_le_iff₀ hε0).1 hk_s
        linarith only [hmul]
      calc
        _ ≤ ((L - (H' - H'') : ℕ) : ℝ) * ((n : ℝ) / (k : ℝ)) := h1
        _ ≤ (s : ℝ) * ((n : ℝ) / (k : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hsub_le) (by positivity)
        _ = ((s : ℝ) / (k : ℝ)) * (n : ℝ) := by ring
        _ ≤ (ε / 4) * (n : ℝ) := mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg _)
    -- Bound Part C (top dynamic linear compactor): `≤ (ε / 4) * n`.
    have hov_nd : kllRes.2.Nodup :=
      hsum.2.2.2.1 (Kll.samplerOutput_nodup hnd H'' ωh.1)
    have hov_wt : (kllRes.2.length : ℝ) * w₀ ≤ (n : ℝ) := by
      have hlen_eq :
          kllRes.2.length = Kll.detLevelLen cap (Kll.samplerOutput X H'' ωh.1).length L := by
        rw [hsum.2.2.1, Kll.levelStream_length cap hcap_props]
      have hdet := Kll.detLevelLen_mul_pow_le_of_le cap hcap_props
        (Kll.samplerOutput X H'' ωh.1).length L le_rfl
      have hr : (kllRes.2.length : ℝ) * (2 : ℝ) ^ L ≤
          ((Kll.samplerOutput X H'' ωh.1).length : ℝ) := by
        rw [hlen_eq]; exact_mod_cast hdet
      calc
        (kllRes.2.length : ℝ) * w₀ = ((kllRes.2.length : ℝ) * (2 : ℝ) ^ L) * (2 : ℝ) ^ H'' := by
          dsimp only [w₀]; rw [pow_add]; ring
        _ ≤ ((Kll.samplerOutput X H'' ωh.1).length : ℝ) * (2 : ℝ) ^ H'' :=
          mul_le_mul_of_nonneg_right hr (by positivity)
        _ ≤ (n : ℝ) := hN_le
    have hlc_le :
        |(DynLinearCompactor.pushList hm2 w₀ (by positivity)
          (DynLinearCompactor.empty m) kllRes.2).query w₀ q -
          DynLinearCompactor.listStepRank kllRes.2 w₀ q| ≤ (ε / 4) * (n : ℝ) := by
      have h1 := (DynLinearCompactor.cumulative_error_le hm_even hm2
        (by positivity : 0 < w₀) kllRes.2 hov_nd hov_wt).2 q
      refine h1.trans ?_
      have hn_le_r : (n : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ H := by exact_mod_cast hn_le_k2H
      have h2H : (2 : ℝ) ^ H = (2 : ℝ) ^ t * w₀ := by
        dsimp only [w₀]; rw [hHL_eq, ← pow_add, Nat.add_sub_of_le hH_ge_t]
      have h2m_r : (((2 * m : ℕ) : ℝ)) = (t : ℝ) * (k : ℝ) := by exact_mod_cast h2m_eq
      have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hkpos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hw_pos : 0 < w₀ := by positivity
      have hden_pos : 0 < ((t : ℝ) * (k : ℝ)) ^ 2 * w₀ := by positivity
      rw [h2m_r, div_le_iff₀ hden_pos]
      have hk_t' : 48 * (2 : ℝ) ^ t ≤ ε * (k : ℝ) := by linarith only [(div_le_iff₀ hε0).1 hk_t]
      have ht_sq : (1 : ℝ) ≤ (t : ℝ) ^ 2 := one_le_pow₀ ht_ge1
      calc
        12 * (n : ℝ) ^ 2 = 12 * (n : ℝ) * (n : ℝ) := by ring
        _ ≤ 12 * (n : ℝ) * ((k : ℝ) * (2 : ℝ) ^ H) :=
              mul_le_mul_of_nonneg_left hn_le_r (by positivity)
        _ = (12 * (2 : ℝ) ^ t) * (n : ℝ) * (k : ℝ) * w₀ := by rw [h2H]; ring
        _ ≤ ((ε / 4) * (k : ℝ)) * (n : ℝ) * (k : ℝ) * w₀ := by
              have : 12 * (2 : ℝ) ^ t ≤ (ε / 4) * (k : ℝ) := by linarith only [hk_t']
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)) hkpos_r.le) hw_pos.le
        _ = (ε / 4) * (n : ℝ) * (1 * ((k : ℝ) ^ 2 * w₀)) := by ring
        _ ≤ (ε / 4) * (n : ℝ) * ((t : ℝ) ^ 2 * ((k : ℝ) ^ 2 * w₀)) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right ht_sq (by positivity)) (by positivity)
        _ = (ε / 4) * (n : ℝ) * (((t : ℝ) * (k : ℝ)) ^ 2 * w₀) := by ring
    rw [hdiff_eq]
    have htri1 := abs_add_le
      (Kll.totalPrefixErr cap H'' X (H' - H'') ωh.1 ωh.2 q +
        (∑ l : Fin L, if H' - H'' ≤ l.val then
          (2 : ℝ) ^ (H'' + l.val) *
            Kll.singleLevelErr (cap l) (coins l) ⟨[], 0⟩
              (Kll.levelStream cap coins (Kll.samplerOutput X H'' ωh.1) l.val) q
        else 0))
      ((DynLinearCompactor.pushList hm2 w₀ (by positivity)
        (DynLinearCompactor.empty m) kllRes.2).query w₀ q -
        DynLinearCompactor.listStepRank kllRes.2 w₀ q)
    have htri2 := abs_add_le
      (Kll.totalPrefixErr cap H'' X (H' - H'') ωh.1 ωh.2 q)
      (∑ l : Fin L, if H' - H'' ≤ l.val then
        (2 : ℝ) ^ (H'' + l.val) *
          Kll.singleLevelErr (cap l) (coins l) ⟨[], 0⟩
            (Kll.levelStream cap coins (Kll.samplerOutput X H'' ωh.1) l.val) q
      else 0)
    linarith only [htri1, htri2, htop_kll_le, hlc_le]
  have hsub_fail : (linearCompactorAlg t ε δ n hm2) ⁻¹'
      {A | ¬ |A.run X q - Kll.realRank X q| ≤ ε * (n : ℝ)} ⊆
      {ωh | (ε / 2) * (n : ℝ) < |Kll.totalPrefixErr cap H'' X (H' - H'') ωh.1 ωh.2 q|} := by
    intro ωh hωh
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hωh ⊢
    linarith only [hωh, herr_decomp ωh]
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub_fail).trans ?_
  by_cases hHs : H ≤ s
  · have hH'0 : H' = 0 := by dsimp only [H', sketchH']; omega
    have hH''0 : H'' = 0 := by omega
    have herr0 : ∀ ωh : Kll.FullKllOutcome n H'' cap,
        Kll.totalPrefixErr cap H'' X (H' - H'') ωh.1 ωh.2 q = 0 := fun ωh =>
      Kll.totalPrefixErr_eq_zero_of_zero cap hH''0 (by omega) X ωh.1 ωh.2 q
    have hempty : {ωh : Kll.FullKllOutcome n H'' cap |
        (ε / 2) * (n : ℝ) < |Kll.totalPrefixErr cap H'' X (H' - H'') ωh.1 ωh.2 q|} = ∅ := by
      ext ωh
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, herr0 ωh, abs_zero, not_lt]
      positivity
    rw [hempty]
    simp only [PMF.toOuterMeasure_apply, Set.indicator_empty, tsum_zero, ENNReal.toReal_zero]
    exact hδ0.le
  · have hHt : t < H := by omega
    have hn_lower : k * 2 ^ (H - 1) < n := hH_lower hHt
    have hn_pos : 0 < n := by
      have : 0 < k * 2 ^ (H - 1) := Nat.mul_pos (by omega) (by positivity)
      omega
    have hheight : ((1 : ℝ) / 2) * (k : ℝ) * (2 : ℝ) ^ H ≤ (n : ℝ) := by
      have hr : (k : ℝ) * (2 : ℝ) ^ (H - 1) < (n : ℝ) := by exact_mod_cast hn_lower
      have h2H : (2 : ℝ) ^ H = 2 * (2 : ℝ) ^ (H - 1) := by
        have : H = (H - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      rw [h2H]
      linarith only [hr]
    have hHH' : H - H' = s := by dsimp only [H', sketchH']; omega
    have h2s_ge : Real.log (4 / δ) ≤ (2 : ℝ) ^ s := log_four_div_le_two_pow_sketchS t δ
    have hexp_s : 2 * Real.exp (-(2 : ℝ) ^ s) ≤ δ / 2 := by
      calc
        2 * Real.exp (-(2 : ℝ) ^ s) ≤ 2 * Real.exp (-Real.log (4 / δ)) := by gcongr
        _ = 2 * (δ / 4) := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
        _ = δ / 2 := by ring
    have hεk64 : 64 ≤ ε * (k : ℝ) := by linarith only [(div_le_iff₀ hε0).1 hk_64]
    by_cases hH''0 : H'' = 0
    · have hN_le : ((n / 2 ^ H'' : ℕ) : ℝ) * (2 : ℝ) ^ H'' ≤ (n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self n (2 ^ H'')
      have hL_ge : H' - H'' ≤ L := by omega
      have hkpos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hvar1 := Kll.prefixVariance_top_fixed_le (H := H) cap hcap_props hH''_le_H'
        (by dsimp only [H', sketchH']; omega) hL_ge hkpos_r
        (by norm_num : (1 : ℝ) / 2 < 2 / 3) (Nat.cast_nonneg n) hN_le hcap_geom
      have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      let Vb : ℝ := 6 * (n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * (2 : ℝ) ^ s)
      have hvar_le : Kll.prefixVariance cap H'' (n / 2 ^ H'') (H' - H'') ≤ Vb := by
        refine hvar1.trans ?_
        have h2H : (2 : ℝ) ^ H ≤ 2 * (n : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ hkpos_r]; linarith only [hheight]
        rw [hHH']
        have hden : 0 < (2 * ((2 : ℝ) / 3) - 1) * (2 : ℝ) ^ s := by positivity
        calc
          ((n : ℝ) / (k : ℝ)) * (2 : ℝ) ^ H / ((2 * ((2 : ℝ) / 3) - 1) * (2 : ℝ) ^ s)
              ≤ ((n : ℝ) / (k : ℝ)) * (2 * (n : ℝ) / (k : ℝ)) /
                  ((2 * ((2 : ℝ) / 3) - 1) * (2 : ℝ) ^ s) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h2H (by positivity)) hden.le
          _ = Vb := by dsimp only [Vb]; field_simp [hkpos_r.ne']; ring
      have hbind := Kll.fullKll_zero_tail_le X hH''0 cap hcap_props (H' - H'') q
        (τ := (ε / 2) * (n : ℝ)) (V_bound := Vb) (by positivity) hvar_le
      refine hbind.trans ?_
      have hexp_le : -((ε / 2) * (n : ℝ)) ^ 2 / (2 * Vb) ≤ -(2 : ℝ) ^ s := by
        have hsim : -((ε / 2) * (n : ℝ)) ^ 2 / (2 * Vb) =
            -((ε * (k : ℝ)) ^ 2 / 48) * (2 : ℝ) ^ s := by
          dsimp only [Vb]; field_simp [hn_r.ne', hkpos_r.ne']; ring
        rw [hsim]
        have h48 : (1 : ℝ) ≤ (ε * (k : ℝ)) ^ 2 / 48 := by nlinarith only [hεk64]
        nlinarith only [h48, show (0 : ℝ) < (2 : ℝ) ^ s by positivity]
      calc
        2 * Real.exp (-((ε / 2) * (n : ℝ)) ^ 2 / (2 * Vb))
            ≤ 2 * Real.exp (-(2 : ℝ) ^ s) := by gcongr
        _ ≤ δ / 2 := hexp_s
        _ ≤ δ := by linarith only [hδ0]
    · have hH''_pos : 0 < H'' := Nat.pos_of_ne_zero hH''0
      have hsub_le :
          {ωh : Kll.FullKllOutcome n H'' cap |
            (ε / 2) * (n : ℝ) < |Kll.totalPrefixErr cap H'' X (H' - H'') ωh.1 ωh.2 q|} ⊆
          {ωh | 2 * (ε / 4) * (n : ℝ) ≤ |Kll.totalPrefixErr cap H'' X (H' - H'') ωh.1 ωh.2 q|} := by
        intro ωh hωh
        simp only [Set.mem_ofPred_eq] at hωh ⊢
        linarith only [hωh]
      refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub_le).trans ?_
      have hkll_an := Kll.kll_analysis_top_fixed X hH''_le_H'
        (by dsimp only [H', sketchH']; omega) (by omega : H' - H'' ≤ L)
        cap hcap_props (k := (k : ℝ)) (c := (2 : ℝ) / 3) (c₀ := (1 : ℝ) / 2) (ε := ε / 4)
        (by exact_mod_cast (by omega : 0 < k)) (by norm_num) (by norm_num)
        (by positivity) hn_pos hheight hcap_geom q
      refine hkll_an.trans ?_
      have hspec1 : (k : ℝ) * ((2 : ℝ) / 3) ^ (H' - (H'' - 1)) ≤ 2 :=
        (findSamplerHeight_spec k H' H' le_rfl).1 hH''_pos
      have hk_div4 : (k : ℝ) / 4 ≤ (2 : ℝ) ^ (H' - H'') := by
        have hsub1 : H' - (H'' - 1) = (H' - H'') + 1 := by omega
        rw [hsub1] at hspec1
        have hpow_le : ((3 : ℝ) / 2) ^ ((H' - H'') + 1) ≤ (2 : ℝ) ^ ((H' - H'') + 1) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have hmul : (k : ℝ) ≤ 2 * ((3 : ℝ) / 2) ^ ((H' - H'') + 1) := by
          have hpos32 : (0 : ℝ) < ((3 : ℝ) / 2) ^ ((H' - H'') + 1) := by positivity
          have hinv : ((2 : ℝ) / 3) ^ ((H' - H'') + 1) * ((3 : ℝ) / 2) ^ ((H' - H'') + 1) = 1 := by
            rw [← mul_pow]; norm_num
          have h1 := mul_le_mul_of_nonneg_right hspec1 hpos32.le
          rw [mul_assoc, hinv, mul_one] at h1
          exact h1
        have h2 : (k : ℝ) ≤ 2 * (2 : ℝ) ^ ((H' - H'') + 1) :=
          hmul.trans (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
        rw [pow_succ] at h2
        linarith only [h2]
      have h2HH'' : ((k : ℝ) / 4) * (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (H - H'') := by
        have hsplit : H - H'' = (H' - H'') + s := by omega
        rw [hsplit, pow_add]
        exact mul_le_mul_of_nonneg_right hk_div4 (by positivity)
      have hterm1 : 2 * Real.exp (-2 * (1 / 2 : ℝ) * (ε / 4) ^ 2 * (k : ℝ) * (2 : ℝ) ^ (H - H'')) ≤
          δ / 2 := by
        have harg : -2 * (1 / 2 : ℝ) * (ε / 4) ^ 2 * (k : ℝ) * (2 : ℝ) ^ (H - H'') ≤
            -(2 : ℝ) ^ s := by
          have h1 : (ε * (k : ℝ)) ^ 2 / 64 * (2 : ℝ) ^ s ≤
              2 * (1 / 2 : ℝ) * (ε / 4) ^ 2 * (k : ℝ) * (2 : ℝ) ^ (H - H'') := by
            have hmul := mul_le_mul_of_nonneg_left h2HH''
              (by positivity : 0 ≤ (ε ^ 2 * (k : ℝ) / 16))
            have hL : ε ^ 2 * (k : ℝ) / 16 * ((k : ℝ) / 4 * (2 : ℝ) ^ s) =
                (ε * (k : ℝ)) ^ 2 / 64 * (2 : ℝ) ^ s := by ring
            have hR : ε ^ 2 * (k : ℝ) / 16 * (2 : ℝ) ^ (H - H'') =
                2 * (1 / 2 : ℝ) * (ε / 4) ^ 2 * (k : ℝ) * (2 : ℝ) ^ (H - H'') := by ring
            linarith only [hmul, hL, hR]
          have h64 : (1 : ℝ) ≤ (ε * (k : ℝ)) ^ 2 / 64 := by nlinarith only [hεk64]
          nlinarith only [h1, h64, show (0 : ℝ) < (2 : ℝ) ^ s by positivity]
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 harg) (by norm_num)).trans hexp_s
      have hterm2 : 2 * Real.exp (-((1 / 2 : ℝ) * (2 * (2 / 3 : ℝ) - 1) / 2) * (ε / 4) ^ 2 *
          (k : ℝ) ^ 2 * (2 : ℝ) ^ (H - H')) ≤ δ / 2 := by
        rw [hHH']
        have harg : -((1 / 2 : ℝ) * (2 * (2 / 3 : ℝ) - 1) / 2) * (ε / 4) ^ 2 *
            (k : ℝ) ^ 2 * (2 : ℝ) ^ s ≤ -(2 : ℝ) ^ s := by
          have h192 : (1 : ℝ) ≤ (ε * (k : ℝ)) ^ 2 / 192 := by nlinarith only [hεk64]
          have heq : ((1 / 2 : ℝ) * (2 * (2 / 3 : ℝ) - 1) / 2) * (ε / 4) ^ 2 * (k : ℝ) ^ 2 =
              (ε * (k : ℝ)) ^ 2 / 192 := by ring
          rw [neg_mul, neg_mul, neg_mul, heq]
          nlinarith only [h192, show (0 : ℝ) < (2 : ℝ) ^ s by positivity]
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 harg) (by norm_num)).trans hexp_s
      linarith only [hterm1, hterm2]

/-- **Asymptotic corollary of Theorem 1 (`thm:main`, `main.tex:244-246`)**:
for `δ ∈ (0, exp(-exp 1)]` (so `log log (1/δ) ≥ 1`), the per-step worst-case space bound has the
exact form `4 * mainSpaceConst t * (1 / ε) * (Real.log (Real.log (1 / δ))) ^ 2`. -/
theorem linear_compactor_sketch_main_asymptotic (t : ℕ) (ht : 1 ≤ t) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδe : δ ≤ Real.exp (-Real.exp 1))
    (X : List ℝ) (hnd : X.Nodup) (q : ℝ) :
    let μ := linearCompactorRandomizedAlg t ht ε δ X.length hε0
    μ.errorProb (fun s f => |f q - Kll.realRank s q| ≤ ε * (s.length : ℝ)) X ≤ δ ∧
    ∀ A ∈ μ.support, ∀ j ≤ X.length,
      ((A.state (X.take j)).wordCount : ℝ) ≤
        (4 * mainSpaceConst t) * (1 / ε) * (Real.log (Real.log (1 / δ))) ^ 2 := by
  have hδ1 : δ < 1 := lt_of_le_of_lt hδe (by
    rw [Real.exp_lt_one_iff]; linarith [Real.exp_pos (1 : ℝ)])
  obtain ⟨hacc, hspace⟩ := linear_compactor_sketch_main t ht hε0 hε1 hδ0 hδ1 X hnd q
  refine ⟨hacc, fun A hA j hj => (hspace A hA j hj).trans ?_⟩
  -- Show `max 1 (Real.log (Real.log (4 / δ))) ≤ 2 * Real.log (Real.log (1 / δ))`.
  have hinv_ge : Real.exp (Real.exp 1) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    have hmul := mul_le_mul_of_nonneg_left hδe (Real.exp_pos (Real.exp 1)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have hlog_ge_e : Real.exp 1 ≤ Real.log (1 / δ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; exact hinv_ge
  have hll_ge1 : 1 ≤ Real.log (Real.log (1 / δ)) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hlog_ge_e)]; exact hlog_ge_e
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith
  have hlog4δ : Real.log (4 / δ) ≤ 2 * Real.log (1 / δ) := by
    have h4eq : 4 / δ = 4 * (1 / δ) := by ring
    rw [h4eq, Real.log_mul (by norm_num) (by positivity)]
    linarith [log_four_lt_two]
  have hll4δ : Real.log (Real.log (4 / δ)) ≤ 2 * Real.log (Real.log (1 / δ)) := by
    have hpos1 : 0 < Real.log (4 / δ) := by
      have h1 : 1 / δ < 4 / δ := by rw [div_lt_div_iff_of_pos_right hδ0]; norm_num
      have h2 := Real.log_lt_log (by positivity) h1
      linarith [Real.exp_pos (1 : ℝ)]
    calc
      Real.log (Real.log (4 / δ)) ≤ Real.log (2 * Real.log (1 / δ)) :=
        Real.log_le_log hpos1 hlog4δ
      _ = Real.log 2 + Real.log (Real.log (1 / δ)) :=
        Real.log_mul (by norm_num) (lt_of_lt_of_le (Real.exp_pos 1) hlog_ge_e).ne'
      _ ≤ 1 + Real.log (Real.log (1 / δ)) := by linarith [log_two_lt_one]
      _ ≤ 2 * Real.log (Real.log (1 / δ)) := by linarith
  have hmax_le : max 1 (Real.log (Real.log (4 / δ))) ≤ 2 * Real.log (Real.log (1 / δ)) :=
    max_le (by linarith) hll4δ
  have hsq : (max 1 (Real.log (Real.log (4 / δ)))) ^ 2 ≤
      4 * (Real.log (Real.log (1 / δ))) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hmax_le 2
    linarith
  have hCnn : 0 ≤ mainSpaceConst t := by unfold mainSpaceConst; positivity
  calc
    mainSpaceConst t * (1 / ε) * (max 1 (Real.log (Real.log (4 / δ)))) ^ 2
        ≤ mainSpaceConst t * (1 / ε) * (4 * (Real.log (Real.log (1 / δ))) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (4 * mainSpaceConst t) * (1 / ε) * (Real.log (Real.log (1 / δ))) ^ 2 := by ring

end Papers.arxiv_2304_07652
