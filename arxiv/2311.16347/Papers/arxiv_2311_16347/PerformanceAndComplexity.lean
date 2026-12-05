module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MohammadJavad Vaez, Marjan Kaedi, Mahdi
   Kalbasi, "Random generation of group elements using combinatorial group theory and automata
   theory, along with a hardware example", arXiv:2311.16347 (v1),
   https://arxiv.org/abs/2311.16347v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2311_16347.MinimalDFA
public import Papers.arxiv_2311_16347.WordGroup

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Performance Comparison, Triangular Row-Selection Scheme, and Complexity Bounds

This module formalizes the performance-comparison formulas, triangular row-selection scheme,
appendix factorial-logarithm inequalities, ROM bit-space bound, and generator diameter lower bounds
of `arXiv:2311.16347v1` under standard Lean axioms:

1. **Performance comparison with Fisher–Yates and triangular row selection**: expected-round
   decrease `roundDecreasePercent` and speed-up `speedUpPercent`, derivations from `E₁ = n - 1`
   and `E₂ = n - H_n`, antitonicity for `2 ≤ m ≤ n`, threshold bounds (`n ≤ 80`, `n ≤ 85`,
   `n ≤ 605`, `n ≤ 31`, and `n ≤ 32`), and the computable bijection
   `triangularRowChoiceEquivCanonicalWord` showing that identity `()` row choices contribute zero
   swaps in `symmCanonicalLanguage n`.
2. **Appendix factorial-power-logarithm inequalities**: `choose_pred_le_pow`,
   `choose_pred_mul_pow_le`, `(n + 1)^(n - 1) ≤ n^n`, `n^(n / 2) < n! / 2` (`5 ≤ n`), and
   `(n / 2) log_b n < log_b ((γ - 1) n! + 1) - log_b γ`.
3. **Space and time complexity over general generating sets**: ROM bit count `romBitCount` bounded
   by `n^2 * n.choose 2 * Nat.clog 2 n`, generator word lengths `minGenWordLength` and
   `maxGenWordLength`, geometric sphere bounds, symmetric-group diameter lower bounds, transposition
   bound `n / 4 < l_max`, sublinear bound `b^(√n / 2) < |H|`, exact `n = 17` threshold `21 ≤ |H|`,
   insufficiency of `e^(√n / 2) < γ` at `(17, 20)`, and shorter presentations under strict
   generator supersets.

## Main declarations

* `Papers.arxiv_2311_16347.roundDecreasePercent`, `Papers.arxiv_2311_16347.speedUpPercent`,
  `Papers.arxiv_2311_16347.roundDecreasePercent_anti`,
  `Papers.arxiv_2311_16347.speedUpPercent_anti`,
  `Papers.arxiv_2311_16347.roundDecreasePercent_ge_five`,
  `Papers.arxiv_2311_16347.speedUpPercent_ge_five`,
  `Papers.arxiv_2311_16347.speedUpPercent_ge_one`,
  `Papers.arxiv_2311_16347.speedUpPercent_thirtyTwo_lt_1095`,
  `Papers.arxiv_2311_16347.speedUpPercent_ge_10946_of_le_thirtyTwo`,
  `Papers.arxiv_2311_16347.speedUpPercent_ge_1095_of_le_thirtyOne`: round-decrease and speed-up
  percentages, monotonicity, and concrete `n` thresholds.
* `Papers.arxiv_2311_16347.TriangularRowChoice`, `Papers.arxiv_2311_16347.triangularRowWord`,
  `Papers.arxiv_2311_16347.triangularRowChoiceEquivCanonicalWord`,
  `Papers.arxiv_2311_16347.triangularRowWord_length_eq_card_some`: triangular row-selection
  equivalence with `symmCanonicalLanguage n` and non-identity swap count.
* `Papers.arxiv_2311_16347.choose_pred_le_pow`,
  `Papers.arxiv_2311_16347.choose_pred_mul_pow_le`,
  `Papers.arxiv_2311_16347.pow_succ_pred_le_self_pow`,
  `Papers.arxiv_2311_16347.half_factorial_gt_rpow_half`,
  `Papers.arxiv_2311_16347.half_factorial_succ_gt_rpow_half`,
  `Papers.arxiv_2311_16347.logb_gamma_factorial_gt`: factorial and logarithmic bounds.
* `Papers.arxiv_2311_16347.romBitCount`, `Papers.arxiv_2311_16347.clog_two_factorial_le`,
  `Papers.arxiv_2311_16347.romBitCount_le`: hardware ROM bit count and `O(n^4 log n)` bound.
* `Papers.arxiv_2311_16347.minGenWordLength`, `Papers.arxiv_2311_16347.maxGenWordLength`,
  `Papers.arxiv_2311_16347.card_group_mul_pred_le_pow_sub_one`,
  `Papers.arxiv_2311_16347.logb_lower_bound_lmax`,
  `Papers.arxiv_2311_16347.perm_lmax_gt_div_two_logb`,
  `Papers.arxiv_2311_16347.perm_transp_lmax_gt_quarter`,
  `Papers.arxiv_2311_16347.perm_sublinear_gamma_gt_rpow`,
  `Papers.arxiv_2311_16347.fig14_seventeen_gamma_ge_twentyOne`,
  `Papers.arxiv_2311_16347.fig14_ceil_and_two_discrepancy`,
  `Papers.arxiv_2311_16347.transp_count_five_discrepancy`,
  `Papers.arxiv_2311_16347.fig15_estimated_bound_not_sufficient`,
  `Papers.arxiv_2311_16347.strict_superset_shorter_presentation`: general generator word-length
  and cardinality bounds.

## Source correspondence

* `main.tex` (`arXiv:2311.16347v1`):
  - Section 5.1 and Figures 11–12 (`lines 952-981`) and Section 6 (`line 1161`):
    `roundDecreasePercent`, `speedUpPercent`, `roundDecreasePercent_eq_from_expected`,
    `speedUpPercent_eq_from_expected`, `roundDecreasePercent_anti`, `speedUpPercent_anti`,
    `roundDecreasePercent_ge_five`, `speedUpPercent_ge_five`, `speedUpPercent_ge_one`,
    `speedUpPercent_thirtyTwo_lt_1095`, `speedUpPercent_ge_10946_of_le_thirtyTwo`,
    `speedUpPercent_ge_1095_of_le_thirtyOne`.
  - Section 5.1 triangular scheme and Figure 13 (`lines 983-1001`): `TriangularRowChoice`,
    `triangularRowTransp`, `triangularRowWord`, `triangularRowWord_mem_symmCanonicalLanguage`,
    `rowChoiceOfWord`, `triangularRowChoiceEquivCanonicalWord`,
    `triangularRowWord_length_eq_card_some`.
  - Appendix A, Lemma 10 – Theorem 15 (`lines 1183-1231`): `choose_pred_le_pow`,
    `choose_pred_mul_pow_le`, `pow_succ_pred_le_self_pow`, `half_factorial_gt_rpow_half`,
    `half_factorial_succ_gt_rpow_half`, `logb_gamma_factorial_gt`.
  - Section 5.2, `\eqref{identitiy}`–`\eqref{l_max_LB}`, Figures 14–15, and Footnote 14
    (`lines 1003-1054`): `romBitCount`, `clog_two_factorial_le`, `romBitCount_le`, `IsGenWordFor`,
    `minGenWordLength`, `maxGenWordLength`, `exists_genWord_le_maxGenWordLength`,
    `card_group_le_geom_sum`, `card_group_mul_pred_le_pow_sub_one`, `logb_lower_bound_lmax`,
    `perm_lmax_gt_div_two_logb`, `perm_transp_lmax_gt_quarter`, `perm_sublinear_gamma_gt_rpow`,
    `perm_maxGenWordLength_gt_div_two_logb`, `sqrt_seventeen_mul_log_bounds`,
    `fig14_seventeen_gamma_ge_twentyOne`, `fig14_ceil_and_two_discrepancy`,
    `transp_count_five_discrepancy`, `fig15_estimated_bound_not_sufficient`,
    `strict_superset_shorter_presentation`.

## Formalization Notes

* Section 5.2 (`lines 1020, 1025`, and Figure 14 of `arXiv:2311.16347v1`):
  1. Line 1020 writes exponent `⌈√n log_b n⌉ + 1` in `(γ ^ (⌈√n log_b n⌉ + 1) - 1) / (γ - 1) ≥ n!`
     for `l_max ≤ √n log_b n`, whereas an integer diameter `l_max : ℕ` satisfies
     `l_max ≤ ⌊√n log_b n⌋`. At `n = 17` and `b = e` (`11 < √17 ln 17 < 12`), the literal
     ceiling exponent `13` is already satisfied at `γ = 17 < 21`, whereas the exact floor
     threshold `⌊√17 ln 17⌋ = 11` (exponent `12`) matches Figure 14's `(17, 21)`
     (`fig14_seventeen_gamma_ge_twentyOne`).
  2. Figure 14 plots `(2, 1)` at `n = 2`, whereas `√2 ln 2 < 1` forces `l_max = 0` (covering
     `1 < 2!` permutation regardless of `γ`, and `\eqref{identitiy}` divides by `γ - 1 = 0` at
     `γ = 1`; the unsimplified sum `1 + γ` reaches `2 = 2!` at `γ = 1` only for
     `l_max = 1 > √2 ln 2`). Both are witnessed by `fig14_ceil_and_two_discrepancy`.
* Section 5.2 (`line 1043` of `arXiv:2311.16347v1`): the text writes `γ = (n / 2)` and
  `log_b(n / 2)` (with `G` in place of `H`) for the set of all transpositions of `S_n`, omitting
  `\binom`; the true transposition count is `binom(n, 2) = n * (n - 1) / 2` (for instance `10 ≠
  5 / 2` at `n = 5`, witnessed by `transp_count_five_discrepancy`). `perm_transp_lmax_gt_quarter`
  formalizes the bound under `(hγ : H.card = n.choose 2)`.
* Section 6 (`line 1161` of `arXiv:2311.16347v1`): the conclusion reports `"For n ≤ 32, the
  speed-up is at least 10.95%"`, rounding `speedUpPercent 32 = 10.9460647...%` to two decimal
  places. `speedUpPercent_thirtyTwo_lt_1095` proves `speedUpPercent 32 < 1095 / 100`, while
  `speedUpPercent_ge_10946_of_le_thirtyTwo` proves `10946 / 1000 ≤ speedUpPercent n` (`10.946%`)
  for `2 ≤ n ≤ 32` and `speedUpPercent_ge_1095_of_le_thirtyOne` proves `1095 / 100 ≤
  speedUpPercent n` (`10.95%`) for `2 ≤ n ≤ 31`.
-/

public section

namespace Papers.arxiv_2311_16347

section PerformanceComparison

/-- Percentage decrease in expected rounds `((H_n - 1) / (n - 1)) * 100` vs. Fisher–Yates. -/
noncomputable def roundDecreasePercent (n : ℕ) : ℝ :=
  (((harmonic n : ℝ) - 1) / ((n : ℝ) - 1)) * 100

/-- Definitional unfolding of `roundDecreasePercent`. -/
theorem roundDecreasePercent_def (n : ℕ) :
    roundDecreasePercent n = (((harmonic n : ℝ) - 1) / ((n : ℝ) - 1)) * 100 := by rfl

/-- Percentage speed-up `((H_n - 1) / (n - H_n)) * 100` vs. Fisher–Yates. -/
noncomputable def speedUpPercent (n : ℕ) : ℝ :=
  (((harmonic n : ℝ) - 1) / ((n : ℝ) - (harmonic n : ℝ))) * 100

/-- Definitional unfolding of `speedUpPercent`. -/
theorem speedUpPercent_def (n : ℕ) :
    speedUpPercent n = (((harmonic n : ℝ) - 1) / ((n : ℝ) - (harmonic n : ℝ))) * 100 := by rfl

private lemma one_lt_harmonic_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 : ℚ) < harmonic n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 2 + d := ⟨n - 2, by omega⟩
  induction d with
  | zero => norm_num [harmonic_succ, harmonic_zero]
  | succ d ih =>
    rw [show 2 + (d + 1) = (2 + d) + 1 by omega, harmonic_succ]
    have hpos : (0 : ℚ) < ((2 + d + 1 : ℕ) : ℚ)⁻¹ := by positivity
    linarith [ih (by omega)]

private lemma harmonic_lt_nat_of_two_le {n : ℕ} (hn : 2 ≤ n) : harmonic n < (n : ℚ) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 2 + d := ⟨n - 2, by omega⟩
  induction d with
  | zero => norm_num [harmonic_succ, harmonic_zero]
  | succ d ih =>
    set m := 2 + d
    rw [show 2 + (d + 1) = m + 1 by omega, harmonic_succ]
    have hle : ((m + 1 : ℕ) : ℚ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m + 1))
    have ihm : harmonic m < (m : ℚ) := ih (by omega)
    push_cast at hle ⊢; linarith

/-- Algebraic derivation of `roundDecreasePercent n` from `E₁ = n - 1` and `E₂ = n - H_n`
(`2 ≤ n`). -/
theorem roundDecreasePercent_eq_from_expected {n : ℕ} (hn : 2 ≤ n) :
    let E₁ : ℝ := (n : ℝ) - 1
    let E₂ : ℝ := (n : ℝ) - (harmonic n : ℝ)
    (|E₂ - E₁| / E₁) * 100 = roundDecreasePercent n := by
  intro E₁ E₂
  have hgt1 : (1 : ℝ) < (harmonic n : ℝ) := by exact_mod_cast one_lt_harmonic_of_two_le hn
  have hdiff : E₂ - E₁ = 1 - (harmonic n : ℝ) := by dsimp [E₁, E₂]; ring
  rw [hdiff, abs_of_neg (by linarith), show -(1 - (harmonic n : ℝ)) = (harmonic n : ℝ) - 1 by ring,
    roundDecreasePercent_def]

/-- Algebraic derivation of `speedUpPercent n` from `E₁ = n - 1` and `E₂ = n - H_n` (`2 ≤ n`). -/
theorem speedUpPercent_eq_from_expected {n : ℕ} (hn : 2 ≤ n) :
    let E₁ : ℝ := (n : ℝ) - 1
    let E₂ : ℝ := (n : ℝ) - (harmonic n : ℝ)
    ((E₁ / E₂) - 1) * 100 = speedUpPercent n := by
  intro E₁ E₂
  have hlt : (harmonic n : ℝ) < (n : ℝ) := by exact_mod_cast harmonic_lt_nat_of_two_le hn
  have hE₂ : E₂ ≠ 0 := by dsimp [E₂]; linarith
  rw [speedUpPercent_def]; dsimp [E₁, E₂]; field_simp; ring

private lemma harmonic_four_add_ge (d : ℕ) : (13 / 12 : ℚ) ≤ harmonic (4 + d) - 1 := by
  induction d with
  | zero => norm_num [harmonic_succ, harmonic_zero]
  | succ d ih =>
    rw [show 4 + (d + 1) = (4 + d) + 1 by omega, harmonic_succ]
    have hpos : (0 : ℚ) ≤ ((4 + d + 1 : ℕ) : ℚ)⁻¹ := by positivity
    linarith

private lemma sub_div_succ_lt_harmonic_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℚ) - 1) / ((n : ℚ) + 1) < harmonic n - 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · norm_num [harmonic_succ, harmonic_zero]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4
    · norm_num [harmonic_succ, harmonic_zero]
    · have h4 : (13 / 12 : ℚ) ≤ harmonic n - 1 := by
        simpa [show 4 + (n - 4) = n by omega] using harmonic_four_add_ge (n - 4)
      have hfrac : ((n : ℚ) - 1) / ((n : ℚ) + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      linarith

private lemma roundDecreaseRatio_step {n : ℕ} (hn : 2 ≤ n) :
    (harmonic (n + 1) - 1) / ((n + 1 : ℕ) - 1 : ℚ) < (harmonic n - 1) / ((n : ℚ) - 1) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
  have hn1_pos : (0 : ℚ) < (n : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, harmonic_succ,
    div_lt_div_iff₀ hn_pos hn1_pos]
  have hkey := sub_div_succ_lt_harmonic_sub_one hn
  rw [div_lt_iff₀ (by positivity : (0 : ℚ) < (n : ℚ) + 1)] at hkey
  have hinv : (((n + 1 : ℕ) : ℚ))⁻¹ * ((n : ℚ) - 1) = ((n : ℚ) - 1) / ((n : ℚ) + 1) := by
    rw [Nat.cast_add, Nat.cast_one, div_eq_inv_mul]
  have hkey' : (((n + 1 : ℕ) : ℚ))⁻¹ * ((n : ℚ) - 1) < harmonic n - 1 := by
    rw [hinv, div_lt_iff₀ (by positivity)]; exact hkey
  linarith

/-- `roundDecreasePercent` is antitone for `2 ≤ m ≤ n`. -/
theorem roundDecreasePercent_anti {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    roundDecreasePercent n ≤ roundDecreasePercent m := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep_r : (((harmonic (m + d + 1) : ℝ) - 1) / (((m + d + 1 : ℕ) : ℝ) - 1)) <
        (((harmonic (m + d) : ℝ) - 1) / (((m + d : ℕ) : ℝ) - 1)) := by
      exact_mod_cast roundDecreaseRatio_step (n := m + d) (by omega)
    have hstep : roundDecreasePercent (m + (d + 1)) ≤ roundDecreasePercent (m + d) := by
      rw [show m + (d + 1) = m + d + 1 by omega, roundDecreasePercent_def, roundDecreasePercent_def]
      linarith
    exact le_trans hstep (ih (by omega))

private lemma speedUp_eq_ratio {k : ℕ} (hk : 2 ≤ k) :
    let x : ℝ := ((harmonic k : ℝ) - 1) / ((k : ℝ) - 1)
    0 < 1 - x ∧ speedUpPercent k = (x / (1 - x)) * 100 := by
  intro x
  have hlt : (harmonic k : ℝ) < (k : ℝ) := by exact_mod_cast harmonic_lt_nat_of_two_le hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h1x : 0 < 1 - x := by dsimp [x]; rw [sub_pos, div_lt_one hk1_pos]; linarith
  refine ⟨h1x, ?_⟩
  have hsub : 1 - x = ((k : ℝ) - (harmonic k : ℝ)) / ((k : ℝ) - 1) := by
    dsimp [x]; have := ne_of_gt hk1_pos; field_simp; ring
  rw [speedUpPercent_def]; congr 1
  rw [hsub]; dsimp [x]; exact (div_div_div_cancel_right₀ (ne_of_gt hk1_pos) _ _).symm

/-- `speedUpPercent` is antitone for `2 ≤ m ≤ n`. -/
theorem speedUpPercent_anti {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    speedUpPercent n ≤ speedUpPercent m := by
  have hrd := roundDecreasePercent_anti hm hmn
  set xm : ℝ := ((harmonic m : ℝ) - 1) / ((m : ℝ) - 1)
  set xn : ℝ := ((harmonic n : ℝ) - 1) / ((n : ℝ) - 1)
  have hx_le : xn ≤ xm := by
    rw [roundDecreasePercent_def, roundDecreasePercent_def] at hrd; linarith
  obtain ⟨h1xm, hrel_m⟩ := speedUp_eq_ratio hm
  obtain ⟨h1xn, hrel_n⟩ := speedUp_eq_ratio (le_trans hm hmn)
  rw [hrel_n, hrel_m]
  have hfrac : xn / (1 - xn) ≤ xm / (1 - xm) := by rw [div_le_div_iff₀ h1xn h1xm]; linarith
  linarith

private def harmRangeSum (B lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => harmRangeSum B lo k + B / (lo + k + 1)

private lemma harmRangeSum_add (B lo a b : ℕ) :
    harmRangeSum B lo (a + b) = harmRangeSum B lo a + harmRangeSum B (lo + a) b := by
  induction b with
  | zero => simp [harmRangeSum]
  | succ b ih =>
    rw [Nat.add_succ, harmRangeSum, ih, harmRangeSum, add_assoc,
      show lo + (a + b) + 1 = lo + a + b + 1 by omega]

private def harmMultiSum (B lo step : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => harmMultiSum B lo step r + harmRangeSum B (lo + r * step) step

private lemma harmMultiSum_eq (B lo step r : ℕ) :
    harmMultiSum B lo step r = harmRangeSum B lo (r * step) := by
  induction r with
  | zero => simp [harmMultiSum, harmRangeSum]
  | succ r ih => rw [harmMultiSum, ih, Nat.succ_mul, harmRangeSum_add]

private lemma harmRangeSum_le_harmonic (B n : ℕ) (hB : 0 < B) :
    ((harmRangeSum B 0 n : ℕ) : ℚ) / (B : ℚ) ≤ harmonic n := by
  have hB_pos : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
  induction n with
  | zero => simp [harmRangeSum, harmonic_zero]
  | succ n ih =>
    rw [harmRangeSum, zero_add, Nat.cast_add, add_div, harmonic_succ]
    refine add_le_add ih ?_
    have hk_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
    rw [div_le_iff₀ hB_pos, inv_mul_eq_div, le_div_iff₀ hk_pos]
    exact_mod_cast Nat.div_mul_le_self B (n + 1)

private lemma harmonic_ge_of_harmRangeSum {p q B n : ℕ} (hq : 0 < q) (hB : 0 < B)
    (h : p * B ≤ q * harmRangeSum B 0 n) : (p : ℝ) / (q : ℝ) ≤ (harmonic n : ℝ) := by
  have hcast : ((p * B : ℕ) : ℚ) ≤ ((q * harmRangeSum B 0 n : ℕ) : ℚ) := Nat.cast_le.mpr h
  push_cast at hcast
  have hq_rat : (p : ℚ) / (q : ℚ) ≤ ((harmRangeSum B 0 n : ℕ) : ℚ) / (B : ℚ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hB)]; linarith
  simpa using Rat.cast_mono (K := ℝ) (le_trans hq_rat (harmRangeSum_le_harmonic B n hB))

private def harmRangeUpperSum (B lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => harmRangeUpperSum B lo k + (B / (lo + k + 1) + 1)

private lemma harmonic_le_harmRangeUpperSum (B n : ℕ) (hB : 0 < B) :
    harmonic n ≤ ((harmRangeUpperSum B 0 n : ℕ) : ℚ) / (B : ℚ) := by
  have hB_pos : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hB
  induction n with
  | zero => simp [harmRangeUpperSum, harmonic_zero]
  | succ n ih =>
    rw [harmRangeUpperSum, zero_add, Nat.cast_add, add_div, harmonic_succ]
    refine add_le_add ih ?_
    have hk_pos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
    rw [inv_eq_one_div, div_le_div_iff₀ hk_pos hB_pos, one_mul]
    have hdiv := Nat.div_add_mod B (n + 1); have hmod := Nat.mod_lt B (by omega : 0 < n + 1)
    exact_mod_cast (show B ≤ (B / (n + 1) + 1) * (n + 1) by rw [add_one_mul, mul_comm]; omega)

private lemma harmonic_le_of_harmRangeUpperSum {p q B n : ℕ} (hq : 0 < q) (hB : 0 < B)
    (h : q * harmRangeUpperSum B 0 n ≤ p * B) : (harmonic n : ℝ) ≤ (p : ℝ) / (q : ℝ) := by
  have hcast : ((q * harmRangeUpperSum B 0 n : ℕ) : ℚ) ≤ ((p * B : ℕ) : ℚ) := Nat.cast_le.mpr h
  push_cast at hcast
  have hq_rat : ((harmRangeUpperSum B 0 n : ℕ) : ℚ) / (B : ℚ) ≤ (p : ℚ) / (q : ℚ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hB) (Nat.cast_pos.mpr hq)]; linarith
  simpa using Rat.cast_mono (K := ℝ) (le_trans (harmonic_le_harmRangeUpperSum B n hB) hq_rat)

private lemma speedUpPercent_ge_of_harmonic {N : ℕ} {p hb : ℝ} (hN : 2 ≤ N) (hp0 : 0 ≤ p)
    (hh : hb ≤ (harmonic N : ℝ)) (hp : (p / 100) * ((N : ℝ) - hb) ≤ hb - 1) :
    p ≤ speedUpPercent N := by
  have hlt : (harmonic N : ℝ) < (N : ℝ) := by exact_mod_cast harmonic_lt_nat_of_two_le hN
  rw [speedUpPercent_def]
  have hdiv : p / 100 ≤ ((harmonic N : ℝ) - 1) / ((N : ℝ) - (harmonic N : ℝ)) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  linarith

/-- For all `2 ≤ n ≤ 80`, the expected number of shuffling rounds decreases by at least `5%`. -/
theorem roundDecreasePercent_ge_five (n : ℕ) (hn2 : 2 ≤ n) (hn80 : n ≤ 80) :
    5 ≤ roundDecreasePercent n := by
  refine le_trans ?_ (roundDecreasePercent_anti hn2 hn80)
  have hh80 : (99 / 20 : ℝ) ≤ (harmonic 80 : ℝ) := by
    simpa using harmonic_ge_of_harmRangeSum (p := 99) (q := 20) (n := 80) (by norm_num)
      (B := 16777216) (by norm_num)
      (by rw [show (80 : ℕ) = 4 * 20 from rfl, ← harmMultiSum_eq]; decide)
  rw [roundDecreasePercent_def, Nat.cast_ofNat]; linarith

/-- For all `2 ≤ n ≤ 85`, the hardware speed-up is at least `5%`. -/
theorem speedUpPercent_ge_five (n : ℕ) (hn2 : 2 ≤ n) (hn85 : n ≤ 85) :
    5 ≤ speedUpPercent n := by
  refine le_trans ?_ (speedUpPercent_anti hn2 hn85)
  have hh85 : ((5 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ≤ (harmonic 85 : ℝ) := by
    refine harmonic_ge_of_harmRangeSum (by norm_num) (B := 16777216) (by norm_num) ?_
    rw [show (85 : ℕ) = 5 * 17 from rfl, ← harmMultiSum_eq]; decide
  exact speedUpPercent_ge_of_harmonic (by norm_num) (by norm_num) hh85 (by norm_num)

/-- For all `2 ≤ n ≤ 605`, the hardware speed-up is at least `1%`. -/
theorem speedUpPercent_ge_one (n : ℕ) (hn2 : 2 ≤ n) (hn605 : n ≤ 605) :
    1 ≤ speedUpPercent n := by
  refine le_trans ?_ (speedUpPercent_anti hn2 hn605)
  have hh605 : ((705 : ℕ) : ℝ) / ((101 : ℕ) : ℝ) ≤ (harmonic 605 : ℝ) := by
    refine harmonic_ge_of_harmRangeSum (by norm_num) (B := 16777216) (by norm_num) ?_
    rw [show (605 : ℕ) = 24 * 25 + 5 from rfl, harmRangeSum_add, ← harmMultiSum_eq]; decide
  exact speedUpPercent_ge_of_harmonic (by norm_num) (by norm_num) hh605 (by norm_num)

/-- Strict upper bound at `n = 32`: `speedUpPercent 32 < 10.95%` (`10.94606...%`, so `10.95%` holds
only after rounding to two decimal places). -/
theorem speedUpPercent_thirtyTwo_lt_1095 : speedUpPercent 32 < 1095 / 100 := by
  have hh32 : (harmonic 32 : ℝ) ≤ 9007 / 2219 := by
    simpa using harmonic_le_of_harmRangeUpperSum (p := 9007) (q := 2219) (n := 32) (by norm_num)
      (B := 16777216) (by norm_num) (by decide)
  rw [speedUpPercent_def, Nat.cast_ofNat]
  have hden : (0 : ℝ) < 32 - (harmonic 32 : ℝ) := by linarith
  have hdiv : ((harmonic 32 : ℝ) - 1) / (32 - (harmonic 32 : ℝ)) < 1095 / 10000 := by
    rw [div_lt_iff₀ hden]; linarith
  linarith

/-- Sharp three-decimal lower bound for `2 ≤ n ≤ 32`: `speedUpPercent n ≥ 10.946%`, which rounds
to `10.95%` at two decimal places. -/
theorem speedUpPercent_ge_10946_of_le_thirtyTwo (n : ℕ) (hn2 : 2 ≤ n) (hn32 : n ≤ 32) :
    (10946 / 1000 : ℝ) ≤ speedUpPercent n := by
  refine le_trans ?_ (speedUpPercent_anti hn2 hn32)
  have hh32 : ((225136 : ℕ) : ℝ) / ((55473 : ℕ) : ℝ) ≤ (harmonic 32 : ℝ) :=
    harmonic_ge_of_harmRangeSum (by norm_num) (B := 16777216) (by norm_num) (by decide)
  exact speedUpPercent_ge_of_harmonic (by norm_num) (by norm_num) hh32 (by norm_num)

/-- Exact threshold for unrounded `10.95%` speed-up: for all `2 ≤ n ≤ 31`,
`10.95 ≤ speedUpPercent n`. -/
theorem speedUpPercent_ge_1095_of_le_thirtyOne (n : ℕ) (hn2 : 2 ≤ n) (hn31 : n ≤ 31) :
    (1095 / 100 : ℝ) ≤ speedUpPercent n := by
  refine le_trans ?_ (speedUpPercent_anti hn2 hn31)
  have hh31 : ((4 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ≤ (harmonic 31 : ℝ) :=
    harmonic_ge_of_harmRangeSum (by norm_num) (B := 16777216) (by norm_num) (by decide)
  exact speedUpPercent_ge_of_harmonic (by norm_num) (by norm_num) hh31 (by norm_num)

end PerformanceComparison

section TriangularScheme

/-- Row-selection tuple for the triangular transposition scheme on `{0, ..., n - 1}`: at row
`k : Fin (n - 1)`, `some x` selects `(x, k + 1)` and `none` selects the identity `()`. -/
abbrev TriangularRowChoice (n : ℕ) : Type := ∀ k : Fin (n - 1), Option (Fin (k.val + 1))

/-- Transposition `(x, k + 1)` in row `k : Fin (n - 1)` of the triangular scheme. -/
def triangularRowTransp {n : ℕ} (k : Fin (n - 1)) (x : Fin (k.val + 1)) : TranspIndex n :=
  ⟨(⟨x.val, by omega⟩, ⟨k.val + 1, by omega⟩), by simp [Fin.lt_def]; omega⟩

/-- Definitional unfolding of `triangularRowTransp`. -/
theorem triangularRowTransp_def {n : ℕ} (k : Fin (n - 1)) (x : Fin (k.val + 1)) :
    triangularRowTransp k x =
      ⟨(⟨x.val, by omega⟩, ⟨k.val + 1, by omega⟩), by simp [Fin.lt_def]; omega⟩ := by rfl

/-- Transposition word extracted from `c : TriangularRowChoice n` by omitting `none` (identity)
choices across rows `0, ..., n - 2`. -/
def triangularRowWord {n : ℕ} (c : TriangularRowChoice n) : List (TranspIndex n) :=
  (List.finRange (n - 1)).filterMap fun k ↦ (c k).map (triangularRowTransp k)

/-- Definitional unfolding of `triangularRowWord`. -/
theorem triangularRowWord_def {n : ℕ} (c : TriangularRowChoice n) :
    triangularRowWord c =
      (List.finRange (n - 1)).filterMap fun k ↦ (c k).map (triangularRowTransp k) := by rfl

private lemma finRange_succ_eq_snoc (m : ℕ) :
    List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp only [List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange]
  split_ifs with hi
  · ext; simp
  · have him : i = m := by simp at h₁; omega
    subst him; ext; simp

private lemma triangularRowWord_succ_two (m : ℕ) (c : TriangularRowChoice (m + 2)) :
    triangularRowWord c =
      (triangularRowWord (n := m + 1) (fun k : Fin m ↦ c k.castSucc)).map liftTranspIndex ++
        match c (Fin.last m) with
        | none => []
        | some x => [lastTranspIndex x] := by
  change (List.finRange (m + 1)).filterMap (fun k ↦ (c k).map (triangularRowTransp k)) = _
  rw [finRange_succ_eq_snoc, List.filterMap_append, List.filterMap_map]; congr 1
  · rw [triangularRowWord_def, List.map_filterMap]
    refine List.filterMap_congr fun k _ ↦ ?_; dsimp only [Function.comp_apply]
    cases c k.castSucc with
    | none => rfl
    | some x =>
      exact congrArg some (Subtype.ext (Prod.ext (Fin.ext (by simp [triangularRowTransp]))
        (Fin.ext (by simp [triangularRowTransp]))))
  · rw [List.filterMap_cons, List.filterMap_nil]
    cases c (Fin.last m) with
    | none => rfl
    | some x =>
      exact congrArg (· :: []) (Subtype.ext (Prod.ext (Fin.ext (by simp [triangularRowTransp]))
        (Fin.ext (by simp [triangularRowTransp]))))

/-- For `1 ≤ n`, every row-choice tuple `c : TriangularRowChoice n` produces a word in
`symmCanonicalLanguage n`. -/
theorem triangularRowWord_mem_symmCanonicalLanguage {n : ℕ} (hn : 1 ≤ n)
    (c : TriangularRowChoice n) : triangularRowWord c ∈ symmCanonicalLanguage n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero =>
    rw [show triangularRowWord c = [] by simp [triangularRowWord]]
    exact (mem_symmCanonicalLanguage_iff (by omega)).mpr .nil
  | succ m ih =>
    rw [triangularRowWord_succ_two]
    have hinit := ih (by omega) (fun k : Fin m ↦ c k.castSucc)
    cases c (Fin.last m) with
    | none => simpa using (map_liftTranspIndex_mem_symmCanonicalLanguage_iff (by omega)).mpr hinit
    | some x => exact (map_liftTranspIndex_append_last_mem_iff (by omega) x).mpr hinit

/-- Inverse map recovering the row-`k` choice from a transposition word `w : List (TranspIndex n)`:
returns `some x` for the first letter `(x, j)` in `w` with `j = k + 1`, or `none` if absent. -/
def rowChoiceOfWord {n : ℕ} : List (TranspIndex n) → TriangularRowChoice n
  | [], _ => none
  | e :: w, k =>
    if hk : e.1.2.val = k.val + 1 then some ⟨e.1.1.val, by have := e.2; omega⟩
    else rowChoiceOfWord w k

private lemma rowChoiceOfWord_map_lift_castSucc {m : ℕ} (u : List (TranspIndex (m + 1)))
    (k : Fin m) : rowChoiceOfWord (u.map liftTranspIndex) k.castSucc = rowChoiceOfWord u k := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    simp only [List.map_cons, rowChoiceOfWord, liftTranspIndex_snd, Fin.val_castSucc]
    split_ifs with h
    · exact congrArg some (Fin.ext (by simp))
    · exact ih

private lemma rowChoiceOfWord_map_lift_last {m : ℕ} (u : List (TranspIndex (m + 1))) :
    rowChoiceOfWord (u.map liftTranspIndex) (Fin.last m) = none := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    simp only [List.map_cons, rowChoiceOfWord, liftTranspIndex_snd, Fin.val_castSucc, Fin.val_last]
    split_ifs with h
    · exact absurd h (ne_of_lt e.1.2.isLt)
    · exact ih

private lemma rowChoiceOfWord_append_last_castSucc {m : ℕ} (u : List (TranspIndex (m + 1)))
    (x : Fin (m + 1)) (k : Fin m) :
    rowChoiceOfWord (u.map liftTranspIndex ++ [lastTranspIndex x]) k.castSucc =
      rowChoiceOfWord u k := by
  induction u with
  | nil =>
    simp only [List.map_nil, List.nil_append, rowChoiceOfWord, lastTranspIndex_snd, Fin.val_last,
      Fin.val_castSucc]
    split_ifs with h
    · omega
    · rfl
  | cons e u ih =>
    simp only [List.map_cons, List.cons_append, rowChoiceOfWord, liftTranspIndex_snd,
      Fin.val_castSucc]
    split_ifs with h
    · exact congrArg some (Fin.ext (by simp))
    · exact ih

private lemma rowChoiceOfWord_append_last_last {m : ℕ} (u : List (TranspIndex (m + 1)))
    (x : Fin (m + 1)) :
    rowChoiceOfWord (u.map liftTranspIndex ++ [lastTranspIndex x]) (Fin.last m) = some x := by
  induction u with
  | nil =>
    simp only [List.map_nil, List.nil_append, rowChoiceOfWord, lastTranspIndex_snd,
      lastTranspIndex_fst, Fin.val_last, ↓reduceDIte]
    exact congrArg some (Fin.ext rfl)
  | cons e u ih =>
    simp only [List.map_cons, List.cons_append, rowChoiceOfWord, liftTranspIndex_snd,
      Fin.val_castSucc, Fin.val_last]
    split_ifs with h
    · exact absurd h (ne_of_lt e.1.2.isLt)
    · exact ih

private lemma rowChoiceOfWord_triangularRowWord : ∀ (m : ℕ) (c : TriangularRowChoice (m + 1)),
    rowChoiceOfWord (triangularRowWord c) = c
  | 0, c => by ext k; exact Fin.elim0 k
  | m + 1, c => by
    funext k; rw [triangularRowWord_succ_two]
    cases hx : c (Fin.last m) with
    | none =>
      rw [List.append_nil]; refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
      · rw [rowChoiceOfWord_map_lift_last, hx]
      · rw [rowChoiceOfWord_map_lift_castSucc, rowChoiceOfWord_triangularRowWord]
    | some x =>
      refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
      · rw [rowChoiceOfWord_append_last_last, hx]
      · rw [rowChoiceOfWord_append_last_castSucc, rowChoiceOfWord_triangularRowWord]

private lemma triangularRowWord_rowChoiceOfWord : ∀ (m : ℕ)
    {w : List (TranspIndex (m + 1))}, w ∈ symmCanonicalLanguage (m + 1) →
    triangularRowWord (rowChoiceOfWord w) = w
  | 0, w, hw => by
    have hlen := length_le_of_mem_symmCanonicalLanguage hw
    cases w with | nil => simp [triangularRowWord] | cons _ _ => simp at hlen
  | m + 1, w, hw => by
    rcases (mem_symmCanonicalLanguage_succ_iff (by omega)).mp hw with ⟨u, hu, rfl⟩ | ⟨x, u, hu, rfl⟩
    · rw [triangularRowWord_succ_two, rowChoiceOfWord_map_lift_last, List.append_nil,
        funext (rowChoiceOfWord_map_lift_castSucc u), triangularRowWord_rowChoiceOfWord m hu]
    · rw [triangularRowWord_succ_two, rowChoiceOfWord_append_last_last,
        funext (rowChoiceOfWord_append_last_castSucc u x), triangularRowWord_rowChoiceOfWord m hu]

/-- Computable bijection between `TriangularRowChoice n` and accepted canonical transposition words
`{w : List (TranspIndex n) // w ∈ symmCanonicalLanguage n}` (`1 ≤ n`). -/
def triangularRowChoiceEquivCanonicalWord {n : ℕ} (hn : 1 ≤ n) :
    TriangularRowChoice n ≃ {w : List (TranspIndex n) // w ∈ symmCanonicalLanguage n} where
  toFun c := ⟨triangularRowWord c, triangularRowWord_mem_symmCanonicalLanguage hn c⟩
  invFun w := rowChoiceOfWord w.1
  left_inv c := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact rowChoiceOfWord_triangularRowWord m c
  right_inv w := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact Subtype.ext (triangularRowWord_rowChoiceOfWord m w.2)

@[simp, grind =]
theorem triangularRowChoiceEquivCanonicalWord_coe {n : ℕ} (hn : 1 ≤ n)
    (c : TriangularRowChoice n) :
    (triangularRowChoiceEquivCanonicalWord hn c).1 = triangularRowWord c := by rfl

private lemma length_filterMap_eq_length_filter {α β : Type*} (f : α → Option β) :
    ∀ l : List α, (l.filterMap f).length = (l.filter fun a ↦ (f a).isSome).length
  | [] => rfl
  | a :: l => by
    rw [List.filterMap_cons, List.filter_cons]
    cases f a <;> simp [length_filterMap_eq_length_filter f l]

/-- The length of `triangularRowWord c` equals the number of non-identity (`isSome`) row choices,
whereas Fisher–Yates shuffling executes `n - 1` swap rounds regardless of identity choices. -/
theorem triangularRowWord_length_eq_card_some {n : ℕ} (c : TriangularRowChoice n) :
    (triangularRowWord c).length =
      (Finset.univ.filter fun k : Fin (n - 1) ↦ (c k).isSome).card := by
  rw [triangularRowWord_def, length_filterMap_eq_length_filter]
  have hfg : (fun k : Fin (n - 1) ↦ ((c k).map (triangularRowTransp k)).isSome) =
      fun k ↦ (c k).isSome := funext fun k ↦ Option.isSome_map
  rw [hfg]
  have hnodup : ((List.finRange (n - 1)).filter fun k : Fin (n - 1) ↦ (c k).isSome).Nodup :=
    (List.nodup_finRange (n - 1)).filter _
  rw [← List.toFinset_card_of_nodup hnodup]; congr 1; ext k; simp

end TriangularScheme

section AppendixA

/-- For all `k < n`, `(n - 1).choose k ≤ n ^ k`. -/
theorem choose_pred_le_pow (n k : ℕ) (hk : k < n) : Nat.choose (n - 1) k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (n - 1).choose (k + 1) ≤ (n - 1).choose (k + 1) * (k + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
      _ = (n - 1).choose k * (n - 1 - k) := Nat.choose_succ_right_eq (n - 1) k
      _ ≤ n ^ k * n := Nat.mul_le_mul (ih (by omega)) (by omega)
      _ = n ^ (k + 1) := (pow_succ n k).symm

/-- For all `k < n`, `(n - 1).choose k * n ^ (n - 1 - k) ≤ n ^ (n - 1)`. -/
theorem choose_pred_mul_pow_le (n k : ℕ) (hk : k < n) :
    Nat.choose (n - 1) k * n ^ (n - 1 - k) ≤ n ^ (n - 1) := by
  calc (n - 1).choose k * n ^ (n - 1 - k) ≤ n ^ k * n ^ (n - 1 - k) :=
        Nat.mul_le_mul_right _ (choose_pred_le_pow n k hk)
    _ = n ^ (k + (n - 1 - k)) := (pow_add n k (n - 1 - k)).symm
    _ = n ^ (n - 1) := by congr 1; omega

/-- For all `n : ℕ`, `(n + 1) ^ (n - 1) ≤ n ^ n`. -/
theorem pow_succ_pred_le_self_pow (n : ℕ) : (n + 1) ^ (n - 1) ≤ n ^ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rw [add_comm n 1, add_pow 1 n (n - 1), show n - 1 + 1 = n by omega]
    calc (∑ m ∈ Finset.range n, 1 ^ m * n ^ (n - 1 - m) * (n - 1).choose m) ≤
          ∑ _m ∈ Finset.range n, n ^ (n - 1) := Finset.sum_le_sum fun m hm ↦ by
            rw [one_pow, one_mul, mul_comm]
            exact choose_pred_mul_pow_le n m (Finset.mem_range.mp hm)
      _ = n * n ^ (n - 1) := by simp
      _ = n ^ n := by rw [← pow_succ', Nat.sub_add_cancel hpos]

/-- For all `5 ≤ n`, `n ^ (n / 2) < n! / 2`. -/
theorem half_factorial_gt_rpow_half (n : ℕ) (hn : 5 ≤ n) :
    (n : ℝ) ^ ((n : ℝ) / 2) < (n.factorial : ℝ) / 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 5 + d := ⟨n - 5, by omega⟩
  induction d with
  | zero =>
    have hsq : ((5 : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 < ((Nat.factorial 5 : ℝ) / 2) ^ 2 := by
      rw [← Real.rpow_natCast ((5 : ℝ) ^ ((5 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 5)]; norm_num [Nat.factorial]
    nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 5) ((5 : ℝ) / 2),
      show (0 : ℝ) ≤ (Nat.factorial 5 : ℝ) / 2 by positivity]
  | succ d ih =>
    set m := 5 + d
    have hmul : (m : ℝ) ^ ((m : ℝ) / 2) * ((m + 1 : ℕ) : ℝ) < ((m + 1).factorial : ℝ) / 2 := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((m + 1 : ℕ) : ℝ), mul_div_right_comm]
      exact mul_lt_mul_of_pos_right (ih (by omega)) (by positivity)
    suffices hstep : ((m + 1 : ℕ) : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) ≤
        (m : ℝ) ^ ((m : ℝ) / 2) * ((m + 1 : ℕ) : ℝ) by
      rw [show 5 + (d + 1) = m + 1 by omega]; exact lt_of_le_of_lt hstep hmul
    have hpow_real : ((m + 1 : ℕ) : ℝ) ^ (m - 1) ≤ (m : ℝ) ^ m := by
      exact_mod_cast pow_succ_pred_le_self_pow m
    have hsq_le : (((m + 1 : ℕ) : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2)) ^ 2 ≤
        ((m : ℝ) ^ ((m : ℝ) / 2) * ((m + 1 : ℕ) : ℝ)) ^ 2 := by
      have hlhs : (((m + 1 : ℕ) : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2)) ^ 2 =
          ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
          div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
      have hrhs : ((m : ℝ) ^ ((m : ℝ) / 2) * ((m + 1 : ℕ) : ℝ)) ^ 2 =
          (m : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _) 2, ← Real.rpow_mul (by positivity),
          Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
      have hsplit : ((m + 1 : ℕ) : ℝ) ^ (m + 1) =
          ((m + 1 : ℕ) : ℝ) ^ (m - 1) * ((m + 1 : ℕ) : ℝ) ^ 2 := by
        rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
      rw [hlhs, hrhs, hsplit]; exact mul_le_mul_of_nonneg_right hpow_real (sq_nonneg _)
    nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
      (((m + 1 : ℕ) : ℝ) / 2),
      show 0 ≤ (m : ℝ) ^ ((m : ℝ) / 2) * ((m + 1 : ℕ) : ℝ) by positivity]

/-- For all `5 ≤ n`, `n ^ (n / 2) < (n! + 1) / 2`. -/
theorem half_factorial_succ_gt_rpow_half (n : ℕ) (hn : 5 ≤ n) :
    (n : ℝ) ^ ((n : ℝ) / 2) < ((n.factorial + 1 : ℕ) : ℝ) / 2 := by
  have h := half_factorial_gt_rpow_half n hn; rw [Nat.cast_add, Nat.cast_one]; linarith

/-- For all `5 ≤ n`, `2 ≤ γ`, and `1 < b`, `(n / 2) log_b n < log_b ((γ - 1) n! + 1) - log_b γ`. -/
theorem logb_gamma_factorial_gt (n γ : ℕ) (hn : 5 ≤ n) (hγ : 2 ≤ γ) (b : ℝ) (hb : 1 < b) :
    ((n : ℝ) / 2) * Real.logb b (n : ℝ) <
      Real.logb b (((γ - 1) * n.factorial + 1 : ℕ) : ℝ) - Real.logb b (γ : ℝ) := by
  have h13 := half_factorial_gt_rpow_half n hn
  have h14 := half_factorial_succ_gt_rpow_half n hn
  have hrpow_pos : 0 < (n : ℝ) ^ ((n : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
  have hfac_gt : (n : ℝ) ^ ((n : ℝ) / 2) < (n.factorial : ℝ) := by linarith
  have hf_pos : (γ : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2) < (((γ - 1) * n.factorial + 1 : ℕ) : ℝ) := by
    have hdecomp : (((γ - 1) * n.factorial + 1 : ℕ) : ℝ) =
        ((n.factorial + 1 : ℕ) : ℝ) + ((γ - 2 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      exact_mod_cast (show (γ - 1) * n.factorial + 1 = (n.factorial + 1) + (γ - 2) * n.factorial by
        rw [show γ - 1 = 1 + (γ - 2) by omega, add_mul, one_mul]; omega)
    have hγ_decomp : (γ : ℝ) = 2 + ((γ - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show γ = 2 + (γ - 2) by omega)
    have hmul_le := mul_le_mul_of_nonneg_left (le_of_lt hfac_gt) (Nat.cast_nonneg (γ - 2))
    rw [hdecomp, hγ_decomp, add_mul]; linarith
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast (by omega : 0 < γ)
  have hdiv_lt : (n : ℝ) ^ ((n : ℝ) / 2) <
      (((γ - 1) * n.factorial + 1 : ℕ) : ℝ) / (γ : ℝ) := (lt_div_iff₀ hγ_pos).mpr (by linarith)
  have hlog := Real.logb_lt_logb hb hrpow_pos hdiv_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnum_ne : (((γ - 1) * n.factorial + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rwa [Real.logb_rpow_eq_mul_logb_of_pos hn_pos, Real.logb_div hnum_ne (ne_of_gt hγ_pos)] at hlog

end AppendixA

section ComplexityBounds

/-- Total bit capacity `n * n.choose 2 * ⌈log_2 (n!)⌉` of the `n × n.choose 2` hardware ROM. -/
def romBitCount (n : ℕ) : ℕ := n * n.choose 2 * Nat.clog 2 n.factorial

/-- Definitional unfolding of `romBitCount`. -/
theorem romBitCount_def (n : ℕ) : romBitCount n = n * n.choose 2 * Nat.clog 2 n.factorial := by rfl

/-- The ceiling binary logarithm `Nat.clog 2 n.factorial` is at most `n * Nat.clog 2 n`. -/
theorem clog_two_factorial_le (n : ℕ) : Nat.clog 2 n.factorial ≤ n * Nat.clog 2 n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · refine Nat.clog_le_of_le_pow (le_trans (Nat.factorial_le_pow n) ?_)
    have hn_le : n ≤ 2 ^ Nat.clog 2 n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
    calc n ^ n ≤ (2 ^ Nat.clog 2 n) ^ n := Nat.pow_le_pow_left hn_le n
      _ = 2 ^ (n * Nat.clog 2 n) := by rw [← pow_mul, mul_comm]

/-- The hardware ROM bit count satisfies `romBitCount n ≤ n ^ 2 * n.choose 2 * Nat.clog 2 n`. -/
theorem romBitCount_le (n : ℕ) : romBitCount n ≤ n ^ 2 * n.choose 2 * Nat.clog 2 n := by
  calc romBitCount n ≤ n * n.choose 2 * (n * Nat.clog 2 n) :=
        Nat.mul_le_mul_left _ (clog_two_factorial_le n)
    _ = n ^ 2 * n.choose 2 * Nat.clog 2 n := by ring

/-- Predicate that a list `w : List G` is a generator word over `H : Finset G` evaluating to `g`. -/
def IsGenWordFor {G : Type*} [Group G] (H : Finset G) (g : G) (w : List G) : Prop :=
  (∀ x ∈ w, x ∈ H) ∧ w.prod = g

/-- Definitional unfolding of `IsGenWordFor`. -/
theorem isGenWordFor_def {G : Type*} [Group G] (H : Finset G) (g : G) (w : List G) :
    IsGenWordFor H g w = ((∀ x ∈ w, x ∈ H) ∧ w.prod = g) := by rfl

@[simp, grind =]
theorem isGenWordFor_iff {G : Type*} [Group G] {H : Finset G} {g : G} {w : List G} :
    IsGenWordFor H g w ↔ (∀ x ∈ w, x ∈ H) ∧ w.prod = g := by rfl

private lemma exists_genWord_of_closure_top {G : Type*} [Group G] [Finite G] (H : Finset G)
    (hgen : Subgroup.closure (H : Set G) = ⊤) (g : G) :
    ∃ w : List G, IsGenWordFor H g w := by
  let _ := Fintype.ofFinite G
  have hg : g ∈ Subgroup.closure (H : Set G) := hgen ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    exact ⟨[x], fun y hy ↦ (List.mem_singleton.mp hy) ▸ Finset.mem_coe.mp hx, List.prod_singleton⟩
  | one => exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), List.prod_nil⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨wx, hwx, rfl⟩ := ihx; obtain ⟨wy, hwy, rfl⟩ := ihy
    exact ⟨wx ++ wy, fun z hz ↦ (List.mem_append.mp hz).elim (hwx z) (hwy z), List.prod_append⟩
  | inv x _ ihx =>
    obtain ⟨wx, hwx, rfl⟩ := ihx
    have hcard_pos : 1 ≤ Fintype.card G := Fintype.card_pos
    let invLetter (a : G) : List G := List.replicate (Fintype.card G - 1) a
    have hinv_prod : ∀ a : G, (invLetter a).prod = a⁻¹ := fun a ↦ by
      rw [List.prod_replicate, eq_inv_iff_mul_eq_one, ← pow_succ,
        show Fintype.card G - 1 + 1 = Fintype.card G by omega, pow_card_eq_one]
    have hlist_inv : ∀ u : List G, (∀ y ∈ u, y ∈ H) →
        ∃ v : List G, (∀ y ∈ v, y ∈ H) ∧ v.prod = u.prod⁻¹ := by
      intro u; induction u with
      | nil => exact fun _ ↦ ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), by simp⟩
      | cons a u ihu =>
        intro hu; obtain ⟨v, hvH, hvprod⟩ := ihu (fun y hy ↦ hu y (List.mem_cons_of_mem a hy))
        refine ⟨v ++ invLetter a, fun y hy ↦ ?_, ?_⟩
        · exact (List.mem_append.mp hy).elim (hvH y)
            (fun hya ↦ (List.mem_replicate.mp hya).2 ▸ hu a List.mem_cons_self)
        · rw [List.prod_append, hvprod, hinv_prod, List.prod_cons, mul_inv_rev]
    exact hlist_inv wx hwx

/-- Minimum generator word length over `H : Finset G` required to represent `g : G`. -/
noncomputable def minGenWordLength {G : Type*} [Group G] (H : Finset G) (g : G) : ℕ :=
  sInf {k : ℕ | ∃ w : List G, IsGenWordFor H g w ∧ w.length = k}

/-- Definitional unfolding of `minGenWordLength`. -/
theorem minGenWordLength_def {G : Type*} [Group G] (H : Finset G) (g : G) :
    minGenWordLength H g = sInf {k : ℕ | ∃ w : List G, IsGenWordFor H g w ∧ w.length = k} := by rfl

/-- Maximum over `g : G` of `minGenWordLength H g`. -/
noncomputable def maxGenWordLength {G : Type*} [Group G] [Fintype G] (H : Finset G) : ℕ :=
  Finset.univ.sup (minGenWordLength H)

/-- Definitional unfolding of `maxGenWordLength`. -/
theorem maxGenWordLength_def {G : Type*} [Group G] [Fintype G] (H : Finset G) :
    maxGenWordLength H = Finset.univ.sup (minGenWordLength H) := by rfl

/-- When `H` generates a finite group `G`, every `g : G` is represented by a word over `H` of
length `≤ maxGenWordLength H`. -/
theorem exists_genWord_le_maxGenWordLength {G : Type*} [Group G] [Fintype G] (H : Finset G)
    (hgen : Subgroup.closure (H : Set G) = ⊤) (g : G) :
    ∃ w : List G, IsGenWordFor H g w ∧ w.length ≤ maxGenWordLength H := by
  obtain ⟨w₀, hw₀⟩ := exists_genWord_of_closure_top H hgen g
  obtain ⟨w, hw, hlen⟩ := Nat.sInf_mem (⟨w₀.length, w₀, hw₀, rfl⟩ :
    {k : ℕ | ∃ w : List G, IsGenWordFor H g w ∧ w.length = k}.Nonempty)
  exact ⟨w, hw, by
    rw [hlen, ← minGenWordLength_def, maxGenWordLength_def]
    exact Finset.le_sup (f := minGenWordLength H) (Finset.mem_univ g)⟩

/-- Word-counting sphere bound: if every element of `G` is a product of at most `l_max` elements
of `H : Finset G`, then `|G| ≤ ∑_{k=0}^{l_max} |H|^k`. -/
theorem card_group_le_geom_sum {G : Type*} [Group G] [Fintype G] (H : Finset G) (l_max : ℕ)
    (hcover : ∀ g : G, ∃ w : List G, (∀ x ∈ w, x ∈ H) ∧ w.length ≤ l_max ∧ w.prod = g) :
    Fintype.card G ≤ ∑ k ∈ Finset.range (l_max + 1), H.card ^ k := by
  classical
  let WordBound := Σ k : Fin (l_max + 1), (Fin k.val → H)
  let evalWord : WordBound → G := fun ⟨k, f⟩ ↦ (List.ofFn fun i : Fin k.val ↦ (f i).1).prod
  have hsurj : Function.Surjective evalWord := fun g ↦ by
    obtain ⟨w, hwH, hwlen, rfl⟩ := hcover g
    exact ⟨⟨⟨w.length, Nat.lt_succ_of_le hwlen⟩, fun i ↦ ⟨w[i.val], hwH _ (List.getElem_mem _)⟩⟩,
      congrArg List.prod List.ofFn_getElem⟩
  have hcard : Fintype.card WordBound = ∑ k ∈ Finset.range (l_max + 1), H.card ^ k := by
    simp only [WordBound, Fintype.card_sigma, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range]
  rw [← hcard]; exact Fintype.card_le_of_surjective evalWord hsurj

/-- Geometric-series sphere bound: for `2 ≤ γ = H.card`,
`Fintype.card G * (γ - 1) ≤ γ ^ (l_max + 1) - 1`. -/
theorem card_group_mul_pred_le_pow_sub_one {G : Type*} [Group G] [Fintype G] (H : Finset G)
    (l_max : ℕ) (hγ : 2 ≤ H.card)
    (hcover : ∀ g : G, ∃ w : List G, (∀ x ∈ w, x ∈ H) ∧ w.length ≤ l_max ∧ w.prod = g) :
    Fintype.card G * (H.card - 1) ≤ H.card ^ (l_max + 1) - 1 :=
  (Nat.mul_le_mul_right _ (card_group_le_geom_sum H l_max hcover)).trans_eq
    (geom_sum_mul_of_one_le (by omega : 1 ≤ H.card) (l_max + 1))

private lemma logb_pos_of_gt_one {b x : ℝ} (hb : 1 < b) (hx : 1 < x) : 0 < Real.logb b x := by
  simpa [Real.logb_one] using Real.logb_lt_logb hb zero_lt_one hx

/-- Logarithmic diameter lower bound: for `2 ≤ γ = H.card` and `1 < b`,
`(log_b ((γ - 1) |G| + 1) - log_b γ) / log_b γ ≤ l_max`. -/
theorem logb_lower_bound_lmax {G : Type*} [Group G] [Fintype G] (H : Finset G) (l_max : ℕ)
    (hγ : 2 ≤ H.card) {b : ℝ} (hb : 1 < b)
    (hcover : ∀ g : G, ∃ w : List G, (∀ x ∈ w, x ∈ H) ∧ w.length ≤ l_max ∧ w.prod = g) :
    (Real.logb b (((H.card - 1) * Fintype.card G + 1 : ℕ) : ℝ) - Real.logb b (H.card : ℝ)) /
        Real.logb b (H.card : ℝ) ≤ (l_max : ℝ) := by
  have hid := card_group_mul_pred_le_pow_sub_one H l_max hγ hcover
  have hpow_pos : 1 ≤ H.card ^ (l_max + 1) := Nat.one_le_pow _ _ (by omega)
  have hreal_le : (((H.card - 1) * Fintype.card G + 1 : ℕ) : ℝ) ≤ (H.card : ℝ) ^ (l_max + 1) := by
    exact_mod_cast (show (H.card - 1) * Fintype.card G + 1 ≤ H.card ^ (l_max + 1) by
      rw [mul_comm]; omega)
  have hlog_le : Real.logb b (((H.card - 1) * Fintype.card G + 1 : ℕ) : ℝ) ≤
      Real.logb b ((H.card : ℝ) ^ (l_max + 1)) := by
    rcases lt_or_eq_of_le hreal_le with hlt | heq
    · exact le_of_lt (Real.logb_lt_logb hb (by positivity) hlt)
    · rw [heq]
  have hγ_pos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast (by omega : 0 < H.card)
  have hlog_γ_pos :=
    logb_pos_of_gt_one hb (by exact_mod_cast (by omega : 1 < H.card) : (1 : ℝ) < (H.card : ℝ))
  have hl1 : ((l_max + 1 : ℕ) : ℝ) = (l_max : ℝ) + 1 := by push_cast; rfl
  rw [← Real.rpow_natCast (H.card : ℝ) (l_max + 1),
    Real.logb_rpow_eq_mul_logb_of_pos hγ_pos, hl1] at hlog_le
  rw [div_le_iff₀ hlog_γ_pos]; linarith

private lemma two_le_card_of_generates_perm {n : ℕ} (hn : 3 ≤ n)
    (H : Finset (Equiv.Perm (Fin n))) (l_max : ℕ)
    (hcover : ∀ σ : Equiv.Perm (Fin n),
      ∃ w : List (Equiv.Perm (Fin n)), (∀ x ∈ w, x ∈ H) ∧ w.length ≤ l_max ∧ w.prod = σ) :
    2 ≤ H.card := by
  classical
  by_contra hlt2
  rcases Finset.card_le_one_iff_subset_singleton.mp (by omega : H.card ≤ 1) with ⟨g₀, hg₀⟩
  have hpow : ∀ σ : Equiv.Perm (Fin n), ∃ m : ℕ, σ = g₀ ^ m := fun σ ↦ by
    obtain ⟨w, hwH, _, rfl⟩ := hcover σ
    have hrep : w = List.replicate w.length g₀ :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ Finset.mem_singleton.mp (hg₀ (hwH x hx))⟩
    exact ⟨w.length, by conv_lhs => rw [hrep]; rw [List.prod_replicate]⟩
  let s01 : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  let s12 : Equiv.Perm (Fin n) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  obtain ⟨m₁, hm₁⟩ := hpow s01; obtain ⟨m₂, hm₂⟩ := hpow s12
  have hcomm : s01 * s12 = s12 * s01 := by rw [hm₁, hm₂, ← pow_add, ← pow_add, add_comm]
  have hval := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ ⟨0, by omega⟩).val) hcomm
  simp [s01, s12, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff] at hval

/-- Strict symmetric-group diameter lower bound: for `5 ≤ n`, `2 ≤ γ = H.card`, and `1 < b`,
`(n * log_b n) / (2 * log_b γ) < l_max`. -/
theorem perm_lmax_gt_div_two_logb {n : ℕ} (hn : 5 ≤ n) (H : Finset (Equiv.Perm (Fin n)))
    (l_max : ℕ) (hγ : 2 ≤ H.card) {b : ℝ} (hb : 1 < b)
    (hcover : ∀ σ : Equiv.Perm (Fin n),
      ∃ w : List (Equiv.Perm (Fin n)), (∀ x ∈ w, x ∈ H) ∧ w.length ≤ l_max ∧ w.prod = σ) :
    ((n : ℝ) * Real.logb b (n : ℝ)) / (2 * Real.logb b (H.card : ℝ)) < (l_max : ℝ) := by
  have hlb := logb_lower_bound_lmax H l_max hγ hb hcover
  rw [Fintype.card_perm, Fintype.card_fin] at hlb
  have happ := logb_gamma_factorial_gt n H.card hn hγ b hb
  have hlog_γ_pos :=
    logb_pos_of_gt_one hb (by exact_mod_cast (by omega : 1 < H.card) : (1 : ℝ) < (H.card : ℝ))
  rw [show ((n : ℝ) * Real.logb b (n : ℝ)) / (2 * Real.logb b (H.card : ℝ)) =
      (((n : ℝ) / 2) * Real.logb b (n : ℝ)) / Real.logb b (H.card : ℝ) by ring]
  exact lt_of_lt_of_le (div_lt_div_of_pos_right happ hlog_γ_pos) hlb

/-- Transposition-count diameter bound (`γ = n.choose 2`, `5 ≤ n`): `(n : ℝ) / 4 < l_max`. -/
theorem perm_transp_lmax_gt_quarter {n : ℕ} (hn : 5 ≤ n) (H : Finset (Equiv.Perm (Fin n)))
    (l_max : ℕ) (hγ : H.card = n.choose 2)
    (hcover : ∀ σ : Equiv.Perm (Fin n),
      ∃ w : List (Equiv.Perm (Fin n)), (∀ x ∈ w, x ∈ H) ∧ w.length ≤ l_max ∧ w.prod = σ) :
    (n : ℝ) / 4 < (l_max : ℝ) := by
  have hγ2 : 2 ≤ H.card := by
    rw [hγ]; have hle : (5 : ℕ).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hn
    change 10 ≤ n.choose 2 at hle; omega
  have hmain := perm_lmax_gt_div_two_logb hn H l_max hγ2 (b := 2) (by norm_num) hcover
  have hchoose_lt : n.choose 2 < n ^ 2 := by
    rw [Nat.choose_two_right, pow_two]
    have hmul : n * (n - 1) < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have hγ_pos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast (by omega : 0 < H.card)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hb2 : (1 : ℝ) < 2 := by norm_num
  have hlog_n_pos := logb_pos_of_gt_one hb2 (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
  have hlog_γ_pos :=
    logb_pos_of_gt_one hb2 (by exact_mod_cast (by omega : 1 < H.card) : (1 : ℝ) < (H.card : ℝ))
  have hlog_lt : Real.logb 2 (H.card : ℝ) < 2 * Real.logb 2 (n : ℝ) := by
    have hlt_r : (H.card : ℝ) < (n : ℝ) ^ (2 : ℝ) := by
      rw [hγ, Real.rpow_two]; exact_mod_cast hchoose_lt
    have hl := Real.logb_lt_logb hb2 hγ_pos hlt_r
    rwa [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hl
  have hq_lt : (n : ℝ) / 4 <
      ((n : ℝ) * Real.logb 2 (n : ℝ)) / (2 * Real.logb 2 (H.card : ℝ)) := by
    have hq_eq : (n : ℝ) / 4 =
        ((n : ℝ) * Real.logb 2 (n : ℝ)) / (2 * (2 * Real.logb 2 (n : ℝ))) := by
      have := ne_of_gt hlog_n_pos; field_simp; ring
    rw [hq_eq]
    exact div_lt_div_of_pos_left (mul_pos hn_pos hlog_n_pos) (by positivity) (by linarith)
  exact lt_trans hq_lt hmain

/-- Sublinear diameter generator lower bound (`5 ≤ n`, `1 < b`): if `l_max ≤ √n log_b n`, then
`b ^ (√n / 2) < H.card`. -/
theorem perm_sublinear_gamma_gt_rpow {n : ℕ} (hn : 5 ≤ n) (H : Finset (Equiv.Perm (Fin n)))
    (l_max : ℕ) {b : ℝ} (hb : 1 < b)
    (hcover : ∀ σ : Equiv.Perm (Fin n),
      ∃ w : List (Equiv.Perm (Fin n)), (∀ x ∈ w, x ∈ H) ∧ w.length ≤ l_max ∧ w.prod = σ)
    (hsub : (l_max : ℝ) ≤ Real.sqrt (n : ℝ) * Real.logb b (n : ℝ)) :
    b ^ (Real.sqrt (n : ℝ) / 2) < (H.card : ℝ) := by
  have hγ2 : 2 ≤ H.card := two_le_card_of_generates_perm (by omega) H l_max hcover
  have hmain := lt_of_lt_of_le (perm_lmax_gt_div_two_logb hn H l_max hγ2 hb hcover) hsub
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hγ_pos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast (by omega : 0 < H.card)
  have hlog_n_pos := logb_pos_of_gt_one hb (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n)
  have hlog_γ_pos :=
    logb_pos_of_gt_one hb (by exact_mod_cast (by omega : 1 < H.card) : (1 : ℝ) < (H.card : ℝ))
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hmul : (n : ℝ) * Real.logb b (n : ℝ) <
      Real.sqrt (n : ℝ) * Real.logb b (n : ℝ) * (2 * Real.logb b (H.card : ℝ)) :=
    (div_lt_iff₀ (by positivity)).mp hmain
  have hlog_gt : Real.sqrt (n : ℝ) / 2 < Real.logb b (H.card : ℝ) := by
    have hcancel : (n : ℝ) < Real.sqrt (n : ℝ) * (2 * Real.logb b (H.card : ℝ)) :=
      lt_of_mul_lt_mul_right (by linarith : (n : ℝ) * Real.logb b (n : ℝ) <
        (Real.sqrt (n : ℝ) * (2 * Real.logb b (H.card : ℝ))) * Real.logb b (n : ℝ))
        (le_of_lt hlog_n_pos)
    conv_lhs at hcancel => rw [← Real.mul_self_sqrt (le_of_lt hn_pos)]
    linarith [lt_of_mul_lt_mul_left hcancel (le_of_lt hsqrt_pos)]
  have hrpow := (Real.rpow_lt_rpow_left_iff hb).mpr hlog_gt
  rwa [Real.rpow_logb (by positivity) (ne_of_gt hb) hγ_pos] at hrpow

/-- Diameter bound specialized directly to `maxGenWordLength H` for any generating set `H` of
`Equiv.Perm (Fin n)` (`5 ≤ n`, `1 < b`). -/
theorem perm_maxGenWordLength_gt_div_two_logb {n : ℕ} (hn : 5 ≤ n)
    (H : Finset (Equiv.Perm (Fin n))) (hgen : Subgroup.closure (H : Set (Equiv.Perm (Fin n))) = ⊤)
    {b : ℝ} (hb : 1 < b) :
    ((n : ℝ) * Real.logb b (n : ℝ)) / (2 * Real.logb b (H.card : ℝ)) <
      (maxGenWordLength H : ℝ) := by
  have hcover : ∀ σ : Equiv.Perm (Fin n),
      ∃ w : List (Equiv.Perm (Fin n)),
        (∀ x ∈ w, x ∈ H) ∧ w.length ≤ maxGenWordLength H ∧ w.prod = σ := fun σ ↦ by
    obtain ⟨w, ⟨hwH, hwprod⟩, hwlen⟩ := exists_genWord_le_maxGenWordLength H hgen σ
    exact ⟨w, hwH, hwlen, hwprod⟩
  exact perm_lmax_gt_div_two_logb hn H (maxGenWordLength H)
    (two_le_card_of_generates_perm (by omega) H (maxGenWordLength H) hcover) hb hcover

/-- Enclosure `11 < √17 ln 17 < 12` giving `⌊√17 ln 17⌋ = 11` and `⌈√17 ln 17⌉ = 12`. -/
theorem sqrt_seventeen_mul_log_bounds :
    11 < Real.sqrt 17 * Real.log 17 ∧ Real.sqrt 17 * Real.log 17 < 12 := by
  have hexp_gt : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_lt : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlog_ub : Real.log 17 < 20 / 7 := by
    have hp1 : (17 : ℝ) ^ 7 < (271 / 100 : ℝ) ^ 20 := by norm_num
    have hp2 : (271 / 100 : ℝ) ^ 20 < (Real.exp 1) ^ 20 :=
      pow_lt_pow_left₀ hexp_gt (by norm_num) (by norm_num)
    have hp3 : (17 : ℝ) ^ 7 < Real.exp 20 := by simpa [← Real.exp_nat_mul] using lt_trans hp1 hp2
    have hlog := Real.log_lt_log (by positivity) hp3
    rw [Real.log_pow, Real.log_exp] at hlog; norm_num at hlog; linarith
  have hlog_lb : (14 / 5 : ℝ) < Real.log 17 := by
    have hp1 : (Real.exp 1) ^ 14 < (272 / 100 : ℝ) ^ 14 :=
      pow_lt_pow_left₀ hexp_lt (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have hp2 : (272 / 100 : ℝ) ^ 14 < (17 : ℝ) ^ 5 := by norm_num
    have hp3 : Real.exp 14 < (17 : ℝ) ^ 5 := by simpa [← Real.exp_nat_mul] using lt_trans hp1 hp2
    have hlog := Real.log_lt_log (Real.exp_pos 14) hp3
    rw [Real.log_exp, Real.log_pow] at hlog; norm_num at hlog; linarith
  have hsqrt_sq : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have hlog_pos : 0 < Real.log 17 := by linarith
  refine ⟨?_, ?_⟩
  · have hsq : (11 : ℝ) ^ 2 < (Real.sqrt 17 * Real.log 17) ^ 2 := by
      rw [mul_pow, hsqrt_sq]
      linarith [pow_lt_pow_left₀ hlog_lb (by norm_num) (by norm_num : 2 ≠ 0)]
    nlinarith
  · have hsq : (Real.sqrt 17 * Real.log 17) ^ 2 < (12 : ℝ) ^ 2 := by
      rw [mul_pow, hsqrt_sq]
      linarith [pow_lt_pow_left₀ hlog_ub (le_of_lt hlog_pos) (by norm_num : 2 ≠ 0)]
    nlinarith

/-- At `n = 17`, `21` is the least integer `γ ≥ 2` satisfying `17! * (γ - 1) ≤ γ ^ 12 - 1`
(`l_max ≤ ⌊√17 ln 17⌋ = 11`), so any generating set `H` of `Equiv.Perm (Fin 17)` presenting all
permutations in `≤ √17 ln 17` steps satisfies `21 ≤ H.card`. -/
theorem fig14_seventeen_gamma_ge_twentyOne :
    ((Nat.factorial 17) * (21 - 1) ≤ 21 ^ 12 - 1 ∧
      ∀ γ : ℕ, 2 ≤ γ → γ < 21 → ¬ ((Nat.factorial 17) * (γ - 1) ≤ γ ^ 12 - 1)) ∧
      ∀ (H : Finset (Equiv.Perm (Fin 17))) (l_max : ℕ),
        (∀ σ : Equiv.Perm (Fin 17),
          ∃ w : List (Equiv.Perm (Fin 17)), (∀ x ∈ w, x ∈ H) ∧ w.length ≤ l_max ∧ w.prod = σ) →
        (l_max : ℝ) ≤ Real.sqrt 17 * Real.log 17 → 21 ≤ H.card := by
  have h21 : Nat.factorial 17 * (21 - 1) ≤ 21 ^ 12 - 1 := by decide
  have hlt21 : ∀ γ ∈ Finset.Ico 2 21, ¬ (Nat.factorial 17 * (γ - 1) ≤ γ ^ 12 - 1) := by decide
  refine ⟨⟨h21, fun γ h2 hlt ↦ hlt21 γ (Finset.mem_Ico.mpr ⟨h2, hlt⟩)⟩, ?_⟩
  intro H l_max hcover hsub
  have hγ2 : 2 ≤ H.card := two_le_card_of_generates_perm (by norm_num) H l_max hcover
  have hl_nat : l_max < 12 := by exact_mod_cast lt_of_le_of_lt hsub sqrt_seventeen_mul_log_bounds.2
  have hid := card_group_mul_pred_le_pow_sub_one H l_max hγ2 hcover
  rw [Fintype.card_perm, Fintype.card_fin] at hid
  have hpow_le : H.card ^ (l_max + 1) - 1 ≤ H.card ^ 12 - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega)) 1
  by_contra hlt
  exact hlt21 H.card (Finset.mem_Ico.mpr ⟨hγ2, by omega⟩) (le_trans hid hpow_le)

/-- Discrepancy witness for `⌈√n ln n⌉` and `n = 2`: at `n = 17` the ceiling exponent `13` holds
already at `γ = 17 < 21` (and fails at `16`), while at `n = 2`, `√2 ln 2 < 1` forces `l_max = 0`
(where `1 < 2!` even at `γ = 1`). -/
theorem fig14_ceil_and_two_discrepancy :
    (Nat.factorial 17 * (17 - 1) ≤ 17 ^ 13 - 1 ∧
      ¬ (Nat.factorial 17 * (16 - 1) ≤ 16 ^ 13 - 1)) ∧
      Real.sqrt 2 * Real.log 2 < 1 := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  have hlog : Real.log 2 < 7 / 10 := by
    have hexp_gt : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hp1 : (2 : ℝ) ^ 10 < (271 / 100 : ℝ) ^ 7 := by norm_num
    have hp2 : (271 / 100 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ hexp_gt (by norm_num) (by norm_num)
    have hp3 : (2 : ℝ) ^ 10 < Real.exp 7 := by
      simpa [← Real.exp_nat_mul] using lt_trans hp1 hp2
    have hl := Real.log_lt_log (by positivity) hp3
    rw [Real.log_pow, Real.log_exp] at hl
    norm_num at hl
    linarith
  have hsqrt : Real.sqrt 2 < 142 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 142 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2),
    Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Discrepancy witness for the transposition count at `n = 5`: `5.choose 2 = 10` rather than
`5 / 2`. -/
theorem transp_count_five_discrepancy :
    Nat.choose 5 2 = 10 ∧ ((5 : ℝ) / 2) ≠ (Nat.choose 5 2 : ℝ) := by
  have h10 : Nat.choose 5 2 = 10 := by decide
  refine ⟨h10, ?_⟩
  rw [h10]
  norm_num

/-- At `n = 17` and `γ = 20`, the asymptotic estimate `e ^ (√17 / 2) < γ` holds strictly while the
exact sphere inequality `17! * (γ - 1) ≤ γ ^ 12 - 1` fails, showing that `e ^ (√n / 2) < γ` is
necessary but not sufficient. -/
theorem fig15_estimated_bound_not_sufficient :
    Real.exp (Real.sqrt 17 / 2) < 20 ∧ ¬ (Nat.factorial 17 * (20 - 1) ≤ 20 ^ 12 - 1) := by
  refine ⟨?_, by decide⟩
  have hsqrt : Real.sqrt 17 < 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hexp_lt : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hp1 : Real.exp (Real.sqrt 17) < Real.exp 5 := Real.exp_lt_exp.mpr hsqrt
  have hp2 : Real.exp 5 < (272 / 100 : ℝ) ^ 5 := by
    simpa [← Real.exp_nat_mul] using
      pow_lt_pow_left₀ hexp_lt (le_of_lt (Real.exp_pos 1)) (by norm_num : 5 ≠ 0)
  have hp3 : (Real.exp (Real.sqrt 17 / 2)) ^ 2 < (20 : ℝ) ^ 2 := by
    have hsq : (Real.exp (Real.sqrt 17 / 2)) ^ 2 = Real.exp (Real.sqrt 17) := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hsq]; linarith [show (272 / 100 : ℝ) ^ 5 < (20 : ℝ) ^ 2 by norm_num]
  nlinarith [Real.exp_pos (Real.sqrt 17 / 2)]

/-- If `G₁ ⊂ G₂` are non-identity generating subsets of `Equiv.Perm (Fin n)` (`1 ∉ G₂`), there
exists `σ ∈ G₂ \ G₁` representable in length `1` over `G₂` (`minGenWordLength G₂ σ = 1`) that
requires length `≥ 2` over `G₁` (`2 ≤ minGenWordLength G₁ σ`). -/
theorem strict_superset_shorter_presentation {n : ℕ}
    (G₁ G₂ : Finset (Equiv.Perm (Fin n))) (hss : G₁ ⊂ G₂)
    (hgen₁ : Subgroup.closure (G₁ : Set (Equiv.Perm (Fin n))) = ⊤)
    (h1 : (1 : Equiv.Perm (Fin n)) ∉ G₂) :
    ∃ σ ∈ G₂, σ ∉ G₁ ∧ minGenWordLength G₂ σ = 1 ∧ 2 ≤ minGenWordLength G₁ σ := by
  obtain ⟨σ, hσ₂, hσ₁⟩ := Finset.exists_of_ssubset hss
  have hσ_ne1 : σ ≠ 1 := fun heq ↦ h1 (heq ▸ hσ₂)
  refine ⟨σ, hσ₂, hσ₁, ?_, ?_⟩
  · have hmem1 :
        1 ∈ {k : ℕ | ∃ w : List (Equiv.Perm (Fin n)), IsGenWordFor G₂ σ w ∧ w.length = k} :=
      ⟨[σ], ⟨fun x hx ↦ (List.mem_singleton.mp hx) ▸ hσ₂, List.prod_singleton⟩, rfl⟩
    have hle1 : minGenWordLength G₂ σ ≤ 1 := Nat.sInf_le hmem1
    have hge1 : 1 ≤ minGenWordLength G₂ σ := by
      refine le_csInf ⟨1, hmem1⟩ fun k ⟨w, ⟨_, hwprod⟩, hlen⟩ ↦ ?_
      subst hlen; cases w with | nil => exact absurd hwprod.symm hσ_ne1 | cons _ _ => simp
    omega
  · obtain ⟨w₀, hw₀⟩ := exists_genWord_of_closure_top G₁ hgen₁ σ
    refine le_csInf ⟨w₀.length, w₀, hw₀, rfl⟩ fun k ⟨w, ⟨hwG₁, hwprod⟩, hlen⟩ ↦ ?_
    subst hlen; match w with
    | [] => exact absurd hwprod.symm hσ_ne1
    | [x] =>
      have hxσ : x = σ := by simpa using hwprod
      exact absurd (hxσ ▸ hwG₁ x List.mem_cons_self) hσ₁
    | _ :: _ :: _ => simp

end ComplexityBounds

end Papers.arxiv_2311_16347
