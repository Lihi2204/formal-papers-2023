module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max von Hippel, Panagiotis Manolios,
   Kenneth L. McMillan, Cristina Nita-Rotaru, Lenore Zuck, "A Case Study in Analytic Protocol
   Analysis in ACL2", arXiv:2311.08855, https://arxiv.org/abs/2311.08855, DOI:
   https://doi.org/10.4204/EPTCS.393.6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2311_08855.Defs
import Mathlib.Data.Nat.Choose.Sum

/-!
# Binomial Proof of Exponential Decay (`arXiv:2311.08855`)

Formalization of the binomial proof strategy for $\lim_{n \to \infty} \alpha^n = 0$ over `ℚ`
(and its density extension to `ℝ`) from *A Case Study in Analytic Protocol Analysis in ACL2*
(`arXiv:2311.08855`), proved under standard Lean axioms:

1. **Manual half-step proof** ($0 \leq \alpha \leq 1/2 \implies \lim_{n \to \infty} \alpha^n = 0$):
   elementary bounds `n < 2 ^ n`, `1 / 2 ^ n < 1 / n`, `1 / ε.den ≤ ε`, `α ^ d ≤ 1 / 2 ^ d`,
   `α ^ y ≤ x / y`, and `ratPow_seqLimit_zero_half_manual`.
2. **Semi-automatic half-step proof**: recursive power-of-two search `mu b q` with well-founded
   termination measure `(q + 1) - b`, cutoff `semiAutoDelta ε = mu 0 ε.den`, and
   `ratPow_seqLimit_zero_half_semiAuto`.
3. **Binomial squeeze and density extension**: repaired fraction inequality
   `div_le_self_div_one_add` (together with `div_le_self_div_one_add_counterexample`), explicit
   binomial expansion list `binomialExpansionList` with sum identity `sum_binomialExpansionList`,
   `2 * n ^ n ≤ (1 + n) ^ n`, `α ^ α.num.natAbs ≤ 1 / 2`, the full rational limit
   `ratPow_seqLimit_zero_binom`, and the rational-to-real density extension
   `pow_seqLimit_zero_of_rat_density`.

## Main declarations

* `Papers.arxiv_2311_08855.nat_lt_two_pow`,
  `Papers.arxiv_2311_08855.one_div_two_pow_lt_one_div`,
  `Papers.arxiv_2311_08855.one_div_den_le`, `Papers.arxiv_2311_08855.pow_le_one_div_two_pow`,
  `Papers.arxiv_2311_08855.pow_den_le_of_le_half`,
  `Papers.arxiv_2311_08855.ratPow_seqLimit_zero_half_manual`
* `Papers.arxiv_2311_08855.mu`, `Papers.arxiv_2311_08855.semiAutoDelta`,
  `Papers.arxiv_2311_08855.lt_two_pow_mu`, `Papers.arxiv_2311_08855.one_div_two_pow_mu_lt`,
  `Papers.arxiv_2311_08855.one_div_two_pow_semiAutoDelta_lt`,
  `Papers.arxiv_2311_08855.pow_antitone_of_pos_lt_one`,
  `Papers.arxiv_2311_08855.one_div_two_pow_lt_of_gt_semiAutoDelta`,
  `Papers.arxiv_2311_08855.lt_of_div_lt_one`, `Papers.arxiv_2311_08855.div_le_div_of_le`,
  `Papers.arxiv_2311_08855.pow_lt_of_semiAutoDelta_le`,
  `Papers.arxiv_2311_08855.ratPow_seqLimit_zero_half_semiAuto`
* `Papers.arxiv_2311_08855.div_le_self_div_one_add`,
  `Papers.arxiv_2311_08855.div_le_self_div_one_add_counterexample`,
  `Papers.arxiv_2311_08855.binomialExpansionList`,
  `Papers.arxiv_2311_08855.sum_binomialExpansionList`,
  `Papers.arxiv_2311_08855.two_mul_pow_self_le_one_add_pow`,
  `Papers.arxiv_2311_08855.pow_num_le_half`,
  `Papers.arxiv_2311_08855.ratPow_seqLimit_zero_binom`,
  `Papers.arxiv_2311_08855.pow_seqLimit_zero_of_rat_density`

## Source correspondence

* `sections/rational.tex`:
  - Subsection 3.2.1: manual half-step Lemmas BM1–BM2.
  - Subsection 3.2.2: `mu`, `d`, and Lemmas BA1–BA8.
  - Subsection 3.2.3: Lemmas BB1–BB7 and Theorem 1 via the binomial proof.
  - Subsection 3.3: rational-to-real density remark.
* See `README.md` (`## Formalization Notes`) for notes on Lemma BB1 and Lemma BB7.
-/

@[expose] public section

namespace Papers.arxiv_2311_08855

/-! ### Manual half-step proof -/

/-- Every natural number `n` is strictly less than `2 ^ n`. -/
theorem nat_lt_two_pow (n : ℕ) : n < 2 ^ n :=
  Nat.lt_two_pow_self

/-- For every positive natural number `n`, `1 / 2 ^ n < 1 / n` over `ℚ`. -/
theorem one_div_two_pow_lt_one_div {n : ℕ} (hn : 0 < n) :
    (1 : ℚ) / (2 ^ n : ℚ) < 1 / (n : ℚ) := by
  have hlt : (n : ℚ) < (2 ^ n : ℚ) := by exact_mod_cast nat_lt_two_pow n
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  exact one_div_lt_one_div_of_lt hn_pos hlt

/-- For every positive rational `ε`, the reciprocal of its denominator is at most `ε`. -/
theorem one_div_den_le {ε : ℚ} (hε : 0 < ε) :
    (1 : ℚ) / (ε.den : ℚ) ≤ ε := by
  have hden_pos : (0 : ℚ) < (ε.den : ℚ) := Nat.cast_pos.mpr ε.pos
  have hnum_pos : 0 < ε.num := Rat.num_pos.mpr hε
  have hnum_le : (1 : ℚ) ≤ (ε.num : ℚ) := by exact_mod_cast hnum_pos
  calc
    (1 : ℚ) / (ε.den : ℚ) ≤ (ε.num : ℚ) / (ε.den : ℚ) :=
      div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ = ε := Rat.num_div_den ε

/-- If `0 < α ≤ 1 / 2` in `ℚ` and `0 < d`, then `α ^ d ≤ 1 / 2 ^ d`. -/
theorem pow_le_one_div_two_pow {α : ℚ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    {d : ℕ} (hd : 0 < d) : α ^ d ≤ (1 : ℚ) / (2 ^ d : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hpow : α ^ (k + 1) ≤ ((1 : ℚ) / 2) ^ (k + 1) :=
    pow_le_pow_left₀ hα0.le hαh (k + 1)
  simpa [one_div_pow] using hpow

/-- If `0 < α ≤ 1 / 2` in `ℚ` and `x, y : ℕ` are positive, then `α ^ y ≤ x / y`. -/
theorem pow_den_le_of_le_half {α : ℚ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : α ^ y ≤ (x : ℚ) / (y : ℚ) := by
  have hy_pos : (0 : ℚ) < (y : ℚ) := Nat.cast_pos.mpr hy
  have hx_le : (1 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
  have h1 : α ^ y ≤ (1 : ℚ) / (2 ^ y : ℚ) := pow_le_one_div_two_pow hα0 hαh hy
  have h2 : (1 : ℚ) / (2 ^ y : ℚ) < 1 / (y : ℚ) := one_div_two_pow_lt_one_div hy
  have h3 : (1 : ℚ) / (y : ℚ) ≤ (x : ℚ) / (y : ℚ) :=
    div_le_div_of_nonneg_right hx_le hy_pos.le
  exact le_trans h1 (le_trans h2.le h3)

/-- Manual $\varepsilon/\delta$ proof that `α ^ n → 0` over `ℚ` when `0 ≤ α ≤ 1 / 2`. -/
theorem ratPow_seqLimit_zero_half_manual {α : ℚ} (hα0 : 0 ≤ α) (hαh : α ≤ 1 / 2) :
    RatSeqLimit (fun n ↦ α ^ n) 0 := by
  rw [ratSeqLimit_zero_iff]
  intro ε hε
  by_cases hα : α = 0
  · refine ⟨0, fun n hn ↦ ?_⟩
    subst hα
    rw [zero_pow hn.ne', abs_zero]
    exact hε
  · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα)
    have hnum_pos : 0 < ε.num := Rat.num_pos.mpr hε
    let x : ℕ := ε.num.natAbs
    let y : ℕ := ε.den
    have hx : 0 < x := Int.natAbs_pos.mpr (ne_of_gt hnum_pos)
    have hy : 0 < y := ε.pos
    have hxy : (x : ℚ) / (y : ℚ) = ε := by
      have hx_cast : (x : ℚ) = (ε.num : ℚ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
      rw [hx_cast]
      exact Rat.num_div_den ε
    have hy_le : α ^ y ≤ ε := by
      rw [← hxy]
      exact pow_den_le_of_le_half hα_pos hαh hx hy
    refine ⟨y, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = y + (k + 1) := ⟨n - y - 1, by omega⟩
    have hα1 : α ≤ 1 := by linarith
    have hk_le : α ^ (k + 1) ≤ 1 / 2 := by
      rw [pow_succ]
      calc
        α ^ k * α ≤ 1 * (1 / 2) :=
          mul_le_mul (pow_le_one₀ hα0 hα1) hαh hα0 (by norm_num)
        _ = 1 / 2 := one_mul _
    rw [abs_of_nonneg (pow_nonneg hα0 _), pow_add]
    calc
      α ^ y * α ^ (k + 1) ≤ ε * (1 / 2) :=
        mul_le_mul hy_le hk_le (pow_nonneg hα0 _) hε.le
      _ < ε := by linarith

/-! ### Semi-automatic half-step proof -/

/-- Recursive power-of-two search helper `mu b q`: returns `b` when `q < 2 ^ b`, and otherwise
recurses to `mu (b + 1) q`. -/
def mu (b q : ℕ) : ℕ :=
  if q < 2 ^ b then b else mu (b + 1) q
termination_by (q + 1) - b
decreasing_by
  have hlt : b < 2 ^ b := nat_lt_two_pow b
  have : 2 ^ b ≤ q := Nat.le_of_not_lt ‹_›
  omega

/-- Simplification of `mu b q` when `q < 2 ^ b`. -/
theorem mu_of_lt {b q : ℕ} (h : q < 2 ^ b) : mu b q = b := by
  rw [mu]
  split_ifs
  rfl

/-- Unfolding of `mu b q` when `2 ^ b ≤ q`. -/
theorem mu_of_le {b q : ℕ} (h : 2 ^ b ≤ q) : mu b q = mu (b + 1) q := by
  rw [mu]
  split_ifs with hlt
  · omega
  · rfl

private theorem le_mu (b q : ℕ) : b ≤ mu b q := by
  induction h : (q + 1) - b using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    by_cases hlt : q < 2 ^ b
    · rw [mu_of_lt hlt]
    · have hle : 2 ^ b ≤ q := Nat.le_of_not_lt hlt
      have hb : b < 2 ^ b := nat_lt_two_pow b
      rw [mu_of_le hle]
      have hsub : (q + 1) - (b + 1) < k := by omega
      exact le_trans (Nat.le_succ b) (ih ((q + 1) - (b + 1)) hsub (b + 1) rfl)

/-- Semi-automatic cutoff `semiAutoDelta ε = mu 0 ε.den` for `ε : ℚ`. -/
def semiAutoDelta (ε : ℚ) : ℕ :=
  mu 0 ε.den

/-- Definitional unfolding lemma for `semiAutoDelta`. -/
theorem semiAutoDelta_def (ε : ℚ) : semiAutoDelta ε = mu 0 ε.den :=
  rfl

/-- For every `ε : ℚ`, `semiAutoDelta ε` is strictly positive. -/
theorem semiAutoDelta_pos (ε : ℚ) : 0 < semiAutoDelta ε := by
  rw [semiAutoDelta_def]
  have hden : 2 ^ 0 ≤ ε.den := ε.pos
  rw [mu_of_le hden]
  exact le_mu 1 ε.den

/-- For all `b, q : ℕ`, `q < 2 ^ mu b q`. -/
theorem lt_two_pow_mu (b q : ℕ) : q < 2 ^ mu b q := by
  induction h : (q + 1) - b using Nat.strong_induction_on generalizing b with
  | ind k ih =>
    by_cases hlt : q < 2 ^ b
    · rwa [mu_of_lt hlt]
    · have hle : 2 ^ b ≤ q := Nat.le_of_not_lt hlt
      have hb : b < 2 ^ b := nat_lt_two_pow b
      rw [mu_of_le hle]
      have hsub : (q + 1) - (b + 1) < k := by omega
      exact ih ((q + 1) - (b + 1)) hsub (b + 1) rfl

/-- For every positive natural number `q`, `1 / 2 ^ mu 0 q < 1 / q` over `ℚ`. -/
theorem one_div_two_pow_mu_lt {q : ℕ} (hq : 0 < q) :
    (1 : ℚ) / (2 ^ mu 0 q : ℚ) < 1 / (q : ℚ) := by
  have hlt : (q : ℚ) < (2 ^ mu 0 q : ℚ) := by exact_mod_cast lt_two_pow_mu 0 q
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  exact one_div_lt_one_div_of_lt hq_pos hlt

/-- For every positive rational `ε`, `1 / 2 ^ semiAutoDelta ε < ε`. -/
theorem one_div_two_pow_semiAutoDelta_lt {ε : ℚ} (hε : 0 < ε) :
    (1 : ℚ) / (2 ^ semiAutoDelta ε : ℚ) < ε := by
  rw [semiAutoDelta_def]
  exact lt_of_lt_of_le (one_div_two_pow_mu_lt ε.pos) (one_div_den_le hε)

/-- Antitonicity of rational powers: if `0 < k ≤ n` and `0 < α < 1`, then `α ^ n ≤ α ^ k`. -/
theorem pow_antitone_of_pos_lt_one {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) : α ^ n ≤ α ^ k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact pow_le_pow_of_le_one hα0.le hα1.le hkn

/-- For `ε > 0` in `ℚ` and `semiAutoDelta ε < n`, `1 / 2 ^ n < ε`. -/
theorem one_div_two_pow_lt_of_gt_semiAutoDelta {ε : ℚ} (hε : 0 < ε)
    {n : ℕ} (hn : semiAutoDelta ε < n) : (1 : ℚ) / (2 ^ n : ℚ) < ε := by
  have hpow : ((1 : ℚ) / 2) ^ n ≤ ((1 : ℚ) / 2) ^ semiAutoDelta ε :=
    pow_antitone_of_pos_lt_one (semiAutoDelta_pos ε) hn.le (by norm_num) (by norm_num)
  have hpow' : (1 : ℚ) / (2 ^ n : ℚ) ≤ (1 : ℚ) / (2 ^ semiAutoDelta ε : ℚ) := by
    simpa [one_div_pow] using hpow
  exact lt_of_le_of_lt hpow' (one_div_two_pow_semiAutoDelta_lt hε)

/-- For positive natural numbers `p, q`, if `(p : ℚ) / (q : ℚ) < 1`, then `p < q`. -/
theorem lt_of_div_lt_one {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (p : ℚ) / (q : ℚ) < 1) : p < q := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  have hlt : ((p' + 1 : ℕ) : ℚ) < (q : ℚ) := (div_lt_one hq_pos).mp h
  exact Nat.cast_lt.mp hlt

/-- For positive natural numbers `x, y, a`, if `x ≤ y`, then `a / y ≤ a / x` over `ℚ`. -/
theorem div_le_div_of_le {x y a : ℕ} (hx : 0 < x) (hxy : x ≤ y) (ha : 0 < a) :
    (a : ℚ) / (y : ℚ) ≤ (a : ℚ) / (x : ℚ) := by
  have hx_pos : (0 : ℚ) < (x : ℚ) := Nat.cast_pos.mpr hx
  have ha_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha
  have hxy_cast : (x : ℚ) ≤ (y : ℚ) := Nat.cast_le.mpr hxy
  exact div_le_div_of_nonneg_left ha_pos.le hx_pos hxy_cast

/-- If `0 < α ≤ 1 / 2` and `0 < ε` in `ℚ`, then `α ^ n < ε` for all `semiAutoDelta ε ≤ n`. -/
theorem pow_lt_of_semiAutoDelta_le {α ε : ℚ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (hε : 0 < ε) {n : ℕ} (hn : semiAutoDelta ε ≤ n) : α ^ n < ε := by
  have hn_pos : 0 < n := lt_of_lt_of_le (semiAutoDelta_pos ε) hn
  have h1 : α ^ n ≤ (1 : ℚ) / (2 ^ n : ℚ) := pow_le_one_div_two_pow hα0 hαh hn_pos
  have hpow_le : 2 ^ semiAutoDelta ε ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have h2 : (1 : ℚ) / (2 ^ n : ℚ) ≤ (1 : ℚ) / (2 ^ semiAutoDelta ε : ℚ) := by
    simpa using div_le_div_of_le (Nat.two_pow_pos (semiAutoDelta ε)) hpow_le Nat.one_pos
  exact lt_of_le_of_lt (le_trans h1 h2) (one_div_two_pow_semiAutoDelta_lt hε)

/-- Semi-automatic $\varepsilon/\delta$ proof that `α ^ n → 0` over `ℚ` when `0 ≤ α ≤ 1 / 2`. -/
theorem ratPow_seqLimit_zero_half_semiAuto {α : ℚ} (hα0 : 0 ≤ α) (hαh : α ≤ 1 / 2) :
    RatSeqLimit (fun n ↦ α ^ n) 0 := by
  rw [ratSeqLimit_zero_iff]
  intro ε hε
  by_cases hα : α = 0
  · refine ⟨0, fun n hn ↦ ?_⟩
    subst hα
    rw [zero_pow hn.ne', abs_zero]
    exact hε
  · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα)
    refine ⟨semiAutoDelta ε, fun n hn ↦ ?_⟩
    rw [abs_of_nonneg (pow_nonneg hα0 n)]
    exact pow_lt_of_semiAutoDelta_le hα_pos hαh hε hn.le

/-! ### Binomial squeeze and density extension -/

/-- Repaired fraction comparison: for positive naturals `x, y` with `(x : ℚ) / (y : ℚ) < 1`,
`(x : ℚ) / (y : ℚ) ≤ (x : ℚ) / (1 + (x : ℚ))`. -/
theorem div_le_self_div_one_add {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxy : (x : ℚ) / (y : ℚ) < 1) : (x : ℚ) / (y : ℚ) ≤ (x : ℚ) / (1 + (x : ℚ)) := by
  have hlt : x < y := lt_of_div_lt_one hx hy hxy
  have hle : 1 + x ≤ y := by omega
  have hdiv := div_le_div_of_le (by omega : 0 < 1 + x) hle hx
  simpa [Nat.cast_add, Nat.cast_one] using hdiv

/-- Counterexample showing that the unguarded inequality `(x : ℚ) / y ≤ x / (1 + x)` fails
for positive naturals `x, y` when `x / y < 1` is omitted (e.g. `x = 2, y = 1`). -/
theorem div_le_self_div_one_add_counterexample :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ ¬ ((x : ℚ) / (y : ℚ) ≤ (x : ℚ) / (1 + (x : ℚ))) :=
  ⟨2, 1, by omega, by omega, by norm_num⟩

/-- List of terms `Nat.choose n k * x ^ k * y ^ (n - k)` for `k = 0, ..., n` in the binomial
expansion of `(x + y) ^ n`. -/
def binomialExpansionList (x y n : ℕ) : List ℕ :=
  (List.range (n + 1)).map fun k ↦ Nat.choose n k * x ^ k * y ^ (n - k)

/-- Definitional unfolding lemma for `binomialExpansionList`. -/
theorem binomialExpansionList_def (x y n : ℕ) :
    binomialExpansionList x y n =
      (List.range (n + 1)).map fun k ↦ Nat.choose n k * x ^ k * y ^ (n - k) :=
  rfl

private theorem list_sum_map_range (f : ℕ → ℕ) :
    ∀ n : ℕ, ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ, list_sum_map_range f n]

/-- Summation of `binomialExpansionList x y n` equals `(x + y) ^ n`. -/
theorem sum_binomialExpansionList (x y n : ℕ) :
    (binomialExpansionList x y n).sum = (x + y) ^ n := by
  rw [binomialExpansionList_def, list_sum_map_range, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.cast_id]
  ring

/-- For every positive natural number `n`, `2 * n ^ n ≤ (1 + n) ^ n`. -/
theorem two_mul_pow_self_le_one_add_pow {n : ℕ} (hn : 0 < n) :
    2 * n ^ n ≤ (1 + n) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← sum_binomialExpansionList 1 (m + 1) (m + 1), binomialExpansionList_def]
  have hrange : List.range (m + 1 + 1) = 0 :: 1 :: (List.range m).map (· + 2) := by
    rw [List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, Nat.succ_eq_add_one,
      zero_add, List.map_map]
    rfl
  rw [hrange, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
  have h0 : Nat.choose (m + 1) 0 * 1 ^ 0 * (m + 1) ^ (m + 1 - 0) = (m + 1) ^ (m + 1) := by
    simp
  have h1 : Nat.choose (m + 1) 1 * 1 ^ 1 * (m + 1) ^ (m + 1 - 1) = (m + 1) ^ (m + 1) := by
    rw [Nat.choose_one_right, one_pow, mul_one, Nat.add_sub_cancel, ← pow_succ']
  rw [h0, h1]
  omega

/-- For any rational `0 < α < 1`, raising `α` to its numerator yields `α ^ α.num.natAbs ≤ 1 / 2`. -/
theorem pow_num_le_half {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) :
    α ^ α.num.natAbs ≤ 1 / 2 := by
  have hnum_pos : 0 < α.num := Rat.num_pos.mpr hα0
  let p : ℕ := α.num.natAbs
  let q : ℕ := α.den
  have hp : 0 < p := Int.natAbs_pos.mpr (ne_of_gt hnum_pos)
  have hq : 0 < q := α.pos
  have hα_eq : α = (p : ℚ) / (q : ℚ) := by
    have hp_cast : (p : ℚ) = (α.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
    rw [hp_cast]
    exact (Rat.num_div_den α).symm
  have hfrac : α ≤ (p : ℚ) / (1 + (p : ℚ)) := by
    rw [hα_eq]
    exact div_le_self_div_one_add hp hq (by rwa [← hα_eq])
  have hpow_le : α ^ p ≤ ((p : ℚ) / (1 + (p : ℚ))) ^ p :=
    pow_le_pow_left₀ hα0.le hfrac p
  have hpow_div : ((p : ℚ) / (1 + (p : ℚ))) ^ p =
      ((p ^ p : ℕ) : ℚ) / (((1 + p) ^ p : ℕ) : ℚ) := by
    rw [div_pow]
    push_cast
    rfl
  have hbinom : 2 * p ^ p ≤ (1 + p) ^ p := two_mul_pow_self_le_one_add_pow hp
  have hpp_pos : 0 < p ^ p := Nat.pow_pos hp
  have hdiv_le : ((p ^ p : ℕ) : ℚ) / (((1 + p) ^ p : ℕ) : ℚ) ≤
      ((p ^ p : ℕ) : ℚ) / ((2 * p ^ p : ℕ) : ℚ) :=
    div_le_div_of_le (by omega) hbinom hpp_pos
  have hhalf : ((p ^ p : ℕ) : ℚ) / ((2 * p ^ p : ℕ) : ℚ) = 1 / 2 := by
    have hne : (p : ℚ) ^ p ≠ 0 := by positivity
    push_cast
    field_simp
  exact le_trans hpow_le (by rw [hpow_div]; exact le_trans hdiv_le hhalf.le)

/-- Binomial proof of exponential decay: for every rational `0 ≤ α < 1`, `α ^ n → 0`. -/
theorem ratPow_seqLimit_zero_binom {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    RatSeqLimit (fun n ↦ α ^ n) 0 := by
  by_cases hα : α = 0
  · subst hα
    exact ratPow_seqLimit_zero_half_semiAuto le_rfl (by norm_num)
  · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα)
    let p : ℕ := α.num.natAbs
    have hp : 0 < p := Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr hα_pos))
    have hβ : α ^ p ≤ 1 / 2 := pow_num_le_half hα_pos hα1
    rw [ratSeqLimit_zero_iff]
    intro ε hε
    let m₀ : ℕ := semiAutoDelta ε
    have hm₀ : 0 < m₀ := semiAutoDelta_pos ε
    have hpm_lt : α ^ (p * m₀) < ε := by
      rw [pow_mul]
      exact pow_lt_of_semiAutoDelta_le (pow_pos hα_pos p) hβ hε le_rfl
    refine ⟨p * m₀, fun n hn ↦ ?_⟩
    rw [abs_of_nonneg (pow_nonneg hα0 n)]
    have hle : α ^ n ≤ α ^ (p * m₀) :=
      pow_antitone_of_pos_lt_one (Nat.mul_pos hp hm₀) hn.le hα_pos hα1
    exact lt_of_le_of_lt hle hpm_lt

/-- Rational-to-real density extension: for every real `0 ≤ α < 1`, `α ^ n → 0`. -/
theorem pow_seqLimit_zero_of_rat_density {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    SeqLimit (fun n ↦ α ^ n) 0 := by
  obtain ⟨q, hαq, hq1⟩ := exists_rat_btwn hα1
  have hq_pos : (0 : ℚ) < q := Rat.cast_pos.mp (lt_of_le_of_lt hα0 hαq)
  have hq_lt : q < 1 := Rat.cast_lt.mp (by simpa using hq1)
  have hq_lim : SeqLimit (fun n ↦ (q : ℝ) ^ n) 0 := by
    simpa using seqLimit_of_ratSeqLimit (ratPow_seqLimit_zero_binom hq_pos.le hq_lt)
  rw [seqLimit_def] at hq_lim ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hq_lim ε hε
  refine ⟨δ, hδ_pos, fun n hn ↦ ?_⟩
  have hqn : |(q : ℝ) ^ n - 0| < ε := hδ n hn
  rw [sub_zero, abs_of_nonneg (pow_nonneg (Rat.cast_nonneg.mpr hq_pos.le) n)] at hqn
  rw [sub_zero, abs_of_nonneg (pow_nonneg hα0 n)]
  exact lt_of_le_of_lt (pow_le_pow_left₀ hα0 hαq.le n) hqn

end Papers.arxiv_2311_08855
