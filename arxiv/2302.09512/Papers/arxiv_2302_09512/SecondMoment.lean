module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Xu, Guangyan Zhou, "SAT Requires
   Exhaustive Search", arXiv:2302.09512 (v9), https://arxiv.org/abs/2302.09512, DOI:
   https://doi.org/10.1007/s11704-025-50231-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09512.Defs
public import Papers.arxiv_2302_09512.Moments
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Second-Moment Analysis for Model RB (`arXiv:2302.09512v9`)

This module proves the continuous exponent convexity and asymptotic second-moment vanishing
lemmas that power the Xu–Li phase transition (Theorem 2.1), the critical-density satisfiability
bounds (Lemma 2.2, Corollary 2.3), exponential domain sizes (Remark, `Hard-examples-exist.tex:220`),
and self-unsatisfiability (Lemma 2.4).

## Main definitions

* `modelRBF`: the continuous second-moment exponent $f(s) = -s + r \ln(1 + \frac{p}{1-p} s^k)$.

## Main results

* `strictConvexOn_modelRBF`, `modelRBF_neg_of_mem_Ioo`, `modelRBF_le_max_endpoints`: strict
  convexity and strict negativity of $f$ on $(0, 1)$ for $k \ge 1/(1-p)$ and $0 < r \le r_{cr}$.
* `sum_G_middle_tendsto_zero`: $\sum_{S=1}^{n-1} G(S) \to 0$ at critical density
  ($d_n \ge n^\alpha$, $\alpha > 1$, $\omega < 0$).
* `sum_G_tendsto_one_of_lt_rCr`: $\sum_{S=0}^n G(S) \to 1$ in the subcritical regime $r < r_{cr}$
  for all $\alpha > 1/k$.
-/

public section

namespace Papers.arxiv_2302_09512

open scoped BigOperators Topology
open Filter

/-! ### Elementary Combinatorial and Analytic Helpers -/

/-- Upper bound $\binom{n}{S} \le (e n / S)^S$ for $1 \le S \le n$. -/
theorem choose_le_exp_div_pow {n S : ℕ} (hS : 1 ≤ S) :
    (Nat.choose n S : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (S : ℝ)) ^ S := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hfact_pos : (0 : ℝ) < (Nat.factorial S : ℝ) := by exact_mod_cast Nat.factorial_pos S
  have hdesc : (Nat.choose n S : ℝ) * (Nat.factorial S : ℝ) ≤ (n : ℝ) ^ S := by
    have h1 : Nat.choose n S * Nat.factorial S = Nat.descFactorial n S := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
    exact_mod_cast h1.symm ▸ Nat.descFactorial_le_pow n S
  have hexp : (S : ℝ) ^ S / (Nat.factorial S : ℝ) ≤ Real.exp (S : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (S : ℝ) by positivity) (S + 1)
    have hmem : S ∈ Finset.range (S + 1) := Finset.mem_range.mpr (Nat.lt_succ_self S)
    exact (Finset.single_le_sum (f := fun i => (S : ℝ) ^ i / (Nat.factorial i : ℝ))
      (fun _ _ => by positivity) hmem).trans hsum
  have hfact_lb : (S : ℝ) ^ S / Real.exp (S : ℝ) ≤ (Nat.factorial S : ℝ) := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [(div_le_iff₀ hfact_pos).mp hexp]
  have hexp_pow : Real.exp (S : ℝ) = (Real.exp 1) ^ S := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [div_pow, mul_pow, ← hexp_pow, le_div_iff₀ (pow_pos hS_pos S)]
  have h1 : (Nat.choose n S : ℝ) * ((S : ℝ) ^ S / Real.exp (S : ℝ)) ≤
      (Nat.choose n S : ℝ) * (Nat.factorial S : ℝ) :=
    mul_le_mul_of_nonneg_left hfact_lb (Nat.cast_nonneg _)
  have h2 : (Nat.choose n S : ℝ) * (S : ℝ) ^ S / Real.exp (S : ℝ) ≤ (n : ℝ) ^ S := by
    have hrew : (Nat.choose n S : ℝ) * ((S : ℝ) ^ S / Real.exp (S : ℝ)) =
        (Nat.choose n S : ℝ) * (S : ℝ) ^ S / Real.exp (S : ℝ) := by ring
    linarith
  linarith [(div_le_iff₀ (Real.exp_pos (S : ℝ))).mp h2]

/-- Lower bound $1 - (1 - x)^k \ge k x (1 - x)^{k - 1}$ for $0 \le x \le 1$ and $k \ge 1$. -/
theorem one_sub_one_sub_pow_ge {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (k : ℝ) * x * (1 - x) ^ (k - 1) ≤ 1 - (1 - x) ^ k := by
  have h1x : 0 ≤ 1 - x := by linarith
  have h1x1 : 1 - x ≤ 1 := by linarith
  have hgeom : 1 - (1 - x) ^ k = x * ∑ i ∈ Finset.range k, (1 - x) ^ i := by
    have := geom_sum_mul (1 - x) k
    have hsub : 1 - x - 1 = -x := by ring
    rw [hsub] at this; linarith
  rw [hgeom]
  have hsum : (k : ℝ) * (1 - x) ^ (k - 1) ≤ ∑ i ∈ Finset.range k, (1 - x) ^ i := by
    calc (k : ℝ) * (1 - x) ^ (k - 1)
        = ∑ _i ∈ Finset.range k, (1 - x) ^ (k - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range k, (1 - x) ^ i := Finset.sum_le_sum fun i hi =>
          pow_le_pow_of_le_one h1x h1x1 (by have := Finset.mem_range.mp hi; omega)
  calc (k : ℝ) * x * (1 - x) ^ (k - 1) = x * ((k : ℝ) * (1 - x) ^ (k - 1)) := by ring
    _ ≤ x * ∑ i ∈ Finset.range k, (1 - x) ^ i := mul_le_mul_of_nonneg_left hsum hx0

/-- Finite geometric tail bound: $\sum_{j=1}^{N} r^j \le r / (1 - r)$ for $0 \le r < 1$. -/
theorem sum_geom_one_to_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, r ^ j) ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hshift : (∑ j ∈ Finset.Icc 1 N, r ^ j) = r * ∑ i ∈ Finset.range N, r ^ i := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hsub : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, mul_add, pow_succ']
      ring
  rw [hshift, geom_sum_eq hr1.ne]
  have h1 : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    have hne1 : r - 1 ≠ 0 := by linarith
    have hne2 : 1 - r ≠ 0 := by linarith
    field_simp; ring
  rw [h1]
  have hle1 : (1 - r ^ N) / (1 - r) ≤ 1 / (1 - r) := by
    rw [div_le_div_iff_of_pos_right h1r]; linarith [pow_nonneg hr0 N]
  calc r * ((1 - r ^ N) / (1 - r)) ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hle1 hr0
    _ = r / (1 - r) := by ring

/-- The binomial probabilities $\binom{n}{S}(1 - 1/d)^{n-S}(1/d)^S$ sum to `1`. -/
theorem sum_binom_prob_eq_one (n d : ℕ) :
    (∑ S ∈ Finset.range (n + 1),
        (Nat.choose n S : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - S) * (1 / (d : ℝ)) ^ S) = 1 := by
  have h := add_pow (1 / (d : ℝ)) (1 - 1 / (d : ℝ)) n
  have h1 : (1 / (d : ℝ)) + (1 - 1 / (d : ℝ)) = 1 := by ring
  rw [h1, one_pow] at h
  exact (Finset.sum_congr rfl fun _ _ => by ring).trans h.symm

/-- Nonnegativity of `modelRBG n d k m p S` for `1 ≤ d` and `0 ≤ p < 1`. -/
theorem modelRBG_nonneg {n d k m : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp0 : 0 ≤ p) (hp1 : p < 1) (S : ℕ) :
    0 ≤ modelRBG n d k m p S := by
  simp only [modelRBG_eq]
  have h1d : 0 ≤ 1 - 1 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hd)]; exact_mod_cast hd
  have h1mp : 0 < 1 - p := by linarith
  positivity

/-- At $S = 0$ and $k \ge 1$, `modelRBG n d k m p 0 = (1 - 1/d)^n`. -/
theorem modelRBG_zero {n d k m : ℕ} {p : ℝ} (hk : 1 ≤ k) :
    modelRBG n d k m p 0 = (1 - 1 / (d : ℝ)) ^ n := by
  simp only [modelRBG_eq]; rw [Nat.choose_eq_zero_of_lt hk]; simp

/-- At $S = n$ and $k \le n$, `modelRBG n d k m p n = ((d : ℝ)^n * (1 - p)^m)⁻¹`. -/
theorem modelRBG_self {n d k m : ℕ} {p : ℝ} (hk : k ≤ n) (hd : 0 < d) (hp1 : p < 1) :
    modelRBG n d k m p n = ((d : ℝ) ^ n * (1 - p) ^ m)⁻¹ := by
  simp only [modelRBG_eq]
  have hchoose_ne : (Nat.choose n k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1mp_ne : 1 - p ≠ 0 := by linarith
  rw [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, one_mul,
    div_self hchoose_ne, mul_one]
  have hadd : 1 + p / (1 - p) = (1 - p)⁻¹ := by field_simp; ring
  rw [hadd, one_div, inv_pow, inv_pow, mul_inv]

/-- Pointwise bound on `modelRBG` using `choose_div_choose_le_pow`. -/
theorem modelRBG_le_pow {n d k m S : ℕ} {p : ℝ} (hk : k ≤ n) (hSn : S ≤ n) (hn : 0 < n)
    (hd : 1 ≤ d) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    modelRBG n d k m p S ≤
      (Nat.choose n S : ℝ) * (1 - 1 / (d : ℝ)) ^ (n - S) * (1 / (d : ℝ)) ^ S *
        (1 + p / (1 - p) * ((S : ℝ) / (n : ℝ)) ^ k) ^ m := by
  simp only [modelRBG_eq]
  have h1d : 0 ≤ 1 - 1 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hd)]; exact_mod_cast hd
  have h1mp : 0 < 1 - p := by linarith
  have hbase : 1 + p / (1 - p) * ((Nat.choose S k : ℝ) / (Nat.choose n k : ℝ)) ≤
      1 + p / (1 - p) * ((S : ℝ) / (n : ℝ)) ^ k := by
    gcongr; exact choose_div_choose_le_pow hk hSn hn
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase m) (by positivity)

/-- Auxiliary exponential decay bound: `((n : ℝ) + 1) * (1/2)^n → 0`. -/
theorem tendsto_add_one_mul_half_pow :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(Real.log 2) * (n : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (Real.log 2)
      (Real.log_pos one_lt_two)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Real.rpow_one] using this
  have h2 : Tendsto (fun n : ℕ => Real.exp (-(Real.log 2) * (n : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.mpr (Real.log_pos one_lt_two)) tendsto_natCast_atTop_atTop)
  have hsum : Tendsto (fun n : ℕ =>
      (n : ℝ) * Real.exp (-(Real.log 2) * (n : ℝ)) +
        Real.exp (-(Real.log 2) * (n : ℝ))) atTop (𝓝 0) := by simpa using h1.add h2
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  have heq : (1 / 2 : ℝ) ^ n = Real.exp (-(Real.log 2) * (n : ℝ)) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_neg]
    congr 1; ring
  dsimp only; rw [heq]; ring

/-! ### Convexity and Strict Negativity of `modelRBF` -/

/-- The continuous second-moment exponent $f(s) = -s + r \ln(1 + \frac{p}{1-p} s^k)$
(`Hard-examples-exist.tex:152-155`). -/
noncomputable def modelRBF (k : ℕ) (p r s : ℝ) : ℝ :=
  -s + r * Real.log (1 + p / (1 - p) * s ^ k)

/-- Explicit formula for `modelRBF`. -/
theorem modelRBF_eq (k : ℕ) (p r s : ℝ) :
    modelRBF k p r s = -s + r * Real.log (1 + p / (1 - p) * s ^ k) := by rfl

/-- `modelRBF k p r 0 = 0`. -/
@[simp]
theorem modelRBF_zero (k : ℕ) (hk : 1 ≤ k) (p r : ℝ) : modelRBF k p r 0 = 0 := by
  unfold modelRBF; rw [zero_pow (by omega)]; simp

/-- `modelRBF k p r 1 = -1 + r / rCr p` for `p < 1`. -/
theorem modelRBF_one (k : ℕ) {p : ℝ} (hp1 : p < 1) (r : ℝ) :
    modelRBF k p r 1 = -1 + r / rCr p := by
  simp only [modelRBF, rCr_eq]
  have h1mp : 0 < 1 - p := by linarith
  have hadd : 1 + p / (1 - p) * (1 : ℝ) ^ k = (1 - p)⁻¹ := by
    rw [one_pow, mul_one]; field_simp; ring
  rw [hadd, Real.log_inv, one_div, div_inv_eq_mul]

/-- Derivative of `modelRBF k p r` at any `s ≥ 0`. -/
theorem hasDerivAt_modelRBF {k : ℕ} (_hk : 1 ≤ k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (r s : ℝ)
    (hs : 0 ≤ s) :
    HasDerivAt (modelRBF k p r)
      (-1 + r * (p / (1 - p) * (k : ℝ) * s ^ (k - 1) / (1 + p / (1 - p) * s ^ k))) s := by
  have h1mp : 0 < 1 - p := by linarith
  have hpos : 0 < 1 + p / (1 - p) * s ^ k := by positivity
  have h1 : HasDerivAt (fun x : ℝ => -x) (-1) s := (hasDerivAt_id s).neg
  have h2 : HasDerivAt (fun x : ℝ => 1 + p / (1 - p) * x ^ k)
      (p / (1 - p) * (k : ℝ) * s ^ (k - 1)) s := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ k) ((k : ℝ) * s ^ (k - 1)) s := by
      simpa using hasDerivAt_pow k s
    simpa [mul_assoc] using (hpow.const_mul (p / (1 - p))).const_add (1 : ℝ)
  exact h1.add ((h2.log hpos.ne').const_mul r)

/-- Strict monotonicity of $s^{k-1} / (1 + a s^k)$ on $(0, 1)$ when $k \ge 2$ and
$0 < a \le k - 1$. -/
private theorem strictMonoOn_frac_of_le_sub_one {k : ℕ} (hk : 2 ≤ k) {a : ℝ} (ha0 : 0 < a)
    (ha : a ≤ (k : ℝ) - 1) :
    StrictMonoOn (fun s : ℝ => s ^ (k - 1) / (1 + a * s ^ k)) (Set.Ioo 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hd1 : 0 < 1 + a * s₁ ^ k := by have := hs₁.1; positivity
  have hd2 : 0 < 1 + a * s₂ ^ k := by have := hs₂.1; positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  have hdiff : s₂ ^ (k - 1) * (1 + a * s₁ ^ k) - s₁ ^ (k - 1) * (1 + a * s₂ ^ k) =
      (s₂ ^ (k - 1) - s₁ ^ (k - 1)) - a * s₁ ^ (k - 1) * s₂ ^ (k - 1) * (s₂ - s₁) := by
    have hpow1 : s₁ ^ k = s₁ ^ (k - 1) * s₁ := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_add, pow_one]
    have hpow2 : s₂ ^ k = s₂ ^ (k - 1) * s₂ := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_add, pow_one]
    rw [hpow1, hpow2]; ring
  suffices hpos : 0 < (s₂ ^ (k - 1) - s₁ ^ (k - 1)) -
      a * s₁ ^ (k - 1) * s₂ ^ (k - 1) * (s₂ - s₁) by linarith
  have hgeom : s₂ ^ (k - 1) - s₁ ^ (k - 1) =
      (s₂ - s₁) * ∑ j ∈ Finset.range (k - 1), s₂ ^ j * s₁ ^ (k - 2 - j) := by
    have := geom_sum₂_mul s₂ s₁ (k - 1)
    rw [← this, mul_comm]; congr 1
  rw [hgeom]
  have hsum_gt : (k - 1 : ℝ) * (s₁ ^ (k - 1) * s₂ ^ (k - 1)) <
      ∑ j ∈ Finset.range (k - 1), s₂ ^ j * s₁ ^ (k - 2 - j) := by
    have hterm : ∀ j ∈ Finset.range (k - 1),
        s₁ ^ (k - 1) * s₂ ^ (k - 1) < s₂ ^ j * s₁ ^ (k - 2 - j) := fun j hj => by
      have hj' : j < k - 1 := Finset.mem_range.mp hj
      have h1 : s₂ ^ (k - 1) < s₂ ^ j := pow_lt_pow_right_of_lt_one₀ hs₂.1 hs₂.2 (by omega)
      have h2 : s₁ ^ (k - 1) < s₁ ^ (k - 2 - j) :=
        pow_lt_pow_right_of_lt_one₀ hs₁.1 hs₁.2 (by omega)
      calc s₁ ^ (k - 1) * s₂ ^ (k - 1) < s₁ ^ (k - 2 - j) * s₂ ^ j :=
            mul_lt_mul'' h2 h1 (pow_nonneg hs₁.1.le _) (pow_nonneg hs₂.1.le _)
        _ = s₂ ^ j * s₁ ^ (k - 2 - j) := mul_comm _ _
    calc (k - 1 : ℝ) * (s₁ ^ (k - 1) * s₂ ^ (k - 1))
        = ∑ _j ∈ Finset.range (k - 1), s₁ ^ (k - 1) * s₂ ^ (k - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub (by omega),
            Nat.cast_one]
      _ < ∑ j ∈ Finset.range (k - 1), s₂ ^ j * s₁ ^ (k - 2 - j) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hterm
  have h1 : a * s₁ ^ (k - 1) * s₂ ^ (k - 1) ≤ (k - 1 : ℝ) * (s₁ ^ (k - 1) * s₂ ^ (k - 1)) := by
    have hnn : 0 ≤ s₁ ^ (k - 1) * s₂ ^ (k - 1) := by have := hs₁.1; have := hs₂.1; positivity
    nlinarith
  nlinarith

/-- Strict convexity of `modelRBF k p r` on `[0, 1]` when $k \ge 2$, $k \ge 1/(1-p)$, $0 < p < 1$,
and $r > 0$. -/
theorem strictConvexOn_modelRBF {k : ℕ} (hk : 2 ≤ k) {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hkp : 1 / (1 - p) ≤ (k : ℝ)) (hr : 0 < r) :
    StrictConvexOn ℝ (Set.Icc 0 1) (modelRBF k p r) := by
  have h1mp : 0 < 1 - p := by linarith
  have ha0 : 0 < p / (1 - p) := div_pos hp0 h1mp
  have ha : p / (1 - p) ≤ (k : ℝ) - 1 := by
    have hrew : p / (1 - p) = 1 / (1 - p) - 1 := by field_simp; ring
    linarith
  have hcont : ContinuousOn (modelRBF k p r) (Set.Icc 0 1) := fun s hs =>
    (hasDerivAt_modelRBF (by omega) hp0.le hp1 r s hs.1).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (deriv (modelRBF k p r)) (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]
    intro s₁ hs₁ s₂ hs₂ hlt
    rw [(hasDerivAt_modelRBF (by omega) hp0.le hp1 r s₁ hs₁.1.le).deriv,
      (hasDerivAt_modelRBF (by omega) hp0.le hp1 r s₂ hs₂.1.le).deriv]
    have hmul : p / (1 - p) * (k : ℝ) * (s₁ ^ (k - 1) / (1 + p / (1 - p) * s₁ ^ k)) <
        p / (1 - p) * (k : ℝ) * (s₂ ^ (k - 1) / (1 + p / (1 - p) * s₂ ^ k)) :=
      mul_lt_mul_of_pos_left (strictMonoOn_frac_of_le_sub_one hk ha0 ha hs₁ hs₂ hlt) (by positivity)
    have hrew1 : p / (1 - p) * (k : ℝ) * s₁ ^ (k - 1) / (1 + p / (1 - p) * s₁ ^ k) =
        p / (1 - p) * (k : ℝ) * (s₁ ^ (k - 1) / (1 + p / (1 - p) * s₁ ^ k)) := by ring
    have hrew2 : p / (1 - p) * (k : ℝ) * s₂ ^ (k - 1) / (1 + p / (1 - p) * s₂ ^ k) =
        p / (1 - p) * (k : ℝ) * (s₂ ^ (k - 1) / (1 + p / (1 - p) * s₂ ^ k)) := by ring
    rw [hrew1, hrew2]; nlinarith
  exact StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1) hcont hmono

/-- Strict negativity of `modelRBF k p r` on `(0, 1)` when $0 < r \le r_{cr}(p)$ and
$k \ge 1/(1-p)$. -/
theorem modelRBF_neg_of_mem_Ioo {k : ℕ} (hk : 2 ≤ k) {p r s : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hkp : 1 / (1 - p) ≤ (k : ℝ)) (hr0 : 0 < r) (hr : r ≤ rCr p) (hs0 : 0 < s) (hs1 : s < 1) :
    modelRBF k p r s < 0 := by
  have hsc := strictConvexOn_modelRBF hk hp0 hp1 hkp hr0
  have hlt := hsc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_ne_one (show 0 < 1 - s by linarith) hs0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hlt
  rw [modelRBF_zero k (by omega), modelRBF_one k hp1, mul_zero, zero_add] at hlt
  have h1 : -1 + r / rCr p ≤ 0 := by
    have hrcr : 0 < rCr p := by
      rw [rCr_eq]
      exact div_pos zero_lt_one (by
        have := Real.log_neg (show 0 < 1 - p by linarith) (by linarith); linarith)
    linarith [(div_le_one hrcr).mpr hr]
  exact lt_of_lt_of_le hlt (mul_nonpos_of_nonneg_of_nonpos hs0.le h1)

/-- Convexity upper bound on `[a, b] ⊆ [0, 1]`: `modelRBF` is bounded by `max (f a) (f b)`. -/
theorem modelRBF_le_max_endpoints {k : ℕ} (hk : 2 ≤ k) {p r a b s : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hkp : 1 / (1 - p) ≤ (k : ℝ)) (hr0 : 0 < r) (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (has : a ≤ s) (hsb : s ≤ b) :
    modelRBF k p r s ≤ max (modelRBF k p r a) (modelRBF k p r b) := by
  by_cases hab : a = b
  · subst hab; rw [le_antisymm hsb has]; exact le_max_left _ _
  · have hlt : a < b := lt_of_le_of_ne (has.trans hsb) hab
    have hconv := (strictConvexOn_modelRBF hk hp0 hp1 hkp hr0).convexOn
    set t := (s - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by
      have : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith
    have hcomb : (1 - t) * a + t * b = s := by
      simp only [t]; field_simp [sub_ne_zero.mpr (ne_of_gt hlt)]; ring
    have hle := hconv.2 (show a ∈ Set.Icc 0 1 from ⟨ha0, hlt.le.trans hb1⟩)
      (show b ∈ Set.Icc 0 1 from ⟨ha0.trans hlt.le, hb1⟩) ht1 ht0 (by ring)
    simp only [smul_eq_mul, hcomb] at hle
    refine hle.trans ?_
    have h1 := le_max_left (modelRBF k p r a) (modelRBF k p r b)
    have h2 := le_max_right (modelRBF k p r a) (modelRBF k p r b)
    nlinarith

/-! ### Shared Middle-Range (Range B) Bound -/

/-- Shared Range B bound: whenever $f(s) = \text{modelRBF } k\ p\ r\ s \le -c_0 < 0$ on
$[a, b] \subseteq (0, 1]$, and $p_n \to p$, $m_n / (n \ln d_n) \to r > 0$, $d_n \to \infty$, we have
eventually $\sum_{S \in T_n} G(S) \le (n +
  1) (1/2)^n$ for any $T_n \subseteq \{S \le n : a n \le S \le b n\}$. -/
private theorem rangeB_sum_le_half_pow {k : ℕ} {p r a b c₀ : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp1 : p < 1) (hkp : 1 / (1 - p) ≤ (k : ℝ)) (hr0 : 0 < r) (ha0 : 0 < a) (hb1 : b ≤ 1)
    (hc₀ : 0 < c₀) (hmax : max (modelRBF k p r a) (modelRBF k p r b) ≤ -c₀)
    {d m t : ℕ → ℕ} (hd_atTop : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop)
    (hp_lim : Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ k)) atTop (𝓝 p))
    (hm_lim : Tendsto (fun n => (m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) atTop (𝓝 r))
    (T : ℕ → Finset ℕ)
    (hT : ∀ n, ∀ S ∈ T n, S ≤ n ∧ a * (n : ℝ) ≤ (S : ℝ) ∧ (S : ℝ) ≤ b * (n : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      ∑ S ∈ T n, modelRBG n (d n) k (m n) (1 - (t n : ℝ) / ((d n : ℝ) ^ k)) S ≤
        ((n : ℝ) + 1) * ((1 / 2 : ℝ) ^ n) := by
  let pn : ℕ → ℝ := fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ k)
  have h1mp : 0 < 1 - p := by linarith
  have hpn_mem : ∀ᶠ n : ℕ in atTop, 0 < pn n ∧ pn n < 1 :=
    (hp_lim.eventually (lt_mem_nhds hp0)).and (hp_lim.eventually (gt_mem_nhds hp1))
  have hunif_ev : ∀ᶠ n : ℕ in atTop,
      ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) *
        Real.log ((1 + pn n / (1 - pn n)) / (1 + p / (1 - p))) ≤ c₀ / 8 ∧
      |((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) - r| *
        Real.log (1 + p / (1 - p)) ≤ c₀ / 8 := by
    have h1 : Tendsto (fun n : ℕ =>
        ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) *
          Real.log ((1 + pn n / (1 - pn n)) / (1 + p / (1 - p)))) atTop (𝓝 0) := by
      have hq : Tendsto (fun n : ℕ => (1 + pn n / (1 - pn n)) / (1 + p / (1 - p)))
          atTop (𝓝 1) := by
        have hnum : Tendsto (fun n : ℕ => 1 + pn n / (1 - pn n)) atTop (𝓝 (1 + p / (1 - p))) :=
          tendsto_const_nhds.add (hp_lim.div (tendsto_const_nhds.sub hp_lim) h1mp.ne')
        have hpos : 0 < 1 + p / (1 - p) := by positivity
        simpa [div_self hpos.ne'] using hnum.div_const (1 + p / (1 - p))
      have hlogq : Tendsto (fun n : ℕ =>
          Real.log ((1 + pn n / (1 - pn n)) / (1 + p / (1 - p)))) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hq
      simpa using hm_lim.mul hlogq
    have h2 : Tendsto (fun n : ℕ =>
        |((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) - r| *
          Real.log (1 + p / (1 - p))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n : ℕ => |((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) - r|)
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          continuous_abs.continuousAt.tendsto.comp (hm_lim.sub (tendsto_const_nhds (x := r)))
      simpa using hsub.mul_const (Real.log (1 + p / (1 - p)))
    exact (h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c₀ / 8))).and
      (h2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c₀ / 8))) |>.mono
        fun _ ⟨x, y⟩ => ⟨x.le, y.le⟩
  have hmn_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ (m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ)) :=
    (hm_lim.eventually (lt_mem_nhds hr0)).mono fun _ h => h.le
  have hpow_ev : ∀ᶠ n : ℕ in atTop, 2 * (d n : ℝ) ^ (-c₀ / 2) ≤ 1 / 2 := by
    have ht : Tendsto (fun n : ℕ => 2 * (d n : ℝ) ^ (-c₀ / 2)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < c₀ / 2 by positivity)).comp hd_atTop
      simpa [neg_div, Function.comp_def] using this.const_mul 2
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  have hd_gt1 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (d n : ℝ) :=
    (hd_atTop.eventually (eventually_ge_atTop (2 : ℝ)))
  filter_upwards [hd_gt1, hpn_mem, hunif_ev, hmn_nn, hpow_ev,
    eventually_ge_atTop k, eventually_ge_atTop 2] with n hd2 hpm hunif hmn0 hpow hkn hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d n : ℝ) := by linarith
  have hd_ge1 : 1 ≤ d n := by exact_mod_cast (show (1 : ℝ) ≤ (d n : ℝ) by linarith)
  have hld_pos : 0 < Real.log (d n : ℝ) := Real.log_pos (by linarith)
  have hterm : ∀ S ∈ T n, modelRBG n (d n) k (m n) (pn n) S ≤ (1 / 2 : ℝ) ^ n := by
    intro S hS
    rcases hT n S hS with ⟨hSn, hSa, hSb⟩
    set s := (S : ℝ) / (n : ℝ)
    have hs_lo : a ≤ s := (le_div_iff₀ hn_pos).mpr hSa
    have hs_hi : s ≤ b := (div_le_iff₀ hn_pos).mpr hSb
    have hs_pos : 0 < s := lt_of_lt_of_le ha0 hs_lo
    have hG1 := modelRBG_le_pow (m := m n) hkn hSn (by omega) hd_ge1 hpm.1.le hpm.2
    have h1d_le1 : (1 - 1 / (d n : ℝ)) ^ (n - S) ≤ 1 :=
      pow_le_one₀ (by rw [sub_nonneg, div_le_one hd_pos]; exact_mod_cast hd_ge1)
        (by linarith [div_pos zero_lt_one hd_pos])
    have hch_le : (Nat.choose n S : ℝ) ≤ (2 : ℝ) ^ n := by
      have hle : Nat.choose n S ≤ ∑ j ∈ Finset.range (n + 1), Nat.choose n j :=
        Finset.single_le_sum (f := fun j => Nat.choose n j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hSn))
      exact_mod_cast hle.trans_eq (Nat.sum_range_choose n)
    have hlog_final :
        ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * Real.log (1 + pn n / (1 - pn n) * s ^ k) ≤
          r * Real.log (1 + p / (1 - p) * s ^ k) + c₀ / 4 := by
      have hstep1 :
          ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * Real.log (1 + pn n / (1 - pn n) * s ^ k) ≤
            ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * Real.log (1 + p / (1 - p) * s ^ k) +
              c₀ / 8 := by
        by_cases hcmp : pn n / (1 - pn n) ≤ p / (1 - p)
        · have hle : 1 + pn n / (1 - pn n) * s ^ k ≤ 1 + p / (1 - p) * s ^ k := by gcongr
          have hll := Real.log_le_log (by have := hpm.1; have := hpm.2; positivity) hle
          linarith [mul_le_mul_of_nonneg_left hll hmn0]
        · push Not at hcmp
          have hfrac : (1 + pn n / (1 - pn n) * s ^ k) / (1 + p / (1 - p) * s ^ k) ≤
              (1 + pn n / (1 - pn n)) / (1 + p / (1 - p)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hsk : s ^ k ≤ 1 := pow_le_one₀ hs_pos.le (hs_hi.trans hb1)
            nlinarith
          have hll := Real.log_le_log (by have := hpm.1; have := hpm.2; positivity) hfrac
          rw [Real.log_div (by have := hpm.1; have := hpm.2; positivity) (by positivity)] at hll
          linarith [mul_le_mul_of_nonneg_left hll hmn0, hunif.1]
      have hstep2 :
          ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * Real.log (1 + p / (1 - p) * s ^ k) ≤
            r * Real.log (1 + p / (1 - p) * s ^ k) + c₀ / 8 := by
        have hlog_nn : 0 ≤ Real.log (1 + p / (1 - p) * s ^ k) :=
          Real.log_nonneg (by linarith [show 0 ≤ p / (1 - p) * s ^ k by positivity])
        have hlog_ub : Real.log (1 + p / (1 - p) * s ^ k) ≤ Real.log (1 + p / (1 - p)) := by
          refine Real.log_le_log (by positivity) ?_
          have hsk : s ^ k ≤ 1 := pow_le_one₀ hs_pos.le (hs_hi.trans hb1)
          nlinarith [div_pos hp0 h1mp]
        have hdiff : ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ)) - r) *
            Real.log (1 + p / (1 - p) * s ^ k) ≤
            |((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) - r| *
              Real.log (1 + p / (1 - p)) :=
          (mul_le_mul_of_nonneg_right (le_abs_self _) hlog_nn).trans
            (mul_le_mul_of_nonneg_left hlog_ub (abs_nonneg _))
        linarith [hunif.2]
      linarith
    have hf_le : modelRBF k p r s ≤ -c₀ :=
      (modelRBF_le_max_endpoints hk hp0 hp1 hkp hr0 ha0.le hb1 hs_lo hs_hi).trans hmax
    have hpow_bound : (1 / (d n : ℝ)) ^ S *
        (1 + pn n / (1 - pn n) * s ^ k) ^ (m n) ≤ ((d n : ℝ) ^ (-c₀ / 2)) ^ n := by
      have hpos_base : 0 < 1 + pn n / (1 - pn n) * s ^ k := by
        have := hpm.1; have := hpm.2; positivity
      rw [one_div, inv_pow, ← Real.rpow_natCast (d n : ℝ) S, ← Real.rpow_neg hd_pos.le,
        ← Real.rpow_natCast (1 + pn n / (1 - pn n) * s ^ k) (m n),
        Real.rpow_def_of_pos hd_pos, Real.rpow_def_of_pos hpos_base, ← Real.exp_add,
        ← Real.rpow_natCast ((d n : ℝ) ^ (-c₀ / 2)) n, ← Real.rpow_mul hd_pos.le,
        Real.rpow_def_of_pos hd_pos]
      refine Real.exp_le_exp.mpr ?_
      have hS_eq : (S : ℝ) = s * (n : ℝ) := by simp only [s]; field_simp [hn_pos.ne']
      have hm_eq : (m n : ℝ) = ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) *
          ((n : ℝ) * Real.log (d n : ℝ)) := by field_simp [hn_pos.ne', hld_pos.ne']
      have hLHS_rew : Real.log (d n : ℝ) * -(S : ℝ) +
          Real.log (1 + pn n / (1 - pn n) * s ^ k) * (m n : ℝ) =
          ((n : ℝ) * Real.log (d n : ℝ)) *
            (-s + ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) *
              Real.log (1 + pn n / (1 - pn n) * s ^ k)) := by
        rw [hS_eq]
        conv_lhs => rw [hm_eq]
        ring
      rw [hLHS_rew]
      have hinner : -s + ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) *
          Real.log (1 + pn n / (1 - pn n) * s ^ k) ≤ -c₀ / 2 := by
        unfold modelRBF at hf_le; linarith
      linarith [mul_le_mul_of_nonneg_left hinner (mul_pos hn_pos hld_pos).le]
    calc modelRBG n (d n) k (m n) (pn n) S
        ≤ (Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) * (1 / (d n : ℝ)) ^ S *
            (1 + pn n / (1 - pn n) * s ^ k) ^ (m n) := hG1
      _ ≤ (2 : ℝ) ^ n * 1 * ((1 / (d n : ℝ)) ^ S * (1 + pn n / (1 - pn n) * s ^ k) ^ (m n)) := by
          have hnn2 : 0 ≤ (1 / (d n : ℝ)) ^ S * (1 + pn n / (1 - pn n) * s ^ k) ^ (m n) := by
            have := hpm.1; have := hpm.2; positivity
          have h1 : (Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) ≤ (2 : ℝ) ^ n * 1 :=
            mul_le_mul hch_le h1d_le1 (by
              have : 0 ≤ 1 - 1 / (d n : ℝ) := by
                rw [sub_nonneg, div_le_one hd_pos]; exact_mod_cast hd_ge1
              positivity) (by positivity)
          linarith [mul_le_mul_of_nonneg_right h1 hnn2]
      _ ≤ (2 : ℝ) ^ n * ((d n : ℝ) ^ (-c₀ / 2)) ^ n := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hpow_bound (by positivity)
      _ = (2 * (d n : ℝ) ^ (-c₀ / 2)) ^ n := by rw [mul_pow]
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hpow n
  calc ∑ S ∈ T n, modelRBG n (d n) k (m n) (pn n) S
      ≤ ∑ _S ∈ T n, (1 / 2 : ℝ) ^ n := Finset.sum_le_sum hterm
    _ ≤ ∑ _S ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun S hS => Finset.mem_range.mpr (Nat.lt_succ_of_le (hT n S hS).1))
          (fun _ _ _ => by positivity)
    _ = ((n : ℝ) + 1) * ((1 / 2 : ℝ) ^ n) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-! ### Unified Critical-Regime Middle-Sum Vanishing Lemma -/

/-- Exact ratio identity `modelRBG n d k m p (n - j) / modelRBG n d k m p n` for `j ≤ n`. -/
private theorem modelRBG_sub_div_self {n d k m j : ℕ} {p : ℝ} (hk : k ≤ n) (hj : j ≤ n)
    (hd : 1 ≤ d) (hp1 : p < 1) :
    modelRBG n d k m p (n - j) =
      modelRBG n d k m p n *
        ((Nat.choose n j : ℝ) * ((d : ℝ) - 1) ^ j *
          (1 - p * (1 - (Nat.choose (n - j) k : ℝ) / (Nat.choose n k : ℝ))) ^ m) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1mp : 0 < 1 - p := by linarith
  rw [modelRBG_self hk (by omega) hp1]
  simp only [modelRBG_eq]
  rw [Nat.sub_sub_self hj, Nat.choose_symm hj]
  have h1 : (1 - 1 / (d : ℝ)) ^ j * (1 / (d : ℝ)) ^ (n - j) =
      ((d : ℝ) ^ n)⁻¹ * ((d : ℝ) - 1) ^ j := by
    have h1d : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by field_simp
    rw [h1d, div_pow, one_div, inv_pow]
    conv_rhs => rw [show n = j + (n - j) by omega, pow_add]
    field_simp
  have h2 : (1 + p / (1 - p) * ((Nat.choose (n - j) k : ℝ) / (Nat.choose n k : ℝ))) ^ m =
      ((1 - p) ^ m)⁻¹ *
        (1 - p * (1 - (Nat.choose (n - j) k : ℝ) / (Nat.choose n k : ℝ))) ^ m := by
    rw [← inv_pow, ← mul_pow]; congr 1; field_simp; ring
  rw [mul_inv, mul_assoc (Nat.choose n j : ℝ), h1, h2]; ring

/-- Unified critical-regime second-moment vanishing lemma: for any `(d_n, m_n, t_n)` with
$d_n \ge n^\alpha$, $p_n = 1 - t_n / d_n^k \to p$, and $\mathbf{E}[X_n] = d_n^n (1-p_n)^{m_n} \to L
> 0$
(with $\alpha > 1$ and $\omega(\alpha, p, k) < 0$), the middle sum $\sum_{S=1}^{n-1} G(S)$ tends
to `0`. Covers polynomial domains, exponential domains, and exact/rounded $p_n, m_n$. -/
theorem sum_G_middle_tendsto_zero {k : ℕ} {p α L : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p) (hp1 : p < 1)
    (hkp : 1 / (1 - p) ≤ (k : ℝ)) (hα1 : 1 < α) (hω : omega α p k < 0) (hL : 0 < L)
    {d m t : ℕ → ℕ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ α ≤ (d n : ℝ))
    (ht_pos : ∀ᶠ n : ℕ in atTop, 0 < t n)
    (ht_lt : ∀ᶠ n : ℕ in atTop, t n < (d n) ^ k)
    (hp_lim : Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ k)) atTop (𝓝 p))
    (hE_lim : Tendsto (fun n => (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ k)) ^ (m n))
      atTop (𝓝 L)) :
    Tendsto (fun n =>
      ∑ S ∈ Finset.Icc 1 (n - 1),
        modelRBG n (d n) k (m n) (1 - (t n : ℝ) / ((d n : ℝ) ^ k)) S)
      atTop (𝓝 0) := by
  let pn : ℕ → ℝ := fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ k)
  let En : ℕ → ℝ := fun n => (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ k)) ^ (m n)
  have h1mp : 0 < 1 - p := by linarith
  have hrcr_pos : 0 < rCr p := by
    rw [rCr_eq]
    exact div_pos zero_lt_one (by have := Real.log_neg h1mp (by linarith); linarith)
  have hα_pos : 0 < α := by linarith
  have hα_gap : 0 < 1 - 1 / α := by
    have : 1 / α < 1 := (div_lt_one hα_pos).mpr hα1
    linarith
  obtain ⟨ε₁, hε₁_pos, hε₁_half, hε₁_small⟩ :
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < 1 / 2 ∧
        (rCr p + 1) * (p / (1 - p) + 1) * ε₁ ^ (k - 1) < (1 - 1 / α) / 4 := by
    let B := (1 - 1 / α) / (8 * (rCr p + 1) * (p / (1 - p) + 1))
    refine ⟨min (1 / 4) B, lt_min (by norm_num) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    have hpow : (min (1 / 4 : ℝ) B) ^ (k - 1) ≤ min (1 / 4 : ℝ) B := by
      have hmin_pos : 0 < min (1 / 4 : ℝ) B := lt_min (by norm_num) (by positivity)
      have hmin_le1 : min (1 / 4 : ℝ) B ≤ 1 := (min_le_left _ _).trans (by norm_num)
      simpa only [pow_one] using pow_le_pow_of_le_one hmin_pos.le hmin_le1
        (show 1 ≤ k - 1 by omega)
    calc (rCr p + 1) * (p / (1 - p) + 1) * (min (1 / 4) B) ^ (k - 1)
        ≤ (rCr p + 1) * (p / (1 - p) + 1) * B :=
          mul_le_mul_of_nonneg_left (hpow.trans (min_le_right _ _)) (by positivity)
      _ = (1 - 1 / α) / 8 := by simp only [B]; field_simp
      _ < (1 - 1 / α) / 4 := by linarith
  have hcont_C : ContinuousAt (fun x : ℝ => 1 / α +
    1 - rCr p * p * (k : ℝ) * (1 - x) ^ (k - 1)) 0 :=
    continuousAt_const.sub (continuousAt_const.mul
      ((continuousAt_const.sub continuousAt_id).pow (k - 1)))
  have hval_C : 1 / α +
    1 - rCr p * p * (k : ℝ) * (1 - (0 : ℝ)) ^ (k - 1) < omega α p k / (2 * α) := by
    simp only [sub_zero, one_pow, mul_one]
    have hrew : 1 / α + 1 - rCr p * p * (k : ℝ) = omega α p k / α := by
      simp only [omega_eq]; field_simp; ring
    rw [hrew, div_lt_div_iff₀ hα_pos (by positivity)]; nlinarith only [hω, hα_pos]
  obtain ⟨ε₂, hε₂_pos, hε₂_half, hε₂_small⟩ :
      ∃ ε₂ : ℝ, 0 < ε₂ ∧ ε₂ < 1 / 2 ∧
        1 / α + 1 - rCr p * p * (k : ℝ) * (1 - ε₂) ^ (k - 1) < omega α p k / (2 * α) := by
    have hev := hcont_C.eventually (gt_mem_nhds hval_C)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ_pos, hδ⟩
    refine ⟨min (1 / 4) (δ / 2), lt_min (by norm_num) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), hδ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by norm_num) (by positivity))]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hf1 : modelRBF k p (rCr p) ε₁ < 0 :=
    modelRBF_neg_of_mem_Ioo hk hp0 hp1 hkp hrcr_pos le_rfl hε₁_pos (by linarith)
  have hf2 : modelRBF k p (rCr p) (1 - ε₂) < 0 :=
    modelRBF_neg_of_mem_Ioo hk hp0 hp1 hkp hrcr_pos le_rfl (by linarith) (by linarith)
  set c₀ := -max (modelRBF k p (rCr p) ε₁) (modelRBF k p (rCr p) (1 - ε₂))
  have hc₀_pos : 0 < c₀ := by simp only [c₀, neg_pos, max_lt_iff]; exact ⟨hf1, hf2⟩
  have hlogd_ge : ∀ᶠ n : ℕ in atTop, α * Real.log (n : ℝ) ≤ Real.log (d n : ℝ) := by
    filter_upwards [hd_ge, eventually_ge_atTop 2] with n hdn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hn_pos α) hdn
    rwa [Real.log_rpow hn_pos] at hlog
  have hlogd_atTop : Tendsto (fun n : ℕ => Real.log (d n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hlogd_ge
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hα_pos)
  have hd_atTop : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hd_ge ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop)
  have hlogn_div_logd : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / Real.log (d n : ℝ) ≤ 1 / α := by
    filter_upwards [hlogd_ge, eventually_ge_atTop 2] with n hlog hn2
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hld_pos : 0 < Real.log (d n : ℝ) := lt_of_lt_of_le (mul_pos hα_pos hln_pos) hlog
    rw [div_le_div_iff₀ hld_pos hα_pos]; linarith
  have hmn_div_lim : Tendsto (fun n : ℕ => (m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ)))
      atTop (𝓝 (rCr p)) := by
    have hlogE : Tendsto (fun n : ℕ => Real.log (En n)) atTop (𝓝 (Real.log L)) :=
      (Real.continuousAt_log hL.ne').tendsto.comp hE_lim
    have hlog1mp : Tendsto (fun n : ℕ => -Real.log (1 - pn n)) atTop (𝓝 (-Real.log (1 - p))) :=
      ((Real.continuousAt_log h1mp.ne').tendsto.comp (tendsto_const_nhds.sub hp_lim)).neg
    have hden_atTop : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (d n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlogd_atTop
    have hnum : Tendsto (fun n : ℕ => 1 - Real.log (En n) / ((n : ℝ) * Real.log (d n : ℝ)))
        atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub (hlogE.div_atTop hden_atTop)
    have hratio : Tendsto (fun n : ℕ =>
        (1 - Real.log (En n) / ((n : ℝ) * Real.log (d n : ℝ))) / (-Real.log (1 - pn n)))
        atTop (𝓝 (rCr p)) := by
      rw [rCr_eq]
      exact hnum.div hlog1mp (by have := Real.log_neg h1mp (by linarith); linarith)
    refine hratio.congr' ?_
    filter_upwards [ht_pos, ht_lt, hd_ge, eventually_ge_atTop 2] with n ht0 htl hdn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hd_pos : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos α) hdn
    have hu_pos : 0 < (t n : ℝ) / ((d n : ℝ) ^ k) :=
      div_pos (by exact_mod_cast ht0) (pow_pos hd_pos k)
    have hu_lt : (t n : ℝ) / ((d n : ℝ) ^ k) < 1 := by
      rw [div_lt_one (pow_pos hd_pos k)]; exact_mod_cast htl
    have h1mpn : 1 - pn n = (t n : ℝ) / ((d n : ℝ) ^ k) := by simp only [pn]; ring
    have hlogEn : Real.log (En n) =
        (n : ℝ) * Real.log (d n : ℝ) + (m n : ℝ) * Real.log (1 - pn n) := by
      simp only [En, ← h1mpn]
      rw [Real.log_mul (pow_pos hd_pos n).ne' (pow_pos (by rw [h1mpn]; exact hu_pos) (m n)).ne',
        Real.log_pow, Real.log_pow]
    have hld_pos : 0 < Real.log (d n : ℝ) := by
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos α) hdn
      rw [Real.log_rpow hn_pos] at h1; linarith [mul_pos hα_pos hln]
    have hden_ne : (n : ℝ) * Real.log (d n : ℝ) ≠ 0 := (mul_pos hn_pos hld_pos).ne'
    have hlog_ne : Real.log (1 - pn n) ≠ 0 :=
      (Real.log_neg (by rw [h1mpn]; exact hu_pos) (by rw [h1mpn]; exact hu_lt)).ne
    rw [hlogEn]; field_simp; ring
  -- Range A
  have hRangeA : ∀ᶠ n : ℕ in atTop,
      ∑ S ∈ (Finset.Icc 1 (n - 1)).filter (fun S : ℕ => (S : ℝ) ≤ ε₁ * (n : ℝ)),
        modelRBG n (d n) k (m n) (pn n) S ≤
        (d n : ℝ) ^ (-(1 - 1 / α) / 4) / (1 - (d n : ℝ) ^ (-(1 - 1 / α) / 4)) := by
    have hmn_ub : ∀ᶠ n : ℕ in atTop, (m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ)) ≤ rCr p + 1 :=
      (hmn_div_lim.eventually (gt_mem_nhds (lt_add_one (rCr p)))).mono fun _ h => h.le
    have hpn_ub : ∀ᶠ n : ℕ in atTop, pn n / (1 - pn n) ≤ p / (1 - p) + 1 :=
      ((hp_lim.div (tendsto_const_nhds.sub hp_lim) h1mp.ne').eventually
        (gt_mem_nhds (lt_add_one (p / (1 - p))))).mono fun _ h => h.le
    have h1_div_logd : ∀ᶠ n : ℕ in atTop, 1 / Real.log (d n : ℝ) ≤ (1 - 1 / α) / 4 :=
      ((tendsto_const_nhds.div_atTop hlogd_atTop).eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < (1 - 1 / α) / 4))).mono fun _ h => h.le
    have hpow_lt : ∀ᶠ n : ℕ in atTop, (d n : ℝ) ^ (-(1 - 1 / α) / 4) < 1 := by
      have ht : Tendsto (fun n : ℕ => (d n : ℝ) ^ (-(1 - 1 / α) / 4)) atTop (𝓝 0) := by
        have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < (1 -
          1 / α) / 4 by positivity)).comp hd_atTop
        exact this.congr fun n => by dsimp only [Function.comp_def]; rw [neg_div]
      exact ht.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hd_ge, hlogn_div_logd, hmn_ub, hpn_ub, hp_lim.eventually (lt_mem_nhds hp0),
      hp_lim.eventually (gt_mem_nhds hp1), h1_div_logd, hpow_lt,
      eventually_ge_atTop k, eventually_ge_atTop 2] with
        n hdn hln_ld hmn_u hpn_u hp0' hp1' h1ld hplt hkn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hd_pos : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos α) hdn
    have hd_ge1 : 1 ≤ d n := by
      exact_mod_cast ((Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hα_pos.le).trans hdn)
    have hld_pos : 0 < Real.log (d n : ℝ) := by
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos α) hdn
      rw [Real.log_rpow hn_pos] at h1; linarith [mul_pos hα_pos hln]
    set rA := (d n : ℝ) ^ (-(1 - 1 / α) / 4)
    have hrA_pos : 0 < rA := Real.rpow_pos_of_pos hd_pos _
    have h1mpn : 0 < 1 - pn n := by linarith
    have hterm : ∀ S ∈ (Finset.Icc 1 (n - 1)).filter (fun S : ℕ => (S : ℝ) ≤ ε₁ * (n : ℝ)),
        modelRBG n (d n) k (m n) (pn n) S ≤ rA ^ S := by
      intro S hS
      rw [Finset.mem_filter, Finset.mem_Icc] at hS
      have hS1 : 1 ≤ S := hS.1.1
      have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS1
      have hG1 := modelRBG_le_pow (m := m n) hkn (by omega : S ≤ n) (by omega) hd_ge1 hp0'.le hp1'
      have h1d_le1 : (1 - 1 / (d n : ℝ)) ^ (n - S) ≤ 1 :=
        pow_le_one₀ (by rw [sub_nonneg, div_le_one hd_pos]; exact_mod_cast hd_ge1)
          (by linarith [div_pos zero_lt_one hd_pos])
      have hbase_le : (1 + pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k) ^ (m n) ≤
          Real.exp ((S : ℝ) * ((m n : ℝ) / (n : ℝ)) * (pn n / (1 - pn n)) * ε₁ ^ (k - 1)) := by
        have h1 : 1 + pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k ≤
            Real.exp (pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k) := by
          linarith [Real.add_one_le_exp (pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k)]
        calc _ ≤ (Real.exp (pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k)) ^ (m n) :=
              pow_le_pow_left₀ (by have := hp0'.le; positivity) h1 (m n)
          _ = Real.exp ((m n : ℝ) * (pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k)) := by
              rw [← Real.exp_nat_mul]
          _ ≤ Real.exp ((S : ℝ) * ((m n : ℝ) / (n : ℝ)) * (pn n / (1 - pn n)) * ε₁ ^ (k - 1)) := by
              refine Real.exp_le_exp.mpr ?_
              have hSk : ((S : ℝ) / (n : ℝ)) ^ k ≤ ((S : ℝ) / (n : ℝ)) * ε₁ ^ (k - 1) := by
                have hSn_le : (S : ℝ) / (n : ℝ) ≤ ε₁ := (div_le_iff₀ hn_pos).mpr hS.2
                conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) hSn_le (k - 1)) (by positivity)
              have h3 := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hSk (div_nonneg hp0'.le h1mpn.le))
                (Nat.cast_nonneg (m n))
              refine h3.trans_eq ?_; simp only [pn]; field_simp [hn_pos.ne']
      have hprod_le : (Nat.choose n S : ℝ) * (1 / (d n : ℝ)) ^ S ≤
          Real.exp ((S : ℝ) * (1 + Real.log (n : ℝ) - Real.log (d n : ℝ))) := by
        have hmul_c : (Nat.choose n S : ℝ) * (1 / (d n : ℝ)) ^ S ≤
            (Real.exp 1 * (n : ℝ) / (d n : ℝ)) ^ S := by
          calc (Nat.choose n S : ℝ) * (1 / (d n : ℝ)) ^ S
              ≤ (Real.exp 1 * (n : ℝ) / (S : ℝ)) ^ S * (1 / (d n : ℝ)) ^ S :=
                mul_le_mul_of_nonneg_right (choose_le_exp_div_pow hS1) (by positivity)
            _ = (Real.exp 1 * (n : ℝ) / (S : ℝ) * (1 / (d n : ℝ))) ^ S := by rw [mul_pow]
            _ ≤ (Real.exp 1 * (n : ℝ) / (d n : ℝ)) ^ S := by
                refine pow_le_pow_left₀ (by positivity) ?_ S
                have hdiv : 1 / (S : ℝ) ≤ 1 := (div_le_one hS_pos).mpr (by exact_mod_cast hS1)
                have : Real.exp 1 * (n : ℝ) / (S : ℝ) * (1 / (d n : ℝ)) =
                    (Real.exp 1 * (n : ℝ) / (d n : ℝ)) * (1 / (S : ℝ)) := by ring
                rw [this]
                have hnn : 0 ≤ Real.exp 1 * (n : ℝ) / (d n : ℝ) := by positivity
                nlinarith only [hdiv, hnn]
        refine hmul_c.trans_eq ?_
        have hpos_in : 0 < Real.exp 1 * (n : ℝ) / (d n : ℝ) := by positivity
        rw [← Real.exp_log hpos_in, ← Real.exp_nat_mul,
          Real.log_div (mul_pos (Real.exp_pos 1) hn_pos).ne' hd_pos.ne',
          Real.log_mul (Real.exp_pos 1).ne' hn_pos.ne', Real.log_exp]
      have hExp_bound :
          1 + Real.log (n : ℝ) - Real.log (d n : ℝ) +
            ((m n : ℝ) / (n : ℝ)) * (pn n / (1 - pn n)) * ε₁ ^ (k - 1) ≤
          (-(1 - 1 / α) / 4) * Real.log (d n : ℝ) := by
        have hm_eq : (m n : ℝ) / (n : ℝ) =
            ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * Real.log (d n : ℝ) := by
          field_simp [hn_pos.ne', hld_pos.ne']
        rw [hm_eq]
        have h1 : Real.log (n : ℝ) ≤ (1 / α) * Real.log (d n : ℝ) := (div_le_iff₀ hld_pos).mp hln_ld
        have h2 : 1 ≤ ((1 - 1 / α) / 4) * Real.log (d n : ℝ) := (div_le_iff₀ hld_pos).mp h1ld
        have h3 : ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * (pn n / (1 - pn n)) *
            ε₁ ^ (k - 1) ≤ (1 - 1 / α) / 4 := by
          have hpn_nn : 0 ≤ pn n / (1 - pn n) := div_nonneg hp0'.le (by linarith)
          exact (mul_le_mul_of_nonneg_right (mul_le_mul hmn_u hpn_u hpn_nn (by positivity))
            (by positivity)).trans hε₁_small.le
        have h4 := mul_le_mul_of_nonneg_right h3 hld_pos.le
        linarith
      calc modelRBG n (d n) k (m n) (pn n) S
          ≤ (Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) * (1 / (d n : ℝ)) ^ S *
              (1 + pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k) ^ (m n) := hG1
        _ ≤ (Nat.choose n S : ℝ) * (1 / (d n : ℝ)) ^ S *
              (1 + pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k) ^ (m n) := by
            have hnn1 : 0 ≤ (Nat.choose n S : ℝ) := Nat.cast_nonneg _
            have hnn2 : 0 ≤ (1 / (d n : ℝ)) ^ S := by positivity
            have hnn3 : 0 ≤ (1 + pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k) ^ (m n) := by
              have := hp0'.le; positivity
            have hB1 : (Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) *
                (1 / (d n : ℝ)) ^ S ≤ (Nat.choose n S : ℝ) * (1 / (d n : ℝ)) ^ S := by
              simpa only [mul_one] using mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1d_le1 hnn1) hnn2
            exact mul_le_mul_of_nonneg_right hB1 hnn3
        _ ≤ Real.exp ((S : ℝ) * (1 + Real.log (n : ℝ) - Real.log (d n : ℝ))) *
              Real.exp ((S : ℝ) * ((m n : ℝ) / (n : ℝ)) * (pn n / (1 - pn n)) * ε₁ ^ (k - 1)) :=
            mul_le_mul hprod_le hbase_le (by have := hp0'.le; positivity) (Real.exp_pos _).le
        _ = Real.exp ((S : ℝ) * (1 + Real.log (n : ℝ) - Real.log (d n : ℝ) +
              ((m n : ℝ) / (n : ℝ)) * (pn n / (1 - pn n)) * ε₁ ^ (k - 1))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((S : ℝ) * ((-(1 - 1 / α) / 4) * Real.log (d n : ℝ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hExp_bound hS_pos.le)
        _ = rA ^ S := by
            simp only [rA]; rw [Real.rpow_def_of_pos hd_pos, ← Real.exp_nat_mul]; congr 1; ring
    calc _ ≤ ∑ S ∈ (Finset.Icc 1 (n - 1)).filter (fun S : ℕ => (S : ℝ) ≤ ε₁ * (n : ℝ)), rA ^ S :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ S ∈ Finset.Icc 1 (n - 1), rA ^ S :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ ≤ rA / (1 - rA) := sum_geom_one_to_le hrA_pos.le hplt (n - 1)
  -- Range B via shared helper
  have hRangeB : ∀ᶠ n : ℕ in atTop,
      ∑ S ∈ (Finset.Icc 1 (n - 1)).filter
        (fun S : ℕ => ε₁ * (n : ℝ) < (S : ℝ) ∧ (S : ℝ) < (1 - ε₂) * (n : ℝ)),
        modelRBG n (d n) k (m n) (pn n) S ≤ ((n : ℝ) + 1) * ((1 / 2 : ℝ) ^ n) :=
    rangeB_sum_le_half_pow hk hp0 hp1 hkp hrcr_pos hε₁_pos (show 1 - ε₂ ≤ 1 by linarith) hc₀_pos
      (by simp only [c₀, neg_neg]; exact le_refl _) hd_atTop hp_lim hmn_div_lim
      (fun n => (Finset.Icc 1 (n - 1)).filter
        fun S : ℕ => ε₁ * (n : ℝ) < (S : ℝ) ∧ (S : ℝ) < (1 - ε₂) * (n : ℝ))
      (fun n S hS => by
        rw [Finset.mem_filter, Finset.mem_Icc] at hS
        exact ⟨by omega, hS.2.1.le, hS.2.2.le⟩)
  -- Range C
  have hRangeC : ∀ᶠ n : ℕ in atTop,
      ∑ S ∈ (Finset.Icc 1 (n - 1)).filter (fun S : ℕ => (1 - ε₂) * (n : ℝ) ≤ (S : ℝ)),
        modelRBG n (d n) k (m n) (pn n) S ≤
        (En n)⁻¹ * ((d n : ℝ) ^ (omega α p k / (4 * α)) /
          (1 - (d n : ℝ) ^ (omega α p k / (4 * α)))) := by
    have hcoeff_ev : ∀ᶠ n : ℕ in atTop,
        1 / α + 1 - ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * pn n * (k : ℝ) *
          (1 - ε₂) ^ (k - 1) ≤ omega α p k / (4 * α) := by
      have hlim : Tendsto (fun n : ℕ =>
          1 / α + 1 - ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * pn n * (k : ℝ) *
            (1 - ε₂) ^ (k - 1))
          atTop (𝓝 (1 / α + 1 - rCr p * p * (k : ℝ) * (1 - ε₂) ^ (k - 1))) :=
        tendsto_const_nhds.sub (((hmn_div_lim.mul hp_lim).mul_const (k : ℝ)).mul_const _)
      have hlt : 1 / α + 1 - rCr p * p * (k : ℝ) * (1 - ε₂) ^ (k - 1) <
          omega α p k / (4 * α) := by
        refine hε₂_small.trans ?_
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hω, hα_pos]
      exact (hlim.eventually (gt_mem_nhds hlt)).mono fun _ h => h.le
    have hpow_lt : ∀ᶠ n : ℕ in atTop, (d n : ℝ) ^ (omega α p k / (4 * α)) < 1 := by
      have hneg : 0 < -omega α p k / (4 * α) := div_pos (by linarith) (by positivity)
      have ht : Tendsto (fun n : ℕ => (d n : ℝ) ^ (omega α p k / (4 * α))) atTop (𝓝 0) := by
        have := (tendsto_rpow_neg_atTop hneg).comp hd_atTop
        simpa [neg_div, Function.comp_def] using this
      exact ht.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hd_ge, hlogn_div_logd, hp_lim.eventually (lt_mem_nhds hp0),
      hp_lim.eventually (gt_mem_nhds hp1), hcoeff_ev, hpow_lt,
      eventually_ge_atTop k, eventually_ge_atTop 2] with n hdn hln_ld hp0' hp1' hcoeff hplt hkn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hd_pos : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos α) hdn
    have hd_ge1 : 1 ≤ d n := by
      exact_mod_cast ((Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hα_pos.le).trans hdn)
    have hld_pos : 0 < Real.log (d n : ℝ) := by
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos α) hdn
      rw [Real.log_rpow hn_pos] at h1; linarith [mul_pos hα_pos hln]
    set rC := (d n : ℝ) ^ (omega α p k / (4 * α))
    have hrC_pos : 0 < rC := Real.rpow_pos_of_pos hd_pos _
    have hEn_pos : 0 < En n := by
      simp only [En]
      have h1 : 1 - pn n = (t n : ℝ) / (d n : ℝ) ^ k := by simp only [pn]; ring
      have : 0 < 1 - pn n := by linarith
      rw [← h1]; positivity
    have hGn : modelRBG n (d n) k (m n) (pn n) n = (En n)⁻¹ := by
      rw [modelRBG_self hkn (by omega) hp1']; simp only [En, sub_sub_cancel]
    have hterm : ∀ S ∈ (Finset.Icc 1 (n - 1)).filter (fun S : ℕ => (1 - ε₂) * (n : ℝ) ≤ (S : ℝ)),
        modelRBG n (d n) k (m n) (pn n) S ≤ (En n)⁻¹ * rC ^ (n - S) := by
      intro S hS
      rw [Finset.mem_filter, Finset.mem_Icc] at hS
      set j := n - S
      have hjn : j ≤ n := by omega
      have hSeq : S = n - j := by omega
      rw [hSeq, modelRBG_sub_div_self hkn hjn hd_ge1 hp1', hGn]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hEn_pos.le)
      have hj_le : (j : ℝ) / (n : ℝ) ≤ ε₂ := by
        rw [div_le_iff₀ hn_pos]
        have : (1 - ε₂) * (n : ℝ) ≤ (n : ℝ) - (j : ℝ) := by
          rw [← Nat.cast_sub hjn, ← hSeq]; exact hS.2
        linarith
      have hq_le : (Nat.choose (n - j) k : ℝ) / (Nat.choose n k : ℝ) ≤
          (1 - (j : ℝ) / (n : ℝ)) ^ k := by
        have h1 := choose_div_choose_le_pow hkn (show n - j ≤ n by omega) (by omega)
        have h2 : ((n - j : ℕ) : ℝ) / (n : ℝ) = 1 - (j : ℝ) / (n : ℝ) := by
          rw [Nat.cast_sub hjn]; field_simp [hn_pos.ne']
        rwa [h2] at h1
      have h1mq_ge : (k : ℝ) * ((j : ℝ) / (n : ℝ)) * (1 - ε₂) ^ (k - 1) ≤
          1 - (Nat.choose (n - j) k : ℝ) / (Nat.choose n k : ℝ) := by
        have hstep1 := one_sub_one_sub_pow_ge (by omega : 1 ≤ k)
          (show 0 ≤ (j : ℝ) / (n : ℝ) by positivity) (hj_le.trans (by linarith))
        have hstep2 : (1 - ε₂) ^ (k - 1) ≤ (1 - (j : ℝ) / (n : ℝ)) ^ (k - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith) (k - 1)
        have hstep3 := mul_le_mul_of_nonneg_left hstep2
          (show 0 ≤ (k : ℝ) * ((j : ℝ) / (n : ℝ)) by positivity)
        linarith
      have hbase_nn : 0 ≤ 1 - pn n * (1 - (Nat.choose (n - j) k : ℝ) / (Nat.choose n k : ℝ)) := by
        have hq0 : 0 ≤ (Nat.choose (n - j) k : ℝ) / (Nat.choose n k : ℝ) := by positivity
        have hp0'' : 0 < pn n := hp0'
        have hp1'' : pn n < 1 := hp1'
        nlinarith only [hq0, hp0'', hp1'']
      have hpow_exp :
          (1 - pn n * (1 - (Nat.choose (n - j) k : ℝ) / (Nat.choose n k : ℝ))) ^ (m n) ≤
            Real.exp (-(m n : ℝ) * pn n * (k : ℝ) * ((j : ℝ) / (n : ℝ)) * (1 - ε₂) ^ (k - 1)) := by
        set qj := (Nat.choose (n - j) k : ℝ) / (Nat.choose n k : ℝ)
        have h1 : 1 - pn n * (1 - qj) ≤ Real.exp (-(pn n * (1 - qj))) := by
          linarith [Real.add_one_le_exp (-(pn n * (1 - qj)))]
        calc _ ≤ (Real.exp (-(pn n * (1 - qj)))) ^ (m n) := pow_le_pow_left₀ hbase_nn h1 (m n)
          _ = Real.exp (-(m n : ℝ) * (pn n * (1 - qj))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(m n : ℝ) * pn n * (k : ℝ) * ((j : ℝ) / (n : ℝ)) *
                (1 - ε₂) ^ (k - 1)) := by
              refine Real.exp_le_exp.mpr ?_
              linarith [mul_le_mul_of_nonneg_left h1mq_ge
                (mul_nonneg (Nat.cast_nonneg (m n)) hp0'.le)]
      have hch_nd : (Nat.choose n j : ℝ) * ((d n : ℝ) - 1) ^ j ≤
          Real.exp ((j : ℝ) * (Real.log (n : ℝ) + Real.log (d n : ℝ))) := by
        have h1 : (Nat.choose n j : ℝ) ≤ (n : ℝ) ^ j := by
          have h2 : Nat.choose n j ≤ Nat.descFactorial n j := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
          exact_mod_cast h2.trans (Nat.descFactorial_le_pow n j)
        have h2 : ((d n : ℝ) - 1) ^ j ≤ (d n : ℝ) ^ j :=
          pow_le_pow_left₀ (sub_nonneg.mpr (by exact_mod_cast hd_ge1)) (by linarith) j
        calc (Nat.choose n j : ℝ) * ((d n : ℝ) - 1) ^ j
            ≤ (n : ℝ) ^ j * (d n : ℝ) ^ j :=
              mul_le_mul h1 h2 (pow_nonneg (sub_nonneg.mpr (by exact_mod_cast hd_ge1)) j)
                (by positivity)
          _ = ((n : ℝ) * (d n : ℝ)) ^ j := by rw [mul_pow]
          _ = Real.exp ((j : ℝ) * (Real.log (n : ℝ) + Real.log (d n : ℝ))) := by
              rw [← Real.exp_log (mul_pos hn_pos hd_pos), ← Real.exp_nat_mul,
                Real.log_mul hn_pos.ne' hd_pos.ne']
      calc _ ≤ Real.exp ((j : ℝ) * (Real.log (n : ℝ) + Real.log (d n : ℝ))) *
              Real.exp (-(m n : ℝ) * pn n * (k : ℝ) * ((j : ℝ) / (n : ℝ)) * (1 - ε₂) ^ (k - 1)) :=
            mul_le_mul hch_nd hpow_exp (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((j : ℝ) * (Real.log (n : ℝ) + Real.log (d n : ℝ) -
              ((m n : ℝ) / (n : ℝ)) * pn n * (k : ℝ) * (1 - ε₂) ^ (k - 1))) := by
            rw [← Real.exp_add]; congr 1; field_simp [hn_pos.ne']; ring
        _ ≤ Real.exp ((j : ℝ) * (omega α p k / (4 * α) * Real.log (d n : ℝ))) := by
            refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg j))
            have hln : Real.log (n : ℝ) ≤ (1 / α) * Real.log (d n : ℝ) :=
              (div_le_iff₀ hld_pos).mp hln_ld
            have hm_eq : (m n : ℝ) / (n : ℝ) =
                ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * Real.log (d n : ℝ) := by
              field_simp [hn_pos.ne', hld_pos.ne']
            rw [hm_eq]; linarith [mul_le_mul_of_nonneg_right hcoeff hld_pos.le]
        _ = rC ^ j := by
            simp only [rC]; rw [Real.rpow_def_of_pos hd_pos, ← Real.exp_nat_mul]; congr 1; ring
    have hsum_le :
        (∑ S ∈ (Finset.Icc 1 (n - 1)).filter (fun S : ℕ => (1 - ε₂) * (n : ℝ) ≤ (S : ℝ)),
            modelRBG n (d n) k (m n) (pn n) S) ≤
          (En n)⁻¹ * ∑ j ∈ Finset.Icc 1 (n - 1), rC ^ j := by
      calc _ ≤ ∑ S ∈ (Finset.Icc 1 (n - 1)).filter (fun S : ℕ => (1 - ε₂) * (n : ℝ) ≤ (S : ℝ)),
              (En n)⁻¹ * rC ^ (n - S) := Finset.sum_le_sum hterm
        _ = (En n)⁻¹ * ∑ S ∈ (Finset.Icc 1 (n - 1)).filter
              (fun S : ℕ => (1 - ε₂) * (n : ℝ) ≤ (S : ℝ)),
              rC ^ (n - S) := by rw [Finset.mul_sum]
        _ ≤ (En n)⁻¹ * ∑ S ∈ Finset.Icc 1 (n - 1), rC ^ (n - S) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) (fun _ _ _ => by positivity)) (inv_nonneg.mpr hEn_pos.le)
        _ = (En n)⁻¹ * ∑ j ∈ Finset.Icc 1 (n - 1), rC ^ j := by
            congr 1
            refine Finset.sum_bij (fun S _ => n - S)
              (fun S hS => by rw [Finset.mem_Icc] at hS ⊢; omega)
              (fun S₁ hS₁ S₂ hS₂ h => by rw [Finset.mem_Icc] at hS₁ hS₂; omega)
              (fun j hj => ⟨n - j, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega),
                by rw [Finset.mem_Icc] at hj; omega⟩)
              (fun _ _ => rfl)
    exact hsum_le.trans (mul_le_mul_of_nonneg_left (sum_geom_one_to_le hrC_pos.le hplt (n - 1))
      (inv_nonneg.mpr hEn_pos.le))
  -- Combine Ranges A, B, C and squeeze to 0
  have hTotal : ∀ᶠ n : ℕ in atTop,
      ∑ S ∈ Finset.Icc 1 (n - 1), modelRBG n (d n) k (m n) (pn n) S ≤
        (d n : ℝ) ^ (-(1 - 1 / α) / 4) / (1 - (d n : ℝ) ^ (-(1 - 1 / α) / 4)) +
        ((n : ℝ) + 1) * ((1 / 2 : ℝ) ^ n) +
        (En n)⁻¹ * ((d n : ℝ) ^ (omega α p k / (4 * α)) /
          (1 - (d n : ℝ) ^ (omega α p k / (4 * α)))) := by
    filter_upwards [hRangeA, hRangeB, hRangeC, hd_ge, hp_lim.eventually (lt_mem_nhds hp0),
      hp_lim.eventually (gt_mem_nhds hp1), eventually_ge_atTop 2] with n hA hB hC hdn hp0' hp1' hn2
    have hd_ge1 : 1 ≤ d n := by
      exact_mod_cast ((Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hα_pos.le).trans hdn)
    have hsplit :
        ∑ S ∈ Finset.Icc 1 (n - 1), modelRBG n (d n) k (m n) (pn n) S ≤
          (∑ S ∈ (Finset.Icc 1 (n - 1)).filter (fun S : ℕ => (S : ℝ) ≤ ε₁ * (n : ℝ)),
            modelRBG n (d n) k (m n) (pn n) S) +
          (∑ S ∈ (Finset.Icc 1 (n - 1)).filter
            (fun S : ℕ => ε₁ * (n : ℝ) < (S : ℝ) ∧ (S : ℝ) < (1 - ε₂) * (n : ℝ)),
            modelRBG n (d n) k (m n) (pn n) S) +
          (∑ S ∈ (Finset.Icc 1 (n - 1)).filter (fun S : ℕ => (1 - ε₂) * (n : ℝ) ≤ (S : ℝ)),
            modelRBG n (d n) k (m n) (pn n) S) := by
      have h1 : ∀ S ∈ Finset.Icc 1 (n - 1),
          modelRBG n (d n) k (m n) (pn n) S ≤
            (if (S : ℝ) ≤ ε₁ * (n : ℝ) then modelRBG n (d n) k (m n) (pn n) S else 0) +
            (if ε₁ * (n : ℝ) < (S : ℝ) ∧ (S : ℝ) < (1 - ε₂) * (n : ℝ)
              then modelRBG n (d n) k (m n) (pn n) S else 0) +
            (if (1 - ε₂) * (n : ℝ) ≤ (S : ℝ) then modelRBG n (d n) k (m n) (pn n) S else 0) := by
        intro S _
        have hnn := modelRBG_nonneg (n := n) (k := k) (m := m n) hd_ge1 hp0'.le hp1' S
        by_cases h1 : (S : ℝ) ≤ ε₁ * (n : ℝ)
        · simp only [ite_eq_left h1,
            ite_eq_right (fun h : ε₁ * (n : ℝ) < (S : ℝ) ∧ _ => not_lt.mpr h1 h.1)]
          split_ifs <;> linarith
        · push Not at h1
          by_cases h2 : (S : ℝ) < (1 - ε₂) * (n : ℝ)
          · simp only [ite_eq_right (not_le.mpr h1), ite_eq_left (And.intro h1 h2),
              ite_eq_right (not_le.mpr h2)]
            linarith
          · push Not at h2
            simp only [ite_eq_right (not_le.mpr h1),
              ite_eq_right (fun h : _ ∧ (S : ℝ) < (1 - ε₂) * (n : ℝ) => not_lt.mpr h2 h.2),
              ite_eq_left h2]
            linarith
      calc _ ≤ ∑ S ∈ Finset.Icc 1 (n - 1),
              ((if (S : ℝ) ≤ ε₁ * (n : ℝ) then modelRBG n (d n) k (m n) (pn n) S else 0) +
               (if ε₁ * (n : ℝ) < (S : ℝ) ∧ (S : ℝ) < (1 - ε₂) * (n : ℝ)
                 then modelRBG n (d n) k (m n) (pn n) S else 0) +
               (if (1 - ε₂) * (n : ℝ) ≤ (S : ℝ) then modelRBG n (d n) k (m n) (pn n) S else 0)) :=
            Finset.sum_le_sum h1
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_filter]
    linarith
  have hLimA : Tendsto (fun n : ℕ =>
      (d n : ℝ) ^ (-(1 - 1 / α) / 4) / (1 - (d n : ℝ) ^ (-(1 - 1 / α) / 4))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (d n : ℝ) ^ (-(1 - 1 / α) / 4)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < (1 - 1 / α) / 4 by positivity)).comp hd_atTop
      exact this.congr fun n => by dsimp only [Function.comp_def]; rw [neg_div]
    rw [show (0 : ℝ) = 0 / (1 - 0) by norm_num]
    exact h0.div (tendsto_const_nhds.sub h0) (by norm_num)
  have hLimC : Tendsto (fun n : ℕ =>
      (En n)⁻¹ * ((d n : ℝ) ^ (omega α p k / (4 * α)) /
        (1 - (d n : ℝ) ^ (omega α p k / (4 * α))))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (d n : ℝ) ^ (omega α p k / (4 * α))) atTop (𝓝 0) := by
      have hneg : 0 < -omega α p k / (4 * α) := div_pos (by linarith) (by positivity)
      have := (tendsto_rpow_neg_atTop hneg).comp hd_atTop
      simpa [neg_div, Function.comp_def] using this
    have hq : Tendsto (fun n : ℕ =>
        (d n : ℝ) ^ (omega α p k / (4 * α)) / (1 - (d n : ℝ) ^ (omega α p k / (4 * α))))
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = 0 / (1 - 0) by norm_num]
      exact h0.div (tendsto_const_nhds.sub h0) (by norm_num)
    rw [show (0 : ℝ) = L⁻¹ * 0 by ring]; exact (hE_lim.inv₀ hL.ne').mul hq
  refine squeeze_zero' ?_ hTotal (by simpa using (hLimA.add tendsto_add_one_mul_half_pow).add hLimC)
  filter_upwards [hd_ge, hp_lim.eventually (lt_mem_nhds hp0), hp_lim.eventually (gt_mem_nhds hp1),
    eventually_ge_atTop 2] with n hdn hp0' hp1' hn2
  have hd_ge1 : 1 ≤ d n := by
    exact_mod_cast ((Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hα_pos.le).trans hdn)
  exact Finset.sum_nonneg fun S _ => modelRBG_nonneg hd_ge1 hp0'.le hp1' S

/-! ### Subcritical Second-Moment Convergence (for Theorem 2.1) -/

/-- Subcritical second-moment convergence: for $k \ge 2$, $k \ge 1/(1-p)$, $\alpha > 1/k$, and
$0 < r < r_{cr}(p)$, if $d_n \ge n^\alpha$, $\ln d_n \le n^{(\alpha k - 1)/4}$,
$p_n = 1 - t_n / d_n^k \to p$, and $m_n / (n \ln d_n) \to r$, then $\sum_{S=0}^n G(S) \to 1$. -/
theorem sum_G_tendsto_one_of_lt_rCr {k : ℕ} {p α r : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p) (hp1 : p < 1)
    (hkp : 1 / (1 - p) ≤ (k : ℝ)) (hα : 1 / (k : ℝ) < α) (hr0 : 0 < r) (hr : r < rCr p)
    {d m t : ℕ → ℕ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ α ≤ (d n : ℝ))
    (hd_le : ∀ᶠ n : ℕ in atTop, Real.log (d n : ℝ) ≤ (n : ℝ) ^ ((α * (k : ℝ) - 1) / 4))
    (hp_lim : Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ k)) atTop (𝓝 p))
    (hm_lim : Tendsto (fun n => (m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) atTop (𝓝 r)) :
    Tendsto (fun n =>
      ∑ S ∈ Finset.range (n + 1),
        modelRBG n (d n) k (m n) (1 - (t n : ℝ) / ((d n : ℝ) ^ k)) S)
      atTop (𝓝 1) := by
  let pn : ℕ → ℝ := fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ k)
  have h1mp : 0 < 1 - p := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hα_pos : 0 < α := lt_trans (div_pos zero_lt_one hk_pos) hα
  have hαk : 0 < α * (k : ℝ) - 1 := by have := (div_lt_iff₀ hk_pos).mp hα; linarith
  have hd_atTop : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hd_ge ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop)
  set β : ℝ := max 0 (1 - (1 / (k : ℝ) + α) / 2)
  set γ : ℝ := (α * (k : ℝ) - 1) / (4 * (k : ℝ))
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨ε₁, hε₁_pos, hε₁_half, hε₁_small⟩ :
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < 1 / 2 ∧
        (r + 1) * (p / (1 - p) + 1) * ε₁ ^ (k - 1) ≤ min (γ / 4) (1 / 24) := by
    let target := min (γ / 4) (1 / 24)
    have htarget : 0 < target := lt_min (by positivity) (by norm_num)
    let B := target / (2 * (r + 1) * (p / (1 - p) + 1))
    refine ⟨min (1 / 4) B, lt_min (by norm_num) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    have hpow : (min (1 / 4 : ℝ) B) ^ (k - 1) ≤ min (1 / 4 : ℝ) B := by
      have hmin_pos : 0 < min (1 / 4 : ℝ) B := lt_min (by norm_num) (by positivity)
      have hmin_le1 : min (1 / 4 : ℝ) B ≤ 1 := (min_le_left _ _).trans (by norm_num)
      simpa only [pow_one] using pow_le_pow_of_le_one hmin_pos.le hmin_le1
        (show 1 ≤ k - 1 by omega)
    calc (r + 1) * (p / (1 - p) + 1) * (min (1 / 4) B) ^ (k - 1)
        ≤ (r + 1) * (p / (1 - p) + 1) * B :=
          mul_le_mul_of_nonneg_left (hpow.trans (min_le_right _ _)) (by positivity)
      _ = target / 2 := by simp only [B]; field_simp
      _ ≤ target := by linarith
  have hf1 : modelRBF k p r ε₁ < 0 :=
    modelRBF_neg_of_mem_Ioo hk hp0 hp1 hkp hr0 hr.le hε₁_pos (by linarith)
  have hf_one : modelRBF k p r 1 < 0 := by
    rw [modelRBF_one k hp1]
    have hrcr : 0 < rCr p := by
      rw [rCr_eq]
      exact div_pos zero_lt_one (by have := Real.log_neg h1mp (by linarith); linarith)
    linarith [(div_lt_one hrcr).mpr hr]
  set c₀ := -max (modelRBF k p r ε₁) (modelRBF k p r 1)
  have hc₀_pos : 0 < c₀ := by simp only [c₀, neg_pos, max_lt_iff]; exact ⟨hf1, hf_one⟩
  have hge1 : ∀ᶠ n : ℕ in atTop,
      1 ≤ ∑ S ∈ Finset.range (n + 1), modelRBG n (d n) k (m n) (pn n) S := by
    filter_upwards [hd_ge, hp_lim.eventually (lt_mem_nhds hp0), hp_lim.eventually (gt_mem_nhds hp1),
      eventually_ge_atTop 2] with n hdn hp0' hp1' hn2
    have hd_ge1 : 1 ≤ d n := by
      exact_mod_cast ((Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hα_pos.le).trans hdn)
    rw [← sum_binom_prob_eq_one n (d n)]
    refine Finset.sum_le_sum fun S _ => ?_
    simp only [modelRBG_eq]
    have h1d : 0 ≤ 1 - 1 / (d n : ℝ) := by
      rw [sub_nonneg, div_le_one (by exact_mod_cast hd_ge1)]; exact_mod_cast hd_ge1
    have hH : (1 : ℝ) ≤
        (1 + pn n / (1 - pn n) * ((Nat.choose S k : ℝ) / (Nat.choose n k : ℝ))) ^ (m n) :=
      one_le_pow₀ (le_add_of_nonneg_right (by
        have := hp0'.le
        have : 0 < 1 - pn n := by linarith
        positivity))
    have hB : 0 ≤ (Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) *
        (1 / (d n : ℝ)) ^ S := by positivity
    nlinarith
  have hPartA1 : ∀ᶠ n : ℕ in atTop,
      ∑ S ∈ (Finset.Icc k n).filter (fun S : ℕ => (S : ℝ) ≤ (n : ℝ) ^ β),
        (modelRBG n (d n) k (m n) (pn n) S -
          (Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) * (1 / (d n : ℝ)) ^ S) ≤
        Real.exp ((m n : ℝ) * (pn n / (1 - pn n)) * (n : ℝ) ^ (-(1 + α * (k : ℝ)) / 2)) - 1 := by
    filter_upwards [hd_ge, hp_lim.eventually (lt_mem_nhds hp0), hp_lim.eventually (gt_mem_nhds hp1),
      eventually_ge_atTop k, eventually_ge_atTop 2] with n hdn hp0' hp1' hkn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hd_ge1 : 1 ≤ d n := by
      exact_mod_cast ((Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hα_pos.le).trans hdn)
    have h1d : 0 ≤ 1 - 1 / (d n : ℝ) := by
      rw [sub_nonneg, div_le_one (by exact_mod_cast hd_ge1)]; exact_mod_cast hd_ge1
    set U := Real.exp ((m n : ℝ) * (pn n / (1 - pn n)) * (n : ℝ) ^ (-(1 + α * (k : ℝ)) / 2)) - 1
    have hU_nn : 0 ≤ U := by
      simp only [U, sub_nonneg]
      exact Real.one_le_exp (by
        have := hp0'.le
        have : 0 < 1 - pn n := by linarith
        positivity)
    have hterm : ∀ S ∈ (Finset.Icc k n).filter (fun S : ℕ => (S : ℝ) ≤ (n : ℝ) ^ β),
        modelRBG n (d n) k (m n) (pn n) S -
          (Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) * (1 / (d n : ℝ)) ^ S ≤
        ((Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) * (1 / (d n : ℝ)) ^ S) * U := by
      intro S hS
      rw [Finset.mem_filter, Finset.mem_Icc] at hS
      have hB_nn : 0 ≤ (Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) *
          (1 / (d n : ℝ)) ^ S := by positivity
      have hG1 := modelRBG_le_pow (m := m n) hkn hS.1.2 (by omega) hd_ge1 hp0'.le hp1'
      have hH_le : (1 + pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k) ^ (m n) ≤ 1 + U := by
        simp only [U, add_sub_cancel]
        have h1 : 1 + pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k ≤
            Real.exp (pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k) := by
          linarith [Real.add_one_le_exp (pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k)]
        calc _ ≤ (Real.exp (pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k)) ^ (m n) :=
              pow_le_pow_left₀ (by
                have := hp0'.le
                have : 0 < 1 - pn n := by linarith
                positivity) h1 (m n)
          _ = Real.exp ((m n : ℝ) * (pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k)) := by
              rw [← Real.exp_nat_mul]
          _ ≤ Real.exp ((m n : ℝ) * (pn n / (1 - pn n)) * (n : ℝ) ^ (-(1 + α * (k : ℝ)) / 2)) := by
              refine Real.exp_le_exp.mpr ?_
              have hSk : ((S : ℝ) / (n : ℝ)) ^ k ≤ (n : ℝ) ^ (-(1 + α * (k : ℝ)) / 2) := by
                by_cases hβ0 : 1 - (1 / (k : ℝ) + α) / 2 ≤ 0
                · have hS1 : (S : ℝ) ≤ 1 := by
                    simpa only [β, max_eq_left hβ0, Real.rpow_zero] using hS.2
                  have hS2 : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hk.trans hS.1.1
                  linarith
                · push Not at hβ0
                  have hSn : (S : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (β - 1) := by
                    rw [div_le_iff₀ hn_pos, ← Real.rpow_add_one hn_pos.ne', sub_add_cancel]
                    exact hS.2
                  have hβ1 : (β - 1) * (k : ℝ) ≤ -(1 + α * (k : ℝ)) / 2 := by
                    simp only [β, max_eq_right hβ0.le]
                    have : (1 - (1 / (k : ℝ) + α) / 2 - 1) * (k : ℝ) = -(1 + α * (k : ℝ)) / 2 := by
                      field_simp; ring
                    linarith
                  calc ((S : ℝ) / (n : ℝ)) ^ k ≤ ((n : ℝ) ^ (β - 1)) ^ k :=
                        pow_le_pow_left₀ (by positivity) hSn k
                    _ = (n : ℝ) ^ ((β - 1) * (k : ℝ)) := by
                        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
                    _ ≤ (n : ℝ) ^ (-(1 + α * (k : ℝ)) / 2) :=
                        Real.rpow_le_rpow_of_exponent_le
                          (by exact_mod_cast (by omega : 1 ≤ n)) hβ1
              linarith [mul_le_mul_of_nonneg_left hSk
                (mul_nonneg (Nat.cast_nonneg (m n))
                  (div_nonneg hp0'.le (show 0 ≤ 1 - pn n by linarith)))]
      linarith [mul_le_mul_of_nonneg_left hH_le hB_nn]
    calc _ ≤ ∑ S ∈ (Finset.Icc k n).filter (fun S : ℕ => (S : ℝ) ≤ (n : ℝ) ^ β),
            ((Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) * (1 / (d n : ℝ)) ^ S) * U :=
          Finset.sum_le_sum hterm
      _ = (∑ S ∈ (Finset.Icc k n).filter (fun S : ℕ => (S : ℝ) ≤ (n : ℝ) ^ β),
            (Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) * (1 / (d n : ℝ)) ^ S) * U := by
          rw [Finset.sum_mul]
      _ ≤ (∑ S ∈ Finset.range (n + 1),
            (Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) * (1 / (d n : ℝ)) ^ S) * U :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
            (fun S hS => Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hS).1).2))
            (fun _ _ _ => by positivity)) hU_nn
      _ = U := by rw [sum_binom_prob_eq_one, one_mul]
  have hPartA2 : ∀ᶠ n : ℕ in atTop, ∑ S ∈ (Finset.Icc k n).filter (fun S : ℕ =>
      (n : ℝ) ^ β < (S : ℝ) ∧ (S : ℝ) ≤ ε₁ * (n : ℝ)),
      modelRBG n (d n) k (m n) (pn n) S ≤ (n : ℝ) ^ (-γ / 2) / (1 - (n : ℝ) ^ (-γ / 2)) := by
    have hmn_ub : ∀ᶠ n : ℕ in atTop, (m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ)) ≤ r + 1 :=
      (hm_lim.eventually (gt_mem_nhds (lt_add_one r))).mono fun _ h => h.le
    have hpn_ub : ∀ᶠ n : ℕ in atTop, pn n / (1 - pn n) ≤ p / (1 - p) + 1 :=
      ((hp_lim.div (tendsto_const_nhds.sub hp_lim) h1mp.ne').eventually
        (gt_mem_nhds (lt_add_one (p / (1 - p))))).mono fun _ h => h.le
    have h1_div_logn : ∀ᶠ n : ℕ in atTop, 1 / Real.log (n : ℝ) ≤ γ / 4 :=
      ((tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < γ / 4))).mono fun _ h => h.le
    have hpow_lt : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-γ / 2) < 1 := by
      have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (-γ / 2)) atTop (𝓝 0) := by
        have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < γ / 2 by positivity)).comp
          tendsto_natCast_atTop_atTop
        simpa [neg_div, Function.comp_def] using this
      exact ht.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hd_ge, hmn_ub, hpn_ub, hp_lim.eventually (lt_mem_nhds hp0),
      hp_lim.eventually (gt_mem_nhds hp1), h1_div_logn, hpow_lt, eventually_ge_atTop k,
      eventually_ge_atTop 2] with n hdn hmn_u hpn_u hp0' hp1' h1ln hplt hkn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hd_pos : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos α) hdn
    have hd_ge1 : 1 ≤ d n := by
      exact_mod_cast ((Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hα_pos.le).trans hdn)
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hld_ge : α * Real.log (n : ℝ) ≤ Real.log (d n : ℝ) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos α) hdn
      rwa [Real.log_rpow hn_pos] at h1
    have hld_pos : 0 < Real.log (d n : ℝ) := lt_of_lt_of_le (mul_pos hα_pos hln_pos) hld_ge
    set rA := (n : ℝ) ^ (-γ / 2)
    have hrA_pos : 0 < rA := Real.rpow_pos_of_pos hn_pos _
    have h1mpn : 0 < 1 - pn n := by linarith
    have hterm : ∀ S ∈ (Finset.Icc k n).filter (fun S : ℕ => (n : ℝ) ^ β < (S : ℝ) ∧
      (S : ℝ) ≤ ε₁ * (n : ℝ)),
        modelRBG n (d n) k (m n) (pn n) S ≤ rA ^ S := by
      intro S hS
      rw [Finset.mem_filter, Finset.mem_Icc] at hS
      have hS1 : 1 ≤ S := by omega
      have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS1
      have hG1 := modelRBG_le_pow (m := m n) hkn hS.1.2 (by omega) hd_ge1 hp0'.le hp1'
      have h1d_le1 : (1 - 1 / (d n : ℝ)) ^ (n - S) ≤ 1 :=
        pow_le_one₀ (by rw [sub_nonneg, div_le_one hd_pos]; exact_mod_cast hd_ge1)
          (by linarith [div_pos zero_lt_one hd_pos])
      have hbase_le : (1 + pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k) ^ (m n) ≤
          Real.exp ((S : ℝ) * ((m n : ℝ) / (n : ℝ)) * (pn n / (1 - pn n)) * ε₁ ^ (k - 1)) := by
        have h1 : 1 + pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k ≤
            Real.exp (pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k) := by
          linarith [Real.add_one_le_exp (pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k)]
        calc _ ≤ (Real.exp (pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k)) ^ (m n) :=
              pow_le_pow_left₀ (by have := hp0'.le; positivity) h1 (m n)
          _ = Real.exp ((m n : ℝ) * (pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k)) := by
              rw [← Real.exp_nat_mul]
          _ ≤ Real.exp ((S : ℝ) * ((m n : ℝ) / (n : ℝ)) * (pn n / (1 - pn n)) * ε₁ ^ (k - 1)) := by
              refine Real.exp_le_exp.mpr ?_
              have hSk : ((S : ℝ) / (n : ℝ)) ^ k ≤ ((S : ℝ) / (n : ℝ)) * ε₁ ^ (k - 1) := by
                have hSn_le : (S : ℝ) / (n : ℝ) ≤ ε₁ := (div_le_iff₀ hn_pos).mpr hS.2.2
                conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) hSn_le (k - 1)) (by positivity)
              have h3 := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hSk (div_nonneg hp0'.le h1mpn.le))
                (Nat.cast_nonneg (m n))
              refine h3.trans_eq ?_; simp only [pn]; field_simp [hn_pos.ne']
      have hprod_le : (Nat.choose n S : ℝ) * (1 / (d n : ℝ)) ^ S ≤
          Real.exp ((S : ℝ) * (1 + Real.log (n : ℝ) - Real.log (S : ℝ) - Real.log (d n : ℝ))) := by
        have hmul_c : (Nat.choose n S : ℝ) * (1 / (d n : ℝ)) ^ S ≤
            (Real.exp 1 * (n : ℝ) / ((S : ℝ) * (d n : ℝ))) ^ S := by
          calc (Nat.choose n S : ℝ) * (1 / (d n : ℝ)) ^ S
              ≤ (Real.exp 1 * (n : ℝ) / (S : ℝ)) ^ S * (1 / (d n : ℝ)) ^ S :=
                mul_le_mul_of_nonneg_right (choose_le_exp_div_pow hS1) (by positivity)
            _ = (Real.exp 1 * (n : ℝ) / (S : ℝ) * (1 / (d n : ℝ))) ^ S := by rw [mul_pow]
            _ = (Real.exp 1 * (n : ℝ) / ((S : ℝ) * (d n : ℝ))) ^ S := by congr 1; ring
        refine hmul_c.trans_eq ?_
        have hpos_in : 0 < Real.exp 1 * (n : ℝ) / ((S : ℝ) * (d n : ℝ)) := by positivity
        rw [← Real.exp_log hpos_in, ← Real.exp_nat_mul,
          Real.log_div (mul_pos (Real.exp_pos 1) hn_pos).ne' (mul_pos hS_pos hd_pos).ne',
          Real.log_mul (Real.exp_pos 1).ne' hn_pos.ne',
          Real.log_mul hS_pos.ne' hd_pos.ne', Real.log_exp]
        congr 1; ring
      have hlogS : β * Real.log (n : ℝ) ≤ Real.log (S : ℝ) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos β) hS.2.1.le
        rwa [Real.log_rpow hn_pos] at h1
      have hExp_bound :
          1 + Real.log (n : ℝ) - Real.log (S : ℝ) - Real.log (d n : ℝ) +
            ((m n : ℝ) / (n : ℝ)) * (pn n / (1 - pn n)) * ε₁ ^ (k - 1) ≤
          (-γ / 2) * Real.log (n : ℝ) := by
        have hm_eq : (m n : ℝ) / (n : ℝ) =
            ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * Real.log (d n : ℝ) := by
          field_simp [hn_pos.ne', hld_pos.ne']
        rw [hm_eq]
        have h1 : 1 ≤ (γ / 4) * Real.log (n : ℝ) := (div_le_iff₀ hln_pos).mp h1ln
        have hcoeff : ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * (pn n / (1 - pn n)) *
            ε₁ ^ (k - 1) ≤ min (γ / 4) (1 / 24) := by
          have hpn_nn : 0 ≤ pn n / (1 - pn n) := div_nonneg hp0'.le (by linarith)
          exact (mul_le_mul_of_nonneg_right (mul_le_mul hmn_u hpn_u hpn_nn (by positivity))
            (by positivity)).trans hε₁_small
        have hld_term :
            -(1 - ((m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) * (pn n / (1 - pn n)) *
              ε₁ ^ (k - 1)) * Real.log (d n : ℝ) ≤
            -(1 - min (γ / 4) (1 / 24)) * (α * Real.log (n : ℝ)) := by
          have h1mc : 0 ≤ 1 - min (γ / 4) (1 / 24) := by
            have : min (γ / 4) (1 / 24) ≤ 1 / 24 := min_le_right _ _; linarith
          nlinarith only [hcoeff, hld_pos, hld_ge, h1mc]
        have hα_comb : 1 - β - (1 - min (γ / 4) (1 / 24)) * α ≤ -γ := by
          by_cases hβ0 : 1 - (1 / (k : ℝ) + α) / 2 ≤ 0
          · simp only [β, max_eq_left hβ0]
            have h1k : 1 / (k : ℝ) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hk_pos (by norm_num)]
              have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              linarith
            have hα32 : (3 : ℝ) / 2 ≤ α := by linarith
            have hγ_le : γ ≤ α / 4 := by
              simp only [γ]
              rw [div_le_div_iff₀ (show (0 : ℝ) < 4 * (k : ℝ) by positivity) (by norm_num)]
              linarith
            have hc1 : min (γ / 4) (1 / 24) ≤ 1 / 24 := min_le_right _ _
            nlinarith only [hα32, hγ_le, hc1, hα_pos]
          · push Not at hβ0
            simp only [β, max_eq_right hβ0.le]
            have hα2 : α ≤ 2 := by linarith [div_nonneg zero_le_one hk_pos.le]
            have hdiff : 1 - (1 - (1 / (k : ℝ) + α) / 2) - α = -2 * γ := by
              simp only [γ]; field_simp; ring
            have hc2 : min (γ / 4) (1 / 24) ≤ γ / 4 := min_le_left _ _
            nlinarith only [hα2, hdiff, hc2, hγ_pos, hα_pos]
        nlinarith only [h1, hlogS, hld_term, mul_le_mul_of_nonneg_right hα_comb hln_pos.le]
      calc _ ≤ (Nat.choose n S : ℝ) * (1 / (d n : ℝ)) ^ S *
              (1 + pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k) ^ (m n) := by
            have hnn1 : 0 ≤ (Nat.choose n S : ℝ) := Nat.cast_nonneg _
            have hnn2 : 0 ≤ (1 / (d n : ℝ)) ^ S := by positivity
            have hnn3 : 0 ≤ (1 + pn n / (1 - pn n) * ((S : ℝ) / (n : ℝ)) ^ k) ^ (m n) := by
              have := hp0'.le; positivity
            have hB1 : (Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) *
                (1 / (d n : ℝ)) ^ S ≤ (Nat.choose n S : ℝ) * (1 / (d n : ℝ)) ^ S := by
              simpa only [mul_one] using mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1d_le1 hnn1) hnn2
            exact hG1.trans (mul_le_mul_of_nonneg_right hB1 hnn3)
        _ ≤ Real.exp ((S : ℝ) * (1 + Real.log (n : ℝ) - Real.log (S : ℝ) - Real.log (d n : ℝ))) *
              Real.exp ((S : ℝ) * ((m n : ℝ) / (n : ℝ)) * (pn n / (1 - pn n)) * ε₁ ^ (k - 1)) :=
            mul_le_mul hprod_le hbase_le (by have := hp0'.le; positivity) (Real.exp_pos _).le
        _ = Real.exp ((S : ℝ) * (1 + Real.log (n : ℝ) - Real.log (S : ℝ) - Real.log (d n : ℝ) +
              ((m n : ℝ) / (n : ℝ)) * (pn n / (1 - pn n)) * ε₁ ^ (k - 1))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((S : ℝ) * ((-γ / 2) * Real.log (n : ℝ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hExp_bound hS_pos.le)
        _ = rA ^ S := by
            simp only [rA]; rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_nat_mul]; congr 1; ring
    calc _ ≤ ∑ S ∈ (Finset.Icc k n).filter (fun S : ℕ => (n : ℝ) ^ β < (S : ℝ) ∧
      (S : ℝ) ≤ ε₁ * (n : ℝ)),
            rA ^ S := Finset.sum_le_sum hterm
      _ ≤ ∑ S ∈ Finset.Icc 1 n, rA ^ S :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun S hS => Finset.mem_Icc.mpr ⟨by
                have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hS).1).1; omega,
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hS).1).2⟩)
            (fun _ _ _ => by positivity)
      _ ≤ rA / (1 - rA) := sum_geom_one_to_le hrA_pos.le hplt n
  have hPartB : ∀ᶠ n : ℕ in atTop,
      ∑ S ∈ (Finset.Icc k n).filter (fun S : ℕ => ε₁ * (n : ℝ) < (S : ℝ)),
        modelRBG n (d n) k (m n) (pn n) S ≤ ((n : ℝ) + 1) * ((1 / 2 : ℝ) ^ n) :=
    rangeB_sum_le_half_pow hk hp0 hp1 hkp hr0 hε₁_pos le_rfl hc₀_pos
      (by simp only [c₀, neg_neg]; exact le_refl _) hd_atTop hp_lim hm_lim
      (fun n => (Finset.Icc k n).filter fun S : ℕ => ε₁ * (n : ℝ) < (S : ℝ))
      (fun n S hS => by
        rw [Finset.mem_filter, Finset.mem_Icc] at hS
        exact ⟨hS.1.2, hS.2.le, by simpa using (show (S : ℝ) ≤ (n : ℝ) by exact_mod_cast hS.1.2)⟩)
  -- Combine Parts A1, A2, B and squeeze `∑ G(S) - 1` to 0
  have hDiff_ub : ∀ᶠ n : ℕ in atTop,
      (∑ S ∈ Finset.range (n + 1), modelRBG n (d n) k (m n) (pn n) S) - 1 ≤
        (Real.exp ((m n : ℝ) * (pn n / (1 - pn n)) * (n : ℝ) ^ (-(1 + α * (k : ℝ)) / 2)) - 1) +
        (n : ℝ) ^ (-γ / 2) / (1 - (n : ℝ) ^ (-γ / 2)) + ((n : ℝ) + 1) * ((1 / 2 : ℝ) ^ n) := by
    filter_upwards [hPartA1, hPartA2, hPartB, hd_ge, hp_lim.eventually (lt_mem_nhds hp0),
      hp_lim.eventually (gt_mem_nhds hp1), eventually_ge_atTop k, eventually_ge_atTop 2] with
      n hA1 hA2 hB hdn hp0' hp1' hkn hn2
    have hd_ge1 : 1 ≤ d n := by
      exact_mod_cast ((Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hα_pos.le).trans hdn)
    have hrew : (∑ S ∈ Finset.range (n + 1), modelRBG n (d n) k (m n) (pn n) S) - 1 =
        ∑ S ∈ Finset.Icc k n, (modelRBG n (d n) k (m n) (pn n) S -
          (Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) * (1 / (d n : ℝ)) ^ S) := by
      conv_lhs => arg 2; rw [← sum_binom_prob_eq_one n (d n)]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.sum_subset (s₁ := Finset.Icc k n)
        (fun S hS => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hS).2))
        fun S hSr hSnot => ?_).symm
      have hSk : S < k := by
        have := Finset.mem_range.mp hSr; rw [Finset.mem_Icc] at hSnot; omega
      simp only [modelRBG_eq]; rw [Nat.choose_eq_zero_of_lt hSk]; simp
    rw [hrew]
    have hsplit : (∑ S ∈ Finset.Icc k n, (modelRBG n (d n) k (m n) (pn n) S -
          (Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) * (1 / (d n : ℝ)) ^ S)) ≤
        (∑ S ∈ (Finset.Icc k n).filter (fun S : ℕ => (S : ℝ) ≤ (n : ℝ) ^ β),
          (modelRBG n (d n) k (m n) (pn n) S -
            (Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) * (1 / (d n : ℝ)) ^ S)) +
        (∑ S ∈ (Finset.Icc k n).filter (fun S : ℕ =>
          (n : ℝ) ^ β < (S : ℝ) ∧ (S : ℝ) ≤ ε₁ * (n : ℝ)), modelRBG n (d n) k (m n) (pn n) S) +
        (∑ S ∈ (Finset.Icc k n).filter (fun S : ℕ => ε₁ * (n : ℝ) < (S : ℝ)),
          modelRBG n (d n) k (m n) (pn n) S) := by
      have hterm : ∀ S ∈ Finset.Icc k n, (modelRBG n (d n) k (m n) (pn n) S -
            (Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) * (1 / (d n : ℝ)) ^ S) ≤
          (if (S : ℝ) ≤ (n : ℝ) ^ β then modelRBG n (d n) k (m n) (pn n) S -
              (Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) * (1 / (d n : ℝ)) ^ S else 0) +
          (if (n : ℝ) ^ β < (S : ℝ) ∧ (S : ℝ) ≤ ε₁ * (n : ℝ) then
            modelRBG n (d n) k (m n) (pn n) S else 0) +
          (if ε₁ * (n : ℝ) < (S : ℝ) then modelRBG n (d n) k (m n) (pn n) S else 0) := by
        intro S _
        have h1d : 0 ≤ 1 - 1 / (d n : ℝ) := by
          rw [sub_nonneg, div_le_one (by exact_mod_cast hd_ge1)]; exact_mod_cast hd_ge1
        have hBnn : 0 ≤ (Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n - S) *
            (1 / (d n : ℝ)) ^ S := by positivity
        have hGnn := modelRBG_nonneg (n := n) (k := k) (m := m n) hd_ge1 hp0'.le hp1' S
        by_cases h1 : (S : ℝ) ≤ (n : ℝ) ^ β
        · simp only [ite_eq_left h1,
            ite_eq_right (fun h : (n : ℝ) ^ β < (S : ℝ) ∧ _ => not_lt.mpr h1 h.1)]
          split_ifs <;> linarith
        · push Not at h1
          by_cases h2 : (S : ℝ) ≤ ε₁ * (n : ℝ)
          · simp only [ite_eq_right (not_le.mpr h1), ite_eq_left (And.intro h1 h2),
              ite_eq_right (not_lt.mpr h2)]
            linarith
          · push Not at h2
            simp only [ite_eq_right (not_le.mpr h1),
              ite_eq_right (fun h : _ ∧ (S : ℝ) ≤ ε₁ * (n : ℝ) => not_le.mpr h2 h.2),
              ite_eq_left h2]
            linarith
      calc _ ≤ ∑ S ∈ Finset.Icc k n,
              ((if (S : ℝ) ≤ (n : ℝ) ^ β then
                modelRBG n (d n) k (m n) (pn n) S -
                  (Nat.choose n S : ℝ) * (1 - 1 / (d n : ℝ)) ^ (n -
                    S) * (1 / (d n : ℝ)) ^ S else 0) +
              (if (n : ℝ) ^ β < (S : ℝ) ∧ (S : ℝ) ≤ ε₁ * (n : ℝ) then
                modelRBG n (d n) k (m n) (pn n) S else 0) +
              (if ε₁ * (n : ℝ) < (S : ℝ) then modelRBG n (d n) k (m n) (pn n) S else 0)) :=
            Finset.sum_le_sum hterm
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_filter]
    linarith
  have hLimA1 : Tendsto (fun n : ℕ =>
      Real.exp ((m n : ℝ) * (pn n / (1 - pn n)) * (n : ℝ) ^ (-(1 + α * (k : ℝ)) / 2)) - 1)
      atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ =>
        (m n : ℝ) * (pn n / (1 - pn n)) * (n : ℝ) ^ (-(1 + α * (k : ℝ)) / 2)) atTop (𝓝 0) := by
      have hbound : ∀ᶠ n : ℕ in atTop,
          (m n : ℝ) * (pn n / (1 - pn n)) * (n : ℝ) ^ (-(1 + α * (k : ℝ)) / 2) ≤
            (r + 1) * (p / (1 - p) + 1) * (n : ℝ) ^ (-(α * (k : ℝ) - 1) / 4) := by
        filter_upwards [hd_ge, hd_le, hm_lim.eventually (gt_mem_nhds (by linarith : r < r + 1)),
          (hp_lim.div (tendsto_const_nhds.sub hp_lim) h1mp.ne').eventually
            (gt_mem_nhds (by linarith : p / (1 - p) < p / (1 - p) + 1)),
          hp_lim.eventually (lt_mem_nhds hp0), hp_lim.eventually (gt_mem_nhds hp1),
          eventually_ge_atTop 2] with n hdn hdl hmn_u hpn_u hp0' hp1' hn2
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hmn_le : (m n : ℝ) ≤ (r + 1) * ((n : ℝ) * Real.log (d n : ℝ)) := by
          have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hld_pos : 0 < Real.log (d n : ℝ) := by
            have h2 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos α) hdn
            rw [Real.log_rpow hn_pos] at h2; linarith [mul_pos hα_pos hln]
          exact (div_le_iff₀ (mul_pos hn_pos hld_pos)).mp hmn_u.le
        have hpn_nn : 0 ≤ pn n / (1 - pn n) := div_nonneg hp0'.le (by linarith)
        have hpow_eq : (n : ℝ) * (n : ℝ) ^ ((α * (k : ℝ) - 1) / 4) *
            (n : ℝ) ^ (-(1 + α * (k : ℝ)) / 2) = (n : ℝ) ^ (-(α * (k : ℝ) - 1) / 4) := by
          nth_rw 1 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
        have h1 : (m n : ℝ) ≤ (r + 1) * ((n : ℝ) * (n : ℝ) ^ ((α * (k : ℝ) - 1) / 4)) :=
          hmn_le.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdl hn_pos.le) (by positivity))
        calc (m n : ℝ) * (pn n / (1 - pn n)) * (n : ℝ) ^ (-(1 + α * (k : ℝ)) / 2)
            ≤ ((r + 1) * ((n : ℝ) * (n : ℝ) ^ ((α * (k : ℝ) - 1) / 4))) * (p / (1 - p) + 1) *
                (n : ℝ) ^ (-(1 + α * (k : ℝ)) / 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h1 hpn_u.le hpn_nn (by positivity))
                (by positivity)
          _ = (r + 1) * (p / (1 - p) + 1) * ((n : ℝ) * (n : ℝ) ^ ((α * (k : ℝ) - 1) / 4) *
                (n : ℝ) ^ (-(1 + α * (k : ℝ)) / 2)) := by ring
          _ = (r + 1) * (p / (1 - p) + 1) * (n : ℝ) ^ (-(α * (k : ℝ) - 1) / 4) := by rw [hpow_eq]
      refine squeeze_zero' ?_ hbound ?_
      · filter_upwards [hp_lim.eventually (lt_mem_nhds hp0),
          hp_lim.eventually (gt_mem_nhds hp1)] with n hp0' hp1'
        have := hp0'.le; have h1mp' : 0 < 1 - pn n := by linarith
        positivity
      · have h0 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < (α * (k : ℝ) - 1) / 4 by
          positivity)).comp tendsto_natCast_atTop_atTop
        rw [show (0 : ℝ) = ((r + 1) * (p / (1 - p) + 1)) * 0 by ring]
        exact (h0.const_mul _).congr fun n => by dsimp only [Function.comp_def]; rw [neg_div]
    rw [show (0 : ℝ) = Real.exp 0 - 1 by simp]
    exact ((Real.continuous_exp.tendsto 0).comp harg).sub tendsto_const_nhds
  have hLimA2 : Tendsto (fun n : ℕ =>
      (n : ℝ) ^ (-γ / 2) / (1 - (n : ℝ) ^ (-γ / 2))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-γ / 2)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < γ / 2 by positivity)).comp
        tendsto_natCast_atTop_atTop
      simpa [neg_div, Function.comp_def] using this
    rw [show (0 : ℝ) = 0 / (1 - 0) by norm_num]
    exact h0.div (tendsto_const_nhds.sub h0) (by norm_num)
  have hDiff_zero : Tendsto (fun n : ℕ =>
      (∑ S ∈ Finset.range (n + 1), modelRBG n (d n) k (m n) (pn n) S) - 1) atTop (𝓝 0) :=
    squeeze_zero' (hge1.mono fun _ h => sub_nonneg.mpr h) hDiff_ub
      (by simpa using (hLimA1.add hLimA2).add tendsto_add_one_mul_half_pow)
  have hFinal : Tendsto (fun n : ℕ =>
      ((∑ S ∈ Finset.range (n + 1), modelRBG n (d n) k (m n) (pn n) S) - 1) + 1)
      atTop (𝓝 (0 + 1)) := hDiff_zero.add tendsto_const_nhds
  simpa only [sub_add_cancel, zero_add] using hFinal

end Papers.arxiv_2302_09512
