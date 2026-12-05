module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, "A class of graphs of zero
   Turán density in a hypercube", arXiv:2308.11366 (v1), https://arxiv.org/abs/2308.11366v1
   (Combinatorics, Probability and Computing, https://doi.org/10.1017/s0963548324000063). Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Binomial Bounds, Central Layer Ratios, and Averaging Lemmas

Real-analytic, binomial, and finite-averaging lemmas supporting hypercube layer and block
Turán-density arguments in Maria Axenovich, *"A class of graphs of zero Turán density in a
hypercube"* (`arXiv:2308.11366v1`):

- **Convex power-mean lower bound on sums of binomial coefficients**: pointwise bound
  $(\max(d - (k - 1), 0))^k \le k! \binom{d}{k}$ and finite-sum bound via power-mean convexity.
- **Central-layer binomial ratio and index bounds**: inductive ratio lower bounds
  $\binom{n}{j} \ge (1/2)^k \binom{n}{j - k}$ for $3j \le 2n$, algebraic characterizations of
  $x^{2/3}$, involution-invariant central-band bounds $n + 3 \le 3j \le 2n$, and nonemptiness of
  the central layer band via $\lfloor n / 2 \rfloor$.
- **Exact second and fourth central binomial moments and tail concentration**: closed-form
  identities $\sum_{i=0}^n (2i - n)^2 \binom{n}{i} = n 2^n$ and
  $\sum_{i=0}^n (2i - n)^4 \binom{n}{i} = n(3n - 2) 2^n$, together with the fourth-moment Markov
  tail bound for $|i - n/2| > n^{2/3}$.
- **Pigeonhole and subset-thinning averaging**: weighted finite-sum pigeonhole selection and
  uniform-subset double counting producing a subset $V' \subseteq V$ of size at least
  $|V| / 2^t$ avoiding bounded conflict sets $A_v$.

## Main declarations

- `Papers.arxiv_2308_11366.max_sub_pow_le_factorial_mul_choose`
- `Papers.arxiv_2308_11366.sum_choose_ge_of_sum_ge`
- `Papers.arxiv_2308_11366.half_pow_mul_choose_sub_le_choose`
- `Papers.arxiv_2308_11366.half_pow_le_choose_div_choose_sub`
- `Papers.arxiv_2308_11366.rpow_two_thirds_le_iff`
- `Papers.arxiv_2308_11366.lt_rpow_two_thirds_iff`
- `Papers.arxiv_2308_11366.central_layer_bounds`
- `Papers.arxiv_2308_11366.central_band_strict_bounds`
- `Papers.arxiv_2308_11366.half_mem_central_band`
- `Papers.arxiv_2308_11366.sum_range_two_mul_sub_sq_mul_choose`
- `Papers.arxiv_2308_11366.sum_range_two_mul_sub_pow_four_mul_choose`
- `Papers.arxiv_2308_11366.sum_choose_tail_le`
- `Papers.arxiv_2308_11366.exists_nat_mul_sum_choose_tail_lt`
- `Papers.arxiv_2308_11366.exists_mem_edge_ge_mul_of_sum_ge`
- `Papers.arxiv_2308_11366.exists_subset_disjoint_of_card_lt`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.11366v1`):
-  (star-counting convexity bound, central binomial ratio, and reflected-layer
  bounds): `sum_choose_ge_of_sum_ge`, `half_pow_mul_choose_sub_le_choose`,
  `half_pow_le_choose_div_choose_sub`, `central_layer_bounds`, `central_band_strict_bounds`.
-  (good-subset thinning via uniform two-colorings):
  `exists_subset_disjoint_of_card_lt`.
-  (fourth-moment hypercube tail bound and central-layer edge pigeonhole):
  `sum_range_two_mul_sub_pow_four_mul_choose`, `sum_choose_tail_le`,
  `exists_nat_mul_sum_choose_tail_lt`, `half_mem_central_band`, `exists_mem_edge_ge_mul_of_sum_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_11366

open scoped Finset

/-! ### Convexity and power-mean lower bounds on binomial coefficients -/

private lemma sub_pow_le_descFactorial {d m : ℕ} (hmd : m ≤ d) :
    (d + 1 - m) ^ m ≤ d.descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ d := Nat.le_of_succ_le hmd
    have h1 : d + 1 - (m + 1) = d - m := by omega
    have h2 : d - m ≤ d + 1 - m := by omega
    rw [h1, pow_succ', Nat.descFactorial_succ]
    exact Nat.mul_le_mul_left (d - m) ((Nat.pow_le_pow_left h2 m).trans (ih hm))

/-- For every natural number $d$ and every $k \ge 1$,
$(\max(d - (k - 1), 0))^k \le k! \binom{d}{k}$. -/
theorem max_sub_pow_le_factorial_mul_choose (d k : ℕ) (hk : 1 ≤ k) :
    (max ((d : ℝ) - ((k : ℝ) - 1)) 0) ^ k ≤ (k.factorial : ℝ) * (d.choose k : ℝ) := by
  rcases lt_or_ge d k with hdk | hkd
  · have hle : (d : ℝ) - ((k : ℝ) - 1) ≤ 0 := by
      have hd1 : d + 1 ≤ k := hdk
      have hd1' : (d : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hd1
      linarith
    rw [max_eq_right hle, zero_pow (by omega : k ≠ 0)]
    positivity
  · have hnat : (d + 1 - k) ^ k ≤ k.factorial * d.choose k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact sub_pow_le_descFactorial hkd
    have hcast : (((d + 1 - k : ℕ) : ℝ)) ^ k ≤ (k.factorial : ℝ) * (d.choose k : ℝ) := by
      exact_mod_cast hnat
    have heq : ((d + 1 - k : ℕ) : ℝ) = (d : ℝ) - ((k : ℝ) - 1) := by
      have hk_le : k ≤ d + 1 := by omega
      rw [Nat.cast_sub hk_le, Nat.cast_add, Nat.cast_one]
      ring
    have hnonneg : 0 ≤ (d : ℝ) - ((k : ℝ) - 1) := by
      rw [← heq]
      positivity
    rwa [max_eq_left hnonneg, ← heq]

/-- Discrete power-mean lower bound for sums of binomial coefficients: if $k \ge 1$, $S$ is
nonempty, and the average of $d$ over $S$ is at least $k - 1$, then
$\sum_{y \in S} \binom{d(y)}{k} \ge \frac{|S|}{k!} (\bar{d} - (k - 1))^k$. -/
theorem sum_choose_ge_of_sum_ge {α : Type*} (S : Finset α) (d : α → ℕ) {k : ℕ}
    (hk : 1 ≤ k) (hS : S.Nonempty)
    (hd : ((k : ℝ) - 1) * (#S : ℝ) ≤ ∑ y ∈ S, (d y : ℝ)) :
    ((∑ y ∈ S, (d y : ℝ)) / (#S : ℝ) - ((k : ℝ) - 1)) ^ k * (#S : ℝ) / (k.factorial : ℝ) ≤
      ∑ y ∈ S, ((d y).choose k : ℝ) := by
  have hScard : 0 < (#S : ℝ) := by exact_mod_cast hS.card_pos
  have hSne : (#S : ℝ) ≠ 0 := hScard.ne'
  have hkfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  let w : α → ℝ := fun _ ↦ (#S : ℝ)⁻¹
  let z : α → ℝ := fun y ↦ max ((d y : ℝ) - ((k : ℝ) - 1)) 0
  have hw_nonneg : ∀ y ∈ S, 0 ≤ w y := fun _ _ ↦ inv_nonneg.mpr hScard.le
  have hw_sum : ∑ y ∈ S, w y = 1 := by
    simp only [w, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hSne]
  have hz_nonneg : ∀ y ∈ S, 0 ≤ z y := fun y _ ↦ le_max_right _ _
  have hmean := Real.pow_arith_mean_le_arith_mean_pow S w z hw_nonneg hw_sum hz_nonneg k
  have hbase_nonneg : 0 ≤ (∑ y ∈ S, (d y : ℝ)) / (#S : ℝ) - ((k : ℝ) - 1) := by
    rw [sub_nonneg, le_div_iff₀ hScard]
    exact hd
  have hbase_le : (∑ y ∈ S, (d y : ℝ)) / (#S : ℝ) - ((k : ℝ) - 1) ≤ ∑ y ∈ S, w y * z y := by
    calc
      (∑ y ∈ S, (d y : ℝ)) / (#S : ℝ) - ((k : ℝ) - 1)
        = (#S : ℝ)⁻¹ * ∑ y ∈ S, ((d y : ℝ) - ((k : ℝ) - 1)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          field_simp [hSne]
      _ ≤ (#S : ℝ)⁻¹ * ∑ y ∈ S, z y :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ le_max_left _ _)
            (inv_nonneg.mpr hScard.le)
      _ = ∑ y ∈ S, w y * z y := by simp only [w, Finset.mul_sum]
  have hpow_le :
      ((∑ y ∈ S, (d y : ℝ)) / (#S : ℝ) - ((k : ℝ) - 1)) ^ k ≤ (∑ y ∈ S, w y * z y) ^ k :=
    pow_le_pow_left₀ hbase_nonneg hbase_le k
  have hrhs_le :
      ∑ y ∈ S, w y * z y ^ k ≤
        (#S : ℝ)⁻¹ * ((k.factorial : ℝ) * ∑ y ∈ S, ((d y).choose k : ℝ)) := by
    calc
      ∑ y ∈ S, w y * z y ^ k = (#S : ℝ)⁻¹ * ∑ y ∈ S, z y ^ k := by
        simp only [w, Finset.mul_sum]
      _ ≤ (#S : ℝ)⁻¹ * ∑ y ∈ S, (k.factorial : ℝ) * ((d y).choose k : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (inv_nonneg.mpr hScard.le)
        exact max_sub_pow_le_factorial_mul_choose (d y) k hk
      _ = (#S : ℝ)⁻¹ * ((k.factorial : ℝ) * ∑ y ∈ S, ((d y).choose k : ℝ)) := by
        rw [← Finset.mul_sum]
  have hcomb :
      ((∑ y ∈ S, (d y : ℝ)) / (#S : ℝ) - ((k : ℝ) - 1)) ^ k ≤
        (#S : ℝ)⁻¹ * ((k.factorial : ℝ) * ∑ y ∈ S, ((d y).choose k : ℝ)) :=
    hpow_le.trans (hmean.trans hrhs_le)
  rw [div_le_iff₀ hkfac]
  have hmul := mul_le_mul_of_nonneg_right hcomb hScard.le
  calc
    ((∑ y ∈ S, (d y : ℝ)) / (#S : ℝ) - ((k : ℝ) - 1)) ^ k * (#S : ℝ) ≤
        (#S : ℝ)⁻¹ * ((k.factorial : ℝ) * ∑ y ∈ S, ((d y).choose k : ℝ)) * (#S : ℝ) := hmul
    _ = (∑ y ∈ S, ((d y).choose k : ℝ)) * (k.factorial : ℝ) := by
        field_simp [hSne]

/-! ### Central-layer binomial ratio and exponent $2/3$ bounds -/

private lemma choose_le_two_mul_choose_succ {n m : ℕ} (hm : 3 * (m + 1) ≤ 2 * n) :
    n.choose m ≤ 2 * n.choose (m + 1) := by
  have hstep : m + 1 ≤ 2 * (n - m) := by omega
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos m)
  calc
    n.choose m * (m + 1) ≤ n.choose m * (2 * (n - m)) := Nat.mul_le_mul_left _ hstep
    _ = 2 * (n.choose m * (n - m)) := by ring
    _ = 2 * (n.choose (m + 1) * (m + 1)) := by rw [← Nat.choose_succ_right_eq]
    _ = 2 * n.choose (m + 1) * (m + 1) := by ring

/-- When $k \le j$ and $3 j \le 2 n$, $\binom{n}{j - k} \le 2^k \binom{n}{j}$. -/
theorem choose_sub_le_two_pow_mul_choose {n j k : ℕ} (hkj : k ≤ j) (hjn : 3 * j ≤ 2 * n) :
    n.choose (j - k) ≤ 2 ^ k * n.choose j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkj' : k ≤ j := Nat.le_of_succ_le hkj
    have hsub : j - k = j - (k + 1) + 1 := by omega
    have hm : 3 * (j - (k + 1) + 1) ≤ 2 * n := by omega
    calc
      n.choose (j - (k + 1)) ≤ 2 * n.choose (j - (k + 1) + 1) := choose_le_two_mul_choose_succ hm
      _ = 2 * n.choose (j - k) := by rw [← hsub]
      _ ≤ 2 * (2 ^ k * n.choose j) := Nat.mul_le_mul_left 2 (ih hkj')
      _ = 2 ^ (k + 1) * n.choose j := by ring

/-- Real-valued division-free binomial step bound: when $k \le j$ and $3 j \le 2 n$,
$(1 / 2)^k \binom{n}{j - k} \le \binom{n}{j}$. -/
theorem half_pow_mul_choose_sub_le_choose {n j k : ℕ} (hkj : k ≤ j) (hjn : 3 * j ≤ 2 * n) :
    (1 / 2 : ℝ) ^ k * (n.choose (j - k) : ℝ) ≤ (n.choose j : ℝ) := by
  have hcast : (n.choose (j - k) : ℝ) ≤ (2 : ℝ) ^ k * (n.choose j : ℝ) := by
    exact_mod_cast choose_sub_le_two_pow_mul_choose hkj hjn
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcast (inv_nonneg.mpr hpow_pos.le)
  calc
    (1 / 2 : ℝ) ^ k * (n.choose (j - k) : ℝ) = ((2 : ℝ) ^ k)⁻¹ * (n.choose (j - k) : ℝ) := by
      rw [one_div, inv_pow]
    _ ≤ ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * (n.choose j : ℝ)) := hmul
    _ = (n.choose j : ℝ) := inv_mul_cancel_left₀ hpow_pos.ne' _

/-- Ratio form of the central-layer binomial lower bound: when $k \le j$ and $3 j \le 2 n$,
$(1 / 2)^k \le \binom{n}{j} / \binom{n}{j - k}$. -/
theorem half_pow_le_choose_div_choose_sub {n j k : ℕ} (hkj : k ≤ j) (hjn : 3 * j ≤ 2 * n) :
    (1 / 2 : ℝ) ^ k ≤ (n.choose j : ℝ) / (n.choose (j - k) : ℝ) := by
  have hsub_le : j - k ≤ n := by omega
  have hpos : (0 : ℝ) < (n.choose (j - k) : ℝ) := by exact_mod_cast Nat.choose_pos hsub_le
  rw [le_div_iff₀ hpos]
  exact half_pow_mul_choose_sub_le_choose hkj hjn

private lemma rpow_two_thirds_pow_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = x ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- For nonnegative reals $x, y$, $x^{2/3} \le y$ if and only if $x^2 \le y^3$. -/
theorem rpow_two_thirds_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ ((2 : ℝ) / 3) ≤ y ↔ x ^ 2 ≤ y ^ 3 := by
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hx _) hy (by decide : (3 : ℕ) ≠ 0),
    rpow_two_thirds_pow_three hx]

/-- For nonnegative reals $x, y$, $y < x^{2/3}$ if and only if $y^3 < x^2$. -/
theorem lt_rpow_two_thirds_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y < x ^ ((2 : ℝ) / 3) ↔ y ^ 3 < x ^ 2 := by
  rw [← not_le, ← not_le, rpow_two_thirds_le_iff hx hy]

/-- For every $C > 0$, there exists $N \ge 1$ such that $C < n^{2/3}$ for all $n \ge N$. -/
theorem exists_nat_threshold_rpow_two_thirds {C : ℝ} (hC : 0 < C) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → C < (n : ℝ) ^ ((2 : ℝ) / 3) := by
  refine ⟨Nat.ceil (C ^ 3) + 1, Nat.le_add_left 1 _, fun n hn ↦ ?_⟩
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [lt_rpow_two_thirds_iff hn_nonneg hC.le]
  have hceil : C ^ 3 ≤ (Nat.ceil (C ^ 3) : ℝ) := Nat.le_ceil _
  have hn_cast : (Nat.ceil (C ^ 3) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_add_left 1 _).trans hn
  nlinarith

/-- For every $c > 0$, there exists $N \ge 8$ such that $n^{2/3} \le c n$ for all $n \ge N$. -/
theorem exists_nat_threshold_rpow_two_thirds_le_mul {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, 8 ≤ N ∧ ∀ n : ℕ, N ≤ n → (n : ℝ) ^ ((2 : ℝ) / 3) ≤ c * (n : ℝ) := by
  refine ⟨max 8 (Nat.ceil (c⁻¹ ^ 3)), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [rpow_two_thirds_le_iff hn_nonneg (by positivity)]
  have hceil : c⁻¹ ^ 3 ≤ (Nat.ceil (c⁻¹ ^ 3) : ℝ) := Nat.le_ceil _
  have hn_ge : (Nat.ceil (c⁻¹ ^ 3) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_right 8 (Nat.ceil (c⁻¹ ^ 3))).trans hn
  have hinv_le : c⁻¹ ^ 3 ≤ (n : ℝ) := hceil.trans hn_ge
  have hc3_pos : 0 < c ^ 3 := pow_pos hc 3
  have hmul : 1 ≤ c ^ 3 * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hinv_le hc3_pos.le
    rwa [← mul_pow, mul_inv_cancel₀ hc.ne', one_pow] at h1
  nlinarith [sq_nonneg (n : ℝ)]

/-- For $n \ge 512$ and any central layer index $j$ satisfying
$n / 2 - n^{2/3} \le j \le n / 2 + n^{2/3}$, both $j$ and its reflection $n + 1 - j$ lie in
$[1, n]$ and satisfy the central-third inequalities $n \le 3 m$ and $3 m \le 2 n$. -/
theorem central_layer_bounds {n j : ℕ} (hn : 512 ≤ n)
    (hlo : (n : ℝ) / 2 - (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (j : ℝ))
    (hhi : (j : ℝ) ≤ (n : ℝ) / 2 + (n : ℝ) ^ ((2 : ℝ) / 3)) :
    (1 ≤ j ∧ j ≤ n) ∧ (n ≤ 3 * j ∧ 3 * j ≤ 2 * n) ∧
      (n ≤ 3 * (n + 1 - j) ∧ 3 * (n + 1 - j) ≤ 2 * n) := by
  have hn_cast : (512 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) / 8 := by
    rw [rpow_two_thirds_le_iff (by positivity) (by positivity)]
    nlinarith
  have hj_lo : (n : ℝ) ≤ 3 * (j : ℝ) := by linarith
  have hj_hi : 3 * (j : ℝ) ≤ 2 * (n : ℝ) := by linarith
  have hnj : n ≤ 3 * j := by exact_mod_cast hj_lo
  have hjn : 3 * j ≤ 2 * n := by exact_mod_cast hj_hi
  have hj1 : 1 ≤ j := by omega
  have hjn_le : j ≤ n := by omega
  have hsym_lo_r : (n : ℝ) ≤ 3 * ((n : ℝ) + 1 - (j : ℝ)) := by linarith
  have hsym_hi_r : 3 * ((n : ℝ) + 1 - (j : ℝ)) ≤ 2 * (n : ℝ) := by linarith
  have hcast_sym : ((n + 1 - j : ℕ) : ℝ) = (n : ℝ) + 1 - (j : ℝ) := by
    have hj_le_succ : j ≤ n + 1 := by omega
    rw [Nat.cast_sub hj_le_succ, Nat.cast_add, Nat.cast_one]
  rw [← hcast_sym] at hsym_lo_r hsym_hi_r
  refine ⟨⟨hj1, hjn_le⟩, ⟨hnj, hjn⟩, ⟨?_, ?_⟩⟩
  · exact_mod_cast hsym_lo_r
  · exact_mod_cast hsym_hi_r

/-- For $n \ge 512$ and $n / 2 - n^{2/3} \le j \le n / 2 + n^{2/3}$, the layer index $j$ satisfies
the reflection-invariant inequalities $n + 3 \le 3 j$ and $3 j \le 2 n$ (which are exchanged by the
involution $j \mapsto n + 1 - j$). -/
theorem central_band_strict_bounds {n j : ℕ} (hn : 512 ≤ n)
    (hlo : (n : ℝ) / 2 - (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (j : ℝ))
    (hhi : (j : ℝ) ≤ (n : ℝ) / 2 + (n : ℝ) ^ ((2 : ℝ) / 3)) :
    n + 3 ≤ 3 * j ∧ 3 * j ≤ 2 * n := by
  have hn_cast : (512 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) / 8 := by
    rw [rpow_two_thirds_le_iff (by positivity) (by positivity)]
    nlinarith
  have hj_lo : (n : ℝ) + 3 ≤ 3 * (j : ℝ) := by linarith
  have hj_hi : 3 * (j : ℝ) ≤ 2 * (n : ℝ) := by linarith
  exact ⟨by exact_mod_cast hj_lo, by exact_mod_cast hj_hi⟩

/-- For every $n \ge 8$, the midpoint index $\lfloor n / 2 \rfloor$ lies in $[1, n]$ and belongs
to the central band $[n / 2 - n^{2/3}, n / 2 + n^{2/3}]$. -/
theorem half_mem_central_band {n : ℕ} (hn : 8 ≤ n) :
    (1 ≤ n / 2 ∧ n / 2 ≤ n) ∧
      (n : ℝ) / 2 - (n : ℝ) ^ ((2 : ℝ) / 3) ≤ ((n / 2 : ℕ) : ℝ) ∧
      ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 + (n : ℝ) ^ ((2 : ℝ) / 3) := by
  have hn_cast : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow : (4 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg (by positivity) _)
      (by decide : (3 : ℕ) ≠ 0), rpow_two_thirds_pow_three (by positivity)]
    nlinarith
  have hdiv_lo : n - 1 ≤ 2 * (n / 2) := by omega
  have hdiv_hi : 2 * (n / 2) ≤ n := by omega
  have hdiv_lo_r : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
    have h1 : ((n - 1 : ℕ) : ℝ) ≤ ((2 * (n / 2) : ℕ) : ℝ) := by exact_mod_cast hdiv_lo
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h1
    exact h1
  have hdiv_hi_r : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdiv_hi
  refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩ <;> linarith

/-! ### Exact second and fourth central binomial moments and tail concentration -/

private lemma sum_range_choose_real (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = (2 : ℝ) ^ n := by
  exact_mod_cast Nat.sum_range_choose n

private lemma sum_range_succ_choose_two_mul_sub (g : ℝ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1 + 1),
        g (2 * (i : ℝ) - ((n + 1 : ℕ) : ℝ)) * ((n + 1).choose i : ℝ) =
      ∑ i ∈ Finset.range (n + 1),
        (g (2 * (i : ℝ) - (n : ℝ) - 1) + g (2 * (i : ℝ) - (n : ℝ) + 1)) * (n.choose i : ℝ) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_sub, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hsplit :
      ∑ i ∈ Finset.range (n + 1),
          g (2 * ((i + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * ((n + 1).choose (i + 1) : ℝ) =
        (∑ i ∈ Finset.range (n + 1),
            g (2 * ((i + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * (n.choose i : ℝ)) +
          ∑ i ∈ Finset.range (n + 1),
            g (2 * ((i + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * (n.choose (i + 1) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.choose_succ_succ n i]
    push_cast
    ring
  rw [hsplit, add_assoc]
  have hshift :
      (∑ i ∈ Finset.range (n + 1),
            g (2 * ((i + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * (n.choose (i + 1) : ℝ)) +
          g (-((n + 1 : ℕ) : ℝ)) =
        ∑ i ∈ Finset.range (n + 1),
          g (2 * (i : ℝ) - (n : ℝ) - 1) * (n.choose i : ℝ) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, mul_zero, add_zero]
    have h1 := Finset.sum_range_succ'
      (fun i ↦ g (2 * (i : ℝ) - ((n + 1 : ℕ) : ℝ)) * (n.choose i : ℝ)) n
    simp only [Nat.cast_zero, mul_zero, zero_sub, Nat.choose_zero_right, Nat.cast_one,
      mul_one] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    push_cast
    ring
  rw [hshift, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have harg : 2 * ((i + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 2 * (i : ℝ) - (n : ℝ) + 1 := by
    push_cast
    ring
  rw [harg, ← add_mul]

/-- Exact second central binomial moment:
$\sum_{i=0}^n (2i - n)^2 \binom{n}{i} = n 2^n$. -/
theorem sum_range_two_mul_sub_sq_mul_choose (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (2 * (i : ℝ) - (n : ℝ)) ^ 2 * (n.choose i : ℝ) =
      (n : ℝ) * (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ_choose_two_mul_sub (fun x ↦ x ^ 2) n]
    have hexp :
        ∑ i ∈ Finset.range (n + 1),
            ((2 * (i : ℝ) - (n : ℝ) - 1) ^ 2 + (2 * (i : ℝ) - (n : ℝ) + 1) ^ 2) *
              (n.choose i : ℝ) =
          2 * (∑ i ∈ Finset.range (n + 1), (2 * (i : ℝ) - (n : ℝ)) ^ 2 * (n.choose i : ℝ)) +
            2 * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hexp, ih, sum_range_choose_real]
    push_cast
    ring

/-- Exact fourth central binomial moment:
$\sum_{i=0}^n (2i - n)^4 \binom{n}{i} = n (3n - 2) 2^n$. -/
theorem sum_range_two_mul_sub_pow_four_mul_choose (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (2 * (i : ℝ) - (n : ℝ)) ^ 4 * (n.choose i : ℝ) =
      (n : ℝ) * (3 * (n : ℝ) - 2) * (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ_choose_two_mul_sub (fun x ↦ x ^ 4) n]
    have hexp :
        ∑ i ∈ Finset.range (n + 1),
            ((2 * (i : ℝ) - (n : ℝ) - 1) ^ 4 + (2 * (i : ℝ) - (n : ℝ) + 1) ^ 4) *
              (n.choose i : ℝ) =
          2 * (∑ i ∈ Finset.range (n + 1), (2 * (i : ℝ) - (n : ℝ)) ^ 4 * (n.choose i : ℝ)) +
            12 * (∑ i ∈ Finset.range (n + 1), (2 * (i : ℝ) - (n : ℝ)) ^ 2 * (n.choose i : ℝ)) +
            2 * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hexp, ih, sum_range_two_mul_sub_sq_mul_choose, sum_range_choose_real]
    push_cast
    ring

/-- Cleared-denominator fourth-moment tail bound: for every natural number $n$,
$16 n^{8/3} \sum_{|i - n/2| > n^{2/3}} \binom{n}{i} \le 3 n^2 2^n$. -/
theorem mul_sum_choose_tail_le (n : ℕ) :
    16 * (n : ℝ) ^ ((8 : ℝ) / 3) *
      ∑ i ∈ (Finset.range (n + 1)).filter
        (fun i : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3) < |(i : ℝ) - (n : ℝ) / 2|),
        (n.choose i : ℝ) ≤
      3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hrpow8 : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ (4 : ℕ) = (n : ℝ) ^ ((8 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nonneg]
    norm_num
  calc
    16 * (n : ℝ) ^ ((8 : ℝ) / 3) *
        ∑ i ∈ (Finset.range (n + 1)).filter
          (fun i : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3) < |(i : ℝ) - (n : ℝ) / 2|),
          (n.choose i : ℝ)
      = ∑ i ∈ (Finset.range (n + 1)).filter
          (fun i : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3) < |(i : ℝ) - (n : ℝ) / 2|),
          16 * (n : ℝ) ^ ((8 : ℝ) / 3) * (n.choose i : ℝ) := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ (Finset.range (n + 1)).filter
          (fun i : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3) < |(i : ℝ) - (n : ℝ) / 2|),
          (2 * (i : ℝ) - (n : ℝ)) ^ 4 * (n.choose i : ℝ) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hlt : (n : ℝ) ^ ((2 : ℝ) / 3) < |(i : ℝ) - (n : ℝ) / 2| :=
          (Finset.mem_filter.mp hi).2
        have habs : 2 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ |2 * (i : ℝ) - (n : ℝ)| := by
          have heq : 2 * |(i : ℝ) - (n : ℝ) / 2| = |2 * (i : ℝ) - (n : ℝ)| := by
            rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
            ring_nf
          linarith
        have hpow4 : (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) ^ 4 ≤ |2 * (i : ℝ) - (n : ℝ)| ^ 4 :=
          pow_le_pow_left₀ (by positivity) habs 4
        have habs4 : |2 * (i : ℝ) - (n : ℝ)| ^ 4 = (2 * (i : ℝ) - (n : ℝ)) ^ 4 := by
          have hsq : |2 * (i : ℝ) - (n : ℝ)| ^ 2 = (2 * (i : ℝ) - (n : ℝ)) ^ 2 := sq_abs _
          calc
            |2 * (i : ℝ) - (n : ℝ)| ^ 4 = (|2 * (i : ℝ) - (n : ℝ)| ^ 2) ^ 2 := by ring
            _ = ((2 * (i : ℝ) - (n : ℝ)) ^ 2) ^ 2 := by rw [hsq]
            _ = (2 * (i : ℝ) - (n : ℝ)) ^ 4 := by ring
        have h16 : 16 * (n : ℝ) ^ ((8 : ℝ) / 3) ≤ (2 * (i : ℝ) - (n : ℝ)) ^ 4 := by
          rw [mul_pow, hrpow8, habs4] at hpow4
          linarith
        exact mul_le_mul_of_nonneg_right h16 (Nat.cast_nonneg _)
    _ ≤ ∑ i ∈ Finset.range (n + 1), (2 * (i : ℝ) - (n : ℝ)) ^ 4 * (n.choose i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = (n : ℝ) * (3 * (n : ℝ) - 2) * (2 : ℝ) ^ n :=
        sum_range_two_mul_sub_pow_four_mul_choose n
    _ ≤ 3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by
        have hpow2 : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
        nlinarith

/-- Fourth-moment binomial tail bound: for every $n \ge 1$,
$\sum_{|i - n/2| > n^{2/3}} \binom{n}{i} \le \frac{3}{16} n^{-2/3} 2^n$. -/
theorem sum_choose_tail_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ (Finset.range (n + 1)).filter
        (fun i : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3) < |(i : ℝ) - (n : ℝ) / 2|),
        (n.choose i : ℝ) ≤
      (3 / 16 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmul := mul_le_mul_of_nonneg_left (mul_sum_choose_tail_le n)
    (by positivity : (0 : ℝ) ≤ (1 / 16 : ℝ) * (n : ℝ) ^ (-(8 / 3 : ℝ)))
  have hlhs :
      (1 / 16 : ℝ) * (n : ℝ) ^ (-(8 / 3 : ℝ)) * (16 * (n : ℝ) ^ ((8 : ℝ) / 3)) = 1 := by
    calc
      (1 / 16 : ℝ) * (n : ℝ) ^ (-(8 / 3 : ℝ)) * (16 * (n : ℝ) ^ ((8 : ℝ) / 3))
        = (n : ℝ) ^ (-(8 / 3 : ℝ)) * (n : ℝ) ^ ((8 : ℝ) / 3) := by ring
      _ = (n : ℝ) ^ (-(8 / 3 : ℝ) + (8 : ℝ) / 3) := (Real.rpow_add hn_pos _ _).symm
      _ = 1 := by norm_num
  have hrhs :
      (1 / 16 : ℝ) * (n : ℝ) ^ (-(8 / 3 : ℝ)) * (3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) =
        (3 / 16 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ n := by
    have hrpow : (n : ℝ) ^ (-(8 / 3 : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
      norm_num
    calc
      (1 / 16 : ℝ) * (n : ℝ) ^ (-(8 / 3 : ℝ)) * (3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n)
        = (3 / 16 : ℝ) * ((n : ℝ) ^ (-(8 / 3 : ℝ)) * (n : ℝ) ^ 2) * (2 : ℝ) ^ n := by ring
      _ = (3 / 16 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ n := by rw [hrpow]
  calc
    ∑ i ∈ (Finset.range (n + 1)).filter
        (fun i : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3) < |(i : ℝ) - (n : ℝ) / 2|),
        (n.choose i : ℝ)
      = (1 / 16 : ℝ) * (n : ℝ) ^ (-(8 / 3 : ℝ)) *
          (16 * (n : ℝ) ^ ((8 : ℝ) / 3) *
            ∑ i ∈ (Finset.range (n + 1)).filter
              (fun i : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3) < |(i : ℝ) - (n : ℝ) / 2|),
              (n.choose i : ℝ)) := by rw [← mul_assoc, hlhs, one_mul]
    _ ≤ (1 / 16 : ℝ) * (n : ℝ) ^ (-(8 / 3 : ℝ)) * (3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) := hmul
    _ = (3 / 16 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ n := hrhs

/-- Threshold form of the hypercube tail edge bound: for every $\delta > 0$, there exists $N \ge 8$
such that for all $n \ge N$,
$n \sum_{|i - n/2| > n^{2/3}} \binom{n}{i} < \delta n 2^{n - 1}$. -/
theorem exists_nat_mul_sum_choose_tail_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 8 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (n : ℝ) * ∑ i ∈ (Finset.range (n + 1)).filter
          (fun i : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3) < |(i : ℝ) - (n : ℝ) / 2|),
          (n.choose i : ℝ) <
        δ * ((n * 2 ^ (n - 1) : ℕ) : ℝ) := by
  obtain ⟨N₀, _, hN₀⟩ := exists_nat_threshold_rpow_two_thirds (by positivity : 0 < 3 / (8 * δ))
  refine ⟨max 8 N₀, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn8 : 8 ≤ n := (le_max_left 8 N₀).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hgt : 3 / (8 * δ) < (n : ℝ) ^ ((2 : ℝ) / 3) := hN₀ n ((le_max_right 8 N₀).trans hn)
  have htail := mul_le_mul_of_nonneg_left (sum_choose_tail_le hn1) hn_pos.le
  have hcast_q : ((n * 2 ^ (n - 1) : ℕ) : ℝ) = (n : ℝ) * (2 : ℝ) ^ (n - 1) := by push_cast; rfl
  have hpow2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn1]
    ring
  have hrpow_inv : (n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hcoef : (3 / 8 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) < δ := by
    have hgt' : 3 < (n : ℝ) ^ ((2 : ℝ) / 3) * (8 * δ) :=
      (div_lt_iff₀ (by positivity : 0 < 8 * δ)).mp hgt
    have h1 : (3 / 8 : ℝ) < δ * (n : ℝ) ^ ((2 : ℝ) / 3) := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hn_pos (-(2 / 3 : ℝ)))
    calc
      (3 / 8 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) =
          (n : ℝ) ^ (-(2 / 3 : ℝ)) * (3 / 8 : ℝ) := mul_comm _ _
      _ < (n : ℝ) ^ (-(2 / 3 : ℝ)) * (δ * (n : ℝ) ^ ((2 : ℝ) / 3)) := h2
      _ = δ * ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / 3)) := by ring
      _ = δ := by rw [hrpow_inv, mul_one]
  have hq_pos : 0 < (n : ℝ) * (2 : ℝ) ^ (n - 1) := by positivity
  calc
    (n : ℝ) * ∑ i ∈ (Finset.range (n + 1)).filter
        (fun i : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3) < |(i : ℝ) - (n : ℝ) / 2|),
        (n.choose i : ℝ)
      ≤ (n : ℝ) * ((3 / 16 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ n) := htail
    _ = ((3 / 8 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ))) * ((n : ℝ) * (2 : ℝ) ^ (n - 1)) := by
        rw [hpow2]
        ring
    _ < δ * ((n : ℝ) * (2 : ℝ) ^ (n - 1)) := mul_lt_mul_of_pos_right hcoef hq_pos
    _ = δ * ((n * 2 ^ (n - 1) : ℕ) : ℝ) := by rw [hcast_q]

/-! ### Finite-sum pigeonhole and conflict-free subset thinning -/

/-- Weighted finite-sum pigeonhole principle: if $S$ is nonempty and
$\gamma \sum_{i \in S} w_i \le \sum_{i \in S} e_i$, then some $i \in S$ satisfies
$\gamma w_i \le e_i$. -/
theorem exists_mem_edge_ge_mul_of_sum_ge {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    (w e : ι → ℝ) {γ : ℝ} (hsum : γ * ∑ i ∈ S, w i ≤ ∑ i ∈ S, e i) :
    ∃ i ∈ S, γ * w i ≤ e i := by
  by_contra! hlt
  have hstrict := Finset.sum_lt_sum_of_nonempty hS hlt
  rw [← Finset.mul_sum] at hstrict
  linarith

/-- Uniform-coloring subset thinning: given a finite set $V$ and conflict sets $A_v$ with
$v \notin A_v$ and $|A_v| < t$ for every $v \in V$, there exists a subset $V' \subseteq V$ of
cardinality at least $|V| / 2^t$ such that $A_v$ is disjoint from $V'$ for every $v \in V'$. -/
theorem exists_subset_disjoint_of_card_lt {α : Type*} (V : Finset α) (A : α → Finset α)
    {t : ℕ} (hv : ∀ v ∈ V, v ∉ A v) (ht : ∀ v ∈ V, #(A v) < t) :
    ∃ V' ⊆ V, (#V : ℝ) / (2 : ℝ) ^ t ≤ (#V' : ℝ) ∧ ∀ v ∈ V', Disjoint (A v) V' := by
  classical
  let good : Finset α → Finset α := fun R ↦ V.filter (fun v ↦ v ∈ R ∧ Disjoint (A v) R)
  have hgood_sub : ∀ R, good R ⊆ V := fun R ↦ Finset.filter_subset _ V
  have hgood_disj : ∀ R, ∀ v ∈ good R, Disjoint (A v) (good R) := by
    intro R v hvR
    have hv_prop := (Finset.mem_filter.mp hvR).2
    exact hv_prop.2.mono_right fun u hu ↦ (Finset.mem_filter.mp hu).2.1
  have hdouble :
      ∑ R ∈ V.powerset, #(good R) =
        ∑ v ∈ V, #(V.powerset.filter (fun R ↦ v ∈ R ∧ Disjoint (A v) R)) := by
    simp only [good, Finset.card_filter]
    exact Finset.sum_comm
  have hv_bound :
      ∀ v ∈ V, 2 ^ #V ≤ 2 ^ t * #(V.powerset.filter (fun R ↦ v ∈ R ∧ Disjoint (A v) R)) := by
    intro v hvV
    let W : Finset α := (V.erase v) \ A v
    have hvW : v ∉ W := Finset.notMem_sdiff_of_notMem_left (Finset.notMem_erase v V)
    have hinj : Set.InjOn (insert v) (W.powerset : Set (Finset α)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have hvS₁ : v ∉ S₁ := fun h ↦ hvW ((Finset.mem_powerset.mp hS₁) h)
      have hvS₂ : v ∉ S₂ := fun h ↦ hvW ((Finset.mem_powerset.mp hS₂) h)
      have herase := congr_arg (fun T : Finset α ↦ T.erase v) heq
      simpa only [Finset.erase_insert hvS₁, Finset.erase_insert hvS₂] using herase
    have himg_sub :
        W.powerset.image (insert v) ⊆ V.powerset.filter (fun R ↦ v ∈ R ∧ Disjoint (A v) R) := by
      intro R hR
      rcases Finset.mem_image.mp hR with ⟨S, hS, rfl⟩
      have hSW : S ⊆ W := Finset.mem_powerset.mp hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_insert_self v S, ?_⟩
      · exact Finset.insert_subset hvV
          (hSW.trans ((Finset.sdiff_subset).trans (Finset.erase_subset v V)))
      · exact Finset.disjoint_insert_right.mpr
          ⟨hv v hvV, disjoint_sdiff_self_right.mono_right hSW⟩
    have hW_card : 2 ^ #W ≤ #(V.powerset.filter (fun R ↦ v ∈ R ∧ Disjoint (A v) R)) := by
      calc
        2 ^ #W = #(W.powerset) := (Finset.card_powerset W).symm
        _ = #(W.powerset.image (insert v)) := (Finset.card_image_of_injOn hinj).symm
        _ ≤ #(V.powerset.filter (fun R ↦ v ∈ R ∧ Disjoint (A v) R)) := Finset.card_le_card himg_sub
    have hV_sub : V ⊆ insert v (W ∪ A v) := by
      intro x hxV
      by_cases hxv : x = v
      · exact hxv ▸ Finset.mem_insert_self v (W ∪ A v)
      · refine Finset.mem_insert_of_mem ?_
        by_cases hxA : x ∈ A v
        · exact Finset.mem_union_right _ hxA
        · exact Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hxV⟩, hxA⟩)
    have hV_le : #V ≤ #W + t := by
      have hc1 : #V ≤ #(insert v (W ∪ A v)) := Finset.card_le_card hV_sub
      have hc2 : #(insert v (W ∪ A v)) ≤ #(W ∪ A v) + 1 := Finset.card_insert_le _ _
      have hc3 : #(W ∪ A v) ≤ #W + #(A v) := Finset.card_union_le _ _
      have hc4 : #(A v) < t := ht v hvV
      omega
    calc
      2 ^ #V ≤ 2 ^ (#W + t) := Nat.pow_le_pow_right (by decide : 0 < 2) hV_le
      _ = 2 ^ t * 2 ^ #W := by rw [pow_add, mul_comm]
      _ ≤ 2 ^ t * #(V.powerset.filter (fun R ↦ v ∈ R ∧ Disjoint (A v) R)) :=
          Nat.mul_le_mul_left _ hW_card
  have hsum_nat : #V * 2 ^ #V ≤ 2 ^ t * ∑ R ∈ V.powerset, #(good R) := by
    rw [hdouble, Finset.mul_sum]
    calc
      #V * 2 ^ #V = ∑ _v ∈ V, 2 ^ #V := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ V, 2 ^ t * #(V.powerset.filter (fun R ↦ v ∈ R ∧ Disjoint (A v) R)) :=
          Finset.sum_le_sum hv_bound
  have hsum_real :
      (#V : ℝ) * (2 : ℝ) ^ #V ≤ (2 : ℝ) ^ t * ∑ R ∈ V.powerset, (#(good R) : ℝ) := by
    exact_mod_cast hsum_nat
  have hpow_t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have havg :
      (1 : ℝ) * ∑ _R ∈ V.powerset, (#V : ℝ) / (2 : ℝ) ^ t ≤
        ∑ R ∈ V.powerset, (#(good R) : ℝ) := by
    rw [one_mul, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_assoc', div_le_iff₀ hpow_t_pos]
    linarith
  obtain ⟨R, _, hR⟩ := exists_mem_edge_ge_mul_of_sum_ge
    ⟨∅, Finset.empty_mem_powerset V⟩ (fun _ ↦ (#V : ℝ) / (2 : ℝ) ^ t) (fun R ↦ (#(good R) : ℝ))
    havg
  rw [one_mul] at hR
  exact ⟨good R, hgood_sub R, hR, hgood_disj R⟩

end Papers.arxiv_2308_11366
