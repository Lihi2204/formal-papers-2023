module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh J. Bagul, "Stringent bounds for the
   non-zero Bernoulli numbers", arXiv:2303.14532 (v1), https://arxiv.org/abs/2303.14532.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14532.SievedZetaSmallPrimeCert

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial

/-!
# Logarithmic-Derivative Sign Inequality for Prime-Sieved Zeta Functions

This module establishes the key derivative-sign inequality
$\zeta_m(x) - 1 < \sum_{n=0}^\infty \frac{\log p_{m+n} / \log p_m}{p_{m+n}^x - 1}$
for all $m \ge 1$ and $x \ge 2$ used in Theorems 2.6 and 2.8 of Yogesh J. Bagul,
"Stringent bounds for the non-zero Bernoulli numbers" (`arXiv:2303.14532v1`).
For $m = 1$, a 4-term prime estimate suffices; for $2 \le m \le 134$,
`Papers.arxiv_2303_14532.sum_diff_pos_of_two_le_134` supplies the certified partial-sum bound;
and for $m \ge 135$ ($p_m \ge 769$), Chebyshev/Bertrand central-binomial prime-counting bounds
combined with a mod-30 sieved tail bound yield uniform domination.

## Main declarations
* `Papers.arxiv_2303_14532.sievedZetaReal_sub_one_lt_log_ratio_sum`:
  $\zeta_m(x) - 1 < \sum_{n=0}^\infty \frac{\log p_{m+n} / \log p_m}{p_{m+n}^x - 1}$ for
  $m \ge 1$ and $x \ge 2$.
-/

namespace Papers.arxiv_2303_14532

open scoped Nat

private lemma mem_range_lt {a b : ℕ} (h : a ∈ Finset.range b) : a < b := Finset.mem_range.mp h
private lemma nth_prime_prime (n : ℕ) : Nat.Prime (Nat.nth Nat.Prime n) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
private lemma nth_prime_two_le (n : ℕ) : 2 ≤ Nat.nth Nat.Prime n := (nth_prime_prime n).two_le
private lemma nth_prime_pos (n : ℕ) : 0 < Nat.nth Nat.Prime n := (nth_prime_prime n).pos
private lemma nth_prime_cast_pos (n : ℕ) : (0 : ℝ) < Nat.nth Nat.Prime n :=
  Nat.cast_pos.mpr (nth_prime_pos n)
private lemma one_lt_nth_prime_cast (n : ℕ) : (1 : ℝ) < Nat.nth Nat.Prime n := by
  exact_mod_cast (nth_prime_prime n).one_lt
private lemma nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime
private lemma nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := by
  have h0 : Nat.count Nat.Prime 2 = 0 := by decide
  rw [← h0, Nat.nth_count Nat.prime_two]
private lemma nth_prime_ge_add_two (n : ℕ) : n + 2 ≤ Nat.nth Nat.Prime n := by
  induction n with
  | zero => rw [nth_prime_zero]
  | succ n ih => have := nth_prime_strictMono (Nat.lt_add_one n); omega
private lemma nth_prime_rpow_sub_one_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < (Nat.nth Nat.Prime n : ℝ) ^ x - 1 := by
  linarith [Real.one_lt_rpow (one_lt_nth_prime_cast n) hx]

private lemma nth_prime_small_vals :
    Nat.nth Nat.Prime 1 = 3 ∧ Nat.nth Nat.Prime 2 = 5 ∧ Nat.nth Nat.Prime 3 = 7 ∧
    Nat.nth Nat.Prime 4 = 11 ∧ Nat.nth Nat.Prime 5 = 13 ∧ Nat.nth Nat.Prime 6 = 17 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : Nat.count Nat.Prime 3 = 1 := by decide
    rw [← h, Nat.nth_count (by decide)]
  · have h : Nat.count Nat.Prime 5 = 2 := by decide
    rw [← h, Nat.nth_count (by decide)]
  · have h : Nat.count Nat.Prime 7 = 3 := by decide
    rw [← h, Nat.nth_count (by decide)]
  · have h : Nat.count Nat.Prime 11 = 4 := by decide
    rw [← h, Nat.nth_count (by decide)]
  · have h : Nat.count Nat.Prime 13 = 5 := by decide
    rw [← h, Nat.nth_count (by decide)]
  · have h : Nat.count Nat.Prime 17 = 6 := by decide
    rw [← h, Nat.nth_count (by decide)]

private def primesUpTo23 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def isPrime800 (n : ℕ) : Bool :=
  2 ≤ n && primesUpTo23.all (fun d ↦ n == d || n % d != 0)

private lemma prime_le_28_mem : ∀ d ∈ List.range 29, Nat.Prime d → d ∈ primesUpTo23 := by decide
private lemma primesUpTo23_prime : ∀ d ∈ primesUpTo23, Nat.Prime d := by decide

private lemma isPrime800_iff {n : ℕ} (hn : n ≤ 800) : isPrime800 n = true ↔ Nat.Prime n := by
  constructor
  · intro h
    simp only [isPrime800, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    by_contra hnp
    have hmin_p : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmin_le : n.minFac ≤ 28 := by nlinarith
    have hmem := prime_le_28_mem n.minFac (List.mem_range.mpr (by omega)) hmin_p
    rcases h.2 n.minFac hmem with heq | hmod
    · exact hnp (heq ▸ hmin_p)
    · exact hmod (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))
  · intro hp
    simp only [isPrime800, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    refine ⟨hp.two_le, fun d hd ↦ ?_⟩
    rcases eq_or_ne n d with rfl | hne
    · exact Or.inl rfl
    · refine Or.inr fun hmod ↦ hne ?_
      exact (hp.dvd_iff_eq (primesUpTo23_prime d hd).ne_one).mp (Nat.dvd_of_mod_eq_zero hmod)

private def countPrimesFast : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, a, acc => countPrimesFast k (a + 1) (if isPrime800 a then acc + 1 else acc)

private lemma countPrimesFast_spec : ∀ (k a acc : ℕ), a + k ≤ 800 →
    Nat.count Nat.Prime (a + k) + acc = Nat.count Nat.Prime a + countPrimesFast k a acc
  | 0, a, acc, _ => by simp [countPrimesFast]
  | k + 1, a, acc, hle => by
    rw [countPrimesFast, show a + (k + 1) = (a + 1) + k by omega]
    have ih := countPrimesFast_spec k (a + 1) (if isPrime800 a then acc + 1 else acc) (by omega)
    rw [Nat.count_succ] at ih
    by_cases hp : Nat.Prime a
    · have hsp : isPrime800 a = true := (isPrime800_iff (by omega)).mpr hp
      split_ifs at ih ⊢; omega
    · have hsp : isPrime800 a = false :=
        Bool.eq_false_iff.mpr fun h ↦ hp ((isPrime800_iff (by omega)).mp h)
      rw [hsp] at ih ⊢; split_ifs at ih ⊢ <;> first | contradiction | omega

private lemma countChunk0 : countPrimesFast 400 0 0 = 78 := by decide +kernel
private lemma countChunk1 : countPrimesFast 369 400 0 = 57 := by decide +kernel

private lemma nth_prime_135_ge : 769 ≤ Nat.nth Nat.Prime 135 := by
  have h0 := countPrimesFast_spec 400 0 0 (by omega)
  have h1 := countPrimesFast_spec 369 400 0 (by omega)
  have hc0 : Nat.count Nat.Prime 0 = 0 := by decide
  rw [countChunk0, hc0] at h0
  rw [countChunk1] at h1
  simp only [Nat.zero_add, Nat.add_zero] at h0
  simp only [Nat.add_zero] at h1
  norm_num at h1
  have h : Nat.count Nat.Prime 769 = 135 := by omega
  have hp769 : Nat.Prime 769 := (isPrime800_iff (by norm_num : 769 ≤ 800)).mp (by decide +kernel)
  rw [← h, Nat.nth_count hp769]

private lemma hasSum_diff_atTop_zero {g : ℕ → ℝ} (hant : Antitone g)
    (hlim : Filter.Tendsto g Filter.atTop (nhds 0)) : HasSum (fun n ↦ g n - g (n + 1)) (g 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr (hant (Nat.le_add_right n 1)))]
  simp_rw [Finset.sum_range_sub' g]; simpa using tendsto_const_nhds.sub hlim

private lemma hasSum_inv_sq_sub_inv_sq_step {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    HasSum (fun n : ℕ ↦ 1 / (a + c * (n : ℝ)) ^ 2 - 1 / (a + c * ((n + 1 : ℕ) : ℝ)) ^ 2)
      (1 / a ^ 2) := by
  have hinf := Filter.tendsto_atTop_add_const_left Filter.atTop a
    (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)
  have hsq_inf : Filter.Tendsto (fun n : ℕ ↦ (a + c * (n : ℝ)) ^ 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hinf.eventually_ge_atTop (max 1 b))
    exact ⟨N, fun n hn ↦ le_trans (le_max_right 1 b)
      (by nlinarith [hN n hn, le_max_left (1 : ℝ) b])⟩
  have h := hasSum_diff_atTop_zero
    (fun m n hmn ↦ one_div_le_one_div_of_le (by positivity) (by gcongr))
    (tendsto_const_nhds.div_atTop hsq_inf)
  simpa using h

private lemma rpow_sub_two_mul_sq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    a ^ (x - 2) * a ^ 2 = a ^ x := by
  rw [show a ^ (2 : ℕ) = a ^ (2 : ℝ) by norm_num, ← Real.rpow_add ha, sub_add_cancel]

private lemma two_le_rpow_of_two_le {a x : ℝ} (ha : 2 ≤ a) (hx : 2 ≤ x) : 2 ≤ a ^ x :=
  (by conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith) : (2 : ℝ) ≤ 2 ^ x).trans
    (Real.rpow_le_rpow (by norm_num) ha (by linarith))

private lemma neg_div_le_neg_div_of_le {c a b : ℝ} (hc : c ≤ 0) (hb : 0 < b) (hab : b ≤ a) :
    c / b ≤ c / a :=
  neg_le_neg_iff.mp (by simpa [neg_div] using div_le_div_of_nonneg_left (neg_nonneg.mpr hc) hb hab)

private lemma rpow_sub_one_ge_mul_sq_sub_one {P x : ℝ} (hP : 1 ≤ P) (hx : 2 ≤ x) :
    P ^ (x - 2) * (P ^ 2 - 1) ≤ P ^ x - 1 := by
  have h1 := Real.one_le_rpow hP (by linarith : 0 ≤ x - 2)
  have h2 := rpow_sub_two_mul_sq (by linarith : 0 < P) x; nlinarith

private lemma log_two_bounds : (693 / 1000 : ℝ) < Real.log 2 ∧ Real.log 2 < 694 / 1000 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    let e0 := Real.exp (693 / 4096000 : ℝ)
    have h1 : (4095307 / 4096000 : ℝ) ≤ Real.exp (-(693 / 4096000 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(693 / 4096000 : ℝ))]
    have hprod : e0 * Real.exp (-(693 / 4096000 : ℝ)) = 1 := by
      dsimp only [e0]; rw [← Real.exp_add]; norm_num
    have he0_nonneg : 0 ≤ e0 := Real.exp_nonneg _
    have h2 : e0 ≤ 4096000 / 4095307 := by nlinarith [Real.exp_pos (693 / 4096000 : ℝ)]
    have p1 : e0 ^ 2 ≤ 1000338464801 / 1000000000000 :=
      (pow_le_pow_left₀ he0_nonneg h2 2).trans (by norm_num)
    have p2 : e0 ^ 4 ≤ 1000677044161 / 1000000000000 := by
      rw [show e0 ^ 4 = (e0 ^ 2) ^ 2 by ring]
      exact (pow_le_pow_left₀ (by positivity) p1 2).trans (by norm_num)
    have p3 : e0 ^ 8 ≤ 1001354546711 / 1000000000000 := by
      rw [show e0 ^ 8 = (e0 ^ 4) ^ 2 by ring]
      exact (pow_le_pow_left₀ (by positivity) p2 2).trans (by norm_num)
    have p4 : e0 ^ 16 ≤ 1002710928219 / 1000000000000 := by
      rw [show e0 ^ 16 = (e0 ^ 8) ^ 2 by ring]
      exact (pow_le_pow_left₀ (by positivity) p3 2).trans (by norm_num)
    have p5 : e0 ^ 32 ≤ 1005429205570 / 1000000000000 := by
      rw [show e0 ^ 32 = (e0 ^ 16) ^ 2 by ring]
      exact (pow_le_pow_left₀ (by positivity) p4 2).trans (by norm_num)
    have p6 : e0 ^ 64 ≤ 1010887887414 / 1000000000000 := by
      rw [show e0 ^ 64 = (e0 ^ 32) ^ 2 by ring]
      exact (pow_le_pow_left₀ (by positivity) p5 2).trans (by norm_num)
    have p7 : e0 ^ 128 ≤ 1021894320921 / 1000000000000 := by
      rw [show e0 ^ 128 = (e0 ^ 64) ^ 2 by ring]
      exact (pow_le_pow_left₀ (by positivity) p6 2).trans (by norm_num)
    have p8 : e0 ^ 256 ≤ 1044268003131 / 1000000000000 := by
      rw [show e0 ^ 256 = (e0 ^ 128) ^ 2 by ring]
      exact (pow_le_pow_left₀ (by positivity) p7 2).trans (by norm_num)
    have p9 : e0 ^ 512 ≤ 1090495662364 / 1000000000000 := by
      rw [show e0 ^ 512 = (e0 ^ 256) ^ 2 by ring]
      exact (pow_le_pow_left₀ (by positivity) p8 2).trans (by norm_num)
    have p10 : e0 ^ 1024 ≤ 1189180789635 / 1000000000000 := by
      rw [show e0 ^ 1024 = (e0 ^ 512) ^ 2 by ring]
      exact (pow_le_pow_left₀ (by positivity) p9 2).trans (by norm_num)
    have p11 : e0 ^ 2048 ≤ 1414150950437 / 1000000000000 := by
      rw [show e0 ^ 2048 = (e0 ^ 1024) ^ 2 by ring]
      exact (pow_le_pow_left₀ (by positivity) p10 2).trans (by norm_num)
    have p12 : e0 ^ 4096 < 2 := by
      rw [show e0 ^ 4096 = (e0 ^ 2048) ^ 2 by ring]
      exact (pow_le_pow_left₀ (by positivity) p11 2).trans_lt (by norm_num)
    have h4096 : Real.exp (693 / 1000 : ℝ) = e0 ^ (4096 : ℕ) := by
      dsimp only [e0]; rw [← Real.exp_nat_mul]; norm_num
    rwa [h4096]
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 694 / 1000) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h; linarith

private lemma log_ratio_sub_sieved_nonneg_of_sq_le {m n : ℕ} {x : ℝ} (hx : 2 ≤ x)
    (hsq : (Nat.nth Nat.Prime m : ℝ) ^ 2 ≤ (Nat.nth Nat.Prime (m + n) : ℝ)) :
    0 ≤ (Real.log (Nat.nth Nat.Prime (m + n) : ℝ) / Real.log (Nat.nth Nat.Prime m : ℝ) -
      sievedZetaReal (m + n + 1) x) / ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1) := by
  have hlog_ge2 : 2 ≤ Real.log (Nat.nth Nat.Prime (m + n) : ℝ) /
      Real.log (Nat.nth Nat.Prime m : ℝ) := by
    rw [le_div_iff₀ (Real.log_pos (one_lt_nth_prime_cast m))]
    have h1 := Real.log_le_log (sq_pos_of_pos (nth_prime_cast_pos m)) hsq
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  exact div_nonneg (by linarith [sievedZetaReal_le_two (m + n + 1) hx])
    (nth_prime_rpow_sub_one_pos (m + n) (by linarith)).le

private lemma sum_diff_pos_m1 {x : ℝ} (hx : 2 ≤ x) :
    0 < ∑' n : ℕ,
      ((Real.log (Nat.nth Nat.Prime (1 + n) : ℝ) / Real.log (Nat.nth Nat.Prime 1 : ℝ) -
        sievedZetaReal (1 + n + 1) x) / ((Nat.nth Nat.Prime (1 + n) : ℝ) ^ x - 1)) := by
  have hx1 : (1 : ℝ) < x := by linarith
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := nth_prime_small_vals
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let f : ℕ → ℝ := fun n ↦
    (Real.log (Nat.nth Nat.Prime (1 + n) : ℝ) / Real.log (Nat.nth Nat.Prime 1 : ℝ) -
      sievedZetaReal (1 + n + 1) x) / ((Nat.nth Nat.Prime (1 + n) : ℝ) ^ x - 1)
  have hsum_f : Summable f :=
    (((summable_log_nthPrime_div_rpow_sub_one 1 hx1).div_const
      (Real.log (Nat.nth Nat.Prime 1 : ℝ))).sub
      (hasSum_sievedZetaReal_sub_one 1 hx1).summable).congr fun _ ↦ by ring
  let W : ℝ := (15 : ℝ) ^ (x - 2)
  have hW_pos : 0 < W := Real.rpow_pos_of_pos (by norm_num) _
  have hW_ge : ∀ {q : ℝ}, 1 ≤ q → q ≤ 15 → q ^ (x - 2) ≤ W := fun hq1 hq15 ↦
    Real.rpow_le_rpow (by linarith) hq15 (by linarith)
  have hf0 : -(1 / 32) / W ≤ f 0 := by
    dsimp only [f]; simp only [Nat.add_zero]; rw [hp1]; push_cast
    rw [div_self hlog3_pos.ne', ← neg_sub (sievedZetaReal 2 x) 1, neg_div]
    have hs2 : sievedZetaReal 2 x - 1 ≤ (1 / 4) / (5 : ℝ) ^ (x - 2) := by
      have h := sievedZetaReal_sub_one_le 2 hx; rw [hp2] at h; push_cast at h
      rw [div_div, mul_comm]; norm_num at h ⊢; exact h
    have hden : 8 * (3 : ℝ) ^ (x - 2) ≤ (3 : ℝ) ^ x - 1 := by
      have h := rpow_sub_one_ge_mul_sq_sub_one (by norm_num : (1 : ℝ) ≤ 3) hx; linarith
    have hratio : (sievedZetaReal 2 x - 1) / ((3 : ℝ) ^ x - 1) ≤
        ((1 / 4) / (5 : ℝ) ^ (x - 2)) / (8 * (3 : ℝ) ^ (x - 2)) :=
      (div_le_div_of_nonneg_right hs2
        (by linarith [two_le_rpow_of_two_le (by norm_num : (2 : ℝ) ≤ 3) hx])).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    have hW15 : (5 : ℝ) ^ (x - 2) * (3 : ℝ) ^ (x - 2) = W := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num [W]
    have heq : ((1 / 4) / (5 : ℝ) ^ (x - 2)) / (8 * (3 : ℝ) ^ (x - 2)) = (1 / 32) / W := by
      rw [← hW15, div_div]; field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) _).ne',
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne']; ring
    linarith [show -(1 / 32) / W = -((1 / 32) / W) by ring,
      show -(sievedZetaReal 2 x - 1) / (3 ^ x - 1) = -((sievedZetaReal 2 x - 1) / (3 ^ x - 1)) by
        ring]
  have hterm_pos_bound : ∀ (n : ℕ) (p c : ℝ),
      Nat.nth Nat.Prime (1 + n) = p →
      2 ≤ p → p ≤ 15 → 0 ≤ c →
      c + sievedZetaReal (1 + n + 1) x ≤ Real.log p / Real.log 3 →
      (c / p ^ 2) / W ≤ f n := fun n p c hpn hp2' hp15 hc hnum ↦ by
    dsimp only [f]; rw [hp1, hpn]; push_cast
    have hpx_sub : p ^ x - 1 ≤ p ^ 2 * W := by
      have h1 : p ^ x = p ^ 2 * p ^ (x - 2) := by
        rw [← rpow_sub_two_mul_sq (by linarith) x]; ring
      have h2 := mul_le_mul_of_nonneg_left (hW_ge (by linarith) hp15) (sq_nonneg p)
      linarith
    have hden_pos : 0 < p ^ x - 1 := by linarith [two_le_rpow_of_two_le hp2' hx]
    have hnum_nn : 0 ≤ Real.log p / Real.log 3 - sievedZetaReal (1 + n + 1) x := by linarith
    rw [div_div]
    exact div_le_div₀ hnum_nn (by linarith) hden_pos hpx_sub
  have hf1 : ((7 / 30) / (5 : ℝ) ^ 2) / W ≤ f 1 := by
    refine hterm_pos_bound 1 5 (7 / 30) (by exact_mod_cast hp2) (by norm_num) (by norm_num)
      (by norm_num) ?_
    have hs3 : sievedZetaReal 3 x ≤ 1 + 1 / 6 := by
      have h := sievedZetaReal_sub_one_le 3 hx; rw [hp3] at h; push_cast at h
      have hpow1 := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 7) (by linarith : 0 ≤ x - 2)
      have h1 := div_le_self (a := 1 / (6 : ℝ)) (by norm_num) hpow1
      linarith [show (1 : ℝ) / ((7 : ℝ) ^ (x - 2) * (7 - 1)) = (1 / 6) / (7 : ℝ) ^ (x - 2) by
        rw [div_div]; ring]
    have hlog5 : 7 / 5 ≤ Real.log 5 / Real.log 3 := by
      rw [le_div_iff₀ hlog3_pos, div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 5),
        mul_comm _ 5]
      have h1 := Real.log_lt_log (by positivity)
        (by norm_num : (3 : ℝ) ^ (7 : ℕ) < (5 : ℝ) ^ (5 : ℕ))
      rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
    linarith
  have hf2 : ((13 / 20) / (7 : ℝ) ^ 2) / W ≤ f 2 := by
    refine hterm_pos_bound 2 7 (13 / 20) (by exact_mod_cast hp3) (by norm_num) (by norm_num)
      (by norm_num) ?_
    have hs4 : sievedZetaReal 4 x ≤ 1 + 1 / 10 := by
      have h := sievedZetaReal_sub_one_le 4 hx; rw [hp4] at h; push_cast at h
      have hpow1 := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 11) (by linarith : 0 ≤ x - 2)
      have h1 := div_le_self (a := 1 / (10 : ℝ)) (by norm_num) hpow1
      linarith [show (1 : ℝ) / ((11 : ℝ) ^ (x - 2) * (11 - 1)) = (1 / 10) / (11 : ℝ) ^ (x - 2) by
        rw [div_div]; ring]
    have hlog7 : 7 / 4 ≤ Real.log 7 / Real.log 3 := by
      rw [le_div_iff₀ hlog3_pos, div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 4),
        mul_comm _ 4]
      have h1 := Real.log_lt_log (by positivity)
        (by norm_num : (3 : ℝ) ^ (7 : ℕ) < (7 : ℝ) ^ (4 : ℕ))
      rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
    linarith
  have hf3 : ((11 / 12) / (11 : ℝ) ^ 2) / W ≤ f 3 := by
    refine hterm_pos_bound 3 11 (11 / 12) (by exact_mod_cast hp4) (by norm_num) (by norm_num)
      (by norm_num) ?_
    have hs5 : sievedZetaReal 5 x ≤ 1 + 1 / 12 := by
      have h := sievedZetaReal_sub_one_le 5 hx; rw [hp5] at h; push_cast at h
      have hpow1 := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 13) (by linarith : 0 ≤ x - 2)
      have h1 := div_le_self (a := 1 / (12 : ℝ)) (by norm_num) hpow1
      linarith [show (1 : ℝ) / ((13 : ℝ) ^ (x - 2) * (13 - 1)) = (1 / 12) / (13 : ℝ) ^ (x - 2) by
        rw [div_div]; ring]
    have hlog11 : 2 ≤ Real.log 11 / Real.log 3 := by
      rw [le_div_iff₀ hlog3_pos]
      have h1 := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ (2 : ℕ) < 11)
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    linarith
  have hf4 : ((61 / 48) / (13 : ℝ) ^ 2) / W ≤ f 4 := by
    refine hterm_pos_bound 4 13 (61 / 48) (by exact_mod_cast hp5) (by norm_num) (by norm_num)
      (by norm_num) ?_
    have hs6 : sievedZetaReal 6 x ≤ 1 + 1 / 16 := by
      have h := sievedZetaReal_sub_one_le 6 hx; rw [hp6] at h; push_cast at h
      have hpow1 := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 17) (by linarith : 0 ≤ x - 2)
      have h1 := div_le_self (a := 1 / (16 : ℝ)) (by norm_num) hpow1
      linarith [show (1 : ℝ) / ((17 : ℝ) ^ (x - 2) * (17 - 1)) = (1 / 16) / (17 : ℝ) ^ (x - 2) by
        rw [div_div]; ring]
    have hlog13 : 7 / 3 ≤ Real.log 13 / Real.log 3 := by
      rw [le_div_iff₀ hlog3_pos, div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 3),
        mul_comm _ 3]
      have h1 := Real.log_lt_log (by positivity)
        (by norm_num : (3 : ℝ) ^ (7 : ℕ) < (13 : ℝ) ^ (3 : ℕ))
      rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith
    linarith
  have htail : ∀ n ∉ Finset.range 5, 0 ≤ f n := fun n hn ↦ by
    have hn5 : 5 ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
    have hle : (Nat.nth Nat.Prime 1 : ℝ) ^ 2 ≤ (Nat.nth Nat.Prime (1 + n) : ℝ) := by
      have h1 := nth_prime_strictMono.monotone (by omega : 4 ≤ 1 + n)
      rw [hp1, hp4] at *; exact_mod_cast (by omega : 3 ^ 2 ≤ Nat.nth Nat.Prime (1 + n))
    exact log_ratio_sub_sieved_nonneg_of_sq_le hx hle
  have hpart := hsum_f.sum_le_tsum (Finset.range 5) htail
  have hsum5 : ∑ n ∈ Finset.range 5, f n = f 0 + f 1 + f 2 + f 3 + f 4 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hnum_pos : (0 : ℝ) < -(1 / 32) + (7 / 30) / 5 ^ 2 + (13 / 20) / 7 ^ 2 +
      (11 / 12) / 11 ^ 2 + (61 / 48) / 13 ^ 2 := by norm_num
  have hcomb : (-(1 / 32) + (7 / 30) / (5 : ℝ) ^ 2 + (13 / 20) / (7 : ℝ) ^ 2 +
      (11 / 12) / (11 : ℝ) ^ 2 + (61 / 48) / (13 : ℝ) ^ 2) / W ≤
      f 0 + f 1 + f 2 + f 3 + f 4 := by
    rw [add_div, add_div, add_div, add_div]; linarith
  exact lt_of_lt_of_le (div_pos hnum_pos hW_pos) (hcomb.trans (hsum5 ▸ hpart))

private lemma coprime30_of_mod {d : ℕ} (h2 : d % 2 ≠ 0) (h3 : d % 3 ≠ 0) (h5 : d % 5 ≠ 0) :
    Nat.Coprime 30 d := by
  have hlt : d % 30 < 30 := Nat.mod_lt d (by norm_num)
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
  interval_cases h : d % 30 <;> first | omega | decide

private lemma coprime30_card_le {a : ℕ} :
    ((Finset.Ico a (a + 30)).filter (Nat.Coprime 30)).card ≤ 8 := by
  have hsub : Finset.image (· % 30) ((Finset.Ico a (a + 30)).filter (Nat.Coprime 30)) ⊆
      (Finset.range 30).filter (Nat.Coprime 30) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨d, hd, rfl⟩
    have hcop := (Finset.mem_filter.mp hd).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt d (by norm_num)), ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec] at hcop
    rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
  have hinj : Set.InjOn (· % 30) ↑((Finset.Ico a (a + 30)).filter (Nat.Coprime 30)) := by
    intro d₁ hd₁ d₂ hd₂ heq
    dsimp only at heq
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hd₁).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hd₂).1
    omega
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans (by decide)

private lemma sievedZetaReal_sub_one_le_mod30 {k : ℕ} (hk3 : 3 ≤ k)
    (hp769 : 769 ≤ Nat.nth Nat.Prime k) {x : ℝ} (hx : 2 ≤ x) :
    sievedZetaReal k x - 1 ≤ (7 / 25) / (Nat.nth Nat.Prime k : ℝ) ^ (x - 1) := by
  let p : ℕ := Nat.nth Nat.Prime k
  let pr : ℝ := (p : ℝ)
  have hp_ge : (769 : ℝ) ≤ pr := by dsimp only [pr, p]; exact_mod_cast hp769
  have hp_pos : 0 < pr := by linarith
  let term : ℕ → ℝ := fun d ↦
    if (∀ n ∈ Finset.range k, ¬ Nat.nth Nat.Prime n ∣ d) ∧ 1 < d then 1 / (d : ℝ) ^ x else 0
  have hsub1 : HasSum term (sievedZetaReal k x - 1) := by
    refine ((hasSum_sievedZetaReal k (by linarith)).sub
      (hasSum_ite_eq 1 (1 : ℝ))).congr_fun fun d ↦ ?_
    rcases eq_or_ne d 1 with rfl | hd1
    · have h1 : (∀ n ∈ Finset.range k, ¬ Nat.nth Nat.Prime n ∣ 1) ∧ (1 : ℕ) ≠ 0 :=
        ⟨fun n _ ↦ (nth_prime_prime n).not_dvd_one, one_ne_zero⟩
      dsimp only [term]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 (Nat.lt_irrefl 1)),
        ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Nat.cast_one, Real.one_rpow, div_one, sub_self]
    · simp [term, hd1, (by omega : 1 < d ↔ d ≠ 0)]
  have hterm_supp : ∀ d : ℕ, term d ≠ 0 → p ≤ d ∧ Nat.Coprime 30 d := by
    intro d hd
    dsimp only [term] at hd; split_ifs at hd with hcond
    · refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        have hmin_p : d.minFac.Prime := Nat.minFac_prime (by omega)
        have hmin_lt : d.minFac < Nat.nth Nat.Prime k :=
          lt_of_le_of_lt (Nat.minFac_le (by omega)) hlt
        have hc_lt : Nat.count Nat.Prime d.minFac < k := by
          by_contra hge; push Not at hge
          have hle := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hge
          rw [Nat.nth_count hmin_p] at hle
          exact not_lt_of_ge hle hmin_lt
        have hdvd : Nat.nth Nat.Prime (Nat.count Nat.Prime d.minFac) ∣ d := by
          rw [Nat.nth_count hmin_p]; exact Nat.minFac_dvd d
        exact hcond.1 (Nat.count Nat.Prime d.minFac) (Finset.mem_range.mpr hc_lt) hdvd
      · obtain ⟨hp1, hp2, _⟩ := nth_prime_small_vals
        have hnd2 : ¬ 2 ∣ d := nth_prime_zero ▸ hcond.1 0 (Finset.mem_range.mpr (by omega))
        have hnd3 : ¬ 3 ∣ d := hp1 ▸ hcond.1 1 (Finset.mem_range.mpr (by omega))
        have hnd5 : ¬ 5 ∣ d := hp2 ▸ hcond.1 2 (Finset.mem_range.mpr (by omega))
        exact coprime30_of_mod (fun h ↦ hnd2 (Nat.dvd_of_mod_eq_zero h))
          (fun h ↦ hnd3 (Nat.dvd_of_mod_eq_zero h))
          (fun h ↦ hnd5 (Nat.dvd_of_mod_eq_zero h))
    · exact absurd rfl hd
  have hblock0 : ∑ d ∈ Finset.Ico p (p + 30), term d ≤ 8 / pr ^ x := by
    have hfilt : ∑ d ∈ Finset.Ico p (p + 30), term d =
        ∑ d ∈ (Finset.Ico p (p + 30)).filter (Nat.Coprime 30), term d := by
      rw [← Finset.sum_subset (Finset.filter_subset (Nat.Coprime 30) _)]
      intro d _ hd_not
      by_contra hne
      exact hd_not (Finset.mem_filter.mpr ⟨‹_›, (hterm_supp d hne).2⟩)
    rw [hfilt]
    have hle : ∑ d ∈ (Finset.Ico p (p + 30)).filter (Nat.Coprime 30), term d ≤
        ∑ _ ∈ (Finset.Ico p (p + 30)).filter (Nat.Coprime 30), (1 / pr ^ x) := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hd_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1
      have hd_ge : pr ≤ (d : ℝ) := by dsimp only [pr]; exact_mod_cast hd_ico.1
      dsimp only [term]; split_ifs with hcond
      · exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp_pos x)
          (Real.rpow_le_rpow hp_pos.le hd_ge (by linarith))
      · positivity
    refine hle.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr coprime30_card_le)
      (Real.rpow_nonneg hp_pos.le x)
  have hblock_succ : ∀ j : ℕ,
      ∑ d ∈ Finset.Ico (p + 30 * (j + 1)) (p + 30 * (j + 2)), term d ≤
        (8 / (30 * pr ^ (x - 2))) *
          (1 / (pr + 30 * (j : ℝ)) - 1 / (pr + 30 * ((j + 1 : ℕ) : ℝ))) := by
    intro j
    let B := (Finset.Ico (p + 30 * (j + 1)) (p + 30 * (j + 2))).filter (Nat.Coprime 30)
    have hB_eq : B = (Finset.Ico (p + 30 * (j + 1))
        ((p + 30 * (j + 1)) + 30)).filter (Nat.Coprime 30) := by
      congr 1
    have hfilt : ∑ d ∈ Finset.Ico (p + 30 * (j + 1)) (p + 30 * (j + 2)), term d =
        ∑ d ∈ B, term d := by
      rw [← Finset.sum_subset (Finset.filter_subset (Nat.Coprime 30) _)]
      intro d _ hd_not
      by_contra hne
      exact hd_not (Finset.mem_filter.mpr ⟨‹_›, (hterm_supp d hne).2⟩)
    rw [hfilt]
    have hle : ∑ d ∈ B, term d ≤
        ∑ _ ∈ B, (1 / (pr ^ (x - 2) * (pr + 30 * ((j + 1 : ℕ) : ℝ)) ^ 2)) := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hd_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1
      dsimp only [term]; split_ifs with hcond
      · have hd_ge : pr + 30 * ((j + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
          dsimp only [pr]; exact_mod_cast hd_ico.1
        have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
        have hpow : pr ^ (x - 2) * (pr + 30 * ((j + 1 : ℕ) : ℝ)) ^ 2 ≤ (d : ℝ) ^ x := by
          rw [← rpow_sub_two_mul_sq hd_pos x]
          exact mul_le_mul (Real.rpow_le_rpow hp_pos.le (by linarith) (by linarith))
            (by nlinarith) (by positivity) (Real.rpow_nonneg hd_pos.le _)
        exact one_div_le_one_div_of_le (by positivity) hpow
      · positivity
    have hstep : 1 / (pr + 30 * ((j + 1 : ℕ) : ℝ)) ^ 2 ≤
        (1 / 30) * (1 / (pr + 30 * (j : ℝ)) - 1 / (pr + 30 * ((j + 1 : ℕ) : ℝ))) := by
      push_cast
      have h1_pos : 0 < pr + 30 * (j : ℝ) := by positivity
      have h2_pos : 0 < pr + 30 * ((j : ℝ) + 1) := by positivity
      rw [div_sub_div _ _ h1_pos.ne' h2_pos.ne', one_div_mul_eq_div, div_div,
        div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hcard : (B.card : ℝ) ≤ 8 := by rw [hB_eq]; exact Nat.cast_le.mpr coprime30_card_le
    refine hle.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (B.card : ℝ) * (1 / (pr ^ (x - 2) * (pr + 30 * ((j + 1 : ℕ) : ℝ)) ^ 2))
      _ ≤ 8 * ((1 / pr ^ (x - 2)) *
            ((1 / 30) * (1 / (pr + 30 * (j : ℝ)) - 1 / (pr + 30 * ((j + 1 : ℕ) : ℝ))))) := by
          rw [← one_div_mul_one_div]
          exact mul_le_mul hcard (mul_le_mul_of_nonneg_left hstep (by positivity))
            (by positivity) (by norm_num)
      _ = (8 / (30 * pr ^ (x - 2))) *
            (1 / (pr + 30 * (j : ℝ)) - 1 / (pr + 30 * ((j + 1 : ℕ) : ℝ))) := by ring
  have hico_blocks : ∀ J : ℕ, ∑ d ∈ Finset.Ico p (p + 30 * (J + 1)), term d =
      ∑ j ∈ Finset.range (J + 1), ∑ d ∈ Finset.Ico (p + 30 * j) (p + 30 * (j + 1)), term d := by
    intro J; induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, ← ih,
        Finset.sum_Ico_consecutive term (by omega : p ≤ p + 30 * (J + 1))
          (by omega : p + 30 * (J + 1) ≤ p + 30 * (J + 2))]
  have hpart_le : ∀ J : ℕ, ∑ d ∈ Finset.range (p + 30 * (J + 1)), term d ≤
      (7 / 25) / pr ^ (x - 1) := by
    intro J
    have hsplit : ∑ d ∈ Finset.range (p + 30 * (J + 1)), term d =
        ∑ d ∈ Finset.Ico p (p + 30 * (J + 1)), term d := by
      rw [← Finset.sum_range_add_sum_Ico term (by omega : p ≤ p + 30 * (J + 1)),
        Finset.sum_eq_zero fun d hd ↦ by
          by_contra hne; exact absurd (hterm_supp d hne).1 (not_le.mpr (mem_range_lt hd)),
        zero_add]
    rw [hsplit, hico_blocks J, Finset.sum_range_succ']
    simp only [Nat.mul_zero, Nat.add_zero]
    have htail_sum : ∑ j ∈ Finset.range J,
        ∑ d ∈ Finset.Ico (p + 30 * (j + 1)) (p + 30 * (j + 2)), term d ≤
        8 / (30 * pr ^ (x - 1)) := by
      refine (Finset.sum_le_sum fun j _ ↦ hblock_succ j).trans ?_
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j : ℕ ↦ 1 / (pr + 30 * (j : ℝ)))]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hnonneg : 0 ≤ 1 / (pr + 30 * (J : ℝ)) := by positivity
      have hpow_eq : pr ^ (x - 2) * pr = pr ^ (x - 1) := by
        rw [show x - 1 = (x - 2) + 1 by ring, Real.rpow_add hp_pos, Real.rpow_one]
      calc (8 / (30 * pr ^ (x - 2))) * (1 / pr - 1 / (pr + 30 * (J : ℝ)))
        _ ≤ (8 / (30 * pr ^ (x - 2))) * (1 / pr) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 8 / (30 * (pr ^ (x - 2) * pr)) := by ring
        _ = 8 / (30 * pr ^ (x - 1)) := by rw [hpow_eq]
    have hnum_le : 8 / pr ^ x + 8 / (30 * pr ^ (x - 1)) ≤ (7 / 25) / pr ^ (x - 1) := by
      have hpx_eq : pr ^ x = pr * pr ^ (x - 1) := by
        conv_lhs => rw [show x = 1 + (x - 1) by ring, Real.rpow_add hp_pos, Real.rpow_one]
      have h1 : 8 / pr ^ x ≤ (8 / 769) / pr ^ (x - 1) := by
        rw [hpx_eq, div_div]; exact div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (by norm_num) (Real.rpow_pos_of_pos hp_pos _))
          (mul_le_mul_of_nonneg_right hp_ge (Real.rpow_nonneg hp_pos.le _))
      have h2 : 8 / (30 * pr ^ (x - 1)) = (4 / 15) / pr ^ (x - 1) := by ring
      have h3 : ((8 / 769 + 4 / 15 : ℝ)) / pr ^ (x - 1) ≤ (7 / 25) / pr ^ (x - 1) :=
        div_le_div_of_nonneg_right (by norm_num) (Real.rpow_nonneg hp_pos.le _)
      linarith [show ((8 / 769 + 4 / 15 : ℝ)) / pr ^ (x - 1) =
        (8 / 769) / pr ^ (x - 1) + (4 / 15) / pr ^ (x - 1) by ring]
    linarith [hblock0, htail_sum, hnum_le]
  have htend : Filter.Tendsto (fun J : ℕ ↦ ∑ d ∈ Finset.range (p + 30 * (J + 1)), term d)
      Filter.atTop (nhds (sievedZetaReal k x - 1)) := by
    have hseq : Filter.Tendsto (fun J : ℕ ↦ p + 30 * (J + 1)) Filter.atTop Filter.atTop :=
      ((Filter.tendsto_add_atTop_nat p).comp
        ((Filter.tendsto_id.nsmul_atTop (by norm_num : 0 < 30)).comp
          (Filter.tendsto_add_atTop_nat 1))).congr (fun J ↦ by simp; ring)
    exact hsub1.tendsto_sum_nat.comp hseq
  exact le_of_tendsto' htend hpart_le

private lemma nth_prime_add_two_mul_le {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    Nat.nth Nat.Prime m + 2 * n ≤ Nat.nth Nat.Prime (m + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hodd1 : Odd (Nat.nth Nat.Prime (m + n)) :=
      (nth_prime_prime (m + n)).odd_of_ne_two
        (by have := nth_prime_ge_add_two (m + n); omega)
    have hodd2 : Odd (Nat.nth Nat.Prime (m + n + 1)) :=
      (nth_prime_prime (m + n + 1)).odd_of_ne_two
        (by have := nth_prime_ge_add_two (m + n + 1); omega)
    have hlt := nth_prime_strictMono (Nat.lt_add_one (m + n))
    rcases hodd1 with ⟨a, ha⟩; rcases hodd2 with ⟨b, hb⟩
    rw [show m + (n + 1) = m + n + 1 by omega]; omega

private lemma neg_tel_le_term {m n : ℕ} (hm3 : 3 ≤ m) (hpm769 : 769 ≤ Nat.nth Nat.Prime m)
    (hn : 1 ≤ n) {x : ℝ} (hx : 2 ≤ x) :
    -((7 / (99 * (Nat.nth Nat.Prime m : ℝ) ^ (2 * x - 4))) *
      (1 / ((Nat.nth Nat.Prime m : ℝ) + 2 * ((n - 1 : ℕ) : ℝ)) ^ 2 -
        1 / ((Nat.nth Nat.Prime m : ℝ) + 2 * (n : ℝ)) ^ 2)) ≤
      (Real.log (Nat.nth Nat.Prime (m + n) : ℝ) / Real.log (Nat.nth Nat.Prime m : ℝ) -
        sievedZetaReal (m + n + 1) x) / ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1) := by
  let pm : ℝ := Nat.nth Nat.Prime m; let q : ℝ := Nat.nth Nat.Prime (m + n)
  let q1 : ℝ := Nat.nth Nat.Prime (m + n + 1)
  have hpm_ge : (769 : ℝ) ≤ pm := by dsimp only [pm]; exact_mod_cast hpm769
  have hpm_pos : 0 < pm := by linarith
  have hlog_pm_pos : 0 < Real.log pm := Real.log_pos (by linarith)
  have hq_ge_step : pm + 2 * (n : ℝ) ≤ q := by
    dsimp only [pm, q]; exact_mod_cast nth_prime_add_two_mul_le (by omega) n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq_gt_pm : pm < q := by linarith
  have hq_pos : 0 < q := by linarith
  have hq1_ge : q + 1 ≤ q1 := by
    dsimp only [q, q1]; exact_mod_cast Nat.succ_le_of_lt (nth_prime_strictMono (Nat.lt_add_one _))
  have hq1_nat : 769 ≤ Nat.nth Nat.Prime (m + n + 1) :=
    le_trans hpm769 (nth_prime_strictMono.monotone (by omega))
  have hlog_ge : 1 ≤ Real.log q / Real.log pm := by
    rw [le_div_iff₀ hlog_pm_pos, one_mul]; exact (Real.log_lt_log hpm_pos hq_gt_pm).le
  have hf_ge : -(sievedZetaReal (m + n + 1) x - 1) / (q ^ x - 1) ≤
      (Real.log q / Real.log pm - sievedZetaReal (m + n + 1) x) / (q ^ x - 1) :=
    div_le_div_of_nonneg_right (by linarith)
      (nth_prime_rpow_sub_one_pos (m + n) (by linarith)).le
  have hs_le : sievedZetaReal (m + n + 1) x - 1 ≤ (7 / 25) / (pm + 2 * (n : ℝ)) ^ (x - 1) := by
    have hpow := Real.rpow_le_rpow (by positivity)
      (by linarith : pm + 2 * (n : ℝ) ≤ q1) (by linarith : 0 ≤ x - 1)
    exact (sievedZetaReal_sub_one_le_mod30 (by omega) hq1_nat hx).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow)
  have hden_ge : (99 / 100) * (pm + 2 * (n : ℝ)) ^ x ≤ q ^ x - 1 := by
    have hq_sq : (100 : ℝ) ≤ q ^ 2 := by nlinarith
    have hqx_ge : (100 : ℝ) ≤ q ^ x := by
      have h1 := Real.one_le_rpow (by linarith : 1 ≤ q) (by linarith : 0 ≤ x - 2)
      have h2 := rpow_sub_two_mul_sq hq_pos x; nlinarith
    have hqx_pow := Real.rpow_le_rpow (by positivity) hq_ge_step (by linarith : 0 ≤ x)
    linarith
  have hdiv_le := div_le_div₀ (by positivity) hs_le (by positivity) hden_ge
  have hstep_le : ((7 / 25) / (pm + 2 * (n : ℝ)) ^ (x - 1)) /
      ((99 / 100) * (pm + 2 * (n : ℝ)) ^ x) ≤
      (7 / (99 * pm ^ (2 * x - 4))) *
        (1 / (pm + 2 * ((n - 1 : ℕ) : ℝ)) ^ 2 - 1 / (pm + 2 * (n : ℝ)) ^ 2) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    have hpos1 : 0 < pm + 2 * ((n : ℝ) - 1) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpos2 : 0 < pm + 2 * (n : ℝ) := by positivity
    have h1 : 1 / (pm + 2 * (n : ℝ)) ^ 3 ≤
        (1 / 4) * (1 / (pm + 2 * ((n : ℝ) - 1)) ^ 2 - 1 / (pm + 2 * (n : ℝ)) ^ 2) := by
      rw [div_sub_div _ _ (pow_ne_zero 2 hpos1.ne') (pow_ne_zero 2 hpos2.ne'),
        one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hpow_split : pm ^ (2 * x - 4) * (pm + 2 * (n : ℝ)) ^ 3 ≤
        (pm + 2 * (n : ℝ)) ^ (x - 1) * (pm + 2 * (n : ℝ)) ^ x := by
      have hsum : (pm + 2 * (n : ℝ)) ^ (x - 1) * (pm + 2 * (n : ℝ)) ^ x =
          (pm + 2 * (n : ℝ)) ^ (2 * x - 4) * (pm + 2 * (n : ℝ)) ^ 3 := by
        rw [show (pm + 2 * (n : ℝ)) ^ (3 : ℕ) = (pm + 2 * (n : ℝ)) ^ (3 : ℝ) by norm_num,
          ← Real.rpow_add hpos2, ← Real.rpow_add hpos2]; ring_nf
      rw [hsum]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hpm_pos.le (by linarith) (by linarith)) (by positivity)
    have hA : pm ^ (2 * x - 4) ≠ 0 := (Real.rpow_pos_of_pos hpm_pos (2 * x - 4)).ne'
    have hB : (pm + 2 * (n : ℝ)) ^ 3 ≠ 0 := by positivity
    have h2 : ((7 / 25) / (pm + 2 * (n : ℝ)) ^ (x - 1)) /
        ((99 / 100) * (pm + 2 * (n : ℝ)) ^ x) ≤
        (28 / (99 * pm ^ (2 * x - 4))) * (1 / (pm + 2 * (n : ℝ)) ^ 3) := by
      rw [div_div]
      calc (7 / 25) / ((pm + 2 * (n : ℝ)) ^ (x - 1) * ((99 / 100) * (pm + 2 * (n : ℝ)) ^ x))
        _ ≤ (7 / 25) / ((99 / 100) * (pm ^ (2 * x - 4) * (pm + 2 * (n : ℝ)) ^ 3)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        _ = (28 / (99 * pm ^ (2 * x - 4))) * (1 / (pm + 2 * (n : ℝ)) ^ 3) := by
            field_simp [hA, hB]; ring
    have h3 := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ 28 / (99 * pm ^ (2 * x - 4)))
    have h4 : (28 / (99 * pm ^ (2 * x - 4))) * ((1 / 4) *
        (1 / (pm + 2 * ((n : ℝ) - 1)) ^ 2 - 1 / (pm + 2 * (n : ℝ)) ^ 2)) =
        (7 / (99 * pm ^ (2 * x - 4))) *
          (1 / (pm + 2 * ((n : ℝ) - 1)) ^ 2 - 1 / (pm + 2 * (n : ℝ)) ^ 2) := by
      field_simp [hA]; ring
    linarith [h2, h3, h4]
  dsimp only [pm, q] at hf_ge hdiv_le hstep_le; rw [neg_div] at hf_ge; linarith

private lemma sqrt_add_one_mul_log_two_mul_le {N : ℕ} (hN : 1538 ≤ N) :
    (Real.sqrt (2 * (N : ℝ)) + 1) * Real.log (2 * (N : ℝ)) ≤ (23 / 75) * (N : ℝ) := by
  have hlog2 := log_two_bounds.2
  have hNr : (1538 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_pow : ∀ (a b : ℕ), 0 < a → (2 * N) ^ a < 2 ^ b →
      Real.log (2 * (N : ℝ)) < ((b : ℝ) / (a : ℝ)) * (694 / 1000) := by
    intro a b ha0 hlt
    have ha : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha0
    have hltr : (2 * (N : ℝ)) ^ a < (2 : ℝ) ^ b := by exact_mod_cast hlt
    have h1 := Real.log_lt_log (by positivity) hltr
    rw [Real.log_pow, Real.log_pow] at h1
    rw [div_mul_eq_mul_div, lt_div_iff₀ ha]; nlinarith
  have hpow_bound : ∀ (a b B : ℕ), 2 * N < B → B ^ a < 2 ^ b → (2 * N) ^ a < 2 ^ b :=
    fun a _ B hNB hB ↦ lt_of_le_of_lt (Nat.pow_le_pow_left hNB.le a) hB
  have hsqrt_lt : ∀ s : ℕ, 2 * N < s ^ 2 → Real.sqrt (2 * (N : ℝ)) + 1 < (s : ℝ) + 1 := by
    intro s hs
    have h1 : Real.sqrt (2 * (N : ℝ)) < (s : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg s)]
      exact Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hs)
    linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_nonneg _
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hcase : ∀ (Nmin : ℕ) (s a b B : ℕ),
      Nmin ≤ N → 2 * N < B → 2 * N < s ^ 2 → 0 < a → B ^ a < 2 ^ b →
      ((s : ℝ) + 1) * (((b : ℝ) / (a : ℝ)) * (694 / 1000)) ≤ (23 / 75) * (Nmin : ℝ) →
      (Real.sqrt (2 * (N : ℝ)) + 1) * Real.log (2 * (N : ℝ)) ≤ (23 / 75) * (N : ℝ) := by
    intro Nmin s a b B hNmin hNB hs2 ha0 hBb hbox
    have hs := hsqrt_lt s hs2
    have hl := hlog_pow a b ha0 (hpow_bound a b B hNB hBb)
    have hNmin_r : (Nmin : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNmin
    nlinarith
  by_cases h1560 : N < 1560
  · exact hcase 1538 56 4 47 3120 (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num)
  · by_cases h1568 : N < 1568
    · exact hcase 1560 56 7 82 3136 (by omega) (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num)
    · by_cases h1625 : N < 1625
      · exact hcase 1568 58 7 82 3250 (by omega) (by omega) (by omega)
          (by norm_num) (by norm_num) (by norm_num)
      · by_cases h1682 : N < 1682
        · exact hcase 1625 58 1 12 3364 (by omega) (by omega) (by omega)
            (by norm_num) (by norm_num) (by norm_num)
        · by_cases h1800 : N < 1800
          · exact hcase 1682 60 1 12 3600 (by omega) (by omega) (by omega)
              (by norm_num) (by norm_num) (by norm_num)
          · by_cases h2048 : N < 2048
            · exact hcase 1800 64 1 12 4095 (by omega) (by omega) (by omega)
                (by norm_num) (by norm_num) (by norm_num)
            · by_cases h2450 : N < 2450
              · exact hcase 2048 70 5 62 4900 (by omega) (by omega) (by omega)
                  (by norm_num) (by norm_num) (by norm_num)
              · by_cases h3042 : N < 3042
                · exact hcase 2450 78 1 13 6084 (by omega) (by omega) (by omega)
                    (by norm_num) (by norm_num) (by norm_num)
                · by_cases h4096 : N < 4096
                  · exact hcase 3042 91 1 13 8191 (by omega) (by omega) (by omega)
                      (by norm_num) (by norm_num) (by norm_num)
                  · by_cases h5800 : N < 5800
                    · exact hcase 4096 108 1 14 11600 (by omega) (by omega) (by omega)
                        (by norm_num) (by norm_num) (by norm_num)
                    · by_cases h14000 : N < 14000
                      · exact hcase 5800 168 1 15 28000 (by omega) (by omega) (by omega)
                          (by norm_num) (by norm_num) (by norm_num)
                      · by_cases h28000 : N < 28000
                        · exact hcase 14000 237 1 16 56000 (by omega) (by omega) (by omega)
                            (by norm_num) (by norm_num) (by norm_num)
                        · by_cases h65536 : N < 65536
                          · exact hcase 28000 363 1 17 131071 (by omega) (by omega) (by omega)
                              (by norm_num) (by norm_num) (by norm_num)
                          · by_cases h262144 : N < 262144
                            · exact hcase 65536 725 1 19 524287 (by omega) (by omega) (by omega)
                                (by norm_num) (by norm_num) (by norm_num)
                            · by_cases h1048576 : N < 1048576
                              · exact hcase 262144 1449 1 21 2097151
                                  (by omega) (by omega) (by omega)
                                  (by norm_num) (by norm_num) (by norm_num)
                              · let u : ℝ := (2 * (N : ℝ)) ^ (1 / 6 : ℝ)
                                have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
                                have hu6 : u ^ 6 = 2 * (N : ℝ) := by
                                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
                                  norm_num
                                have hN_big : (1048576 : ℝ) ≤ (N : ℝ) := by
                                  exact_mod_cast (by omega : 1048576 ≤ N)
                                have hu_ge : (11 : ℝ) ≤ u := by
                                  by_contra hlt; push Not at hlt
                                  have h2 : u ^ 2 < 11 ^ 2 := by nlinarith
                                  have h4 : u ^ 4 < 11 ^ 4 := by nlinarith [sq_nonneg u]
                                  have h6 : u ^ 6 < 11 ^ 6 := by
                                    nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
                                  linarith
                                have hlog_u : Real.log (2 * (N : ℝ)) ≤ 6 * u := by
                                  rw [← hu6, Real.log_pow]; push_cast
                                  linarith [Real.log_le_sub_one_of_pos hu_pos]
                                have hsqrt_u : Real.sqrt (2 * (N : ℝ)) ≤ u ^ 3 := by
                                  rw [← Real.sqrt_sq (by positivity : 0 ≤ u ^ 3)]
                                  exact Real.sqrt_le_sqrt (by rw [← hu6]; ring_nf; exact le_rfl)
                                have hu3_ge : (1 : ℝ) ≤ u ^ 3 := by
                                  have : u ^ 2 = u * u := sq u
                                  have : u ^ 3 = u * u ^ 2 := by ring
                                  nlinarith
                                have hsq1 : Real.sqrt (2 * (N : ℝ)) + 1 ≤ 2 * u ^ 3 := by linarith
                                have hprod :
                                    (Real.sqrt (2 * (N : ℝ)) + 1) * Real.log (2 * (N : ℝ)) ≤
                                      12 * u ^ 4 := by
                                  calc (Real.sqrt (2 * (N : ℝ)) + 1) * Real.log (2 * (N : ℝ))
                                    _ ≤ (2 * u ^ 3) * (6 * u) :=
                                        mul_le_mul hsq1 hlog_u hlog_nn (by positivity)
                                    _ = 12 * u ^ 4 := by ring
                                have h12 : 12 * u ^ 4 ≤ (23 / 75) * (N : ℝ) := by
                                  have hu2_ge : (121 : ℝ) ≤ u ^ 2 := by nlinarith
                                  have hu6_eq : u ^ 6 = u ^ 2 * u ^ 4 := by ring
                                  nlinarith [sq_nonneg (u ^ 2)]
                                linarith

private lemma prime_count_Ioc_two_mul_ge {pm : ℕ} (hpm769 : 769 ≤ pm) :
    (pm : ℝ) / ((9 / 2) * Real.log (4 * (pm : ℝ))) <
      (((Finset.Ioc (2 * pm) (4 * pm)).filter Nat.Prime).card : ℝ) := by
  let N := 2 * pm
  let S := Finset.range (2 * N + 1)
  let f : ℕ → ℕ := fun p ↦ p ^ N.centralBinom.factorization p
  have hcb_lo : 4 ^ N < N * N.centralBinom := Nat.four_pow_lt_mul_centralBinom N (by omega)
  have hcb_fac : ∏ p ∈ S, f p = N.centralBinom := N.prod_pow_factorization_centralBinom
  let T1 := S.filter (fun p ↦ ¬ p ≤ Nat.sqrt (2 * N))
  let T2 := T1.filter (fun p ↦ ¬ p ≤ 2 * N / 3)
  let S1 := S.filter (· ≤ Nat.sqrt (2 * N))
  let S2 := T1.filter (· ≤ 2 * N / 3)
  let S3 := T2.filter (· ≤ N)
  let S4 := T2.filter (fun p ↦ ¬ p ≤ N)
  have hpart_prod : ∏ p ∈ S, f p =
      (∏ p ∈ S1, f p) * (∏ p ∈ S2, f p) * (∏ p ∈ S3, f p) * (∏ p ∈ S4, f p) := by
    have h1 := Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * N)) (f := f)
    have h2 := Finset.prod_filter_mul_prod_filter_not T1 (· ≤ 2 * N / 3) (f := f)
    have h3 := Finset.prod_filter_mul_prod_filter_not T2 (· ≤ N) (f := f)
    change (∏ p ∈ S1, f p) * (∏ p ∈ T1, f p) = ∏ p ∈ S, f p at h1
    change (∏ p ∈ S2, f p) * (∏ p ∈ T2, f p) = ∏ p ∈ T1, f p at h2
    change (∏ p ∈ S3, f p) * (∏ p ∈ S4, f p) = ∏ p ∈ T2, f p at h3
    rw [← h1, ← h2, ← h3]; ring
  have hS1 : ∏ p ∈ S1, f p ≤ (2 * N) ^ Nat.sqrt (2 * N) := by
    have h0_mem : 0 ∈ S1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.zero_le _⟩
    rw [← Finset.mul_prod_erase S1 f h0_mem]
    have hf0 : f 0 = 1 := by simp [f]
    rw [hf0, one_mul]
    refine (Finset.prod_le_prod fun p _ ↦
      Nat.pow_factorization_choose_le (by omega : 0 < 2 * N)).trans ?_
    rw [Finset.prod_const]
    have hsub : S1.erase 0 ⊆ Finset.Icc 1 (Nat.sqrt (2 * N)) := by
      intro p hp
      obtain ⟨hp0, hp1⟩ := Finset.mem_erase.mp hp
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hp0, (Finset.mem_filter.mp hp1).2⟩
    exact Nat.pow_le_pow_right (by omega) ((Finset.card_le_card hsub).trans (by simp))
  have hS2 : ∏ p ∈ S2, f p ≤ 4 ^ (2 * N / 3) := by
    refine le_trans ?_ (primorial_le_four_pow (2 * N / 3))
    have hsub : S2.filter Nat.Prime ⊆ (Finset.range (2 * N / 3 + 1)).filter Nat.Prime := by
      intro p hp
      obtain ⟨hp2, hpp⟩ := Finset.mem_filter.mp hp
      have hle := (Finset.mem_filter.mp hp2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
    calc ∏ p ∈ S2, f p
      _ = ∏ p ∈ S2.filter Nat.Prime, f p := by
          symm; refine Finset.prod_filter_of_ne fun p _ hne ↦ ?_
          contrapose hne; dsimp only [f]
          rw [Nat.factorization_eq_zero_of_not_prime _ hne, pow_zero]
      _ ≤ ∏ p ∈ S2.filter Nat.Prime, p := by
          refine Finset.prod_le_prod fun p hp ↦ ?_
          obtain ⟨hp2, hpp⟩ := Finset.mem_filter.mp hp
          have hnsq : Nat.sqrt (2 * N) < p := not_le.mp (Finset.mem_filter.mp
            (Finset.mem_filter.mp hp2).1).2
          have h1 :=
            Nat.factorization_choose_le_one (n := 2 * N) (k := N) (Nat.sqrt_lt'.mp hnsq)
          dsimp only [f]
          exact (Nat.pow_le_pow_right hpp.pos h1).trans (pow_one p).le
      _ ≤ ∏ p ∈ (Finset.range (2 * N / 3 + 1)).filter Nat.Prime, p :=
          Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ ↦
            (Finset.mem_filter.mp hp).2.one_lt.le
  have hS3 : ∏ p ∈ S3, f p = 1 := by
    refine Finset.prod_eq_one fun p hp ↦ ?_
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_filter.mp h1.1
    by_cases hpp : p.Prime
    · have hgt : 2 * N / 3 < p := not_le.mp h2.2
      have hdiv3 := Nat.mul_div_le (2 * N) 3
      have h3p : 2 * N < 3 * p := by omega
      dsimp only [f]
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
        (by omega : 2 < N) (by omega : p ≤ N) h3p, pow_zero]
    · dsimp only [f]; rw [Nat.factorization_eq_zero_of_not_prime _ hpp, pow_zero]
  let Smid := (Finset.Ioc N (2 * N)).filter Nat.Prime
  have hS4 : ∏ p ∈ S4, f p ≤ (2 * N) ^ Smid.card := by
    have hsub : S4.filter Nat.Prime ⊆ Smid := by
      intro p hp
      obtain ⟨hp4, hpp⟩ := Finset.mem_filter.mp hp
      have h1 := Finset.mem_filter.mp hp4
      have h2 := Finset.mem_filter.mp h1.1
      have h3 := Finset.mem_filter.mp h2.1
      have hS := Finset.mem_range.mp h3.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hpp⟩
    calc ∏ p ∈ S4, f p
      _ = ∏ p ∈ S4.filter Nat.Prime, f p := by
          symm; refine Finset.prod_filter_of_ne fun p _ hne ↦ ?_
          contrapose hne; dsimp only [f]
          rw [Nat.factorization_eq_zero_of_not_prime _ hne, pow_zero]
      _ ≤ ∏ _ ∈ S4.filter Nat.Prime, (2 * N) := by
          refine Finset.prod_le_prod fun p hp ↦ ?_
          obtain ⟨hp4, hpp⟩ := Finset.mem_filter.mp hp
          have h1 := Finset.mem_filter.mp hp4
          have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_filter.mp h2.1
          have hnsq : Nat.sqrt (2 * N) < p := not_le.mp h3.2
          have hfac :=
            Nat.factorization_choose_le_one (n := 2 * N) (k := N) (Nat.sqrt_lt'.mp hnsq)
          have hp_le : p ≤ 2 * N := by
            have hS := Finset.mem_range.mp h3.1; omega
          dsimp only [f]
          exact (Nat.pow_le_pow_right hpp.pos hfac).trans ((pow_one p).le.trans hp_le)
      _ = (2 * N) ^ (S4.filter Nat.Prime).card := by rw [Finset.prod_const]
      _ ≤ (2 * N) ^ Smid.card := Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)
  have hcb_up :
      4 ^ N < N * (2 * N) ^ Nat.sqrt (2 * N) * 4 ^ (2 * N / 3) * (2 * N) ^ Smid.card := by
    have hmul : N * N.centralBinom ≤
        N * ((2 * N) ^ Nat.sqrt (2 * N) * 4 ^ (2 * N / 3) * 1 * (2 * N) ^ Smid.card) := by
      rw [← hcb_fac, hpart_prod]
      exact Nat.mul_le_mul_left N (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hS1 hS2)
        hS3.le) hS4)
    linarith [show N * ((2 * N) ^ Nat.sqrt (2 * N) * 4 ^ (2 * N / 3) * 1 * (2 * N) ^ Smid.card) =
      N * (2 * N) ^ Nat.sqrt (2 * N) * 4 ^ (2 * N / 3) * (2 * N) ^ Smid.card by ring]
  have hcb_r : (4 : ℝ) ^ N < (N : ℝ) * (2 * (N : ℝ)) ^ Nat.sqrt (2 * N) *
      (4 : ℝ) ^ (2 * N / 3) * (2 * (N : ℝ)) ^ Smid.card := by
    exact_mod_cast hcb_up
  have hlog_cb := Real.log_lt_log (by positivity) hcb_r
  have hNr : (1538 : ℝ) ≤ (N : ℝ) := by
    dsimp only [N]; exact_mod_cast (by omega : 1538 ≤ 2 * pm)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog_cb
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hdiv3 : ((2 * N / 3 : ℕ) : ℝ) ≤ 2 * (N : ℝ) / 3 := by
    have h : 3 * (2 * N / 3) ≤ 2 * N := Nat.mul_div_le (2 * N) 3
    have hr : (3 : ℝ) * ((2 * N / 3 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h
    linarith
  have hsqrt_le : (Nat.sqrt (2 * N) : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := by
    exact_mod_cast Real.nat_sqrt_le_real_sqrt
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hsmall_term : Real.log (N : ℝ) + (Nat.sqrt (2 * N) : ℝ) * Real.log (2 * (N : ℝ)) ≤
      (23 / 75) * (N : ℝ) := by
    have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
    have h1 := mul_le_mul_of_nonneg_right hsqrt_le hlog2N_nn
    calc Real.log (N : ℝ) + (Nat.sqrt (2 * N) : ℝ) * Real.log (2 * (N : ℝ))
      _ ≤ Real.log (2 * (N : ℝ)) + Real.sqrt (2 * (N : ℝ)) * Real.log (2 * (N : ℝ)) :=
          add_le_add hlogN_le h1
      _ = (Real.sqrt (2 * (N : ℝ)) + 1) * Real.log (2 * (N : ℝ)) := by ring
      _ ≤ (23 / 75) * (N : ℝ) := sqrt_add_one_mul_log_two_mul_le (by omega : 1538 ≤ N)
  have hlog2_lo := log_two_bounds.1
  have hlog2_hi := log_two_bounds.2
  have hlog4_ge : (1386 / 1000 : ℝ) < Real.log 4 := by linarith
  have hlog4_le : Real.log 4 < (1388 / 1000 : ℝ) := by linarith
  have hlog4_pos : 0 < Real.log 4 := by linarith
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by linarith)
  have hdiff_gt : (14 / 100 : ℝ) * (N : ℝ) < (Smid.card : ℝ) * Real.log (2 * (N : ℝ)) := by
    have h1 : ((2 * N / 3 : ℕ) : ℝ) * Real.log 4 ≤ (2 * (N : ℝ) / 3) * (1388 / 1000 : ℝ) := by
      calc ((2 * N / 3 : ℕ) : ℝ) * Real.log 4
        _ ≤ (2 * (N : ℝ) / 3) * Real.log 4 :=
            mul_le_mul_of_nonneg_right hdiv3 hlog4_pos.le
        _ ≤ (2 * (N : ℝ) / 3) * (1388 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog4_le.le (by positivity)
    have h2 : (1386 / 1000 : ℝ) * (N : ℝ) < (N : ℝ) * Real.log 4 := by nlinarith
    linarith
  have hcard_gt : ((14 / 100 : ℝ) * (N : ℝ)) / Real.log (2 * (N : ℝ)) < (Smid.card : ℝ) :=
    (div_lt_iff₀ hlog2N_pos).mpr hdiff_gt
  have hN_eq : 2 * (N : ℝ) = 4 * (pm : ℝ) := by dsimp only [N]; push_cast; ring
  have hN_eq' : (N : ℝ) = 2 * (pm : ℝ) := by dsimp only [N]; push_cast; ring
  have hconst_le : (pm : ℝ) / ((9 / 2) * Real.log (4 * (pm : ℝ))) ≤
      ((14 / 100 : ℝ) * (N : ℝ)) / Real.log (2 * (N : ℝ)) := by
    have hlog4pm_pos : 0 < Real.log (4 * (pm : ℝ)) := hN_eq ▸ hlog2N_pos
    rw [hN_eq, hN_eq', ← div_div]
    refine div_le_div_of_nonneg_right ?_ hlog4pm_pos.le
    have hpm_pos : (0 : ℝ) < (pm : ℝ) := by exact_mod_cast (by omega : 0 < pm)
    linarith
  have hSmid_eq : Smid = (Finset.Ioc (2 * pm) (4 * pm)).filter Nat.Prime := by
    dsimp only [Smid, N]; ring_nf
  rw [← hSmid_eq]; linarith

private lemma sum_diff_pos_of_ge_769 {m : ℕ} (hm : 1 ≤ m) (hpm769 : 769 ≤ Nat.nth Nat.Prime m)
    {x : ℝ} (hx : 2 ≤ x) :
    0 < ∑' n : ℕ,
      ((Real.log (Nat.nth Nat.Prime (m + n) : ℝ) / Real.log (Nat.nth Nat.Prime m : ℝ) -
        sievedZetaReal (m + n + 1) x) / ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1)) := by
  have hx1 : (1 : ℝ) < x := by linarith
  have hm3 : 3 ≤ m := by
    by_contra hlt; push Not at hlt
    obtain ⟨hp1, hp2, _⟩ := nth_prime_small_vals
    have h1 := nth_prime_strictMono.monotone (by omega : m ≤ 2)
    omega
  let pm_nat := Nat.nth Nat.Prime m
  let pm : ℝ := (pm_nat : ℝ)
  have hpm_ge : (769 : ℝ) ≤ pm := by dsimp only [pm, pm_nat]; exact_mod_cast hpm769
  have hpm_pos : 0 < pm := by linarith
  have hlog_pm_pos : 0 < Real.log pm := Real.log_pos (by linarith)
  let f : ℕ → ℝ := fun n ↦
    (Real.log (Nat.nth Nat.Prime (m + n) : ℝ) / Real.log pm - sievedZetaReal (m + n + 1) x) /
      ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1)
  have hsum_f : Summable f :=
    (((summable_log_nthPrime_div_rpow_sub_one m hx1).div_const (Real.log pm)).sub
      (hasSum_sievedZetaReal_sub_one m hx1).summable).congr fun _ ↦ by ring
  let Smid := (Finset.Ioc (2 * pm_nat) (4 * pm_nat)).filter Nat.Prime
  let idx : ℕ → ℕ := fun q ↦ Nat.count Nat.Prime q - m
  let Pset := Smid.image idx
  have hidx_spec : ∀ q ∈ Smid,
      1 ≤ idx q ∧ idx q ∈ Finset.range (pm_nat ^ 2 + 1) ∧ Nat.nth Nat.Prime (m + idx q) = q := by
    intro q hq
    obtain ⟨hq_ioc, hq_p⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_gt, hq_le⟩ := Finset.mem_Ioc.mp hq_ioc
    have hpm_lt_q : Nat.nth Nat.Prime m < q := by dsimp only [pm_nat] at hq_gt; omega
    have hm_lt : m < Nat.count Nat.Prime q :=
      (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr hpm_lt_q
    have hnth : Nat.nth Nat.Prime (m + idx q) = q := by
      dsimp only [idx]; rw [show m + (Nat.count Nat.Prime q - m) = Nat.count Nat.Prime q by omega]
      exact Nat.nth_count hq_p
    have hidx_le : idx q ≤ pm_nat ^ 2 := by
      have h1 := nth_prime_ge_add_two (m + idx q)
      rw [hnth] at h1; dsimp only [pm_nat] at hq_le; nlinarith
    have hidx_pos : 1 ≤ idx q := by dsimp only [idx]; omega
    exact ⟨hidx_pos, Finset.mem_range.mpr (Nat.lt_succ_of_le hidx_le), hnth⟩
  have hinj_idx : Set.InjOn idx ↑Smid := by
    intro q₁ hq₁ q₂ hq₂ heq
    rw [← (hidx_spec q₁ hq₁).2.2, ← (hidx_spec q₂ hq₂).2.2, heq]
  have h0_not_P : 0 ∉ Pset := by
    intro h0; rcases Finset.mem_image.mp h0 with ⟨q, hq, heq⟩
    have := (hidx_spec q hq).1; omega
  have hP_sub : Pset ⊆ Finset.range (pm_nat ^ 2 + 1) := by
    intro n hn; rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩; exact (hidx_spec q hq).2.1
  have hlog4_gt : (8 : ℝ) < Real.log (4 * pm) := by
    have hpow0 : (2 : ℝ) ^ (81 : ℕ) < (4 * 769 : ℝ) ^ (7 : ℕ) := by norm_num
    have hpow1 : (4 * 769 : ℝ) ^ (7 : ℕ) ≤ (4 * pm) ^ (7 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 7
    have h1 := Real.log_lt_log (by positivity) (lt_of_lt_of_le hpow0 hpow1)
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith [log_two_bounds.1]
  have hlog4_pos : 0 < Real.log (4 * pm) := by linarith
  have hlog4_lt_lin : Real.log (4 * pm) < (307 / 1000 : ℝ) * pm := by
    have hsq : 4 * pm < ((15 / 100 : ℝ) * pm) ^ 2 := by nlinarith
    have h1 := Real.log_lt_log (by positivity) hsq
    rw [Real.log_pow] at h1; push_cast at h1
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < (15 / 100 : ℝ) * pm)
    linarith
  have hfn_mid : ∀ q ∈ Smid,
      1 / (32 * Real.log (4 * pm) * pm ^ (2 * x - 2)) ≤ f (idx q) := by
    intro q hq
    obtain ⟨hq_ioc, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_gt, hq_le⟩ := Finset.mem_Ioc.mp hq_ioc
    have hq_r_gt : 2 * pm < (q : ℝ) := by dsimp only [pm]; exact_mod_cast hq_gt
    have hq_r_le : (q : ℝ) ≤ 4 * pm := by dsimp only [pm]; exact_mod_cast hq_le
    have hlog_q := Real.log_lt_log (by linarith) hq_r_gt
    rw [Real.log_mul (by norm_num) (by linarith)] at hlog_q
    have hlog_pm_lt : Real.log pm < Real.log (4 * pm) :=
      Real.log_lt_log hpm_pos (by linarith)
    have hlog_div_gt : 1 + Real.log 2 / Real.log (4 * pm) < Real.log (q : ℝ) / Real.log pm := by
      have h1 := div_lt_div_of_pos_right hlog_q hlog_pm_pos
      rw [add_div, div_self hlog_pm_pos.ne', add_comm] at h1
      have h2 := div_lt_div_of_pos_left (a := Real.log 2) (by linarith [log_two_bounds.1])
        hlog_pm_pos hlog_pm_lt
      linarith
    have hsieve_q : sievedZetaReal (m + idx q + 1) x ≤ 1 + 1 / (2 * pm) := by
      have hq_eq := (hidx_spec q hq).2.2
      have hp_next : (q : ℝ) + 1 ≤ (Nat.nth Nat.Prime (m + idx q + 1) : ℝ) := by
        have hnat : q + 1 ≤ Nat.nth Nat.Prime (m + idx q + 1) := by
          calc q + 1 = Nat.nth Nat.Prime (m + idx q) + 1 := by rw [hq_eq]
            _ ≤ Nat.nth Nat.Prime (m + idx q + 1) :=
                Nat.succ_le_of_lt (nth_prime_strictMono (Nat.lt_add_one _))
        exact_mod_cast hnat
      have hpow1 : (1 : ℝ) ≤ (Nat.nth Nat.Prime (m + idx q + 1) : ℝ) ^ (x - 2) :=
        Real.one_le_rpow (by linarith) (by linarith)
      have hden_ge : 2 * pm ≤ (Nat.nth Nat.Prime (m + idx q + 1) : ℝ) ^ (x - 2) *
          ((Nat.nth Nat.Prime (m + idx q + 1) : ℝ) - 1) := by nlinarith
      linarith [sievedZetaReal_sub_one_le (m + idx q + 1) hx,
        one_div_le_one_div_of_le (by positivity) hden_ge]
    have hnum_gt : 1 / (2 * Real.log (4 * pm)) <
        Real.log (q : ℝ) / Real.log pm - sievedZetaReal (m + idx q + 1) x := by
      have h1 : 1 / (2 * Real.log (4 * pm)) + 1 / (2 * pm) < Real.log 2 / Real.log (4 * pm) := by
        have ha : (693 / 1000 : ℝ) / Real.log (4 * pm) < Real.log 2 / Real.log (4 * pm) :=
          div_lt_div_of_pos_right (by linarith [log_two_bounds.1]) hlog4_pos
        have hd : 1 / (2 * pm) < (193 / 1000 : ℝ) / Real.log (4 * pm) := by
          rw [div_lt_div_iff₀ (by positivity) hlog4_pos]; nlinarith
        calc 1 / (2 * Real.log (4 * pm)) + 1 / (2 * pm)
          _ < (500 / 1000 : ℝ) / Real.log (4 * pm) + (193 / 1000 : ℝ) / Real.log (4 * pm) := by
              have hhalf : 1 / (2 * Real.log (4 * pm)) =
                  (500 / 1000 : ℝ) / Real.log (4 * pm) := by ring
              linarith
          _ = (693 / 1000 : ℝ) / Real.log (4 * pm) := by ring
          _ < Real.log 2 / Real.log (4 * pm) := ha
      linarith
    have hden_lt : (q : ℝ) ^ x - 1 < 16 * pm ^ (2 * x - 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hq_r_le (by linarith : 0 ≤ x)
      have h4x : (4 * pm) ^ x = (4 : ℝ) ^ (x - 2) * 16 * pm ^ x := by
        rw [Real.mul_rpow (by norm_num) hpm_pos.le, ← rpow_sub_two_mul_sq (by norm_num) x]; norm_num
      have h4_le := Real.rpow_le_rpow (by norm_num) (by linarith : (4 : ℝ) ≤ pm)
        (by linarith : 0 ≤ x - 2)
      have hpow_eq : pm ^ (x - 2) * pm ^ x = pm ^ (2 * x - 2) := by
        rw [← Real.rpow_add hpm_pos]; ring_nf
      have hmul : (4 * pm) ^ x ≤ 16 * pm ^ (2 * x - 2) := by
        calc (4 * pm) ^ x
          _ = 16 * ((4 : ℝ) ^ (x - 2) * pm ^ x) := by rw [h4x]; ring
          _ ≤ 16 * (pm ^ (x - 2) * pm ^ x) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h4_le (Real.rpow_nonneg hpm_pos.le _)) (by norm_num)
          _ = 16 * pm ^ (2 * x - 2) := by rw [hpow_eq]
      linarith
    have hden_pos : 0 < (q : ℝ) ^ x - 1 := by
      linarith [Real.one_lt_rpow (by linarith : 1 < (q : ℝ)) (by linarith : 0 < x)]
    have hlhs_pos : (0 : ℝ) < 1 / (2 * Real.log (4 * pm)) :=
      one_div_pos.mpr (by linarith)
    dsimp only [f]; rw [(hidx_spec q hq).2.2]
    calc 1 / (32 * Real.log (4 * pm) * pm ^ (2 * x - 2))
      _ = (1 / (2 * Real.log (4 * pm))) / (16 * pm ^ (2 * x - 2)) := by rw [div_div]; ring
      _ ≤ (1 / (2 * Real.log (4 * pm))) / ((q : ℝ) ^ x - 1) :=
          div_le_div_of_nonneg_left hlhs_pos.le hden_pos hden_lt.le
      _ ≤ (Real.log (q : ℝ) / Real.log pm - sievedZetaReal (m + idx q + 1) x) /
            ((q : ℝ) ^ x - 1) :=
          div_le_div_of_nonneg_right hnum_gt.le hden_pos.le
  have hmid_sum : pm / (144 * Real.log (4 * pm) ^ 2 * pm ^ (2 * x - 2)) ≤
      ∑ n ∈ Pset, f n := by
    rw [Finset.sum_image hinj_idx]
    have hsum_c : ∑ _ ∈ Smid, (1 / (32 * Real.log (4 * pm) * pm ^ (2 * x - 2))) =
        (Smid.card : ℝ) * (1 / (32 * Real.log (4 * pm) * pm ^ (2 * x - 2))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : (Smid.card : ℝ) * (1 / (32 * Real.log (4 * pm) * pm ^ (2 * x - 2))) ≤
        ∑ q ∈ Smid, f (idx q) := hsum_c ▸ Finset.sum_le_sum hfn_mid
    have hcard := prime_count_Ioc_two_mul_ge hpm769
    dsimp only [Smid, pm_nat] at h1 hcard
    have h2 := mul_le_mul_of_nonneg_right hcard.le
      (by positivity : 0 ≤ 1 / (32 * Real.log (4 * pm) * pm ^ (2 * x - 2)))
    have heq : (pm / ((9 / 2) * Real.log (4 * pm))) *
        (1 / (32 * Real.log (4 * pm) * pm ^ (2 * x - 2))) =
        pm / (144 * Real.log (4 * pm) ^ 2 * pm ^ (2 * x - 2)) := by
      field_simp [hlog4_pos.ne', (Real.rpow_pos_of_pos hpm_pos _).ne']; ring
    linarith [h1, h2, heq]
  have hneg_f0 : -f 0 < (2 / 769) / pm ^ (2 * x - 2) := by
    dsimp only [f]; simp only [Nat.add_zero]
    rw [div_self hlog_pm_pos.ne', ← neg_sub (sievedZetaReal (m + 1) x) 1, neg_div]
    have hs1 := sievedZetaReal_sub_one_le (m + 1) hx
    have hpm1_gt : pm < (Nat.nth Nat.Prime (m + 1) : ℝ) := by
      dsimp only [pm, pm_nat]; exact_mod_cast nth_prime_strictMono (Nat.lt_add_one m)
    have hsub_lt : pm < (Nat.nth Nat.Prime (m + 1) : ℝ) - 1 := by
      have h1 := nth_prime_add_two_mul_le hm 1; simp only [Nat.mul_one] at h1
      have : pm + 2 ≤ (Nat.nth Nat.Prime (m + 1) : ℝ) := by
        dsimp only [pm, pm_nat]; exact_mod_cast h1
      linarith
    have hden_lt : pm ^ (x - 1) < (Nat.nth Nat.Prime (m + 1) : ℝ) ^ (x - 2) *
        ((Nat.nth Nat.Prime (m + 1) : ℝ) - 1) := by
      rw [show pm ^ (x - 1) = pm ^ (x - 2) * pm by
        rw [show x - 1 = (x - 2) + 1 by ring, Real.rpow_add hpm_pos, Real.rpow_one]]
      exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (z := x - 2) hpm_pos.le hpm1_gt.le (by linarith)) hpm_pos.le).trans_lt
        (mul_lt_mul_of_pos_left hsub_lt (Real.rpow_pos_of_pos (nth_prime_cast_pos (m + 1)) _))
    have hstrict_s1 := lt_of_le_of_lt hs1
      (one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hpm_pos _) hden_lt)
    have hpmx_ge := two_le_rpow_of_two_le (by linarith : (2 : ℝ) ≤ pm) hx
    have hdiv_lt : (sievedZetaReal (m + 1) x - 1) / (pm ^ x - 1) <
        (1 / pm ^ (x - 1)) / ((1 / 2) * pm ^ x) :=
      (div_lt_div_of_pos_right hstrict_s1 (by linarith)).trans_le
        (div_le_div_of_nonneg_left (by positivity)
          (mul_pos (by norm_num) (Real.rpow_pos_of_pos hpm_pos x)) (by linarith))
    have heq : (1 / pm ^ (x - 1)) / ((1 / 2) * pm ^ x) = 2 / pm ^ (2 * x - 1) := by
      have hpow : pm ^ (x - 1) * pm ^ x = pm ^ (2 * x - 1) := by
        rw [← Real.rpow_add hpm_pos]; ring_nf
      rw [div_div,
        show pm ^ (x - 1) * ((1 / 2) * pm ^ x) = (1 / 2) * (pm ^ (x - 1) * pm ^ x) by ring,
        hpow]; field_simp [(Real.rpow_pos_of_pos hpm_pos (2 * x - 1)).ne']
    have hpow2 : 2 / pm ^ (2 * x - 1) ≤ (2 / 769) / pm ^ (2 * x - 2) := by
      have hpeq : pm ^ (2 * x - 1) = pm * pm ^ (2 * x - 2) := by
        rw [show 2 * x - 1 = 1 + (2 * x - 2) by ring, Real.rpow_add hpm_pos, Real.rpow_one]
      rw [hpeq, div_div]
      exact div_le_div_of_nonneg_left (by norm_num)
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos hpm_pos _))
        (mul_le_mul_of_nonneg_right hpm_ge (Real.rpow_nonneg hpm_pos.le _))
    linarith [hdiv_lt, heq, hpow2]
  let tel : ℕ → ℝ := fun n ↦ if n = 0 then 0 else
    (7 / (99 * pm ^ (2 * x - 4))) *
      (1 / (pm + 2 * ((n - 1 : ℕ) : ℝ)) ^ 2 - 1 / (pm + 2 * (n : ℝ)) ^ 2)
  have htel_nonneg : ∀ n : ℕ, 0 ≤ tel n := fun n ↦ by
    dsimp only [tel]; split_ifs with h0
    · exact le_rfl
    · have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      exact mul_nonneg (by positivity)
        (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by nlinarith)))
  have htel_has : HasSum tel ((7 / 99) / pm ^ (2 * x - 2)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg htel_nonneg]
    have hshift : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), tel n =
        (7 / (99 * pm ^ (2 * x - 4))) * ∑ k ∈ Finset.range N,
          (1 / (pm + 2 * (k : ℝ)) ^ 2 - 1 / (pm + 2 * ((k + 1 : ℕ) : ℝ)) ^ 2) := fun N ↦ by
      rw [Finset.sum_range_succ', Finset.mul_sum]; simp [tel]
    have hlim := (hasSum_inv_sq_sub_inv_sq_step hpm_pos zero_lt_two).tendsto_sum_nat.const_mul
      (7 / (99 * pm ^ (2 * x - 4)))
    have hpow_eq : pm ^ (2 * x - 4) * pm ^ 2 = pm ^ (2 * x - 2) := by
      rw [show pm ^ (2 : ℕ) = pm ^ (2 : ℝ) by norm_num, ← Real.rpow_add hpm_pos]; ring_nf
    rw [show (7 / (99 * pm ^ (2 * x - 4))) * (1 / pm ^ 2) = (7 / 99) / pm ^ (2 * x - 2) by
      rw [div_mul_div_comm, mul_one, mul_assoc, hpow_eq, div_div]] at hlim
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp (hlim.congr fun N ↦ (hshift N).symm)
  let R := Finset.range (pm_nat ^ 2 + 1)
  have hrest_bound : -((7 / 99) / pm ^ (2 * x - 2)) ≤
      ∑ n ∈ (R \ insert 0 Pset), f n := by
    have h1 : -∑ n ∈ (R \ insert 0 Pset), tel n ≤ ∑ n ∈ (R \ insert 0 Pset), f n := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn_not : n ≠ 0 := by
        intro h0; subst h0; simp at hn
      dsimp only [tel]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn_not]
      exact neg_tel_le_term hm3 hpm769 (by omega) hx
    have h2 : ∑ n ∈ (R \ insert 0 Pset), tel n ≤ (7 / 99) / pm ^ (2 * x - 2) :=
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) fun _ _ _ ↦ htel_nonneg _).trans
        (htel_has.summable.sum_le_tsum _ fun _ _ ↦ htel_nonneg _)).trans_eq htel_has.tsum_eq
    linarith
  have hR_split : ∑ n ∈ R, f n = f 0 + ∑ n ∈ Pset, f n + ∑ n ∈ (R \ insert 0 Pset), f n := by
    have hsub0 : insert 0 Pset ⊆ R := Finset.insert_subset_iff.mpr
      ⟨Finset.mem_range.mpr (by omega), hP_sub⟩
    rw [← Finset.sum_sdiff hsub0, Finset.sum_insert h0_not_P]; ring
  have htail_pos : ∀ n ∉ R, 0 ≤ f n := fun n hn ↦ by
    have hn_ge : pm_nat ^ 2 + 1 ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
    have hsq : pm ^ 2 ≤ (Nat.nth Nat.Prime (m + n) : ℝ) := by
      have h1 := nth_prime_ge_add_two (m + n)
      dsimp only [pm, pm_nat]; exact_mod_cast (by omega : pm_nat ^ 2 ≤ Nat.nth Nat.Prime (m + n))
    exact log_ratio_sub_sieved_nonneg_of_sq_le hx hsq
  have hlog4_sq_bound : 144 * Real.log (4 * pm) ^ 2 < 13 * pm := by
    by_cases h262144 : pm < 262144
    · by_cases h4096 : pm < 4096
      · by_cases h2048 : pm < 2048
        · by_cases h1024 : pm < 1024
          · have h1 := Real.log_lt_log (by positivity)
              (by norm_num; linarith : 4 * pm < (2 : ℝ) ^ (12 : ℕ))
            rw [Real.log_pow] at h1; push_cast at h1
            have h2 : Real.log (4 * pm) < 833 / 100 := by linarith [log_two_bounds.2]
            have hsq : Real.log (4 * pm) ^ 2 < (833 / 100) ^ 2 := by nlinarith [hlog4_pos]
            linarith
          · have h1 := Real.log_lt_log (by positivity)
              (by norm_num; linarith : 4 * pm < (2 : ℝ) ^ (13 : ℕ))
            rw [Real.log_pow] at h1; push_cast at h1
            have h2 : Real.log (4 * pm) < 903 / 100 := by linarith [log_two_bounds.2]
            have hsq : Real.log (4 * pm) ^ 2 < (903 / 100) ^ 2 := by nlinarith [hlog4_pos]
            linarith
        · have h1 := Real.log_lt_log (by positivity)
            (by norm_num; linarith : 4 * pm < (2 : ℝ) ^ (14 : ℕ))
          rw [Real.log_pow] at h1; push_cast at h1
          have h2 : Real.log (4 * pm) < 972 / 100 := by linarith [log_two_bounds.2]
          have hsq : Real.log (4 * pm) ^ 2 < (972 / 100) ^ 2 := by nlinarith [hlog4_pos]
          linarith
      · have h1 := Real.log_lt_log (by positivity)
          (by norm_num; linarith : 4 * pm < (2 : ℝ) ^ (20 : ℕ))
        rw [Real.log_pow] at h1; push_cast at h1
        have h2 : Real.log (4 * pm) < 1388 / 100 := by linarith [log_two_bounds.2]
        have hsq : Real.log (4 * pm) ^ 2 < (1388 / 100) ^ 2 := by nlinarith [hlog4_pos]
        linarith
    · let u : ℝ := (4 * pm) ^ (1 / 4 : ℝ)
      have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
      have hu4 : u ^ 4 = 4 * pm := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hu_ge : (32 : ℝ) ≤ u := by
        by_contra hlt; push Not at hlt
        have hsq : u ^ 2 < 32 ^ 2 := by nlinarith
        have h4 : u ^ 4 < 32 ^ 4 := by nlinarith [sq_nonneg u]
        linarith [show (32 : ℝ) ^ 4 ≤ u ^ 4 by rw [hu4]; norm_num; linarith]
      have hlog_u : Real.log (4 * pm) ≤ 4 * u := by
        rw [← hu4, Real.log_pow]; push_cast
        linarith [Real.log_le_sub_one_of_pos hu_pos]
      have hsq : 144 * Real.log (4 * pm) ^ 2 ≤ 2304 * u ^ 2 := by nlinarith [hlog4_pos]
      have h4 : 2304 * u ^ 2 < 13 * pm := by
        have hu2_ge : (1024 : ℝ) ≤ u ^ 2 := by nlinarith
        have hu4_eq : u ^ 4 = u ^ 2 * u ^ 2 := by ring
        nlinarith [sq_nonneg (u ^ 2)]
      linarith
  have hmain_pos : (0 : ℝ) <
      -(2 / 769) + pm / (144 * Real.log (4 * pm) ^ 2) - 7 / 99 := by
    have h1 : (1 / 13 : ℝ) < pm / (144 * Real.log (4 * pm) ^ 2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  have hR_pos : (0 : ℝ) < ∑ n ∈ R, f n := by
    have hcomb : (-(2 / 769) + pm / (144 * Real.log (4 * pm) ^ 2) - 7 / 99) / pm ^ (2 * x - 2) ≤
        f 0 + ∑ n ∈ Pset, f n + ∑ n ∈ (R \ insert 0 Pset), f n := by
      rw [sub_div, add_div, div_div]
      have heq_f0 : -(2 / 769) / pm ^ (2 * x - 2) = -((2 / 769) / pm ^ (2 * x - 2)) := by ring
      linarith [neg_lt.mp hneg_f0, hmid_sum, hrest_bound, heq_f0]
    rw [hR_split]
    exact lt_of_lt_of_le (div_pos hmain_pos (Real.rpow_pos_of_pos hpm_pos _)) hcomb
  exact lt_of_lt_of_le hR_pos (hsum_f.sum_le_tsum R htail_pos)

public section

/-- Key derivative-sign inequality for $m \ge 1$ and $x \ge 2$:
$\zeta_m(x) - 1 < \sum_{n=0}^\infty \frac{\log p_{m+n} / \log p_m}{p_{m+n}^x - 1}$. -/
theorem sievedZetaReal_sub_one_lt_log_ratio_sum {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 2 ≤ x) :
    sievedZetaReal m x - 1 <
      ∑' n : ℕ,
        (Real.log (Nat.nth Nat.Prime (m + n) : ℝ) / Real.log (Nat.nth Nat.Prime m : ℝ)) /
          ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1) := by
  have hx1 : (1 : ℝ) < x := by linarith
  let pm : ℝ := Nat.nth Nat.Prime m
  have hhas_a := hasSum_sievedZetaReal_sub_one m hx1
  have hsum_b : Summable (fun n : ℕ ↦
      (Real.log (Nat.nth Nat.Prime (m + n) : ℝ) / Real.log pm) /
        ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1)) :=
    ((summable_log_nthPrime_div_rpow_sub_one m hx1).div_const (Real.log pm)).congr fun _ ↦ by ring
  have hdiff_eq :
      (∑' n : ℕ, (Real.log (Nat.nth Nat.Prime (m + n) : ℝ) / Real.log pm) /
          ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1)) - (sievedZetaReal m x - 1) =
      ∑' n : ℕ, ((Real.log (Nat.nth Nat.Prime (m + n) : ℝ) / Real.log pm -
          sievedZetaReal (m + n + 1) x) / ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1)) := by
    rw [← hhas_a.tsum_eq, ← hsum_b.tsum_sub hhas_a.summable]; exact tsum_congr fun _ ↦ by ring
  have hpos : 0 < ∑' n : ℕ, ((Real.log (Nat.nth Nat.Prime (m + n) : ℝ) / Real.log pm -
      sievedZetaReal (m + n + 1) x) / ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1)) := by
    rcases eq_or_ne m 1 with rfl | hm_ne1
    · exact sum_diff_pos_m1 hx
    · rcases le_or_gt m 134 with hm134 | hm135
      · exact sum_diff_pos_of_two_le_134 (by omega) hm134 hx
      · have hpm769 : 769 ≤ Nat.nth Nat.Prime m :=
          le_trans nth_prime_135_ge (nth_prime_strictMono.monotone (by omega : 135 ≤ m))
        exact sum_diff_pos_of_ge_769 hm hpm769 hx
  linarith [hdiff_eq, hpos]

end

end Papers.arxiv_2303_14532
