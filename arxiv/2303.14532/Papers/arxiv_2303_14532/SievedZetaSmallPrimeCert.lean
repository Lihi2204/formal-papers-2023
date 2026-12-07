module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh J. Bagul, "Stringent bounds for the
   non-zero Bernoulli numbers", arXiv:2303.14532 (v7), https://arxiv.org/abs/2303.14532.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14532.SievedZetaAsymptotics

import Mathlib.Data.Nat.Prime.Infinite

/-!
# Certified Small-Prime Derivative-Sign Inequality ($2 \le m \le 134$)

This module establishes the derivative-sign inequality
$0 < \sum_{n=0}^\infty \frac{\log p_{m+n} / \log p_m - \zeta_{m+n+1}(x)}{p_{m+n}^x - 1}$
for $2 \le m \le 134$ and $x \ge 2$ via a certified rational partial-sum computation over the
first 260 primes (`2` through `1657`), used in
`Papers.arxiv_2303_14532.sievedZetaReal_sub_one_lt_log_ratio_sum`.

## Main declarations
* `Papers.arxiv_2303_14532.sum_diff_pos_of_two_le_134`: positivity of the logarithmic-derivative
  comparison series for $2 \le m \le 134$ and $x \ge 2$.
-/

namespace Papers.arxiv_2303_14532

open scoped Nat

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

private lemma rpow_sub_two_mul_sq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    a ^ (x - 2) * a ^ 2 = a ^ x := by
  rw [show a ^ (2 : ℕ) = a ^ (2 : ℝ) by norm_num, ← Real.rpow_add ha, sub_add_cancel]

private lemma neg_div_le_neg_div_of_le {c a b : ℝ} (hc : c ≤ 0) (hb : 0 < b) (hab : b ≤ a) :
    c / b ≤ c / a :=
  neg_le_neg_iff.mp (by simpa [neg_div] using div_le_div_of_nonneg_left (neg_nonneg.mpr hc) hb hab)

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hneg : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
  have hprod : Real.exp (-1 / 3) * Real.exp (1 / 3) = 1 := by rw [← Real.exp_add]; norm_num
  have hthird : Real.exp (1 / 3) ≤ 3 / 2 := by nlinarith [Real.exp_pos (1 / 3)]
  have hexp1 : Real.exp 1 = Real.exp (1 / 3) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have hpos := Real.exp_pos (1 / 2); nlinarith [sq_nonneg (Real.exp (1 / 3))]

private lemma log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
  linarith

private lemma sub_div_le_log_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log (b / a) := by
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos (lt_of_lt_of_le ha hab) ha)
  rwa [show 1 - (b / a)⁻¹ = (b - a) / b by field_simp [ha.ne', (lt_of_lt_of_le ha hab).ne']] at h1

private lemma rpow_sub_one_ge_mul_sq_sub_one {P x : ℝ} (hP : 1 ≤ P) (hx : 2 ≤ x) :
    P ^ (x - 2) * (P ^ 2 - 1) ≤ P ^ x - 1 := by
  have h1 := Real.one_le_rpow hP (by linarith : 0 ≤ x - 2)
  have h2 := rpow_sub_two_mul_sq (by linarith : 0 < P) x; nlinarith

private def primeC0 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]
private def primeC1 : List ℕ :=
  [73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]
private def primeC2 : List ℕ :=
  [179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
   281]
private def primeC3 : List ℕ :=
  [283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401,
   409]
private def primeC4 : List ℕ :=
  [419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523,
   541]
private def primeC5 : List ℕ :=
  [547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653,
   659]
private def primeC6 : List ℕ :=
  [661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
   809]
private def primeC7 : List ℕ :=
  [811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937,
   941]
private def primeC8 : List ℕ :=
  [947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051,
   1061, 1063, 1069]
private def primeC9 : List ℕ :=
  [1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193,
   1201, 1213, 1217, 1223]
private def primeC10 : List ℕ :=
  [1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321,
   1327, 1361, 1367, 1373]
private def primeC11 : List ℕ :=
  [1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487,
   1489, 1493, 1499, 1511]
private def primeC12 : List ℕ :=
  [1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
   1621, 1627, 1637, 1657]

private def primeChunks1 : List (List ℕ) :=
  [primeC0, primeC1, primeC2, primeC3, primeC4, primeC5, primeC6]

private def primeChunks2 : List (List ℕ) :=
  [primeC7, primeC8, primeC9, primeC10, primeC11, primeC12]

private def primeList260 : List ℕ := primeChunks1.flatten ++ primeChunks2.flatten

private def smallPrimes41 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

private def isSmallPrime (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes41.all (fun d ↦ n == d || n % d != 0)

private lemma prime_le_42_mem : ∀ d ∈ List.range 43, Nat.Prime d → d ∈ smallPrimes41 := by
  decide

private lemma smallPrimes41_prime : ∀ d ∈ smallPrimes41, Nat.Prime d := by decide

private lemma isSmallPrime_sound {n : ℕ} (hn : n ≤ 1680) (h : isSmallPrime n = true) :
    Nat.Prime n := by
  simp only [isSmallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  by_contra hnp
  have hmin_p : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmin_le : n.minFac ≤ 42 := by nlinarith
  have hmem := prime_le_42_mem n.minFac (List.mem_range.mpr (by omega)) hmin_p
  rcases h.2 n.minFac hmem with heq | hmod
  · exact hnp (heq ▸ hmin_p)
  · exact hmod (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))

private lemma isSmallPrime_complete {n : ℕ} (hp : Nat.Prime n) : isSmallPrime n = true := by
  simp only [isSmallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  refine ⟨hp.two_le, fun d hd ↦ ?_⟩
  rcases eq_or_ne n d with rfl | hne
  · exact Or.inl rfl
  · refine Or.inr fun hmod ↦ hne ?_
    have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
    exact (hp.dvd_iff_eq (smallPrimes41_prime d hd).ne_one).mp hdvd

private def noPrimeFrom : ℕ → ℕ → Bool
  | _, 0 => true
  | a, k + 1 => !isSmallPrime a && noPrimeFrom (a + 1) k

private lemma noPrimeFrom_spec : ∀ (k a : ℕ), a + k ≤ 1680 → noPrimeFrom a k = true →
    ∀ r < k, ¬ Nat.Prime (a + r)
  | 0, _, _, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | k + 1, a, hle, h, r, hr => by
    simp only [noPrimeFrom, Bool.and_eq_true, Bool.not_eq_true'] at h
    cases r with
    | zero =>
      rw [Nat.add_zero]; intro hp
      have hsp := isSmallPrime_complete hp; simp [hsp] at h
    | succ r =>
      rw [show a + (r + 1) = (a + 1) + r by omega]
      exact noPrimeFrom_spec k (a + 1) (by omega) h.2 r (Nat.succ_lt_succ_iff.mp hr)

private def checkPrimeList : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, p :: ps =>
      prev < p && isSmallPrime p && noPrimeFrom (prev + 1) (p - prev - 1) && checkPrimeList p ps

private lemma checkPrimeList_append : ∀ (prev : ℕ) (l₁ l₂ : List ℕ),
    checkPrimeList prev l₁ = true → checkPrimeList (l₁.getLastD prev) l₂ = true →
    checkPrimeList prev (l₁ ++ l₂) = true
  | _, [], _, _, h2 => h2
  | prev, p :: ps, l₂, h1, h2 => by
    simp only [List.cons_append, checkPrimeList, Bool.and_eq_true] at h1 ⊢
    simp only [List.getLastD_cons] at h2
    exact ⟨h1.1, checkPrimeList_append p ps l₂ h1.2 h2⟩

private def checkChunks : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | prev, c :: cs => checkPrimeList prev c && checkChunks (c.getLastD prev) cs

private lemma checkChunks_spec : ∀ (prev : ℕ) (cs : List (List ℕ)),
    checkChunks prev cs = true → checkPrimeList prev cs.flatten = true
  | _, [], _ => by simp [checkPrimeList]
  | prev, c :: cs, h => by
    simp only [checkChunks, Bool.and_eq_true] at h
    rw [List.flatten_cons]
    exact checkPrimeList_append prev c cs.flatten h.1 (checkChunks_spec _ cs h.2)

private lemma checkPrimeList_spec : ∀ (prev : ℕ) (l : List ℕ),
    (∀ x ∈ l, x ≤ 1680) → checkPrimeList prev l = true →
    ∀ (k : ℕ) (hk : k < l.length), l[k] = Nat.nth Nat.Prime (Nat.count Nat.Prime (prev + 1) + k)
  | _, [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | prev, p :: ps, hle, hchk, k, hk => by
    simp only [checkPrimeList, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hlt, hsp⟩, hgap⟩, hrest⟩
    have hp_le : p ≤ 1680 := hle p (List.mem_cons_self ..)
    have hp : Nat.Prime p := isSmallPrime_sound hp_le hsp
    have hgap' := noPrimeFrom_spec (p - prev - 1) (prev + 1) (by omega) hgap
    have hc_eq : Nat.count Nat.Prime (prev + 1) = Nat.count Nat.Prime p := by
      have hstep : ∀ d, d ≤ p - (prev + 1) →
          Nat.count Nat.Prime (prev + 1 + d) = Nat.count Nat.Prime (prev + 1) := fun d hd ↦ by
        induction d with
        | zero => simp
        | succ d ih =>
          rw [show prev + 1 + (d + 1) = (prev + 1 + d) + 1 by omega, Nat.count_succ,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (hgap' d (by omega))), Nat.add_zero,
            ih (by omega)]
      exact (hstep (p - (prev + 1)) le_rfl).symm.trans (congrArg (Nat.count Nat.Prime) (by omega))
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]; rw [hc_eq]; exact (Nat.nth_count hp).symm
    | succ k =>
      have hc1 : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime (prev + 1) + 1 := by
        rw [Nat.count_succ, ite_eq_left_iff.mpr (fun h ↦ absurd hp h), hc_eq]
      have ih := checkPrimeList_spec p ps (fun x hx ↦ hle x (List.mem_cons_of_mem _ hx)) hrest k
        (Nat.succ_lt_succ_iff.mp hk)
      rwa [hc1, show Nat.count Nat.Prime (prev + 1) + 1 + k =
        Nat.count Nat.Prime (prev + 1) + (k + 1) by omega] at ih

private def nthPrime260 (k : ℕ) : ℕ := (primeList260[k]?).getD 2

private lemma primeList260_valid : checkPrimeList 1 primeList260 = true :=
  checkPrimeList_append 1 primeChunks1.flatten primeChunks2.flatten
    (checkChunks_spec 1 primeChunks1 (by decide))
    (checkChunks_spec 809 primeChunks2 (by decide))

private lemma primeChunks1_bound :
    primeChunks1.all (fun c ↦ c.all (fun x ↦ decide (x ≤ 1680))) = true := by decide
private lemma primeChunks2_bound :
    primeChunks2.all (fun c ↦ c.all (fun x ↦ decide (x ≤ 1680))) = true := by decide

private lemma primeList260_bound : ∀ x ∈ primeList260, x ≤ 1680 := by
  intro x hx
  simp only [primeList260, List.mem_append, List.mem_flatten] at hx
  rcases hx with ⟨c, hc, hxc⟩ | ⟨c, hc, hxc⟩
  · exact decide_eq_true_eq.mp
      (List.all_eq_true.mp (List.all_eq_true.mp primeChunks1_bound c hc) x hxc)
  · exact decide_eq_true_eq.mp
      (List.all_eq_true.mp (List.all_eq_true.mp primeChunks2_bound c hc) x hxc)

private lemma primeChunks1_len : primeChunks1.flatten.length = 140 := by
  rw [List.length_flatten]; decide
private lemma primeChunks2_len : primeChunks2.flatten.length = 120 := by
  rw [List.length_flatten]; decide
private lemma primeList260_len : primeList260.length = 260 := by
  rw [primeList260, List.length_append, primeChunks1_len, primeChunks2_len]
private lemma count_prime_two : Nat.count Nat.Prime 2 = 0 := by decide

private lemma nthPrime260_eq {k : ℕ} (hk : k < 260) : nthPrime260 k = Nat.nth Nat.Prime k := by
  have hk' : k < primeList260.length := primeList260_len ▸ hk
  dsimp only [nthPrime260]; rw [List.getElem?_eq_getElem hk', Option.getD_some]
  have h := checkPrimeList_spec 1 primeList260 primeList260_bound primeList260_valid k hk'
  rw [count_prime_two, Nat.zero_add] at h; exact h

private abbrev QPair := ℤ × ℤ
private noncomputable def qVal (a : QPair) : ℝ := (a.1 : ℝ) / (a.2 : ℝ)
private def qAdd (a b : QPair) : QPair := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)
private def qSub (a b : QPair) : QPair := (a.1 * b.2 - b.1 * a.2, a.2 * b.2)
private def qDiv (a b : QPair) : QPair := (a.1 * b.2, a.2 * b.1)
private def qNorm (a : QPair) : QPair :=
  if 1000000000000000000000000000000000000 < a.2 then
    (a.1 / 1000000000000000000,
      if 0 ≤ a.1 then a.2 / 1000000000000000000 + 1 else a.2 / 1000000000000000000)
  else a

private lemma qNorm_pos {a : QPair} (ha : 0 < a.2) : 0 < (qNorm a).2 := by
  dsimp only [qNorm]; split_ifs <;> omega

private lemma qAdd_val {a b : QPair} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    qVal (qAdd a b) = qVal a + qVal b := by
  dsimp only [qVal, qAdd]; push_cast; field_simp [Int.cast_ne_zero.mpr ha, Int.cast_ne_zero.mpr hb]

private lemma qSub_val {a b : QPair} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    qVal (qSub a b) = qVal a - qVal b := by
  dsimp only [qVal, qSub]; push_cast; field_simp [Int.cast_ne_zero.mpr ha, Int.cast_ne_zero.mpr hb]

private lemma qDiv_val {a b : QPair} (ha : a.2 ≠ 0) (hb1 : b.1 ≠ 0) (hb2 : b.2 ≠ 0) :
    qVal (qDiv a b) = qVal a / qVal b := by
  dsimp only [qVal, qDiv]; push_cast
  field_simp [Int.cast_ne_zero.mpr ha, Int.cast_ne_zero.mpr hb1, Int.cast_ne_zero.mpr hb2]

private lemma qNorm_val_le {a : QPair} (ha : 0 < a.2) : qVal (qNorm a) ≤ qVal a := by
  dsimp only [qNorm]; split_ifs with hbig ha1
  · dsimp only [qVal]; rw [div_le_div_iff₀ (Int.cast_pos.mpr (by omega)) (Int.cast_pos.mpr ha)]
    have h1 : (a.1 / 1000000000000000000) * 1000000000000000000 ≤ a.1 :=
      Int.ediv_mul_le a.1 (by norm_num)
    have h2 : a.2 ≤ (a.2 / 1000000000000000000 + 1) * 1000000000000000000 := by omega
    have hq : 0 ≤ a.1 / 1000000000000000000 := by omega
    have hmul : (a.1 / 1000000000000000000) * a.2 ≤ a.1 * (a.2 / 1000000000000000000 + 1) := by
      calc (a.1 / 1000000000000000000) * a.2
        _ ≤ (a.1 / 1000000000000000000) *
              ((a.2 / 1000000000000000000 + 1) * 1000000000000000000) :=
            Int.mul_le_mul_of_nonneg_left h2 hq
        _ = ((a.1 / 1000000000000000000) * 1000000000000000000) *
              (a.2 / 1000000000000000000 + 1) := by ring
        _ ≤ a.1 * (a.2 / 1000000000000000000 + 1) :=
            Int.mul_le_mul_of_nonneg_right h1 (by omega)
    exact_mod_cast hmul
  · dsimp only [qVal]; rw [div_le_div_iff₀ (Int.cast_pos.mpr (by omega)) (Int.cast_pos.mpr ha)]
    have h1 : (a.1 / 1000000000000000000) * 1000000000000000000 ≤ a.1 :=
      Int.ediv_mul_le a.1 (by norm_num)
    have h2 : (a.2 / 1000000000000000000) * 1000000000000000000 ≤ a.2 :=
      Int.ediv_mul_le a.2 (by norm_num)
    have hq : a.1 / 1000000000000000000 ≤ 0 := by omega
    have hmul : (a.1 / 1000000000000000000) * a.2 ≤ a.1 * (a.2 / 1000000000000000000) := by
      calc (a.1 / 1000000000000000000) * a.2
        _ ≤ (a.1 / 1000000000000000000) *
              ((a.2 / 1000000000000000000) * 1000000000000000000) :=
            Int.mul_le_mul_of_nonpos_left hq h2
        _ = ((a.1 / 1000000000000000000) * 1000000000000000000) *
              (a.2 / 1000000000000000000) := by ring
        _ ≤ a.1 * (a.2 / 1000000000000000000) :=
            Int.mul_le_mul_of_nonneg_right h1 (by omega)
    exact_mod_cast hmul
  · exact le_rfl

private def lUpZ (m : ℕ) : ℤ :=
  if m ≤ 2 then 2 else if m ≤ 3 then 3 else if m ≤ 10 then 4 else if m ≤ 30 then 5 else 7

private def qLoop (posScale : ℤ) : ℕ → ℤ → ℤ → ℤ → QPair → QPair → List ℕ → QPair
  | 0, _, _, _, _, acc, _ => acc
  | _ + 1, _, _, _, _, acc, [] => acc
  | _ + 1, _, _, _, _, acc, [_] => acc
  | n + 1, thresh, lUp, prev, lDiff, acc, q :: q1 :: rest =>
      if (q : ℤ) < thresh then
        let lDiff' := qNorm (qAdd lDiff ((q : ℤ) - prev, (q : ℤ)))
        let dLo := qNorm (qSub (qDiv lDiff' (lUp, 1)) (1, (q1 : ℤ) - 1))
        let term := if 0 ≤ dLo.1 then qDiv dLo (posScale * (q : ℤ) ^ 2, 1)
                    else qDiv dLo ((q : ℤ) ^ 2 - 1, 1)
        qLoop posScale n thresh lUp (q : ℤ) lDiff' (qNorm (qAdd acc term)) (q1 :: rest)
      else acc

private def qCheckSumFast (posScale : ℤ) (m : ℕ) : QPair :=
  match primeList260.drop m with
  | pm :: pm1 :: rest =>
      let thresh : ℤ :=
        if posScale = 2 then (if m ≤ 3 then 250 else max 50 (2 * (pm : ℤ)))
        else (if m = 2 then 36 else if m = 3 then 78 else max 50 (2 * (pm : ℤ)))
      let init : QPair := (-1, ((pm1 : ℤ) - 1) * ((pm : ℤ) ^ 2 - 1))
      qLoop posScale 119 thresh (lUpZ m) (pm : ℤ) (0, 1) init (pm1 :: rest)
  | _ => (0, 1)

private def qCheckOne (m : ℕ) : Bool :=
  let r1 := qCheckSumFast 2 m
  let r2 := qCheckSumFast 1 m
  decide (0 < r1.1 ∧ 0 < r1.2 ∧ 0 < r2.1 ∧ 0 < r2.2)

private lemma qCheckChunk0 : ((List.range 28).map (· + 2)).all qCheckOne = true := by
  decide +kernel
private lemma qCheckChunk1 : ((List.range 28).map (· + 30)).all qCheckOne = true := by
  decide +kernel
private lemma qCheckChunk2 : ((List.range 28).map (· + 58)).all qCheckOne = true := by
  decide +kernel
private lemma qCheckChunk3 : ((List.range 28).map (· + 86)).all qCheckOne = true := by
  decide +kernel
private lemma qCheckChunk4 : ((List.range 21).map (· + 114)).all qCheckOne = true := by
  decide +kernel

private def threshOk (i : ℕ) : Bool :=
  decide ((if i ≤ 3 then 250 else max 50 (2 * nthPrime260 i)) ≤ nthPrime260 (i + 120))

private lemma threshOk_0 : (List.range 45).all threshOk = true := by decide
private lemma threshOk_1 : ((List.range 45).map (· + 45)).all threshOk = true := by decide
private lemma threshOk_2 : ((List.range 45).map (· + 90)).all threshOk = true := by decide

private lemma thresh_le_add_120 {m : ℕ} (hm : m ≤ 134) :
    (if m ≤ 3 then 250 else max 50 (2 * nthPrime260 m)) ≤ nthPrime260 (m + 120) := by
  refine decide_eq_true_eq.mp ?_
  by_cases h45 : m < 45
  · exact List.all_eq_true.mp threshOk_0 m (List.mem_range.mpr h45)
  · by_cases h90 : m < 90
    · exact List.all_eq_true.mp threshOk_1 m
        (List.mem_map.mpr ⟨m - 45, List.mem_range.mpr (by omega), by omega⟩)
    · exact List.all_eq_true.mp threshOk_2 m
        (List.mem_map.mpr ⟨m - 90, List.mem_range.mpr (by omega), by omega⟩)

private lemma lUpZ_ge_log {m : ℕ} (hm134 : m ≤ 134) :
    Real.log (Nat.nth Nat.Prime m : ℝ) ≤ (lUpZ m : ℝ) := by
  have hlog_pow : ∀ k : ℕ, (Nat.nth Nat.Prime m : ℝ) < (2 : ℝ) ^ k →
      Real.log (Nat.nth Nat.Prime m : ℝ) < (k : ℝ) * (7 / 10) := fun k hlt ↦ by
    have h1 := Real.log_lt_log (nth_prime_cast_pos m) hlt; rw [Real.log_pow] at h1
    nlinarith [log_two_lt_seven_tenths, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  dsimp only [lUpZ]; split_ifs with h2 h3 h10 h30
  · have := nth_prime_strictMono.monotone h2
    have hp2 : Nat.nth Nat.Prime 2 = 5 := by rw [← nthPrime260_eq (by omega)]; decide
    have hpm5 : (Nat.nth Nat.Prime m : ℝ) ≤ 5 := by
      exact_mod_cast (by omega : Nat.nth Nat.Prime m ≤ 5)
    have he1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; linarith
    have he2 : (5 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith
    push_cast
    exact (Real.log_le_log (nth_prime_cast_pos m) (hpm5.trans he2)).trans
      (by rw [Real.log_exp])
  · have := nth_prime_strictMono.monotone h3
    have hp3 : Nat.nth Nat.Prime 3 = 7 := by rw [← nthPrime260_eq (by omega)]; decide
    have := hlog_pow 3 (by
      have : (Nat.nth Nat.Prime m : ℝ) ≤ 7 := by exact_mod_cast (by omega : Nat.nth Nat.Prime m ≤ 7)
      norm_num; linarith)
    push_cast at *; linarith
  · have := nth_prime_strictMono.monotone h10
    have hp10 : Nat.nth Nat.Prime 10 = 31 := by rw [← nthPrime260_eq (by omega)]; decide
    have := hlog_pow 5 (by
      have : (Nat.nth Nat.Prime m : ℝ) ≤ 31 := by
        exact_mod_cast (by omega : Nat.nth Nat.Prime m ≤ 31)
      norm_num; linarith)
    push_cast at *; linarith
  · have := nth_prime_strictMono.monotone h30
    have hp30 : Nat.nth Nat.Prime 30 = 127 := by rw [← nthPrime260_eq (by omega)]; decide
    have := hlog_pow 7 (by
      have : (Nat.nth Nat.Prime m : ℝ) ≤ 127 := by
        exact_mod_cast (by omega : Nat.nth Nat.Prime m ≤ 127)
      norm_num; linarith)
    push_cast at *; linarith
  · have := nth_prime_strictMono.monotone hm134
    have hp134 : Nat.nth Nat.Prime 134 = 761 := by rw [← nthPrime260_eq (by omega)]; decide
    have := hlog_pow 10 (by
      have : (Nat.nth Nat.Prime m : ℝ) ≤ 761 := by
        exact_mod_cast (by omega : Nat.nth Nat.Prime m ≤ 761)
      norm_num; linarith)
    push_cast at *; linarith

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

private lemma log_ratio_sub_sieved_nonneg_of_two_mul_le {m n : ℕ} (hm2 : 2 ≤ m) (hm134 : m ≤ 134)
    {x : ℝ} (hx : 2 ≤ x)
    (h2m : max (50 : ℝ) (2 * (Nat.nth Nat.Prime m : ℝ)) ≤ (Nat.nth Nat.Prime (m + n) : ℝ)) :
    0 ≤ (Real.log (Nat.nth Nat.Prime (m + n) : ℝ) / Real.log (Nat.nth Nat.Prime m : ℝ) -
      sievedZetaReal (m + n + 1) x) / ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1) := by
  let pm : ℝ := Nat.nth Nat.Prime m; let q : ℝ := Nat.nth Nat.Prime (m + n)
  have h50 : (50 : ℝ) ≤ q := (le_max_left _ _).trans h2m
  have h2m' : 2 * pm ≤ q := (le_max_right _ _).trans h2m
  have hpm_ge : (5 : ℝ) ≤ pm := by
    have h2 := nth_prime_strictMono.monotone hm2
    have hp2 : Nat.nth Nat.Prime 2 = 5 := by rw [← nthPrime260_eq (by omega)]; decide
    dsimp only [pm]; exact_mod_cast (by omega : 5 ≤ Nat.nth Nat.Prime m)
  have hpm_le : pm ≤ (1024 : ℝ) := by
    have h134 := nth_prime_strictMono.monotone hm134
    have hp134 : Nat.nth Nat.Prime 134 = 761 := by rw [← nthPrime260_eq (by omega)]; decide
    dsimp only [pm]; exact_mod_cast (by omega : Nat.nth Nat.Prime m ≤ 1024)
  have hlog_pm_pos : 0 < Real.log pm := Real.log_pos (by linarith)
  have hlog_pm_lt : Real.log pm < 77 / 10 := by
    have h1 := Real.log_lt_log (by linarith) (by norm_num; linarith : pm < (2 : ℝ) ^ (11 : ℕ))
    rw [Real.log_pow] at h1; push_cast at h1; linarith [log_two_lt_seven_tenths]
  have hlog_q : Real.log (2 * pm) ≤ Real.log q := Real.log_le_log (by linarith) h2m'
  rw [Real.log_mul (by norm_num) (by linarith)] at hlog_q
  have hlog_ratio : 1 + 1 / 16 < Real.log q / Real.log pm := by
    have h1 := div_le_div_of_nonneg_right hlog_q hlog_pm_pos.le
    rw [add_div, div_self hlog_pm_pos.ne', add_comm] at h1
    have h2 := lt_trans (div_lt_div_of_pos_right half_lt_log_two (by norm_num : (0 : ℝ) < 77 / 10))
      (div_lt_div_of_pos_left (a := Real.log 2) (by positivity) hlog_pm_pos hlog_pm_lt)
    linarith
  have hsieve_le : sievedZetaReal (m + n + 1) x ≤ 1 + 1 / 50 := by
    have hq1_ge : q + 1 ≤ (Nat.nth Nat.Prime (m + n + 1) : ℝ) := by
      dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (nth_prime_strictMono (Nat.lt_add_one _))
    have hpow1 := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ Nat.nth Nat.Prime (m + n + 1))
      (by linarith : 0 ≤ x - 2)
    have hden_ge : (50 : ℝ) ≤ (Nat.nth Nat.Prime (m + n + 1) : ℝ) ^ (x - 2) *
        ((Nat.nth Nat.Prime (m + n + 1) : ℝ) - 1) := by nlinarith
    linarith [sievedZetaReal_sub_one_le (m + n + 1) hx,
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 50) hden_ge]
  dsimp only [q, pm] at hlog_ratio hsieve_le
  exact div_nonneg (by linarith) (nth_prime_rpow_sub_one_pos (m + n) (by linarith)).le

private lemma neg_quot_bound_of_sq_ge {d W q x : ℝ} (hd : d < 0) (hW : 0 < W)
    (hq : 1 < q) (hx : 2 ≤ x) (hq2 : W ≤ (q ^ 2) ^ (x - 2)) :
    (d / (q ^ 2 - 1)) / W ≤ (d / q ^ (x - 2)) / (q ^ x - 1) := by
  have hq_pos : 0 < q := by linarith
  have hden_ge : (q ^ 2 - 1) * q ^ (x - 2) ≤ q ^ x - 1 := by
    simpa [mul_comm] using rpow_sub_one_ge_mul_sq_sub_one (by linarith : 1 ≤ q) hx
  have hq2_eq : q ^ (x - 2) * q ^ (x - 2) = (q ^ 2) ^ (x - 2) := by
    rw [← Real.rpow_two q, ← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]; ring_nf
  have hs1 : d / ((q ^ 2 - 1) * W) ≤ d / ((q ^ 2 - 1) * (q ^ 2) ^ (x - 2)) := by
    rw [← div_div, ← div_div]
    exact neg_div_le_neg_div_of_le (div_neg_of_neg_of_pos hd (by nlinarith)).le hW hq2
  have hs2 : d / ((q ^ 2 - 1) * (q ^ 2) ^ (x - 2)) =
      (d / q ^ (x - 2)) / ((q ^ 2 - 1) * q ^ (x - 2)) := by
    rw [← hq2_eq]; field_simp [(by nlinarith : q ^ 2 - 1 ≠ 0), (Real.rpow_pos_of_pos hq_pos _).ne']
  have hs3 := neg_div_le_neg_div_of_le
    (div_neg_of_neg_of_pos hd (Real.rpow_pos_of_pos hq_pos (x - 2))).le
    (mul_pos (by nlinarith) (Real.rpow_pos_of_pos hq_pos (x - 2))) hden_ge
  rw [div_div]; linarith

private lemma qLoop_step_bound {m n : ℕ} (hm1 : 1 ≤ m) (hm134 : m ≤ 134) (hn1 : 1 ≤ n)
    (hn120 : n < 120) {x : ℝ} (hx : 2 ≤ x) {posScale : ℤ} {W : ℝ}
    (hposScale : 0 < posScale) (hW_pos : 0 < W)
    (hW_le_q2 : ∀ {q : ℝ}, (Nat.nth Nat.Prime (m + 1) : ℝ) ≤ q → W ≤ (q ^ 2) ^ (x - 2))
    (hq_lt_r : (Nat.nth Nat.Prime (m + n) : ℝ) ^ (x - 2) ≤ (posScale : ℝ) * W)
    {lDiffQ : QPair} (hlD_pos : 0 < lDiffQ.2)
    (hlDiff : qVal lDiffQ ≤
      Real.log (Nat.nth Nat.Prime (m + (n - 1)) : ℝ) - Real.log (Nat.nth Nat.Prime m : ℝ)) :
    let lDiff' := qNorm (qAdd lDiffQ
      ((nthPrime260 (m + n) : ℤ) - nthPrime260 (m + (n - 1)), nthPrime260 (m + n)))
    let dLoQ := qNorm (qSub (qDiv lDiff' (lUpZ m, 1)) (1, (nthPrime260 (m + n + 1) : ℤ) - 1))
    let termQ := if 0 ≤ dLoQ.1 then qDiv dLoQ (posScale * (nthPrime260 (m + n) : ℤ) ^ 2, 1)
                 else qDiv dLoQ ((nthPrime260 (m + n) : ℤ) ^ 2 - 1, 1)
    0 < lDiff'.2 ∧ 0 < termQ.2 ∧
    qVal lDiff' ≤
      Real.log (Nat.nth Nat.Prime (m + n) : ℝ) - Real.log (Nat.nth Nat.Prime m : ℝ) ∧
    qVal termQ / W ≤
      (Real.log (Nat.nth Nat.Prime (m + n) : ℝ) / Real.log (Nat.nth Nat.Prime m : ℝ) -
        sievedZetaReal (m + n + 1) x) / ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1) := by
  intro lDiff' dLoQ termQ
  let pm : ℝ := Nat.nth Nat.Prime m; let q : ℝ := Nat.nth Nat.Prime (m + n)
  let q1 : ℝ := Nat.nth Nat.Prime (m + n + 1)
  have hgetD : ∀ k < 260, (nthPrime260 k : ℝ) = (Nat.nth Nat.Prime k : ℝ) := fun k hk ↦ by
    exact_mod_cast nthPrime260_eq hk
  have hpm_gt1 : 1 < pm := one_lt_nth_prime_cast m; have hpm_pos : 0 < pm := by linarith
  have hlog_pm_pos : 0 < Real.log pm := Real.log_pos hpm_gt1
  have hq_gt_pm : pm < q := Nat.cast_lt.mpr (nth_prime_strictMono (by omega : m < m + n))
  have hq_pos : 0 < q := by linarith
  have hq1_gt_q : q < q1 := Nat.cast_lt.mpr (nth_prime_strictMono (Nat.lt_add_one (m + n)))
  have hq1_sub_pos : 0 < q1 - 1 := by linarith
  have hlUp : Real.log pm ≤ (lUpZ m : ℝ) := lUpZ_ge_log hm134
  have hlUp_z : (0 : ℤ) < lUpZ m := by dsimp only [lUpZ]; split_ifs <;> norm_num
  have hlUp_pos : (0 : ℝ) < (lUpZ m : ℝ) := Int.cast_pos.mpr hlUp_z
  have hq_z_pos : (0 : ℤ) < (nthPrime260 (m + n) : ℤ) := by
    rw [nthPrime260_eq (by omega)]; exact_mod_cast nth_prime_pos (m + n)
  have hq_z_ge2 : (2 : ℤ) ≤ (nthPrime260 (m + n) : ℤ) := by
    rw [nthPrime260_eq (by omega)]; exact_mod_cast nth_prime_two_le (m + n)
  have hq_sq_sub_pos : (0 : ℤ) < (nthPrime260 (m + n) : ℤ) ^ 2 - 1 := by nlinarith
  have hq1_sub_z : (0 : ℤ) < (nthPrime260 (m + n + 1) : ℤ) - 1 := by
    rw [nthPrime260_eq (by omega)]; have := nth_prime_two_le (m + n + 1); omega
  have hlD'_pos : 0 < lDiff'.2 := qNorm_pos (mul_pos hlD_pos hq_z_pos)
  have hlDiff'_le : qVal lDiff' ≤
      Real.log (Nat.nth Nat.Prime (m + n) : ℝ) - Real.log (Nat.nth Nat.Prime m : ℝ) := by
    have h1 := (qNorm_val_le (mul_pos hlD_pos hq_z_pos)).trans_eq
      (qAdd_val (a := lDiffQ) (b := ((nthPrime260 (m + n) : ℤ) - nthPrime260 (m + (n - 1)),
        nthPrime260 (m + n))) hlD_pos.ne' hq_z_pos.ne')
    change qVal lDiff' ≤ qVal lDiffQ + _ at h1
    dsimp only [qVal] at h1 ⊢; push_cast at h1
    rw [hgetD (m + n) (by omega), hgetD (m + (n - 1)) (by omega)] at h1
    have hstep_log : ((Nat.nth Nat.Prime (m + n) : ℝ) - Nat.nth Nat.Prime (m + (n - 1))) /
        Nat.nth Nat.Prime (m + n) ≤ Real.log (Nat.nth Nat.Prime (m + n) : ℝ) -
          Real.log (Nat.nth Nat.Prime (m + (n - 1)) : ℝ) := by
      rw [← Real.log_div (nth_prime_cast_pos _).ne' (nth_prime_cast_pos _).ne']
      exact sub_div_le_log_div (nth_prime_cast_pos _)
        (by exact_mod_cast (nth_prime_strictMono.monotone (by omega : m + (n - 1) ≤ m + n)))
    have hlDiff' : (lDiffQ.1 : ℝ) / (lDiffQ.2 : ℝ) ≤
        Real.log (Nat.nth Nat.Prime (m + (n - 1)) : ℝ) -
          Real.log (Nat.nth Nat.Prime m : ℝ) := hlDiff
    linarith
  have hdLo_pos : 0 < dLoQ.2 := qNorm_pos (mul_pos (mul_pos hlD'_pos hlUp_z) hq1_sub_z)
  have hdLo_le : qVal dLoQ ≤ (Real.log q / Real.log pm - 1) - 1 / (q1 - 1) := by
    have h1 := (qNorm_val_le (mul_pos (mul_pos hlD'_pos hlUp_z) hq1_sub_z)).trans_eq
      (by rw [qSub_val (a := qDiv lDiff' (lUpZ m, 1))
          (b := (1, (nthPrime260 (m + n + 1) : ℤ) - 1))
          (mul_pos hlD'_pos hlUp_z).ne' hq1_sub_z.ne',
        qDiv_val hlD'_pos.ne' hlUp_z.ne' one_ne_zero])
    dsimp only [qVal] at h1 ⊢
    simp only [Int.cast_one, Int.cast_sub, Int.cast_natCast, div_one] at h1
    rw [hgetD (m + n + 1) (by omega)] at h1
    have hdiv1 := div_le_div_of_nonneg_right hlDiff'_le hlUp_pos.le
    have hdiv2 := div_le_div_of_nonneg_left
      (sub_nonneg.mpr (Real.log_le_log hpm_pos hq_gt_pm.le)) hlog_pm_pos hlUp
    have heq : (Real.log q - Real.log pm) / Real.log pm = Real.log q / Real.log pm - 1 := by
      rw [sub_div, div_self hlog_pm_pos.ne']
    dsimp only [qVal] at hdiv1; dsimp only [q, q1, pm] at hdiv2 heq ⊢; linarith
  have hterm_pos : 0 < termQ.2 := by
    dsimp only [termQ]; split_ifs
    · exact mul_pos hdLo_pos (mul_pos hposScale (sq_pos_of_pos hq_z_pos))
    · exact mul_pos hdLo_pos hq_sq_sub_pos
  have hsieve_q : sievedZetaReal (m + n + 1) x - 1 ≤ (1 / (q1 - 1)) / q ^ (x - 2) := by
    have hden_le := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hq_pos.le hq1_gt_q.le (by linarith : 0 ≤ x - 2)) hq1_sub_pos.le
    exact (sievedZetaReal_sub_one_le (m + n + 1) hx).trans
      ((one_div_le_one_div_of_le (mul_pos (Real.rpow_pos_of_pos hq_pos (x - 2))
        hq1_sub_pos) hden_le).trans_eq (by rw [div_div, mul_comm]))
  have hqx_pos : 0 < q ^ x - 1 := nth_prime_rpow_sub_one_pos (m + n) (by linarith)
  have hqxm2_ge1 : 1 ≤ q ^ (x - 2) := Real.one_le_rpow (by linarith) (by linarith)
  have hterm_le : qVal termQ / W ≤ (Real.log q / Real.log pm - sievedZetaReal (m + n + 1) x) /
      (q ^ x - 1) := by
    dsimp only [termQ]; by_cases hdLo_nn : 0 ≤ dLoQ.1
    · simp only [hdLo_nn, ↓reduceIte]
      rw [qDiv_val hdLo_pos.ne' (mul_pos hposScale (sq_pos_of_pos hq_z_pos)).ne' one_ne_zero]
      dsimp only [qVal]; push_cast; rw [div_one, hgetD (m + n) (by omega), div_div]
      have hdLo_r : 0 ≤ qVal dLoQ :=
        div_nonneg (Int.cast_nonneg hdLo_nn) (Int.cast_nonneg hdLo_pos.le)
      have hinv_le :=
        div_le_self (a := 1 / (q1 - 1)) (one_div_nonneg.mpr hq1_sub_pos.le) hqxm2_ge1
      have hnum_ge : qVal dLoQ ≤ Real.log q / Real.log pm - sievedZetaReal (m + n + 1) x := by
        linarith [hdLo_le, hsieve_q, hinv_le]
      have hden_le : q ^ x - 1 ≤ (posScale : ℝ) * q ^ 2 * W := by
        have hq_eq : q ^ x = q ^ 2 * q ^ (x - 2) := by rw [← rpow_sub_two_mul_sq hq_pos x]; ring
        have h1 := mul_le_mul_of_nonneg_left hq_lt_r (sq_nonneg q)
        dsimp only [q] at hq_eq ⊢
        linarith [show q ^ 2 * ((posScale : ℝ) * W) = (posScale : ℝ) * q ^ 2 * W by ring]
      exact div_le_div₀ (hdLo_r.trans hnum_ge) hnum_ge hqx_pos hden_le
    · simp only [hdLo_nn, ↓reduceIte]
      rw [qDiv_val hdLo_pos.ne' hq_sq_sub_pos.ne' one_ne_zero]
      dsimp only [qVal]; push_cast; rw [div_one, hgetD (m + n) (by omega)]
      have hdLo_lt : qVal dLoQ < 0 :=
        div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr (not_le.mp hdLo_nn)) (Int.cast_pos.mpr hdLo_pos)
      have hc_pos : 0 < Real.log q / Real.log pm - 1 := by
        rw [sub_pos, lt_div_iff₀ hlog_pm_pos]; linarith [Real.log_lt_log hpm_pos hq_gt_pm]
      have hnum_ge : qVal dLoQ / q ^ (x - 2) ≤
          Real.log q / Real.log pm - sievedZetaReal (m + n + 1) x := by
        have h1 : ((Real.log q / Real.log pm - 1) - 1 / (q1 - 1)) / q ^ (x - 2) ≤
            (Real.log q / Real.log pm - 1) - (1 / (q1 - 1)) / q ^ (x - 2) := by
          rw [sub_div]; exact sub_le_sub_right (div_le_self hc_pos.le hqxm2_ge1) _
        have h2 := div_le_div_of_nonneg_right hdLo_le (Real.rpow_nonneg hq_pos.le (x - 2))
        linarith [h1, h2, hsieve_q]
      have hpm1_le_q : (Nat.nth Nat.Prime (m + 1) : ℝ) ≤ q :=
        Nat.cast_le.mpr (nth_prime_strictMono.monotone (by omega : m + 1 ≤ m + n))
      exact (neg_quot_bound_of_sq_ge hdLo_lt hW_pos (by linarith) hx (hW_le_q2 hpm1_le_q)).trans
        (div_le_div_of_nonneg_right hnum_ge hqx_pos.le)
  exact ⟨hlD'_pos, hterm_pos, hlDiff'_le, hterm_le⟩

private lemma qCheckOne_of_two_le_134 {m : ℕ} (hm2 : 2 ≤ m) (hm134 : m ≤ 134) :
    qCheckOne m = true := by
  by_cases h0 : m < 30
  · exact List.all_eq_true.mp qCheckChunk0 m
      (List.mem_map.mpr ⟨m - 2, List.mem_range.mpr (by omega), by omega⟩)
  · by_cases h1 : m < 58
    · exact List.all_eq_true.mp qCheckChunk1 m
        (List.mem_map.mpr ⟨m - 30, List.mem_range.mpr (by omega), by omega⟩)
    · by_cases h2 : m < 86
      · exact List.all_eq_true.mp qCheckChunk2 m
          (List.mem_map.mpr ⟨m - 58, List.mem_range.mpr (by omega), by omega⟩)
      · by_cases h3 : m < 114
        · exact List.all_eq_true.mp qCheckChunk3 m
            (List.mem_map.mpr ⟨m - 86, List.mem_range.mpr (by omega), by omega⟩)
        · exact List.all_eq_true.mp qCheckChunk4 m
            (List.mem_map.mpr ⟨m - 114, List.mem_range.mpr (by omega), by omega⟩)

public section

/-- Positivity of the logarithmic-derivative comparison series for $2 \le m \le 134$ and
$x \ge 2$, certified by rational partial sums over the first 260 primes. -/
theorem sum_diff_pos_of_two_le_134 {m : ℕ} (hm2 : 2 ≤ m) (hm134 : m ≤ 134) {x : ℝ}
    (hx : 2 ≤ x) :
    0 < ∑' n : ℕ,
      ((Real.log (Nat.nth Nat.Prime (m + n) : ℝ) / Real.log (Nat.nth Nat.Prime m : ℝ) -
        sievedZetaReal (m + n + 1) x) / ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1)) := by
  have hx1 : (1 : ℝ) < x := by linarith
  let pm : ℝ := Nat.nth Nat.Prime m; let pm1 : ℝ := Nat.nth Nat.Prime (m + 1)
  have hpm_gt1 : 1 < pm := one_lt_nth_prime_cast m; have hpm_pos : 0 < pm := by linarith
  have hlog_pm_pos : 0 < Real.log pm := Real.log_pos hpm_gt1
  have hpm1_gt2 : 2 < pm1 := by
    have := nth_prime_ge_add_two (m + 1); exact Nat.ofNat_lt_cast.mpr (by omega)
  have hgetD : ∀ k < 260, (nthPrime260 k : ℝ) = (Nat.nth Nat.Prime k : ℝ) := fun k hk ↦ by
    exact_mod_cast nthPrime260_eq hk
  let f : ℕ → ℝ := fun n ↦
    (Real.log (Nat.nth Nat.Prime (m + n) : ℝ) / Real.log pm - sievedZetaReal (m + n + 1) x) /
      ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1)
  have hnonneg_of_thresh : ∀ n : ℕ,
      (if m ≤ 3 then (250 : ℝ) else max (50 : ℝ) (2 * (Nat.nth Nat.Prime m : ℝ))) ≤
        (Nat.nth Nat.Prime (m + n) : ℝ) → 0 ≤ f n := fun n hth ↦ by
    split_ifs at hth with hm3
    · have hpm_le15 : (Nat.nth Nat.Prime m : ℝ) ≤ 15 := by
        have := nth_prime_strictMono.monotone hm3
        have hp3 : Nat.nth Nat.Prime 3 = 7 := by rw [← nthPrime260_eq (by omega)]; decide
        exact_mod_cast (by omega : Nat.nth Nat.Prime m ≤ 15)
      exact log_ratio_sub_sieved_nonneg_of_sq_le hx (by nlinarith)
    · exact log_ratio_sub_sieved_nonneg_of_two_mul_le hm2 hm134 hx hth
  have htail_nonneg : ∀ n ≥ 120, 0 ≤ f n := fun n hn ↦ by
    refine hnonneg_of_thresh n ?_
    have h120 := thresh_le_add_120 hm134
    rw [nthPrime260_eq (by omega), nthPrime260_eq (by omega)] at h120
    have hcast : ((if m ≤ 3 then 250 else max 50 (2 * Nat.nth Nat.Prime m) : ℕ) : ℝ) ≤
        (Nat.nth Nat.Prime (m + n) : ℝ) :=
      Nat.cast_le.mpr (le_trans h120 (nth_prime_strictMono.monotone (by omega : m + 120 ≤ m + n)))
    split_ifs at hcast ⊢ <;> push_cast at hcast ⊢ <;> exact hcast
  let initQ : QPair := (-1, ((nthPrime260 (m + 1) : ℤ) - 1) * ((nthPrime260 m : ℤ) ^ 2 - 1))
  have hinit_den : 0 < initQ.2 := by
    dsimp only [initQ]
    have h1 : 2 ≤ nthPrime260 m := by rw [nthPrime260_eq (by omega)]; exact nth_prime_two_le m
    have h2 : 2 ≤ nthPrime260 (m + 1) := by
      rw [nthPrime260_eq (by omega)]; exact nth_prime_two_le (m + 1)
    exact mul_pos (by omega) (by nlinarith)
  have hrun : ∀ (posScale : ℤ) (W : ℝ),
      (posScale = 2 ∧ W = 1 ∧ m ≤ 3 ∧ x ≤ 21 / 10) ∨
      (posScale = 1 ∧ W = (pm * pm1) ^ (x - 2)) →
      0 < ∑' n : ℕ, f n := by
    intro posScale W hcase
    have hps_pos : (0 : ℤ) < posScale := by rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hW_pos : 0 < W := by
      rcases hcase with ⟨_, rfl, _⟩ | ⟨_, rfl⟩
      · exact zero_lt_one
      · exact Real.rpow_pos_of_pos (mul_pos hpm_pos (by linarith)) _
    have hf0_ge : qVal initQ / W ≤ f 0 := by
      dsimp only [f, initQ, qVal]; push_cast; simp only [Nat.add_zero]
      rw [div_self hlog_pm_pos.ne', hgetD m (by omega), hgetD (m + 1) (by omega),
        ← neg_sub (sievedZetaReal (m + 1) x) 1, neg_div]
      have hs1 : sievedZetaReal (m + 1) x - 1 ≤ (1 / (pm1 - 1)) / pm1 ^ (x - 2) := by
        rw [div_div, mul_comm]; exact sievedZetaReal_sub_one_le (m + 1) hx
      have hden_pos : 0 < pm ^ (x - 2) * (pm ^ 2 - 1) :=
        mul_pos (Real.rpow_pos_of_pos hpm_pos (x - 2)) (by nlinarith)
      have hpmx_gt1 : 1 < pm ^ x := Real.one_lt_rpow hpm_gt1 (by linarith)
      have hnum_nn : (0 : ℝ) ≤ (1 / (pm1 - 1)) / pm1 ^ (x - 2) :=
        div_nonneg (one_div_nonneg.mpr (by linarith)) (Real.rpow_nonneg (by linarith) _)
      have hratio : (sievedZetaReal (m + 1) x - 1) / (pm ^ x - 1) ≤
          ((1 / (pm1 - 1)) / pm1 ^ (x - 2)) / (pm ^ (x - 2) * (pm ^ 2 - 1)) :=
        (div_le_div_of_nonneg_right hs1 (by linarith)).trans
          (div_le_div_of_nonneg_left hnum_nn hden_pos
            (rpow_sub_one_ge_mul_sq_sub_one hpm_gt1.le hx))
      have hW_eq : ((1 / (pm1 - 1)) / pm1 ^ (x - 2)) / (pm ^ (x - 2) * (pm ^ 2 - 1)) ≤
          (1 / ((pm1 - 1) * (pm ^ 2 - 1))) / W := by
        have heq1 : ((1 / (pm1 - 1)) / pm1 ^ (x - 2)) / (pm ^ (x - 2) * (pm ^ 2 - 1)) =
            (1 / ((pm1 - 1) * (pm ^ 2 - 1))) / (pm * pm1) ^ (x - 2) := by
          rw [Real.mul_rpow hpm_pos.le (by linarith)]
          field_simp [(Real.rpow_pos_of_pos hpm_pos (x - 2)).ne',
            (Real.rpow_pos_of_pos (by linarith : 0 < pm1) (x - 2)).ne',
            (by linarith : pm1 - 1 ≠ 0), (by nlinarith : pm ^ 2 - 1 ≠ 0)]
        rw [heq1]
        have hW_le : W ≤ (pm * pm1) ^ (x - 2) := by
          rcases hcase with ⟨_, rfl, _⟩ | ⟨_, rfl⟩
          · exact Real.one_le_rpow (by nlinarith) (by linarith)
          · exact le_rfl
        have hpos_num : (0 : ℝ) ≤ 1 / ((pm1 - 1) * (pm ^ 2 - 1)) :=
          one_div_nonneg.mpr (mul_nonneg (by linarith) (by nlinarith))
        exact div_le_div_of_nonneg_left hpos_num hW_pos hW_le
      dsimp only [pm, pm1] at hratio hW_eq
      rw [neg_div, neg_div]; exact neg_le_neg (hratio.trans hW_eq)
    set threshZ : ℤ :=
      if posScale = 2 then (if m ≤ 3 then 250 else max 50 (2 * (nthPrime260 m : ℤ)))
      else (if m = 2 then 36 else if m = 3 then 78 else max 50 (2 * (nthPrime260 m : ℤ)))
    have hth_ge_tail : ∀ r : ℕ, (threshZ : ℝ) ≤ (Nat.nth Nat.Prime (m + r) : ℝ) → 0 ≤ f r := by
      intro r hq; dsimp only [threshZ] at hq
      rcases hcase with ⟨hps2, _, hm3, _⟩ | ⟨hps1, _⟩
      · simp only [hps2, hm3, ↓reduceIte] at hq; push_cast at hq
        exact hnonneg_of_thresh r (by simp only [hm3, ↓reduceIte]; exact hq)
      · have hne2 : posScale ≠ 2 := by omega
        simp only [hne2, ↓reduceIte] at hq
        rcases eq_or_ne m 2 with rfl | hm_ne2
        · simp only [↓reduceIte] at hq
          have hp2 : (Nat.nth Nat.Prime 2 : ℝ) = 5 := by
            exact_mod_cast (by rw [← nthPrime260_eq (by omega)]; decide : Nat.nth Nat.Prime 2 = 5)
          push_cast at hq
          exact log_ratio_sub_sieved_nonneg_of_sq_le hx (by rw [hp2]; linarith)
        · simp only [hm_ne2, ↓reduceIte] at hq
          rcases eq_or_ne m 3 with rfl | hm_ne3
          · simp only [↓reduceIte] at hq
            have hp3 : (Nat.nth Nat.Prime 3 : ℝ) = 7 := by
              exact_mod_cast (by rw [← nthPrime260_eq (by omega)]; decide : Nat.nth Nat.Prime 3 = 7)
            push_cast at hq
            exact log_ratio_sub_sieved_nonneg_of_sq_le hx (by rw [hp3]; linarith)
          · simp only [hm_ne3, ↓reduceIte] at hq; push_cast at hq; rw [hgetD m (by omega)] at hq
            exact log_ratio_sub_sieved_nonneg_of_two_mul_le hm2 hm134 hx hq
    have hW_le_q2 : ∀ {q : ℝ}, (Nat.nth Nat.Prime (m + 1) : ℝ) ≤ q → W ≤ (q ^ 2) ^ (x - 2) := by
      intro q hq
      rcases hcase with ⟨_, rfl, _⟩ | ⟨_, rfl⟩
      · exact Real.one_le_rpow (by nlinarith) (by linarith)
      · refine Real.rpow_le_rpow (mul_nonneg hpm_pos.le (by linarith)) ?_ (by linarith)
        have : pm ≤ pm1 := Nat.cast_le.mpr (nth_prime_strictMono (Nat.lt_add_one m)).le
        nlinarith
    have hloop_bound : ∀ (k : ℕ) (lDiffQ accQ : QPair),
        k ≤ 119 → 0 < lDiffQ.2 → 0 < accQ.2 →
        qVal lDiffQ ≤ Real.log (Nat.nth Nat.Prime (m + (120 - k - 1)) : ℝ) - Real.log pm →
        qVal accQ / W ≤ ∑ r ∈ Finset.range (120 - k), f r →
        qVal (qLoop posScale k threshZ (lUpZ m) (nthPrime260 (m + (120 - k - 1)) : ℤ) lDiffQ accQ
          (primeList260.drop (m + (120 - k)))) / W ≤ ∑ r ∈ Finset.range 120, f r := by
      intro k; induction k with
      | zero => intro _ _ _ _ _ _ hacc; simp only [Nat.sub_zero, qLoop] at hacc ⊢; exact hacc
      | succ k ihk =>
        intro lDiffQ accQ hk119 hlD_pos hacc_pos hlDiff hacc
        set n := 120 - (k + 1)
        have hdrop : primeList260.drop (m + n) =
            nthPrime260 (m + n) :: nthPrime260 (m + n + 1) :: primeList260.drop (m + n + 2) := by
          rw [List.drop_eq_getElem_cons (by rw [primeList260_len]; omega)]
          simp [nthPrime260, primeList260_len, (by omega : m + n < 260),
            (by omega : m + n + 1 < 260)]
        rw [hdrop]; dsimp only [qLoop]
        by_cases hq_lt : (nthPrime260 (m + n) : ℤ) < threshZ
        · simp only [hq_lt, ↓reduceIte]
          have hq_nat_lt : (nthPrime260 (m + n) : ℤ) < threshZ := hq_lt
          have hq_r_lt : (Nat.nth Nat.Prime (m + n) : ℝ) < (threshZ : ℝ) := by
            have h := Int.cast_lt (R := ℝ).mpr hq_lt; push_cast at h
            rwa [hgetD (m + n) (by omega)] at h
          have hq_lt_r : (Nat.nth Nat.Prime (m + n) : ℝ) ^ (x - 2) ≤ (posScale : ℝ) * W := by
            rcases hcase with ⟨hps2, hW1, hm3, hx21⟩ | ⟨hps1, hW2⟩
            · dsimp only [threshZ] at hq_r_lt; simp only [hps2, hm3, ↓reduceIte] at hq_r_lt
              push_cast at hq_r_lt; rw [hps2, hW1]; push_cast; rw [mul_one]
              calc (Nat.nth Nat.Prime (m + n) : ℝ) ^ (x - 2)
                _ ≤ (250 : ℝ) ^ (x - 2) :=
                    Real.rpow_le_rpow (nth_prime_cast_pos _).le hq_r_lt.le (by linarith)
                _ ≤ (250 : ℝ) ^ (1 / 10 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) :=
                    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
                _ = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            · have hne2 : posScale ≠ 2 := by omega
              dsimp only [threshZ] at hq_r_lt hq_nat_lt
              simp only [hne2, ↓reduceIte] at hq_r_lt hq_nat_lt
              rw [hps1, hW2]; push_cast; rw [one_mul]
              refine Real.rpow_le_rpow (nth_prime_cast_pos _).le ?_ (by linarith)
              rcases eq_or_ne m 2 with rfl | hm_ne2
              · simp only [↓reduceIte] at hq_nat_lt
                rw [nthPrime260_eq (by omega)] at hq_nat_lt
                have hp2 : pm = 5 := by
                  dsimp only [pm]; exact_mod_cast
                    (by rw [← nthPrime260_eq (by omega)]; decide : Nat.nth Nat.Prime 2 = 5)
                have hp3 : pm1 = 7 := by
                  dsimp only [pm1]; exact_mod_cast
                    (by rw [← nthPrime260_eq (by omega)]; decide : Nat.nth Nat.Prime 3 = 7)
                rw [hp2, hp3]; exact_mod_cast (by omega : Nat.nth Nat.Prime (2 + n) ≤ 5 * 7)
              · simp only [hm_ne2, ↓reduceIte] at hq_r_lt hq_nat_lt
                rcases eq_or_ne m 3 with rfl | hm_ne3
                · simp only [↓reduceIte] at hq_nat_lt
                  rw [nthPrime260_eq (by omega)] at hq_nat_lt
                  have hp3 : pm = 7 := by
                    dsimp only [pm]; exact_mod_cast
                      (by rw [← nthPrime260_eq (by omega)]; decide : Nat.nth Nat.Prime 3 = 7)
                  have hp4 : pm1 = 11 := by
                    dsimp only [pm1]; exact_mod_cast
                      (by rw [← nthPrime260_eq (by omega)]; decide : Nat.nth Nat.Prime 4 = 11)
                  rw [hp3, hp4]; exact_mod_cast (by omega : Nat.nth Nat.Prime (3 + n) ≤ 7 * 11)
                · simp only [hm_ne3, ↓reduceIte] at hq_r_lt; push_cast at hq_r_lt
                  rw [hgetD m (by omega)] at hq_r_lt
                  have h11m : (11 : ℝ) ≤ pm := by
                    have := nth_prime_strictMono.monotone (by omega : 4 ≤ m)
                    have hp4 : Nat.nth Nat.Prime 4 = 11 := by
                      rw [← nthPrime260_eq (by omega)]; decide
                    dsimp only [pm]; exact_mod_cast (by omega : 11 ≤ Nat.nth Nat.Prime m)
                  have h13m1 : (13 : ℝ) ≤ pm1 := by
                    have := nth_prime_strictMono.monotone (by omega : 5 ≤ m + 1)
                    have hp5 : Nat.nth Nat.Prime 5 = 13 := by
                      rw [← nthPrime260_eq (by omega)]; decide
                    dsimp only [pm1]; exact_mod_cast (by omega : 13 ≤ Nat.nth Nat.Prime (m + 1))
                  rcases lt_max_iff.mp hq_r_lt with hlt50 | hlt2m <;> nlinarith
          have hidx_prev : m + (120 - (k + 1) - 1) = m + (n - 1) := by omega
          obtain ⟨hlD'_pos, hterm_pos, hlDiff'_le, hterm_le⟩ :=
            qLoop_step_bound (by omega) hm134 (by omega) (by omega) hx hps_pos hW_pos hW_le_q2
              hq_lt_r hlD_pos (hidx_prev ▸ hlDiff)
          have hlen1 : m + n + 1 < primeList260.length := by rw [primeList260_len]; omega
          have hdrop' : nthPrime260 (m + n + 1) :: primeList260.drop (m + n + 2) =
              primeList260.drop (m + (120 - k)) := by
            have hidx : m + (120 - k) = m + n + 1 := by omega
            rw [hidx, List.drop_eq_getElem_cons hlen1]
            simp [nthPrime260, primeList260_len, (by omega : m + n + 1 < 260)]
          have hidx2 : m + (120 - k - 1) = m + n := by omega
          have hnk : 120 - k = n + 1 := by omega
          rw [hdrop']
          refine ihk _ _ (by omega) hlD'_pos (qNorm_pos (mul_pos hacc_pos hterm_pos))
            (hidx2 ▸ hlDiff'_le) ?_
          rw [hnk, Finset.sum_range_succ]
          have h1 := div_le_div_of_nonneg_right
            ((qNorm_val_le (mul_pos hacc_pos hterm_pos)).trans_eq
              (qAdd_val hacc_pos.ne' hterm_pos.ne')) hW_pos.le
          rw [add_div] at h1; linarith
        · simp only [hq_lt, ↓reduceIte]
          have hq_ge_th : (threshZ : ℝ) ≤ (Nat.nth Nat.Prime (m + n) : ℝ) := by
            have h := Int.cast_le (R := ℝ).mpr (not_lt.mp hq_lt)
            push_cast at h; rwa [hgetD (m + n) (by omega)] at h
          refine hacc.trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega : n ≤ 120)) fun r _ hr_not ↦ ?_)
          have hr_ge : n ≤ r := by simp only [Finset.mem_range, not_lt] at hr_not; exact hr_not
          have hmono : (Nat.nth Nat.Prime (m + n) : ℝ) ≤ (Nat.nth Nat.Prime (m + r) : ℝ) :=
            Nat.cast_le.mpr (nth_prime_strictMono.monotone (by omega : m + n ≤ m + r))
          exact hth_ge_tail r (hq_ge_th.trans hmono)
    have hrat_pos : 0 < qVal (qCheckSumFast posScale m) := by
      have hall := decide_eq_true_eq.mp (qCheckOne_of_two_le_134 hm2 hm134)
      rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact div_pos (Int.cast_pos.mpr hall.1) (Int.cast_pos.mpr hall.2.1)
      · exact div_pos (Int.cast_pos.mpr hall.2.2.1) (Int.cast_pos.mpr hall.2.2.2)
    have hsum_f : Summable f :=
      (((summable_log_nthPrime_div_rpow_sub_one m hx1).div_const (Real.log pm)).sub
        (hasSum_sievedZetaReal_sub_one m hx1).summable).congr fun _ ↦ by ring
    have hdrop_m : primeList260.drop m =
        nthPrime260 m :: nthPrime260 (m + 1) :: primeList260.drop (m + 2) := by
      rw [List.drop_eq_getElem_cons (by rw [primeList260_len]; omega)]
      simp [nthPrime260, primeList260_len, (by omega : m < 260), (by omega : m + 1 < 260)]
    have hdrop_m1 : nthPrime260 (m + 1) :: primeList260.drop (m + 2) =
        primeList260.drop (m + (120 - 119)) := by
      rw [show m + (120 - 119) = m + 1 by omega,
        List.drop_eq_getElem_cons (by rw [primeList260_len]; omega)]
      simp [nthPrime260, primeList260_len, (by omega : m + 1 < 260)]
    have hpart_le : qVal (qCheckSumFast posScale m) / W ≤ ∑ r ∈ Finset.range 120, f r := by
      dsimp only [qCheckSumFast]; rw [hdrop_m]; dsimp only
      rw [hdrop_m1]
      refine hloop_bound 119 (0, 1) initQ le_rfl zero_lt_one hinit_den ?_ ?_
      · simp only [qVal, Int.cast_zero, Int.cast_one, zero_div]
        exact sub_nonneg.mpr le_rfl
      · rw [Finset.sum_range_one]; exact hf0_ge
    exact lt_of_lt_of_le (div_pos hrat_pos hW_pos)
      (hpart_le.trans (hsum_f.sum_le_tsum (Finset.range 120) fun n hn ↦
        htail_nonneg n (not_lt.mp (Finset.mem_range.not.mp hn))))
  by_cases hm3 : m ≤ 3
  · by_cases hx21 : x ≤ 21 / 10
    · exact hrun 2 1 (Or.inl ⟨rfl, rfl, hm3, hx21⟩)
    · exact hrun 1 ((pm * pm1) ^ (x - 2)) (Or.inr ⟨rfl, rfl⟩)
  · exact hrun 1 ((pm * pm1) ^ (x - 2)) (Or.inr ⟨rfl, rfl⟩)

end

end Papers.arxiv_2303_14532
