module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupali S. Jain, B. Surendranath Reddy,
   Wajid M. Shaikh, "Construction of Linear Codes from the Unit Graph $G(\mathbb{Z}_{n})$",
   arXiv:2307.05169, https://arxiv.org/abs/2307.05169. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05169.Section2

/-!
# Linear Codes from the Unit Graph $G(\mathbb{Z}_{p_1^{n_1} p_2^{n_2}})$

This module establishes bipartiteness, connectivity, diameter bounds, girth, edge counts, minimum
degrees, edge connectivities, primal incidence-code parameters, and dual code parameters for
`unitGraph (ZMod n)` when `n = p₁ ^ n₁ * p₂ ^ n₂` has two distinct prime factors.

## Main declarations

* `unitGraph_zmod_isBipartite_of_not_isUnit_two`: bipartiteness of `unitGraph (ZMod n)` whenever
  `¬ IsUnit (2 : ZMod n)`.
* `unitGraph_twoOddPrimes_connected_diam`, `unitGraph_twoOddPrimes_girth`,
  `unitGraph_twoOddPrimes_card_edgeConnectivity`: connectivity, `diam ≤ 2`, `girth = 3`, edge
  count, minimum degree, and edge connectivity for two distinct odd prime powers.
* `unitGraph_twoPowOddPrime_connected_diam`, `unitGraph_twoPowOddPrime_girth_ne_six`,
  `unitGraph_twoPowOddPrime_girth_eq_six`, `unitGraph_twoPowOddPrime_card_edgeConnectivity`:
  connectivity, `diam ≤ 3`, girth `4` (when `n ≠ 6`) or `6` (when `n = 6`), edge count, minimum
  degree, and edge connectivity for `2 ^ m * p₁ ^ n₁`.
* `incidenceCode_twoPrimes_binary`, `incidenceCode_twoPrimes_qary`: binary and `q`-ary linear
  incidence code parameters for `n = p₁ ^ n₁ * p₂ ^ n₂`.
* `dual_incidenceCode_twoOddPrimes_parameters`, `dual_incidenceCode_twoPowOddPrime_parameters`:
  dual incidence code parameters with minimum distance `3` (odd case) and `4` (even case with
  `n ≠ 6`).

## Source correspondence

`Construction_code_unit_graphs_2.tex` (`arXiv:2307.05169`),
Section 4:
* `\label{thm31}`: `unitGraph_zmod_isBipartite_of_not_isUnit_two`.
* `\label{thm32}`, `\label{thm33}`: `unitGraph_twoOddPrimes_connected_diam`,
  `unitGraph_twoOddPrimes_girth`, `unitGraph_twoOddPrimes_card_edgeConnectivity`.
* `\label{thm34}`, `\label{thm35}`: `unitGraph_twoPowOddPrime_connected_diam`,
  `unitGraph_twoPowOddPrime_girth_ne_six`, `unitGraph_twoPowOddPrime_girth_eq_six`,
  `unitGraph_twoPowOddPrime_card_edgeConnectivity`.
* Unlabelled primal and dual theorems: `incidenceCode_twoPrimes_binary`,
  `incidenceCode_twoPrimes_qary`, `dual_incidenceCode_twoOddPrimes_parameters`,
  `dual_incidenceCode_twoPowOddPrime_parameters`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_05169

open SimpleGraph TauCeti

/-! ### 1. Bipartiteness Criterion and Two-Odd-Primes Unit Graphs -/

private lemma twoOddPrimes_odd {p₁ p₂ n₁ n₂ : ℕ} (hp₁_odd : Odd p₁) (hp₂_odd : Odd p₂) :
    Odd (p₁ ^ n₁ * p₂ ^ n₂) :=
  (hp₁_odd.pow).mul (hp₂_odd.pow)

private lemma three_lt_twoOddPrimes {p₁ p₂ n₁ n₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁_odd : Odd p₁) (hp₂_odd : Odd p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    3 < p₁ ^ n₁ * p₂ ^ n₂ := by
  have hp₁_ne2 : p₁ ≠ 2 := fun h ↦ (Nat.not_even_iff_odd.mpr hp₁_odd) (h ▸ ⟨1, rfl⟩)
  have hp₂_ne2 : p₂ ≠ 2 := fun h ↦ (Nat.not_even_iff_odd.mpr hp₂_odd) (h ▸ ⟨1, rfl⟩)
  have hp₁_ge3 : 3 ≤ p₁ := by have := hp₁.two_le; omega
  have hp₂_ge3 : 3 ≤ p₂ := by have := hp₂.two_le; omega
  have hpow₁ : 3 ≤ p₁ ^ n₁ := hp₁_ge3.trans (Nat.le_self_pow (by omega) p₁)
  have hpow₂ : 3 ≤ p₂ ^ n₂ := hp₂_ge3.trans (Nat.le_self_pow (by omega) p₂)
  have hmul : 9 ≤ p₁ ^ n₁ * p₂ ^ n₂ := Nat.mul_le_mul hpow₁ hpow₂
  omega

private lemma two_le_totient_of_two_lt {n : ℕ} (hn : 2 < n) : 2 ≤ n.totient := by
  have hpos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  obtain ⟨k, hk⟩ := Nat.totient_even hn
  omega

/-- The unit graph of `ZMod n` is bipartite whenever `2` is not a unit in `ZMod n`. -/
theorem unitGraph_zmod_isBipartite_of_not_isUnit_two {n : ℕ}
    (h2 : ¬ IsUnit (2 : ZMod n)) : (unitGraph (ZMod n)).IsBipartite := by
  have hnot_odd : ¬ Odd n := mt (isUnit_two_zmod_iff_odd n).mpr h2
  exact isBipartite_unitGraph_zmod_of_even (Nat.not_odd_iff_even.mp hnot_odd)

/-- For odd primes `p₁`, `p₂` and exponents `n₁, n₂ : ℕ`, the unit graph
`unitGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))` is connected with diameter at most `2`. -/
theorem unitGraph_twoOddPrimes_connected_diam {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁_odd : Odd p₁) (hp₂_odd : Odd p₂) :
    (unitGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))).Connected ∧
      (unitGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))).diam ≤ 2 := by
  let n := p₁ ^ n₁ * p₂ ^ n₂
  have : NeZero n := ⟨mul_ne_zero (pow_ne_zero n₁ hp₁.ne_zero) (pow_ne_zero n₂ hp₂.ne_zero)⟩
  have hodd : Odd n := twoOddPrimes_odd hp₁_odd hp₂_odd
  exact ⟨connected_unitGraph_zmod_of_odd hodd, diam_unitGraph_zmod_le_two_of_odd hodd⟩

/-- For distinct odd primes `p₁`, `p₂` and exponents `n₁, n₂ ≥ 1`, the unit graph
`unitGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))` has girth `3`. -/
theorem unitGraph_twoOddPrimes_girth {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁_odd : Odd p₁) (hp₂_odd : Odd p₂)
    (hneq : p₁ ≠ p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    (unitGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))).girth = 3 := by
  let n := p₁ ^ n₁ * p₂ ^ n₂
  have : NeZero n := ⟨mul_ne_zero (pow_ne_zero n₁ hp₁.ne_zero) (pow_ne_zero n₂ hp₂.ne_zero)⟩
  have hp₁_ne2 : p₁ ≠ 2 := fun h ↦ (Nat.not_even_iff_odd.mpr hp₁_odd) (h ▸ ⟨1, rfl⟩)
  have hp₂_ne2 : p₂ ≠ 2 := fun h ↦ (Nat.not_even_iff_odd.mpr hp₂_odd) (h ▸ ⟨1, rfl⟩)
  have hlt1 : p₁ < n := by
    have h2 : 2 ≤ p₂ ^ n₂ := hp₂.two_le.trans (Nat.le_self_pow (by omega) p₂)
    have hp1n : p₁ ≤ p₁ ^ n₁ := Nat.le_self_pow (by omega) p₁
    calc p₁ < p₁ * 2 := by have := hp₁.pos; omega
      _ ≤ p₁ ^ n₁ * p₂ ^ n₂ := Nat.mul_le_mul hp1n h2
  have hlt2 : p₂ < n := by
    have h1 : 2 ≤ p₁ ^ n₁ := hp₁.two_le.trans (Nat.le_self_pow (by omega) p₁)
    have hp2n : p₂ ≤ p₂ ^ n₂ := Nat.le_self_pow (by omega) p₂
    calc p₂ < 2 * p₂ := by have := hp₂.pos; omega
      _ ≤ p₁ ^ n₁ * p₂ ^ n₂ := Nat.mul_le_mul h1 hp2n
  have h12 : (p₁ : ZMod n) ≠ (p₂ : ZMod n) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    exact hneq hv
  have h1_zero : (p₁ : ZMod n) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_zero] at hv
    exact hp₁.ne_zero hv
  have h2_zero : (p₂ : ZMod n) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt2, ZMod.val_zero] at hv
    exact hp₂.ne_zero hv
  have hcop_sum : (p₁ + p₂).Coprime n := by
    refine Nat.Coprime.mul_right ?_ ?_
    · refine Nat.Coprime.pow_right n₁ ?_
      rw [Nat.coprime_comm, hp₁.coprime_iff_not_dvd, Nat.dvd_add_right dvd_rfl]
      exact fun hdvd ↦ hneq ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hdvd)
    · refine Nat.Coprime.pow_right n₂ ?_
      rw [Nat.coprime_comm, hp₂.coprime_iff_not_dvd, Nat.dvd_add_left dvd_rfl]
      exact fun hdvd ↦ hneq ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp hdvd).symm
  have hcop_21 : (2 * p₁ + p₂).Coprime n := by
    refine Nat.Coprime.mul_right ?_ ?_
    · refine Nat.Coprime.pow_right n₁ ?_
      rw [Nat.coprime_comm, hp₁.coprime_iff_not_dvd, Nat.dvd_add_right (dvd_mul_left p₁ 2)]
      exact fun hdvd ↦ hneq ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hdvd)
    · refine Nat.Coprime.pow_right n₂ ?_
      rw [Nat.coprime_comm, hp₂.coprime_iff_not_dvd, Nat.dvd_add_left dvd_rfl]
      intro hdvd
      rcases hp₂.dvd_mul.mp hdvd with h2 | hp21
      · exact hp₂_ne2 ((Nat.prime_dvd_prime_iff_eq hp₂ Nat.prime_two).mp h2)
      · exact hneq ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp hp21).symm
  have hcop_12 : (p₁ + 2 * p₂).Coprime n := by
    refine Nat.Coprime.mul_right ?_ ?_
    · refine Nat.Coprime.pow_right n₁ ?_
      rw [Nat.coprime_comm, hp₁.coprime_iff_not_dvd, Nat.dvd_add_right dvd_rfl]
      intro hdvd
      rcases hp₁.dvd_mul.mp hdvd with h2 | hp12
      · exact hp₁_ne2 ((Nat.prime_dvd_prime_iff_eq hp₁ Nat.prime_two).mp h2)
      · exact hneq ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hp12)
    · refine Nat.Coprime.pow_right n₂ ?_
      rw [Nat.coprime_comm, hp₂.coprime_iff_not_dvd, Nat.dvd_add_left (dvd_mul_left p₂ 2)]
      exact fun hdvd ↦ hneq ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp hdvd).symm
  have hadj1 : (unitGraph (ZMod n)).Adj (p₁ : ZMod n) (p₂ : ZMod n) := by
    refine ⟨h12, ?_⟩
    rw [← Nat.cast_add, ZMod.isUnit_iff_coprime]
    exact hcop_sum
  have hadj2 : (unitGraph (ZMod n)).Adj (p₂ : ZMod n) ((p₁ + p₂ : ℕ) : ZMod n) := by
    refine ⟨fun h ↦ h1_zero ?_, ?_⟩
    · have h' : (0 : ZMod n) + p₂ = p₁ + p₂ := by simpa [Nat.cast_add] using h
      exact (add_right_cancel h').symm
    · rw [← Nat.cast_add, show p₂ + (p₁ + p₂) = p₁ + 2 * p₂ by ring, ZMod.isUnit_iff_coprime]
      exact hcop_12
  have hadj3 : (unitGraph (ZMod n)).Adj ((p₁ + p₂ : ℕ) : ZMod n) (p₁ : ZMod n) := by
    refine ⟨fun h ↦ h2_zero ?_, ?_⟩
    · have h' : (p₁ : ZMod n) + p₂ = p₁ + 0 := by simpa [Nat.cast_add] using h
      exact add_left_cancel h'
    · rw [← Nat.cast_add, show (p₁ + p₂) + p₁ = 2 * p₁ + p₂ by ring, ZMod.isUnit_iff_coprime]
      exact hcop_21
  obtain ⟨w, hw, hlen⟩ := isCycle_three_of_adj hadj1 hadj2 hadj3
  have hna : ¬ (unitGraph (ZMod n)).IsAcyclic := fun ha ↦ ha w hw
  exact le_antisymm (hw.girth_le_length.trans hlen.le) (three_le_girth hna)

/-- Vertex count, edge count, minimum degree, and edge connectivity of
`unitGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))` for odd primes `p₁`, `p₂` and `n₁, n₂ ≥ 1`. -/
theorem unitGraph_twoOddPrimes_card_edgeConnectivity {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁_odd : Odd p₁) (hp₂_odd : Odd p₂)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    let n := p₁ ^ n₁ * p₂ ^ n₂
    let _ : NeZero n := ⟨mul_ne_zero (pow_ne_zero n₁ hp₁.ne_zero) (pow_ne_zero n₂ hp₂.ne_zero)⟩
    Fintype.card (ZMod n) = n ∧
      (unitGraph (ZMod n)).edgeFinset.card = (n - 1) * n.totient / 2 ∧
      (unitGraph (ZMod n)).edgeConnectivity = (n.totient - 1 : ℕ) ∧
      (unitGraph (ZMod n)).minDegree = n.totient - 1 ∧
      (unitGraph (ZMod n)).edgeConnectivity.toNat = n.totient - 1 := by
  let n := p₁ ^ n₁ * p₂ ^ n₂
  let _ : NeZero n := ⟨mul_ne_zero (pow_ne_zero n₁ hp₁.ne_zero) (pow_ne_zero n₂ hp₂.ne_zero)⟩
  have hgt3 : 3 < n := three_lt_twoOddPrimes hp₁ hp₂ hp₁_odd hp₂_odd hn₁ hn₂
  have : Fact (1 < n) := ⟨by omega⟩
  have hodd : Odd n := twoOddPrimes_odd hp₁_odd hp₂_odd
  have hunit2 : IsUnit (2 : ZMod n) := (isUnit_two_zmod_iff_odd n).mpr hodd
  have hmin : (unitGraph (ZMod n)).minDegree = n.totient - 1 := by
    rw [minDegree_unitGraph_of_isUnit_two hunit2, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
  obtain ⟨hconn, hdiam⟩ := unitGraph_twoOddPrimes_connected_diam hp₁ hp₂ hp₁_odd hp₂_odd
  obtain ⟨hec, hec_nat⟩ := chartrand_edgeConnectivity (unitGraph (ZMod n)) hconn hdiam
  refine ⟨ZMod.card n, card_edgeFinset_unitGraph_zmod_of_odd hodd, ?_, hmin, ?_⟩
  · rw [hec, hmin]
  · rw [hec_nat, hmin]

/-! ### 2. Even Two-Prime Case: $n = 2^m p_1^{n_1}$ -/

private lemma twoPowOddPrime_even {m p₁ n₁ : ℕ} (hm : 1 ≤ m) :
    Even (2 ^ m * p₁ ^ n₁) :=
  even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)

private lemma four_le_totient_twoPowOddPrime {m p₁ n₁ : ℕ}
    (hp₁ : p₁.Prime) (hp₁_odd : Odd p₁) (hm : 1 ≤ m) (hn₁ : 1 ≤ n₁)
    (hne6 : 2 ^ m * p₁ ^ n₁ ≠ 6) :
    4 ≤ (2 ^ m * p₁ ^ n₁).totient := by
  have hp₁_ne2 : p₁ ≠ 2 := fun h ↦ (Nat.not_even_iff_odd.mpr hp₁_odd) (h ▸ ⟨1, rfl⟩)
  have hp₁_ne4 : p₁ ≠ 4 := fun h ↦ (Nat.not_even_iff_odd.mpr hp₁_odd) (h ▸ ⟨2, rfl⟩)
  have hp₁_ge3 : 3 ≤ p₁ := by have := hp₁.two_le; omega
  have hcop : (2 ^ m).Coprime (p₁ ^ n₁) := by
    have h2p : Nat.Coprime 2 p₁ :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦
        hp₁_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp₁).mp hdvd).symm
    exact h2p.pow m n₁
  have htot : (2 ^ m * p₁ ^ n₁).totient = 2 ^ (m - 1) * (p₁ ^ (n₁ - 1) * (p₁ - 1)) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two hm,
      Nat.totient_prime_pow hp₁ hn₁]
    simp
  rw [htot]
  have hm_pow_pos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
  have hp_pow_pos : 1 ≤ p₁ ^ (n₁ - 1) := Nat.one_le_pow _ _ hp₁.pos
  by_cases hp5 : 5 ≤ p₁
  · have h1 : 4 ≤ p₁ - 1 := by omega
    calc 4 = 1 * (1 * 4) := by norm_num
      _ ≤ 2 ^ (m - 1) * (p₁ ^ (n₁ - 1) * (p₁ - 1)) :=
        Nat.mul_le_mul hm_pow_pos (Nat.mul_le_mul hp_pow_pos h1)
  · have hp3 : p₁ = 3 := by omega
    subst hp3
    by_cases hm2 : 2 ≤ m
    · have hm_pow2 : 2 ≤ 2 ^ (m - 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m - 1)
      calc 4 = 2 * (1 * 2) := by norm_num
        _ ≤ 2 ^ (m - 1) * (3 ^ (n₁ - 1) * (3 - 1)) :=
          Nat.mul_le_mul hm_pow2 (Nat.mul_le_mul hp_pow_pos (by decide))
    · have hm1 : m = 1 := by omega
      subst hm1
      by_cases hn2 : 2 ≤ n₁
      · have hn_pow3 : 3 ≤ 3 ^ (n₁ - 1) := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ n₁ - 1)
        calc 4 ≤ 1 * (3 * 2) := by norm_num
          _ ≤ 2 ^ (1 - 1) * (3 ^ (n₁ - 1) * (3 - 1)) :=
            Nat.mul_le_mul hm_pow_pos (Nat.mul_le_mul hn_pow3 (by decide))
      · have hn1 : n₁ = 1 := by omega
        subst hn1
        exfalso
        exact hne6 (by norm_num)

/-- For a prime `p₁`, `m ≥ 1`, and `n₁ : ℕ`, the unit graph
`unitGraph (ZMod (2 ^ m * p₁ ^ n₁))` is connected with diameter at most `3`. -/
theorem unitGraph_twoPowOddPrime_connected_diam {m p₁ n₁ : ℕ}
    (hp₁ : p₁.Prime) (hm : 1 ≤ m) :
    (unitGraph (ZMod (2 ^ m * p₁ ^ n₁))).Connected ∧
      (unitGraph (ZMod (2 ^ m * p₁ ^ n₁))).diam ≤ 3 := by
  let n := 2 ^ m * p₁ ^ n₁
  have : NeZero n := ⟨mul_ne_zero (pow_ne_zero m two_ne_zero) (pow_ne_zero n₁ hp₁.ne_zero)⟩
  have hev : Even n := twoPowOddPrime_even hm
  exact ⟨connected_unitGraph_zmod_of_even hev, diam_unitGraph_zmod_le_three_of_even hev⟩

/-- For an odd prime `p₁` and exponents `m, n₁ ≥ 1` with `2 ^ m * p₁ ^ n₁ ≠ 6`, the unit graph
`unitGraph (ZMod (2 ^ m * p₁ ^ n₁))` has girth `4`. -/
theorem unitGraph_twoPowOddPrime_girth_ne_six {m p₁ n₁ : ℕ}
    (hp₁ : p₁.Prime) (hp₁_odd : Odd p₁) (hm : 1 ≤ m) (hn₁ : 1 ≤ n₁)
    (hne6 : 2 ^ m * p₁ ^ n₁ ≠ 6) :
    (unitGraph (ZMod (2 ^ m * p₁ ^ n₁))).girth = 4 :=
  girth_unitGraph_zmod_eq_four_of_even_of_four_le_totient (twoPowOddPrime_even hm)
    (four_le_totient_twoPowOddPrime hp₁ hp₁_odd hm hn₁ hne6)

/-- When `2 ^ m * p₁ ^ n₁ = 6`, the unit graph `unitGraph (ZMod (2 ^ m * p₁ ^ n₁))` has girth `6`.
-/
theorem unitGraph_twoPowOddPrime_girth_eq_six {m p₁ n₁ : ℕ} (heq6 : 2 ^ m * p₁ ^ n₁ = 6) :
    (unitGraph (ZMod (2 ^ m * p₁ ^ n₁))).girth = 6 := by
  rw [heq6]
  exact girth_unitGraph_zmod_six_eq_six

/-- Vertex count, edge count, minimum degree, and edge connectivity of
`unitGraph (ZMod (2 ^ m * p₁ ^ n₁))` for an odd prime `p₁` and `m, n₁ ≥ 1`. -/
theorem unitGraph_twoPowOddPrime_card_edgeConnectivity {m p₁ n₁ : ℕ}
    (hp₁ : p₁.Prime) (hp₁_odd : Odd p₁) (hm : 1 ≤ m) (hn₁ : 1 ≤ n₁) :
    let n := 2 ^ m * p₁ ^ n₁
    let _ : NeZero n := ⟨mul_ne_zero (pow_ne_zero m two_ne_zero) (pow_ne_zero n₁ hp₁.ne_zero)⟩
    Fintype.card (ZMod n) = n ∧
      (unitGraph (ZMod n)).edgeFinset.card = 2 ^ (m - 1) * p₁ ^ n₁ * n.totient ∧
      (unitGraph (ZMod n)).edgeConnectivity = n.totient ∧
      (unitGraph (ZMod n)).minDegree = n.totient ∧
      (unitGraph (ZMod n)).edgeConnectivity.toNat = n.totient := by
  let n := 2 ^ m * p₁ ^ n₁
  let _ : NeZero n := ⟨mul_ne_zero (pow_ne_zero m two_ne_zero) (pow_ne_zero n₁ hp₁.ne_zero)⟩
  have hp₁_ne2 : p₁ ≠ 2 := fun h ↦ (Nat.not_even_iff_odd.mpr hp₁_odd) (h ▸ ⟨1, rfl⟩)
  have hp₁_ge3 : 3 ≤ p₁ := by have := hp₁.two_le; omega
  have hn_ge6 : 6 ≤ n := by
    have h2 : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    have h3 : 3 ≤ p₁ ^ n₁ := hp₁_ge3.trans (Nat.le_self_pow (by omega) p₁)
    exact Nat.mul_le_mul h2 h3
  have : Fact (1 < n) := ⟨by omega⟩
  have hev : Even n := twoPowOddPrime_even hm
  have hnot2 : ¬ IsUnit (2 : ZMod n) :=
    (isUnit_two_zmod_iff_odd n).not.mpr (Nat.not_odd_iff_even.mpr hev)
  have hbip : (unitGraph (ZMod n)).IsBipartite := unitGraph_zmod_isBipartite_of_not_isUnit_two hnot2
  have hmin : (unitGraph (ZMod n)).minDegree = n.totient := by
    rw [minDegree_unitGraph_of_not_isUnit_two hnot2, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
  obtain ⟨hconn, hdiam⟩ := unitGraph_twoPowOddPrime_connected_diam hp₁ hm
  obtain ⟨hec, hec_nat⟩ := plesnikZnam_edgeConnectivity (unitGraph (ZMod n)) hconn hbip hdiam
  have hedge : (unitGraph (ZMod n)).edgeFinset.card = 2 ^ (m - 1) * p₁ ^ n₁ * n.totient := by
    rw [card_edgeFinset_unitGraph_zmod_of_even hev]
    have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hmul : n * n.totient = 2 * (2 ^ (m - 1) * p₁ ^ n₁ * n.totient) := by
      dsimp only [n]
      rw [h2m]
      ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
  refine ⟨ZMod.card n, hedge, ?_, hmin, ?_⟩
  · rw [hec, hmin]
  · rw [hec_nat, hmin]

/-! ### 3. Incidence Codes and Dual Codes for Two-Prime Moduli -/

private lemma odd_primes_of_isUnit_two {p₁ p₂ n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (h2 : IsUnit (2 : ZMod (p₁ ^ n₁ * p₂ ^ n₂))) :
    Odd p₁ ∧ Odd p₂ := by
  have hodd : Odd (p₁ ^ n₁ * p₂ ^ n₂) := (isUnit_two_zmod_iff_odd _).mp h2
  have hdvd₁ : p₁ ∣ p₁ ^ n₁ * p₂ ^ n₂ := dvd_mul_of_dvd_left (dvd_pow_self p₁ (by omega)) _
  have hdvd₂ : p₂ ∣ p₁ ^ n₁ * p₂ ^ n₂ := dvd_mul_of_dvd_right (dvd_pow_self p₂ (by omega)) _
  exact ⟨hodd.of_dvd_nat hdvd₁, hodd.of_dvd_nat hdvd₂⟩

/-- Binary incidence code parameters of `unitGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))` when `2` is a unit
in `ZMod (p₁ ^ n₁ * p₂ ^ n₂)`. -/
theorem incidenceCode_twoPrimes_binary {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (h2 : IsUnit (2 : ZMod (p₁ ^ n₁ * p₂ ^ n₂))) :
    let n := p₁ ^ n₁ * p₂ ^ n₂
    let _ : NeZero n := ⟨mul_ne_zero (pow_ne_zero n₁ hp₁.ne_zero) (pow_ne_zero n₂ hp₂.ne_zero)⟩
    HasCodeParameters ((unitGraph (ZMod n)).incidenceCode (ZMod 2))
      ((n - 1) * n.totient / 2) (n - 1) (n.totient - 1) := by
  let n := p₁ ^ n₁ * p₂ ^ n₂
  let _ : NeZero n := ⟨mul_ne_zero (pow_ne_zero n₁ hp₁.ne_zero) (pow_ne_zero n₂ hp₂.ne_zero)⟩
  obtain ⟨hp₁_odd, hp₂_odd⟩ := odd_primes_of_isUnit_two hn₁ hn₂ h2
  have hgt3 : 3 < n := three_lt_twoOddPrimes hp₁ hp₂ hp₁_odd hp₂_odd hn₁ hn₂
  have : Fact (1 < n) := ⟨by omega⟩
  obtain ⟨hconn, -⟩ := unitGraph_twoOddPrimes_connected_diam hp₁ hp₂ hp₁_odd hp₂_odd
  obtain ⟨hcard, hedge, -, -, hec_nat⟩ :=
    unitGraph_twoOddPrimes_card_edgeConnectivity hp₁ hp₂ hp₁_odd hp₂_odd hn₁ hn₂
  obtain ⟨hcode, -⟩ := binary_incidenceCode_parameters (unitGraph (ZMod n)) hconn
  rwa [hedge, hcard, hec_nat] at hcode

/-- `q`-ary incidence code parameters of `unitGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))` for any prime `q`
when `2` is not a unit in `ZMod (p₁ ^ n₁ * p₂ ^ n₂)`. -/
theorem incidenceCode_twoPrimes_qary {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hneq : p₁ ≠ p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (h2 : ¬ IsUnit (2 : ZMod (p₁ ^ n₁ * p₂ ^ n₂))) (q : ℕ) [Fact q.Prime] :
    let n := p₁ ^ n₁ * p₂ ^ n₂
    let _ : NeZero n := ⟨mul_ne_zero (pow_ne_zero n₁ hp₁.ne_zero) (pow_ne_zero n₂ hp₂.ne_zero)⟩
    HasCodeParameters ((unitGraph (ZMod n)).incidenceCode (ZMod q))
      (n * n.totient / 2) (n - 1) n.totient := by
  let n := p₁ ^ n₁ * p₂ ^ n₂
  let _ : NeZero n := ⟨mul_ne_zero (pow_ne_zero n₁ hp₁.ne_zero) (pow_ne_zero n₂ hp₂.ne_zero)⟩
  have hev : Even n := Nat.not_odd_iff_even.mp (mt (isUnit_two_zmod_iff_odd n).mpr h2)
  have hdvd2 : 2 ∣ p₁ ^ n₁ * p₂ ^ n₂ := even_iff_two_dvd.mp hev
  have hge4 : 4 ≤ n := by
    have h1 : 2 ≤ p₁ ^ n₁ := hp₁.two_le.trans (Nat.le_self_pow (by omega) p₁)
    have h2' : 2 ≤ p₂ ^ n₂ := hp₂.two_le.trans (Nat.le_self_pow (by omega) p₂)
    exact Nat.mul_le_mul h1 h2'
  have : Fact (1 < n) := ⟨by omega⟩
  have hbip : (unitGraph (ZMod n)).IsBipartite := unitGraph_zmod_isBipartite_of_not_isUnit_two h2
  have hconn_and_ec : (unitGraph (ZMod n)).Connected ∧
      (unitGraph (ZMod n)).edgeFinset.card = n * n.totient / 2 ∧
      (unitGraph (ZMod n)).edgeConnectivity.toNat = n.totient := by
    rcases Nat.prime_two.dvd_mul.mp hdvd2 with hpow1 | hpow2
    · have hp1_eq : p₁ = 2 :=
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp₁).mp
          (Nat.prime_two.dvd_of_dvd_pow hpow1)).symm
      have hp₂_odd : Odd p₂ := hp₂.odd_of_ne_two fun h ↦ hneq (hp1_eq.trans h.symm)
      subst hp1_eq
      obtain ⟨hc, -⟩ := unitGraph_twoPowOddPrime_connected_diam hp₂ hn₁
      obtain ⟨-, hedge, -, -, hec⟩ :=
        unitGraph_twoPowOddPrime_card_edgeConnectivity hp₂ hp₂_odd hn₁ hn₂
      refine ⟨hc, ?_, hec⟩
      rw [hedge]
      have h2m : 2 ^ n₁ = 2 * 2 ^ (n₁ - 1) := by
        conv_lhs => rw [show n₁ = (n₁ - 1) + 1 by omega, pow_succ']
      have hmul : 2 ^ n₁ * p₂ ^ n₂ * (2 ^ n₁ * p₂ ^ n₂).totient =
          2 * (2 ^ (n₁ - 1) * p₂ ^ n₂ * (2 ^ n₁ * p₂ ^ n₂).totient) := by
        rw [h2m]; ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
    · have hp2_eq : p₂ = 2 :=
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp₂).mp
          (Nat.prime_two.dvd_of_dvd_pow hpow2)).symm
      have hp₁_odd : Odd p₁ := hp₁.odd_of_ne_two fun h ↦ hneq (h.trans hp2_eq.symm)
      subst hp2_eq
      have hcomm : p₁ ^ n₁ * 2 ^ n₂ = 2 ^ n₂ * p₁ ^ n₁ := mul_comm _ _
      obtain ⟨hc, -⟩ := unitGraph_twoPowOddPrime_connected_diam hp₁ hn₂
      obtain ⟨-, _, -, -, hec⟩ :=
        unitGraph_twoPowOddPrime_card_edgeConnectivity hp₁ hp₁_odd hn₂ hn₁
      have hc' : (unitGraph (ZMod (p₁ ^ n₁ * 2 ^ n₂))).Connected := by
        rw [hcomm]; exact hc
      have hec' : (unitGraph (ZMod (p₁ ^ n₁ * 2 ^ n₂))).edgeConnectivity.toNat =
          (p₁ ^ n₁ * 2 ^ n₂).totient := by
        rw [hcomm]; exact hec
      refine ⟨hc', card_edgeFinset_unitGraph_zmod_of_even hev, hec'⟩
  obtain ⟨hconn, hedge, hec_nat⟩ := hconn_and_ec
  obtain ⟨hcode, -⟩ := bipartite_incidenceCode_parameters (unitGraph (ZMod n)) hconn hbip q
  rw [hedge, ZMod.card n, hec_nat] at hcode
  exact hcode

/-- Parameters of the dual binary incidence code of `unitGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))` for
distinct odd primes `p₁`, `p₂` and `n₁, n₂ ≥ 1`. -/
theorem dual_incidenceCode_twoOddPrimes_parameters {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁_odd : Odd p₁) (hp₂_odd : Odd p₂)
    (hneq : p₁ ≠ p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    let n := p₁ ^ n₁ * p₂ ^ n₂
    let _ : NeZero n := ⟨mul_ne_zero (pow_ne_zero n₁ hp₁.ne_zero) (pow_ne_zero n₂ hp₂.ne_zero)⟩
    HasCodeParameters ((unitGraph (ZMod n)).incidenceCode (ZMod 2)).euclideanDual
      ((n - 1) * n.totient / 2) ((n - 1) * (n.totient - 2) / 2) 3 := by
  let n := p₁ ^ n₁ * p₂ ^ n₂
  let _ : NeZero n := ⟨mul_ne_zero (pow_ne_zero n₁ hp₁.ne_zero) (pow_ne_zero n₂ hp₂.ne_zero)⟩
  have hgt3 : 3 < n := three_lt_twoOddPrimes hp₁ hp₂ hp₁_odd hp₂_odd hn₁ hn₂
  have htot2 : 2 ≤ n.totient := two_le_totient_of_two_lt (by omega)
  have hodd : Odd n := twoOddPrimes_odd hp₁_odd hp₂_odd
  have h2 : IsUnit (2 : ZMod n) := (isUnit_two_zmod_iff_odd n).mpr hodd
  obtain ⟨hlen, hdim, -⟩ := incidenceCode_twoPrimes_binary hp₁ hp₂ hn₁ hn₂ h2
  have hgirth : (unitGraph (ZMod n)).girth = 3 :=
    unitGraph_twoOddPrimes_girth hp₁ hp₂ hp₁_odd hp₂_odd hneq hn₁ hn₂
  have hcyc : ¬ (unitGraph (ZMod n)).IsAcyclic := fun hacyc ↦ by
    rw [hacyc.girth_eq_zero] at hgirth
    omega
  have hdim_eq : (n - 1) * n.totient / 2 - (n - 1) = (n - 1) * (n.totient - 2) / 2 := by
    have hsplit : (n - 1) * n.totient = (n - 1) * (n.totient - 2) + 2 * (n - 1) := by
      calc (n - 1) * n.totient = (n - 1) * ((n.totient - 2) + 2) := by rw [Nat.sub_add_cancel htot2]
        _ = (n - 1) * (n.totient - 2) + 2 * (n - 1) := by ring
    rw [hsplit, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    omega
  refine ⟨hlen, ?_, ?_⟩
  · rw [dual_finrank_eq, hlen, hdim]
    exact hdim_eq
  · rw [dual_incidenceCode_hammingMinDist (unitGraph (ZMod n)) hcyc 2 (Or.inl rfl), hgirth]

/-- Parameters of the dual `q`-ary incidence code of `unitGraph (ZMod (2 ^ m * p₁ ^ n₁))` for an
odd prime `p₁`, `m, n₁ ≥ 1`, `2 ^ m * p₁ ^ n₁ ≠ 6`, and any prime `q`. -/
theorem dual_incidenceCode_twoPowOddPrime_parameters {m p₁ n₁ : ℕ}
    (hp₁ : p₁.Prime) (hp₁_odd : Odd p₁) (hm : 1 ≤ m) (hn₁ : 1 ≤ n₁)
    (hne6 : 2 ^ m * p₁ ^ n₁ ≠ 6) (q : ℕ) [Fact q.Prime] :
    let n := 2 ^ m * p₁ ^ n₁
    let _ : NeZero n := ⟨mul_ne_zero (pow_ne_zero m two_ne_zero) (pow_ne_zero n₁ hp₁.ne_zero)⟩
    HasCodeParameters ((unitGraph (ZMod n)).incidenceCode (ZMod q)).euclideanDual
      (n * n.totient / 2) ((n * (n.totient - 2) + 2) / 2) 4 := by
  let n := 2 ^ m * p₁ ^ n₁
  let _ : NeZero n := ⟨mul_ne_zero (pow_ne_zero m two_ne_zero) (pow_ne_zero n₁ hp₁.ne_zero)⟩
  have hp₁_ne2 : p₁ ≠ 2 := fun h ↦ (Nat.not_even_iff_odd.mpr hp₁_odd) (h ▸ ⟨1, rfl⟩)
  have hp₁_ge3 : 3 ≤ p₁ := by have := hp₁.two_le; omega
  have hn_pos : 1 ≤ n := by
    have h2 : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    have h3 : 3 ≤ p₁ ^ n₁ := hp₁_ge3.trans (Nat.le_self_pow (by omega) p₁)
    have hmul : 6 ≤ 2 ^ m * p₁ ^ n₁ := Nat.mul_le_mul h2 h3
    omega
  have htot4 : 4 ≤ n.totient := four_le_totient_twoPowOddPrime hp₁ hp₁_odd hm hn₁ hne6
  have hev : Even n := twoPowOddPrime_even hm
  have hnot2 : ¬ IsUnit (2 : ZMod n) :=
    (isUnit_two_zmod_iff_odd n).not.mpr (Nat.not_odd_iff_even.mpr hev)
  obtain ⟨hlen, hdim, -⟩ :=
    incidenceCode_twoPrimes_qary Nat.prime_two hp₁ hp₁_ne2.symm hm hn₁ hnot2 q
  have hgirth : (unitGraph (ZMod n)).girth = 4 :=
    unitGraph_twoPowOddPrime_girth_ne_six hp₁ hp₁_odd hm hn₁ hne6
  have hcyc : ¬ (unitGraph (ZMod n)).IsAcyclic := fun hacyc ↦ by
    rw [hacyc.girth_eq_zero] at hgirth
    omega
  have hev_girth : Even (unitGraph (ZMod n)).girth := by
    rw [hgirth]
    decide
  have hdim_eq : n * n.totient / 2 - (n - 1) = (n * (n.totient - 2) + 2) / 2 := by
    have htot2 : 2 ≤ n.totient := by omega
    have hsplit : n * n.totient = n * (n.totient - 2) + 2 * n := by
      calc n * n.totient = n * ((n.totient - 2) + 2) := by rw [Nat.sub_add_cancel htot2]
        _ = n * (n.totient - 2) + 2 * n := by ring
    rw [hsplit, Nat.add_mul_div_left _ _ (by decide : 0 < 2),
      show n * (n.totient - 2) + 2 = n * (n.totient - 2) + 2 * 1 by ring,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    omega
  refine ⟨hlen, ?_, ?_⟩
  · rw [dual_finrank_eq, hlen, hdim]
    exact hdim_eq
  · rw [dual_incidenceCode_hammingMinDist (unitGraph (ZMod n)) hcyc q (Or.inr hev_girth), hgirth]

end Papers.arxiv_2307_05169
