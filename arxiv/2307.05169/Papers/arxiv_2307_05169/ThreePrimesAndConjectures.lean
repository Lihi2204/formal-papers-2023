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
# Three-Prime Moduli, General Edge Count, and Conjectures I & II

This module analyzes `unitGraph (ZMod n)` and its binary and $q$-ary incidence codes and duals for
three-prime moduli `p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃`, proves the general edge-count theorem for all
`n ≥ 1`, and unconditionally proves Conjecture I and Conjecture II for every `n ≥ 1`.

## Main declarations

* `unitGraph_threeOddPrimes_connected_diam`, `unitGraph_threeOddPrimes_girth`,
  `unitGraph_threeOddPrimes_card_edgeConnectivity`: connectivity, `diam ≤ 2`, `girth = 3`, edge
  count, minimum degree, and edge connectivity of
  `unitGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃))` for odd primes.
* `unitGraph_twoPowTwoOddPrimes_connected_diam`, `unitGraph_twoPowTwoOddPrimes_girth`,
  `unitGraph_twoPowTwoOddPrimes_card_edgeConnectivity`: connectivity, `diam ≤ 3`, `girth = 4`,
  edge count, minimum degree, and edge connectivity of
  `unitGraph (ZMod (2 ^ m * p₁ ^ n₁ * p₂ ^ n₂))`.
* `incidenceCode_threePrimes_binary`, `incidenceCode_threePrimes_qary`: parameters of binary and
  `q`-ary incidence codes of `unitGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃))`.
* `dual_incidenceCode_threeOddPrimes_parameters`,
  `dual_incidenceCode_twoPowTwoOddPrimes_parameters`: parameters of the dual incidence codes.
* `unitGraph_zmod_card_edges_of_isUnit_two`, `unitGraph_zmod_card_edges_of_not_isUnit_two`:
  general edge-count formula for all `n ≥ 1`.
* `conjectureI_unitGraph_zmod`: unconditional proof of Conjecture I for all `n ≥ 1`.
* `conjectureII_unitGraph_zmod_binary`, `conjectureII_unitGraph_zmod_qary`: unconditional proofs
  of Conjecture II (binary and `q`-ary cases) for all `n ≥ 1`.

## Source correspondence

`Construction_code_unit_graphs_2.tex` (`arXiv:2307.05169`),
Section 5:
* `\label{thm41}`, `\label{thm42}`: `unitGraph_threeOddPrimes_connected_diam`,
  `unitGraph_threeOddPrimes_girth`, `unitGraph_threeOddPrimes_card_edgeConnectivity`.
* `\label{thm43}`, `\label{thm44}`:
  `unitGraph_twoPowTwoOddPrimes_connected_diam`, `unitGraph_twoPowTwoOddPrimes_girth`,
  `unitGraph_twoPowTwoOddPrimes_card_edgeConnectivity`.
* Unlabelled three-prime primal and dual theorems: `incidenceCode_threePrimes_binary`,
  `incidenceCode_threePrimes_qary`, `dual_incidenceCode_threeOddPrimes_parameters`,
  `dual_incidenceCode_twoPowTwoOddPrimes_parameters`.
* General edge-count theorem: `unitGraph_zmod_card_edges_of_isUnit_two`,
  `unitGraph_zmod_card_edges_of_not_isUnit_two`.
* Conjecture I: `conjectureI_unitGraph_zmod`.
* Conjecture II: `conjectureII_unitGraph_zmod_binary`, `conjectureII_unitGraph_zmod_qary`.
-/

@[expose] public section

namespace Papers.arxiv_2307_05169

open SimpleGraph TauCeti

/-! ### Arithmetic helpers -/

private lemma odd_prime_ge_three {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨k, hk⟩ := hodd
  omega

private lemma odd_prime_pow_totient_ge_two {p k : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hk : 1 ≤ k) : 2 ≤ (p ^ k).totient := by
  have hp3 : 3 ≤ p := odd_prime_ge_three hp hodd
  rw [Nat.totient_prime_pow hp (by omega)]
  have hp_pow : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ hp.pos
  calc
    2 ≤ 1 * (p - 1) := by omega
    _ ≤ p ^ (k - 1) * (p - 1) := Nat.mul_le_mul_right _ hp_pow

private lemma threeOddPrimes_odd {p₁ p₂ p₃ n₁ n₂ n₃ : ℕ}
    (ho₁ : Odd p₁) (ho₂ : Odd p₂) (ho₃ : Odd p₃) :
    Odd (p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃) :=
  ((ho₁.pow.mul ho₂.pow).mul ho₃.pow)

private lemma threeOddPrimes_gt_three {p₁ p₂ p₃ n₁ n₂ n₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (ho₁ : Odd p₁) (ho₂ : Odd p₂) (ho₃ : Odd p₃)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hn₃ : 1 ≤ n₃) :
    3 < p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃ := by
  have h1 : 3 ≤ p₁ ^ n₁ := (odd_prime_ge_three hp₁ ho₁).trans
    (Nat.le_self_pow (by omega) p₁)
  have h2 : 3 ≤ p₂ ^ n₂ := (odd_prime_ge_three hp₂ ho₂).trans
    (Nat.le_self_pow (by omega) p₂)
  have h3 : 3 ≤ p₃ ^ n₃ := (odd_prime_ge_three hp₃ ho₃).trans
    (Nat.le_self_pow (by omega) p₃)
  have h12 : 9 ≤ p₁ ^ n₁ * p₂ ^ n₂ := by nlinarith
  nlinarith

private lemma threePrimes_two_le {p₁ p₂ p₃ n₁ n₂ n₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hn₁ : 1 ≤ n₁) :
    2 ≤ p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃ := by
  have h1 : 2 ≤ p₁ ^ n₁ := hp₁.two_le.trans (Nat.le_self_pow (by omega) p₁)
  have h2 : 1 ≤ p₂ ^ n₂ := Nat.one_le_pow _ _ hp₂.pos
  have h3 : 1 ≤ p₃ ^ n₃ := Nat.one_le_pow _ _ hp₃.pos
  have h12 : 2 ≤ p₁ ^ n₁ * p₂ ^ n₂ := by nlinarith
  nlinarith

private lemma twoPowTwoOddPrimes_even {p₁ p₂ m n₁ n₂ : ℕ} (hm : 1 ≤ m) :
    Even (2 ^ m * p₁ ^ n₁ * p₂ ^ n₂) := by
  have hm0 : m ≠ 0 := by omega
  have hdvd : 2 ∣ 2 ^ m := dvd_pow_self 2 hm0
  exact even_iff_two_dvd.mpr ((hdvd.mul_right _).mul_right _)

private lemma twoPowTwoOddPrimes_two_le {p₁ p₂ m n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hm : 1 ≤ m) :
    2 ≤ 2 ^ m * p₁ ^ n₁ * p₂ ^ n₂ := by
  have h2 : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
  have h1 : 1 ≤ p₁ ^ n₁ := Nat.one_le_pow _ _ hp₁.pos
  have h3 : 1 ≤ p₂ ^ n₂ := Nat.one_le_pow _ _ hp₂.pos
  have h21 : 2 ≤ 2 ^ m * p₁ ^ n₁ := by nlinarith
  nlinarith

private lemma threeOddPrimes_two_le_totient {p₁ p₂ p₃ n₁ n₂ n₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (ho₁ : Odd p₁) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (hn₁ : 1 ≤ n₁) :
    2 ≤ (p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃).totient := by
  have hc12 : p₁.Coprime p₂ := (Nat.coprime_primes hp₁ hp₂).mpr h₁₂
  have hc13 : p₁.Coprime p₃ := (Nat.coprime_primes hp₁ hp₃).mpr h₁₃
  have hcop : (p₁ ^ n₁).Coprime (p₂ ^ n₂ * p₃ ^ n₃) :=
    (hc12.pow n₁ n₂).mul_right (hc13.pow n₁ n₃)
  rw [mul_assoc, Nat.totient_mul hcop]
  have hpos : 1 ≤ (p₂ ^ n₂ * p₃ ^ n₃).totient :=
    Nat.totient_pos.mpr (Nat.mul_pos (pow_pos hp₂.pos _) (pow_pos hp₃.pos _))
  have h2 : 2 ≤ (p₁ ^ n₁).totient := odd_prime_pow_totient_ge_two hp₁ ho₁ hn₁
  exact (by norm_num : 2 ≤ 2 * 1).trans (Nat.mul_le_mul h2 hpos)

private lemma twoPowTwoOddPrimes_four_le_totient {p₁ p₂ m n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (ho₁ : Odd p₁) (ho₂ : Odd p₂)
    (h₁₂ : p₁ ≠ p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    4 ≤ (2 ^ m * p₁ ^ n₁ * p₂ ^ n₂).totient := by
  have hc21 : (2 : ℕ).Coprime p₁ :=
    Nat.prime_two.coprime_iff_not_dvd.mpr
      (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr ho₁))
  have hc22 : (2 : ℕ).Coprime p₂ :=
    Nat.prime_two.coprime_iff_not_dvd.mpr
      (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr ho₂))
  have hc12 : p₁.Coprime p₂ := (Nat.coprime_primes hp₁ hp₂).mpr h₁₂
  have hcop1 : (2 ^ m).Coprime (p₁ ^ n₁ * p₂ ^ n₂) :=
    (hc21.pow m n₁).mul_right (hc22.pow m n₂)
  have hcop2 : (p₁ ^ n₁).Coprime (p₂ ^ n₂) := hc12.pow n₁ n₂
  rw [mul_assoc, Nat.totient_mul hcop1, Nat.totient_mul hcop2]
  have hm_pos : 1 ≤ (2 ^ m).totient := Nat.totient_pos.mpr (pow_pos (by decide) m)
  have hp1_tot : 2 ≤ (p₁ ^ n₁).totient := odd_prime_pow_totient_ge_two hp₁ ho₁ hn₁
  have hp2_tot : 2 ≤ (p₂ ^ n₂).totient := odd_prime_pow_totient_ge_two hp₂ ho₂ hn₂
  exact (by norm_num : 4 ≤ 1 * (2 * 2)).trans
    (Nat.mul_le_mul hm_pos (Nat.mul_le_mul hp1_tot hp2_tot))

private lemma nat_dual_dim_odd {n t : ℕ} (hodd : Odd n) (ht : 2 ≤ t) :
    (n - 1) * t / 2 - (n - 1) = (n - 1) * (t - 2) / 2 := by
  obtain ⟨k, rfl⟩ := hodd
  have h1 : 2 * k + 1 - 1 = 2 * k := by omega
  rw [h1]
  have hmul : 2 * k * t = 2 * k * (t - 2) + 2 * (2 * k) := by
    zify [ht]
    ring
  rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  omega

private lemma nat_dual_dim_even {n t : ℕ} (hn : 1 ≤ n) (hev : Even n) (ht : 2 ≤ t) :
    n * t / 2 - (n - 1) = (n * (t - 2) + 2) / 2 := by
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hev
  have hk2 : 1 ≤ 2 * k := hn
  have hmul : 2 * k * t = (2 * k * (t - 2) + 2) + 2 * (2 * k - 1) := by
    zify [ht, hk2]
    ring
  rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  omega

/-! ### Shared incidence-code parameter helpers -/

private lemma hasCodeParameters_unitGraph_zmod_binary_of_two_le {n : ℕ} [NeZero n]
    (hn2 : 2 ≤ n) (h2 : IsUnit (2 : ZMod n)) :
    HasCodeParameters ((unitGraph (ZMod n)).incidenceCode (ZMod 2))
      ((n - 1) * n.totient / 2) (n - 1) (n.totient - 1) := by
  have : Fact (1 < n) := ⟨hn2⟩
  have hodd : Odd n := (isUnit_two_zmod_iff_odd n).mp h2
  have hconn : (unitGraph (ZMod n)).Connected := connected_unitGraph_zmod_of_odd hodd
  have hdiam : (unitGraph (ZMod n)).diam ≤ 2 := diam_unitGraph_zmod_le_two_of_odd hodd
  have hchart := chartrand_edgeConnectivity (unitGraph (ZMod n)) hconn hdiam
  have hmin : (unitGraph (ZMod n)).minDegree = n.totient - 1 := by
    rw [minDegree_unitGraph_of_isUnit_two (R := ZMod n) h2,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hcode := (binary_incidenceCode_parameters (unitGraph (ZMod n)) hconn).1
  rw [card_edgeFinset_unitGraph_zmod_of_odd hodd, ZMod.card, hchart.2, hmin] at hcode
  exact hcode

private lemma hasCodeParameters_unitGraph_zmod_qary_of_not_isUnit_two {n : ℕ} [NeZero n]
    (h2 : ¬ IsUnit (2 : ZMod n)) (q : ℕ) [Fact q.Prime] :
    HasCodeParameters ((unitGraph (ZMod n)).incidenceCode (ZMod q))
      (n * n.totient / 2) (n - 1) n.totient := by
  have hev : Even n := Nat.not_odd_iff_even.mp (mt (isUnit_two_zmod_iff_odd n).mpr h2)
  have hn2 : 2 ≤ n := by
    obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hev
    have hn0 : 2 * k ≠ 0 := NeZero.ne (2 * k)
    omega
  have : Fact (1 < n) := ⟨hn2⟩
  have hconn : (unitGraph (ZMod n)).Connected := connected_unitGraph_zmod_of_even hev
  have hbip : (unitGraph (ZMod n)).IsBipartite := isBipartite_unitGraph_zmod_of_even hev
  have hdiam : (unitGraph (ZMod n)).diam ≤ 3 := diam_unitGraph_zmod_le_three_of_even hev
  have hpn := plesnikZnam_edgeConnectivity (unitGraph (ZMod n)) hconn hbip hdiam
  have hmin : (unitGraph (ZMod n)).minDegree = n.totient := by
    rw [minDegree_unitGraph_of_not_isUnit_two (R := ZMod n) h2,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hcode := (bipartite_incidenceCode_parameters (unitGraph (ZMod n)) hconn hbip q).1
  rw [card_edgeFinset_unitGraph_zmod_of_even hev, ZMod.card, hpn.2, hmin] at hcode
  exact hcode

/-! ### Three Odd Primes -/

/-- For odd primes `p₁, p₂, p₃` and `n₁, n₂, n₃ : ℕ`,
`unitGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃))` is connected with diameter at most `2`. -/
theorem unitGraph_threeOddPrimes_connected_diam {p₁ p₂ p₃ n₁ n₂ n₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (hodd₁ : Odd p₁) (hodd₂ : Odd p₂) (hodd₃ : Odd p₃) :
    let n := p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃
    (unitGraph (ZMod n)).Connected ∧ (unitGraph (ZMod n)).diam ≤ 2 := by
  intro n
  have : NeZero n := ⟨Nat.mul_ne_zero
    (Nat.mul_ne_zero (pow_ne_zero n₁ hp₁.ne_zero) (pow_ne_zero n₂ hp₂.ne_zero))
    (pow_ne_zero n₃ hp₃.ne_zero)⟩
  have hodd : Odd n := threeOddPrimes_odd hodd₁ hodd₂ hodd₃
  exact ⟨connected_unitGraph_zmod_of_odd hodd, diam_unitGraph_zmod_le_two_of_odd hodd⟩

/-- For odd primes `p₁, p₂, p₃` and `n₁, n₂, n₃ ≥ 1`,
`unitGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃))` has girth `3`. -/
theorem unitGraph_threeOddPrimes_girth {p₁ p₂ p₃ n₁ n₂ n₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (hodd₁ : Odd p₁) (hodd₂ : Odd p₂) (hodd₃ : Odd p₃)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hn₃ : 1 ≤ n₃) :
    let n := p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃
    (unitGraph (ZMod n)).girth = 3 := by
  intro n
  have hodd : Odd n := threeOddPrimes_odd hodd₁ hodd₂ hodd₃
  have hgt3 : 3 < n := threeOddPrimes_gt_three hp₁ hp₂ hp₃ hodd₁ hodd₂ hodd₃ hn₁ hn₂ hn₃
  exact girth_unitGraph_zmod_eq_three_of_odd_of_three_lt hodd hgt3

/-- Vertex count, edge count, minimum degree, and edge connectivity of
`unitGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃))` for odd primes `p₁, p₂, p₃` and `1 ≤ n₁`. -/
theorem unitGraph_threeOddPrimes_card_edgeConnectivity {p₁ p₂ p₃ n₁ n₂ n₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (hodd₁ : Odd p₁) (hodd₂ : Odd p₂) (hodd₃ : Odd p₃)
    (hn₁ : 1 ≤ n₁) :
    let n := p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃
    let _ : NeZero n := ⟨Nat.mul_ne_zero
      (Nat.mul_ne_zero (pow_ne_zero n₁ hp₁.ne_zero) (pow_ne_zero n₂ hp₂.ne_zero))
      (pow_ne_zero n₃ hp₃.ne_zero)⟩
    Fintype.card (ZMod n) = n ∧
      (unitGraph (ZMod n)).edgeFinset.card = (n - 1) * n.totient / 2 ∧
      (unitGraph (ZMod n)).edgeConnectivity = (n.totient - 1 : ℕ) ∧
      (unitGraph (ZMod n)).minDegree = n.totient - 1 ∧
      (unitGraph (ZMod n)).edgeConnectivity.toNat = n.totient - 1 := by
  intro n instNZ
  have hn2 : 2 ≤ n := threePrimes_two_le hp₁ hp₂ hp₃ hn₁
  have : Fact (1 < n) := ⟨hn2⟩
  have hodd : Odd n := threeOddPrimes_odd hodd₁ hodd₂ hodd₃
  have h2 : IsUnit (2 : ZMod n) := (isUnit_two_zmod_iff_odd n).mpr hodd
  have hconn : (unitGraph (ZMod n)).Connected := connected_unitGraph_zmod_of_odd hodd
  have hdiam : (unitGraph (ZMod n)).diam ≤ 2 := diam_unitGraph_zmod_le_two_of_odd hodd
  have hchart := chartrand_edgeConnectivity (unitGraph (ZMod n)) hconn hdiam
  have hmin : (unitGraph (ZMod n)).minDegree = n.totient - 1 := by
    rw [minDegree_unitGraph_of_isUnit_two (R := ZMod n) h2,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  refine ⟨ZMod.card n, card_edgeFinset_unitGraph_zmod_of_odd hodd, ?_, hmin, ?_⟩
  · rw [hchart.1, hmin]
  · rw [hchart.2, hmin]

/-! ### Even Modulus `2 ^ m * p₁ ^ n₁ * p₂ ^ n₂` -/

/-- For primes `p₁, p₂`, `m ≥ 1`, and `n₁, n₂ : ℕ`,
`unitGraph (ZMod (2 ^ m * p₁ ^ n₁ * p₂ ^ n₂))` is connected with diameter at most `3`. -/
theorem unitGraph_twoPowTwoOddPrimes_connected_diam {p₁ p₂ m n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hm : 1 ≤ m) :
    let n := 2 ^ m * p₁ ^ n₁ * p₂ ^ n₂
    (unitGraph (ZMod n)).Connected ∧ (unitGraph (ZMod n)).diam ≤ 3 := by
  intro n
  have : NeZero n := ⟨Nat.mul_ne_zero
    (Nat.mul_ne_zero (pow_ne_zero m (by decide)) (pow_ne_zero n₁ hp₁.ne_zero))
    (pow_ne_zero n₂ hp₂.ne_zero)⟩
  have hev : Even n := twoPowTwoOddPrimes_even hm
  exact ⟨connected_unitGraph_zmod_of_even hev, diam_unitGraph_zmod_le_three_of_even hev⟩

/-- For distinct odd primes `p₁, p₂` and `m, n₁, n₂ ≥ 1`,
`unitGraph (ZMod (2 ^ m * p₁ ^ n₁ * p₂ ^ n₂))` has girth `4`. -/
theorem unitGraph_twoPowTwoOddPrimes_girth {p₁ p₂ m n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hodd₁ : Odd p₁) (hodd₂ : Odd p₂) (h₁₂ : p₁ ≠ p₂)
    (hm : 1 ≤ m) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    let n := 2 ^ m * p₁ ^ n₁ * p₂ ^ n₂
    (unitGraph (ZMod n)).girth = 4 := by
  intro n
  have hev : Even n := twoPowTwoOddPrimes_even hm
  have h4 : 4 ≤ n.totient :=
    twoPowTwoOddPrimes_four_le_totient hp₁ hp₂ hodd₁ hodd₂ h₁₂ hn₁ hn₂
  exact girth_unitGraph_zmod_eq_four_of_even_of_four_le_totient hev h4

/-- Vertex count, edge count, minimum degree, and edge connectivity of
`unitGraph (ZMod (2 ^ m * p₁ ^ n₁ * p₂ ^ n₂))` for primes `p₁, p₂`, `1 ≤ m`, and `n₁, n₂ : ℕ`.
-/
theorem unitGraph_twoPowTwoOddPrimes_card_edgeConnectivity {p₁ p₂ m n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hm : 1 ≤ m) :
    let n := 2 ^ m * p₁ ^ n₁ * p₂ ^ n₂
    let _ : NeZero n := ⟨Nat.mul_ne_zero
      (Nat.mul_ne_zero (pow_ne_zero m (by decide)) (pow_ne_zero n₁ hp₁.ne_zero))
      (pow_ne_zero n₂ hp₂.ne_zero)⟩
    Fintype.card (ZMod n) = n ∧
      (unitGraph (ZMod n)).edgeFinset.card = n * n.totient / 2 ∧
      (unitGraph (ZMod n)).edgeConnectivity = n.totient ∧
      (unitGraph (ZMod n)).minDegree = n.totient ∧
      (unitGraph (ZMod n)).edgeConnectivity.toNat = n.totient := by
  intro n instNZ
  have hn2 : 2 ≤ n := twoPowTwoOddPrimes_two_le hp₁ hp₂ hm
  have : Fact (1 < n) := ⟨hn2⟩
  have hev : Even n := twoPowTwoOddPrimes_even hm
  have hn2u : ¬ IsUnit (2 : ZMod n) :=
    mt (isUnit_two_zmod_iff_odd n).mp (Nat.not_odd_iff_even.mpr hev)
  have hconn : (unitGraph (ZMod n)).Connected := connected_unitGraph_zmod_of_even hev
  have hbip : (unitGraph (ZMod n)).IsBipartite := isBipartite_unitGraph_zmod_of_even hev
  have hdiam : (unitGraph (ZMod n)).diam ≤ 3 := diam_unitGraph_zmod_le_three_of_even hev
  have hpn := plesnikZnam_edgeConnectivity (unitGraph (ZMod n)) hconn hbip hdiam
  have hmin : (unitGraph (ZMod n)).minDegree = n.totient := by
    rw [minDegree_unitGraph_of_not_isUnit_two (R := ZMod n) hn2u,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  refine ⟨ZMod.card n, card_edgeFinset_unitGraph_zmod_of_even hev, ?_, hmin, ?_⟩
  · rw [hpn.1, hmin]
  · rw [hpn.2, hmin]

/-! ### Linear Codes and Dual Codes -/

/-- When `2 ∈ U(ℤ_n)` for `n = p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃` (`p₁, p₂, p₃` prime, `1 ≤ n₁`), the
binary incidence code of `unitGraph (ZMod n)` has parameters
`[(n - 1) * n.totient / 2, n - 1, n.totient - 1]₂`. -/
theorem incidenceCode_threePrimes_binary {p₁ p₂ p₃ n₁ n₂ n₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hn₁ : 1 ≤ n₁) :
    let n := p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃
    IsUnit (2 : ZMod n) →
      let _ : NeZero n := ⟨Nat.mul_ne_zero
        (Nat.mul_ne_zero (pow_ne_zero n₁ hp₁.ne_zero) (pow_ne_zero n₂ hp₂.ne_zero))
        (pow_ne_zero n₃ hp₃.ne_zero)⟩
      HasCodeParameters ((unitGraph (ZMod n)).incidenceCode (ZMod 2))
        ((n - 1) * n.totient / 2) (n - 1) (n.totient - 1) := by
  intro n h2 instNZ
  exact hasCodeParameters_unitGraph_zmod_binary_of_two_le
    (threePrimes_two_le hp₁ hp₂ hp₃ hn₁) h2

/-- When `2 ∉ U(ℤ_n)` for `n = p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃` (`p₁, p₂, p₃` prime), for any prime
`q`, the `q`-ary incidence code of `unitGraph (ZMod n)` has parameters
`[n * n.totient / 2, n - 1, n.totient]_q`. -/
theorem incidenceCode_threePrimes_qary {p₁ p₂ p₃ n₁ n₂ n₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) :
    let n := p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃
    ¬ IsUnit (2 : ZMod n) → ∀ (q : ℕ) [Fact q.Prime],
      let _ : NeZero n := ⟨Nat.mul_ne_zero
        (Nat.mul_ne_zero (pow_ne_zero n₁ hp₁.ne_zero) (pow_ne_zero n₂ hp₂.ne_zero))
        (pow_ne_zero n₃ hp₃.ne_zero)⟩
      HasCodeParameters ((unitGraph (ZMod n)).incidenceCode (ZMod q))
        (n * n.totient / 2) (n - 1) n.totient := by
  intro n h2 q _ instNZ
  exact hasCodeParameters_unitGraph_zmod_qary_of_not_isUnit_two h2 q

/-- For distinct odd primes `p₁, p₂, p₃` and `n₁, n₂, n₃ ≥ 1`, the Euclidean dual of the binary
incidence code of `unitGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃))` has parameters
`[(n - 1) * n.totient / 2, (n - 1) * (n.totient - 2) / 2, 3]₂`. -/
theorem dual_incidenceCode_threeOddPrimes_parameters {p₁ p₂ p₃ n₁ n₂ n₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (hodd₁ : Odd p₁) (hodd₂ : Odd p₂) (hodd₃ : Odd p₃)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hn₃ : 1 ≤ n₃) :
    let n := p₁ ^ n₁ * p₂ ^ n₂ * p₃ ^ n₃
    let _ : NeZero n := ⟨Nat.mul_ne_zero
      (Nat.mul_ne_zero (pow_ne_zero n₁ hp₁.ne_zero) (pow_ne_zero n₂ hp₂.ne_zero))
      (pow_ne_zero n₃ hp₃.ne_zero)⟩
    HasCodeParameters ((unitGraph (ZMod n)).incidenceCode (ZMod 2)).euclideanDual
      ((n - 1) * n.totient / 2) ((n - 1) * (n.totient - 2) / 2) 3 := by
  intro n instNZ
  have hodd : Odd n := threeOddPrimes_odd hodd₁ hodd₂ hodd₃
  have h2 : IsUnit (2 : ZMod n) := (isUnit_two_zmod_iff_odd n).mpr hodd
  have hprimal := incidenceCode_threePrimes_binary hp₁ hp₂ hp₃ hn₁ h2
  have hdual_dim :
      Module.finrank (ZMod 2) ((unitGraph (ZMod n)).incidenceCode (ZMod 2)).euclideanDual =
        (n - 1) * (n.totient - 2) / 2 := by
    rw [dual_finrank_eq, hprimal.1, hprimal.2.1]
    exact nat_dual_dim_odd hodd
      (threeOddPrimes_two_le_totient hp₁ hp₂ hp₃ hodd₁ h₁₂ h₁₃ hn₁)
  have hgirth : (unitGraph (ZMod n)).girth = 3 :=
    unitGraph_threeOddPrimes_girth hp₁ hp₂ hp₃ hodd₁ hodd₂ hodd₃ hn₁ hn₂ hn₃
  have hcyc : ¬ (unitGraph (ZMod n)).IsAcyclic := fun hacyc ↦ by
    have h0 := hacyc.girth_eq_zero
    omega
  have hdist := dual_incidenceCode_hammingMinDist (unitGraph (ZMod n)) hcyc 2 (Or.inl rfl)
  rw [hgirth] at hdist
  exact ⟨hprimal.1, hdual_dim, hdist⟩

/-- For distinct odd primes `p₁, p₂`, `m, n₁, n₂ ≥ 1`, and any prime `q`, the Euclidean dual of the
`q`-ary incidence code of `unitGraph (ZMod (2 ^ m * p₁ ^ n₁ * p₂ ^ n₂))` has parameters
`[n * n.totient / 2, (n * (n.totient - 2) + 2) / 2, 4]_q`. -/
theorem dual_incidenceCode_twoPowTwoOddPrimes_parameters {p₁ p₂ m n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hodd₁ : Odd p₁) (hodd₂ : Odd p₂)
    (h₁₂ : p₁ ≠ p₂) (hm : 1 ≤ m) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (q : ℕ) [Fact q.Prime] :
    let n := 2 ^ m * p₁ ^ n₁ * p₂ ^ n₂
    let _ : NeZero n := ⟨Nat.mul_ne_zero
      (Nat.mul_ne_zero (pow_ne_zero m (by decide)) (pow_ne_zero n₁ hp₁.ne_zero))
      (pow_ne_zero n₂ hp₂.ne_zero)⟩
    HasCodeParameters ((unitGraph (ZMod n)).incidenceCode (ZMod q)).euclideanDual
      (n * n.totient / 2) ((n * (n.totient - 2) + 2) / 2) 4 := by
  intro n instNZ
  have hn2 : 2 ≤ n := twoPowTwoOddPrimes_two_le hp₁ hp₂ hm
  have hev : Even n := twoPowTwoOddPrimes_even hm
  have hn2u : ¬ IsUnit (2 : ZMod n) :=
    mt (isUnit_two_zmod_iff_odd n).mp (Nat.not_odd_iff_even.mpr hev)
  have hprimal := hasCodeParameters_unitGraph_zmod_qary_of_not_isUnit_two hn2u q
  have h4tot : 4 ≤ n.totient :=
    twoPowTwoOddPrimes_four_le_totient hp₁ hp₂ hodd₁ hodd₂ h₁₂ hn₁ hn₂
  have hdual_dim :
      Module.finrank (ZMod q) ((unitGraph (ZMod n)).incidenceCode (ZMod q)).euclideanDual =
        (n * (n.totient - 2) + 2) / 2 := by
    rw [dual_finrank_eq, hprimal.1, hprimal.2.1]
    exact nat_dual_dim_even (by omega) hev (by omega)
  have hgirth : (unitGraph (ZMod n)).girth = 4 :=
    unitGraph_twoPowTwoOddPrimes_girth hp₁ hp₂ hodd₁ hodd₂ h₁₂ hm hn₁ hn₂
  have hcyc : ¬ (unitGraph (ZMod n)).IsAcyclic := fun hacyc ↦ by
    have h0 := hacyc.girth_eq_zero
    omega
  have heven_girth : Even (unitGraph (ZMod n)).girth := by
    rw [hgirth]
    decide
  have hdist := dual_incidenceCode_hammingMinDist (unitGraph (ZMod n)) hcyc q (Or.inr heven_girth)
  rw [hgirth] at hdist
  exact ⟨hprimal.1, hdual_dim, hdist⟩

/-! ### General Edge-Count Theorem and Conjectures I & II -/

/-- General edge-count theorem, Part 1: for every `n ≥ 1`, if `2 ∈ U(ℤ_n)`, then
`unitGraph (ZMod n)` has `(n - 1) * n.totient / 2` edges. -/
theorem unitGraph_zmod_card_edges_of_isUnit_two {n : ℕ} (hn : 1 ≤ n)
    (h2 : IsUnit (2 : ZMod n)) :
    let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
    (unitGraph (ZMod n)).edgeFinset.card = (n - 1) * n.totient / 2 := by
  intro instNZ
  exact card_edgeFinset_unitGraph_zmod_of_odd ((isUnit_two_zmod_iff_odd n).mp h2)

/-- General edge-count theorem, Part 2: for every `n ≥ 1`, if `2 ∉ U(ℤ_n)`, then
`unitGraph (ZMod n)` has `n * n.totient / 2` edges. -/
theorem unitGraph_zmod_card_edges_of_not_isUnit_two {n : ℕ} (hn : 1 ≤ n)
    (h2 : ¬ IsUnit (2 : ZMod n)) :
    let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
    (unitGraph (ZMod n)).edgeFinset.card = n * n.totient / 2 := by
  intro instNZ
  have hev : Even n := Nat.not_odd_iff_even.mp (mt (isUnit_two_zmod_iff_odd n).mpr h2)
  exact card_edgeFinset_unitGraph_zmod_of_even hev

/-- Conjecture I (proved unconditionally for every `n ≥ 1`): `unitGraph (ZMod n)` is connected,
has diameter at most `2` when `2 ∈ U(ℤ_n)`, and has diameter at most `3` when `2 ∉ U(ℤ_n)`. -/
theorem conjectureI_unitGraph_zmod {n : ℕ} (hn : 1 ≤ n) :
    (unitGraph (ZMod n)).Connected ∧
      (IsUnit (2 : ZMod n) → (unitGraph (ZMod n)).diam ≤ 2) ∧
      (¬ IsUnit (2 : ZMod n) → (unitGraph (ZMod n)).diam ≤ 3) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  by_cases h2 : IsUnit (2 : ZMod n)
  · have hodd : Odd n := (isUnit_two_zmod_iff_odd n).mp h2
    refine ⟨connected_unitGraph_zmod_of_odd hodd,
      fun _ ↦ diam_unitGraph_zmod_le_two_of_odd hodd, ?_⟩
    intro hn2
    exact False.elim (hn2 h2)
  · have hev : Even n := Nat.not_odd_iff_even.mp (mt (isUnit_two_zmod_iff_odd n).mpr h2)
    refine ⟨connected_unitGraph_zmod_of_even hev, ?_,
      fun _ ↦ diam_unitGraph_zmod_le_three_of_even hev⟩
    intro hu2
    exact False.elim (h2 hu2)

/-- Conjecture II, Part 1 (proved unconditionally for every `n ≥ 1`): if `2 ∈ U(ℤ_n)`, then the
binary incidence code of `unitGraph (ZMod n)` has parameters
`[(n - 1) * n.totient / 2, n - 1, n.totient - 1]₂`. -/
theorem conjectureII_unitGraph_zmod_binary {n : ℕ} (hn : 1 ≤ n)
    (h2 : IsUnit (2 : ZMod n)) :
    let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
    HasCodeParameters ((unitGraph (ZMod n)).incidenceCode (ZMod 2))
      ((n - 1) * n.totient / 2) (n - 1) (n.totient - 1) := by
  intro instNZ
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hedge_empty : (unitGraph (ZMod 1)).edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_edgeFinset, unitGraph_of_subsingleton, edgeSet_bot] at he
      exact he
    have hcard : Fintype.card ((unitGraph (ZMod 1)).edgeFinset) = 0 := by
      rw [Fintype.card_coe, hedge_empty, Finset.card_empty]
    have hempty : IsEmpty ((unitGraph (ZMod 1)).edgeFinset) := Fintype.card_eq_zero_iff.mp hcard
    have hsub : Subsingleton ((unitGraph (ZMod 1)).edgeFinset → ZMod 2) :=
      ⟨fun f g ↦ funext fun e ↦ hempty.elim e⟩
    have hbot : (unitGraph (ZMod 1)).incidenceCode (ZMod 2) = ⊥ :=
      Submodule.eq_bot_of_subsingleton
    have hdim : Module.finrank (ZMod 2) ((unitGraph (ZMod 1)).incidenceCode (ZMod 2)) = 0 := by
      rw [hbot, finrank_bot]
    have hdist :
        (((unitGraph (ZMod 1)).incidenceCode (ZMod 2) :
          Set ((unitGraph (ZMod 1)).edgeFinset → ZMod 2)).hammingMinDist) = 0 := by
      rw [hbot, Submodule.bot_coe, Set.hammingMinDist_singleton]
    simpa using (⟨hcard, hdim, hdist⟩ :
      HasCodeParameters ((unitGraph (ZMod 1)).incidenceCode (ZMod 2)) 0 0 0)
  · exact hasCodeParameters_unitGraph_zmod_binary_of_two_le hn2 h2

/-- Conjecture II, Part 2 (proved unconditionally for every `n ≥ 1`): if `2 ∉ U(ℤ_n)`, then for any
prime `q`, the `q`-ary incidence code of `unitGraph (ZMod n)` has parameters
`[n * n.totient / 2, n - 1, n.totient]_q`. -/
theorem conjectureII_unitGraph_zmod_qary {n : ℕ} (hn : 1 ≤ n)
    (h2 : ¬ IsUnit (2 : ZMod n)) (q : ℕ) [Fact q.Prime] :
    let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
    HasCodeParameters ((unitGraph (ZMod n)).incidenceCode (ZMod q))
      (n * n.totient / 2) (n - 1) n.totient := by
  intro instNZ
  exact hasCodeParameters_unitGraph_zmod_qary_of_not_isUnit_two h2 q

end Papers.arxiv_2307_05169
