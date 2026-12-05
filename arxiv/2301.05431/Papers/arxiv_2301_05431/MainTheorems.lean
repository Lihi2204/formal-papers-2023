module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Kızıldere Mutlu, Maohua Le, Gökhan
   Soydan, "An elementary approach to the generalized Ramanujan-Nagell equation",
   arXiv:2301.05431, https://arxiv.org/abs/2301.05431. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_05431/README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Pell
public import Papers.arxiv_2301_05431.Defs
public import Papers.arxiv_2301_05431.Density

import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Papers.arxiv_2301_05431.Application736
import Papers.arxiv_2301_05431.EvenExponent
import Papers.arxiv_2301_05431.ExponentialPell
import Papers.arxiv_2301_05431.PolyBounds
import Papers.arxiv_2301_05431.PolyEquations

/-!
# Main Theorems and Unconditional Section 4 Results for `arXiv:2301.05431`

This module proves Theorems 1.1, 1.2, and 1.3 (–), the
asymptotic-density bridge showing that almost all parameters `k` are eliminated by Theorem 1.1,
and the unconditional forms of the Section 4 equations `eq.4.1` and `eq.4.2` for `k = 736`.

## Main declarations

- `Papers.arxiv_2301_05431.theorem1_1`, `Papers.arxiv_2301_05431.theorem1_1_int`:
  if `2 * k - 1` has a divisor `d ≡ ±3 (mod 8)`, then `x^2 + (2k - 1)^y = k^z` has no
  positive integer solutions with `y ∈ {3, 5}`.
- `Papers.arxiv_2301_05431.density_theorem1_1_eliminated`: the asymptotic density of
  `1 ≤ k ≤ N` eliminated by Theorem 1.1 (hence having no `y ∈ {3, 5}` solutions) is `1`
  (`main.tex:84-88`).
- `Papers.arxiv_2301_05431.theorem1_2`: if `k > 1` is a square, then `x^2 + (2k - 1)^y = k^z`
  has no positive integer solutions with `y ∈ {3, 5}`, proved for all
  `k > 1` without the small-`k` proof gap in `main.tex:389-400`.
- `Papers.arxiv_2301_05431.theorem1_3`: if `k > 1` is nonsquare, every positive solution with
  `y ∈ {3, 5}` has odd `z` and admits the Pell factorization modulo `h⁺(4k)`.
- `Papers.arxiv_2301_05431.eq4_1_no_sol`, `Papers.arxiv_2301_05431.eq4_2_no_sol`,
  `Papers.arxiv_2301_05431.not_isSol_736`: unconditional nonexistence for `k = 736`,
  `y ∈ {3, 5}`.
- `Papers.arxiv_2301_05431.small_base_bound_gap_witnesses`: concrete witnesses for the
  small-base bound gaps in the proofs of  and .

## Source correspondence

- `main.tex` lines 80–113 and 352–484 (–
  , , , `arXiv:2301.05431`).
-/

public section

namespace Papers.arxiv_2301_05431

section Theorem11

/-- **Theorem 1.1**: if `k > 1` and `2 * k - 1` has a divisor
`d ≡ ±3 (mod 8)`, then $x^2 + (2k - 1)^y = k^z$ has no positive integer solutions with
`y ∈ {3, 5}`. -/
theorem theorem1_1 {k : ℕ} (hk : 1 < k) (hd : hasDivModThreeOrFive k) {x y z : ℕ}
    (hy : y = 3 ∨ y = 5) : ¬ IsSol k x y z := by
  intro hsol
  have hz_odd : Odd z := lemma2_4 hk hsol hy
  rcases (isSol_iff_nat hk).mp hsol with ⟨hx, _, _, heq⟩
  rcases hasDivModThreeOrFive_iff.mp hd with ⟨d, hd_dvd, hmod⟩
  have hd_odd : Odd d := by
    rw [Nat.odd_iff]
    omega
  have hd_ne : d ≠ 0 := by omega
  have hcop_kd : Nat.Coprime k d := by
    refine Nat.coprime_of_dvd' fun p _ hpk hpd ↦ ?_
    have hp2k : p ∣ 2 * k - 1 := hpd.trans hd_dvd
    have hp1 : p ∣ 2 * k - (2 * k - 1) := Nat.dvd_sub (dvd_mul_of_dvd_right hpk 2) hp2k
    have heq1 : 2 * k - (2 * k - 1) = 1 := by omega
    rwa [heq1] at hp1
  have hcop_xd : Nat.Coprime x d := by
    refine Nat.coprime_of_dvd' fun p hp hpx hpd ↦ ?_
    have hp2k : p ∣ 2 * k - 1 := hpd.trans hd_dvd
    have hpy : p ∣ (2 * k - 1) ^ y :=
      hp2k.trans (dvd_pow_self _ (by rcases hy with rfl | rfl <;> decide))
    have hpx2 : p ∣ x ^ 2 := hpx.trans (dvd_pow_self x two_ne_zero)
    have hpkz : p ∣ k ^ z := heq ▸ dvd_add hpx2 hpy
    exact hcop_kd ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpkz) hpd
  have hmod_eq : ((k : ℤ) ^ z) % (d : ℤ) = ((x : ℤ) ^ 2) % (d : ℤ) := by
    have hpow_dvd : d ∣ (2 * k - 1) ^ y :=
      hd_dvd.trans (dvd_pow_self _ (by rcases hy with rfl | rfl <;> decide))
    obtain ⟨q, hq⟩ := hpow_dvd
    have hnat : k ^ z = x ^ 2 + d * q := by linarith
    have hint : (k : ℤ) ^ z = (x : ℤ) ^ 2 + (d : ℤ) * (q : ℤ) := by exact_mod_cast hnat
    rw [hint, add_comm, Int.mul_add_emod_self_left]
  have hjac_kz_x2 : jacobiSym ((k : ℤ) ^ z) d = jacobiSym ((x : ℤ) ^ 2) d :=
    jacobiSym.mod_left' hmod_eq
  have hjac_x2 : jacobiSym ((x : ℤ) ^ 2) d = 1 := by
    apply jacobiSym.sq_one'
    simpa [Int.gcd_natCast_natCast] using hcop_xd
  have hjac_kz : jacobiSym ((k : ℤ) ^ z) d = jacobiSym (k : ℤ) d := by
    rcases hz_odd with ⟨m, rfl⟩
    rw [pow_add, pow_one, mul_comm 2 m, pow_mul, jacobiSym.mul_left]
    have hcop_km : ((k : ℤ) ^ m).gcd d = 1 := by
      rw [← Nat.cast_pow, Int.gcd_natCast_natCast]
      exact (hcop_kd.pow_left m).gcd_eq_one
    rw [jacobiSym.sq_one' hcop_km, one_mul]
  have hjac_k_4k : jacobiSym (k : ℤ) d = jacobiSym (4 * (k : ℤ)) d := by
    rw [jacobiSym.mul_left, jacobiSym.at_four hd_odd, one_mul]
  have hjac_4k_2 : jacobiSym (4 * (k : ℤ)) d = jacobiSym (2 : ℤ) d := by
    apply jacobiSym.mod_left'
    obtain ⟨q, hq⟩ := hd_dvd
    have hq_z : 2 * (k : ℤ) - 1 = (d : ℤ) * (q : ℤ) := by
      have : ((2 * k - 1 : ℕ) : ℤ) = (d : ℤ) * (q : ℤ) := by exact_mod_cast hq
      omega
    have heq4k : 4 * (k : ℤ) = (d : ℤ) * (2 * (q : ℤ)) + 2 := by linarith
    rw [heq4k, Int.mul_add_emod_self_left]
  have hjac_2 : jacobiSym (2 : ℤ) d = -1 := by
    rw [jacobiSym.at_two hd_odd]
    have hd_mod : (d : ZMod 8) = ((d % 8 : ℕ) : ZMod 8) := by
      rw [← ZMod.natCast_mod]
    rw [hd_mod]
    rcases hmod with h3 | h5
    · rw [h3]; decide
    · rw [h5]; decide
  have h1 : (1 : ℤ) = -1 := by
    calc (1 : ℤ)
        = jacobiSym ((x : ℤ) ^ 2) d := hjac_x2.symm
      _ = jacobiSym ((k : ℤ) ^ z) d := hjac_kz_x2.symm
      _ = jacobiSym (k : ℤ) d := hjac_kz
      _ = jacobiSym (4 * (k : ℤ)) d := hjac_k_4k
      _ = jacobiSym (2 : ℤ) d := hjac_4k_2
      _ = -1 := hjac_2
  omega

/-- Integer-divisor form of **Theorem 1.1**. -/
theorem theorem1_1_int {k : ℕ} (hk : 1 < k) {d : ℤ} (hd : d ∣ 2 * (k : ℤ) - 1)
    (hmod : d ≡ 3 [ZMOD 8] ∨ d ≡ -3 [ZMOD 8]) {x y z : ℕ} (hy : y = 3 ∨ y = 5) :
    ¬ IsSol k x y z :=
  theorem1_1 hk ((hasDivModThreeOrFive_iff_int (by omega)).mpr ⟨d, hd, hmod⟩) hy

/-- Asymptotic density bridge for Theorem 1.1 (`main.tex:84-88`): almost all positive integers
`k` satisfy the hypothesis of `theorem1_1` and thus admit no positive solution `(x, y, z)` to
$x^2 + (2k - 1)^y = k^z$ with `y ∈ {3, 5}`. -/
theorem density_theorem1_1_eliminated :
    (∀ N : ℕ, exceptionalCount N ≤
      Set.ncard
        {k ∈ Set.Icc (1 : ℕ) N | 1 < k ∧ ∀ x y z : ℕ, y = 3 ∨ y = 5 → ¬ IsSol k x y z}) ∧
      Filter.Tendsto
        (fun N : ℕ ↦
          (Set.ncard
            {k ∈ Set.Icc (1 : ℕ) N | 1 < k ∧ ∀ x y z : ℕ, y = 3 ∨ y = 5 → ¬ IsSol k x y z} : ℝ) /
            (N : ℝ))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun N : ℕ ↦ (exceptionalCount N : ℝ) / (N : ℝ)) Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun P : ℕ ↦
          1 - ∏ p ∈ (Finset.Icc 1 P).filter (fun p ↦ p.Prime ∧ (p % 8 = 3 ∨ p % 8 = 5)),
            (1 - (1 : ℝ) / p))
        Filter.atTop (nhds 1) := by
  have hfin_icc : ∀ N : ℕ, (Set.Icc (1 : ℕ) N).Finite := fun N ↦ Set.finite_Icc 1 N
  have hsub : ∀ N : ℕ,
      {k ∈ Set.Icc (1 : ℕ) N | 1 < k ∧ ∀ x y z : ℕ, y = 3 ∨ y = 5 → ¬ IsSol k x y z} ⊆
        Set.Icc (1 : ℕ) N :=
    fun N ↦ Set.sep_subset _ _
  have hfin : ∀ N : ℕ,
      {k ∈ Set.Icc (1 : ℕ) N | 1 < k ∧ ∀ x y z : ℕ, y = 3 ∨ y = 5 → ¬ IsSol k x y z}.Finite :=
    fun N ↦ (hfin_icc N).subset (hsub N)
  have hle : ∀ N : ℕ, exceptionalCount N ≤
      Set.ncard
        {k ∈ Set.Icc (1 : ℕ) N | 1 < k ∧ ∀ x y z : ℕ, y = 3 ∨ y = 5 → ¬ IsSol k x y z} := by
    intro N
    rw [exceptionalCount_def, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun k hk ↦ ?_) (hfin N)
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
    have hk_ne1 : k ≠ 1 := by
      rintro rfl
      exact not_hasDivModThreeOrFive_one hk.2
    have hk1 : 1 < k := by omega
    refine ⟨hk.1, hk1, fun x y z hy ↦ theorem1_1 hk1 hk.2 hy⟩
  have htend : Filter.Tendsto
      (fun N : ℕ ↦
        (Set.ncard
          {k ∈ Set.Icc (1 : ℕ) N | 1 < k ∧ ∀ x y z : ℕ, y = 3 ∨ y = 5 → ¬ IsSol k x y z} : ℝ) /
          (N : ℝ))
      Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_exceptionalCount_div_one
      tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle N) hNr.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [div_le_one hNr]
      have hcard :
          Set.ncard
            {k ∈ Set.Icc (1 : ℕ) N | 1 < k ∧ ∀ x y z : ℕ, y = 3 ∨ y = 5 → ¬ IsSol k x y z} ≤
              N := by
        calc Set.ncard
              {k ∈ Set.Icc (1 : ℕ) N | 1 < k ∧ ∀ x y z : ℕ, y = 3 ∨ y = 5 → ¬ IsSol k x y z}
            ≤ Set.ncard (Set.Icc (1 : ℕ) N) := Set.ncard_le_ncard (hsub N) (hfin_icc N)
          _ = N := by
              rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
              omega
      exact_mod_cast hcard
  exact ⟨hle, htend, exceptionalCount_ratio_tendsto_euler⟩

end Theorem11

section Theorem12

private lemma coprime_sq_two_mul_sq_sub_one {l : ℕ} (hl : 1 < l) :
    Nat.Coprime (l ^ 2) (2 * l ^ 2 - 1) := by
  refine Nat.coprime_of_dvd' fun p _ hpl hp2 ↦ ?_
  have hl2 : 1 ≤ l ^ 2 := by nlinarith
  have hp1 : p ∣ 2 * l ^ 2 - (2 * l ^ 2 - 1) := Nat.dvd_sub (dvd_mul_of_dvd_right hpl 2) hp2
  have h1 : 2 * l ^ 2 - (2 * l ^ 2 - 1) = 1 := by omega
  rwa [h1] at hp1

private lemma int_odd_pow_nonpos' {a : ℤ} {n : ℕ} (hn : Odd n) (ha : a ≤ 0) : a ^ n ≤ 0 := by
  rcases hn with ⟨m, rfl⟩
  rw [pow_add, pow_one, mul_comm 2 m, pow_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ha

private lemma factor_sq_sub_pow {l x y z : ℕ} (hl : 1 < l) (hx : 0 < x)
    (hy : Odd y) (hy_pos : 0 < y) (heq : x ^ 2 + (2 * l ^ 2 - 1) ^ y = l ^ (2 * z)) :
    ∃ f g : ℕ, 0 < g ∧ g < f ∧ f * g = 2 * l ^ 2 - 1 ∧ Nat.Coprime f g ∧ Odd (f * g) ∧
      2 * l ^ z = f ^ y + g ^ y := by
  have hl2 : 1 ≤ l ^ 2 := by nlinarith
  have hsq : l ^ (2 * z) = (l ^ z) ^ 2 := by rw [mul_comm 2 z, pow_mul]
  have hsub_pos : 0 < 2 * l ^ 2 - 1 := by omega
  have hpow_pos : 0 < (2 * l ^ 2 - 1) ^ y := pow_pos hsub_pos y
  have hx_lt : x < l ^ z := by
    apply lt_of_pow_lt_pow_left' 2
    omega
  set A : ℕ := l ^ z + x
  set B : ℕ := l ^ z - x
  have hB_pos : 0 < B := by dsimp only [B]; omega
  have hBA : B < A := by dsimp only [A, B]; omega
  have hsum : A + B = 2 * l ^ z := by dsimp only [A, B]; omega
  have hmul : A * B = (2 * l ^ 2 - 1) ^ y := by
    have heq' : x ^ 2 + (2 * l ^ 2 - 1) ^ y = (l ^ z) ^ 2 := by rw [← hsq]; exact heq
    have hmul_z : (A : ℤ) * (B : ℤ) = ((2 * l ^ 2 - 1 : ℕ) : ℤ) ^ y := by
      dsimp only [A, B]
      have hz : ((x ^ 2 + (2 * l ^ 2 - 1) ^ y : ℕ) : ℤ) = (((l ^ z) ^ 2 : ℕ) : ℤ) := by
        exact_mod_cast heq'
      zify [le_of_lt hx_lt, show 1 ≤ 2 * l ^ 2 by nlinarith] at hz ⊢
      nlinarith
    exact_mod_cast hmul_z
  have hodd_d : Odd (2 * l ^ 2 - 1) := ⟨l ^ 2 - 1, by omega⟩
  have hcop_l : Nat.Coprime (l ^ 2) (2 * l ^ 2 - 1) := coprime_sq_two_mul_sq_sub_one hl
  have hcop_AB : Nat.Coprime A B := by
    refine Nat.coprime_of_dvd' fun p hp hpA hpB ↦ ?_
    have hp_sum : p ∣ 2 * l ^ z := hsum ▸ dvd_add hpA hpB
    have hp_prod : p ∣ (2 * l ^ 2 - 1) ^ y := hmul ▸ dvd_mul_of_dvd_left hpA B
    have hp_d : p ∣ 2 * l ^ 2 - 1 := hp.dvd_of_dvd_pow hp_prod
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd_d) (even_iff_two_dvd.mpr hp_d)
    have hp_lz : p ∣ l ^ z := by
      rcases (Nat.Prime.dvd_mul hp).mp hp_sum with hp2 | hplz
      · have : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one
        exact absurd this hp_ne2
      · exact hplz
    have hp_l : p ∣ l := hp.dvd_of_dvd_pow hp_lz
    exact hcop_l ▸ Nat.dvd_gcd (hp_l.trans (dvd_pow_self l two_ne_zero)) hp_d
  have hcop_z : IsCoprime (A : ℤ) (B : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_AB
  have hmul_z : (A : ℤ) * (B : ℤ) = ((2 * l ^ 2 - 1 : ℕ) : ℤ) ^ y := by exact_mod_cast hmul
  obtain ⟨⟨fz, hfz⟩, ⟨gz, hgz⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd hcop_z hy hmul_z
  have hfz_pos : 0 < fz := by
    by_contra hle
    have hpow_le := int_odd_pow_nonpos' hy (not_lt.mp hle)
    have hA_pos : (0 : ℤ) < (A : ℤ) := by positivity
    linarith
  have hgz_pos : 0 < gz := by
    by_contra hle
    have hpow_le := int_odd_pow_nonpos' hy (not_lt.mp hle)
    have hB_pos_z : (0 : ℤ) < (B : ℤ) := Int.natCast_pos.mpr hB_pos
    linarith
  set f : ℕ := fz.toNat
  set g : ℕ := gz.toNat
  have hf_eq : A = f ^ y := by
    have hz : (A : ℤ) = ((f ^ y : ℕ) : ℤ) := by
      rw [hfz]
      push_cast
      rw [Int.toNat_of_nonneg hfz_pos.le]
    exact_mod_cast hz
  have hg_eq : B = g ^ y := by
    have hz : (B : ℤ) = ((g ^ y : ℕ) : ℤ) := by
      rw [hgz]
      push_cast
      rw [Int.toNat_of_nonneg hgz_pos.le]
    exact_mod_cast hz
  have hg_pos : 0 < g := by
    by_contra h0
    have : g = 0 := by omega
    rw [this, zero_pow hy_pos.ne'] at hg_eq
    omega
  have hg_lt_f : g < f := by
    apply lt_of_pow_lt_pow_left' y
    rw [← hg_eq, ← hf_eq]
    exact hBA
  have hfg_mul : f * g = 2 * l ^ 2 - 1 := by
    apply Nat.pow_left_injective hy_pos.ne'
    dsimp only
    rw [mul_pow, ← hf_eq, ← hg_eq, hmul]
  have hcop_fg : Nat.Coprime f g :=
    (hcop_AB.coprime_dvd_left (hf_eq ▸ dvd_pow_self f hy_pos.ne')).coprime_dvd_right
      (hg_eq ▸ dvd_pow_self g hy_pos.ne')
  refine ⟨f, g, hg_pos, hg_lt_f, hfg_mul, hcop_fg, hfg_mul ▸ hodd_d, ?_⟩
  rw [← hsum, hf_eq, hg_eq]

private lemma theorem1_2_y3 {l x z : ℕ} (hl : 1 < l) (hx : 0 < x) (hz : 0 < z)
    (hz_odd : Odd z) (heq : x ^ 2 + (2 * l ^ 2 - 1) ^ 3 = l ^ (2 * z)) : False := by
  have hl2 : 1 < l ^ 2 := by nlinarith
  have hpow_gt : l ^ 6 < (2 * l ^ 2 - 1) ^ 3 := by
    have hlt : l ^ 2 < 2 * l ^ 2 - 1 := by omega
    calc l ^ 6 = (l ^ 2) ^ 3 := by ring
      _ < (2 * l ^ 2 - 1) ^ 3 := Nat.pow_lt_pow_left hlt (by decide)
  have hz_gt3 : 3 < z := by
    have hlt_pow : l ^ (2 * 3) < l ^ (2 * z) := by
      calc l ^ (2 * 3) = l ^ 6 := rfl
        _ < (2 * l ^ 2 - 1) ^ 3 := hpow_gt
        _ ≤ l ^ (2 * z) := by omega
    have hlt_exp : 2 * 3 < 2 * z := (Nat.pow_lt_pow_iff_right hl).mp hlt_pow
    omega
  obtain ⟨f, g, hg_pos, hg_lt_f, hfg_mul, _, hodd_fg, hsum⟩ :=
    factor_sq_sub_pow hl hx (by decide) (by decide) heq
  by_cases hg1 : g = 1
  · subst hg1
    rw [mul_one] at hfg_mul
    subst hfg_mul
    have hz_eq : 2 * (l : ℤ) ^ z =
        2 * (l : ℤ) ^ 2 * (4 * (l : ℤ) ^ 4 - 6 * (l : ℤ) ^ 2 + 3) := by
      have hnat : ((2 * l ^ z : ℕ) : ℤ) = (((2 * l ^ 2 - 1) ^ 3 + 1 ^ 3 : ℕ) : ℤ) := by
        exact_mod_cast hsum
      zify [show 1 ≤ 2 * l ^ 2 by nlinarith] at hnat
      rw [hnat]
      ring
    have hpow_split : (l : ℤ) ^ z = (l : ℤ) ^ 2 * ((l : ℤ) ^ 2 * (l : ℤ) ^ (z - 4)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hcancel : (l : ℤ) ^ z = (l : ℤ) ^ 2 * (4 * (l : ℤ) ^ 4 - 6 * (l : ℤ) ^ 2 + 3) := by
      rw [mul_assoc] at hz_eq
      exact mul_left_cancel₀ (by norm_num) hz_eq
    rw [hpow_split] at hcancel
    have hl2_ne : (l : ℤ) ^ 2 ≠ 0 := by positivity
    have hcancel' := mul_left_cancel₀ hl2_ne hcancel
    have hdiv3 : (l : ℤ) ^ 2 * ((l : ℤ) ^ (z - 4) - (4 * (l : ℤ) ^ 2 - 6)) = 3 := by
      linear_combination hcancel'
    have hdvd3 : l ^ 2 ∣ 3 := by
      exact Int.ofNat_dvd.mp ⟨(l : ℤ) ^ (z - 4) - (4 * (l : ℤ) ^ 2 - 6), hdiv3.symm⟩
    have hle3 : l ^ 2 ≤ 3 := Nat.le_of_dvd (by decide) hdvd3
    nlinarith
  · have hodd_g : Odd g := (Nat.odd_mul.mp hodd_fg).2
    have hg_ge3 : 3 ≤ g := by
      rcases hodd_g with ⟨t, rfl⟩
      omega
    have hf_lt : f < l ^ 2 := by
      have h3f : 3 * f ≤ f * g := by nlinarith
      omega
    have hg_lt : g < l ^ 2 := lt_trans hg_lt_f hf_lt
    have hf3 : f ^ 3 < (l ^ 2) ^ 3 := Nat.pow_lt_pow_left hf_lt (by decide)
    have hg3 : g ^ 3 < (l ^ 2) ^ 3 := Nat.pow_lt_pow_left hg_lt (by decide)
    have hz_lt6 : z < 6 := by
      have hlt_pow : l ^ z < l ^ 6 := by
        calc l ^ z < (l ^ 2) ^ 3 := by omega
          _ = l ^ 6 := by ring
      exact (Nat.pow_lt_pow_iff_right hl).mp hlt_pow
    have hz5 : z = 5 := by
      rcases hz_odd with ⟨m, rfl⟩
      omega
    subst hz5
    refine eq2_19_no_sol (X := x) (Y := l) hx (by omega) ?_
    have hz_int : ((x ^ 2 + (2 * l ^ 2 - 1) ^ 3 : ℕ) : ℤ) = ((l ^ 10 : ℕ) : ℤ) := by
      exact_mod_cast heq
    zify [show 1 ≤ 2 * l ^ 2 by nlinarith] at hz_int
    have hid : (l : ℤ) ^ 10 - (2 * (l : ℤ) ^ 2 - 1) ^ 3 =
        (l : ℤ) ^ 10 - 8 * (l : ℤ) ^ 6 + 12 * (l : ℤ) ^ 4 - 6 * (l : ℤ) ^ 2 + 1 := by ring
    linarith

private lemma theorem1_2_y5 {l x z : ℕ} (hl : 1 < l) (hx : 0 < x) (hz : 0 < z)
    (hz_odd : Odd z) (heq : x ^ 2 + (2 * l ^ 2 - 1) ^ 5 = l ^ (2 * z)) : False := by
  have hl2 : 1 < l ^ 2 := by nlinarith
  have hpow_gt : l ^ 10 < (2 * l ^ 2 - 1) ^ 5 := by
    have hlt : l ^ 2 < 2 * l ^ 2 - 1 := by omega
    calc l ^ 10 = (l ^ 2) ^ 5 := by ring
      _ < (2 * l ^ 2 - 1) ^ 5 := Nat.pow_lt_pow_left hlt (by decide)
  have hz_gt5 : 5 < z := by
    have hlt_pow : l ^ (2 * 5) < l ^ (2 * z) := by
      calc l ^ (2 * 5) = l ^ 10 := rfl
        _ < (2 * l ^ 2 - 1) ^ 5 := hpow_gt
        _ ≤ l ^ (2 * z) := by omega
    have hlt_exp : 2 * 5 < 2 * z := (Nat.pow_lt_pow_iff_right hl).mp hlt_pow
    omega
  obtain ⟨f, g, hg_pos, hg_lt_f, hfg_mul, _, hodd_fg, hsum⟩ :=
    factor_sq_sub_pow hl hx (by decide) (by decide) heq
  by_cases hg1 : g = 1
  · subst hg1
    rw [mul_one] at hfg_mul
    subst hfg_mul
    have hz_eq : 2 * (l : ℤ) ^ z =
        2 * (l : ℤ) ^ 2 *
          (16 * (l : ℤ) ^ 8 - 40 * (l : ℤ) ^ 6 + 40 * (l : ℤ) ^ 4 - 20 * (l : ℤ) ^ 2 + 5) := by
      have hnat : ((2 * l ^ z : ℕ) : ℤ) = (((2 * l ^ 2 - 1) ^ 5 + 1 ^ 5 : ℕ) : ℤ) := by
        exact_mod_cast hsum
      zify [show 1 ≤ 2 * l ^ 2 by nlinarith] at hnat
      rw [hnat]
      ring
    have hpow_split : (l : ℤ) ^ z = (l : ℤ) ^ 2 * ((l : ℤ) ^ 2 * (l : ℤ) ^ (z - 4)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hcancel : (l : ℤ) ^ z =
        (l : ℤ) ^ 2 *
          (16 * (l : ℤ) ^ 8 - 40 * (l : ℤ) ^ 6 + 40 * (l : ℤ) ^ 4 - 20 * (l : ℤ) ^ 2 + 5) := by
      rw [mul_assoc] at hz_eq
      exact mul_left_cancel₀ (by norm_num) hz_eq
    rw [hpow_split] at hcancel
    have hl2_ne : (l : ℤ) ^ 2 ≠ 0 := by positivity
    have hcancel' := mul_left_cancel₀ hl2_ne hcancel
    have hdiv5 : (l : ℤ) ^ 2 *
        ((l : ℤ) ^ (z - 4) - (16 * (l : ℤ) ^ 6 - 40 * (l : ℤ) ^ 4 + 40 * (l : ℤ) ^ 2 - 20)) =
          5 := by
      have hexp : (l : ℤ) ^ 2 * (l : ℤ) ^ (z - 4) =
          (l : ℤ) ^ 2 * (16 * (l : ℤ) ^ 6 - 40 * (l : ℤ) ^ 4 + 40 * (l : ℤ) ^ 2 - 20) + 5 := by
        linear_combination hcancel'
      linear_combination hexp
    have hdvd5 : l ^ 2 ∣ 5 := by
      exact Int.ofNat_dvd.mp ⟨(l : ℤ) ^ (z - 4) -
        (16 * (l : ℤ) ^ 6 - 40 * (l : ℤ) ^ 4 + 40 * (l : ℤ) ^ 2 - 20), hdiv5.symm⟩
    have hle5 : l ^ 2 ≤ 5 := Nat.le_of_dvd (by decide) hdvd5
    have hl_lt3 : l < 3 := by nlinarith
    have hl2_eq : l = 2 := by omega
    subst hl2_eq
    revert hdvd5; decide
  · have hodd_g : Odd g := (Nat.odd_mul.mp hodd_fg).2
    have hg_ge3 : 3 ≤ g := by
      rcases hodd_g with ⟨t, rfl⟩
      omega
    have hf_lt : f < l ^ 2 := by
      have h3f : 3 * f ≤ f * g := by nlinarith
      omega
    have hg_lt : g < l ^ 2 := lt_trans hg_lt_f hf_lt
    have hf5 : f ^ 5 < (l ^ 2) ^ 5 := Nat.pow_lt_pow_left hf_lt (by decide)
    have hg5 : g ^ 5 < (l ^ 2) ^ 5 := Nat.pow_lt_pow_left hg_lt (by decide)
    have hz_lt10 : z < 10 := by
      have hlt_pow : l ^ z < l ^ 10 := by
        calc l ^ z < (l ^ 2) ^ 5 := by omega
          _ = l ^ 10 := by ring
      exact (Nat.pow_lt_pow_iff_right hl).mp hlt_pow
    have hz79 : z = 7 ∨ z = 9 := by
      rcases hz_odd with ⟨m, rfl⟩
      omega
    rcases hz79 with rfl | rfl
    · refine eq2_21_no_sol (X := x) (Y := l) hx (by omega) ?_
      have hz_int : ((x ^ 2 + (2 * l ^ 2 - 1) ^ 5 : ℕ) : ℤ) = ((l ^ 14 : ℕ) : ℤ) := by
        exact_mod_cast heq
      zify [show 1 ≤ 2 * l ^ 2 by nlinarith] at hz_int
      have hid : (l : ℤ) ^ 14 - (2 * (l : ℤ) ^ 2 - 1) ^ 5 =
          (l : ℤ) ^ 14 - 32 * (l : ℤ) ^ 10 + 80 * (l : ℤ) ^ 8 - 80 * (l : ℤ) ^ 6 +
            40 * (l : ℤ) ^ 4 - 10 * (l : ℤ) ^ 2 + 1 := by ring
      linarith
    · refine eq2_22_no_sol (X := x) (Y := l) hx (by omega) ?_
      have hz_int : ((x ^ 2 + (2 * l ^ 2 - 1) ^ 5 : ℕ) : ℤ) = ((l ^ 18 : ℕ) : ℤ) := by
        exact_mod_cast heq
      zify [show 1 ≤ 2 * l ^ 2 by nlinarith] at hz_int
      have hid : (l : ℤ) ^ 18 - (2 * (l : ℤ) ^ 2 - 1) ^ 5 =
          (l : ℤ) ^ 18 - 32 * (l : ℤ) ^ 10 + 80 * (l : ℤ) ^ 8 - 80 * (l : ℤ) ^ 6 +
            40 * (l : ℤ) ^ 4 - 10 * (l : ℤ) ^ 2 + 1 := by ring
      linarith

/-- **Theorem 1.2**: if `k > 1` is a square, then $x^2 + (2k - 1)^y = k^z$
has no positive integer solutions with `y ∈ {3, 5}`. -/
theorem theorem1_2 {k : ℕ} (hk : 1 < k) (hsq : IsSquare k) {x y z : ℕ} (hy : y = 3 ∨ y = 5) :
    ¬ IsSol k x y z := by
  intro hsol
  have hz_odd : Odd z := lemma2_4 hk hsol hy
  rcases (isSol_iff_nat hk).mp hsol with ⟨hx, _, hz, heq⟩
  rcases hsq with ⟨l, rfl⟩
  have hl : 1 < l := by nlinarith
  have hsq_eq : l * l = l ^ 2 := by ring
  rw [hsq_eq, ← pow_mul] at heq
  rcases hy with rfl | rfl
  · exact theorem1_2_y3 hl hx hz hz_odd heq
  · exact theorem1_2_y5 hl hx hz hz_odd heq

end Theorem12

section Theorem13

/-- **Theorem 1.3**: if `k > 1` is not a square and `(x, y, z)` is a positive
integer solution of $x^2 + (2k - 1)^y = k^z$ with `y ∈ {3, 5}`, then `z` is odd (`¬ 2 ∣ z`) and
`(x, k^((z - 1)/2), y)` factors through a reduced primitive solution `(X₁, Y₁, Z₁)` of
`X₁^2 - k Y₁^2 = (-(2k - 1))^Z₁` with `Z₁ ∣ properClassNumber k` and a Pell unit `(u, v)`. -/
theorem theorem1_3 {k x y z : ℕ} (hk : 1 < k) (hns : ¬ IsSquare k) (hsol : IsSol k x y z)
    (hy : y = 3 ∨ y = 5) :
    Odd z ∧
      ∃ X₁ Y₁ Z₁ t : ℕ, ∃ lam : ℤ, ∃ u v : ℤ,
        0 < X₁ ∧ 0 < Y₁ ∧ 0 < Z₁ ∧ 0 < t ∧ (lam = 1 ∨ lam = -1) ∧
        y = Z₁ * t ∧
        (X₁ : ℤ) ^ 2 - (k : ℤ) * (Y₁ : ℤ) ^ 2 = (-(2 * (k : ℤ) - 1)) ^ Z₁ ∧
        IsCoprime (X₁ : ℤ) (Y₁ : ℤ) ∧
        Z₁ ∣ properClassNumber (k : ℤ) ∧
        1 < |((X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt (k : ℝ)) /
          ((X₁ : ℝ) - (Y₁ : ℝ) * Real.sqrt (k : ℝ))| ∧
        |((X₁ : ℝ) + (Y₁ : ℝ) * Real.sqrt (k : ℝ)) /
          ((X₁ : ℝ) - (Y₁ : ℝ) * Real.sqrt (k : ℝ))| <
          (Pell.fundOneX (k : ℤ) : ℝ) + (Pell.fundOneY (k : ℤ) : ℝ) * Real.sqrt (k : ℝ) ∧
        u ^ 2 - (k : ℤ) * v ^ 2 = 1 ∧
        (⟨(x : ℤ), (k : ℤ) ^ ((z - 1) / 2)⟩ : ℤ√(k : ℤ)) =
          (⟨(X₁ : ℤ), lam * (Y₁ : ℤ)⟩ : ℤ√(k : ℤ)) ^ t * ⟨u, v⟩ ∧
        (x : ℝ) + (k : ℝ) ^ ((z - 1) / 2) * Real.sqrt (k : ℝ) =
          ((X₁ : ℝ) + (lam : ℝ) * (Y₁ : ℝ) * Real.sqrt (k : ℝ)) ^ t *
            ((u : ℝ) + (v : ℝ) * Real.sqrt (k : ℝ)) := by
  have hz_odd : Odd z := lemma2_4 hk hsol hy
  rcases (isSol_iff_nat hk).mp hsol with ⟨hx, hy_pos, hz_pos, heq⟩
  have hns_z : ¬ IsSquare (k : ℤ) := by
    rintro ⟨r, hr⟩
    exact hns ⟨r.natAbs, by
      have : (k : ℤ) = (r.natAbs : ℤ) * (r.natAbs : ℤ) := by
        rw [← sq, Int.natAbs_sq, sq]
        exact hr
      exact_mod_cast this⟩
  have hcop_dk : IsCoprime (k : ℤ) (-(2 * (k : ℤ) - 1)) :=
    ⟨2, 1, by ring⟩
  have hcop_k2 : Nat.Coprime k (2 * k - 1) := by
    refine Nat.coprime_of_dvd' fun p _ hpk hp2 ↦ ?_
    have hp1 : p ∣ 2 * k - (2 * k - 1) := Nat.dvd_sub (dvd_mul_of_dvd_right hpk 2) hp2
    have h1 : 2 * k - (2 * k - 1) = 1 := by omega
    rwa [h1] at hp1
  have hcop_xk : Nat.Coprime x k := by
    refine Nat.coprime_of_dvd' fun p hp hpx hpk ↦ ?_
    have hpx2 : p ∣ x ^ 2 := hpx.trans (dvd_pow_self x two_ne_zero)
    have hpkz : p ∣ k ^ z := hpk.trans (dvd_pow_self k hz_pos.ne')
    have hp_y : p ∣ (2 * k - 1) ^ y := by
      have : (2 * k - 1) ^ y = k ^ z - x ^ 2 := by omega
      rw [this]
      exact Nat.dvd_sub hpkz hpx2
    exact hcop_k2 ▸ Nat.dvd_gcd hpk (hp.dvd_of_dvd_pow hp_y)
  set m : ℕ := (z - 1) / 2
  have hm_eq : 2 * m + 1 = z := by
    rcases hz_odd with ⟨r, rfl⟩
    dsimp only [m]
    omega
  have hcop_xm : IsCoprime (x : ℤ) ((k : ℤ) ^ m) :=
    (Nat.isCoprime_iff_coprime.mpr hcop_xk).pow_right
  have hsol_pell : (x : ℤ) ^ 2 - (k : ℤ) * ((k : ℤ) ^ m) ^ 2 = (-(2 * (k : ℤ) - 1)) ^ y := by
    have hkz : (k : ℤ) ^ z = (k : ℤ) * ((k : ℤ) ^ m) ^ 2 := by
      rw [← hm_eq, pow_add, pow_one, mul_comm 2 m, pow_mul, mul_comm]
    have hsol_z : (x : ℤ) ^ 2 + (2 * (k : ℤ) - 1) ^ y = (k : ℤ) ^ z := by
      have : ((x ^ 2 + (2 * k - 1) ^ y : ℕ) : ℤ) = ((k ^ z : ℕ) : ℤ) := by exact_mod_cast heq
      zify [show 1 ≤ 2 * k by omega] at this
      exact this
    have hneg : (-(2 * (k : ℤ) - 1)) ^ y = -((2 * (k : ℤ) - 1) ^ y) := by
      rcases hy with rfl | rfl <;> ring
    linarith
  have hKodd : Odd (-(2 * (k : ℤ) - 1)) := ⟨-(k : ℤ), by ring⟩
  have hK1 : 1 < (-(2 * (k : ℤ) - 1)).natAbs := by omega
  obtain ⟨X₁, Y₁, Z₁, t, lam, u, v, hX₁, hY₁, hZ₁, ht, hlam, hy_eq, hsol₁, hcop₁, hdvd_h,
      hgt, hlt, huv, hrep_z, hrep_r⟩ :=
    lemma2_5 (by omega : (0 : ℤ) < (k : ℤ)) hns_z hKodd hK1 hcop_dk hcop_xm hy_pos hsol_pell
  refine ⟨hz_odd, X₁, Y₁, Z₁, t, lam, u, v, hX₁, hY₁, hZ₁, ht, hlam, hy_eq, hsol₁, hcop₁,
    hdvd_h, hgt, hlt, huv, hrep_z, ?_⟩
  simpa using hrep_r

end Theorem13

section Section4Unconditional

/-- Unconditional nonexistence for `eq.4.1`: $x^2 + 1471^3 = 736^z$ has no positive integer
solutions `(x, z)`. -/
theorem eq4_1_no_sol {x z : ℕ} (hx : 0 < x) (hz : 0 < z)
    (hsol : (x : ℤ) ^ 2 + 1471 ^ 3 = 736 ^ z) : False := by
  have his : IsSol 736 x 3 z := by
    rw [isSol_iff]
    refine ⟨hx, by decide, hz, ?_⟩
    norm_num
    exact hsol
  exact eq4_1_no_sol_of_odd hx hz (lemma2_4 (by decide) his (Or.inl rfl)) hsol

/-- Unconditional nonexistence for `eq.4.2`: $x^2 + 1471^5 = 736^z$ has no positive integer
solutions `(x, z)`. -/
theorem eq4_2_no_sol {x z : ℕ} (hx : 0 < x) (hz : 0 < z)
    (hsol : (x : ℤ) ^ 2 + 1471 ^ 5 = 736 ^ z) : False := by
  have his : IsSol 736 x 5 z := by
    rw [isSol_iff]
    refine ⟨hx, by decide, hz, ?_⟩
    norm_num
    exact hsol
  exact eq4_2_no_sol_of_odd hx hz (lemma2_4 (by decide) his (Or.inr rfl)) hsol

/-- Unconditional `IsSol` formulation for Section 4 (`k = 736`, `y ∈ {3, 5}`). -/
theorem not_isSol_736 {x y z : ℕ} (hy : y = 3 ∨ y = 5) : ¬ IsSol 736 x y z := by
  intro hsol
  rcases hy with rfl | rfl
  · exact not_isSol_736_three_of_odd (lemma2_4 (by decide) hsol (Or.inl rfl)) hsol
  · exact not_isSol_736_five_of_odd (lemma2_4 (by decide) hsol (Or.inr rfl)) hsol

end Section4Unconditional

section ProofBoundWitnesses

/-- Concrete witnesses (`README.md#formalization-notes`) showing that the intermediate
exponential-upper-bound
inequalities in the paper's proofs of `lem.2.4` and `theo.1.2` do not exclude `z / 2 > 5` (resp.
`z > 6`, `z > 10`) for small bases (`k = 2` for `y = 5` in `lem.2.4`; `l = 2` for `y ∈ {3, 5}` in
`theo.1.2`), whereas our `g = 1` vs. `g ≥ 3` split establishes both statements for all `k > 1`. -/
theorem small_base_bound_gap_witnesses :
    (2 * 2 ^ 6 ≤ (2 * 2 - 1) ^ 5 + 1 ∧ 2 * 2 ^ 6 < 32 * 2 ^ 5 ∧ ¬ (6 ≤ 5)) ∧
    (2 * 2 ^ 7 ≤ (2 * 2 ^ 2 - 1) ^ 3 + 1 ∧ 2 * 2 ^ 7 < 8 * 2 ^ 6 ∧ ¬ (7 ≤ 6)) ∧
    (2 * 2 ^ 11 ≤ (2 * 2 ^ 2 - 1) ^ 5 + 1 ∧ 2 * 2 ^ 11 < 32 * 2 ^ 10 ∧ ¬ (11 ≤ 10)) := by
  decide

end ProofBoundWitnesses

end Papers.arxiv_2301_05431
