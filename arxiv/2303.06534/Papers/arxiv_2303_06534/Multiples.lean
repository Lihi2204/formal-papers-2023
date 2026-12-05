module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Harrington, Matthew Litman, Tony W.
   H. Wong, "Every arithmetic progression contains infinitely many $b$-Niven numbers",
   arXiv:2303.06534 (v1), https://arxiv.org/abs/2303.06534v1, DOI:
   https://doi.org/10.1017/S0004972723000758. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06534.Defs

import PaperLib.Data.Nat.RadixCarry

/-!
# Multiples with Controlled Base-`b` Digit-Sum GCD

This module proves the multiple-reduction proposition for base-`b` digit sums: for every base
`b ≥ 2` and positive integers `m` and `r`, there exists a positive multiple `mBar` of `m` whose
base-`b` digit-sum greatest common divisor with `s_b(r)` drops to `gcd(s_b(m), s_b(r), b - 1)`.
It also records an explicit base-`10` counterexample showing why an unrestricted leading-digit
multiple `m''` of `m'` can carry-overflow in `b ^ 2 * m'' + m'`.

## Main declarations

* `Papers.arxiv_2303_06534.exists_mul_gcd_sum_digits_eq`: existence of a positive multiple `mBar`
  of `m` satisfying
  `Nat.gcd (Nat.digits b mBar).sum (Nat.digits b r).sum =`
  `Nat.gcd (Nat.digits b m).sum (Nat.gcd (Nat.digits b r).sum (b - 1))`.
* `Papers.arxiv_2303_06534.propMultiple_overflow_counterexample`: explicit base-`10` witness
  `(b, m, a, m', m'') = (10, 101, 9, 909, 9999)` showing that `b ^ 2 * m'' + m'` can drop its
  leading digit below `(b + 1) / 2` if `m''` is not bounded away from the next power of `b`.

## Source correspondence

* `main.tex` (`arXiv:2303.06534v1`):
  * : `Papers.arxiv_2303_06534.exists_mul_gcd_sum_digits_eq`
  * Proof of  (leading-digit carry-overflow guard on `m''`):
    `Papers.arxiv_2303_06534.propMultiple_overflow_counterexample`

## Formalization notes

See `Papers.arxiv_2303_06534.propMultiple_overflow_counterexample` and
`Papers/arxiv_2303_06534/README.md` (`## Formalization Notes`) for the base-`b` carry-overflow
restriction used when selecting `m''` in the proof of Proposition .
-/

public section

namespace Papers.arxiv_2303_06534

private lemma pow_dvd_of_forall_lt_digit_eq_zero {b m : ℕ} :
    ∀ k : ℕ, (∀ i < k, m / b ^ i % b = 0) → b ^ k ∣ m
  | 0, _ => one_dvd m
  | k + 1, h => by
    have hk : b ^ k ∣ m :=
      pow_dvd_of_forall_lt_digit_eq_zero k fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    have hdiv_mod : m / b ^ k % b = 0 := h k (Nat.lt_succ_self k)
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hdiv_mod
    have hm_eq : m = b ^ k * (m / b ^ k) := (Nat.mul_div_cancel' hk).symm
    refine ⟨q, ?_⟩
    rw [hm_eq, hq, pow_succ]
    ring

private lemma exists_lowest_nonzero_digit {b m : ℕ} (hb : 2 ≤ b) (hm : 0 < m) :
    ∃ i₀ : ℕ, b ^ i₀ ∣ m ∧ 1 ≤ m / b ^ i₀ % b ∧ m / b ^ i₀ % b < b := by
  have hb1 : 1 < b := by omega
  have hex : ∃ i : ℕ, m / b ^ i % b ≠ 0 := by
    refine ⟨Nat.log b m, ?_⟩
    have hpow_le : b ^ Nat.log b m ≤ m := Nat.pow_log_le_self b hm.ne'
    have hpow_pos : 0 < b ^ Nat.log b m := pow_pos (by omega) _
    have hlt_pow : m < b ^ (Nat.log b m + 1) := Nat.lt_pow_succ_log_self hb1 m
    have hq_pos : 1 ≤ m / b ^ Nat.log b m := Nat.div_pos hpow_le hpow_pos
    have hq_lt : m / b ^ Nat.log b m < b := by
      rw [pow_succ] at hlt_pow
      exact Nat.div_lt_of_lt_mul (by linarith)
    rw [Nat.mod_eq_of_lt hq_lt]
    omega
  let i₀ := Nat.find hex
  have hi₀_spec : m / b ^ i₀ % b ≠ 0 := Nat.find_spec hex
  have hi₀_min : ∀ i < i₀, m / b ^ i % b = 0 := fun i hi ↦ by
    by_contra hne
    exact Nat.find_min hex hi hne
  have hdvd : b ^ i₀ ∣ m := pow_dvd_of_forall_lt_digit_eq_zero i₀ hi₀_min
  exact ⟨i₀, hdvd, Nat.pos_of_ne_zero hi₀_spec, Nat.mod_lt _ (by omega)⟩

private lemma exists_mul_digit_ge_ceil_half {b c : ℕ} (hb : 2 ≤ b) (hc1 : 1 ≤ c) (hcb : c < b) :
    ∃ a : ℕ, 1 ≤ a ∧ a < b ∧ (b + 1) / 2 ≤ a * c % b := by
  let g := Nat.gcd b c
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right b (by omega)
  have hg_dvd_b : g ∣ b := Nat.gcd_dvd_left b c
  have hg_dvd_c : g ∣ c := Nat.gcd_dvd_right b c
  have hg_le_c : g ≤ c := Nat.le_of_dvd (by omega) hg_dvd_c
  have hg_lt_b : g < b := hg_le_c.trans_lt hcb
  obtain ⟨k, hk⟩ := hg_dvd_b
  have hk_ge : 2 ≤ k := by
    by_contra hk_lt
    have hk_le : k ≤ 1 := by omega
    rcases eq_or_lt_of_le hk_le with rfl | hk0
    · rw [mul_one] at hk; omega
    · have hk_zero : k = 0 := by omega
      rw [hk_zero, mul_zero] at hk; omega
  have h2g : 2 * g ≤ b := by
    calc 2 * g = g * 2 := by ring
      _ ≤ g * k := Nat.mul_le_mul_left g hk_ge
      _ = b := hk.symm
  have hhalf : (b + 1) / 2 ≤ b - g := by omega
  have hbez : (g : ℤ) = (c : ℤ) * Nat.gcdA c b + (b : ℤ) * Nat.gcdB c b := by
    simpa [g, Nat.gcd_comm] using Nat.gcd_eq_gcd_ab c b
  have hb_posZ : (0 : ℤ) < (b : ℤ) := by omega
  let aZ : ℤ := (-Nat.gcdA c b) % (b : ℤ)
  have haZ_nn : 0 ≤ aZ := Int.emod_nonneg _ hb_posZ.ne'
  have haZ_lt : aZ < (b : ℤ) := Int.emod_lt_of_pos _ hb_posZ
  let a : ℕ := aZ.toNat
  have ha_cast : (a : ℤ) = aZ := Int.toNat_of_nonneg haZ_nn
  have ha_lt : a < b := by omega
  have hmod_a : (a : ℤ) ≡ -Nat.gcdA c b [ZMOD (b : ℤ)] := by
    rw [ha_cast]
    exact Int.mod_modEq _ _
  have hmod_ac : ((a * c : ℕ) : ℤ) ≡ ((b - g : ℕ) : ℤ) [ZMOD (b : ℤ)] := by
    have hc_mul : ((a * c : ℕ) : ℤ) ≡ (-Nat.gcdA c b) * (c : ℤ) [ZMOD (b : ℤ)] := by
      push_cast
      exact hmod_a.mul_right (c : ℤ)
    have hbg_cast : ((b - g : ℕ) : ℤ) = (b : ℤ) - (g : ℤ) := Int.natCast_sub hg_lt_b.le
    have hneg_g : (-Nat.gcdA c b) * (c : ℤ) = (b : ℤ) - (g : ℤ) + (b : ℤ) * (Nat.gcdB c b - 1) := by
      linear_combination hbez
    rw [hbg_cast]
    refine hc_mul.trans ?_
    rw [hneg_g]
    exact Int.modEq_add_fac_self
  have hnat_mod : a * c ≡ b - g [MOD b] := Int.natCast_modEq_iff.mp hmod_ac
  have hbg_lt : b - g < b := by omega
  have hac_eq : a * c % b = b - g := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hbg_lt] using hnat_mod
  have ha_pos : 1 ≤ a := by
    by_contra ha0
    have ha_eq0 : a = 0 := by omega
    rw [ha_eq0, Nat.zero_mul, Nat.zero_mod] at hac_eq
    omega
  exact ⟨a, ha_pos, ha_lt, hac_eq ▸ hhalf⟩

private lemma exists_good_mPrime {b m i₀ : ℕ} (hb : 2 ≤ b) (hm : 0 < m)
    (hdvd : b ^ i₀ ∣ m) (hlow : 1 ≤ m / b ^ i₀ % b) :
    ∃ m' : ℕ, 0 < m' ∧ m ∣ m' ∧ b ^ i₀ ∣ m' ∧
      (b + 1) / 2 ≤ m' / b ^ i₀ % b ∧ m' / b ^ (i₀ + 1) % b ≤ b - 2 := by
  let c := m / b ^ i₀ % b
  have hcb : c < b := Nat.mod_lt _ (by omega)
  obtain ⟨a, ha1, _, hac⟩ := exists_mul_digit_ge_ceil_half hb hlow hcb
  let am := a * m
  have ham_pos : 0 < am := Nat.mul_pos ha1 hm
  have ham_dvd : m ∣ am := dvd_mul_left m a
  have hbi_dvd_am : b ^ i₀ ∣ am := dvd_trans hdvd ham_dvd
  have hbi_pos : 0 < b ^ i₀ := pow_pos (by omega) i₀
  have ham_dig0 : (b + 1) / 2 ≤ am / b ^ i₀ % b := by
    have hdiv : am / b ^ i₀ = a * (m / b ^ i₀) := Nat.mul_div_assoc a hdvd
    have hmod : a * (m / b ^ i₀) % b = a * (m / b ^ i₀ % b) % b := by
      rw [Nat.mul_mod, Nat.mul_mod a (m / b ^ i₀ % b), Nat.mod_mod]
    rw [hdiv, hmod]
    exact hac
  by_cases hnext : am / b ^ (i₀ + 1) % b ≠ b - 1
  · refine ⟨am, ham_pos, ham_dvd, hbi_dvd_am, ham_dig0, ?_⟩
    have hlt : am / b ^ (i₀ + 1) % b < b := Nat.mod_lt _ (by omega)
    omega
  · push Not at hnext
    let m' := (b + 1) * am
    have hm'_pos : 0 < m' := Nat.mul_pos (by omega) ham_pos
    have hm'_dvd_m : m ∣ m' := dvd_trans ham_dvd (dvd_mul_left am (b + 1))
    have hm'_dvd_bi : b ^ i₀ ∣ m' := dvd_trans hbi_dvd_am (dvd_mul_left am (b + 1))
    let Q := am / b ^ i₀
    have ham_eq : am = b ^ i₀ * Q := (Nat.mul_div_cancel' hbi_dvd_am).symm
    have hm'_eq : m' = b ^ (i₀ + 1) * Q + am := by
      dsimp [m']
      rw [Nat.add_mul, Nat.one_mul, ham_eq, pow_succ']
      ring
    have hm'_dig0 : (b + 1) / 2 ≤ m' / b ^ i₀ % b := by
      have hm'_eq' : m' = b ^ i₀ * (b * Q + Q) := by
        rw [hm'_eq, pow_succ', ham_eq]
        ring
      rw [hm'_eq', Nat.mul_div_cancel_left _ hbi_pos, Nat.mul_add_mod]
      exact ham_dig0
    have hm'_dig1 : m' / b ^ (i₀ + 1) % b ≤ b - 2 := by
      have hbi1_pos : 0 < b ^ (i₀ + 1) := pow_pos (by omega) (i₀ + 1)
      have hdiv1 : m' / b ^ (i₀ + 1) = Q + am / b ^ (i₀ + 1) := by
        rw [hm'_eq, Nat.add_comm, Nat.add_mul_div_left _ _ hbi1_pos, Nat.add_comm]
      have hQ_ge : 1 ≤ Q % b := by
        have hhalf_ge : 1 ≤ (b + 1) / 2 := by omega
        exact hhalf_ge.trans ham_dig0
      have hQ_lt : Q % b < b := Nat.mod_lt _ (by omega)
      rw [hdiv1, Nat.add_mod, hnext]
      have hmod_eq : (Q % b + (b - 1)) % b = Q % b - 1 := by
        have hsum : Q % b + (b - 1) = b + (Q % b - 1) := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod_eq]
      omega
    exact ⟨m', hm'_pos, hm'_dvd_m, hm'_dvd_bi, hm'_dig0, hm'_dig1⟩

private lemma exists_good_mStar {b m i₀ : ℕ} (hb : 2 ≤ b) (hm : 0 < m)
    (hdvd : b ^ i₀ ∣ m) (hlow : 1 ≤ m / b ^ i₀ % b) :
    ∃ mStar L : ℕ,
      0 < mStar ∧ m ∣ mStar ∧ b ^ i₀ ∣ mStar ∧ i₀ + 2 ≤ L ∧
      (b + 1) / 2 * b ^ L ≤ mStar ∧ mStar < b ^ (L + 1) ∧
      (b + 1) / 2 ≤ mStar / b ^ i₀ % b ∧ mStar / b ^ (i₀ + 1) % b ≤ b - 2 := by
  have hb1 : 1 < b := by omega
  obtain ⟨m', hm'_pos, hm_dvd, hbi_dvd, hm'_dig0, hm'_dig1⟩ :=
    exists_good_mPrime hb hm hdvd hlow
  let K := (Nat.digits b m').length
  have hm'_lt_K : m' < b ^ K := by
    dsimp [K]
    rw [Nat.length_digits b m' hb1 hm'_pos.ne']
    exact Nat.lt_pow_succ_log_self hb1 m'
  have hi₀_lt_K : i₀ < K := by
    have hle : b ^ i₀ ≤ m' := Nat.le_of_dvd hm'_pos hbi_dvd
    have hpow_lt : b ^ i₀ < b ^ K := hle.trans_lt hm'_lt_K
    exact (Nat.pow_lt_pow_iff_right hb1).mp hpow_lt
  let dMin := (b + 1) / 2
  let M₀ := dMin * b ^ (K + 1)
  let q := (M₀ + m' - 1) / m'
  let m'' := q * m'
  have hm''_ge : M₀ ≤ m'' := by
    have h1 : 1 ≤ M₀ + m' := hm'_pos.trans_le (Nat.le_add_left m' M₀)
    have hdivmod := Nat.div_add_mod (M₀ + m' - 1) m'
    have hmod_lt : (M₀ + m' - 1) % m' < m' := Nat.mod_lt _ hm'_pos
    have hmul : m'' = m' * ((M₀ + m' - 1) / m') := Nat.mul_comm q m'
    omega
  have hm''_lt : m'' < M₀ + b ^ K := by
    have hle : m'' ≤ M₀ + m' - 1 := Nat.div_mul_le_self (M₀ + m' - 1) m'
    omega
  let mStar := b ^ 2 * m'' + m'
  let L := K + 3
  have hdMin_ge : 1 ≤ dMin := by omega
  have hdMin_lt : dMin + 1 ≤ b := by omega
  have hmStar_lo : dMin * b ^ L ≤ mStar := by
    calc dMin * b ^ L = b ^ 2 * M₀ := by dsimp [M₀, L]; rw [pow_add]; ring
      _ ≤ b ^ 2 * m'' := Nat.mul_le_mul_left _ hm''_ge
      _ ≤ mStar := Nat.le_add_right _ _
  have hmStar_hi : mStar < b ^ (L + 1) := by
    have hb2_pos : 0 < b ^ 2 := pow_pos (by omega) 2
    have hmStar_lt_sum : mStar < b ^ 2 * (M₀ + b ^ K) + b ^ K :=
      Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hm''_lt hb2_pos) hm'_lt_K
    have hb3 : b ^ 2 + 1 ≤ b ^ 3 := by nlinarith
    have hmStar_lt_dMin : mStar < (dMin + 1) * b ^ L := by
      calc mStar < b ^ 2 * (M₀ + b ^ K) + b ^ K := hmStar_lt_sum
        _ = dMin * b ^ L + (b ^ 2 + 1) * b ^ K := by
            dsimp [M₀, L]; rw [pow_add, pow_add]; ring
        _ ≤ dMin * b ^ L + b ^ 3 * b ^ K :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hb3) _
        _ = (dMin + 1) * b ^ L := by dsimp [L]; rw [pow_add]; ring
    calc mStar < (dMin + 1) * b ^ L := hmStar_lt_dMin
      _ ≤ b * b ^ L := Nat.mul_le_mul_right _ hdMin_lt
      _ = b ^ (L + 1) := by rw [← pow_succ']
  have hmStar_pos : 0 < mStar := by
    have hbL_pos : 0 < b ^ L := pow_pos (by omega) L
    calc 0 < dMin * b ^ L := Nat.mul_pos hdMin_ge hbL_pos
      _ ≤ mStar := hmStar_lo
  have hm_dvd_mStar : m ∣ mStar := by
    have hm'_dvd_m'' : m' ∣ m'' := dvd_mul_left m' q
    have hm'_dvd_mStar : m' ∣ mStar := dvd_add (dvd_mul_of_dvd_right hm'_dvd_m'' _) dvd_rfl
    exact dvd_trans hm_dvd hm'_dvd_mStar
  have hbi_dvd_mStar : b ^ i₀ ∣ mStar := by
    have hbi_dvd_m'' : b ^ i₀ ∣ m'' := dvd_trans hbi_dvd (dvd_mul_left m' q)
    exact dvd_add (dvd_mul_of_dvd_right hbi_dvd_m'' _) hbi_dvd
  have hbi2_dvd : b ^ (i₀ + 2) ∣ b ^ 2 * m'' := by
    have hbi_dvd_m'' : b ^ i₀ ∣ m'' := dvd_trans hbi_dvd (dvd_mul_left m' q)
    rw [pow_add, mul_comm (b ^ i₀) (b ^ 2)]
    exact Nat.mul_dvd_mul_left (b ^ 2) hbi_dvd_m''
  obtain ⟨T, hT⟩ := hbi2_dvd
  have hmStar_dig0 : dMin ≤ mStar / b ^ i₀ % b := by
    have hbi_pos : 0 < b ^ i₀ := pow_pos (by omega) i₀
    have hmStar_eq : mStar = b ^ i₀ * (b ^ 2 * T) + m' := by
      dsimp [mStar]
      rw [hT, pow_add]
      ring
    have hdiv : mStar / b ^ i₀ = b ^ 2 * T + m' / b ^ i₀ := by
      rw [hmStar_eq, Nat.add_comm, Nat.add_mul_div_left _ _ hbi_pos, Nat.add_comm]
    rw [hdiv, show b ^ 2 * T = b * (b * T) by ring, Nat.mul_add_mod]
    exact hm'_dig0
  have hmStar_dig1 : mStar / b ^ (i₀ + 1) % b ≤ b - 2 := by
    have hbi1_pos : 0 < b ^ (i₀ + 1) := pow_pos (by omega) (i₀ + 1)
    have hmStar_eq : mStar = b ^ (i₀ + 1) * (b * T) + m' := by
      dsimp [mStar]
      rw [hT, pow_add, pow_add, pow_one]
      ring
    have hdiv : mStar / b ^ (i₀ + 1) = b * T + m' / b ^ (i₀ + 1) := by
      rw [hmStar_eq, Nat.add_comm, Nat.add_mul_div_left _ _ hbi1_pos, Nat.add_comm]
    rw [hdiv, Nat.mul_add_mod]
    exact hm'_dig1
  exact ⟨mStar, L, hmStar_pos, hm_dvd_mStar, hbi_dvd_mStar, by omega,
    hmStar_lo, hmStar_hi, hmStar_dig0, hmStar_dig1⟩

private lemma radixCarry_shift_add_self_lt_of_ge {b i₀ L mStar i : ℕ} (hb : 2 ≤ b)
    (hiL : i₀ ≤ L) (hdvd : b ^ i₀ ∣ mStar) (hlt : mStar < b ^ (L + 1))
    (hdig1 : mStar / b ^ (i₀ + 1) % b ≤ b - 2) (hi_ge : L + 2 ≤ i) :
    (mStar * b ^ (L - i₀)) % b ^ i + mStar % b ^ i < b ^ i := by
  let A := mStar * b ^ (L - i₀)
  let B := mStar
  let qStar := mStar / b ^ i₀
  have hmStar_eq : mStar = b ^ i₀ * qStar := (Nat.mul_div_cancel' hdvd).symm
  have hA_eq : A = qStar * b ^ L := by
    calc A = (b ^ i₀ * qStar) * b ^ (L - i₀) := by rw [← hmStar_eq]
      _ = qStar * (b ^ i₀ * b ^ (L - i₀)) := by ring
      _ = qStar * b ^ (i₀ + (L - i₀)) := by rw [pow_add]
      _ = qStar * b ^ L := by rw [Nat.add_sub_of_le hiL]
  have hqStar_div : qStar / b = mStar / b ^ (i₀ + 1) := by
    dsimp [qStar]
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
  have hqStar_mod2 : qStar % b ^ 2 ≤ (b - 2) * b + (b - 1) := by
    have hb_pos : 0 < b := by omega
    have hdecomp : qStar % b ^ 2 = b * (qStar % b ^ 2 / b) + qStar % b ^ 2 % b :=
      (Nat.div_add_mod (qStar % b ^ 2) b).symm
    have hq_div_mod : qStar % b ^ 2 / b = qStar / b % b := by
      rw [sq, Nat.mod_mul_right_div_self]
    have hq_mod1 : qStar % b ^ 2 / b ≤ b - 2 := by
      rw [hq_div_mod, hqStar_div]
      exact hdig1
    have hq_mod0 : qStar % b ^ 2 % b ≤ b - 1 :=
      Nat.le_sub_one_of_lt (Nat.mod_lt _ hb_pos)
    nlinarith
  have hA_mod2_eq : A % b ^ (L + 2) = (qStar % b ^ 2) * b ^ L := by
    rw [hA_eq]
    have hq_dec : qStar = b ^ 2 * (qStar / b ^ 2) + qStar % b ^ 2 :=
      (Nat.div_add_mod qStar (b ^ 2)).symm
    have hrew : qStar * b ^ L = b ^ (L + 2) * (qStar / b ^ 2) + (qStar % b ^ 2) * b ^ L := by
      conv_lhs => rw [hq_dec]
      rw [pow_add]
      ring
    rw [hrew, Nat.mul_add_mod]
    have hlt2 : (qStar % b ^ 2) * b ^ L < b ^ (L + 2) := by
      have h1 : qStar % b ^ 2 < b ^ 2 := Nat.mod_lt _ (pow_pos (by omega) 2)
      rw [pow_add, Nat.mul_comm (b ^ L)]
      exact Nat.mul_lt_mul_of_pos_right h1 (pow_pos (by omega) L)
    exact Nat.mod_eq_of_lt hlt2
  have hsum_lt2 : A % b ^ (L + 2) + B < b ^ (L + 2) := by
    have h1 : A % b ^ (L + 2) ≤ ((b - 2) * b + (b - 1)) * b ^ L := by
      rw [hA_mod2_eq]
      exact Nat.mul_le_mul_right _ hqStar_mod2
    have h2 : B < b * b ^ L := by
      simpa [pow_succ'] using hlt
    have h3 : ((b - 2) * b + (b - 1)) + b = b ^ 2 - 1 := by
      have hb1' : 1 ≤ b := by omega
      have hb2 : 1 ≤ b ^ 2 := by nlinarith
      zify [hb, hb1', hb2]
      ring
    have h4 : (((b - 2) * b + (b - 1)) * b ^ L) + b * b ^ L < b ^ (L + 2) := by
      calc ((b - 2) * b + (b - 1)) * b ^ L + b * b ^ L
          = (((b - 2) * b + (b - 1)) + b) * b ^ L := by ring
        _ = (b ^ 2 - 1) * b ^ L := by rw [h3]
        _ < b ^ 2 * b ^ L := by
            apply Nat.mul_lt_mul_of_pos_right _ (pow_pos (by omega) L)
            have hb2 : 4 ≤ b ^ 2 := by nlinarith
            omega
        _ = b ^ (L + 2) := by rw [pow_add]; ring
    omega
  have hk_eq : i = (L + 2) + (i - (L + 2)) := (Nat.add_sub_of_le hi_ge).symm
  let k := i - (L + 2)
  have hpow_i : b ^ i = b ^ (L + 2) * b ^ k := by rw [← pow_add, ← hk_eq]
  have hB_mod : B % b ^ i = B := by
    apply Nat.mod_eq_of_lt
    exact hlt.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hA_mod_dvd : A % b ^ i % b ^ (L + 2) = A % b ^ (L + 2) :=
    Nat.mod_mod_of_dvd A (Nat.pow_dvd_pow b hi_ge)
  have hA_decomp : A % b ^ i = b ^ (L + 2) * (A % b ^ i / b ^ (L + 2)) + A % b ^ (L + 2) := by
    conv_lhs => rw [← Nat.div_add_mod (A % b ^ i) (b ^ (L + 2)), hA_mod_dvd]
  have ht_lt : A % b ^ i / b ^ (L + 2) < b ^ k := by
    apply Nat.div_lt_of_lt_mul
    rw [← hpow_i]
    exact Nat.mod_lt A (pow_pos (by omega) i)
  have hsum_eq :
      A % b ^ i + B % b ^ i =
        b ^ (L + 2) * (A % b ^ i / b ^ (L + 2)) + (A % b ^ (L + 2) + B) := by
    nth_rw 1 [hA_decomp]
    rw [hB_mod]
    ring
  calc A % b ^ i + B % b ^ i
      = b ^ (L + 2) * (A % b ^ i / b ^ (L + 2)) + (A % b ^ (L + 2) + B) := hsum_eq
    _ < b ^ (L + 2) * (A % b ^ i / b ^ (L + 2)) + b ^ (L + 2) :=
          Nat.add_lt_add_left hsum_lt2 _
    _ = b ^ (L + 2) * (A % b ^ i / b ^ (L + 2) + 1) := by ring
    _ ≤ b ^ (L + 2) * b ^ k := Nat.mul_le_mul_left _ ht_lt
    _ = b ^ i := hpow_i.symm

private lemma radixCarry_shift_add_self_eq_one {b i₀ L mStar : ℕ} (hb : 2 ≤ b)
    (hiL : i₀ ≤ L) (hdvd : b ^ i₀ ∣ mStar) (hlo_ge : (b + 1) / 2 * b ^ L ≤ mStar)
    (hlt : mStar < b ^ (L + 1)) (hdig0 : (b + 1) / 2 ≤ mStar / b ^ i₀ % b)
    (hdig1 : mStar / b ^ (i₀ + 1) % b ≤ b - 2) :
    Nat.radixCarry b (mStar * b ^ (L - i₀)) mStar = 1 := by
  have hb1 : 1 < b := by omega
  let A := mStar * b ^ (L - i₀)
  let B := mStar
  let qStar := mStar / b ^ i₀
  have hmStar_eq : mStar = b ^ i₀ * qStar := (Nat.mul_div_cancel' hdvd).symm
  have hA_eq : A = qStar * b ^ L := by
    calc A = (b ^ i₀ * qStar) * b ^ (L - i₀) := by rw [← hmStar_eq]
      _ = qStar * (b ^ i₀ * b ^ (L - i₀)) := by ring
      _ = qStar * b ^ (i₀ + (L - i₀)) := by rw [pow_add]
      _ = qStar * b ^ L := by rw [Nat.add_sub_of_le hiL]
  have hlog_ge : L ≤ Nat.log b (A + B) := by
    apply Nat.le_log_of_pow_le hb1
    have hdMin_ge : 1 ≤ (b + 1) / 2 := by omega
    calc b ^ L ≤ (b + 1) / 2 * b ^ L := Nat.le_mul_of_pos_left _ hdMin_ge
      _ ≤ B := hlo_ge
      _ ≤ A + B := Nat.le_add_left B A
  have hcarry_eq :
      Nat.radixCarry b A B =
        ({i ∈ Finset.Ico 1 (Nat.log b (A + B) + 2) | b ^ i ≤ A % b ^ i + B % b ^ i}).card :=
    Nat.radixCarry_of_two_le hb A B
  have hfilter :
      {i ∈ Finset.Ico 1 (Nat.log b (A + B) + 2) | b ^ i ≤ A % b ^ i + B % b ^ i} =
        {L + 1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hi1, _⟩, hle⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hik | hik
      · have hi_le_L : i ≤ L := by omega
        have hdvd_i : b ^ i ∣ A := by
          rw [hA_eq]
          exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow b hi_le_L) qStar
        have hA_mod : A % b ^ i = 0 := Nat.mod_eq_zero_of_dvd hdvd_i
        have hB_lt : B % b ^ i < b ^ i := Nat.mod_lt B (pow_pos (by omega) i)
        omega
      · have hlt_i :=
          radixCarry_shift_add_self_lt_of_ge hb hiL hdvd hlt hdig1 (by omega : L + 2 ≤ i)
        exact not_le_of_gt hlt_i hle
    · rintro rfl
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hA_mod : A % b ^ (L + 1) = (qStar % b) * b ^ L := by
        rw [hA_eq]
        have hq_dec : qStar = b * (qStar / b) + qStar % b := (Nat.div_add_mod qStar b).symm
        have hrew : qStar * b ^ L = b ^ (L + 1) * (qStar / b) + (qStar % b) * b ^ L := by
          conv_lhs => rw [hq_dec]
          rw [pow_succ']
          ring
        rw [hrew, Nat.mul_add_mod]
        have hlt1 : (qStar % b) * b ^ L < b ^ (L + 1) := by
          rw [pow_succ']
          exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by omega)) (pow_pos (by omega) L)
        exact Nat.mod_eq_of_lt hlt1
      have hA_ge : (b + 1) / 2 * b ^ L ≤ A % b ^ (L + 1) := by
        rw [hA_mod]
        exact Nat.mul_le_mul_right _ hdig0
      have hB_ge : (b + 1) / 2 * b ^ L ≤ B % b ^ (L + 1) := by
        rw [Nat.mod_eq_of_lt hlt]
        exact hlo_ge
      have h2d : b ≤ 2 * ((b + 1) / 2) := by omega
      calc b ^ (L + 1) = b * b ^ L := by rw [pow_succ']
        _ ≤ (2 * ((b + 1) / 2)) * b ^ L := Nat.mul_le_mul_right _ h2d
        _ = (b + 1) / 2 * b ^ L + (b + 1) / 2 * b ^ L := by ring
        _ ≤ A % b ^ (L + 1) + B % b ^ (L + 1) := Nat.add_le_add hA_ge hB_ge
  rw [hcarry_eq, hfilter, Finset.card_singleton]

private lemma sum_digits_mStarStar {b i₀ L mStar : ℕ} (hb : 2 ≤ b)
    (hiL : i₀ ≤ L) (hdvd : b ^ i₀ ∣ mStar) (hlo_ge : (b + 1) / 2 * b ^ L ≤ mStar)
    (hlt : mStar < b ^ (L + 1)) (hdig0 : (b + 1) / 2 ≤ mStar / b ^ i₀ % b)
    (hdig1 : mStar / b ^ (i₀ + 1) % b ≤ b - 2) :
    ((Nat.digits b ((b ^ (L - i₀) + 1) * mStar)).sum : ℤ) =
      2 * ((Nat.digits b mStar).sum : ℤ) - ((b : ℤ) - 1) := by
  have hcarry := radixCarry_shift_add_self_eq_one hb hiL hdvd hlo_ge hlt hdig0 hdig1
  have hid := Nat.sub_one_mul_radixCarry_add_sum_digits_add b (mStar * b ^ (L - i₀)) mStar
  rw [hcarry, Nat.mul_one, sum_digits_mul_pow hb mStar (L - i₀),
    show mStar * b ^ (L - i₀) + mStar = (b ^ (L - i₀) + 1) * mStar by ring] at hid
  have hcast := congrArg (Nat.cast (R := ℤ)) hid
  have hb1 : 1 ≤ b := by omega
  rw [Nat.cast_add, Nat.cast_add, Int.natCast_sub hb1, Nat.cast_one] at hcast
  linarith

private lemma exists_bezout_three (a b c : ℕ) :
    ∃ x y z : ℤ, x * a + y * b + z * c = Nat.gcd b (Nat.gcd a c) := by
  let g₀ := Nat.gcd a c
  have h1 : (g₀ : ℤ) = (a : ℤ) * Nat.gcdA a c + (c : ℤ) * Nat.gcdB a c :=
    Nat.gcd_eq_gcd_ab a c
  have h2 : (Nat.gcd b g₀ : ℤ) = (b : ℤ) * Nat.gcdA b g₀ + (g₀ : ℤ) * Nat.gcdB b g₀ :=
    Nat.gcd_eq_gcd_ab b g₀
  refine ⟨Nat.gcdB b g₀ * Nat.gcdA a c, Nat.gcdA b g₀, Nat.gcdB b g₀ * Nat.gcdB a c, ?_⟩
  linear_combination -h2 - Nat.gcdB b g₀ * h1

private lemma exists_nat_mul_add_mul_modEq {sR : ℕ} (hsR : 0 < sR) (zStar z : ℤ) :
    ∃ g h : ℕ, (g : ℤ) * zStar + (h : ℤ) * (2 * zStar - 1) ≡ z [ZMOD (sR : ℤ)] := by
  let u := zStar
  let v := 2 * zStar - 1
  have huv : 0 ≤ u * v := by
    rcases le_or_gt u 0 with hu | hu
    · have hv : v ≤ 0 := by dsimp [v]; omega
      exact mul_nonneg_of_nonpos_of_nonpos hu hv
    · have hv : 0 ≤ v := by dsimp [v]; omega
      exact mul_nonneg hu.le hv
  have hgcd : Int.gcd u v = 1 := by
    have hd1 : (Int.gcd u v : ℤ) ∣ u := Int.gcd_dvd_left u v
    have hd2 : (Int.gcd u v : ℤ) ∣ v := Int.gcd_dvd_right u v
    have hd_one : (Int.gcd u v : ℤ) ∣ 1 := by
      have hlin : 2 * u - v = 1 := by dsimp [v]; ring
      rw [← hlin]
      exact Int.dvd_sub (dvd_mul_of_dvd_right hd1 (2 : ℤ)) hd2
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd_one)
  let B : ℤ := (|u| - 1) * (|v| - 1)
  have hsR_posZ : (0 : ℤ) < (sR : ℤ) := by omega
  let zMod : ℤ := z % (sR : ℤ)
  have hzMod_nn : 0 ≤ zMod := Int.emod_nonneg _ hsR_posZ.ne'
  have hzMod_lt : zMod < (sR : ℤ) := Int.emod_lt_of_pos _ hsR_posZ
  have hzMod_eq : zMod ≡ z [ZMOD (sR : ℤ)] := Int.mod_modEq z (sR : ℤ)
  have hB_le_nat : B ≤ (B.natAbs : ℤ) := Int.le_natAbs
  rcases lt_or_ge 0 u with hu_pos | hu_nonpos
  · have hv_pos : 0 < v := by dsimp [v]; omega
    let w : ℤ := zMod + (sR : ℤ) * (B.natAbs + 1 : ℤ)
    have hw_pos : 0 < w := by
      have hmul_pos : 0 < (sR : ℤ) * (B.natAbs + 1 : ℤ) := by nlinarith
      linarith
    have hbw : B ≤ |w| := by
      rw [abs_of_pos hw_pos]
      have hsR1 : (1 : ℤ) ≤ (sR : ℤ) := by omega
      have hmul : (B.natAbs + 1 : ℤ) ≤ (sR : ℤ) * (B.natAbs + 1 : ℤ) := by nlinarith
      linarith
    have hw_mod : w ≡ z [ZMOD (sR : ℤ)] := by
      have hw_zMod : w ≡ zMod [ZMOD (sR : ℤ)] := by
        dsimp [w]
        exact Int.modEq_add_fac_self
      exact hw_zMod.trans hzMod_eq
    obtain ⟨g, h, hgh⟩ :=
      exists_nat_add_mul_eq_of_same_sign huv hgcd
        (mul_nonneg hu_pos.le hw_pos.le) (mul_nonneg hv_pos.le hw_pos.le) hbw
    refine ⟨g, h, ?_⟩
    rw [← hgh]
    exact hw_mod
  · have hv_neg : v ≤ 0 := by dsimp [v]; omega
    let w : ℤ := zMod - (B.natAbs + 2 : ℤ) * (sR : ℤ)
    have hw_neg : w ≤ 0 := by
      have hmul : 2 * (sR : ℤ) ≤ (B.natAbs + 2 : ℤ) * (sR : ℤ) := by nlinarith
      linarith
    have hbw : B ≤ |w| := by
      rw [abs_of_nonpos hw_neg]
      have hmul : (B.natAbs + 1 : ℤ) * (sR : ℤ) ≤ (B.natAbs + 2 : ℤ) * (sR : ℤ) - (sR : ℤ) := by
        ring_nf; rfl
      have hsR1 : (1 : ℤ) ≤ (sR : ℤ) := by omega
      have hle_mul : (B.natAbs + 1 : ℤ) ≤ (B.natAbs + 1 : ℤ) * (sR : ℤ) := by nlinarith
      linarith
    have hw_mod : w ≡ z [ZMOD (sR : ℤ)] := by
      have hw_zMod : w ≡ zMod [ZMOD (sR : ℤ)] := by
        have hw_eq : w = zMod + (sR : ℤ) * (-(B.natAbs + 2 : ℤ)) := by dsimp [w]; ring
        rw [hw_eq]
        exact Int.modEq_add_fac_self
      exact hw_zMod.trans hzMod_eq
    obtain ⟨g, h, hgh⟩ :=
      exists_nat_add_mul_eq_of_same_sign huv hgcd
        (mul_nonneg_of_nonpos_of_nonpos hu_nonpos hw_neg)
        (mul_nonneg_of_nonpos_of_nonpos hv_neg hw_neg) hbw
    refine ⟨g, h, ?_⟩
    rw [← hgh]
    exact hw_mod

private lemma exists_pos_add_modEq {sR : ℕ} (hsR : 0 < sR) (T y : ℤ) :
    ∃ j : ℕ, 0 < j ∧ T + (j : ℤ) ≡ y [ZMOD (sR : ℤ)] := by
  have hsR_posZ : (0 : ℤ) < (sR : ℤ) := by omega
  let rem : ℤ := (y - T) % (sR : ℤ)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ hsR_posZ.ne'
  let j : ℕ := rem.toNat + sR
  have hj_pos : 0 < j := by omega
  have hj_cast : (j : ℤ) = rem + (sR : ℤ) := by
    dsimp [j]
    rw [Int.toNat_of_nonneg hrem_nn]
  refine ⟨j, hj_pos, ?_⟩
  have hrem_mod : rem ≡ y - T [ZMOD (sR : ℤ)] := Int.mod_modEq _ _
  have h1 : rem + (sR : ℤ) ≡ rem [ZMOD (sR : ℤ)] := by simp
  have hj_mod : (j : ℤ) ≡ y - T [ZMOD (sR : ℤ)] := by
    rw [hj_cast]
    exact h1.trans hrem_mod
  have hadd := (Int.ModEq.refl T).add hj_mod
  simpa [sub_eq_add_neg, add_assoc] using hadd

/-- Given `b ≥ 2` and positive `m, r`, there exists a positive multiple `mBar` of `m`
such that `gcd(s_b(mBar), s_b(r)) = gcd(s_b(m), s_b(r), b - 1)`. -/
theorem exists_mul_gcd_sum_digits_eq {b m r : ℕ} (hb : 2 ≤ b) (hm : 0 < m) (hr : 0 < r) :
    ∃ mBar : ℕ, 0 < mBar ∧ m ∣ mBar ∧
      Nat.gcd (Nat.digits b mBar).sum (Nat.digits b r).sum =
        Nat.gcd (Nat.digits b m).sum (Nat.gcd (Nat.digits b r).sum (b - 1)) := by
  obtain ⟨i₀, hi₀_dvd, hi₀_low, _⟩ := exists_lowest_nonzero_digit hb hm
  obtain ⟨mStar, L, hmStar_pos, hm_dvd_mStar, hbi_dvd_mStar, hiL_add,
    hmStar_lo, hmStar_hi, hmStar_dig0, hmStar_dig1⟩ :=
    exists_good_mStar hb hm hi₀_dvd hi₀_low
  let mStarStar := (b ^ (L - i₀) + 1) * mStar
  have hm_dvd_mStarStar : m ∣ mStarStar := dvd_trans hm_dvd_mStar (dvd_mul_left mStar _)
  have hmStarStar_sum :
      ((Nat.digits b mStarStar).sum : ℤ) =
        2 * ((Nat.digits b mStar).sum : ℤ) - ((b : ℤ) - 1) :=
    sum_digits_mStarStar hb (by omega) hbi_dvd_mStar hmStar_lo hmStar_hi hmStar_dig0 hmStar_dig1
  let sR := (Nat.digits b r).sum
  let sM := (Nat.digits b m).sum
  let d := Nat.gcd sM (Nat.gcd sR (b - 1))
  have hsR_pos : 0 < sR := sum_digits_pos hr
  obtain ⟨x, y, z, hbez⟩ := exists_bezout_three sR sM (b - 1)
  have hbez' : x * (sR : ℤ) + y * (sM : ℤ) + z * ((b : ℤ) - 1) = (d : ℤ) := by
    have hb1 : 1 ≤ b := by omega
    rwa [Int.natCast_sub hb1, Nat.cast_one] at hbez
  let yStar := mStar / m
  have hmStar_eq_ym : mStar = yStar * m := (Nat.div_mul_cancel hm_dvd_mStar).symm
  obtain ⟨zStar, hzStar⟩ := exists_int_sum_digits_mul_eq b m yStar
  have hmStar_sum :
      ((Nat.digits b mStar).sum : ℤ) = (yStar : ℤ) * (sM : ℤ) + zStar * ((b : ℤ) - 1) := by
    rw [hmStar_eq_ym]
    exact hzStar
  have hmStarStar_sum' :
      ((Nat.digits b mStarStar).sum : ℤ) =
        ((2 * yStar : ℕ) : ℤ) * (sM : ℤ) + (2 * zStar - 1) * ((b : ℤ) - 1) := by
    rw [hmStarStar_sum, hmStar_sum]
    push_cast
    ring
  obtain ⟨g, h, hgh_mod⟩ := exists_nat_mul_add_mul_modEq hsR_pos zStar z
  obtain ⟨j, hj_pos, hj_mod⟩ :=
    exists_pos_add_modEq hsR_pos ((g : ℤ) * (yStar : ℤ) + (h : ℤ) * (2 * (yStar : ℤ))) y
  let lenStar := (Nat.digits b mStar).length
  let lenStarStar := (Nat.digits b mStarStar).length
  let lenM := (Nat.digits b m).length
  let B₁ := ∑ ι ∈ Finset.range g, mStar * b ^ (ι * lenStar)
  let B₂ := ∑ ι ∈ Finset.range h, mStarStar * b ^ (ι * lenStarStar)
  let B₃ := ∑ ι ∈ Finset.range j, m * b ^ (ι * lenM)
  let mBar :=
    (∑ ι ∈ Finset.range g, mStar * b ^ (ι * lenStar)) +
      (∑ ι ∈ Finset.range h, mStarStar * b ^ (ι * lenStarStar + g * lenStar)) +
      (∑ ι ∈ Finset.range j, m * b ^ (ι * lenM + g * lenStar + h * lenStarStar))
  have hmBar_pos : 0 < mBar := by
    have h0_mem : 0 ∈ Finset.range j := Finset.mem_range.mpr hj_pos
    have hterm_pos : 0 < m * b ^ (0 * lenM + g * lenStar + h * lenStarStar) :=
      Nat.mul_pos hm (pow_pos (by omega) _)
    have hsum3_pos :
        0 < ∑ ι ∈ Finset.range j, m * b ^ (ι * lenM + g * lenStar + h * lenStarStar) :=
      lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum
          (f := fun ι ↦ m * b ^ (ι * lenM + g * lenStar + h * lenStarStar))
          (fun _ _ ↦ Nat.zero_le _) h0_mem)
    exact lt_of_lt_of_le hsum3_pos (Nat.le_add_left _ _)
  have hm_dvd_mBar : m ∣ mBar := by
    refine dvd_add (dvd_add ?_ ?_) ?_
    · exact Finset.dvd_sum fun _ _ ↦ dvd_mul_of_dvd_left hm_dvd_mStar _
    · exact Finset.dvd_sum fun _ _ ↦ dvd_mul_of_dvd_left hm_dvd_mStarStar _
    · exact Finset.dvd_sum fun _ _ ↦ dvd_mul_right m _
  have hmBar_eq : mBar = B₁ + b ^ (g * lenStar) * (B₂ + b ^ (h * lenStarStar) * B₃) := by
    have hsum2 :
        (∑ ι ∈ Finset.range h, mStarStar * b ^ (ι * lenStarStar + g * lenStar)) =
          b ^ (g * lenStar) * B₂ := by
      dsimp [B₂]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      rw [pow_add]
      ring
    have hsum3 :
        (∑ ι ∈ Finset.range j, m * b ^ (ι * lenM + g * lenStar + h * lenStarStar)) =
          b ^ (g * lenStar) * (b ^ (h * lenStarStar) * B₃) := by
      dsimp [B₃]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      rw [pow_add, pow_add]
      ring
    dsimp [mBar, B₁]
    rw [hsum2, hsum3]
    ring
  have hB₁ := digits_repeatBlock_length_and_sum hb mStar g
  have hB₂ := digits_repeatBlock_length_and_sum hb mStarStar h
  have hB₃ := digits_repeatBlock_length_and_sum hb m j
  have hdigits_mBar :
      (Nat.digits b mBar).sum =
        g * (Nat.digits b mStar).sum + h * (Nat.digits b mStarStar).sum + j * sM := by
    have hb_pos : 0 < b := by omega
    have h23 :
        Nat.digits b (B₂ + b ^ (Nat.digits b B₂).length * B₃) =
          Nat.digits b B₂ ++ Nat.digits b B₃ :=
      (Nat.digits_append_digits hb_pos).symm
    have h123 :
        Nat.digits b (B₁ + b ^ (Nat.digits b B₁).length * (B₂ + b ^ (h * lenStarStar) * B₃)) =
          Nat.digits b B₁ ++ Nat.digits b (B₂ + b ^ (h * lenStarStar) * B₃) :=
      (Nat.digits_append_digits hb_pos).symm
    rw [hmBar_eq, ← hB₁.1, h123, List.sum_append, ← hB₂.1, h23, List.sum_append,
      hB₁.2, hB₂.2, hB₃.2]
    ring
  have hmBar_cast :
      ((Nat.digits b mBar).sum : ℤ) =
        ((g : ℤ) * (yStar : ℤ) + (h : ℤ) * (2 * (yStar : ℤ)) + (j : ℤ)) * (sM : ℤ) +
          ((g : ℤ) * zStar + (h : ℤ) * (2 * zStar - 1)) * ((b : ℤ) - 1) := by
    rw [hdigits_mBar]
    push_cast [hmStar_sum, hmStarStar_sum']
    ring
  have hmBar_mod_Z : ((Nat.digits b mBar).sum : ℤ) ≡ (d : ℤ) [ZMOD (sR : ℤ)] := by
    have h1 :
        ((Nat.digits b mBar).sum : ℤ) ≡
          y * (sM : ℤ) + z * ((b : ℤ) - 1) [ZMOD (sR : ℤ)] := by
      rw [hmBar_cast]
      exact (hj_mod.mul_right (sM : ℤ)).add (hgh_mod.mul_right ((b : ℤ) - 1))
    have h2 : y * (sM : ℤ) + z * ((b : ℤ) - 1) ≡ (d : ℤ) [ZMOD (sR : ℤ)] := by
      have heq : y * (sM : ℤ) + z * ((b : ℤ) - 1) = (d : ℤ) + (sR : ℤ) * (-x) := by
        linear_combination hbez'
      rw [heq]
      exact Int.modEq_add_fac_self
    exact h1.trans h2
  have hmBar_mod : (Nat.digits b mBar).sum ≡ d [MOD sR] :=
    Int.natCast_modEq_iff.mp hmBar_mod_Z
  have hd_dvd_sR : d ∣ sR := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgcd_eq : Nat.gcd (Nat.digits b mBar).sum sR = d := by
    rw [hmBar_mod.gcd_eq, Nat.gcd_eq_left hd_dvd_sR]
  exact ⟨mBar, hmBar_pos, hm_dvd_mBar, hgcd_eq⟩

/-- Counterexample showing that an unrestricted multiple `m''` of `m'` whose leading base-`b`
digit is at least `b / 2` can overflow the leading digit when forming `b ^ 2 * m'' + m'`:
for `b = 10`, `m = 101`, `a = 9 ≤ b - 1`, `m' = a * m = 909`, `m'' = 11 * m' = 9999`,
`10 ^ 2 * 9999 + 909 = 1000809` has leading digit `1 < 5`. -/
theorem propMultiple_overflow_counterexample :
    ∃ b m a m' m'' : ℕ,
      2 ≤ b ∧ 0 < m ∧ m % b ≠ 0 ∧ a ≤ b - 1 ∧ m' = a * m ∧
      (b + 1) / 2 ≤ m' % b ∧ m' / b % b ≠ b - 1 ∧
      0 < m'' ∧ m' ∣ m'' ∧
      (b + 1) / 2 ≤ m'' / b ^ Nat.log b m'' % b ∧
      (b ^ 2 * m'' + m') / b ^ Nat.log b (b ^ 2 * m'' + m') % b < (b + 1) / 2 := by
  refine ⟨10, 101, 9, 909, 9999, by omega, by omega, by omega, by omega, by norm_num,
    by omega, by omega, by omega, ⟨11, by norm_num⟩, ?_, ?_⟩
  · have hlog1 : Nat.log 10 9999 = 3 :=
      Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    rw [hlog1]
    norm_num
  · have hlog2 : Nat.log 10 (10 ^ 2 * 9999 + 909) = 6 :=
      Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    rw [hlog2]
    norm_num

end Papers.arxiv_2303_06534
