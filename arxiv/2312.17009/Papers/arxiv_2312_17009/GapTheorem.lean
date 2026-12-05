module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Ovsienko, Emmanuel Pedon,
   "Continued fractions for $q$-deformed real numbers, $\{-1,0,1\}$-Hankel determinants, and
   Somos-Gale-Robinson sequences", arXiv:2312.17009, https://arxiv.org/abs/2312.17009, DOI:
   https://doi.org/10.1016/j.aam.2024.102788. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17009.QReal

/-!
# The Gap Theorem and Shifted $q$-Series $\sigma_q(x)$

Formalization of Subsection 2.3 (Theorem 2.4 `\label{GapThm}` and Eq. `(2.8)` `\label{defSiq}`) of
Valentin Ovsienko and Emmanuel Pedon, *Continued fractions for $q$-deformed real numbers,
$\{-1,0,1\}$-Hankel determinants, and Somos-Gale-Robinson sequences*
(`main.tex`).

Building on `QReal.lean`, we prove both sharp regimes of the Gap Theorem
for `Papers.arxiv_2312_17009.qRealSeries` , exhibit the intended-domain irrational boundary
witness at
$x = \sqrt{2}$ showing why the leading-$1$ conclusion requires $k + \frac{1}{n + 1} \le x$, and
establish the shifted series $\sigma_q(x)$ (`Papers.arxiv_2312_17009.qRealShift`).

## Main declarations

- `Papers.arxiv_2312_17009.coeff_qRealSeries_eq_of_lt` ,
  `Papers.arxiv_2312_17009.pow_dvd_qRealSeries_sub_polyQInt` :
  wide-interval vanishing regime of the Gap Theorem on $k \le x < k + \frac{1}{n}$.
- `Papers.arxiv_2312_17009.coeff_qRealSeries_add_eq_one` : sharp leading-$1$ regime of the Gap
  Theorem on
  $k + \frac{1}{n + 1} \le x < k + \frac{1}{n}$.
- `Papers.arxiv_2312_17009.gapThm_counterexample_sqrt_two` : irrational counterexample at $x =
  \sqrt{2}$
  ($k = 1, n = 1$) establishing sharpness of the lower bound $k + \frac{1}{n + 1} \le x$.
- `Papers.arxiv_2312_17009.qRealShift`, `Papers.arxiv_2312_17009.X_mul_qRealShift_floor`,
  `Papers.arxiv_2312_17009.X_mul_qRealShift_eq_qRealSeries_sub`,
  `Papers.arxiv_2312_17009.qRealSeries_eq_polyQInt_add_pow_mul_qRealShift` : shifted series
  $\sigma_q(x)$ and
  its power series decomposition.

## Source correspondence

- `main.tex`, Subsection 2.3:
  - Theorem 2.4: `Papers.arxiv_2312_17009.coeff_qRealSeries_eq_of_lt`,
    `Papers.arxiv_2312_17009.pow_dvd_qRealSeries_sub_polyQInt` ,
    `Papers.arxiv_2312_17009.coeff_qRealSeries_add_eq_one` ,
    `Papers.arxiv_2312_17009.gapThm_counterexample_sqrt_two`.
  - Eq. `(2.8)`: `Papers.arxiv_2312_17009.qRealShift` ,
    `Papers.arxiv_2312_17009.X_mul_qRealShift_floor` ,
    `Papers.arxiv_2312_17009.X_mul_qRealShift_eq_qRealSeries_sub`,
    `Papers.arxiv_2312_17009.qRealSeries_eq_polyQInt_add_pow_mul_qRealShift`.

## Formalization Notes

- **Statement discrepancy in Theorem 2.4**: Theorem 2.4 states that for
  $k \in \mathbb{Z}_{\ge 0}$ and $n \in \mathbb{Z}_{> 0}$, the condition
  $k \le x < k + \frac{1}{n}$ implies
  $[x]_q = [k]_q + q^{k + n} + \kappa_{k + n + 1} q^{k + n + 1} + \cdots$ with leading gap
  coefficient $+1$ at $q^{k + n}$. In the proof, inverting $-m - 1 \le y < -m$ via $x = -1 / y$
  yields $\frac{1}{m + 1} \le x < \frac{1}{m}$ rather than $0 \le x < \frac{1}{m}$. Consequently:
  1. On the full interval $k \le x < k + \frac{1}{n}$, all coefficients strictly below degree
     $k + n$ match $[k]_q$ (`Papers.arxiv_2312_17009.coeff_qRealSeries_eq_of_lt`,
     `Papers.arxiv_2312_17009.pow_dvd_qRealSeries_sub_polyQInt`).
  2. The coefficient of $q^{k + n}$ equals $1$ on the sharp subinterval
     $k + \frac{1}{n + 1} \le x < k + \frac{1}{n}$
     (`Papers.arxiv_2312_17009.coeff_qRealSeries_add_eq_one`),
     whereas for $k \le x < k + \frac{1}{n + 1}$ that coefficient vanishes, as witnessed on
     $x = \sqrt{2}$ with $k = 1, n = 1$
     (`Papers.arxiv_2312_17009.gapThm_counterexample_sqrt_two`, where
     $[\sqrt{2}]_q$ has coefficient $0$ at $q^2$ and $1$ at $q^3$).
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2312_17009

private lemma neg_ringInverse_neg_gap {R : Type*} [CommRing R] {u : R} (hu : IsUnit u) :
    -Ring.inverse (-u) = Ring.inverse u := by
  calc
    -Ring.inverse (-u)
      = (-Ring.inverse (-u)) * (u * Ring.inverse u) := by
        rw [Ring.mul_inverse_cancel u hu, mul_one]
    _ = (Ring.inverse (-u) * (-u)) * Ring.inverse u := by ring
    _ = Ring.inverse u := by rw [Ring.inverse_mul_cancel (-u) hu.neg, one_mul]

private lemma constCoeff_ringInverse_one_gap {u : ℤ⟦X⟧} (hu : PowerSeries.constantCoeff u = 1) :
    PowerSeries.constantCoeff (Ring.inverse u) = 1 := by
  have hunit : IsUnit u := by rw [PowerSeries.isUnit_iff_constantCoeff, hu]; exact isUnit_one
  have hm := congrArg PowerSeries.constantCoeff (Ring.mul_inverse_cancel _ hunit)
  rwa [map_mul, hu, one_mul, map_one] at hm

private lemma qRealSeries_unit_interval_decomp {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ u : ℤ⟦X⟧, PowerSeries.constantCoeff u = 1 ∧
      qRealSeries t = (PowerSeries.X : ℤ⟦X⟧) ^ (-⌊-t⁻¹⌋ - 1).toNat * u := by
  let y : ℝ := -t⁻¹
  have hy_lt : y < -1 := by dsimp [y]; linarith [one_lt_inv₀ ht0 |>.mpr ht1]
  have hfly : ⌊y⌋ ≤ -2 := by
    have hlt : ⌊y⌋ < -1 := by rw [Int.floor_lt]; simpa using hy_lt
    omega
  let m : ℕ := (-⌊y⌋ - 1).toNat
  have hfl_eq : ⌊y⌋ = -((m + 1 : ℕ) : ℤ) := by dsimp [m]; omega
  let s : ℝ := y - (⌊y⌋ : ℝ)
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Int.floor_le y)
  have hs1 : s < 1 := by change y - (⌊y⌋ : ℝ) < 1; linarith [Int.lt_floor_add_one y]
  have hs_fl : ⌊s⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hs0, by simpa using hs1⟩
  have hs_const : PowerSeries.constantCoeff (qRealSeries s) = 0 := by
    rw [qRealSeries_def, hs_fl]
    simp [QAnalogue.polyQInt_one, constCoeff_ringInverse_one_gap (constantCoeff_qRealDenom s)]
  obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr hs_const
  let h : ℤ⟦X⟧ := (QAnalogue.polyQInt ℤ (m + 1) : ℤ⟦X⟧) - PowerSeries.X * g
  have hh_const : PowerSeries.constantCoeff h = 1 := by
    simp [h, constantCoeff_polyQInt_powerSeries (by omega : 1 ≤ m + 1)]
  have hh_unit : IsUnit h := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hh_const]; exact isUnit_one
  refine ⟨Ring.inverse h, constCoeff_ringInverse_one_gap hh_const, ?_⟩
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  have hy_decomp : y = s + ((-(m + 1 : ℕ) : ℤ) : ℝ) := by
    change y = (y - (⌊y⌋ : ℝ)) + ((-(m + 1 : ℕ) : ℤ) : ℝ); rw [hfl_eq]; push_cast; ring
  have hy_laurent : (qUnit : HahnSeries ℤ ℤ) * qRealLaurent y =
      -(((qUnit ^ (-(m : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
        HahnSeries.ofPowerSeries ℤ ℤ h) := by
    have hneg_succ : (-(m + 1 : ℕ) : ℤ) = Int.negSucc m := rfl
    have hpow_neg : (((qUnit⁻¹ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) ^ (m + 1)) =
        ((qUnit ^ (-(m + 1 : ℕ) : ℤ) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) := by
      rw [zpow_neg, ← inv_zpow, zpow_natCast, Units.val_pow_eq_pow_val]
    have hpow_mul : (qUnit : HahnSeries ℤ ℤ) *
        ((qUnit ^ (-(m + 1 : ℕ) : ℤ) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) =
        ((qUnit ^ (-(m : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) := by
      rw [← Units.val_mul, ← zpow_one_add, show (1 : ℤ) + -(m + 1 : ℕ) = -(m : ℤ) by omega]
    rw [hy_decomp, qRealLaurent_add_int, ← ofPowerSeries_qRealSeries hs0, hg]
    conv_lhs => rw [hneg_succ, QAnalogue.signedQInt_negSucc, ← hneg_succ]
    rw [hpow_neg, ← QAnalogue.signedQInt_natCast qUnit (m + 1), ← ofPowerSeries_polyQInt]
    simp only [h, map_sub]
    linear_combination
      (HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.X * g) -
        HahnSeries.ofPowerSeries ℤ ℤ (QAnalogue.polyQInt ℤ (m + 1) : ℤ⟦X⟧)) * hpow_mul
  have hu_prod : IsUnit (((qUnit ^ (-(m : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
      HahnSeries.ofPowerSeries ℤ ℤ h) :=
    (qUnit ^ (-(m : ℤ))).isUnit.mul (hh_unit.map (HahnSeries.ofPowerSeries ℤ ℤ))
  have hinv_qm : Ring.inverse ((qUnit ^ (-(m : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) =
      (qUnit : HahnSeries ℤ ℤ) ^ m := by
    rw [Ring.inverse_unit (qUnit ^ (-(m : ℤ))), ← zpow_neg, neg_neg, zpow_natCast,
      Units.val_pow_eq_pow_val]
  rw [ofPowerSeries_qRealSeries ht0.le, map_mul, map_pow, ofPowerSeries_X_eq_qUnit,
    hh_unit.map_ringInverse (HahnSeries.ofPowerSeries ℤ ℤ)]
  conv_lhs => rw [show t = -y⁻¹ by dsimp [y]; rw [inv_neg, neg_neg, inv_inv]]
  rw [qRealLaurent_neg_inv (by linarith : y ≠ 0), hy_laurent, neg_ringInverse_neg_gap hu_prod,
    Ring.inverse_mul (Or.inl (qUnit ^ (-(m : ℤ))).isUnit), hinv_qm, mul_comm]

/-- **Gap Theorem (wide-interval vanishing)**: for `k : ℕ`, `1 ≤ n`, and `k ≤ x < k + 1 / n`,
`qRealSeries x` agrees with `(QAnalogue.polyQInt ℤ k : ℤ⟦X⟧)` in every degree `j < k + n`. -/
theorem coeff_qRealSeries_eq_of_lt {k n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hkx : (k : ℝ) ≤ x) (hxn : x < (k : ℝ) + 1 / (n : ℝ)) {j : ℕ} (hj : j < k + n) :
    PowerSeries.coeff j (qRealSeries x) =
      PowerSeries.coeff j (QAnalogue.polyQInt ℤ k : ℤ⟦X⟧) := by
  let t : ℝ := x - (k : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr hkx
  have htn : t < 1 / (n : ℝ) := by dsimp [t]; linarith
  rw [show x = t + (k : ℝ) by dsimp [t]; ring, qRealSeries_add_nat ht0 k, map_add, add_comm]
  suffices hzero : PowerSeries.coeff j ((PowerSeries.X : ℤ⟦X⟧) ^ k * qRealSeries t) = 0 by
    rw [hzero, add_zero]
  rcases eq_or_lt_of_le ht0 with hteq | ht_pos
  · rw [← hteq, qRealSeries_zero, mul_zero, map_zero]
  · have ht1 : t < 1 :=
      htn.trans_le (div_le_one (Nat.cast_pos.mpr (by omega)) |>.mpr (by exact_mod_cast hn))
    obtain ⟨u, _, htu⟩ := qRealSeries_unit_interval_decomp ht_pos ht1
    have hfl_lt : ⌊-t⁻¹⌋ < -(n : ℤ) := by
      rw [Int.floor_lt]
      have hgt : (n : ℝ) < t⁻¹ := by
        have h1 := one_div_lt_one_div_of_lt ht_pos htn; rwa [one_div_one_div, one_div] at h1
      push_cast; linarith
    rw [htu, ← mul_assoc, ← pow_add, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (by omega : ¬ k + (-⌊-t⁻¹⌋ - 1).toNat ≤ j)]

/-- Divisibility form of the wide-interval Gap Theorem: for `k : ℕ`, `1 ≤ n`, and
`k ≤ x < k + 1 / n`, `X ^ (k + n)` divides `qRealSeries x - (QAnalogue.polyQInt ℤ k : ℤ⟦X⟧)`. -/
theorem pow_dvd_qRealSeries_sub_polyQInt {k n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hkx : (k : ℝ) ≤ x) (hxn : x < (k : ℝ) + 1 / (n : ℝ)) :
    (PowerSeries.X : ℤ⟦X⟧) ^ (k + n) ∣ (qRealSeries x - (QAnalogue.polyQInt ℤ k : ℤ⟦X⟧)) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro j hj; rw [map_sub, coeff_qRealSeries_eq_of_lt hn hkx hxn hj, sub_self]

/-- **Gap Theorem (sharp leading-one regime)**: for `k : ℕ`, `1 ≤ n`, and
`k + 1 / (n + 1) ≤ x < k + 1 / n`, the coefficient of `X ^ (k + n)` in `qRealSeries x` equals `1`.
-/
theorem coeff_qRealSeries_add_eq_one {k n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hlo : (k : ℝ) + 1 / ((n : ℝ) + 1) ≤ x) (hhi : x < (k : ℝ) + 1 / (n : ℝ)) :
    PowerSeries.coeff (k + n) (qRealSeries x) = 1 := by
  let t : ℝ := x - (k : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have ht_lo : 1 / ((n : ℝ) + 1) ≤ t := by dsimp [t]; linarith
  have ht_hi : t < 1 / (n : ℝ) := by dsimp [t]; linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos zero_lt_one hn1_pos) ht_lo
  have ht1 : t < 1 := ht_hi.trans_le (div_le_one hn_pos |>.mpr (by exact_mod_cast hn))
  obtain ⟨u, hu1, htu⟩ := qRealSeries_unit_interval_decomp ht_pos ht1
  have hinv_hi : t⁻¹ ≤ (n : ℝ) + 1 := by
    have h1 := one_div_le_one_div_of_le (div_pos zero_lt_one hn1_pos) ht_lo
    rwa [one_div_one_div, one_div] at h1
  have hinv_lo : (n : ℝ) < t⁻¹ := by
    have h1 := one_div_lt_one_div_of_lt ht_pos ht_hi; rwa [one_div_one_div, one_div] at h1
  have hfl : ⌊-t⁻¹⌋ = -((n + 1 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
  have hm_eq : (-⌊-t⁻¹⌋ - 1).toNat = n := by rw [hfl]; omega
  rw [show x = t + (k : ℝ) by dsimp [t]; ring, qRealSeries_add_nat ht_pos.le k, htu, hm_eq,
    ← mul_assoc, ← pow_add, map_add, coeff_polyQInt_powerSeries,
    ite_eq_right (by omega : ¬ k + n < k), add_zero]
  have hmul := PowerSeries.coeff_X_pow_mul u (k + n) 0
  rw [zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply, hu1] at hmul
  exact hmul

/-- Intended-domain irrational counterexample showing the necessity of the sharp lower bound
`k + 1 / (n + 1) ≤ x` for the leading-$1$ conclusion of the Gap Theorem: at `k = 1`, `n = 1`, and
`x = √2`, one has `1 ≤ √2 < 1 + 1 / 1` and `Irrational √2`, yet the coefficient of `X ^ (1 + 1)`
in `qRealSeries √2` is `0` (while the coefficient of `X ^ (1 + 2)` is `1`). -/
theorem gapThm_counterexample_sqrt_two :
    (1 : ℝ) ≤ Real.sqrt 2 ∧
      Real.sqrt 2 < (1 : ℝ) + 1 / (1 : ℝ) ∧
      Irrational (Real.sqrt 2) ∧
      PowerSeries.coeff (1 + 1) (qRealSeries (Real.sqrt 2)) = 0 ∧
      PowerSeries.coeff (1 + 2) (qRealSeries (Real.sqrt 2)) = 1 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hge1 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hlt_3_2 : Real.sqrt 2 < ((1 : ℕ) : ℝ) + 1 / ((2 : ℕ) : ℝ) := by
    push_cast; nlinarith [Real.sqrt_nonneg 2]
  have hge_4_3 : ((1 : ℕ) : ℝ) + 1 / (((2 : ℕ) : ℝ) + 1) ≤ Real.sqrt 2 := by
    push_cast; nlinarith [Real.sqrt_nonneg 2]
  have hc2 : PowerSeries.coeff (1 + 1) (qRealSeries (Real.sqrt 2)) = 0 := by
    have hge1' : ((1 : ℕ) : ℝ) ≤ Real.sqrt 2 := by push_cast; exact hge1
    rw [coeff_qRealSeries_eq_of_lt (k := 1) (n := 2) (by omega) hge1' hlt_3_2 (by omega),
      coeff_polyQInt_powerSeries, ite_eq_right (by omega : ¬ 1 + 1 < 1)]
  have hc3 : PowerSeries.coeff (1 + 2) (qRealSeries (Real.sqrt 2)) = 1 :=
    coeff_qRealSeries_add_eq_one (k := 1) (n := 2) (by omega) hge_4_3 hlt_3_2
  exact ⟨hge1, by push_cast at hlt_3_2; linarith, irrational_sqrt_two, hc2, hc3⟩

/-- The shifted $q$-series $\sigma_q(x) = q^{-1} [x - \lfloor x \rfloor]_q \in
\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def qRealShift (x : ℝ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun i ↦ PowerSeries.coeff (i + 1) (qRealSeries (x - (⌊x⌋ : ℝ)))

/-- Definitional unfolding of `qRealShift`. -/
theorem qRealShift_def (x : ℝ) :
    qRealShift x =
      PowerSeries.mk fun i ↦ PowerSeries.coeff (i + 1) (qRealSeries (x - (⌊x⌋ : ℝ))) := by rfl

@[simp, grind =]
theorem coeff_qRealShift (x : ℝ) (i : ℕ) :
    PowerSeries.coeff i (qRealShift x) =
      PowerSeries.coeff (i + 1) (qRealSeries (x - (⌊x⌋ : ℝ))) :=
  PowerSeries.coeff_mk i _

@[simp, grind =]
theorem qRealShift_add_int (x : ℝ) (m : ℤ) : qRealShift (x + (m : ℝ)) = qRealShift x := by
  have hsub : (x + (m : ℝ)) - (⌊x + (m : ℝ)⌋ : ℝ) = x - (⌊x⌋ : ℝ) := by
    rw [Int.floor_add_intCast]; push_cast; ring
  rw [qRealShift_def, qRealShift_def, hsub]

/-- Unconditional shift identity `X * qRealShift x = qRealSeries (x - ⌊x⌋)` in `ℤ⟦X⟧`. -/
theorem X_mul_qRealShift_floor (x : ℝ) :
    PowerSeries.X * qRealShift x = qRealSeries (x - (⌊x⌋ : ℝ)) := by
  have hlo : ((0 : ℕ) : ℝ) ≤ x - (⌊x⌋ : ℝ) := by
    rw [Nat.cast_zero]; exact sub_nonneg.mpr (Int.floor_le x)
  have hhi : x - (⌊x⌋ : ℝ) < ((0 : ℕ) : ℝ) + 1 / ((1 : ℕ) : ℝ) := by
    rw [Nat.cast_zero, Nat.cast_one]; linarith [Int.lt_floor_add_one x]
  ext j
  cases j with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X,
      zero_mul, coeff_qRealSeries_eq_of_lt (k := 0) (n := 1) (by omega) hlo hhi (by omega),
      coeff_polyQInt_powerSeries, ite_eq_right (by omega : ¬ 0 < 0)]
  | succ i => rw [PowerSeries.coeff_succ_X_mul, coeff_qRealShift]

/-- When `k ≤ x < k + 1` for `k : ℕ`, `X * qRealShift x = qRealSeries (x - k)`. -/
theorem X_mul_qRealShift_eq_qRealSeries_sub {k : ℕ} {x : ℝ}
    (hkx : (k : ℝ) ≤ x) (hxk : x < (k : ℝ) + 1) :
    PowerSeries.X * qRealShift x = qRealSeries (x - (k : ℝ)) := by
  have hfl : ⌊x⌋ = (k : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hkx, by exact_mod_cast hxk⟩
  simpa [hfl] using X_mul_qRealShift_floor x

/-- Decomposition `[x]_q = [k]_X + X ^ (k + 1) * \sigma_q(x)` in `ℤ⟦X⟧` when `k ≤ x < k + 1`. -/
theorem qRealSeries_eq_polyQInt_add_pow_mul_qRealShift {k : ℕ} {x : ℝ}
    (hkx : (k : ℝ) ≤ x) (hxk : x < (k : ℝ) + 1) :
    qRealSeries x =
      (QAnalogue.polyQInt ℤ k : ℤ⟦X⟧) + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1) * qRealShift x := by
  have hsub_nonneg : 0 ≤ x - (k : ℝ) := sub_nonneg.mpr hkx
  conv_lhs => rw [show x = (x - (k : ℝ)) + (k : ℝ) by ring]
  rw [qRealSeries_add_nat hsub_nonneg k, ← X_mul_qRealShift_eq_qRealSeries_sub hkx hxk]; ring

end Papers.arxiv_2312_17009
