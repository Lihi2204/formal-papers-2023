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

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import PaperLib.RingTheory.PowerSeries.ContinuedFraction
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.HahnSeries.PowerSeries

/-!
# $q$-Deformed Real Numbers via Hirzebruch--Jung Continued Fractions

Foundations of $q$-deformed real numbers following Valentin Ovsienko and Emmanuel Pedon,
*Continued fractions for $q$-deformed real numbers, $\{-1,0,1\}$-Hankel determinants, and
Somos-Gale-Robinson sequences* (`main.tex`, Subsection 1.2 and
Section 2, Subsections 2.1--2.2).

Every real number $x \in \mathbb{R}$ admits a canonical strict upper Hirzebruch--Jung expansion
$x = \llbracket c_1, c_2, \ldots \rrbracket$ with $c_k \ge 2$ for all $k \ge 2$, whose formal
Thron-type continued-fraction denominator `Papers.arxiv_2312_17009.qRealDenom x` converges in
$\mathbb{Z}\llbracket X \rrbracket$ to a unit with constant term $1$. This defines the
$q$-deformed real number `Papers.arxiv_2312_17009.qRealLaurent x` in
$\mathbb{Z}((q)) = \mathrm{HahnSeries}\,\mathbb{Z}\,\mathbb{Z}$ for all $x \in \mathbb{R}$ and
its power series representative `Papers.arxiv_2312_17009.qRealSeries x` in $\mathbb{Z}\llbracket
X \rrbracket$
for $x \ge 0$. We prove integer evaluations, finite and infinite Hirzebruch--Jung continued-fraction
characterizations, formal convergent stabilization, integer translation recurrences, unit
invertibility, and negative-reciprocal invariance.

## Main declarations

- `Papers.arxiv_2312_17009.qUnit`: canonical uniformizer
  $q \in (\mathrm{HahnSeries}\,\mathbb{Z}\,\mathbb{Z})^\times$.
- `Papers.arxiv_2312_17009.hjUpperDigit` , `Papers.arxiv_2312_17009.hjUpperNext` ,
  `Papers.arxiv_2312_17009.hjUpperIter` ,
  `Papers.arxiv_2312_17009.hjUpperSeq`: strict upper Hirzebruch--Jung algorithm on $\mathbb{R}$.
- `Papers.arxiv_2312_17009.qRealDenom` , `Papers.arxiv_2312_17009.qRealLaurent` ,
  `Papers.arxiv_2312_17009.qRealSeries` ,
  `Papers.arxiv_2312_17009.ofPowerSeries_qRealSeries` : canonical $q$-deformed reals in
  $\mathbb{Z}((q))$ and
  $\mathbb{Z}\llbracket X \rrbracket$.
- `Papers.arxiv_2312_17009.hjEvalReal` , `Papers.arxiv_2312_17009.hjEvalQ` ,
  `Papers.arxiv_2312_17009.hjConvQ` ,
  `Papers.arxiv_2312_17009.qRealLaurent_hjEvalReal` ,
  `Papers.arxiv_2312_17009.coeff_hjConvQ_eq_coeff_qRealLaurent` ,
  `Papers.arxiv_2312_17009.qRealLaurent_hj_step` : Hirzebruch--Jung evaluation, stabilization,
  and step recurrence.
- `Papers.arxiv_2312_17009.qRealLaurent_add_one` ,
  `Papers.arxiv_2312_17009.qRealLaurent_add_int` ,
  `Papers.arxiv_2312_17009.qRealSeries_add_one`, `Papers.arxiv_2312_17009.qRealSeries_add_nat`,
  `Papers.arxiv_2312_17009.qUnit_mul_qRealLaurent_mul_neg_inv` ,
  `Papers.arxiv_2312_17009.isUnit_qRealLaurent` ,
  `Papers.arxiv_2312_17009.qRealLaurent_neg_inv` : translation, unit, and negative-reciprocal
  identities.

## Source correspondence

- `main.tex`, Subsection 1.2 & Section 2:
  - Eq. `(1.3)`: `Papers.arxiv_2312_17009.qRealSeries_natCast` ,
    `Papers.arxiv_2312_17009.qRealLaurent_intCast` .
  - Definition 2.1, Eq. `(2.1)`:
    `Papers.arxiv_2312_17009.qRealDenom` , `Papers.arxiv_2312_17009.qRealLaurent` ,
    `Papers.arxiv_2312_17009.qRealSeries` ,
    `Papers.arxiv_2312_17009.ofPowerSeries_qRealSeries` ,
    `Papers.arxiv_2312_17009.qRealSeries_eq_cfLimit_hjUpper` ,
    `Papers.arxiv_2312_17009.qRealLaurent_hjEvalReal` ,
    `Papers.arxiv_2312_17009.coeff_hjConvQ_eq_coeff_qRealLaurent` ,
    `Papers.arxiv_2312_17009.qRealLaurent_hj_step`.
  - Subsection 2.2, Eq. `(2.6)`, Eq. `(2.7)`:
    `Papers.arxiv_2312_17009.qRealLaurent_add_one` ,
    `Papers.arxiv_2312_17009.qRealLaurent_add_int` ,
    `Papers.arxiv_2312_17009.qRealSeries_add_one` ,
    `Papers.arxiv_2312_17009.qRealSeries_add_nat` ,
    `Papers.arxiv_2312_17009.isUnit_qRealLaurent` ,
    `Papers.arxiv_2312_17009.qRealLaurent_neg_inv` .

## Formalization Notes

None.
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2312_17009

/-! ### Uniformizer in $\mathbb{Z}((q))$ and Power Series Bridges -/

/-- The canonical invertible uniformizer
$q \in (\mathrm{HahnSeries}\,\mathbb{Z}\,\mathbb{Z})^\times$ with `val = single 1 1` and
`inv = single (-1) 1`. -/
noncomputable def qUnit : (HahnSeries ℤ ℤ)ˣ where
  val := HahnSeries.single 1 1
  inv := HahnSeries.single (-1) 1
  val_inv := by simp [HahnSeries.single_mul_single]
  inv_val := by simp [HahnSeries.single_mul_single]

@[simp, grind =]
theorem coe_qUnit : (qUnit : HahnSeries ℤ ℤ) = HahnSeries.single 1 1 := by rfl

@[simp, grind =]
theorem coe_qUnit_inv :
    ((qUnit⁻¹ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) = HahnSeries.single (-1) 1 := by rfl

@[simp, grind =]
theorem coe_qUnit_zpow (k : ℤ) :
    ((qUnit ^ k : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) = HahnSeries.single k 1 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, Units.val_mul, ih, coe_qUnit, HahnSeries.single_mul_single, one_mul]
  | pred m ih =>
    rw [zpow_sub_one, Units.val_mul, ih, coe_qUnit_inv, HahnSeries.single_mul_single, one_mul,
      sub_eq_add_neg]

/-- Natural power of `(qUnit : HahnSeries ℤ ℤ)` as a single monomial. -/
@[grind =]
theorem coe_qUnit_pow (n : ℕ) : (qUnit : HahnSeries ℤ ℤ) ^ n = HahnSeries.single (n : ℤ) 1 := by
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, coe_qUnit_zpow]

/-- Coefficient shift under multiplication by `qUnit ^ k`. -/
@[grind =]
theorem coeff_qUnit_zpow_mul (k : ℤ) (f : HahnSeries ℤ ℤ) (m : ℤ) :
    (((qUnit ^ k : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) * f).coeff m = f.coeff (m - k) := by
  rw [coe_qUnit_zpow]
  have hm : m = (m - k) + k := by omega
  conv_lhs => rw [hm]
  rw [HahnSeries.coeff_single_mul_add, one_mul]

/-- Embedding `PowerSeries.X` into `HahnSeries ℤ ℤ` yields `(qUnit : HahnSeries ℤ ℤ)`. -/
theorem ofPowerSeries_X_eq_qUnit :
    HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.X : ℤ⟦X⟧) = (qUnit : HahnSeries ℤ ℤ) := by
  rw [HahnSeries.ofPowerSeries_X, coe_qUnit]

private lemma coe_polyQInt_powerSeries (n : ℕ) :
    ((QAnalogue.polyQInt ℤ n : ℤ[X]) : ℤ⟦X⟧) = QAnalogue.qInt (PowerSeries.X : ℤ⟦X⟧) n := by
  induction n with
  | zero => simp [QAnalogue.polyQInt_zero, QAnalogue.qInt_zero]
  | succ n ih =>
    rw [QAnalogue.polyQInt_succ, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X, ih,
      QAnalogue.qInt_succ]

/-- Degree-`j` coefficient of `(QAnalogue.polyQInt ℤ n : ℤ⟦X⟧)`. -/
theorem coeff_polyQInt_powerSeries (n j : ℕ) :
    PowerSeries.coeff j (QAnalogue.polyQInt ℤ n : ℤ⟦X⟧) = if j < n then 1 else 0 := by
  rw [Polynomial.coeff_coe]
  induction n with
  | zero => simp [QAnalogue.polyQInt_zero]
  | succ n ih =>
    rw [QAnalogue.polyQInt_succ, Polynomial.coeff_add, ih, Polynomial.coeff_X_pow]
    by_cases hjn : j < n
    · simp [hjn, show j ≠ n by omega, show j < n + 1 by omega]
    · by_cases hjeq : j = n
      · subst hjeq; simp
      · simp [hjn, hjeq, show ¬ j < n + 1 by omega]

/-- For `1 ≤ n`, `(QAnalogue.polyQInt ℤ n : ℤ⟦X⟧)` has constant coefficient `1`. -/
theorem constantCoeff_polyQInt_powerSeries {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.constantCoeff (QAnalogue.polyQInt ℤ n : ℤ⟦X⟧) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_polyQInt_powerSeries]
  simp [show 0 < n by omega]

/-- Embedding `(QAnalogue.polyQInt ℤ n : ℤ⟦X⟧)` into `HahnSeries ℤ ℤ` recovers
`QAnalogue.signedQInt qUnit n`. -/
theorem ofPowerSeries_polyQInt (n : ℕ) :
    HahnSeries.ofPowerSeries ℤ ℤ (QAnalogue.polyQInt ℤ n : ℤ⟦X⟧) =
      QAnalogue.signedQInt qUnit (n : ℤ) := by
  rw [coe_polyQInt_powerSeries, QAnalogue.map_qInt, ofPowerSeries_X_eq_qUnit,
    QAnalogue.signedQInt_natCast]

/-- Negative-degree coefficients of `HahnSeries.ofPowerSeries ℤ ℤ f` vanish. -/
theorem coeff_ofPowerSeries_neg {f : ℤ⟦X⟧} {d : ℤ} (hd : d < 0) :
    (HahnSeries.ofPowerSeries ℤ ℤ f).coeff d = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
  rintro ⟨n, _, heq⟩; change (n : ℤ) = d at heq; omega

private lemma ringInverse_sub_ringInverse {R : Type*} [CommRing R] {u v : R}
    (hu : IsUnit u) (hv : IsUnit v) :
    Ring.inverse u - Ring.inverse v = (v - u) * Ring.inverse u * Ring.inverse v := by
  calc
    Ring.inverse u - Ring.inverse v
      = (v * Ring.inverse v) * Ring.inverse u - (u * Ring.inverse u) * Ring.inverse v := by
        rw [Ring.mul_inverse_cancel _ hv, Ring.mul_inverse_cancel _ hu, one_mul, one_mul]
    _ = (v - u) * Ring.inverse u * Ring.inverse v := by ring

private lemma cfLimit_one_add_X_neg_X :
    PowerSeries.cfLimit (fun _ : ℕ ↦ (1 + PowerSeries.X : ℤ⟦X⟧))
      (fun _ : ℕ ↦ -(PowerSeries.X : ℤ⟦X⟧)) = (1 : ℤ⟦X⟧) :=
  (PowerSeries.eq_cfLimit_const_of_eq_add_mul_inv (by simp) (by simp) (by simp)).symm

/-! ### Strict Upper Hirzebruch--Jung Continued-Fraction Expansion -/

/-- Strict upper Hirzebruch--Jung integer digit `⌊x⌋ + 1` of a real number `x`. -/
noncomputable def hjUpperDigit (x : ℝ) : ℤ := ⌊x⌋ + 1

/-- Definitional unfolding of `hjUpperDigit`. -/
theorem hjUpperDigit_def (x : ℝ) : hjUpperDigit x = ⌊x⌋ + 1 := by rfl

@[simp, grind =]
theorem hjUpperDigit_intCast (m : ℤ) : hjUpperDigit (m : ℝ) = m + 1 := by simp [hjUpperDigit_def]

@[simp, grind =]
theorem hjUpperDigit_add_int (x : ℝ) (m : ℤ) :
    hjUpperDigit (x + (m : ℝ)) = hjUpperDigit x + m := by
  rw [hjUpperDigit_def, hjUpperDigit_def, Int.floor_add_intCast]; omega

/-- On irrational real numbers, `hjUpperDigit x` equals the ceiling `⌈x⌉`. -/
theorem hjUpperDigit_eq_ceil_of_irrational {x : ℝ} (hx : Irrational x) :
    hjUpperDigit x = ⌈x⌉ := by
  rw [hjUpperDigit_def, eq_comm, Int.ceil_eq_iff]
  refine ⟨?_, by push_cast; exact (Int.lt_floor_add_one x).le⟩
  rcases lt_or_eq_of_le (Int.floor_le x) with hlt | heq
  · push_cast; linarith
  · exact (hx.ne_int ⌊x⌋ heq.symm).elim

/-- Strict upper Hirzebruch--Jung remainder map `x ↦ ((⌊x⌋ + 1) - x)⁻¹` on `ℝ`. -/
noncomputable def hjUpperNext (x : ℝ) : ℝ := (((⌊x⌋ + 1 : ℤ) : ℝ) - x)⁻¹

/-- Definitional unfolding of `hjUpperNext`. -/
theorem hjUpperNext_def (x : ℝ) : hjUpperNext x = (((⌊x⌋ + 1 : ℤ) : ℝ) - x)⁻¹ := by rfl

/-- Every strict upper Hirzebruch--Jung remainder satisfies `1 ≤ hjUpperNext x`. -/
theorem one_le_hjUpperNext (x : ℝ) : 1 ≤ hjUpperNext x := by
  rw [hjUpperNext_def]
  exact one_le_inv₀ (by push_cast; linarith [Int.lt_floor_add_one x]) |>.mpr
    (by push_cast; linarith [Int.floor_le x])

/-- Exact single-step Hirzebruch--Jung identity `hjUpperDigit x - (hjUpperNext x)⁻¹ = x`. -/
theorem eq_hjUpperDigit_sub_inv_hjUpperNext (x : ℝ) :
    (hjUpperDigit x : ℝ) - (hjUpperNext x)⁻¹ = x := by
  rw [hjUpperDigit_def, hjUpperNext_def, inv_inv]; ring

@[simp, grind =]
theorem hjUpperNext_intCast (m : ℤ) : hjUpperNext (m : ℝ) = 1 := by
  rw [hjUpperNext_def, Int.floor_intCast]; push_cast; norm_num

@[simp, grind =]
theorem hjUpperNext_add_int (x : ℝ) (m : ℤ) : hjUpperNext (x + (m : ℝ)) = hjUpperNext x := by
  rw [hjUpperNext_def, hjUpperNext_def, Int.floor_add_intCast]; push_cast; ring_nf

/-- Irrationality is preserved by `hjUpperNext`. -/
theorem irrational_hjUpperNext {x : ℝ} (hx : Irrational x) : Irrational (hjUpperNext x) := by
  rw [hjUpperNext_def]; exact (hx.intCast_sub (⌊x⌋ + 1)).inv

/-- Iterated strict upper Hirzebruch--Jung remainder sequence on `ℝ`. -/
noncomputable def hjUpperIter : ℝ → ℕ → ℝ
  | x, 0 => x
  | x, k + 1 => hjUpperIter (hjUpperNext x) k

@[simp, grind =]
theorem hjUpperIter_zero (x : ℝ) : hjUpperIter x 0 = x := by rfl

@[simp, grind =]
theorem hjUpperIter_succ (x : ℝ) (k : ℕ) :
    hjUpperIter x (k + 1) = hjUpperIter (hjUpperNext x) k := by rfl

/-- Right-step recurrence `hjUpperIter x (k + 1) = hjUpperNext (hjUpperIter x k)`. -/
theorem hjUpperIter_succ_right (x : ℝ) (k : ℕ) :
    hjUpperIter x (k + 1) = hjUpperNext (hjUpperIter x k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [hjUpperIter_succ, ih (hjUpperNext x), ← hjUpperIter_succ]

/-- For every `x : ℝ` and `k : ℕ`, `1 ≤ hjUpperIter x (k + 1)`. -/
theorem one_le_hjUpperIter_succ (x : ℝ) (k : ℕ) : 1 ≤ hjUpperIter x (k + 1) := by
  rw [hjUpperIter_succ_right]; exact one_le_hjUpperNext _

/-- Positive Hirzebruch--Jung iterates of any integer equal `1`. -/
@[grind =]
theorem hjUpperIter_intCast_succ (m : ℤ) (k : ℕ) : hjUpperIter (m : ℝ) (k + 1) = 1 := by
  induction k generalizing m with
  | zero => simp [hjUpperNext_intCast]
  | succ k ih => rw [hjUpperIter_succ, hjUpperNext_intCast]; simpa using ih 1

/-- Positive Hirzebruch--Jung iterates are invariant under integer translation. -/
@[grind =]
theorem hjUpperIter_add_int_succ (x : ℝ) (m : ℤ) (k : ℕ) :
    hjUpperIter (x + (m : ℝ)) (k + 1) = hjUpperIter x (k + 1) := by
  rw [hjUpperIter_succ, hjUpperNext_add_int, hjUpperIter_succ]

/-- Every Hirzebruch--Jung iterate of an irrational real number is irrational. -/
theorem irrational_hjUpperIter {x : ℝ} (hx : Irrational x) (k : ℕ) :
    Irrational (hjUpperIter x k) := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (irrational_hjUpperNext hx)

/-- Strict upper Hirzebruch--Jung digit sequence `c_k(x)` (`0`-indexed) of `x : ℝ`. -/
noncomputable def hjUpperSeq (x : ℝ) (k : ℕ) : ℤ := hjUpperDigit (hjUpperIter x k)

/-- Definitional unfolding of `hjUpperSeq`. -/
theorem hjUpperSeq_def (x : ℝ) (k : ℕ) : hjUpperSeq x k = hjUpperDigit (hjUpperIter x k) := by rfl

@[simp, grind =]
theorem hjUpperSeq_zero (x : ℝ) : hjUpperSeq x 0 = ⌊x⌋ + 1 := by rfl

@[simp, grind =]
theorem hjUpperSeq_succ (x : ℝ) (k : ℕ) :
    hjUpperSeq x (k + 1) = hjUpperSeq (hjUpperNext x) k := by rfl

/-- Every partial denominator `hjUpperSeq x (k + 1)` from index `1` onward is at least `2`. -/
theorem two_le_hjUpperSeq_succ (x : ℝ) (k : ℕ) : 2 ≤ hjUpperSeq x (k + 1) := by
  have h1 : (1 : ℤ) ≤ ⌊hjUpperIter x (k + 1)⌋ := by
    rw [Int.le_floor, Int.cast_one]; exact one_le_hjUpperIter_succ x k
  rw [hjUpperSeq_def, hjUpperDigit_def]; omega

/-- Positive strict upper Hirzebruch--Jung digits of any integer equal `2`. -/
@[grind =]
theorem hjUpperSeq_intCast_succ (m : ℤ) (k : ℕ) : hjUpperSeq (m : ℝ) (k + 1) = 2 := by
  rw [hjUpperSeq_def, hjUpperIter_intCast_succ, hjUpperDigit_def]; norm_num

/-- Initial strict upper Hirzebruch--Jung digit under integer translation. -/
@[grind =]
theorem hjUpperSeq_add_int_zero (x : ℝ) (m : ℤ) :
    hjUpperSeq (x + (m : ℝ)) 0 = hjUpperSeq x 0 + m := hjUpperDigit_add_int x m

/-- Positive strict upper Hirzebruch--Jung digits are invariant under integer translation. -/
@[grind =]
theorem hjUpperSeq_add_int_succ (x : ℝ) (m : ℤ) (k : ℕ) :
    hjUpperSeq (x + (m : ℝ)) (k + 1) = hjUpperSeq x (k + 1) := by
  rw [hjUpperSeq_def, hjUpperIter_add_int_succ, hjUpperSeq_def]

/-- For irrational `x`, `hjUpperSeq x k` agrees with `⌈hjUpperIter x k⌉` at every step `k`. -/
theorem hjUpperSeq_eq_ceil_of_irrational {x : ℝ} (hx : Irrational x) (k : ℕ) :
    hjUpperSeq x k = ⌈hjUpperIter x k⌉ :=
  hjUpperDigit_eq_ceil_of_irrational (irrational_hjUpperIter hx k)

/-! ### Canonical $q$-Deformed Reals in $\mathbb{Z}((q))$ and $\mathbb{Z}\llbracket X \rrbracket$ -/

/-- Formal continued-fraction denominator series in `ℤ⟦X⟧` associated to the shifted
Hirzebruch--Jung digit sequence `k ↦ hjUpperSeq x (k + 1)`. -/
noncomputable def qRealDenom (x : ℝ) : ℤ⟦X⟧ :=
  PowerSeries.cfLimit
    (fun j ↦ (QAnalogue.polyQInt ℤ (hjUpperSeq x (j + 1)).toNat : ℤ⟦X⟧))
    (fun j ↦ -(PowerSeries.X : ℤ⟦X⟧) ^ ((hjUpperSeq x (j + 1)).toNat - 1))

/-- Definitional unfolding of `qRealDenom`. -/
theorem qRealDenom_def (x : ℝ) :
    qRealDenom x =
      PowerSeries.cfLimit
        (fun j ↦ (QAnalogue.polyQInt ℤ (hjUpperSeq x (j + 1)).toNat : ℤ⟦X⟧))
        (fun j ↦ -(PowerSeries.X : ℤ⟦X⟧) ^ ((hjUpperSeq x (j + 1)).toNat - 1)) := by rfl

private lemma isUnit_constCoeff_hjDenomA (x : ℝ) (j : ℕ) :
    IsUnit (PowerSeries.constantCoeff
      (QAnalogue.polyQInt ℤ (hjUpperSeq x (j + 1)).toNat : ℤ⟦X⟧)) := by
  have h2 := two_le_hjUpperSeq_succ x j
  rw [constantCoeff_polyQInt_powerSeries (by omega)]; exact isUnit_one

private lemma constCoeff_hjDenomB (x : ℝ) (j : ℕ) :
    PowerSeries.constantCoeff
      (-(PowerSeries.X : ℤ⟦X⟧) ^ ((hjUpperSeq x (j + 1)).toNat - 1)) = 0 := by
  have h2 := two_le_hjUpperSeq_succ x j
  rw [map_neg, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), neg_zero]

private lemma coeff_hjDenomB_zero_of_lt_one (x : ℝ) (j i : ℕ) (hi : i < 1) :
    PowerSeries.coeff i
      (-(PowerSeries.X : ℤ⟦X⟧) ^ ((hjUpperSeq x (j + 1)).toNat - 1)) = 0 := by
  obtain rfl : i = 0 := by omega
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact constCoeff_hjDenomB x j

@[simp, grind =]
theorem constantCoeff_qRealDenom (x : ℝ) : PowerSeries.constantCoeff (qRealDenom x) = 1 := by
  have h2 := two_le_hjUpperSeq_succ x 0
  rw [qRealDenom_def, PowerSeries.constantCoeff_cfLimit (constCoeff_hjDenomB x 0)]
  exact constantCoeff_polyQInt_powerSeries (by omega)

/-- For every `x : ℝ`, `qRealDenom x` is a unit in `ℤ⟦X⟧`. -/
theorem isUnit_qRealDenom (x : ℝ) : IsUnit (qRealDenom x) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qRealDenom]; exact isUnit_one

@[simp, grind =]
theorem qRealDenom_intCast (m : ℤ) : qRealDenom (m : ℝ) = 1 := by
  have ha : (fun j : ℕ ↦ (QAnalogue.polyQInt ℤ (hjUpperSeq (m : ℝ) (j + 1)).toNat : ℤ⟦X⟧)) =
      fun _ : ℕ ↦ (1 + PowerSeries.X : ℤ⟦X⟧) := by
    funext j; rw [hjUpperSeq_intCast_succ m j]
    change ((QAnalogue.polyQInt ℤ (1 + 1) : ℤ[X]) : ℤ⟦X⟧) = 1 + PowerSeries.X
    rw [QAnalogue.polyQInt_succ, QAnalogue.polyQInt_one, pow_one, Polynomial.coe_add,
      Polynomial.coe_one, Polynomial.coe_X]
  have hb : (fun j : ℕ ↦ -(PowerSeries.X : ℤ⟦X⟧) ^ ((hjUpperSeq (m : ℝ) (j + 1)).toNat - 1)) =
      fun _ : ℕ ↦ -(PowerSeries.X : ℤ⟦X⟧) := by
    funext j; rw [hjUpperSeq_intCast_succ m j]; simp
  rw [qRealDenom_def, ha, hb, cfLimit_one_add_X_neg_X]

@[simp, grind =]
theorem qRealDenom_add_int (x : ℝ) (m : ℤ) : qRealDenom (x + (m : ℝ)) = qRealDenom x := by
  rw [qRealDenom_def, qRealDenom_def]; simp only [hjUpperSeq_add_int_succ]

/-- The $q$-deformed real number $[x]_q \in \mathrm{HahnSeries}\,\mathbb{Z}\,\mathbb{Z}$
associated to any `x : ℝ`. -/
noncomputable def qRealLaurent (x : ℝ) : HahnSeries ℤ ℤ :=
  QAnalogue.signedQInt qUnit (hjUpperSeq x 0) -
    ((qUnit ^ (hjUpperSeq x 0 - 1) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
      HahnSeries.ofPowerSeries ℤ ℤ (Ring.inverse (qRealDenom x))

/-- Definitional unfolding of `qRealLaurent`. -/
theorem qRealLaurent_def (x : ℝ) :
    qRealLaurent x =
      QAnalogue.signedQInt qUnit (hjUpperSeq x 0) -
        ((qUnit ^ (hjUpperSeq x 0 - 1) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
          HahnSeries.ofPowerSeries ℤ ℤ (Ring.inverse (qRealDenom x)) := by rfl

/-- The power series representative $[x]_q \in \mathbb{Z}\llbracket X \rrbracket$ for `0 ≤ x`. -/
noncomputable def qRealSeries (x : ℝ) : ℤ⟦X⟧ :=
  (QAnalogue.polyQInt ℤ (⌊x⌋.toNat + 1) : ℤ⟦X⟧) -
    (PowerSeries.X : ℤ⟦X⟧) ^ ⌊x⌋.toNat * Ring.inverse (qRealDenom x)

/-- Definitional unfolding of `qRealSeries`. -/
theorem qRealSeries_def (x : ℝ) :
    qRealSeries x =
      (QAnalogue.polyQInt ℤ (⌊x⌋.toNat + 1) : ℤ⟦X⟧) -
        (PowerSeries.X : ℤ⟦X⟧) ^ ⌊x⌋.toNat * Ring.inverse (qRealDenom x) := by rfl

/-- Embedding `qRealSeries x` into `HahnSeries ℤ ℤ` agrees with `qRealLaurent x` for `0 ≤ x`. -/
@[simp, grind =]
theorem ofPowerSeries_qRealSeries {x : ℝ} (hx : 0 ≤ x) :
    HahnSeries.ofPowerSeries ℤ ℤ (qRealSeries x) = qRealLaurent x := by
  have hfl : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
  have h0 : ((⌊x⌋.toNat + 1 : ℕ) : ℤ) = hjUpperSeq x 0 := by
    rw [hjUpperSeq_zero, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hfl]
  have h1 : (⌊x⌋.toNat : ℤ) = hjUpperSeq x 0 - 1 := by
    rw [hjUpperSeq_zero, add_sub_cancel_right, Int.toNat_of_nonneg hfl]
  rw [qRealSeries_def, map_sub, map_mul, map_pow, ofPowerSeries_polyQInt, ofPowerSeries_X_eq_qUnit,
    h0, ← Units.val_pow_eq_pow_val, ← zpow_natCast, h1, qRealLaurent_def]

/-- For every `x : ℝ`, `qRealDenom x` equals `qRealSeries (hjUpperNext x)`. -/
theorem qRealDenom_eq_qRealSeries_hjUpperNext (x : ℝ) :
    qRealDenom x = qRealSeries (hjUpperNext x) := by
  let y := hjUpperNext x
  have hfly : (1 : ℤ) ≤ ⌊y⌋ := by rw [Int.le_floor, Int.cast_one]; exact one_le_hjUpperNext x
  have hhead : (hjUpperSeq x 1).toNat = ⌊y⌋.toNat + 1 := by
    rw [hjUpperSeq_succ, hjUpperSeq_zero]; change (⌊y⌋ + 1).toNat = ⌊y⌋.toNat + 1; omega
  rw [qRealDenom_def, PowerSeries.cfLimit_eq_add_mul_inv (isUnit_constCoeff_hjDenomA x)
    (constCoeff_hjDenomB x)]
  have hshift :
      PowerSeries.cfLimit
          (fun k ↦ (QAnalogue.polyQInt ℤ (hjUpperSeq x (k + 1 + 1)).toNat : ℤ⟦X⟧))
          (fun k ↦ -(PowerSeries.X : ℤ⟦X⟧) ^ ((hjUpperSeq x (k + 1 + 1)).toNat - 1)) =
        qRealDenom y := by
    rw [qRealDenom_def]; simp only [y, ← hjUpperSeq_succ x]
  rw [hshift, hhead, Nat.add_sub_cancel, qRealSeries_def, neg_mul, sub_eq_add_neg]

/-- For `1 ≤ x`, `qRealSeries x` has constant coefficient `1` in `ℤ⟦X⟧`. -/
theorem constantCoeff_qRealSeries_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    PowerSeries.constantCoeff (qRealSeries x) = 1 := by
  have hfl : (1 : ℤ) ≤ ⌊x⌋ := by rw [Int.le_floor, Int.cast_one]; exact hx
  rw [qRealSeries_def, map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X,
    zero_pow (by omega : ⌊x⌋.toNat ≠ 0), zero_mul, sub_zero,
    constantCoeff_polyQInt_powerSeries (by omega)]

/-- For `1 ≤ x`, `qRealSeries x` is a unit in `ℤ⟦X⟧`. -/
theorem isUnit_qRealSeries_of_one_le {x : ℝ} (hx : 1 ≤ x) : IsUnit (qRealSeries x) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_qRealSeries_of_one_le hx]
  exact isUnit_one

/-- Evaluation of `qRealLaurent` on integers recovers `QAnalogue.signedQInt qUnit`. -/
@[simp, grind =]
theorem qRealLaurent_intCast (k : ℤ) : qRealLaurent (k : ℝ) = QAnalogue.signedQInt qUnit k := by
  rw [qRealLaurent_def, hjUpperSeq_zero, Int.floor_intCast, qRealDenom_intCast, Ring.inverse_one,
    map_one, mul_one, add_sub_cancel_right, QAnalogue.signedQInt_succ, add_sub_cancel_right]

@[simp, grind =]
theorem qRealLaurent_natCast (n : ℕ) :
    qRealLaurent (n : ℝ) = QAnalogue.qInt (qUnit : HahnSeries ℤ ℤ) n := by
  simpa only [Int.cast_natCast, QAnalogue.signedQInt_natCast] using qRealLaurent_intCast (n : ℤ)

@[simp, grind =]
theorem qRealLaurent_zero : qRealLaurent 0 = 0 := by simpa using qRealLaurent_intCast 0

@[simp, grind =]
theorem qRealLaurent_one : qRealLaurent 1 = 1 := by simpa using qRealLaurent_intCast 1

/-- Evaluation `[-1]_q = -q⁻¹` in `HahnSeries ℤ ℤ`. -/
theorem qRealLaurent_neg_one :
    qRealLaurent (-1) = -((qUnit⁻¹ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) := by
  have h := qRealLaurent_intCast (-1); norm_num at h; rw [h]
  change QAnalogue.signedQInt qUnit (Int.negSucc 0) = _
  rw [QAnalogue.signedQInt_negSucc, pow_one, QAnalogue.qInt_one_right, mul_one]

/-- Evaluation of `qRealSeries` on natural numbers recovers `(QAnalogue.polyQInt ℤ n : ℤ⟦X⟧)`. -/
@[simp, grind =]
theorem qRealSeries_natCast (n : ℕ) : qRealSeries (n : ℝ) = (QAnalogue.polyQInt ℤ n : ℤ⟦X⟧) := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [ofPowerSeries_qRealSeries (Nat.cast_nonneg n), ofPowerSeries_polyQInt, qRealLaurent_natCast,
    QAnalogue.signedQInt_natCast]

@[simp, grind =]
theorem qRealSeries_zero : qRealSeries 0 = 0 := by
  simpa [QAnalogue.polyQInt_zero] using qRealSeries_natCast 0

@[simp, grind =]
theorem qRealSeries_one : qRealSeries 1 = 1 := by
  simpa [QAnalogue.polyQInt_one] using qRealSeries_natCast 1

/-- Single-step Hirzebruch--Jung recurrence for `qRealLaurent` along `hjUpperNext`. -/
theorem qRealLaurent_eq_hjUpper_step (x : ℝ) :
    qRealLaurent x =
      QAnalogue.signedQInt qUnit (hjUpperSeq x 0) -
        ((qUnit ^ (hjUpperSeq x 0 - 1) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
          Ring.inverse (qRealLaurent (hjUpperNext x)) := by
  have hinv : HahnSeries.ofPowerSeries ℤ ℤ (Ring.inverse (qRealDenom x)) =
      Ring.inverse (qRealLaurent (hjUpperNext x)) := by
    rw [(isUnit_qRealDenom x).map_ringInverse (HahnSeries.ofPowerSeries ℤ ℤ),
      qRealDenom_eq_qRealSeries_hjUpperNext,
      ofPowerSeries_qRealSeries (le_trans zero_le_one (one_le_hjUpperNext x))]
  rw [qRealLaurent_def, hinv]

private lemma qRealLaurent_hj_step_of_one_le (c₁ : ℤ) {y : ℝ} (hy : 1 ≤ y) :
    qRealLaurent ((c₁ : ℝ) - y⁻¹) =
      QAnalogue.signedQInt qUnit c₁ -
        ((qUnit ^ (c₁ - 1) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
          Ring.inverse (qRealLaurent y) := by
  rcases eq_or_lt_of_le hy with rfl | hgt
  · have hcast : (c₁ : ℝ) - (1 : ℝ)⁻¹ = ((c₁ - 1 : ℤ) : ℝ) := by push_cast; ring
    rw [hcast, qRealLaurent_intCast, qRealLaurent_one, Ring.inverse_one, mul_one,
      QAnalogue.signedQInt_sub_one]
  · have hinv0 : 0 < y⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hgt)
    have hinv1 : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have hfl : ⌊(c₁ : ℝ) - y⁻¹⌋ = c₁ - 1 := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
    have hseq0 : hjUpperSeq ((c₁ : ℝ) - y⁻¹) 0 = c₁ := by rw [hjUpperSeq_zero, hfl, sub_add_cancel]
    have hnext : hjUpperNext ((c₁ : ℝ) - y⁻¹) = y := by
      rw [hjUpperNext_def, hfl, sub_add_cancel]; ring_nf; exact inv_inv y
    rw [qRealLaurent_eq_hjUpper_step ((c₁ : ℝ) - y⁻¹), hseq0, hnext]

/-- For `1 ≤ x`, `qRealSeries x` equals `PowerSeries.cfLimit` over the full Hirzebruch--Jung digit
sequence `hjUpperSeq x`. -/
theorem qRealSeries_eq_cfLimit_hjUpper {x : ℝ} (hx : 1 ≤ x) :
    qRealSeries x =
      PowerSeries.cfLimit
        (fun j ↦ (QAnalogue.polyQInt ℤ (hjUpperSeq x j).toNat : ℤ⟦X⟧))
        (fun j ↦ -(PowerSeries.X : ℤ⟦X⟧) ^ ((hjUpperSeq x j).toNat - 1)) := by
  have hfl : (1 : ℤ) ≤ ⌊x⌋ := by rw [Int.le_floor, Int.cast_one]; exact hx
  have ha : ∀ k, IsUnit (PowerSeries.constantCoeff
      (QAnalogue.polyQInt ℤ (hjUpperSeq x k).toNat : ℤ⟦X⟧)) := fun k ↦ by
    cases k with
    | zero => rw [hjUpperSeq_zero, constantCoeff_polyQInt_powerSeries (by omega)]; exact isUnit_one
    | succ k => exact isUnit_constCoeff_hjDenomA x k
  have hb : ∀ k, PowerSeries.constantCoeff
      (-(PowerSeries.X : ℤ⟦X⟧) ^ ((hjUpperSeq x k).toNat - 1)) = 0 := fun k ↦ by
    cases k with
    | zero =>
      have hpos : (hjUpperSeq x 0).toNat - 1 ≠ 0 := by rw [hjUpperSeq_zero]; omega
      rw [map_neg, map_pow, PowerSeries.constantCoeff_X, zero_pow hpos, neg_zero]
    | succ k => exact constCoeff_hjDenomB x k
  rw [PowerSeries.cfLimit_eq_add_mul_inv ha hb, ← qRealDenom_def]
  have h0 : (hjUpperSeq x 0).toNat = ⌊x⌋.toNat + 1 := by rw [hjUpperSeq_zero]; omega
  rw [h0, Nat.add_sub_cancel, qRealSeries_def, neg_mul, sub_eq_add_neg]

/-- Finite Hirzebruch--Jung continued-fraction evaluator `⟦c, cs₀, cs₁, ...⟧` in `ℝ`. -/
noncomputable def hjEvalReal : ℤ → List ℤ → ℝ
  | c, [] => (c : ℝ)
  | c, c' :: cs => (c : ℝ) - (hjEvalReal c' cs)⁻¹

@[simp, grind =]
theorem hjEvalReal_nil (c : ℤ) : hjEvalReal c [] = (c : ℝ) := by rfl

@[simp, grind =]
theorem hjEvalReal_cons (c c' : ℤ) (cs : List ℤ) :
    hjEvalReal c (c' :: cs) = (c : ℝ) - (hjEvalReal c' cs)⁻¹ := by rfl

/-- Finite Hirzebruch--Jung $q$-continued-fraction evaluator in `HahnSeries ℤ ℤ`. -/
noncomputable def hjEvalQ : ℤ → List ℤ → HahnSeries ℤ ℤ
  | c, [] => QAnalogue.signedQInt qUnit c
  | c, c' :: cs =>
    QAnalogue.signedQInt qUnit c -
      ((qUnit ^ (c - 1) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) * Ring.inverse (hjEvalQ c' cs)

@[simp, grind =]
theorem hjEvalQ_nil (c : ℤ) : hjEvalQ c [] = QAnalogue.signedQInt qUnit c := by rfl

@[simp, grind =]
theorem hjEvalQ_cons (c c' : ℤ) (cs : List ℤ) :
    hjEvalQ c (c' :: cs) =
      QAnalogue.signedQInt qUnit c -
        ((qUnit ^ (c - 1) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
          Ring.inverse (hjEvalQ c' cs) := by rfl

private lemma one_lt_hjEvalReal {c : ℤ} {cs : List ℤ} (hc : 2 ≤ c) (hcs : ∀ d ∈ cs, 2 ≤ d) :
    1 < hjEvalReal c cs := by
  induction cs generalizing c with
  | nil => rw [hjEvalReal_nil]; exact_mod_cast (by omega : (1 : ℤ) < c)
  | cons c' cs ih =>
    have hgt := ih (hcs c' List.mem_cons_self) fun d hd ↦ hcs d (List.mem_cons_of_mem c' hd)
    have hinv1 : (hjEvalReal c' cs)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    rw [hjEvalReal_cons]; linarith

/-- Any finite Hirzebruch--Jung expansion `x = ⟦c, cs₀, ..., csₘ₋₁⟧` with `2 ≤ d` for all `d ∈ cs`
evaluates under `qRealLaurent` to `hjEvalQ c cs`. -/
theorem qRealLaurent_hjEvalReal (c : ℤ) {cs : List ℤ} (hcs : ∀ d ∈ cs, 2 ≤ d) :
    qRealLaurent (hjEvalReal c cs) = hjEvalQ c cs := by
  induction cs generalizing c with
  | nil => rw [hjEvalReal_nil, hjEvalQ_nil, qRealLaurent_intCast]
  | cons c' cs ih =>
    have hc' := hcs c' List.mem_cons_self
    have hcs' : ∀ d ∈ cs, 2 ≤ d := fun d hd ↦ hcs d (List.mem_cons_of_mem c' hd)
    rw [hjEvalReal_cons, qRealLaurent_hj_step_of_one_le c (one_lt_hjEvalReal hc' hcs').le,
      ih c' hcs', hjEvalQ_cons]

/-- The `m`-th finite Hirzebruch--Jung $q$-convergent of `x : ℝ` in `HahnSeries ℤ ℤ`. -/
noncomputable def hjConvQ (x : ℝ) (m : ℕ) : HahnSeries ℤ ℤ :=
  hjEvalQ (hjUpperSeq x 0) (List.ofFn fun i : Fin m ↦ hjUpperSeq x (i.1 + 1))

/-- Definitional unfolding of `hjConvQ`. -/
theorem hjConvQ_def (x : ℝ) (m : ℕ) :
    hjConvQ x m = hjEvalQ (hjUpperSeq x 0) (List.ofFn fun i : Fin m ↦ hjUpperSeq x (i.1 + 1)) := by
  rfl

private lemma hjEvalQ_ofFn_succ_eq_ofPowerSeries_cfConv (x : ℝ) (m : ℕ) :
    hjEvalQ (hjUpperSeq x 1) (List.ofFn fun i : Fin m ↦ hjUpperSeq x (i.1 + 2)) =
      HahnSeries.ofPowerSeries ℤ ℤ
        (PowerSeries.cfConv
          (fun j ↦ (QAnalogue.polyQInt ℤ (hjUpperSeq x (j + 1)).toNat : ℤ⟦X⟧))
          (fun j ↦ -(PowerSeries.X : ℤ⟦X⟧) ^ ((hjUpperSeq x (j + 1)).toNat - 1)) m) := by
  induction m generalizing x with
  | zero =>
    simp only [List.ofFn_zero, hjEvalQ_nil, PowerSeries.cfConv_zero]
    rw [ofPowerSeries_polyQInt, Int.toNat_of_nonneg (by linarith [two_le_hjUpperSeq_succ x 0])]
  | succ m ih =>
    have hcons : (List.ofFn fun i : Fin (m + 1) ↦ hjUpperSeq x (i.1 + 2)) =
        hjUpperSeq x 2 :: List.ofFn (fun i : Fin m ↦ hjUpperSeq (hjUpperNext x) (i.1 + 2)) := by
      rw [List.ofFn_succ]; simp only [Fin.val_zero, zero_add, Fin.val_succ, hjUpperSeq_succ]
    rw [hcons, hjEvalQ_cons, hjUpperSeq_succ x 1, ih (hjUpperNext x), PowerSeries.cfConv_succ]
    have hshift :
        PowerSeries.cfConv
            (fun k ↦ (QAnalogue.polyQInt ℤ (hjUpperSeq x (k + 1 + 1)).toNat : ℤ⟦X⟧))
            (fun k ↦ -(PowerSeries.X : ℤ⟦X⟧) ^ ((hjUpperSeq x (k + 1 + 1)).toNat - 1)) m =
          PowerSeries.cfConv
            (fun j ↦ (QAnalogue.polyQInt ℤ (hjUpperSeq (hjUpperNext x) (j + 1)).toNat : ℤ⟦X⟧))
            (fun j ↦ -(PowerSeries.X : ℤ⟦X⟧) ^
              ((hjUpperSeq (hjUpperNext x) (j + 1)).toNat - 1)) m := by
      simp only [← hjUpperSeq_succ x]
    rw [hshift]
    have hu : IsUnit (PowerSeries.cfConv
        (fun j ↦ (QAnalogue.polyQInt ℤ (hjUpperSeq (hjUpperNext x) (j + 1)).toNat : ℤ⟦X⟧))
        (fun j ↦ -(PowerSeries.X : ℤ⟦X⟧) ^
          ((hjUpperSeq (hjUpperNext x) (j + 1)).toNat - 1)) m) :=
      PowerSeries.isUnit_cfConv (isUnit_constCoeff_hjDenomA (hjUpperNext x) 0)
        (constCoeff_hjDenomB (hjUpperNext x) 0) m
    have hpos : 2 ≤ hjUpperSeq x 1 := two_le_hjUpperSeq_succ x 0
    have h0 : ((hjUpperSeq x 1).toNat : ℤ) = hjUpperSeq x 1 := Int.toNat_of_nonneg (by omega)
    have h1 : (((hjUpperSeq x 1).toNat - 1 : ℕ) : ℤ) = hjUpperSeq x 1 - 1 := by omega
    rw [map_add, ofPowerSeries_polyQInt, h0, neg_mul, map_neg, map_mul, map_pow,
      ofPowerSeries_X_eq_qUnit, ← Units.val_pow_eq_pow_val, ← zpow_natCast, h1,
      hu.map_ringInverse (HahnSeries.ofPowerSeries ℤ ℤ), sub_eq_add_neg]

/-- Formal stabilization of Hirzebruch--Jung $q$-convergents: for every `x : ℝ` and `m ≥ 1`,
`hjConvQ x m` agrees with `qRealLaurent x` on all coefficients strictly below
`hjUpperSeq x 0 - 1 + m`. -/
theorem coeff_hjConvQ_eq_coeff_qRealLaurent (x : ℝ) {m : ℕ} (hm : 1 ≤ m) {d : ℤ}
    (hd : d < hjUpperSeq x 0 - 1 + (m : ℤ)) :
    (hjConvQ x m).coeff d = (qRealLaurent x).coeff d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let a := fun j : ℕ ↦ (QAnalogue.polyQInt ℤ (hjUpperSeq x (j + 1)).toNat : ℤ⟦X⟧)
  let b := fun j : ℕ ↦ -(PowerSeries.X : ℤ⟦X⟧) ^ ((hjUpperSeq x (j + 1)).toNat - 1)
  have huC : IsUnit (PowerSeries.cfConv a b k) :=
    PowerSeries.isUnit_cfConv (isUnit_constCoeff_hjDenomA x 0) (constCoeff_hjDenomB x 0) k
  have hconv_eq : hjConvQ x (k + 1) =
      QAnalogue.signedQInt qUnit (hjUpperSeq x 0) -
        ((qUnit ^ (hjUpperSeq x 0 - 1) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
          HahnSeries.ofPowerSeries ℤ ℤ (Ring.inverse (PowerSeries.cfConv a b k)) := by
    have hcons : (List.ofFn fun i : Fin (k + 1) ↦ hjUpperSeq x (i.1 + 1)) =
        hjUpperSeq x 1 :: List.ofFn (fun i : Fin k ↦ hjUpperSeq x (i.1 + 2)) := by
      rw [List.ofFn_succ]; simp only [Fin.val_zero, zero_add, Fin.val_succ]
    rw [hjConvQ_def, hcons, hjEvalQ_cons, hjEvalQ_ofFn_succ_eq_ofPowerSeries_cfConv,
      huC.map_ringInverse (HahnSeries.ofPowerSeries ℤ ℤ)]
  rw [hconv_eq, qRealLaurent_def, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
    coeff_qUnit_zpow_mul, coeff_qUnit_zpow_mul]
  congr 1
  by_cases hneg : d - (hjUpperSeq x 0 - 1) < 0
  · rw [coeff_ofPowerSeries_neg hneg, coeff_ofPowerSeries_neg hneg]
  · push Not at hneg
    let n : ℕ := (d - (hjUpperSeq x 0 - 1)).toNat
    have hn_eq : (n : ℤ) = d - (hjUpperSeq x 0 - 1) := Int.toNat_of_nonneg hneg
    rw [← hn_eq, HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff]
    have hord : ((k + 1 : ℕ) : ℕ∞) ≤ (qRealDenom x - PowerSeries.cfConv a b k).order := by
      simpa only [qRealDenom_def, one_mul] using
        PowerSeries.le_order_cfLimit_sub_cfConv (r := 1) (isUnit_constCoeff_hjDenomA x)
          (coeff_hjDenomB_zero_of_lt_one x) k
    have hord_inv : ((k + 1 : ℕ) : ℕ∞) ≤
        (Ring.inverse (PowerSeries.cfConv a b k) - Ring.inverse (qRealDenom x)).order := by
      rw [ringInverse_sub_ringInverse huC (isUnit_qRealDenom x)]
      exact hord.trans ((le_self_add.trans (PowerSeries.le_order_mul _ _)).trans
        (le_self_add.trans (PowerSeries.le_order_mul _ _)))
    have hzero := PowerSeries.nat_le_order_iff.mp hord_inv n (by omega)
    rwa [map_sub, sub_eq_zero] at hzero

/-! ### Translation, Unit, and Negative-Reciprocal Identities -/

/-- Unit-step translation recurrence `[x + 1]_q = q [x]_q + 1` in `HahnSeries ℤ ℤ`. -/
theorem qRealLaurent_add_one (x : ℝ) :
    qRealLaurent (x + 1) = (qUnit : HahnSeries ℤ ℤ) * qRealLaurent x + 1 := by
  have h1 : (1 : ℝ) = ((1 : ℤ) : ℝ) := Int.cast_one.symm
  rw [h1, qRealLaurent_def (x + ((1 : ℤ) : ℝ)), qRealDenom_add_int, hjUpperSeq_add_int_zero]
  have hs : QAnalogue.signedQInt qUnit (hjUpperSeq x 0 + 1) =
      1 + (qUnit : HahnSeries ℤ ℤ) * QAnalogue.signedQInt qUnit (hjUpperSeq x 0) := by
    rw [add_comm (hjUpperSeq x 0) 1, QAnalogue.signedQInt_add, QAnalogue.signedQInt_one, zpow_one]
  have hp : ((qUnit ^ (hjUpperSeq x 0 + 1 - 1) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) =
      (qUnit : HahnSeries ℤ ℤ) *
        ((qUnit ^ (hjUpperSeq x 0 - 1) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) := by
    rw [show hjUpperSeq x 0 + 1 - 1 = 1 + (hjUpperSeq x 0 - 1) by omega, zpow_add, Units.val_mul,
      zpow_one]
  rw [hs, hp, qRealLaurent_def]; ring

/-- Integer translation formula `[x + k]_q = q^k [x]_q + [k]_q` in `HahnSeries ℤ ℤ`. -/
theorem qRealLaurent_add_int (x : ℝ) (k : ℤ) :
    qRealLaurent (x + (k : ℝ)) =
      ((qUnit ^ k : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) * qRealLaurent x +
        QAnalogue.signedQInt qUnit k := by
  induction k using Int.induction_on with
  | zero => simp [QAnalogue.signedQInt_zero]
  | succ m ih =>
    have hcast : x + (((m : ℤ) + 1 : ℤ) : ℝ) = (x + ((m : ℤ) : ℝ)) + 1 := by push_cast; ring
    have hs : QAnalogue.signedQInt qUnit ((m : ℤ) + 1) =
        1 + (qUnit : HahnSeries ℤ ℤ) * QAnalogue.signedQInt qUnit (m : ℤ) := by
      rw [add_comm (m : ℤ) 1, QAnalogue.signedQInt_add, QAnalogue.signedQInt_one, zpow_one]
    rw [hcast, qRealLaurent_add_one, ih, hs, add_comm (m : ℤ) 1, zpow_add, Units.val_mul, zpow_one]
    ring
  | pred m ih =>
    set n : ℤ := -(m : ℤ) - 1
    have hn1 : n + 1 = -(m : ℤ) := by omega
    have hstep := qRealLaurent_add_one (x + (n : ℝ))
    have harg : (x + (n : ℝ)) + 1 = x + ((-(m : ℤ) : ℤ) : ℝ) := by rw [← hn1]; push_cast; ring
    rw [harg, ih] at hstep
    have hq_inv : ((qUnit⁻¹ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) * (qUnit : HahnSeries ℤ ℤ) = 1 :=
      Units.inv_mul qUnit
    have hs : QAnalogue.signedQInt qUnit (-(m : ℤ)) =
        1 + (qUnit : HahnSeries ℤ ℤ) * QAnalogue.signedQInt qUnit n := by
      rw [← hn1, add_comm n 1, QAnalogue.signedQInt_add, QAnalogue.signedQInt_one, zpow_one]
    have hpow : ((qUnit⁻¹ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
        ((qUnit ^ (-(m : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) =
        ((qUnit ^ n : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) := by
      rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add, show (-1 : ℤ) + -(m : ℤ) = n by omega]
    calc
      qRealLaurent (x + (n : ℝ))
        = ((qUnit⁻¹ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
            ((qUnit : HahnSeries ℤ ℤ) * qRealLaurent (x + (n : ℝ)) + 1) -
          ((qUnit⁻¹ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) := by
          rw [mul_add, ← mul_assoc, hq_inv, one_mul, mul_one, add_sub_cancel_right]
      _ = ((qUnit⁻¹ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
            (((qUnit ^ (-(m : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) * qRealLaurent x +
              QAnalogue.signedQInt qUnit (-(m : ℤ))) -
          ((qUnit⁻¹ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) := by rw [← hstep]
      _ = ((qUnit ^ n : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) * qRealLaurent x +
            QAnalogue.signedQInt qUnit n := by
          rw [hs, mul_add, ← mul_assoc, hpow, mul_add, mul_one, ← mul_assoc, hq_inv, one_mul]; abel

/-- Unit-step translation recurrence `[x + 1]_q = X [x]_q + 1` in `ℤ⟦X⟧` for `0 ≤ x`. -/
theorem qRealSeries_add_one {x : ℝ} (hx : 0 ≤ x) :
    qRealSeries (x + 1) = PowerSeries.X * qRealSeries x + 1 := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [ofPowerSeries_qRealSeries (by linarith), qRealLaurent_add_one, map_add, map_mul, map_one,
    ofPowerSeries_X_eq_qUnit, ofPowerSeries_qRealSeries hx]

/-- Natural translation formula `[x + k]_q = X^k [x]_q + [k]_X` in `ℤ⟦X⟧` for `0 ≤ x`. -/
theorem qRealSeries_add_nat {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    qRealSeries (x + (k : ℝ)) =
      (PowerSeries.X : ℤ⟦X⟧) ^ k * qRealSeries x + (QAnalogue.polyQInt ℤ k : ℤ⟦X⟧) := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [ofPowerSeries_qRealSeries (by positivity), map_add, map_mul, map_pow,
    ofPowerSeries_X_eq_qUnit, ofPowerSeries_qRealSeries hx, ofPowerSeries_polyQInt,
    ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Int.cast_natCast, qRealLaurent_add_int]

private lemma neg_inv_rel_symm {x : ℝ}
    (h : (qUnit : HahnSeries ℤ ℤ) * qRealLaurent x * qRealLaurent (-x⁻¹) = -1) :
    (qUnit : HahnSeries ℤ ℤ) * qRealLaurent (-x⁻¹) * qRealLaurent (-(-x⁻¹)⁻¹) = -1 := by
  rw [show -(-x⁻¹)⁻¹ = x by rw [inv_neg, neg_neg, inv_inv]]; linear_combination h

private lemma neg_inv_rel_neg_one_le {x : ℝ} (hx1 : -1 ≤ x) (hx0 : x < 0) :
    (qUnit : HahnSeries ℤ ℤ) * qRealLaurent x * qRealLaurent (-x⁻¹) = -1 := by
  rcases eq_or_lt_of_le hx1 with rfl | hgt
  · rw [show -(-1 : ℝ)⁻¹ = 1 by norm_num, qRealLaurent_neg_one, qRealLaurent_one, mul_one,
      mul_neg, Units.mul_inv]
  · have hfl : ⌊x⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; exact hx0⟩
    have hseq0 : hjUpperSeq x 0 = 0 := by rw [hjUpperSeq_zero, hfl]; omega
    have hnext : hjUpperNext x = -x⁻¹ := by rw [hjUpperNext_def, hfl]; norm_num
    have huD : IsUnit (qRealLaurent (-x⁻¹)) := by
      rw [← hnext, ← ofPowerSeries_qRealSeries (le_trans zero_le_one (one_le_hjUpperNext x)),
        ← qRealDenom_eq_qRealSeries_hjUpperNext]
      exact (isUnit_qRealDenom x).map (HahnSeries.ofPowerSeries ℤ ℤ)
    rw [qRealLaurent_eq_hjUpper_step x, hseq0, hnext, QAnalogue.signedQInt_zero, zero_sub,
      show (0 : ℤ) - 1 = -1 by omega, zpow_neg_one]
    calc
      (qUnit : HahnSeries ℤ ℤ) *
          (-(((qUnit⁻¹ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
            Ring.inverse (qRealLaurent (-x⁻¹)))) * qRealLaurent (-x⁻¹)
        = -(((qUnit : HahnSeries ℤ ℤ) * ((qUnit⁻¹ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ)) *
            (Ring.inverse (qRealLaurent (-x⁻¹)) * qRealLaurent (-x⁻¹))) := by ring
      _ = -1 := by rw [Units.mul_inv, Ring.inverse_mul_cancel _ huD, mul_one]

private lemma neg_inv_rel_one_le {y : ℝ} (hy : 1 ≤ y) :
    (qUnit : HahnSeries ℤ ℤ) * qRealLaurent y * qRealLaurent (-y⁻¹) = -1 := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have h := neg_inv_rel_symm (neg_inv_rel_neg_one_le (by linarith [inv_le_one_of_one_le₀ hy])
    (neg_lt_zero.mpr (inv_pos.mpr hy0)))
  rwa [show -(-y⁻¹)⁻¹ = y by rw [inv_neg, neg_neg, inv_inv]] at h

private lemma neg_inv_rel_unit_interval :
    ∀ (m : ℕ) {x : ℝ}, 0 < x → x < 1 → x⁻¹ ≤ (m + 1 : ℝ) →
      (qUnit : HahnSeries ℤ ℤ) * qRealLaurent x * qRealLaurent (-x⁻¹) = -1
  | 0, x, hx0, hx1, hbound => by
    exfalso; have hgt : 1 < x⁻¹ := one_lt_inv₀ hx0 |>.mpr hx1; push_cast at hbound; linarith
  | m + 1, x, hx0, hx1, hbound => by
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    let x' : ℝ := x / (1 - x)
    have hz := neg_inv_rel_neg_one_le (x := x - 1) (by linarith) (by linarith)
    have hz_inv : -(x - 1)⁻¹ = x' + 1 := by
      change -(x - 1)⁻¹ = x / (1 - x) + 1
      field_simp [ne_of_gt h1x, show x - 1 ≠ 0 by linarith]; ring
    have hx_shift : (qUnit : HahnSeries ℤ ℤ) * qRealLaurent (x - 1) = qRealLaurent x - 1 := by
      have h := qRealLaurent_add_one (x - 1); rw [sub_add_cancel] at h; linear_combination -h
    rw [hz_inv, qRealLaurent_add_one, hx_shift] at hz
    have hx'_rel : (qUnit : HahnSeries ℤ ℤ) * qRealLaurent x' * qRealLaurent (-x'⁻¹) = -1 := by
      rcases le_or_gt 1 x' with hge | hlt
      · exact neg_inv_rel_one_le hge
      · refine neg_inv_rel_unit_interval m (div_pos hx0 h1x) hlt ?_
        have hx'_inv : x'⁻¹ = x⁻¹ - 1 := by
          change (x / (1 - x))⁻¹ = x⁻¹ - 1; field_simp [ne_of_gt hx0, ne_of_gt h1x]
        rw [hx'_inv]; push_cast at hbound ⊢; linarith
    have hx'_neg_inv : -x'⁻¹ = (-x⁻¹) + 1 := by
      change -(x / (1 - x))⁻¹ = -x⁻¹ + 1; field_simp [ne_of_gt hx0, ne_of_gt h1x]; ring
    rw [hx'_neg_inv, qRealLaurent_add_one] at hx'_rel
    linear_combination
      ((qUnit : HahnSeries ℤ ℤ) * qRealLaurent (-x⁻¹) + 1) * hz - (qRealLaurent x - 1) * hx'_rel

/-- Fundamental product identity `q [x]_q [-1/x]_q = -1` in `HahnSeries ℤ ℤ` for every `x ≠ 0`. -/
theorem qUnit_mul_qRealLaurent_mul_neg_inv {x : ℝ} (hx : x ≠ 0) :
    (qUnit : HahnSeries ℤ ℤ) * qRealLaurent x * qRealLaurent (-x⁻¹) = -1 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rcases le_or_gt (-1) x with hge | hlt
    · exact neg_inv_rel_neg_one_le hge hneg
    · have hy0 : 0 < -x⁻¹ := by rw [← inv_neg]; exact inv_pos.mpr (by linarith)
      have hy1 : -x⁻¹ < 1 := by rw [← inv_neg]; exact inv_lt_one_of_one_lt₀ (by linarith)
      obtain ⟨m, hm⟩ := exists_nat_gt ((-x⁻¹)⁻¹)
      have hrel := neg_inv_rel_symm (neg_inv_rel_unit_interval m hy0 hy1 (by linarith))
      rwa [show -(-x⁻¹)⁻¹ = x by rw [inv_neg, neg_neg, inv_inv]] at hrel
  · exact (hx rfl).elim
  · rcases le_or_gt 1 x with hge | hlt
    · exact neg_inv_rel_one_le hge
    · obtain ⟨m, hm⟩ := exists_nat_gt (x⁻¹)
      exact neg_inv_rel_unit_interval m hpos hlt (by linarith)

/-- For every nonzero real number `x ≠ 0`, `qRealLaurent x` is a unit in `HahnSeries ℤ ℤ`. -/
theorem isUnit_qRealLaurent {x : ℝ} (hx : x ≠ 0) : IsUnit (qRealLaurent x) :=
  isUnit_iff_exists_inv.mpr
    ⟨-((qUnit : HahnSeries ℤ ℤ) * qRealLaurent (-x⁻¹)),
      by linear_combination -(qUnit_mul_qRealLaurent_mul_neg_inv hx)⟩

@[simp, grind =]
theorem isUnit_qRealLaurent_iff {x : ℝ} : IsUnit (qRealLaurent x) ↔ x ≠ 0 :=
  ⟨fun h hx ↦ not_isUnit_zero (by rwa [hx, qRealLaurent_zero] at h), isUnit_qRealLaurent⟩

/-- Negative-reciprocal recurrence `[-1/x]_q = -(q [x]_q)⁻¹` in `HahnSeries ℤ ℤ` for all `x ≠ 0`. -/
theorem qRealLaurent_neg_inv {x : ℝ} (hx : x ≠ 0) :
    qRealLaurent (-x⁻¹) = -Ring.inverse ((qUnit : HahnSeries ℤ ℤ) * qRealLaurent x) := by
  have hu : IsUnit ((qUnit : HahnSeries ℤ ℤ) * qRealLaurent x) :=
    qUnit.isUnit.mul (isUnit_qRealLaurent hx)
  calc
    qRealLaurent (-x⁻¹)
      = Ring.inverse ((qUnit : HahnSeries ℤ ℤ) * qRealLaurent x) *
          (((qUnit : HahnSeries ℤ ℤ) * qRealLaurent x) * qRealLaurent (-x⁻¹)) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
    _ = -Ring.inverse ((qUnit : HahnSeries ℤ ℤ) * qRealLaurent x) := by
        rw [qUnit_mul_qRealLaurent_mul_neg_inv hx, mul_neg, mul_one]

/-- Full Hirzebruch--Jung step identity `[c₁ - 1/y]_q = [c₁]_q - q^{c₁ - 1} [y]_q⁻¹` valid for
every `c₁ : ℤ` and every nonzero `y : ℝ`. -/
theorem qRealLaurent_hj_step (c₁ : ℤ) {y : ℝ} (hy : y ≠ 0) :
    qRealLaurent ((c₁ : ℝ) - y⁻¹) =
      QAnalogue.signedQInt qUnit c₁ -
        ((qUnit ^ (c₁ - 1) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
          Ring.inverse (qRealLaurent y) := by
  have hinv : Ring.inverse ((qUnit : HahnSeries ℤ ℤ) * qRealLaurent y) =
      ((qUnit⁻¹ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) * Ring.inverse (qRealLaurent y) := by
    rw [Ring.inverse_mul (Or.inl qUnit.isUnit), mul_comm, Ring.inverse_unit qUnit]
  have hpow : ((qUnit ^ c₁ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
      ((qUnit⁻¹ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) =
      ((qUnit ^ (c₁ - 1) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) := by
    rw [← Units.val_mul, ← zpow_sub_one]
  rw [show (c₁ : ℝ) - y⁻¹ = (-y⁻¹) + (c₁ : ℝ) by ring, qRealLaurent_add_int,
    qRealLaurent_neg_inv hy, hinv]
  calc
    ((qUnit ^ c₁ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
        (-(((qUnit⁻¹ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) * Ring.inverse (qRealLaurent y))) +
        QAnalogue.signedQInt qUnit c₁
      = QAnalogue.signedQInt qUnit c₁ -
          (((qUnit ^ c₁ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
            ((qUnit⁻¹ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ)) *
            Ring.inverse (qRealLaurent y) := by ring
    _ = _ := by rw [hpow]

end Papers.arxiv_2312_17009
