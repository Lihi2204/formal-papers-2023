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

public import Papers.arxiv_2312_17009.Metallic

/-!
# Super $\delta$-Fractions of Metallic $q$-Numbers and Shifted Hankel Reductions

Formalization of the $1$-periodic super $\delta$-fractions ($\delta = 3$) of metallic $q$-deformed
irrationals, their golden and silver specializations, and the general shifted Hankel determinant
relation between $\Delta_n^{(k)}([y_k]_q)$ and $\Delta_{n - k - 1}^{(k + 1)}([y_k]_q)$ following
Valentin Ovsienko and Emmanuel Pedon, *Continued fractions for $q$-deformed real numbers,
$\{-1,0,1\}$-Hankel determinants, and Somos-Gale-Robinson sequences*
(`main.tex`, Subsections 1.2, 3.2, and 4.1).

## Main declarations

- `Papers.arxiv_2312_17009.metallicAnglePoly`, `Papers.arxiv_2312_17009.metallicAngleSubPoly`,
  `Papers.arxiv_2312_17009.metallicAnglePoly_one` ,
  `Papers.arxiv_2312_17009.metallicAnglePoly_two` ,
  `Papers.arxiv_2312_17009.metallicAnglePoly_of_three_le` ,
  `Papers.arxiv_2312_17009.degree_metallicAnglePoly` ,
  `Papers.arxiv_2312_17009.natDegree_metallicAnglePoly` : the polynomial $\langle n \rangle_q =
  q [n]_q +
  (1 + q^n)(1 - q)$, its reduced companion $U_n(q)$, degree formulas, and three-branch expansion.
- `Papers.arxiv_2312_17009.qRealShift_metallicNumber_quadratic`,
  `Papers.arxiv_2312_17009.qRealShift_metallicNumber_eq_mul_inv` : quadratic equation and
  fixed-point quotient
  identity for $\sigma_q(y_n)$.
- `Papers.arxiv_2312_17009.metallicQSeries_eq_cfLimit` ,
  `Papers.arxiv_2312_17009.qRealShift_metallicNumber_eq_cfLimit` ,
  `Papers.arxiv_2312_17009.qRealShift_metallicNumber_eq_superDeltaFraction`,
  `Papers.arxiv_2312_17009.isSuperDeltaAdmissible_metallicAngleSubPoly` : $1$-periodic super
  $\delta$-fraction
  ($\delta = 3$) expansions of $[y_n]_q$ and $\sigma_q(y_n)$.
- `Papers.arxiv_2312_17009.goldenShift_two_eq_jFraction` ,
  `Papers.arxiv_2312_17009.goldenShift_two_eq_inv_cfLimit` ,
  `Papers.arxiv_2312_17009.silverShift_four_eq_jFraction` ,
  `Papers.arxiv_2312_17009.silverShift_four_eq_inv_cfLimit` :
  $1$-periodic J-fraction specializations for $G^{(2)}(q)$ and $S^{(4)}(q)$.
- `Papers.arxiv_2312_17009.hankelDet_metallicQSeries_shift`,
  `Papers.arxiv_2312_17009.hankelDet_metallicQSeries_add_succ_shift`,
  `Papers.arxiv_2312_17009.hankelDet_metallicQSeries_shift_eq_zero_of_le` : general reduction
  from $k$-shifted to
  $(k + 1)$-shifted Hankel determinants of $[y_k]_q$.

## Source correspondence

- `main.tex`:
  - Subsection 1.2:
    `Papers.arxiv_2312_17009.goldenShift_two_eq_jFraction` ,
    `Papers.arxiv_2312_17009.goldenShift_two_eq_inv_cfLimit` ,
    `Papers.arxiv_2312_17009.silverShift_four_eq_jFraction` ,
    `Papers.arxiv_2312_17009.silverShift_four_eq_inv_cfLimit` .
  - Subsection 3.2:
    `Papers.arxiv_2312_17009.metallicAnglePoly` ,
    `Papers.arxiv_2312_17009.metallicAnglePoly_one` ,
    `Papers.arxiv_2312_17009.metallicAnglePoly_two` ,
    `Papers.arxiv_2312_17009.metallicAnglePoly_of_three_le` ,
    `Papers.arxiv_2312_17009.qRealShift_metallicNumber_quadratic`,
    `Papers.arxiv_2312_17009.qRealShift_metallicNumber_eq_mul_inv` ,
    `Papers.arxiv_2312_17009.metallicQSeries_eq_cfLimit` ,
    `Papers.arxiv_2312_17009.qRealShift_metallicNumber_eq_cfLimit`,
    `Papers.arxiv_2312_17009.qRealShift_metallicNumber_eq_superDeltaFraction`,
    `Papers.arxiv_2312_17009.isSuperDeltaAdmissible_metallicAngleSubPoly`.
  - Subsection 4.1:
    `Papers.arxiv_2312_17009.hankelDet_metallicQSeries_shift`,
    `Papers.arxiv_2312_17009.hankelDet_metallicQSeries_add_succ_shift`,
    `Papers.arxiv_2312_17009.hankelDet_metallicQSeries_shift_eq_zero_of_le`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2312_17009

private lemma constantCoeff_X_pow_pos_sd {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ n) = 0 := by
  rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]

private lemma eq_of_X_pow_mul_eq_sd {R : Type*} [Semiring R] {k : ℕ} {f g : R⟦X⟧}
    (h : PowerSeries.X ^ k * f = PowerSeries.X ^ k * g) : f = g := by
  ext i
  simpa only [PowerSeries.coeff_X_pow_mul] using congrArg (PowerSeries.coeff (i + k)) h

private lemma one_sub_X_mul_coe_polyQInt_int (n : ℕ) :
    (1 - PowerSeries.X) * (QAnalogue.polyQInt ℤ n : ℤ⟦X⟧) = 1 - (PowerSeries.X : ℤ⟦X⟧) ^ n := by
  have hcoe : ((QAnalogue.polyQInt ℤ n : ℤ[X]) : ℤ⟦X⟧) =
      QAnalogue.qInt (PowerSeries.X : ℤ⟦X⟧) n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [QAnalogue.polyQInt_succ, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X, ih,
        QAnalogue.qInt_succ]
  rw [hcoe, QAnalogue.one_sub_mul_qInt]

private lemma coe_two_poly_int : ((2 : ℤ[X]) : ℤ⟦X⟧) = 2 := by
  rw [show (2 : ℤ[X]) = 1 + 1 by norm_num, Polynomial.coe_add, Polynomial.coe_one]; norm_num

/-! ### The Polynomial $\langle n \rangle_X$ and Its Companion $U_n(X)$ -/

/-- The polynomial $\langle n \rangle_X = X [n]_X + (1 + X^n)(1 - X) \in \mathbb{Z}[X]$. -/
noncomputable def metallicAnglePoly (n : ℕ) : ℤ[X] :=
  Polynomial.X * QAnalogue.polyQInt ℤ n + (1 + Polynomial.X ^ n) * (1 - Polynomial.X)

/-- Definitional unfolding of `metallicAnglePoly`. -/
theorem metallicAnglePoly_def (n : ℕ) :
    metallicAnglePoly n =
      Polynomial.X * QAnalogue.polyQInt ℤ n + (1 + Polynomial.X ^ n) * (1 - Polynomial.X) := by
  rfl

@[simp, grind =]
theorem coeff_zero_metallicAnglePoly {n : ℕ} (hn : 1 ≤ n) :
    (metallicAnglePoly n).coeff 0 = 1 := by
  rw [metallicAnglePoly_def]
  simp [Polynomial.coeff_X_pow, show 0 ≠ n by omega]

/-- Constant coefficient `1` of `(metallicAnglePoly n : ℤ⟦X⟧)` for `1 ≤ n`. -/
theorem constantCoeff_coe_metallicAnglePoly {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.constantCoeff (metallicAnglePoly n : ℤ⟦X⟧) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    coeff_zero_metallicAnglePoly hn]

/-- Evaluation `metallicAnglePoly 1 = 1 + X - X^2`. -/
theorem metallicAnglePoly_one :
    metallicAnglePoly 1 = 1 + Polynomial.X - Polynomial.X ^ 2 := by
  rw [metallicAnglePoly_def, QAnalogue.polyQInt_one]; ring

/-- Evaluation `metallicAnglePoly 2 = 1 + 2 * X^2 - X^3`. -/
theorem metallicAnglePoly_two :
    metallicAnglePoly 2 = 1 + 2 * Polynomial.X ^ 2 - Polynomial.X ^ 3 := by
  rw [metallicAnglePoly_def, QAnalogue.polyQInt_succ, QAnalogue.polyQInt_one]; ring

/-- Closed expansion of `metallicAnglePoly n` for `2 ≤ n`. -/
theorem metallicAnglePoly_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    metallicAnglePoly n =
      1 + (∑ j ∈ Finset.Ico 2 n, Polynomial.X ^ j) + 2 * Polynomial.X ^ n -
        Polynomial.X ^ (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp [metallicAnglePoly_two]
  | succ m hm ih =>
    have hstep : metallicAnglePoly (m + 1) - metallicAnglePoly m =
        -Polynomial.X ^ m + 3 * Polynomial.X ^ (m + 1) - Polynomial.X ^ (m + 2) := by
      rw [metallicAnglePoly_def, metallicAnglePoly_def, QAnalogue.polyQInt_succ]; ring
    rw [Finset.sum_Ico_succ_top hm]
    linear_combination hstep + ih

/-- Closed expansion of `metallicAnglePoly n` for `3 ≤ n`. -/
theorem metallicAnglePoly_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    metallicAnglePoly n =
      1 + (∑ j ∈ Finset.Ico 2 n, Polynomial.X ^ j) + 2 * Polynomial.X ^ n -
        Polynomial.X ^ (n + 1) :=
  metallicAnglePoly_of_two_le (by omega)

/-- Three-branch piecewise expansion of `metallicAnglePoly n` for `1 ≤ n`. -/
theorem metallicAnglePoly_piecewise {n : ℕ} (hn : 1 ≤ n) :
    metallicAnglePoly n =
      if n = 1 then 1 + Polynomial.X - Polynomial.X ^ 2
      else if n = 2 then 1 + 2 * Polynomial.X ^ 2 - Polynomial.X ^ 3
      else 1 + (∑ j ∈ Finset.Ico 2 n, Polynomial.X ^ j) + 2 * Polynomial.X ^ n -
        Polynomial.X ^ (n + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [metallicAnglePoly_one]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
    · simp [metallicAnglePoly_two]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact metallicAnglePoly_of_three_le hn3

private lemma coeff_polyQInt_eq_zero_of_le (n d : ℕ) (hd : n ≤ d) :
    (QAnalogue.polyQInt ℤ n).coeff d = 0 := by
  rw [← Polynomial.coeff_coe, coeff_polyQInt_powerSeries, ite_eq_right (by omega)]

/-- Exact natural degree `(metallicAnglePoly n).natDegree = n + 1` for `1 ≤ n`. -/
@[simp, grind =]
theorem natDegree_metallicAnglePoly {n : ℕ} (hn : 1 ≤ n) :
    (metallicAnglePoly n).natDegree = n + 1 := by
  have hexp : metallicAnglePoly n =
      Polynomial.X * QAnalogue.polyQInt ℤ n + 1 - Polynomial.X +
        Polynomial.X ^ n - Polynomial.X ^ (n + 1) := by
    rw [metallicAnglePoly_def]; ring
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_) ?_
  · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [hexp]
    simp [coeff_polyQInt_eq_zero_of_le n d' (by omega), Polynomial.coeff_one,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, show d' ≠ 0 by omega,
      show d' + 1 ≠ n by omega, show d' ≠ n by omega]
  · rw [hexp]
    simp [coeff_polyQInt_eq_zero_of_le n n le_rfl, Polynomial.coeff_one, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, show n ≠ 0 by omega]

/-- Exact degree `(metallicAnglePoly n).degree = n + 1` for `1 ≤ n`. -/
theorem degree_metallicAnglePoly {n : ℕ} (hn : 1 ≤ n) :
    (metallicAnglePoly n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
  have hne : metallicAnglePoly n ≠ 0 := fun h0 ↦ by
    have hdeg := natDegree_metallicAnglePoly hn
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  rw [Polynomial.degree_eq_natDegree hne, natDegree_metallicAnglePoly hn]

/-- Reduced polynomial $U_n(X) \in \mathbb{Z}[X]$ satisfying
$1 + X U_n(X) = \langle n \rangle_X$ for `1 ≤ n`. -/
noncomputable def metallicAngleSubPoly (n : ℕ) : ℤ[X] :=
  QAnalogue.polyQInt ℤ n - 1 + Polynomial.X ^ (n - 1) - Polynomial.X ^ n

/-- Definitional unfolding of `metallicAngleSubPoly`. -/
theorem metallicAngleSubPoly_def (n : ℕ) :
    metallicAngleSubPoly n =
      QAnalogue.polyQInt ℤ n - 1 + Polynomial.X ^ (n - 1) - Polynomial.X ^ n := by rfl

/-- Decomposition `1 + X * metallicAngleSubPoly n = metallicAnglePoly n` for `1 ≤ n`. -/
theorem one_add_X_mul_metallicAngleSubPoly {n : ℕ} (hn : 1 ≤ n) :
    1 + Polynomial.X * metallicAngleSubPoly n = metallicAnglePoly n := by
  have hpow : (Polynomial.X : ℤ[X]) * Polynomial.X ^ (n - 1) = Polynomial.X ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  calc 1 + Polynomial.X * metallicAngleSubPoly n
      = Polynomial.X * QAnalogue.polyQInt ℤ n + 1 - Polynomial.X +
          Polynomial.X * Polynomial.X ^ (n - 1) - Polynomial.X ^ (n + 1) := by
        rw [metallicAngleSubPoly_def]; ring
    _ = Polynomial.X * QAnalogue.polyQInt ℤ n + (1 + Polynomial.X ^ n) * (1 - Polynomial.X) := by
        rw [hpow]; ring
    _ = metallicAnglePoly n := (metallicAnglePoly_def n).symm

/-- Coefficients of `metallicAngleSubPoly n` vanish in all degrees `d ≥ n + 1`. -/
theorem coeff_metallicAngleSubPoly_eq_zero {n d : ℕ} (hd : n + 1 ≤ d) :
    (metallicAngleSubPoly n).coeff d = 0 := by
  rw [metallicAngleSubPoly_def]
  simp [coeff_polyQInt_eq_zero_of_le n d (by omega), Polynomial.coeff_one, Polynomial.coeff_X_pow,
    show d ≠ 0 by omega, show d ≠ n - 1 by omega, show d ≠ n by omega]

/-! ### $1$-Periodic Super $\delta$-Fractions and Golden/Silver Specializations -/

/-- Identification of `qRealShift (metallicNumber n)` with `seriesShift (metallicQSeries n) (n + 1)`
for `1 ≤ n`. -/
theorem qRealShift_metallicNumber_eq_seriesShift {n : ℕ} (hn : 1 ≤ n) :
    qRealShift (metallicNumber n) = seriesShift (metallicQSeries n) (n + 1) := by
  have hdecomp := qRealSeries_eq_polyQInt_add_pow_mul_qRealShift
    (natCast_lt_metallicNumber n).le (metallicNumber_lt_add_one hn)
  ext i; have hc := congrArg (PowerSeries.coeff (i + (n + 1))) hdecomp
  rw [← metallicQSeries_def, map_add, coeff_polyQInt_powerSeries,
    ite_eq_right (by omega : ¬ i + (n + 1) < n), zero_add, PowerSeries.coeff_X_pow_mul] at hc
  rw [coeff_seriesShift, hc]

/-- Factorization of `qRealShift (metallicNumber n)` as
`X ^ (n - 1) * seriesShift (metallicQSeries n) (2 * n)` for `1 ≤ n`. -/
theorem qRealShift_metallicNumber_eq_pow_mul_seriesShift {n : ℕ} (hn : 1 ≤ n) :
    qRealShift (metallicNumber n) =
      PowerSeries.X ^ (n - 1) * seriesShift (metallicQSeries n) (2 * n) := by
  rw [qRealShift_metallicNumber_eq_seriesShift hn]; ext i
  rw [coeff_seriesShift, PowerSeries.coeff_X_pow_mul']
  by_cases hi : n - 1 ≤ i
  · rw [ite_eq_left hi, coeff_seriesShift, show i - (n - 1) + 2 * n = i + (n + 1) by omega]
  · rw [ite_eq_right hi]; exact coeff_metallicQSeries_eq_zero (by omega) (by omega)

/-- Quadratic equation satisfied by `qRealShift (metallicNumber n)` for `1 ≤ n`:
$X^{n + 2} \sigma_q(y_n)^2 + \langle n \rangle_X \sigma_q(y_n) - X^{n - 1} = 0$. -/
theorem qRealShift_metallicNumber_quadratic {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.X ^ (n + 2) * qRealShift (metallicNumber n) ^ 2 +
      (metallicAnglePoly n : ℤ⟦X⟧) * qRealShift (metallicNumber n) -
        PowerSeries.X ^ (n - 1) = 0 := by
  set σ : ℤ⟦X⟧ := qRealShift (metallicNumber n)
  set P : ℤ⟦X⟧ := (QAnalogue.polyQInt ℤ n : ℤ⟦X⟧)
  set A : ℤ⟦X⟧ := (metallicAnglePoly n : ℤ⟦X⟧)
  have hY : metallicQSeries n = P + PowerSeries.X ^ (n + 1) * σ := by
    rw [metallicQSeries_def]
    exact qRealSeries_eq_polyQInt_add_pow_mul_qRealShift
      (natCast_lt_metallicNumber n).le (metallicNumber_lt_add_one hn)
  have hA : A = PowerSeries.X * P + (1 + PowerSeries.X ^ n) * (1 - PowerSeries.X) := by
    dsimp [A, P]; rw [metallicAnglePoly_def]; push_cast; ring
  have htelesc : (1 + PowerSeries.X ^ n) * ((1 - PowerSeries.X) * P) =
      1 - PowerSeries.X ^ (2 * n) := by
    dsimp [P]; rw [one_sub_X_mul_coe_polyQInt_int, two_mul, pow_add]; ring
  have hquad : PowerSeries.X * (P + PowerSeries.X ^ (n + 1) * σ) ^ 2 +
      ((1 + PowerSeries.X ^ n) * (1 - PowerSeries.X) - PowerSeries.X * P) *
        (P + PowerSeries.X ^ (n + 1) * σ) = 1 := by
    have h := metallicQSeries_quadratic hn
    rwa [hY] at h
  have hpow : (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1) * PowerSeries.X ^ (n - 1) =
      PowerSeries.X ^ (2 * n) := by
    rw [← pow_add, show n + 1 + (n - 1) = 2 * n by omega]
  apply eq_of_X_pow_mul_eq_sd (k := n + 1)
  rw [mul_zero]
  linear_combination hquad - htelesc - hpow + PowerSeries.X ^ (n + 1) * σ * hA

/-- Fixed-point quotient relation for `qRealShift (metallicNumber n)` (`1 ≤ n`):
$\sigma_q(y_n) = X^{n - 1} (\langle n \rangle_X + X^{n + 2} \sigma_q(y_n))^{-1}$. -/
theorem qRealShift_metallicNumber_eq_mul_inv {n : ℕ} (hn : 1 ≤ n) :
    qRealShift (metallicNumber n) =
      PowerSeries.X ^ (n - 1) *
        Ring.inverse
          ((metallicAnglePoly n : ℤ⟦X⟧) +
            PowerSeries.X ^ (n + 2) * qRealShift (metallicNumber n)) := by
  set σ : ℤ⟦X⟧ := qRealShift (metallicNumber n)
  set D : ℤ⟦X⟧ := (metallicAnglePoly n : ℤ⟦X⟧) + PowerSeries.X ^ (n + 2) * σ
  have hD : IsUnit D := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [D, constantCoeff_coe_metallicAnglePoly hn,
      constantCoeff_X_pow_pos_sd (by omega : 1 ≤ n + 2)]
  have hmul : σ * D = PowerSeries.X ^ (n - 1) := by
    dsimp [D]
    linear_combination qRealShift_metallicNumber_quadratic hn
  calc σ = (σ * D) * Ring.inverse D := by rw [mul_assoc, Ring.mul_inverse_cancel D hD, mul_one]
    _ = PowerSeries.X ^ (n - 1) * Ring.inverse D := by rw [hmul]

/-- `1`-periodic continued-fraction quotient formula for `qRealShift (metallicNumber n)` (`1 ≤ n`).
-/
theorem qRealShift_metallicNumber_eq_mul_inv_cfLimit {n : ℕ} (hn : 1 ≤ n) :
    qRealShift (metallicNumber n) =
      PowerSeries.X ^ (n - 1) *
        Ring.inverse
          (PowerSeries.cfLimit
            (fun _ ↦ (metallicAnglePoly n : ℤ⟦X⟧))
            (fun _ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) := by
  set σ : ℤ⟦X⟧ := qRealShift (metallicNumber n)
  set A : ℤ⟦X⟧ := (metallicAnglePoly n : ℤ⟦X⟧)
  set D : ℤ⟦X⟧ := A + PowerSeries.X ^ (n + 2) * σ
  have hσ : σ = PowerSeries.X ^ (n - 1) * Ring.inverse D :=
    qRealShift_metallicNumber_eq_mul_inv hn
  have hD_step : D = A + PowerSeries.X ^ (2 * n + 1) * Ring.inverse D := by
    dsimp [D]
    conv_lhs => rw [hσ]
    rw [← mul_assoc, ← pow_add, show n + 2 + (n - 1) = 2 * n + 1 by omega]
  have hD_cf : D = PowerSeries.cfLimit (fun _ ↦ A) (fun _ ↦ PowerSeries.X ^ (2 * n + 1)) :=
    PowerSeries.eq_cfLimit_of_shift (g := fun _ ↦ D)
      (fun _ ↦ by rw [constantCoeff_coe_metallicAnglePoly hn]; exact isUnit_one)
      (fun _ ↦ constantCoeff_X_pow_pos_sd (by omega))
      (fun _ ↦ hD_step)
  rwa [← hD_cf]

/-- `1`-periodic `cfLimit` expansion of `qRealShift (metallicNumber n)` (`1 ≤ n`). -/
theorem qRealShift_metallicNumber_eq_cfLimit {n : ℕ} (hn : 1 ≤ n) :
    qRealShift (metallicNumber n) =
      PowerSeries.cfLimit
        (fun i ↦ if i = 0 then 0 else (metallicAnglePoly n : ℤ⟦X⟧))
        (fun i ↦ if i = 0 then PowerSeries.X ^ (n - 1) else PowerSeries.X ^ (2 * n + 1)) := by
  rw [PowerSeries.cfLimit_eq_add_mul_inv_of_succ
      (fun _ ↦ by simp [constantCoeff_coe_metallicAnglePoly hn])
      (fun _ ↦ by simp [constantCoeff_X_pow_pos_sd (by omega : 1 ≤ 2 * n + 1)])]
  simpa using qRealShift_metallicNumber_eq_mul_inv_cfLimit hn

/-- `1`-periodic continued-fraction expansion of `metallicQSeries n` (`1 ≤ n`). -/
theorem metallicQSeries_eq_cfLimit {n : ℕ} (hn : 1 ≤ n) :
    metallicQSeries n =
      PowerSeries.cfLimit
        (fun i ↦ if i = 0 then (QAnalogue.polyQInt ℤ n : ℤ⟦X⟧)
          else (metallicAnglePoly n : ℤ⟦X⟧))
        (fun i ↦ if i = 0 then PowerSeries.X ^ (2 * n)
          else PowerSeries.X ^ (2 * n + 1)) := by
  rw [PowerSeries.cfLimit_eq_add_mul_inv_of_succ
      (fun _ ↦ by simp [constantCoeff_coe_metallicAnglePoly hn])
      (fun _ ↦ by simp [constantCoeff_X_pow_pos_sd (by omega : 1 ≤ 2 * n + 1)])]
  simp only [↓reduceIte, Nat.succ_ne_zero]
  rw [metallicQSeries_def,
    qRealSeries_eq_polyQInt_add_pow_mul_qRealShift
      (natCast_lt_metallicNumber n).le (metallicNumber_lt_add_one hn),
    qRealShift_metallicNumber_eq_mul_inv_cfLimit hn, ← mul_assoc, ← pow_add,
    show n + 1 + (n - 1) = 2 * n by omega]

/-- Quotient continued-fraction form of `metallicQSeries n` (`1 ≤ n`). -/
theorem metallicQSeries_eq_add_mul_inv_cfLimit {n : ℕ} (hn : 1 ≤ n) :
    metallicQSeries n =
      (QAnalogue.polyQInt ℤ n : ℤ⟦X⟧) +
        PowerSeries.X ^ (2 * n) *
          Ring.inverse
            (PowerSeries.cfLimit
              (fun _ ↦ (metallicAnglePoly n : ℤ⟦X⟧))
              (fun _ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) := by
  rw [metallicQSeries_eq_cfLimit hn,
    PowerSeries.cfLimit_eq_add_mul_inv_of_succ
      (fun _ ↦ by simp [constantCoeff_coe_metallicAnglePoly hn])
      (fun _ ↦ by simp [constantCoeff_X_pow_pos_sd (by omega : 1 ≤ 2 * n + 1)])]
  simp

/-- Super `δ`-fraction admissibility (`δ = 3`) of `(fun _ ↦ n - 1, fun _ ↦ metallicAngleSubPoly n)`.
-/
theorem isSuperDeltaAdmissible_metallicAngleSubPoly (n : ℕ) :
    PowerSeries.IsSuperDeltaAdmissible 3 (fun _ ↦ n - 1) (fun _ ↦ metallicAngleSubPoly n) := by
  refine ⟨by omega, fun _ d hd ↦ ?_⟩
  dsimp only at hd
  exact coeff_metallicAngleSubPoly_eq_zero (by omega)

/-- Super `δ`-fraction (`δ = 3`) representation of `qRealShift (metallicNumber n)` (`1 ≤ n`). -/
theorem qRealShift_metallicNumber_eq_superDeltaFraction {n : ℕ} (hn : 1 ≤ n) :
    qRealShift (metallicNumber n) =
      PowerSeries.superDeltaFraction 3 (fun i ↦ if i = 0 then 1 else -1)
        (fun _ ↦ n - 1) (fun _ ↦ metallicAngleSubPoly n) := by
  rw [qRealShift_metallicNumber_eq_cfLimit hn, PowerSeries.superDeltaFraction_def]
  have hsub : 1 + PowerSeries.X * (metallicAngleSubPoly n : ℤ⟦X⟧) =
      (metallicAnglePoly n : ℤ⟦X⟧) := by
    have h := congrArg (fun p : ℤ[X] ↦ (p : ℤ⟦X⟧)) (one_add_X_mul_metallicAngleSubPoly hn)
    simpa only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_X]
      using h
  have ha : (fun i : ℕ ↦ if i = 0 then (0 : ℤ⟦X⟧) else (metallicAnglePoly n : ℤ⟦X⟧)) =
      fun i : ℕ ↦ if i = 0 then 0 else 1 + PowerSeries.X * (metallicAngleSubPoly n : ℤ⟦X⟧) := by
    funext i; cases i <;> simp [hsub]
  have hb : (fun i : ℕ ↦
        if i = 0 then (PowerSeries.X : ℤ⟦X⟧) ^ (n - 1) else PowerSeries.X ^ (2 * n + 1)) =
      fun i : ℕ ↦ if i = 0 then PowerSeries.C (if 0 = 0 then (1 : ℤ) else -1) *
          PowerSeries.X ^ (n - 1)
        else -PowerSeries.C (if i = 0 then (1 : ℤ) else -1) *
          PowerSeries.X ^ ((n - 1) + (n - 1) + 3) := by
    funext i
    cases i with
    | zero => simp
    | succ j => simp [show (n - 1) + (n - 1) + 3 = 2 * n + 1 by omega]
  rw [ha, hb]

/-- Identification `goldenShift 2 = qRealShift (metallicNumber 1)`. -/
theorem goldenShift_two_eq_qRealShift : goldenShift 2 = qRealShift (metallicNumber 1) := by
  rw [goldenShift_def, goldenQSeries_def, qRealShift_metallicNumber_eq_seriesShift le_rfl]

/-- `1`-periodic J-fraction expansion of `goldenShift 2`. -/
theorem goldenShift_two_eq_jFraction :
    goldenShift 2 =
      PowerSeries.genJFraction (fun i ↦ if i = 0 then 1 else -1) (fun _ ↦ 3)
        (fun _ ↦ 1 - Polynomial.X) := by
  have hsub1 : metallicAngleSubPoly 1 = 1 - Polynomial.X := by
    rw [metallicAngleSubPoly_def, QAnalogue.polyQInt_one]; ring
  rw [goldenShift_two_eq_qRealShift, qRealShift_metallicNumber_eq_superDeltaFraction le_rfl,
    hsub1, show (1 - 1 : ℕ) = 0 from rfl, PowerSeries.superDeltaFraction_const_zero]

/-- Quotient continued-fraction form of `goldenShift 2`. -/
theorem goldenShift_two_eq_inv_cfLimit :
    goldenShift 2 =
      Ring.inverse
        (PowerSeries.cfLimit
          (fun _ ↦ (1 + PowerSeries.X - PowerSeries.X ^ 2 : ℤ⟦X⟧))
          (fun _ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ 3)) := by
  have hA1 : ((metallicAnglePoly 1 : ℤ[X]) : ℤ⟦X⟧) = 1 + PowerSeries.X - PowerSeries.X ^ 2 := by
    rw [metallicAnglePoly_one, Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_X]
  simpa [goldenShift_two_eq_qRealShift, hA1] using
    qRealShift_metallicNumber_eq_mul_inv_cfLimit (n := 1) le_rfl

/-- Identification `qRealShift (metallicNumber 2) = X * silverShift 4`. -/
theorem qRealShift_metallicNumber_two :
    qRealShift (metallicNumber 2) = PowerSeries.X * silverShift 4 := by
  simpa [silverShift_def, silverQSeries_def] using
    qRealShift_metallicNumber_eq_pow_mul_seriesShift (n := 2) (by omega)

/-- Quotient continued-fraction form of `silverShift 4`. -/
theorem silverShift_four_eq_inv_cfLimit :
    silverShift 4 =
      Ring.inverse
        (PowerSeries.cfLimit
          (fun _ ↦ (1 + 2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 : ℤ⟦X⟧))
          (fun _ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ 5)) := by
  apply eq_of_X_pow_mul_eq_sd (k := 1)
  have hA2 : ((metallicAnglePoly 2 : ℤ[X]) : ℤ⟦X⟧) =
      1 + 2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by
    rw [metallicAnglePoly_two, Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_mul, coe_two_poly_int, Polynomial.coe_pow, Polynomial.coe_pow,
      Polynomial.coe_X]
  have h := qRealShift_metallicNumber_eq_mul_inv_cfLimit (n := 2) (by omega)
  rw [qRealShift_metallicNumber_two, hA2, show (2 - 1 : ℕ) = 1 from rfl,
    show 2 * 2 + 1 = 5 from rfl] at h
  simpa [pow_one] using h

/-- `1`-periodic J-fraction expansion of `silverShift 4`. -/
theorem silverShift_four_eq_jFraction :
    silverShift 4 =
      PowerSeries.genJFraction (fun i ↦ if i = 0 then 1 else -1) (fun _ ↦ 5)
        (fun _ ↦ 2 * Polynomial.X - Polynomial.X ^ 2) := by
  rw [silverShift_four_eq_inv_cfLimit,
    PowerSeries.genJFraction_eq_mul_inv (fun _ ↦ by omega)]
  have ha : (fun _ : ℕ ↦ (1 + 2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 : ℤ⟦X⟧)) =
      fun _ : ℕ ↦ 1 + PowerSeries.X * ((2 * Polynomial.X - Polynomial.X ^ 2 : ℤ[X]) : ℤ⟦X⟧) := by
    funext _
    rw [Polynomial.coe_sub, Polynomial.coe_mul, coe_two_poly_int, Polynomial.coe_pow,
      Polynomial.coe_X]
    ring
  have hb : (fun _ : ℕ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ 5) =
      fun i : ℕ ↦ -PowerSeries.C (if i + 1 = 0 then (1 : ℤ) else -1) * PowerSeries.X ^ 5 := by
    funext i; simp
  simp only [↓reduceIte, map_one, one_mul, ha, hb]

/-! ### Shifted Hankel Determinant Reductions -/

private lemma seriesShift_metallicQSeries_self {k : ℕ} (hk : 1 ≤ k) :
    seriesShift (metallicQSeries k) k =
      PowerSeries.X ^ k *
        Ring.inverse
          (1 + PowerSeries.X * (metallicAngleSubPoly k : ℤ⟦X⟧) -
            PowerSeries.X ^ (k + 2) * (-qRealShift (metallicNumber k))) := by
  set σ : ℤ⟦X⟧ := qRealShift (metallicNumber k)
  have hxk : seriesShift (metallicQSeries k) k = PowerSeries.X * σ := by
    have h := qRealSeries_eq_polyQInt_add_pow_mul_qRealShift
      (natCast_lt_metallicNumber k).le (metallicNumber_lt_add_one hk)
    ext i
    have hc := congrArg (PowerSeries.coeff (i + k)) h
    rw [← metallicQSeries_def, map_add, coeff_polyQInt_powerSeries,
      ite_eq_right (by omega : ¬ i + k < k), zero_add, pow_succ, mul_assoc,
      PowerSeries.coeff_X_pow_mul] at hc
    rw [coeff_seriesShift, hc]
  have hsub : 1 + PowerSeries.X * (metallicAngleSubPoly k : ℤ⟦X⟧) =
      (metallicAnglePoly k : ℤ⟦X⟧) := by
    have h := congrArg (fun p : ℤ[X] ↦ (p : ℤ⟦X⟧)) (one_add_X_mul_metallicAngleSubPoly hk)
    simpa only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_X]
      using h
  have h1 := congrArg (PowerSeries.X * ·) (qRealShift_metallicNumber_eq_mul_inv hk)
  dsimp only [σ] at hxk ⊢
  rw [hxk, h1, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk, ← hsub, mul_neg, sub_neg_eq_add]

/-- Vanishing of the `k`-shifted Hankel determinant `hankelDet (metallicQSeries k) n k` for
`1 ≤ n ≤ k`. -/
theorem hankelDet_metallicQSeries_shift_eq_zero_of_le {k n : ℕ} (hk : 1 ≤ k) (hn1 : 1 ≤ n)
    (hnk : n ≤ k) : PowerSeries.hankelDet (metallicQSeries k) n k = 0 := by
  have h0 : PowerSeries.hankelDet (metallicQSeries k) n k =
      PowerSeries.hankelDet (seriesShift (metallicQSeries k) k) n 0 := by
    simp
  rw [h0, seriesShift_metallicQSeries_self hk]
  exact PowerSeries.hankelDet_X_pow_mul_inv_one_add_X_mul_eq_zero hn1 hnk _ _

/-- Natural-exponent shifted Hankel determinant reduction for `metallicQSeries k` (`1 ≤ k`):
$\Delta_{m + k + 1}^{(k)}([y_k]_q) = (-1)^{m + k(k + 1)/2} \Delta_m^{(k + 1)}([y_k]_q)$. -/
theorem hankelDet_metallicQSeries_add_succ_shift {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    PowerSeries.hankelDet (metallicQSeries k) (m + k + 1) k =
      (-1 : ℤ) ^ (m + k * (k + 1) / 2) *
        PowerSeries.hankelDet (metallicQSeries k) m (k + 1) := by
  have hlhs : PowerSeries.hankelDet (metallicQSeries k) (m + k + 1) k =
      PowerSeries.hankelDet (seriesShift (metallicQSeries k) k) (m + k + 1) 0 := by
    simp
  have hrhs : PowerSeries.hankelDet (qRealShift (metallicNumber k)) m 0 =
      PowerSeries.hankelDet (metallicQSeries k) m (k + 1) := by
    rw [qRealShift_metallicNumber_eq_seriesShift hk, hankelDet_seriesShift, zero_add]
  rw [hlhs, seriesShift_metallicQSeries_self hk,
    PowerSeries.hankelDet_X_pow_mul_inv_one_add_X_mul
      (fun d hd ↦ coeff_metallicAngleSubPoly_eq_zero hd) (-qRealShift (metallicNumber k)) m,
    PowerSeries.hankelDet_neg, ← mul_assoc, ← pow_add, Nat.add_comm (k * (k + 1) / 2) m, hrhs]

/-- Shifted Hankel determinant relation for `metallicQSeries k` (`1 ≤ k`, `k + 1 ≤ n`):
$\Delta_n^{(k)}([y_k]_q) = (-1)^{n + (k + 1)(k - 2)/2} \Delta_{n - k - 1}^{(k + 1)}([y_k]_q)$. -/
theorem hankelDet_metallicQSeries_shift {k n : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n) :
    PowerSeries.hankelDet (metallicQSeries k) n k =
      (((-1 : ℤˣ) ^ ((n : ℤ) + ((k : ℤ) + 1) * ((k : ℤ) - 2) / 2) : ℤˣ) : ℤ) *
        PowerSeries.hankelDet (metallicQSeries k) (n - k - 1) (k + 1) := by
  set m : ℕ := n - k - 1
  have hn_eq : n = m + k + 1 := by omega
  set q : ℕ := k * (k + 1) / 2
  have h2q : 2 * q = k * (k + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  have h2q_int : (2 : ℤ) * (q : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by exact_mod_cast h2q
  have hdiv : (((k : ℤ) + 1) * ((k : ℤ) - 2)) / 2 = (q : ℤ) - ((k : ℤ) + 1) := by
    have hnum : ((k : ℤ) + 1) * ((k : ℤ) - 2) = 2 * ((q : ℤ) - ((k : ℤ) + 1)) := by
      linear_combination -h2q_int
    rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
  have hexp : (n : ℤ) + ((k : ℤ) + 1) * ((k : ℤ) - 2) / 2 = ((m + q : ℕ) : ℤ) := by
    rw [hdiv, hn_eq]; push_cast; omega
  have hsign : (((-1 : ℤˣ) ^ ((n : ℤ) + ((k : ℤ) + 1) * ((k : ℤ) - 2) / 2) : ℤˣ) : ℤ) =
      (-1 : ℤ) ^ (m + q) := by
    rw [hexp, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rw [hsign]
  conv_lhs => rw [hn_eq]
  exact hankelDet_metallicQSeries_add_succ_shift hk m

end Papers.arxiv_2312_17009
