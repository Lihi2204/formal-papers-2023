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

public import Papers.arxiv_2312_17009.SuperDeltaMetallic

/-!
# H-Fractions, Hankel Determinants, and Gale-Robinson Recurrences for the $q$-Platinum Ratio

Formalization of the $20$-periodic admissible H-fraction expansion of the $q$-deformed platinum
ratio $P(q) = [y_4]_q = [\sqrt{5} + 2]_q$, the $40$-periodic $\{-1, 0, 1\}$-Hankel determinant
sequences $\Delta_n^{(\ell)}(P)$ ($\ell < 6$), the five row-shift contiguity relations, the
order-$10$ three-term Gale-Robinson (`Somos-10`) recurrence, and explicit $40$-periodic
$\{-1, 0, 1\}$ counterexamples disproving uniqueness from $10$ initial values, proved under
standard Lean axioms following Valentin Ovsienko and Emmanuel Pedon, *Continued fractions for
$q$-deformed real numbers, $\{-1,0,1\}$-Hankel determinants, and Somos-Gale-Robinson sequences*
(`main.tex`, Subsections 4.4 and 4.5(d)).

## Main declarations

- `Papers.arxiv_2312_17009.platinumQSeries_eq_add_shift_eight`,
  `Papers.arxiv_2312_17009.platinumShift_eight_quadratic`: gap decompositions via $P^{(8)}(q)$ and
  the quadratic functional equation of $P^{(8)}(q)$.
- `Papers.arxiv_2312_17009.platinumV`, `Papers.arxiv_2312_17009.platinumK`,
  `Papers.arxiv_2312_17009.platinumU`,
  `Papers.arxiv_2312_17009.isHFractionAdmissible_platinumU`,
  `Papers.arxiv_2312_17009.platinumQSeries_eq_hFraction`: admissible $20$-periodic H-fraction of
  $P(q) = [\sqrt{5} + 2]_q$.
- `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_add_five`,
  `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_eq_shift_succ`,
  `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_contiguity`: row-shift contiguity identities
  for $\Delta_n^{(\ell)}(P)$ ($\ell \le 5$).
- `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_add_forty`,
  `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_zero`,
  `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_five`,
  `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_mem`: $40$-periodicity, explicit period-$40$
  evaluations ($\ell = 0, \dots, 5$), and $\{-1, 0, 1\}$ membership.
- `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_galeRobinson`,
  `Papers.arxiv_2312_17009.somos10_platinum_nonunique_counterexample`: order-$10$ Gale-Robinson
  recurrence for $\ell < 6$ and $40$-periodic $\{-1, 0, 1\}$ counterexamples to $10$-initial-value
  recovery.

## Source correspondence

- `main.tex`:
  - Subsection 1.4 (`\label{MainCon}`, `\label{GRk}` at $k = 4$) and Subsection 4.4
    (`\label{Metal3Sec}`, L1880–1915):
    `Papers.arxiv_2312_17009.platinumQSeries_eq_hFraction`,
    `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_add_five`,
    `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_eq_shift_succ`,
    `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_contiguity`,
    `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_add_forty`,
    `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_zero`,
    `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_one`,
    `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_two`,
    `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_three`,
    `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_four`,
    `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_five`,
    `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_mem`.
  - Subsection 4.5(d) (`\label{GRSec}`, L1955–1962):
    `Papers.arxiv_2312_17009.hankelDet_platinumQSeries_galeRobinson`,
    `Papers.arxiv_2312_17009.somos10_platinum_nonunique_counterexample`.

## Formalization Notes

- **Non-uniqueness of $40$-periodic `Somos-10` recovery from $10$ initial values (`arXiv:2312.17009`
  Subsection 4.5(d), L1960–1961)**:
  Lines 1960–1961 state that the recurrence $\Delta_{n+10}\Delta_n = \Delta_{n+9}\Delta_{n+1} -
  \Delta_{n+5}^2$, combined with $40$-periodicity, recovers the six Hankel determinant sequences of
  $[\sqrt{5}+2]_q$ from their first $10$ values. Because consecutive zeros occur at spacing $10$ in
  each row, division by $\Delta_n$ leaves genuine branching degrees of freedom even after imposing
  $40$-periodicity and $\{-1, 0, 1\}$-valuedness: for every $\ell \in \{0, 1, 2, 3, 4, 5\}$ there
  exists a $40$-periodic sequence $a : \mathbb{N} \to \mathbb{Z}$ taking values in $\{-1, 0, 1\}$,
  satisfying $\eqref{Somos10}$ for all $n$, agreeing with $\Delta_m^{(\ell)}(P)$ for all $m < 10$,
  yet differing from $\Delta_m^{(\ell)}(P)$ at some $m < 40$
  (`Papers.arxiv_2312_17009.somos10_platinum_nonunique_counterexample`).
-/

public section

open scoped Matrix Polynomial PowerSeries

namespace Papers.arxiv_2312_17009

/-! ### Shifted Gap Decompositions and Quadratic Equation for $P^{(8)}(q)$ -/

private lemma constantCoeff_X_pow_pos_pl {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ n) = 0 := by
  rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
private lemma eq_of_X_pow_mul_eq_pl {R : Type*} [Semiring R] {k : ℕ} {f g : R⟦X⟧}
    (h : PowerSeries.X ^ k * f = PowerSeries.X ^ k * g) : f = g := by
  ext i; simpa only [PowerSeries.coeff_X_pow_mul] using congrArg (PowerSeries.coeff (i + k)) h
private lemma coe_two_poly_pl : ((2 : ℤ[X]) : ℤ⟦X⟧) = 2 := by
  rw [show (2 : ℤ[X]) = 1 + 1 by norm_num, Polynomial.coe_add, Polynomial.coe_one]; norm_num
private lemma coe_polyQInt_two_pl : (QAnalogue.polyQInt ℤ 2 : ℤ⟦X⟧) = 1 + PowerSeries.X := by
  rw [QAnalogue.polyQInt_succ, QAnalogue.polyQInt_one, pow_one, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_X]
private lemma coe_polyQInt_three_pl :
    (QAnalogue.polyQInt ℤ 3 : ℤ⟦X⟧) = 1 + PowerSeries.X + PowerSeries.X ^ 2 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, QAnalogue.polyQInt_succ, Polynomial.coe_add,
    Polynomial.coe_pow, Polynomial.coe_X, coe_polyQInt_two_pl]
private lemma coe_polyQInt_four_pl :
    (QAnalogue.polyQInt ℤ 4 : ℤ⟦X⟧) =
      1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, QAnalogue.polyQInt_succ, Polynomial.coe_add,
    Polynomial.coe_pow, Polynomial.coe_X, coe_polyQInt_three_pl]

/-- Gap decomposition `platinumQSeries = 1 + X + X^2 + X^3 + X^8 * platinumShift 8`. -/
theorem platinumQSeries_eq_add_shift_eight :
    platinumQSeries = 1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
      PowerSeries.X ^ 8 * platinumShift 8 := by
  have h := pow_mul_seriesShift_metallicQSeries_of_le_two_mul (n := 4) (ℓ := 8)
    (by omega) (by omega) le_rfl
  rw [← platinumQSeries_def, ← platinumShift_def, coe_polyQInt_four_pl] at h; linear_combination -h
/-- Gap decomposition `platinumShift 1 = 1 + X + X^2 + X^7 * platinumShift 8`. -/
theorem platinumShift_one_eq_add_shift_eight :
    platinumShift 1 = 1 + PowerSeries.X + PowerSeries.X ^ 2 +
      PowerSeries.X ^ 7 * platinumShift 8 := by
  apply eq_of_X_pow_mul_eq_pl (k := 1)
  have h := pow_mul_seriesShift_metallicQSeries_of_le (n := 4) (ℓ := 1) (by omega)
  rw [← platinumQSeries_def, ← platinumShift_def, QAnalogue.polyQInt_one, Polynomial.coe_one,
    platinumQSeries_eq_add_shift_eight] at h; linear_combination h
/-- Gap decomposition `platinumShift 2 = 1 + X + X^6 * platinumShift 8`. -/
theorem platinumShift_two_eq_add_shift_eight :
    platinumShift 2 = 1 + PowerSeries.X + PowerSeries.X ^ 6 * platinumShift 8 := by
  apply eq_of_X_pow_mul_eq_pl (k := 2)
  have h := pow_mul_seriesShift_metallicQSeries_of_le (n := 4) (ℓ := 2) (by omega)
  rw [← platinumQSeries_def, ← platinumShift_def, coe_polyQInt_two_pl,
    platinumQSeries_eq_add_shift_eight] at h; linear_combination h
/-- Gap decomposition `platinumShift 3 = 1 + X^5 * platinumShift 8`. -/
theorem platinumShift_three_eq_add_shift_eight :
    platinumShift 3 = 1 + PowerSeries.X ^ 5 * platinumShift 8 := by
  apply eq_of_X_pow_mul_eq_pl (k := 3)
  have h := pow_mul_seriesShift_metallicQSeries_of_le (n := 4) (ℓ := 3) (by omega)
  rw [← platinumQSeries_def, ← platinumShift_def, coe_polyQInt_three_pl,
    platinumQSeries_eq_add_shift_eight] at h; linear_combination h
/-- Gap decomposition `platinumShift 4 = X^4 * platinumShift 8`. -/
theorem platinumShift_four_eq_mul_shift_eight :
    platinumShift 4 = PowerSeries.X ^ 4 * platinumShift 8 := by
  apply eq_of_X_pow_mul_eq_pl (k := 4)
  have h := pow_mul_seriesShift_metallicQSeries_of_le (n := 4) (ℓ := 4) le_rfl
  rw [← platinumQSeries_def, ← platinumShift_def, coe_polyQInt_four_pl,
    platinumQSeries_eq_add_shift_eight] at h; linear_combination h
/-- Gap decomposition `platinumShift 5 = X^3 * platinumShift 8`. -/
theorem platinumShift_five_eq_mul_shift_eight :
    platinumShift 5 = PowerSeries.X ^ 3 * platinumShift 8 := by
  apply eq_of_X_pow_mul_eq_pl (k := 5)
  have h := pow_mul_seriesShift_metallicQSeries_of_le_two_mul (n := 4) (ℓ := 5)
    (by omega) (by omega) (by omega)
  rw [← platinumQSeries_def, ← platinumShift_def, coe_polyQInt_four_pl,
    platinumQSeries_eq_add_shift_eight] at h; linear_combination h
/-- Identification `qRealShift (metallicNumber 4) = platinumShift 5`. -/
theorem qRealShift_metallicNumber_four : qRealShift (metallicNumber 4) = platinumShift 5 := by
  rw [platinumShift_def, platinumQSeries_def]
  exact qRealShift_metallicNumber_eq_seriesShift (n := 4) (by omega)

/-- Quadratic functional equation satisfied by `platinumShift 8`:
$X^9 (P^{(8)})^2 + (1 + X^2 + X^3 + 2 X^4 - X^5) P^{(8)} - 1 = 0$. -/
theorem platinumShift_eight_quadratic :
    PowerSeries.X ^ 9 * platinumShift 8 ^ 2 +
      (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 4 -
        PowerSeries.X ^ 5) * platinumShift 8 - 1 = 0 := by
  apply eq_of_X_pow_mul_eq_pl (k := 8); rw [mul_zero]
  have hq := platinumQSeries_quadratic
  rw [platinumQSeries_eq_add_shift_eight] at hq; linear_combination hq

/-! ### Admissible $20$-Periodic H-Fraction of $P(q) = [\sqrt{5} + 2]_q$ -/

/-- Scalar numerator sequence $v_i \in \{-1, 1\}$ for the $20$-periodic H-fraction of
`platinumQSeries`. -/
def platinumV (i : ℕ) : ℤ :=
  if i = 0 then 1 else if i % 20 = 10 ∨ i % 20 = 13 then 1 else -1
/-- Definitional unfolding of `platinumV`. -/
theorem platinumV_def (i : ℕ) :
    platinumV i = if i = 0 then 1 else if i % 20 = 10 ∨ i % 20 = 13 then 1 else -1 := by rfl
@[simp, grind =] theorem platinumV_zero : platinumV 0 = 1 := by rfl
/-- Starting from index `1`, `platinumV` is `20`-periodic. -/
@[simp, grind =] theorem platinumV_succ_add_twenty (i : ℕ) :
    platinumV (i + 1 + 20) = platinumV (i + 1) := by simp [platinumV_def, Nat.add_mod_right]

/-- Exponent sequence $k_i$ (`20`-periodic) for the H-fraction of `platinumQSeries`. -/
def platinumK (i : ℕ) : ℕ := match i % 20 with
  | 1 | 8 | 14 => 2
  | 4 | 5 | 17 | 18 => 1
  | 10 | 12 => 3
  | 11 => 4
  | _ => 0
/-- Definitional unfolding of `platinumK`. -/
theorem platinumK_def (i : ℕ) : platinumK i = match i % 20 with
  | 1 | 8 | 14 => 2
  | 4 | 5 | 17 | 18 => 1
  | 10 | 12 => 3
  | 11 => 4
  | _ => 0 := by rfl
@[simp, grind =] theorem platinumK_zero : platinumK 0 = 0 := by rfl
/-- `platinumK` is `20`-periodic for all `i : ℕ`. -/
@[simp, grind =] theorem platinumK_add_twenty (i : ℕ) : platinumK (i + 20) = platinumK i := by
  simp [platinumK_def, Nat.add_mod_right]

/-- Companion polynomial sequence $U_i(X) \in \mathbb{Z}[X]$ for the H-fraction of
`platinumQSeries`. -/
noncomputable def platinumU (i : ℕ) : ℤ[X] :=
  if i = 0 then -1
  else match i % 20 with
    | 1 => 1 + Polynomial.X + Polynomial.X ^ 2
    | 3 | 6 | 16 | 19 => -1
    | 4 | 18 => 1 + Polynomial.X
    | 5 | 17 => Polynomial.X
    | 7 | 15 => 1
    | 8 | 14 => Polynomial.X + Polynomial.X ^ 2
    | 10 | 12 => Polynomial.X + Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3
    | 11 => Polynomial.X + Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 - Polynomial.X ^ 4
    | _ => 0
/-- Definitional unfolding of `platinumU`. -/
theorem platinumU_def (i : ℕ) : platinumU i = if i = 0 then -1 else match i % 20 with
    | 1 => 1 + Polynomial.X + Polynomial.X ^ 2
    | 3 | 6 | 16 | 19 => -1
    | 4 | 18 => 1 + Polynomial.X
    | 5 | 17 => Polynomial.X
    | 7 | 15 => 1
    | 8 | 14 => Polynomial.X + Polynomial.X ^ 2
    | 10 | 12 => Polynomial.X + Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3
    | 11 => Polynomial.X + Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 - Polynomial.X ^ 4
    | _ => 0 := by rfl
@[simp, grind =] theorem platinumU_zero : platinumU 0 = -1 := by rfl
/-- Starting from index `1`, `platinumU` is `20`-periodic. -/
@[simp, grind =] theorem platinumU_succ_add_twenty (i : ℕ) :
    platinumU (i + 1 + 20) = platinumU (i + 1) := by simp [platinumU_def, Nat.add_mod_right]

/-- H-fraction admissibility (`deg U_i ≤ k_i`) of `(platinumK, platinumU)`. -/
theorem isHFractionAdmissible_platinumU :
    PowerSeries.IsHFractionAdmissible platinumK platinumU := by
  rw [PowerSeries.isHFractionAdmissible_def]
  intro i d hd; rw [platinumK_def] at hd; rw [platinumU_def]
  have hc2 : ∀ m d : ℕ, ((2 : ℤ[X]) * Polynomial.X ^ m).coeff d = if d = m then 2 else 0 :=
    fun m d ↦ by
      rw [show (2 : ℤ[X]) * Polynomial.X ^ m = Polynomial.C 2 * Polynomial.X ^ m by norm_num,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; split_ifs <;> norm_num
  by_cases hi0 : i = 0
  · subst hi0; simp [Polynomial.coeff_one, show d ≠ 0 by omega]
  · simp only [hi0, ↓reduceIte]
    rcases (by omega : (i % 20 = 0 ∨ i % 20 = 2 ∨ i % 20 = 9 ∨ i % 20 = 13) ∨
        (i % 20 = 1 ∨ i % 20 = 3 ∨ i % 20 = 4 ∨ i % 20 = 5 ∨ i % 20 = 6 ∨ i % 20 = 7 ∨
          i % 20 = 8 ∨ i % 20 = 10 ∨ i % 20 = 11 ∨ i % 20 = 12 ∨ i % 20 = 14 ∨ i % 20 = 15 ∨
          i % 20 = 16 ∨ i % 20 = 17 ∨ i % 20 = 18 ∨ i % 20 = 19)) with h0 | h1
    · rcases h0 with h | h | h | h <;> simp [h]
    · rcases h1 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      · rw [h] at hd ⊢
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
          Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow, hc2] at hd ⊢
        split_ifs <;> omega

private noncomputable def platN (j : ℕ) : ℤ⟦X⟧ :=
  let P8 : ℤ⟦X⟧ := platinumShift 8
  if j = 0 then 1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 8 * P8
  else match j % 20 with
    | 1 | 8 => PowerSeries.X ^ 3 - PowerSeries.X ^ 2 - PowerSeries.X ^ 7 * P8
    | 2 | 15 => PowerSeries.X - 1 - PowerSeries.X ^ 5 * P8
    | 3 => -1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 7 * P8
    | 4 => -PowerSeries.X - PowerSeries.X ^ 7 * P8
    | 5 | 18 => PowerSeries.X ^ 2 - PowerSeries.X - PowerSeries.X ^ 6 * P8
    | 6 => -1 - PowerSeries.X - PowerSeries.X ^ 6 * P8
    | 7 | 16 => -PowerSeries.X ^ 2 - 1 - PowerSeries.X ^ 7 * P8
    | 9 => -1 - PowerSeries.X ^ 5 * P8
    | 10 => PowerSeries.X ^ 3 - PowerSeries.X ^ 7 * P8
    | 11 => -PowerSeries.X ^ 4 * P8
    | 12 => -PowerSeries.X ^ 3 * P8
    | 13 => 1 - PowerSeries.X ^ 4 * P8
    | 14 => -PowerSeries.X ^ 2 - PowerSeries.X ^ 7 * P8
    | 17 => -PowerSeries.X ^ 2 - PowerSeries.X - PowerSeries.X ^ 7 * P8
    | 19 => -1 - PowerSeries.X ^ 6 * P8
    | _ => -PowerSeries.X ^ 2 - PowerSeries.X - 1 - PowerSeries.X ^ 7 * P8
private noncomputable def platR (j : ℕ) : ℤ⟦X⟧ :=
  if j = 0 then 1 else match j % 20 with
    | 2 | 5 | 8 | 16 | 19 => 1 - PowerSeries.X + PowerSeries.X ^ 2
    | 0 | 4 => 1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 4
    | 7 | 17 => 1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4
    | 10 | 14 => 1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4
    | _ => 1
private noncomputable def platH (j : ℕ) : ℤ⟦X⟧ := platN j * Ring.inverse (platR j)

private lemma isUnit_platR (j : ℕ) : IsUnit (platR j) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; unfold platR
  by_cases hj : j = 0
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    rcases (by omega : j % 20 = 0 ∨ j % 20 = 1 ∨ j % 20 = 2 ∨ j % 20 = 3 ∨ j % 20 = 4 ∨
        j % 20 = 5 ∨ j % 20 = 6 ∨ j % 20 = 7 ∨ j % 20 = 8 ∨ j % 20 = 9 ∨ j % 20 = 10 ∨
        j % 20 = 11 ∨ j % 20 = 12 ∨ j % 20 = 13 ∨ j % 20 = 14 ∨ j % 20 = 15 ∨ j % 20 = 16 ∨
        j % 20 = 17 ∨ j % 20 = 18 ∨ j % 20 = 19) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    · rw [h]
      simp [constantCoeff_X_pow_pos_pl (by omega : 1 ≤ 2),
        constantCoeff_X_pow_pos_pl (by omega : 1 ≤ 3),
        constantCoeff_X_pow_pos_pl (by omega : 1 ≤ 4)]
private lemma platH_mul_platR (j : ℕ) : platH j * platR j = platN j := by
  dsimp [platH]; rw [mul_assoc, Ring.inverse_mul_cancel _ (isUnit_platR j), mul_one]
private lemma platH_succ_add_twenty (j : ℕ) : platH (j + 1 + 20) = platH (j + 1) := by
  simp [platH, platN, platR, Nat.add_mod_right]
private lemma platH_zero : platH 0 = platinumQSeries := by
  simp [platH, platN, platR, platinumQSeries_eq_add_shift_eight]
private lemma platH_three : platH 3 = -platinumShift 1 := by
  simp [platH, platN, platR, platinumShift_one_eq_add_shift_eight]; ring
private lemma platH_six : platH 6 = -platinumShift 2 := by
  simp [platH, platN, platR, platinumShift_two_eq_add_shift_eight]; ring
private lemma platH_nine : platH 9 = -platinumShift 3 := by
  simp [platH, platN, platR, platinumShift_three_eq_add_shift_eight]; ring
private lemma platH_eleven : platH 11 = -platinumShift 4 := by
  simp [platH, platN, platR, platinumShift_four_eq_mul_shift_eight]
private lemma platH_twelve : platH 12 = -platinumShift 5 := by
  simp [platH, platN, platR, platinumShift_five_eq_mul_shift_eight]

private lemma mobius_hstep {H₀ H₁ N₀ N₁ R₀ R₁ : ℤ⟦X⟧} {v : ℤ} {k : ℕ} {U : ℤ[X]}
    (hR₀ : IsUnit R₀) (hR₁ : IsUnit R₁) (hH₀ : H₀ * R₀ = N₀) (hH₁ : H₁ * R₁ = N₁)
    (hEq : N₀ * ((1 + PowerSeries.X * (U : ℤ⟦X⟧)) * R₁ - PowerSeries.X ^ (k + 2) * N₁) =
      PowerSeries.C v * PowerSeries.X ^ k * R₀ * R₁) :
    H₀ = PowerSeries.C v * PowerSeries.X ^ k *
      Ring.inverse (1 + PowerSeries.X * (U : ℤ⟦X⟧) - PowerSeries.X ^ (k + 2) * H₁) := by
  set D : ℤ⟦X⟧ := 1 + PowerSeries.X * (U : ℤ⟦X⟧) - PowerSeries.X ^ (k + 2) * H₁
  have hD : IsUnit D := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [D, constantCoeff_X_pow_pos_pl (by omega : 1 ≤ k + 2)]
  have hDR₁ : D * R₁ = (1 + PowerSeries.X * (U : ℤ⟦X⟧)) * R₁ - PowerSeries.X ^ (k + 2) * N₁ := by
    dsimp [D]; rw [← hH₁]; ring
  have hHD : H₀ * D = PowerSeries.C v * PowerSeries.X ^ k :=
    (hR₀.mul hR₁).mul_right_cancel <| by
      calc (H₀ * D) * (R₀ * R₁) = (H₀ * R₀) * (D * R₁) := by ring
        _ = (PowerSeries.C v * PowerSeries.X ^ k) * (R₀ * R₁) := by rw [hH₀, hDR₁, hEq]; ring
  calc H₀ = (H₀ * D) * Ring.inverse D := by rw [mul_assoc, Ring.mul_inverse_cancel D hD, mul_one]
    _ = PowerSeries.C v * PowerSeries.X ^ k * Ring.inverse D := by rw [hHD]

private lemma platH_step_base (j : ℕ) (hj : j ≤ 20) :
    platH j = PowerSeries.C (platinumV j) * PowerSeries.X ^ platinumK j *
      Ring.inverse (1 + PowerSeries.X * (platinumU j : ℤ⟦X⟧) -
        PowerSeries.X ^ (platinumK j + 2) * platH (j + 1)) := by
  refine mobius_hstep (isUnit_platR j) (isUnit_platR (j + 1))
    (platH_mul_platR j) (platH_mul_platR (j + 1)) ?_
  have hq := platinumShift_eight_quadratic
  rcases (by omega : j = 0 ∨ (j = 12) ∨ (j = 11 ∨ j = 13) ∨ (j = 2 ∨ j = 9 ∨ j = 15) ∨
      (j = 5 ∨ j = 6 ∨ j = 18 ∨ j = 19) ∨
      (j = 1 ∨ j = 3 ∨ j = 4 ∨ j = 7 ∨ j = 8 ∨ j = 10 ∨ j = 14 ∨ j = 16 ∨ j = 17 ∨ j = 20)) with
    rfl | rfl | (rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
  norm_num [platN, platR, platinumV_def, platinumK_def, platinumU_def, Polynomial.coe_add,
    Polynomial.coe_sub, Polynomial.coe_neg, Polynomial.coe_one, Polynomial.coe_zero,
    Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, coe_two_poly_pl, map_one, map_neg]
  · linear_combination PowerSeries.X ^ 8 * hq
  · linear_combination PowerSeries.X ^ 3 * hq
  · linear_combination PowerSeries.X ^ 4 * hq
  · linear_combination -PowerSeries.X ^ 4 * hq
  iterate 3 · linear_combination -PowerSeries.X ^ 5 * hq
  iterate 4 · linear_combination -PowerSeries.X ^ 6 * hq
  all_goals linear_combination -PowerSeries.X ^ 7 * hq

private lemma platH_step (j : ℕ) :
    platH j = PowerSeries.C (platinumV j) * PowerSeries.X ^ platinumK j *
      Ring.inverse (1 + PowerSeries.X * (platinumU j : ℤ⟦X⟧) -
        PowerSeries.X ^ (platinumK j + 2) * platH (j + 1)) := by
  rcases j with _ | m
  · exact platH_step_base 0 (by omega)
  · rw [show m + 1 = m % 20 + 1 + 20 * (m / 20) by omega]
    have h0 := platH_step_base (m % 20 + 1) (by omega)
    induction (m / 20) with
    | zero => simpa using h0
    | succ q ih =>
      rw [show m % 20 + 1 + 20 * (q + 1) = (m % 20 + 20 * q) + 1 + 20 by omega,
        show (m % 20 + 20 * q) + 1 + 20 + 1 = (m % 20 + 1 + 20 * q) + 1 + 20 by omega,
        platH_succ_add_twenty, platH_succ_add_twenty, platinumV_succ_add_twenty,
        platinumK_add_twenty, platinumU_succ_add_twenty]
      simpa [show (m % 20 + 20 * q) + 1 = m % 20 + 1 + 20 * q by omega] using ih

/-- Admissible `20`-periodic H-fraction representation of `platinumQSeries` (`[√5 + 2]_q`). -/
theorem platinumQSeries_eq_hFraction :
    platinumQSeries = PowerSeries.hFraction platinumV platinumK platinumU := by
  have h1 : platH 1 = PowerSeries.hFraction
      (fun i ↦ platinumV (i + 1)) (fun i ↦ platinumK (i + 1)) (fun i ↦ platinumU (i + 1)) :=
    PowerSeries.eq_hFraction_of_periodic (H := fun i ↦ platH (i + 1)) (p := 20) (by omega)
      platinumV_succ_add_twenty (fun i ↦ platinumK_add_twenty (i + 1))
      platinumU_succ_add_twenty (fun j _ ↦ platH_step (j + 1)) (platH_succ_add_twenty 0)
  rw [← platH_zero, PowerSeries.hFraction_step, ← h1]; exact platH_step 0

/-! ### Shifted Hankel Contiguity Relations and $40$-Periodicity -/

private lemma hankelDet_platH_eq_zero {j n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ platinumK j) :
    PowerSeries.hankelDet (platH j) n 0 = 0 := by
  rw [platH_step j, mul_assoc, PowerSeries.hankelDet_C_mul,
    PowerSeries.hankelDet_X_pow_mul_inv_one_add_X_mul_eq_zero hn1 hnk, mul_zero]

private lemma hankelDet_platH_shift (j m : ℕ) :
    PowerSeries.hankelDet (platH j) (m + platinumK j + 1) 0 =
      platinumV j ^ (m + platinumK j + 1) * (-1 : ℤ) ^ (platinumK j * (platinumK j + 1) / 2) *
        PowerSeries.hankelDet (platH (j + 1)) m 0 := by
  rw [platH_step j, mul_assoc, PowerSeries.hankelDet_C_mul,
    PowerSeries.hankelDet_X_pow_mul_inv_one_add_X_mul (isHFractionAdmissible_platinumU j),
    ← mul_assoc]

private lemma neg_shift_hankelDet {ℓ : ℕ} {H : ℤ⟦X⟧} (hH : H = -platinumShift ℓ) (n : ℕ) :
    PowerSeries.hankelDet platinumQSeries n ℓ = (-1 : ℤ) ^ n * PowerSeries.hankelDet H n 0 := by
  rw [hH, PowerSeries.hankelDet_neg, hankelDet_platinumShift, zero_add, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Unified row-shift contiguity identity for `platinumQSeries` (`ℓ < 5`):
$\Delta_{n + 5}^{(\ell)}(P) = (-1)^n \Delta_n^{(\ell + 1)}(P)$ for all `n : ℕ`. -/
theorem hankelDet_platinumQSeries_add_five {ℓ : ℕ} (hℓ : ℓ < 5) (n : ℕ) :
    PowerSeries.hankelDet platinumQSeries (n + 5) ℓ =
      (-1 : ℤ) ^ n * PowerSeries.hankelDet platinumQSeries n (ℓ + 1) := by
  rcases (by omega : ℓ = 4 ∨ ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3) with rfl | h03
  · have h := hankelDet_metallicQSeries_add_succ_shift (k := 4) (by omega) n
    rwa [← platinumQSeries_def, show 4 * (4 + 1) / 2 = 10 from rfl, pow_add,
      show (-1 : ℤ) ^ 10 = 1 by norm_num, mul_one] at h
  · rcases h03 with rfl | rfl | rfl | rfl
    · rw [show 0 + 1 = 1 from rfl, neg_shift_hankelDet platH_three n, ← platH_zero,
        show n + 5 = (n + 4) + platinumK 0 + 1 by rfl, hankelDet_platH_shift 0,
        show n + 4 = (n + 1) + platinumK 1 + 1 by rfl, hankelDet_platH_shift 1,
        show n + 1 = n + platinumK 2 + 1 by rfl, hankelDet_platH_shift 2]
      rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
        norm_num [platinumV_def, platinumK_def] <;>
        simp only [show r + r = 2 * r by omega, pow_add, pow_mul, neg_one_sq, one_pow] <;> ring
    · rw [neg_shift_hankelDet platH_three (n + 5), neg_shift_hankelDet platH_six n,
        show n + 5 = (n + 4) + platinumK 3 + 1 by rfl, hankelDet_platH_shift 3,
        show n + 4 = (n + 2) + platinumK 4 + 1 by rfl, hankelDet_platH_shift 4,
        show n + 2 = n + platinumK 5 + 1 by rfl, hankelDet_platH_shift 5]
      rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
        norm_num [platinumV_def, platinumK_def] <;>
        simp only [show r + r = 2 * r by omega, pow_add, pow_mul, neg_one_sq, one_pow] <;> ring
    · rw [neg_shift_hankelDet platH_six (n + 5), neg_shift_hankelDet platH_nine n,
        show n + 5 = (n + 4) + platinumK 6 + 1 by rfl, hankelDet_platH_shift 6,
        show n + 4 = (n + 3) + platinumK 7 + 1 by rfl, hankelDet_platH_shift 7,
        show n + 3 = n + platinumK 8 + 1 by rfl, hankelDet_platH_shift 8]
      rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
        norm_num [platinumV_def, platinumK_def] <;>
        simp only [show r + r = 2 * r by omega, pow_add, pow_mul, neg_one_sq, one_pow] <;> ring
    · rw [neg_shift_hankelDet platH_nine (n + 5), neg_shift_hankelDet platH_eleven n,
        show n + 5 = (n + 4) + platinumK 9 + 1 by rfl, hankelDet_platH_shift 9,
        show n + 4 = n + platinumK 10 + 1 by rfl, hankelDet_platH_shift 10]
      rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
        norm_num [platinumV_def, platinumK_def] <;>
        simp only [show r + r = 2 * r by omega, pow_add, pow_mul, neg_one_sq, one_pow] <;> ring

/-- Subtracted-index row-shift contiguity identity for `platinumQSeries` (`ℓ < 5`, `5 ≤ n`):
$\Delta_n^{(\ell)}(P) = (-1)^{n - 1} \Delta_{n - 5}^{(\ell + 1)}(P)$. -/
theorem hankelDet_platinumQSeries_eq_shift_succ {ℓ n : ℕ} (hℓ : ℓ < 5) (hn : 5 ≤ n) :
    PowerSeries.hankelDet platinumQSeries n ℓ =
      (-1 : ℤ) ^ (n - 1) * PowerSeries.hankelDet platinumQSeries (n - 5) (ℓ + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [Nat.add_sub_cancel, show m + 5 - 1 = m + 4 by omega, pow_add,
    show (-1 : ℤ) ^ 4 = 1 by norm_num, mul_one]; exact hankelDet_platinumQSeries_add_five hℓ m

/-- Metallic contiguity relation at `k = 4` (`1 ≤ ℓ ≤ 5`):
$\Delta_n^{(\ell)}(P) = (-1)^{n + 4(4 + 2\ell + 1)/2} \Delta_{n + 5}^{(\ell - 1)}(P)$. -/
theorem hankelDet_platinumQSeries_contiguity {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ 5) (n : ℕ) :
    PowerSeries.hankelDet platinumQSeries n ℓ =
      (-1 : ℤ) ^ (n + 4 * (4 + 2 * ℓ + 1) / 2) *
        PowerSeries.hankelDet platinumQSeries (n + 5) (ℓ - 1) := by
  have h5 := hankelDet_platinumQSeries_add_five (ℓ := ℓ - 1) (by omega) n
  rw [Nat.sub_add_cancel hℓ1] at h5
  have hev : Even (4 * (4 + 2 * ℓ + 1) / 2) := by
    rcases (by omega : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4 ∨ ℓ = 5) with rfl | rfl | rfl | rfl | rfl <;>
      decide
  obtain ⟨q, hq⟩ := hev
  rw [h5, ← mul_assoc, ← pow_add, hq,
    show n + (q + q) + n = 2 * (n + q) by omega, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Half-period cross-shift identity $\Delta_{n + 20}^{(1)}(P) = \Delta_n^{(5)}(P)$. -/
theorem hankelDet_platinumQSeries_add_twenty_one (n : ℕ) :
    PowerSeries.hankelDet platinumQSeries (n + 20) 1 =
      PowerSeries.hankelDet platinumQSeries n 5 := by
  rw [show n + 20 = (n + 15) + 5 by omega, hankelDet_platinumQSeries_add_five (by omega),
    show n + 15 = (n + 10) + 5 by omega, hankelDet_platinumQSeries_add_five (by omega),
    show n + 10 = (n + 5) + 5 by omega, hankelDet_platinumQSeries_add_five (by omega),
    hankelDet_platinumQSeries_add_five (by omega)]
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
    simp only [show r + r = 2 * r by omega, pow_add, pow_mul, neg_one_sq, one_pow] <;> ring

/-- Half-period cross-shift identity $\Delta_{n + 20}^{(5)}(P) = \Delta_n^{(1)}(P)$. -/
theorem hankelDet_platinumQSeries_add_twenty_five (n : ℕ) :
    PowerSeries.hankelDet platinumQSeries (n + 20) 5 =
      PowerSeries.hankelDet platinumQSeries n 1 := by
  have h23 : platH 23 = -platinumShift 1 := by
    simpa using (platH_succ_add_twenty 2).trans platH_three
  rw [neg_shift_hankelDet platH_twelve (n + 20), neg_shift_hankelDet h23 n,
    show n + 20 = (n + 16) + platinumK 12 + 1 by rfl, hankelDet_platH_shift 12,
    show n + 16 = (n + 15) + platinumK 13 + 1 by rfl, hankelDet_platH_shift 13,
    show n + 15 = (n + 12) + platinumK 14 + 1 by rfl, hankelDet_platH_shift 14,
    show n + 12 = (n + 11) + platinumK 15 + 1 by rfl, hankelDet_platH_shift 15,
    show n + 11 = (n + 10) + platinumK 16 + 1 by rfl, hankelDet_platH_shift 16,
    show n + 10 = (n + 8) + platinumK 17 + 1 by rfl, hankelDet_platH_shift 17,
    show n + 8 = (n + 6) + platinumK 18 + 1 by rfl, hankelDet_platH_shift 18,
    show n + 6 = (n + 5) + platinumK 19 + 1 by rfl, hankelDet_platH_shift 19,
    show n + 5 = (n + 4) + platinumK 20 + 1 by rfl, hankelDet_platH_shift 20,
    show n + 4 = (n + 1) + platinumK 21 + 1 by rfl, hankelDet_platH_shift 21,
    show n + 1 = n + platinumK 22 + 1 by rfl, hankelDet_platH_shift 22]
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
    norm_num [platinumV_def, platinumK_def] <;>
    simp only [show r + r = 2 * r by omega, pow_add, pow_mul, neg_one_sq, one_pow] <;> ring

private def platHEvalAux : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 1
  | _ + 1, _, 0 => 1
  | fuel + 1, j, n + 1 =>
    if n + 1 ≤ platinumK j then 0
    else (if (n + 1) % 2 = 0 then 1 else platinumV j) *
      (if (platinumK j * (platinumK j + 1) / 2) % 2 = 0 then 1 else -1) *
      platHEvalAux fuel (j + 1) (n - platinumK j)

private lemma unit_pow_mod_two {u : ℤ} (hu : u = 1 ∨ u = -1) (m : ℕ) :
    u ^ m = if m % 2 = 0 then 1 else u := by
  rcases hu with rfl | rfl
  · simp
  · rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · simp [← two_mul, pow_mul]
    · simp [show (2 * r + 1) % 2 = 1 by omega, pow_add, pow_mul]

private lemma platinumV_eq_one_or_neg_one (j : ℕ) : platinumV j = 1 ∨ platinumV j = -1 := by
  rw [platinumV_def]; split_ifs <;> simp

private lemma hankelDet_platH_eq_platHEvalAux :
    ∀ (fuel n : ℕ), n ≤ fuel → ∀ j : ℕ,
      PowerSeries.hankelDet (platH j) n 0 = platHEvalAux fuel j n
  | 0, 0, _, _ => by simp [platHEvalAux]
  | 0, _ + 1, hn, _ => by omega
  | _ + 1, 0, _, _ => by simp [platHEvalAux]
  | fuel + 1, m + 1, hm, j => by
    unfold platHEvalAux
    by_cases hle : m + 1 ≤ platinumK j
    · simp only [hle, ↓reduceIte, hankelDet_platH_eq_zero (by omega) hle]
    · simp only [hle, ↓reduceIte]
      have hsh := hankelDet_platH_shift j (m - platinumK j)
      rw [show m - platinumK j + platinumK j + 1 = m + 1 by omega] at hsh
      rw [hsh, unit_pow_mod_two (platinumV_eq_one_or_neg_one j), unit_pow_mod_two (Or.inr rfl),
        hankelDet_platH_eq_platHEvalAux fuel (m - platinumK j) (by omega) (j + 1)]

/-- `40`-periodicity $\Delta_{n + 40}^{(\ell)}(P) = \Delta_n^{(\ell)}(P)$ for `ℓ < 6` and all
`n : ℕ`. -/
theorem hankelDet_platinumQSeries_add_forty {ℓ : ℕ} (hℓ : ℓ < 6) (n : ℕ) :
    PowerSeries.hankelDet platinumQSeries (n + 40) ℓ =
      PowerSeries.hankelDet platinumQSeries n ℓ := by
  have hup : ∀ (r : ℕ), 1 ≤ r → r ≤ 5 →
      (∀ m, PowerSeries.hankelDet platinumQSeries (m + 40) (r - 1) =
        PowerSeries.hankelDet platinumQSeries m (r - 1)) →
      ∀ m, PowerSeries.hankelDet platinumQSeries (m + 40) r =
        PowerSeries.hankelDet platinumQSeries m r := fun r hr1 hr2 hprev m ↦ by
    rw [hankelDet_platinumQSeries_contiguity hr1 hr2 (m + 40),
      hankelDet_platinumQSeries_contiguity hr1 hr2 m, show m + 40 + 5 = (m + 5) + 40 by omega,
      hprev (m + 5), show m + 40 + 4 * (4 + 2 * r + 1) / 2 =
        (m + 4 * (4 + 2 * r + 1) / 2) + 40 by omega,
      pow_add, show (-1 : ℤ) ^ 40 = 1 by norm_num, mul_one]
  have h1 : ∀ m, PowerSeries.hankelDet platinumQSeries (m + 40) 1 =
      PowerSeries.hankelDet platinumQSeries m 1 := fun m ↦ by
    rw [show m + 40 = (m + 20) + 20 by omega, hankelDet_platinumQSeries_add_twenty_one,
      hankelDet_platinumQSeries_add_twenty_five]
  have h2 := hup 2 (by omega) (by omega) h1
  have h3 := hup 3 (by omega) (by omega) h2
  have h4 := hup 4 (by omega) (by omega) h3
  rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4 ∨ ℓ = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases hn5 : 5 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have hl := hankelDet_platinumQSeries_add_five (ℓ := 0) (by omega) (m + 40)
      have hr := hankelDet_platinumQSeries_add_five (ℓ := 0) (by omega) m
      rw [show m + 5 + 40 = (m + 40) + 5 by omega, hl, hr, show 0 + 1 = 1 from rfl, h1 m,
        pow_add, show (-1 : ℤ) ^ 40 = 1 by norm_num, mul_one]
    · rw [← platH_zero, hankelDet_platH_eq_platHEvalAux 45 (n + 40) (by omega),
        hankelDet_platH_eq_platHEvalAux 5 n (by omega)]
      exact (by decide : ∀ r : Fin 5, platHEvalAux 45 0 (r + 40) = platHEvalAux 5 0 r)
        ⟨n, by omega⟩
  · exact h1 n
  · exact h2 n
  · exact h3 n
  · exact h4 n
  · exact hup 5 (by omega) (by omega) h4 n

/-! ### Explicit Period-$40$ Evaluations and $\{-1, 0, 1\}$-Valuedness -/

private lemma mod_forty_period {d : ℕ → ℤ} (hper : ∀ m, d (m + 40) = d m) (q r : ℕ) :
    d (r + 40 * q) = d r := by
  induction q with
  | zero => simp
  | succ q ih => rw [show r + 40 * (q + 1) = (r + 40 * q) + 40 by omega, hper, ih]

private lemma eval_periodic_forty_zero (v : Fin 40 → ℤ)
    (hv : ∀ r : Fin 40, platHEvalAux 40 0 r = v r) (n : ℕ) :
    PowerSeries.hankelDet platinumQSeries n 0 = v ⟨n % 40, Nat.mod_lt n (by omega)⟩ := by
  have hmod := mod_forty_period (d := fun m ↦ PowerSeries.hankelDet platinumQSeries m 0)
    (hankelDet_platinumQSeries_add_forty (by omega)) (n / 40) (n % 40)
  rw [Nat.mod_add_div] at hmod
  rw [hmod, ← platH_zero, hankelDet_platH_eq_platHEvalAux 40 (n % 40) (by omega)]
  exact hv ⟨n % 40, Nat.mod_lt n (by omega)⟩

private lemma eval_periodic_forty_shift {ℓ j : ℕ} (hℓ : ℓ < 6)
    (hH : platH j = -platinumShift ℓ) (v : Fin 40 → ℤ)
    (hv : ∀ r : Fin 40, (if r.1 % 2 = 0 then 1 else -1) * platHEvalAux 40 j r = v r) (n : ℕ) :
    PowerSeries.hankelDet platinumQSeries n ℓ = v ⟨n % 40, Nat.mod_lt n (by omega)⟩ := by
  have hmod := mod_forty_period (d := fun m ↦ PowerSeries.hankelDet platinumQSeries m ℓ)
    (hankelDet_platinumQSeries_add_forty hℓ) (n / 40) (n % 40)
  rw [Nat.mod_add_div] at hmod
  rw [hmod, neg_shift_hankelDet hH, unit_pow_mod_two (Or.inr rfl),
    hankelDet_platH_eq_platHEvalAux 40 (n % 40) (by omega)]
  exact hv ⟨n % 40, Nat.mod_lt n (by omega)⟩

/-- Period-`40` evaluation of $\Delta_n(P) = \Delta_n^{(0)}(P)$. -/
theorem hankelDet_platinumQSeries_zero (n : ℕ) : PowerSeries.hankelDet platinumQSeries n 0 =
    (![1, 1, 0, 0, 1, 1, -1, 0, 1, 0, -1, -1, 1, 0, 0, -1, 1, 0, 0, 0,
      1, 0, 0, 0, 0, 1, 0, 0, 0, 1, -1, 0, 0, 1, -1, -1, 0, 1, 0, -1] : Fin 40 → ℤ)
      ⟨n % 40, Nat.mod_lt n (by omega)⟩ := eval_periodic_forty_zero _ (by decide) n
/-- Period-`40` evaluation of $\Delta_n^{(1)}(P)$. -/
theorem hankelDet_platinumQSeries_one (n : ℕ) : PowerSeries.hankelDet platinumQSeries n 1 =
    (![1, 1, 0, -1, 0, 1, -1, -1, 0, 0, -1, -1, 0, 0, 0, -1, 0, 0, 0, 0,
      1, 0, 0, 0, 1, 1, 0, 0, 1, 1, -1, 0, 1, 0, -1, -1, 1, 0, 0, -1] : Fin 40 → ℤ)
      ⟨n % 40, Nat.mod_lt n (by omega)⟩ :=
  eval_periodic_forty_shift (by omega) platH_three _ (by decide) n
/-- Period-`40` evaluation of $\Delta_n^{(2)}(P)$. -/
theorem hankelDet_platinumQSeries_two (n : ℕ) : PowerSeries.hankelDet platinumQSeries n 2 =
    (![1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, -1,
      1, 0, 0, -1, 1, 1, 0, -1, 0, 1, -1, -1, 0, 0, -1, -1, 1, 0, -1, 0] : Fin 40 → ℤ)
      ⟨n % 40, Nat.mod_lt n (by omega)⟩ :=
  eval_periodic_forty_shift (by omega) platH_six _ (by decide) n
/-- Period-`40` evaluation of $\Delta_n^{(3)}(P)$. -/
theorem hankelDet_platinumQSeries_three (n : ℕ) : PowerSeries.hankelDet platinumQSeries n 3 =
    (![1, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, -1, -1, 0, 0, -1, -1,
      1, 0, -1, 0, 1, 1, -1, 0, 0, 1, -1, -1, 0, 1, 0, -1, 1, 1, 0, 0] : Fin 40 → ℤ)
      ⟨n % 40, Nat.mod_lt n (by omega)⟩ :=
  eval_periodic_forty_shift (by omega) platH_nine _ (by decide) n
/-- Period-`40` evaluation of $\Delta_n^{(4)}(P)$. -/
theorem hankelDet_platinumQSeries_four (n : ℕ) : PowerSeries.hankelDet platinumQSeries n 4 =
    (![1, 0, 0, 0, 0, 1, 0, 0, 0, 1, -1, 0, 0, 1, -1, -1, 0, 1, 0, -1,
      1, 1, 0, 0, 1, 1, -1, 0, 1, 0, -1, -1, 1, 0, 0, -1, 1, 0, 0, 0] : Fin 40 → ℤ)
      ⟨n % 40, Nat.mod_lt n (by omega)⟩ :=
  eval_periodic_forty_shift (by omega) platH_eleven _ (by decide) n
/-- Period-`40` evaluation of $\Delta_n^{(5)}(P)$. -/
theorem hankelDet_platinumQSeries_five (n : ℕ) : PowerSeries.hankelDet platinumQSeries n 5 =
    (![1, 0, 0, 0, 1, 1, 0, 0, 1, 1, -1, 0, 1, 0, -1, -1, 1, 0, 0, -1,
      1, 1, 0, -1, 0, 1, -1, -1, 0, 0, -1, -1, 0, 0, 0, -1, 0, 0, 0, 0] : Fin 40 → ℤ)
      ⟨n % 40, Nat.mod_lt n (by omega)⟩ :=
  eval_periodic_forty_shift (by omega) platH_twelve _ (by decide) n

private lemma vec_mem_three_forty {v : Fin 40 → ℤ}
    (h : ∀ i : Fin 40, v i ∈ ({-1, 0, 1} : Set ℤ)) (n : ℕ) :
    v ⟨n % 40, Nat.mod_lt n (by omega)⟩ ∈ ({-1, 0, 1} : Set ℤ) :=
  h ⟨n % 40, Nat.mod_lt n (by omega)⟩

/-- Every shifted Hankel determinant $\Delta_n^{(\ell)}(P)$ with `ℓ < 6` lies in `{-1, 0, 1}`. -/
theorem hankelDet_platinumQSeries_mem {ℓ : ℕ} (hℓ : ℓ < 6) (n : ℕ) :
    PowerSeries.hankelDet platinumQSeries n ℓ ∈ ({-1, 0, 1} : Set ℤ) := by
  rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4 ∨ ℓ = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hankelDet_platinumQSeries_zero]; exact vec_mem_three_forty (by decide) n
  · rw [hankelDet_platinumQSeries_one]; exact vec_mem_three_forty (by decide) n
  · rw [hankelDet_platinumQSeries_two]; exact vec_mem_three_forty (by decide) n
  · rw [hankelDet_platinumQSeries_three]; exact vec_mem_three_forty (by decide) n
  · rw [hankelDet_platinumQSeries_four]; exact vec_mem_three_forty (by decide) n
  · rw [hankelDet_platinumQSeries_five]; exact vec_mem_three_forty (by decide) n

/-! ### Order-$10$ Gale-Robinson Recurrence and Non-Uniqueness Counterexamples -/

private lemma vec_somos10 {v : Fin 40 → ℤ}
    (h : ∀ r : Fin 40, v ⟨(r + 10) % 40, Nat.mod_lt _ (by omega)⟩ * v r =
      v ⟨(r + 9) % 40, Nat.mod_lt _ (by omega)⟩ * v ⟨(r + 1) % 40, Nat.mod_lt _ (by omega)⟩ -
        v ⟨(r + 5) % 40, Nat.mod_lt _ (by omega)⟩ ^ 2) (n : ℕ) :
    v ⟨(n + 10) % 40, Nat.mod_lt _ (by omega)⟩ * v ⟨n % 40, Nat.mod_lt _ (by omega)⟩ =
      v ⟨(n + 9) % 40, Nat.mod_lt _ (by omega)⟩ * v ⟨(n + 1) % 40, Nat.mod_lt _ (by omega)⟩ -
        v ⟨(n + 5) % 40, Nat.mod_lt _ (by omega)⟩ ^ 2 := by
  simpa only [Nat.add_mod n _ 40] using h ⟨n % 40, Nat.mod_lt n (by omega)⟩

/-- All six shifted Hankel determinant sequences $\Delta_n^{(\ell)}(P)$ (`ℓ < 6`) satisfy the
order-`10` three-term Gale-Robinson (`Somos-10`) recurrence
$\Delta_{n + 10}^{(\ell)} \Delta_n^{(\ell)} = \Delta_{n + 9}^{(\ell)} \Delta_{n + 1}^{(\ell)} -
(\Delta_{n + 5}^{(\ell)})^2$ for all `n : ℕ`. -/
theorem hankelDet_platinumQSeries_galeRobinson {ℓ : ℕ} (hℓ : ℓ < 6) (n : ℕ) :
    PowerSeries.hankelDet platinumQSeries (n + 10) ℓ * PowerSeries.hankelDet platinumQSeries n ℓ =
      PowerSeries.hankelDet platinumQSeries (n + 9) ℓ *
        PowerSeries.hankelDet platinumQSeries (n + 1) ℓ -
        PowerSeries.hankelDet platinumQSeries (n + 5) ℓ ^ 2 := by
  rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4 ∨ ℓ = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [hankelDet_platinumQSeries_zero]; exact vec_somos10 (by decide) n
  · simp only [hankelDet_platinumQSeries_one]; exact vec_somos10 (by decide) n
  · simp only [hankelDet_platinumQSeries_two]; exact vec_somos10 (by decide) n
  · simp only [hankelDet_platinumQSeries_three]; exact vec_somos10 (by decide) n
  · simp only [hankelDet_platinumQSeries_four]; exact vec_somos10 (by decide) n
  · simp only [hankelDet_platinumQSeries_five]; exact vec_somos10 (by decide) n

private lemma mk_somos10_counterexample {d : ℕ → ℤ} {v : Fin 40 → ℤ}
    (hd : ∀ n, d n = v ⟨n % 40, Nat.mod_lt n (by omega)⟩) (w : Fin 40 → ℤ)
    (hmem : ∀ i : Fin 40, w i ∈ ({-1, 0, 1} : Set ℤ))
    (hsomos : ∀ r : Fin 40, w ⟨(r + 10) % 40, Nat.mod_lt _ (by omega)⟩ * w r =
      w ⟨(r + 9) % 40, Nat.mod_lt _ (by omega)⟩ * w ⟨(r + 1) % 40, Nat.mod_lt _ (by omega)⟩ -
        w ⟨(r + 5) % 40, Nat.mod_lt _ (by omega)⟩ ^ 2)
    (hinit : ∀ r : Fin 10, w ⟨r.1, by omega⟩ = v ⟨r.1, by omega⟩) (hne : ∃ r : Fin 40, w r ≠ v r) :
    ∃ a : ℕ → ℤ, (∀ n, a (n + 40) = a n) ∧ (∀ n, a n ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ n, a (n + 10) * a n = a (n + 9) * a (n + 1) - a (n + 5) ^ 2) ∧
      (∀ m < 10, a m = d m) ∧ ∃ m < 40, a m ≠ d m := by
  refine ⟨fun n ↦ w ⟨n % 40, Nat.mod_lt n (by omega)⟩, fun n ↦ by simp [Nat.add_mod_right],
    fun n ↦ vec_mem_three_forty hmem n, fun n ↦ vec_somos10 hsomos n, fun m hm ↦ ?_, ?_⟩
  · simp only [hd m, show m % 40 = m by omega]; exact hinit ⟨m, hm⟩
  · obtain ⟨r, hr⟩ := hne
    refine ⟨r.1, r.2, ?_⟩; simp only [hd r.1, show r.1 % 40 = r.1 by omega]; exact hr

/-- For every `ℓ < 6`, `40`-periodicity and the `Somos-10` recurrence (even restricted to
`{-1, 0, 1}`-valued sequences) do not uniquely determine $\Delta_n^{(\ell)}(P)$ from its first
`10` values `m < 10`. -/
theorem somos10_platinum_nonunique_counterexample {ℓ : ℕ} (hℓ : ℓ < 6) :
    ∃ a : ℕ → ℤ, (∀ n, a (n + 40) = a n) ∧ (∀ n, a n ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ n, a (n + 10) * a n = a (n + 9) * a (n + 1) - a (n + 5) ^ 2) ∧
      (∀ m < 10, a m = PowerSeries.hankelDet platinumQSeries m ℓ) ∧
      ∃ m < 40, a m ≠ PowerSeries.hankelDet platinumQSeries m ℓ := by
  rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4 ∨ ℓ = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact mk_somos10_counterexample hankelDet_platinumQSeries_zero
      ![1, 1, 0, 0, 1, 1, -1, 0, 1, 0, -1, -1, 1, -1, -1, 0, 1, -1, -1, 1,
        1, 0, -1, 0, 1, 1, -1, 0, 0, -1, -1, -1, 0, 0, -1, 0, 1, 0, 0, 1]
      (by decide) (by decide) (by decide) ⟨⟨13, by omega⟩, by decide⟩
  · exact mk_somos10_counterexample hankelDet_platinumQSeries_one
      ![1, 1, 0, -1, 0, 1, -1, -1, 0, 0, -1, -1, -1, 0, 0, -1, 0, 1, 0, -1,
        0, 0, 1, -1, -1, 0, 0, -1, 0, 1, 0, -1, 0, 0, 1, -1, 1, 0, 0, -1]
      (by decide) (by decide) (by decide) ⟨⟨12, by omega⟩, by decide⟩
  · exact mk_somos10_counterexample hankelDet_platinumQSeries_two
      ![1, 1, -1, 0, 0, 1, -1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, -1, -1,
        0, 0, -1, 0, 1, 0, -1, 0, 0, 1, -1, -1, 0, 0, -1, -1, 1, 0, -1, 0]
      (by decide) (by decide) (by decide) ⟨⟨14, by omega⟩, by decide⟩
  · exact mk_somos10_counterexample hankelDet_platinumQSeries_three
      ![1, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, -1, -1, 0, 0, -1, -1,
        1, 0, -1, 0, 1, 1, -1, 0, 0, 1, -1, 0, 0, 1, 0, -1, 0, 1, 0, 0]
      (by decide) (by decide) (by decide) ⟨⟨31, by omega⟩, by decide⟩
  · exact mk_somos10_counterexample hankelDet_platinumQSeries_four
      ![1, 0, 0, 0, 0, 1, 0, 0, 0, 1, -1, 0, 0, 1, -1, -1, 0, 1, 0, -1,
        1, 1, 0, 0, 1, 1, 0, 0, 1, 0, -1, 0, 1, 0, 0, -1, 1, 0, 0, 0]
      (by decide) (by decide) (by decide) ⟨⟨26, by omega⟩, by decide⟩
  · exact mk_somos10_counterexample hankelDet_platinumQSeries_five
      ![1, 0, 0, 0, 1, 1, 0, 0, 1, 1, -1, 0, 1, 0, -1, -1, 1, 0, 0, -1,
        1, -1, 0, 0, 1, 0, -1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0]
      (by decide) (by decide) (by decide) ⟨⟨21, by omega⟩, by decide⟩

end Papers.arxiv_2312_17009
