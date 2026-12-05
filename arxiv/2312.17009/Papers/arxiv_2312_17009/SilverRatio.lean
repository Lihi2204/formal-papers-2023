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
# Continued Fractions, Hankel Determinants, and Somos-6 Recurrences for the $q$-Silver Ratio

Formalization under standard Lean axioms of the H-fraction, J-fraction, and $7$-glide-periodic
C-fraction expansions of $S(q) = [y_2]_q$ and shifts $S^{(1)}, S^{(2)}, S^{(3)}$, the $12$-periodic
$\{-1, 0, 1\}$-Hankel determinants $\Delta_n^{(\ell)}(S)$ ($\ell < 4$), the fourth row
$\Delta_n^{(4)}(S)$, and the Somos-$6$ recurrence and periodic recovery (`main.tex`, §§1.3–1.4,
3.4, 4.3, 4.5, 5.1–5.2), resolving the `\label{kiviUiS}` $U_8$ and $\ell = 1, 2$ Somos-$6$ errata.

## Main declarations

- `Papers.arxiv_2312_17009.silverShift_one_eq_one_add_X_sq_mul_three`,
  `Papers.arxiv_2312_17009.silverShift_one_eq_from_three`,
  `Papers.arxiv_2312_17009.silverShift_three_eq_from_one`: coupled continued-fraction
  relations linking $S^{(1)}(q)$ and $S^{(3)}(q)$.
- `Papers.arxiv_2312_17009.silverShift1K`, `Papers.arxiv_2312_17009.silverShift1V`,
  `Papers.arxiv_2312_17009.silverShift1U`,
  `Papers.arxiv_2312_17009.isHFractionAdmissible_silverShift1U`,
  `Papers.arxiv_2312_17009.silverShift_one_eq_hFraction`,
  `Papers.arxiv_2312_17009.silverShift_one_ne_hFraction_printed`: $8$-periodic admissible
  H-fraction for $S^{(1)}(q)$ and disproof of the printed eighth entry $U_8 = q$.
- `Papers.arxiv_2312_17009.silverQSeries_eq_hFraction`: admissible H-fraction representation of
  $S(q)$.
- `Papers.arxiv_2312_17009.hankelDet_silverQSeries_zero`,
  `Papers.arxiv_2312_17009.hankelDet_silverQSeries_one`,
  `Papers.arxiv_2312_17009.hankelDet_silverQSeries_two`,
  `Papers.arxiv_2312_17009.hankelDet_silverQSeries_three`,
  `Papers.arxiv_2312_17009.hankelDet_silverQSeries_add_twelve`,
  `Papers.arxiv_2312_17009.hankelDet_silverQSeries_mem`,
  `Papers.arxiv_2312_17009.hankelDet_silverQSeries_succ_shift`,
  `Papers.arxiv_2312_17009.hankelDet_silverQSeries_four`,
  `Papers.arxiv_2312_17009.hankelDet_silverQSeries_add_twelve_four`: $12$-periodic evaluations
  ($\ell \le 4$), $\{-1, 0, 1\}$-membership ($\ell < 4$), and row-shift contiguity.
- `Papers.arxiv_2312_17009.hankelDet_silverQSeries_somos6`,
  `Papers.arxiv_2312_17009.hankelDet_silverQSeries_four_not_somos6`,
  `Papers.arxiv_2312_17009.eq_hankelDet_silverQSeries_zero_of_somos6`,
  `Papers.arxiv_2312_17009.eq_hankelDet_silverQSeries_three_of_somos6`,
  `Papers.arxiv_2312_17009.somos6_silver_one_nonunique_counterexample`,
  `Papers.arxiv_2312_17009.eq_hankelDet_silverQSeries_one_of_somos6`,
  `Papers.arxiv_2312_17009.somos6_silver_two_nonunique_counterexample`,
  `Papers.arxiv_2312_17009.eq_hankelDet_silverQSeries_two_of_somos6`: Somos-$6$ recurrence,
  recovery for $\ell = 0, 3$, and $\{-1, 0, 1\}$-valued non-uniqueness counterexamples + repairs
  for $\ell = 1, 2$.
- `Papers.arxiv_2312_17009.one_sub_silverShift_two_eq_jFraction`,
  `Papers.arxiv_2312_17009.silverGlide_seven_glide_periodic`,
  `Papers.arxiv_2312_17009.X_cube_mul_silverShift_two_map_eq_X_pow_five_mul_cFraction`:
  $2$-periodic J-fraction for $1 - S^{(2)}(q)$ and $7$-glide-periodic ($13$-periodic) C-fraction
  for $q^3 S^{(2)}(q)$.

## Source correspondence

- `main.tex`:
  - Subsection 1.3 (`\label{SilverHanThm}`, L593–636) and Subsection 4.3
    (`\label{ProofSilerSec}`, L1705–1789):
    `Papers.arxiv_2312_17009.hankelDet_silverQSeries_zero`,
    `Papers.arxiv_2312_17009.hankelDet_silverQSeries_one`,
    `Papers.arxiv_2312_17009.hankelDet_silverQSeries_two`,
    `Papers.arxiv_2312_17009.hankelDet_silverQSeries_three`,
    `Papers.arxiv_2312_17009.hankelDet_silverQSeries_add_twelve`,
    `Papers.arxiv_2312_17009.hankelDet_silverQSeries_mem`,
    `Papers.arxiv_2312_17009.hankelDet_silverQSeries_succ_shift`,
    `Papers.arxiv_2312_17009.hankelDet_silverQSeries_four`.
  - Subsection 1.4 (`\label{Somos6}`, L695–700) and Subsection 4.5(b) (`\label{GRSec}`,
    L1938–1945):
    `Papers.arxiv_2312_17009.hankelDet_silverQSeries_somos6`,
    `Papers.arxiv_2312_17009.eq_hankelDet_silverQSeries_zero_of_somos6`,
    `Papers.arxiv_2312_17009.eq_hankelDet_silverQSeries_three_of_somos6`,
    `Papers.arxiv_2312_17009.somos6_silver_one_nonunique_counterexample`,
    `Papers.arxiv_2312_17009.somos6_silver_two_nonunique_counterexample`.
  - Subsection 3.4 (`\label{HSilverSec}`, L1419–1501):
    `Papers.arxiv_2312_17009.silverShift_one_eq_hFraction`,
    `Papers.arxiv_2312_17009.silverShift_one_ne_hFraction_printed`,
    `Papers.arxiv_2312_17009.silverQSeries_eq_hFraction`.
  - Subsections 5.1–5.2 (`\label{SRFRSec}`, L1977–2029):
    `Papers.arxiv_2312_17009.one_sub_silverShift_two_eq_jFraction`,
    `Papers.arxiv_2312_17009.silverGlide_seven_glide_periodic`,
    `Papers.arxiv_2312_17009.X_cube_mul_silverShift_two_map_eq_X_pow_five_mul_cFraction`.

## Formalization Notes

- **Eighth companion polynomial $U_8$ in Lemma 3.8 / `\label{kiviUiS}` (Subsection 3.4,
  L1476–1484)**:
  The printed eighth companion polynomial $U_8(q) = q$ (0-indexed `silverShift1UPrinted 7 = X`)
  has degree $1 > k_7 = 0$, failing H-fraction admissibility
  (`not_isHFractionAdmissible_silverShift1UPrinted`) and giving a series unequal to $S^{(1)}(q)$
  (`silverShift_one_ne_hFraction_printed`). The repaired eighth entry matching `\eqref{LongFrac}`
  is $0$ (`silverShift1U 7 = 0`, `silverShift_one_eq_hFraction`).
- **Non-uniqueness of $12$-periodic Somos-$6$ recovery for $\ell = 1, 2$ (Subsection 4.5(b),
  L1939–1941)**:
  For $\ell = 0$ and $\ell = 3$, the first $6$ terms plus $12$-periodicity and Somos-$6$ uniquely
  determine $\Delta_n^{(\ell)}(S)$ (`eq_hankelDet_silverQSeries_zero_of_somos6`,
  `eq_hankelDet_silverQSeries_three_of_somos6`). However, for $\ell = 1$ and $\ell = 2$,
  zero-entries at spacing $6$ prevent recovery even among $12$-periodic $\{-1, 0, 1\}$-valued
  Somos-$6$ sequences agreeing through $m < 8$ (`somos6_silver_one_nonunique_counterexample`,
  `somos6_silver_two_nonunique_counterexample`); adding `a 8 = 1` restores uniqueness.
-/

public section
open scoped Matrix Polynomial PowerSeries
namespace Papers.arxiv_2312_17009
open PowerSeries (X C hankelDet constantCoeff hFraction genJFraction cFraction cfLimit)

private lemma cc_X_pow_sr {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    constantCoeff ((X : R⟦X⟧) ^ n) = 0 := by
  rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
private lemma eq_of_X_pow_mul_eq_sr {R : Type*} [Semiring R] {k : ℕ} {f g : R⟦X⟧}
    (h : X ^ k * f = X ^ k * g) : f = g := by
  ext i; simpa only [PowerSeries.coeff_X_pow_mul] using congrArg (PowerSeries.coeff (i + k)) h
private lemma isUnit_of_cc_one_sr {R : Type*} [CommRing R] {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    IsUnit f := PowerSeries.isUnit_iff_constantCoeff.mpr (hf ▸ isUnit_one)
private lemma eq_ringInv_of_mul_one_sr {R : Type*} [CommRing R] {u v : R⟦X⟧} (h : u * v = 1) :
    u = Ring.inverse v := by
  have hv := (Units.mkOfMulEqOne v u (mul_comm u v ▸ h)).isUnit
  rw [← mul_one u, ← Ring.mul_inverse_cancel v hv, ← mul_assoc, h, one_mul]
private lemma inv_collapse {A M P Q : ℤ⟦X⟧} (hA : constantCoeff A = 1) (hM : constantCoeff M = 0)
    (hQ : constantCoeff Q = 1) :
    Ring.inverse (A + M * (P * Ring.inverse Q)) = Q * Ring.inverse (A * Q + M * P) ∧
      constantCoeff (A * Q + M * P) = 1 := by
  have hN : constantCoeff (A * Q + M * P) = 1 := by simp [hA, hQ, hM]
  refine ⟨(eq_ringInv_of_mul_one_sr ?_).symm, hN⟩
  calc (Q * Ring.inverse (A * Q + M * P)) * (A + M * (P * Ring.inverse Q))
      = (A * Q + M * P * (Q * Ring.inverse Q)) * Ring.inverse (A * Q + M * P) := by ring
    _ = 1 := by rw [Ring.mul_inverse_cancel Q (isUnit_of_cc_one_sr hQ), mul_one,
      Ring.mul_inverse_cancel _ (isUnit_of_cc_one_sr hN)]
private lemma eq_mul_inv_sr {u P Q : ℤ⟦X⟧} (hQ : constantCoeff Q = 1) (h : u * Q = P) :
    u = P * Ring.inverse Q := by
  rw [← h, mul_assoc, Ring.mul_inverse_cancel Q (isUnit_of_cc_one_sr hQ), mul_one]
private lemma eq_of_ringInv_eq_sr {u v : ℤ⟦X⟧} (hu : IsUnit u) (hv : IsUnit v)
    (h : Ring.inverse u = Ring.inverse v) : u = v := by
  calc u = u * (v * Ring.inverse v) := by rw [Ring.mul_inverse_cancel v hv, mul_one]
    _ = (u * Ring.inverse u) * v := by rw [← h]; ring
    _ = v := by rw [Ring.mul_inverse_cancel u hu, one_mul]
private lemma coe_two_poly_sr : ((2 : ℤ[X]) : ℤ⟦X⟧) = 2 := by
  rw [show (2 : ℤ[X]) = 1 + 1 by norm_num, Polynomial.coe_add, Polynomial.coe_one]; norm_num
private lemma eq_of_C_mul_eq_sr {c : ℚ} (hc : c ≠ 0) {f g : ℚ⟦X⟧} (h : C c * f = C c * g) :
    f = g := by
  rw [← one_mul f, ← one_mul g, ← map_one C, ← inv_mul_cancel₀ hc, map_mul, mul_assoc, h,
    ← mul_assoc]
private lemma isUnit_rat_ps {f : ℚ⟦X⟧} (h : constantCoeff f ≠ 0) : IsUnit f :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

/-! ### Subsection 3.4: H-Fractions for the Silver Ratio -/

/-- Shifted silver relation $S^{(1)}(X) = 1 + X^2 S^{(3)}(X)$. -/
theorem silverShift_one_eq_one_add_X_sq_mul_three : silverShift 1 = 1 + X ^ 2 * silverShift 3 :=
  eq_of_X_pow_mul_eq_sr (k := 1)
    (by linear_combination X_mul_silverShift_one - X_cube_mul_silverShift_three)
/-- Mutual continued-fraction expression of `silverShift 1` in terms of `silverShift 3`. -/
theorem silverShift_one_eq_from_three :
    silverShift 1 = Ring.inverse (1 - X ^ 3 * Ring.inverse (1 + 2 * X ^ 2 + X ^ 5 *
      Ring.inverse (1 + 2 * X ^ 2 - X ^ 3 + X ^ 4 * silverShift 3))) := by
  set D₂ : ℤ⟦X⟧ := 1 + 2 * X ^ 2 - X ^ 3 + X ^ 4 * silverShift 3
  have hD₂ : D₂ = 1 + X ^ 2 - X ^ 3 + X ^ 2 * silverShift 1 := by
    dsimp [D₂]; linear_combination -X ^ 2 * silverShift_one_eq_one_add_X_sq_mul_three
  have hc2 : constantCoeff D₂ = 1 := by
    rw [hD₂]; simp [cc_X_pow_sr (by omega : 1 ≤ 2), cc_X_pow_sr (by omega : 1 ≤ 3)]
  obtain ⟨hs1, hc1⟩ := inv_collapse (A := 1 + 2 * X ^ 2) (M := X ^ 5) (P := 1)
    (by simp [cc_X_pow_sr (by omega : 1 ≤ 2)]) (cc_X_pow_sr (by omega : 1 ≤ 5)) hc2
  obtain ⟨hs0, hc0⟩ := inv_collapse (A := 1) (M := -X ^ 3) (P := D₂) (by simp)
    (by simp [cc_X_pow_sr (by omega : 1 ≤ 3)]) hc1
  change silverShift 1 = Ring.inverse (1 - X ^ 3 * Ring.inverse (1 + 2 * X ^ 2 + X ^ 5 * _))
  rw [one_mul] at hs1; rw [hs1, sub_eq_add_neg, ← neg_mul, hs0]
  exact eq_mul_inv_sr hc0
    (by rw [hD₂]; linear_combination (1 + 2 * X ^ 2 - X ^ 3) * silverShift_one_quadratic)
/-- Mutual continued-fraction expression of `silverShift 3` in terms of `silverShift 1`. -/
theorem silverShift_three_eq_from_one :
    silverShift 3 = X * Ring.inverse (1 + 2 * X ^ 2 - X ^ 3 * Ring.inverse (1 + X ^ 2 *
      Ring.inverse (1 + X ^ 2 * Ring.inverse (1 + X + X ^ 2 *
        Ring.inverse (1 + X ^ 2 * silverShift 1))))) := by
  set D₄ : ℤ⟦X⟧ := 1 + X ^ 2 * silverShift 1
  have hD₄ : D₄ = 1 + X ^ 2 + X ^ 4 * silverShift 3 := by
    dsimp [D₄]; linear_combination X ^ 2 * silverShift_one_eq_one_add_X_sq_mul_three
  have hX2 : constantCoeff ((X : ℤ⟦X⟧) ^ 2) = 0 := cc_X_pow_sr (by omega : 1 ≤ 2)
  have hc4 : constantCoeff D₄ = 1 := by rw [hD₄]; simp [hX2, cc_X_pow_sr (by omega : 1 ≤ 4)]
  obtain ⟨hs3, hc3⟩ := inv_collapse (A := 1 + X) (M := X ^ 2) (P := 1) (by simp) hX2 hc4
  obtain ⟨hs2, hc2⟩ := inv_collapse (A := 1) (M := X ^ 2) (P := D₄) (by simp) hX2 hc3
  obtain ⟨hs1, hc1⟩ := inv_collapse (A := 1) (M := X ^ 2) (P := _) (by simp) hX2 hc2
  obtain ⟨hs0, hc0⟩ := inv_collapse (A := 1 + 2 * X ^ 2) (M := -X ^ 3) (P := _) (by simp [hX2])
    (by simp [cc_X_pow_sr (by omega : 1 ≤ 3)]) hc1
  change silverShift 3 = X * Ring.inverse (1 + 2 * X ^ 2 - X ^ 3 * Ring.inverse (1 + X ^ 2 *
    Ring.inverse (1 + X ^ 2 * Ring.inverse (1 + X + X ^ 2 * Ring.inverse D₄))))
  rw [one_mul] at hs3; rw [hs3, hs2, hs1, sub_eq_add_neg, ← neg_mul, hs0, ← mul_assoc]
  exact eq_mul_inv_sr hc0 (by
    rw [hD₄]; linear_combination
      (1 + X + 4 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + X ^ 5) * silverShift_three_quadratic)
/-- Exponent sequence $k_i = 0, 1, 2, 1, 0, 0, 0, 0, \ldots$ of `silverShift 1`. -/
def silverShift1K (i : ℕ) : ℕ :=
  (![0, 1, 2, 1, 0, 0, 0, 0] : Fin 8 → ℕ) ⟨i % 8, Nat.mod_lt i (by omega)⟩
/-- Definitional unfolding of `silverShift1K`. -/
theorem silverShift1K_def (i : ℕ) : silverShift1K i =
    (![0, 1, 2, 1, 0, 0, 0, 0] : Fin 8 → ℕ) ⟨i % 8, Nat.mod_lt i (by omega)⟩ := by rfl
/-- Scalar numerator sequence of the H-fraction of `silverShift 1`. -/
def silverShift1V (i : ℕ) : ℤ := if i = 0 then 1
  else (![-1, 1, -1, -1, 1, -1, -1, -1] : Fin 8 → ℤ) ⟨i % 8, Nat.mod_lt i (by omega)⟩
/-- Definitional unfolding of `silverShift1V`. -/
theorem silverShift1V_def (i : ℕ) : silverShift1V i = if i = 0 then 1
    else (![-1, 1, -1, -1, 1, -1, -1, -1] : Fin 8 → ℤ) ⟨i % 8, Nat.mod_lt i (by omega)⟩ := by rfl
/-- Companion polynomials $U_i = 0, 2X, 2X - X^2, 2X, 0, 0, 1, 0, \ldots$ of `silverShift 1`. -/
noncomputable def silverShift1U (i : ℕ) : ℤ[X] :=
  (![0, 2 * Polynomial.X, 2 * Polynomial.X - Polynomial.X ^ 2, 2 * Polynomial.X, 0, 0, 1, 0] :
    Fin 8 → ℤ[X]) ⟨i % 8, Nat.mod_lt i (by omega)⟩
/-- Definitional unfolding of `silverShift1U`. -/
theorem silverShift1U_def (i : ℕ) : silverShift1U i =
    (![0, 2 * Polynomial.X, 2 * Polynomial.X - Polynomial.X ^ 2, 2 * Polynomial.X, 0, 0, 1, 0] :
      Fin 8 → ℤ[X]) ⟨i % 8, Nat.mod_lt i (by omega)⟩ := by rfl
@[simp, grind =] theorem silverShift1K_add_eight (i : ℕ) :
    silverShift1K (i + 8) = silverShift1K i := by simp [silverShift1K_def, Nat.add_mod_right]
@[simp, grind =] theorem silverShift1U_add_eight (i : ℕ) :
    silverShift1U (i + 8) = silverShift1U i := by simp [silverShift1U_def, Nat.add_mod_right]
@[simp, grind =] theorem silverShift1V_succ_add_eight (i : ℕ) :
    silverShift1V (i + 1 + 8) = silverShift1V (i + 1) := by
  simp only [silverShift1V_def, show i + 1 + 8 ≠ 0 by omega, Nat.succ_ne_zero, ↓reduceIte]
  simp [Nat.add_mod_right]
private lemma silverShift1U_eval (i : ℕ) : silverShift1U i =
    if i % 8 = 1 then 2 * Polynomial.X else if i % 8 = 2 then 2 * Polynomial.X - Polynomial.X ^ 2
    else if i % 8 = 3 then 2 * Polynomial.X else if i % 8 = 6 then 1 else 0 := by
  rw [silverShift1U_def]
  rcases (by omega : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨
      i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7) with h | h | h | h | h | h | h | h <;> simp [h]
private lemma coeff_two_X_zero {d : ℕ} (hd : 2 ≤ d) : (2 * Polynomial.X : ℤ[X]).coeff d = 0 := by
  rw [show (2 : ℤ[X]) * Polynomial.X = Polynomial.C 2 * Polynomial.X by norm_num,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right (by omega : 1 ≠ d), mul_zero]
/-- H-fraction admissibility (`deg U_i ≤ k_i`) of `(silverShift1K, silverShift1U)`. -/
theorem isHFractionAdmissible_silverShift1U :
    PowerSeries.IsHFractionAdmissible silverShift1K silverShift1U := by
  rw [PowerSeries.isHFractionAdmissible_def]; intro i d hd
  have hk : silverShift1K i =
      if i % 8 = 1 then 1 else if i % 8 = 2 then 2 else if i % 8 = 3 then 1 else 0 :=
    (by decide : ∀ r : Fin 8, (![0, 1, 2, 1, 0, 0, 0, 0] : Fin 8 → ℕ) r =
      if r.1 = 1 then 1 else if r.1 = 2 then 2 else if r.1 = 3 then 1 else 0)
      ⟨i % 8, Nat.mod_lt i (by omega)⟩
  rw [hk] at hd; rw [silverShift1U_eval]
  rcases (by omega : i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 6 ∨
      (i % 8 ≠ 1 ∧ i % 8 ≠ 2 ∧ i % 8 ≠ 3 ∧ i % 8 ≠ 6)) with h | h | h | h | ⟨h1, h2, h3, h6⟩
  · simp only [h, ↓reduceIte] at hd ⊢; exact coeff_two_X_zero hd
  · simp only [h, show 2 ≠ 1 by omega, ↓reduceIte] at hd ⊢
    rw [Polynomial.coeff_sub, coeff_two_X_zero (by omega), Polynomial.coeff_X_pow,
      ite_eq_right (by omega : d ≠ 2), sub_zero]
  · simp only [h, show 3 ≠ 1 by omega, show 3 ≠ 2 by omega, ↓reduceIte] at hd ⊢
    exact coeff_two_X_zero hd
  · simp only [h, show 6 ≠ 1 by omega, show 6 ≠ 2 by omega, show 6 ≠ 3 by omega, ↓reduceIte]
      at hd ⊢; rw [Polynomial.coeff_one, ite_eq_right (by omega : d ≠ 0)]
  · simp [h1, h2, h3, h6]
private noncomputable def silverTail (j : ℕ) : ℤ⟦X⟧ :=
  let H₇ := -Ring.inverse (1 + X ^ 2 * silverShift 1)
  let H₆ := -Ring.inverse (1 + X - X ^ 2 * H₇)
  let H₅ := -Ring.inverse (1 - X ^ 2 * H₆)
  let H₄ := Ring.inverse (1 - X ^ 2 * H₅)
  let H₂ := -X ^ 2 * Ring.inverse (1 + 2 * X ^ 2 - X ^ 3 + X ^ 4 * silverShift 3)
  let H₁ := X * Ring.inverse (1 + 2 * X ^ 2 - X ^ 3 * H₂)
  if j = 0 then silverShift 1 else if j = 1 then H₁ else if j = 2 then H₂
  else if j = 3 then -silverShift 3 else if j = 4 then H₄ else if j = 5 then H₅
  else if j = 6 then H₆ else if j = 7 then H₇ else -silverShift 1
private lemma silverTail_step {j : ℕ} (hj : j < 8) :
    silverTail j = C (silverShift1V j) * (X ^ silverShift1K j * Ring.inverse
      (1 + X * (silverShift1U j : ℤ⟦X⟧) - X ^ (silverShift1K j + 2) * silverTail (j + 1))) := by
  have step (v : ℤ) (k : ℕ) (U : ℤ[X]) {A B D : ℤ⟦X⟧} (hv : silverShift1V j = v)
      (hk : silverShift1K j = k) (hU : silverShift1U j = U)
      (hA : A = C v * (X ^ k * Ring.inverse D))
      (hD : D = 1 + X * (U : ℤ⟦X⟧) - X ^ (k + 2) * B) :
      A = C (silverShift1V j) * (X ^ silverShift1K j * Ring.inverse
        (1 + X * (silverShift1U j : ℤ⟦X⟧) - X ^ (silverShift1K j + 2) * B)) := by
    rw [hv, hk, hU, ← hD, hA]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact step 1 0 0 (by decide) (by decide) (by simp [silverShift1U_eval])
      (by simp only [silverTail, ↓reduceIte, map_one, pow_zero, one_mul]
          exact silverShift_one_eq_from_three)
      (by rw [Polynomial.coe_zero]; dsimp [silverTail]; ring_nf)
  · exact step 1 1 (2 * Polynomial.X) (by decide) (by decide) (by simp [silverShift1U_eval])
      (by simp [silverTail]; rfl)
      (by rw [Polynomial.coe_mul, coe_two_poly_sr, Polynomial.coe_X]; dsimp [silverTail]; ring_nf)
  · exact step (-1) 2 (2 * Polynomial.X - Polynomial.X ^ 2) (by decide) (by decide)
      (by simp [silverShift1U_eval]) (by simp [silverTail, neg_mul]; rfl)
      (by rw [Polynomial.coe_sub, Polynomial.coe_mul, coe_two_poly_sr, Polynomial.coe_pow,
        Polynomial.coe_X]; dsimp [silverTail]; ring_nf)
  · exact step (-1) 1 (2 * Polynomial.X) (by decide) (by decide) (by simp [silverShift1U_eval])
      (by simp only [silverTail, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, show (3 : ℕ) ≠ 2 by omega,
        ↓reduceIte, map_neg, map_one, pow_one, neg_one_mul]; rw [silverShift_three_eq_from_one])
      (by rw [Polynomial.coe_mul, coe_two_poly_sr, Polynomial.coe_X]; dsimp [silverTail]; ring_nf)
  · exact step 1 0 0 (by decide) (by decide) (by simp [silverShift1U_eval])
      (by simp [silverTail]; rfl) (by rw [Polynomial.coe_zero]; dsimp [silverTail]; ring_nf)
  · exact step (-1) 0 0 (by decide) (by decide) (by simp [silverShift1U_eval])
      (by simp [silverTail]; rfl) (by rw [Polynomial.coe_zero]; dsimp [silverTail]; ring_nf)
  · exact step (-1) 0 1 (by decide) (by decide) (by simp [silverShift1U_eval])
      (by simp [silverTail]; rfl) (by rw [Polynomial.coe_one]; dsimp [silverTail]; ring_nf)
  · exact step (-1) 0 0 (by decide) (by decide) (by simp [silverShift1U_eval])
      (by simp [silverTail]; rfl) (by rw [Polynomial.coe_zero]; dsimp [silverTail]; ring_nf)
/-- `8`-periodic H-fraction expansion of `silverShift 1`. -/
theorem silverShift_one_eq_hFraction :
    silverShift 1 = hFraction silverShift1V silverShift1K silverShift1U :=
  PowerSeries.eq_hFraction_of_periodic_one_head (H := silverTail) (p := 8) (by omega)
    (by simp [silverShift1V_def]) silverShift1V_succ_add_eight silverShift1K_add_eight
    silverShift1U_add_eight (fun _ hj ↦ by rw [mul_assoc]; exact silverTail_step hj)
    (by simp [silverTail, silverShift1V_def])
/-- Printed `8`-periodic companion polynomial sequence with eighth entry $X$ instead of $0$. -/
noncomputable def silverShift1UPrinted (i : ℕ) : ℤ[X] :=
  (![0, 2 * Polynomial.X, 2 * Polynomial.X - Polynomial.X ^ 2, 2 * Polynomial.X, 0, 0, 1,
    Polynomial.X] : Fin 8 → ℤ[X]) ⟨i % 8, Nat.mod_lt i (by omega)⟩
/-- Definitional unfolding of `silverShift1UPrinted`. -/
theorem silverShift1UPrinted_def (i : ℕ) : silverShift1UPrinted i =
    (![0, 2 * Polynomial.X, 2 * Polynomial.X - Polynomial.X ^ 2, 2 * Polynomial.X, 0, 0, 1,
      Polynomial.X] : Fin 8 → ℤ[X]) ⟨i % 8, Nat.mod_lt i (by omega)⟩ := by rfl
private lemma silverShift1UPrinted_eval (i : ℕ) :
    silverShift1UPrinted i = if i % 8 = 7 then Polynomial.X else silverShift1U i := by
  rw [silverShift1UPrinted_def, silverShift1U_def]
  rcases (by omega : i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨
      i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7) with h | h | h | h | h | h | h | h <;> simp [h]
/-- Disproof of H-fraction admissibility for `silverShift1UPrinted`. -/
theorem not_isHFractionAdmissible_silverShift1UPrinted :
    ¬ PowerSeries.IsHFractionAdmissible silverShift1K silverShift1UPrinted := by
  rw [PowerSeries.isHFractionAdmissible_def]; intro hadm; have h := hadm 7 1 (by decide)
  rw [silverShift1UPrinted_eval, ite_eq_left (rfl : 7 % 8 = 7), Polynomial.coeff_X_one] at h; omega
private noncomputable def hDen (v : ℕ → ℤ) (k : ℕ → ℕ) (U : ℕ → ℤ[X]) : ℤ⟦X⟧ :=
  1 + X * (U 0 : ℤ⟦X⟧) -
    X ^ (k 0 + 2) * hFraction (fun i ↦ v (i + 1)) (fun i ↦ k (i + 1)) (fun i ↦ U (i + 1))
private lemma hFraction_den_eq {v : ℕ → ℤ} {k : ℕ → ℕ} {U₁ U₂ : ℕ → ℤ[X]} (hv0 : v 0 = 1 ∨ v 0 = -1)
    (heq : hFraction v k U₁ = hFraction v k U₂) : hDen v k U₁ = hDen v k U₂ := by
  rw [PowerSeries.hFraction_step v k U₁, PowerSeries.hFraction_step v k U₂, mul_assoc, mul_assoc]
    at heq
  change C (v 0) * (X ^ k 0 * Ring.inverse (hDen v k U₁)) =
    C (v 0) * (X ^ k 0 * Ring.inverse (hDen v k U₂)) at heq
  have hcv : X ^ k 0 * Ring.inverse (hDen v k U₁) = X ^ k 0 * Ring.inverse (hDen v k U₂) := by
    rcases hv0 with hv | hv <;> rw [hv] at heq
    · rw [map_one] at heq; linear_combination heq
    · rw [map_neg, map_one] at heq; linear_combination -heq
  exact eq_of_ringInv_eq_sr
    (isUnit_of_cc_one_sr (by simp [hDen, cc_X_pow_sr (by omega : 1 ≤ k 0 + 2)]))
    (isUnit_of_cc_one_sr (by simp [hDen, cc_X_pow_sr (by omega : 1 ≤ k 0 + 2)]))
    (eq_of_X_pow_mul_eq_sr hcv)
private lemma hFraction_shift_iter_eq {m : ℕ} {v : ℕ → ℤ} {k : ℕ → ℕ} {U₁ U₂ : ℕ → ℤ[X]}
    (hv : ∀ j < m, v j = 1 ∨ v j = -1) (hU : ∀ j < m, U₁ j = U₂ j)
    (heq : hFraction v k U₁ = hFraction v k U₂) :
    hFraction (fun i ↦ v (i + m)) (fun i ↦ k (i + m)) (fun i ↦ U₁ (i + m)) =
      hFraction (fun i ↦ v (i + m)) (fun i ↦ k (i + m)) (fun i ↦ U₂ (i + m)) := by
  induction m generalizing v k U₁ U₂ with
  | zero => simpa using heq
  | succ m ih =>
    have hden := hFraction_den_eq (hv 0 (by omega)) heq; dsimp only [hDen] at hden
    rw [hU 0 (by omega)] at hden
    set T₁ := hFraction (fun i ↦ v (i + 1)) (fun i ↦ k (i + 1)) (fun i ↦ U₁ (i + 1))
    set T₂ := hFraction (fun i ↦ v (i + 1)) (fun i ↦ k (i + 1)) (fun i ↦ U₂ (i + 1))
    simpa only [Nat.add_right_comm _ 1 m, Nat.add_assoc] using ih
      (fun j hj ↦ hv (j + 1) (by omega)) (fun j hj ↦ hU (j + 1) (by omega))
      (eq_of_X_pow_mul_eq_sr (k := k 0 + 2) (f := T₁) (g := T₂) (by linear_combination -hden))
private lemma cc_hFraction_zero {v : ℕ → ℤ} {k : ℕ → ℕ} (U : ℕ → ℤ[X]) (hk0 : k 0 = 0) :
    constantCoeff (hFraction v k U) = v 0 := by
  rw [PowerSeries.hFraction_step, hk0, pow_zero, mul_one, map_mul, PowerSeries.constantCoeff_C]
  set D : ℤ⟦X⟧ := 1 + X * (U 0 : ℤ⟦X⟧) -
    X ^ (0 + 2) * hFraction (fun i ↦ v (i + 1)) (fun i ↦ k (i + 1)) (fun i ↦ U (i + 1))
  have hcD : constantCoeff D = 1 := by simp [D, cc_X_pow_sr (by omega : 1 ≤ 0 + 2)]
  have hm := congrArg constantCoeff (Ring.mul_inverse_cancel D (isUnit_of_cc_one_sr hcD))
  rw [map_mul, hcD, one_mul, map_one] at hm; rw [hm, mul_one]
/-- Disproof of the H-fraction identity for `silverShift 1` under `silverShift1UPrinted`. -/
theorem silverShift_one_ne_hFraction_printed :
    silverShift 1 ≠ hFraction silverShift1V silverShift1K silverShift1UPrinted := by
  rw [silverShift_one_eq_hFraction]; intro heq
  have hv7 : ∀ j < 7, silverShift1V j = 1 ∨ silverShift1V j = -1 := fun j hj ↦ by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [silverShift1V_def]
  have hden7 := hFraction_den_eq (Or.inr (by simp [silverShift1V_def])) (hFraction_shift_iter_eq hv7
    (fun j hj ↦ by rw [silverShift1UPrinted_eval, ite_eq_right (by omega : j % 8 ≠ 7)]) heq)
  dsimp only [hDen] at hden7
  rw [show silverShift1K (0 + 7) = 0 by decide, zero_add,
    show silverShift1U (0 + 7) = 0 by simp [silverShift1U_def],
    show silverShift1UPrinted (0 + 7) = Polynomial.X by simp [silverShift1UPrinted_def],
    Polynomial.coe_zero, Polynomial.coe_X, mul_zero, add_zero] at hden7
  set T₁ := hFraction (fun i ↦ silverShift1V (i + 1 + 7)) (fun i ↦ silverShift1K (i + 1 + 7))
    (fun i ↦ silverShift1U (i + 1 + 7))
  set T₂ := hFraction (fun i ↦ silverShift1V (i + 1 + 7)) (fun i ↦ silverShift1K (i + 1 + 7))
    (fun i ↦ silverShift1UPrinted (i + 1 + 7))
  have hc := congrArg constantCoeff
    (eq_of_X_pow_mul_eq_sr (k := 2) (f := T₂ - T₁) (g := 1) (by linear_combination hden7))
  rw [map_sub, map_one, cc_hFraction_zero _ (by decide), cc_hFraction_zero _ (by decide)] at hc
  simp [silverShift1V_def] at hc
/-- Three-step H-fraction relation expressing `silverQSeries` in terms of `silverShift 1`. -/
theorem silverQSeries_eq_from_shift_one :
    silverQSeries = Ring.inverse (1 - X + X ^ 2 * Ring.inverse
      (1 + X + X ^ 2 * Ring.inverse (1 + X ^ 2 * silverShift 1))) := by
  set E₂ : ℤ⟦X⟧ := 1 + X ^ 2 * silverShift 1
  have hE₂ : E₂ = 1 - X + X * silverQSeries := by
    dsimp [E₂]; linear_combination X * X_mul_silverShift_one
  have hc2 : constantCoeff E₂ = 1 := by rw [hE₂]; simp
  have hX2 : constantCoeff ((X : ℤ⟦X⟧) ^ 2) = 0 := cc_X_pow_sr (by omega : 1 ≤ 2)
  obtain ⟨hs1, hc1⟩ := inv_collapse (A := 1 + X) (M := X ^ 2) (P := 1) (by simp) hX2 hc2
  obtain ⟨hs0, hc0⟩ := inv_collapse (A := 1 - X) (M := X ^ 2) (P := E₂) (by simp) hX2 hc1
  change silverQSeries = Ring.inverse (1 - X + X ^ 2 * Ring.inverse (1 + X + X ^ 2 * _))
  rw [one_mul] at hs1; rw [hs1, hs0]
  exact eq_mul_inv_sr hc0 (by rw [hE₂]; linear_combination silverQSeries_quadratic)
/-- Scalar numerator sequence of the concatenated H-fraction of `silverQSeries`. -/
def silverV (i : ℕ) : ℤ := if i = 0 then 1 else if i < 4 then -1 else silverShift1V (i - 3)
/-- Definitional unfolding of `silverV`. -/
theorem silverV_def (i : ℕ) :
    silverV i = if i = 0 then 1 else if i < 4 then -1 else silverShift1V (i - 3) := by rfl
/-- Exponent sequence of the concatenated H-fraction of `silverQSeries`. -/
def silverK (i : ℕ) : ℕ := if i < 3 then 0 else silverShift1K (i - 3)
/-- Definitional unfolding of `silverK`. -/
theorem silverK_def (i : ℕ) : silverK i = if i < 3 then 0 else silverShift1K (i - 3) := by rfl
/-- Companion polynomials of the concatenated H-fraction of `silverQSeries`. -/
noncomputable def silverU (i : ℕ) : ℤ[X] :=
  if i = 0 then -1 else if i = 1 then 1 else if i = 2 then 0 else silverShift1U (i - 3)
/-- Definitional unfolding of `silverU`. -/
theorem silverU_def (i : ℕ) : silverU i = if i = 0 then -1 else if i = 1 then 1
    else if i = 2 then 0 else silverShift1U (i - 3) := by rfl
/-- H-fraction admissibility (`deg U_i ≤ k_i`) of `(silverK, silverU)`. -/
theorem isHFractionAdmissible_silverU : PowerSeries.IsHFractionAdmissible silverK silverU := by
  rw [PowerSeries.isHFractionAdmissible_def]; intro i d hd
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi
  · rw [silverK_def] at hd; simp only [Nat.zero_lt_succ, ↓reduceIte, zero_add] at hd
    rw [silverU_def, ite_eq_left rfl, Polynomial.coeff_neg, Polynomial.coeff_one,
      ite_eq_right (by omega : d ≠ 0), neg_zero]
  · rw [silverK_def] at hd; simp only [show 1 < 3 by omega, ↓reduceIte, zero_add] at hd
    rw [silverU_def, ite_eq_right one_ne_zero, ite_eq_left rfl, Polynomial.coeff_one,
      ite_eq_right (by omega : d ≠ 0)]
  · simp [silverU_def]
  · rw [silverK_def, ite_eq_right (by omega : ¬ i < 3)] at hd
    rw [silverU_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isHFractionAdmissible_silverShift1U (i - 3) d hd
/-- Concatenated H-fraction expansion of `silverQSeries` (`8`-periodic from index `3`). -/
theorem silverQSeries_eq_hFraction : silverQSeries = hFraction silverV silverK silverU := by
  have htail3 : hFraction (fun i ↦ silverV (i + 3)) (fun i ↦ silverK (i + 3))
      (fun i ↦ silverU (i + 3)) = -silverShift 1 := by
    rw [silverShift_one_eq_hFraction]
    conv_lhs => rw [PowerSeries.hFraction_step]
    conv_rhs => rw [PowerSeries.hFraction_step]
    rw [show (fun i ↦ silverV (i + 1 + 3)) = fun i ↦ silverShift1V (i + 1) from
          funext fun i ↦ by simp [silverV_def, show ¬ i + 1 + 3 < 4 by omega,
            show i + 1 + 3 - 3 = i + 1 by omega],
      show (fun i ↦ silverK (i + 1 + 3)) = fun i ↦ silverShift1K (i + 1) from
          funext fun i ↦ by simp [silverK_def, show ¬ i + 1 + 3 < 3 by omega,
            show i + 1 + 3 - 3 = i + 1 by omega],
      show (fun i ↦ silverU (i + 1 + 3)) = fun i ↦ silverShift1U (i + 1) from
          funext fun i ↦ by simp [silverU_def, show i + 1 + 3 - 3 = i + 1 by omega],
      show silverV (0 + 3) = -1 by decide, show silverK (0 + 3) = 0 by decide,
      show silverU (0 + 3) = 0 by simp [silverU_def, silverShift1U_def],
      show silverShift1V 0 = 1 by decide, show silverShift1K 0 = 0 by decide,
      show silverShift1U 0 = 0 by simp [silverShift1U_def],
      map_neg, map_one, pow_zero, mul_one, one_mul, neg_one_mul, one_mul]
  rw [PowerSeries.hFraction_step,
    PowerSeries.hFraction_step (fun i ↦ silverV (i + 1)) (fun i ↦ silverK (i + 1))
      (fun i ↦ silverU (i + 1)),
    PowerSeries.hFraction_step (fun i ↦ silverV (i + 1 + 1)) (fun i ↦ silverK (i + 1 + 1))
      (fun i ↦ silverU (i + 1 + 1))]
  simp only [Nat.add_assoc, show 1 + 1 + 1 = 3 from rfl, htail3]
  rw [show silverV 0 = 1 by rfl, show silverK 0 = 0 by rfl, show silverU 0 = -1 by rfl,
    show silverV (0 + 1) = -1 by rfl, show silverK (0 + 1) = 0 by rfl,
    show silverU (0 + 1) = 1 by rfl, show silverV (0 + 2) = -1 by rfl,
    show silverK (0 + 2) = 0 by rfl, show silverU (0 + 2) = 0 by rfl,
    Polynomial.coe_neg, Polynomial.coe_one, Polynomial.coe_zero, map_neg, map_one, pow_zero,
    mul_one, one_mul, zero_add, silverQSeries_eq_from_shift_one]
  exact congrArg Ring.inverse (by ring_nf)

/-! ### Subsections 1.3 and 4.3: $12$-Periodic Shifted Hankel Determinants $\Delta_n^{(\ell)}(S)$ -/

private lemma hankelDet_mobius_step {R : Type*} [CommRing R] {F G : R⟦X⟧} {v : R} {k : ℕ}
    {U : R[X]} (hU : ∀ d, k + 1 ≤ d → U.coeff d = 0)
    (hF : F = C v * (X ^ k * Ring.inverse (1 + X * (U : R⟦X⟧) - X ^ (k + 2) * G))) (m : ℕ) :
    hankelDet F (m + k + 1) 0 =
      v ^ (m + k + 1) * (-1 : R) ^ (k * (k + 1) / 2) * hankelDet G m 0 := by
  rw [hF, PowerSeries.hankelDet_C_mul, PowerSeries.hankelDet_X_pow_mul_inv_one_add_X_mul hU G m,
    mul_assoc]
private lemma hankelDet_mobius_zero {R : Type*} [CommRing R] {F G : R⟦X⟧} {v : R} {k n : ℕ}
    {U : R[X]} (hn1 : 1 ≤ n) (hnk : n ≤ k)
    (hF : F = C v * (X ^ k * Ring.inverse (1 + X * (U : R⟦X⟧) - X ^ (k + 2) * G))) :
    hankelDet F n 0 = 0 := by
  rw [hF, PowerSeries.hankelDet_C_mul,
    PowerSeries.hankelDet_X_pow_mul_inv_one_add_X_mul_eq_zero hn1 hnk U G, mul_zero]
private def chainShift (k : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0 | j, L + 1 => chainShift k (j + 1) L + k j + 1
private def chainProd {R : Type*} [Ring R] (v : ℕ → R) : ℕ → ℕ → R
  | _, 0 => 1 | j, L + 1 => v j * chainProd v (j + 1) L
private def chainSign0 {R : Type*} [Ring R] (v : ℕ → R) (k : ℕ → ℕ) : ℕ → ℕ → R
  | _, 0 => 1
  | j, L + 1 => v j ^ (chainShift k (j + 1) L + k j + 1) * (-1 : R) ^ (k j * (k j + 1) / 2) *
      chainSign0 v k (j + 1) L
private lemma hankelDet_chain {R : Type*} [CommRing R] {J : ℕ} {H : ℕ → R⟦X⟧} {v : ℕ → R}
    {k : ℕ → ℕ} {U : ℕ → R[X]} (hU : ∀ j < J, ∀ d, k j + 1 ≤ d → (U j).coeff d = 0)
    (hstep : ∀ j < J, H j = C (v j) * (X ^ k j *
      Ring.inverse (1 + X * (U j : R⟦X⟧) - X ^ (k j + 2) * H (j + 1)))) :
    ∀ (L j m : ℕ), j + L ≤ J → hankelDet (H j) (m + chainShift k j L) 0 =
      chainProd v j L ^ m * chainSign0 v k j L * hankelDet (H (j + L)) m 0
  | 0, _, _, _ => by simp [chainShift, chainProd, chainSign0]
  | L + 1, j, m, hj => by
      have ha : m + (chainShift k (j + 1) L + k j + 1) =
          (m + chainShift k (j + 1) L) + k j + 1 := by omega
      rw [chainShift, chainProd, chainSign0, ha,
        hankelDet_mobius_step (hU j (by omega)) (hstep j (by omega)) (m + chainShift k (j + 1) L),
        hankelDet_chain hU hstep L (j + 1) m (by omega), show j + 1 + L = j + (L + 1) by omega,
        ← ha, pow_add (v j) m, mul_pow]; ring
private def evalChain {R : Type*} [Ring R] (v : ℕ → R) (k : ℕ → ℕ) : ℕ → ℕ → ℕ → R
  | _, _, 0 => 1 | _, 0, _ + 1 => 0
  | j, rem + 1, m + 1 => if m + 1 ≤ k j then 0
      else v j ^ (m + 1) * (-1 : R) ^ (k j * (k j + 1) / 2) *
        evalChain v k (j + 1) rem (m - k j)
private lemma hankelDet_eq_evalChain {R : Type*} [CommRing R] {J : ℕ} {H : ℕ → R⟦X⟧} {v : ℕ → R}
    {k : ℕ → ℕ} {U : ℕ → R[X]} (hU : ∀ j < J, ∀ d, k j + 1 ≤ d → (U j).coeff d = 0)
    (hstep : ∀ j < J, H j = C (v j) * (X ^ k j *
      Ring.inverse (1 + X * (U j : R⟦X⟧) - X ^ (k j + 2) * H (j + 1)))) :
    ∀ (rem j n : ℕ), j + rem ≤ J → n < chainShift k j rem →
      hankelDet (H j) n 0 = evalChain v k j rem n
  | _, _, 0, _, _ => by simp [evalChain]
  | 0, _, _ + 1, _, hlt => by simp [chainShift] at hlt
  | rem + 1, j, m + 1, hj, hlt => by
      rw [evalChain]; rw [chainShift] at hlt; split_ifs with hmk
      · exact hankelDet_mobius_zero (by omega) hmk (hstep j (by omega))
      · rw [show m + 1 = (m - k j) + k j + 1 by omega,
          hankelDet_mobius_step (hU j (by omega)) (hstep j (by omega)) (m - k j),
          hankelDet_eq_evalChain hU hstep rem (j + 1) (m - k j) (by omega) (by omega),
          show (m - k j) + k j + 1 = m + 1 by omega]
private lemma neg_one_pow_mul_self {R : Type*} [Ring R] (k : ℕ) (x : R) :
    (-1 : R) ^ k * ((-1) ^ k * x) = x := by
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
private lemma neg_one_pow_mod_twelve (m : ℕ) : (-1 : ℤ) ^ (m + 1) = (-1 : ℤ) ^ (m % 12 + 1) := by
  conv_lhs => rw [← Nat.mod_add_div m 12]
  rw [show m % 12 + 12 * (m / 12) + 1 = (m % 12 + 1) + 2 * (6 * (m / 12)) by omega,
    pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
private lemma silver_zero_aux :
    (∀ n, hankelDet silverQSeries (n + 3) 0 = (-1 : ℤ) ^ (n + 1) * hankelDet silverQSeries n 1) ∧
    (∀ r < 3, hankelDet silverQSeries r 0 = evalChain silverV silverK 0 3 r) := by
  let F₂ : ℤ⟦X⟧ := -Ring.inverse (1 + X ^ 2 * silverShift 1)
  let F₁ : ℤ⟦X⟧ := -Ring.inverse (1 + X - X ^ 2 * F₂)
  let F : ℕ → ℤ⟦X⟧ := fun j ↦
    if j = 0 then silverQSeries else if j = 1 then F₁ else if j = 2 then F₂ else -silverShift 1
  have hstep : ∀ j < 3, F j = C (silverV j) * (X ^ silverK j *
      Ring.inverse (1 + X * (silverU j : ℤ⟦X⟧) - X ^ (silverK j + 2) * F (j + 1))) := by
    intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simp only [F, ↓reduceIte, silverV_def, silverK_def, Nat.zero_lt_succ, silverU_def,
        Polynomial.coe_neg, Polynomial.coe_one, map_one, pow_zero, one_mul, zero_add,
        silverQSeries_eq_from_shift_one]; exact congrArg Ring.inverse (by dsimp [F₁, F₂]; ring_nf)
    · simp [F, F₁, silverV_def, silverK_def, silverU_def]
    · simp [F, F₂, silverV_def, silverK_def, silverU_def]
  have hU : ∀ j < 3, ∀ d, silverK j + 1 ≤ d → (silverU j).coeff d = 0 :=
    fun j _ ↦ isHFractionAdmissible_silverU j
  refine ⟨fun n ↦ ?_, fun r hr ↦ hankelDet_eq_evalChain hU hstep 3 0 r le_rfl hr⟩
  have hc := hankelDet_chain hU hstep 3 0 n le_rfl
  rw [show chainShift silverK 0 3 = 3 by decide, show chainProd silverV 0 3 = 1 by decide,
    show chainSign0 silverV silverK 0 3 = -1 by decide, show F 0 = silverQSeries from rfl,
    show F (0 + 3) = -silverShift 1 from rfl, PowerSeries.hankelDet_neg, hankelDet_silverShift,
    zero_add, one_pow, one_mul] at hc
  rw [hc, pow_succ']; ring
/-- Shifted Hankel relation $\Delta_{n + 3}(S) = (-1)^{n + 1} \Delta_n^{(1)}(S)$. -/
theorem hankelDet_silverQSeries_add_three_zero (n : ℕ) :
    hankelDet silverQSeries (n + 3) 0 = (-1 : ℤ) ^ (n + 1) * hankelDet silverQSeries n 1 :=
  silver_zero_aux.1 n
/-- Half-period Hankel relation $\Delta_{n + 6}^{(1)}(S) = -\Delta_n^{(3)}(S)$. -/
theorem hankelDet_silverQSeries_add_six_one (n : ℕ) :
    hankelDet silverQSeries (n + 6) 1 = -hankelDet silverQSeries n 3 := by
  have hc := hankelDet_chain (fun j _ ↦ isHFractionAdmissible_silverShift1U j)
    (fun j hj ↦ silverTail_step hj) 3 0 n (by omega)
  rw [show chainShift silverShift1K 0 3 = 6 by decide,
    show chainProd silverShift1V 0 3 = -1 by decide,
    show chainSign0 silverShift1V silverShift1K 0 3 = -1 by decide,
    show silverTail 0 = silverShift 1 from rfl, show silverTail (0 + 3) = -silverShift 3 from rfl,
    PowerSeries.hankelDet_neg, hankelDet_silverShift, hankelDet_silverShift, zero_add] at hc
  rw [hc, mul_neg_one, neg_mul, neg_one_pow_mul_self]
/-- Half-period Hankel relation $\Delta_{n + 6}^{(3)}(S) = -\Delta_n^{(1)}(S)$. -/
theorem hankelDet_silverQSeries_add_six_three (n : ℕ) :
    hankelDet silverQSeries (n + 6) 3 = -hankelDet silverQSeries n 1 := by
  have hc := hankelDet_chain (fun j _ ↦ isHFractionAdmissible_silverShift1U j)
    (fun j hj ↦ silverTail_step hj) 5 3 n le_rfl
  rw [show chainShift silverShift1K 3 5 = 6 by decide,
    show chainProd silverShift1V 3 5 = 1 by decide,
    show chainSign0 silverShift1V silverShift1K 3 5 = -1 by decide,
    show silverTail 3 = -silverShift 3 from rfl, show silverTail (3 + 5) = -silverShift 1 from rfl,
    PowerSeries.hankelDet_neg, PowerSeries.hankelDet_neg, hankelDet_silverShift,
    hankelDet_silverShift, zero_add, zero_add, one_pow, one_mul, neg_one_mul,
    show n + 6 = n + 2 * 3 by omega, pow_add (-1 : ℤ) n (2 * 3), pow_mul (-1 : ℤ) 2 3,
    neg_one_sq, one_pow, mul_one] at hc
  have hm := congrArg ((-1 : ℤ) ^ n * ·) hc
  rwa [neg_one_pow_mul_self, mul_neg, neg_one_pow_mul_self] at hm
/-- Shifted Hankel relation $\Delta_{n + 3}^{(2)}(S) = (-1)^{n + 1} \Delta_n^{(3)}(S)$. -/
theorem hankelDet_silverQSeries_add_three_two (n : ℕ) :
    hankelDet silverQSeries (n + 3) 2 = (-1 : ℤ) ^ (n + 1) * hankelDet silverQSeries n 3 := by
  have h := hankelDet_metallicQSeries_add_succ_shift (k := 2) (by omega) n
  rw [← silverQSeries_def, show 2 * (2 + 1) / 2 = 3 from rfl,
    show n + 3 = (n + 1) + 2 by omega, pow_add (-1 : ℤ) (n + 1) 2, neg_one_sq, mul_one] at h
  simpa [Nat.add_assoc] using h
private lemma mod12_eq {d : ℕ → ℤ} (hper : ∀ m, d (m + 12) = d m) (n : ℕ) : d n = d (n % 12) := by
  have hdiv (q : ℕ) : d (n % 12 + 12 * q) = d (n % 12) := by
    induction q with
    | zero => simp
    | succ q ih => rw [show n % 12 + 12 * (q + 1) = (n % 12 + 12 * q) + 12 by omega, hper, ih]
  conv_lhs => rw [← Nat.mod_add_div n 12, hdiv (n / 12)]
private lemma eval_period_twelve (d : ℕ → ℤ) (hper : ∀ m, d (m + 12) = d m) (v : Fin 12 → ℤ)
    (hinit : ∀ r : Fin 12, d r = v r) (n : ℕ) : d n = v ⟨n % 12, Nat.mod_lt n (by omega)⟩ :=
  (mod12_eq hper n).trans (hinit ⟨n % 12, Nat.mod_lt n (by omega)⟩)
private lemma silver_init_one_three :
    (∀ m < 6, hankelDet silverQSeries m 1 = evalChain silverShift1V silverShift1K 0 3 m) ∧
    (∀ m < 6, hankelDet silverQSeries m 3 =
      (-1 : ℤ) ^ m * evalChain silverShift1V silverShift1K 3 5 m) := by
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [← zero_add 1, ← hankelDet_silverShift 1 m 0, show silverShift 1 = silverTail 0 from rfl]
    exact hankelDet_eq_evalChain (fun j _ ↦ isHFractionAdmissible_silverShift1U j)
      (fun j hj ↦ silverTail_step hj) 3 0 m (by omega)
      (by rwa [show chainShift silverShift1K 0 3 = 6 by decide])
  · have h := hankelDet_eq_evalChain (fun j _ ↦ isHFractionAdmissible_silverShift1U j)
      (fun j hj ↦ silverTail_step hj) 5 3 m le_rfl
      (by rwa [show chainShift silverShift1K 3 5 = 6 by decide])
    rw [show silverTail 3 = -silverShift 3 from rfl, PowerSeries.hankelDet_neg,
      hankelDet_silverShift, zero_add] at h
    rw [← h, neg_one_pow_mul_self]
/-- Period-`12` evaluation of $\Delta_n^{(1)}(S)$: `1, 1, 0, -1, 0, 0, -1, 0, 1, 1, -1, -1, ...`. -/
theorem hankelDet_silverQSeries_one (n : ℕ) : hankelDet silverQSeries n 1 =
    (![1, 1, 0, -1, 0, 0, -1, 0, 1, 1, -1, -1] : Fin 12 → ℤ) ⟨n % 12, Nat.mod_lt n (by omega)⟩ := by
  obtain ⟨h1, h3⟩ := silver_init_one_three
  refine eval_period_twelve (fun m ↦ hankelDet silverQSeries m 1) (fun m ↦ by
      rw [show m + 12 = (m + 6) + 6 by omega, hankelDet_silverQSeries_add_six_one,
        hankelDet_silverQSeries_add_six_three, neg_neg]) _ (fun r ↦ ?_) n
  by_cases hr : r.1 < 6
  · rw [h1 r.1 hr]; revert hr; fin_cases r <;> decide
  · rw [show r.1 = (r.1 - 6) + 6 by omega, hankelDet_silverQSeries_add_six_one,
      h3 (r.1 - 6) (by omega)]; revert hr; fin_cases r <;> decide
/-- Period-`12` evaluation of $\Delta_n^{(3)}(S)$: `1, 0, -1, -1, 1, 1, -1, -1, 0, 1, 0, 0, ...`. -/
theorem hankelDet_silverQSeries_three (n : ℕ) : hankelDet silverQSeries n 3 =
    (![1, 0, -1, -1, 1, 1, -1, -1, 0, 1, 0, 0] : Fin 12 → ℤ) ⟨n % 12, Nat.mod_lt n (by omega)⟩ := by
  obtain ⟨h1, h3⟩ := silver_init_one_three
  refine eval_period_twelve (fun m ↦ hankelDet silverQSeries m 3) (fun m ↦ by
      rw [show m + 12 = (m + 6) + 6 by omega, hankelDet_silverQSeries_add_six_three,
        hankelDet_silverQSeries_add_six_one, neg_neg]) _ (fun r ↦ ?_) n
  by_cases hr : r.1 < 6
  · rw [h3 r.1 hr]; revert hr; fin_cases r <;> decide
  · rw [show r.1 = (r.1 - 6) + 6 by omega, hankelDet_silverQSeries_add_six_three,
      h1 (r.1 - 6) (by omega)]; revert hr; fin_cases r <;> decide
private lemma vec_shift_three {u w : Fin 12 → ℤ}
    (h : ∀ r : Fin 12, (-1 : ℤ) ^ (r.1 + 1) * u r = w ⟨(r.1 + 3) % 12, Nat.mod_lt _ (by omega)⟩)
    (m : ℕ) : (-1 : ℤ) ^ (m % 12 + 1) * u ⟨m % 12, Nat.mod_lt m (by omega)⟩ =
      w ⟨(m + 3) % 12, Nat.mod_lt _ (by omega)⟩ := by
  simpa only [Nat.add_mod m 3 12] using h ⟨m % 12, Nat.mod_lt m (by omega)⟩
/-- Period-`12` evaluation of $\Delta_n(S)$: `1, 1, -1, -1, 1, 0, -1, 0, 0, 1, 0, -1, ...`. -/
theorem hankelDet_silverQSeries_zero (n : ℕ) : hankelDet silverQSeries n 0 =
    (![1, 1, -1, -1, 1, 0, -1, 0, 0, 1, 0, -1] : Fin 12 → ℤ) ⟨n % 12, Nat.mod_lt n (by omega)⟩ := by
  by_cases hn : n < 3
  · rw [silver_zero_aux.2 n hn]
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [hankelDet_silverQSeries_add_three_zero, hankelDet_silverQSeries_one,
      neg_one_pow_mod_twelve]; exact vec_shift_three (by decide) m
/-- Period-`12` evaluation of $\Delta_n^{(2)}(S)$: `1, 0, 0, -1, 0, 1, -1, -1, 1, 1, -1, 0, ...`. -/
theorem hankelDet_silverQSeries_two (n : ℕ) : hankelDet silverQSeries n 2 =
    (![1, 0, 0, -1, 0, 1, -1, -1, 1, 1, -1, 0] : Fin 12 → ℤ) ⟨n % 12, Nat.mod_lt n (by omega)⟩ := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn3
  · simp
  · rw [silverQSeries_def]
    exact hankelDet_metallicQSeries_shift_eq_zero_of_le (by omega) le_rfl (by omega)
  · rw [silverQSeries_def]
    exact hankelDet_metallicQSeries_shift_eq_zero_of_le (by omega) (by omega) le_rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [hankelDet_silverQSeries_add_three_two, hankelDet_silverQSeries_three,
      neg_one_pow_mod_twelve]; exact vec_shift_three (by decide) m
/-- `12`-periodicity $\Delta_{n + 12}^{(\ell)}(S) = \Delta_n^{(\ell)}(S)$ for `ℓ < 4`. -/
theorem hankelDet_silverQSeries_add_twelve {ℓ : ℕ} (hℓ : ℓ < 4) (n : ℕ) :
    hankelDet silverQSeries (n + 12) ℓ = hankelDet silverQSeries n ℓ := by
  rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3) with rfl | rfl | rfl | rfl <;>
    simp [hankelDet_silverQSeries_zero, hankelDet_silverQSeries_one, hankelDet_silverQSeries_two,
      hankelDet_silverQSeries_three, Nat.add_mod_right]
/-- Every shifted Hankel determinant $\Delta_n^{(\ell)}(S)$ with `ℓ < 4` lies in `{-1, 0, 1}`. -/
theorem hankelDet_silverQSeries_mem {ℓ : ℕ} (hℓ : ℓ < 4) (n : ℕ) :
    hankelDet silverQSeries n ℓ ∈ ({-1, 0, 1} : Set ℤ) := by
  have hv {v : Fin 12 → ℤ} (h : ∀ r : Fin 12, v r ∈ ({-1, 0, 1} : Set ℤ)) :
      v ⟨n % 12, Nat.mod_lt n (by omega)⟩ ∈ ({-1, 0, 1} : Set ℤ) := h _
  rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3) with rfl | rfl | rfl | rfl <;>
    simp only [hankelDet_silverQSeries_zero, hankelDet_silverQSeries_one,
      hankelDet_silverQSeries_two, hankelDet_silverQSeries_three] <;>
    exact hv (by decide)
/-- Contiguity identity $\Delta_n^{(\ell + 1)}(S) = (-1)^{n + 1} \Delta_{n + 3}^{(\ell)}(S)$ for
`ℓ < 3` and all `n : ℕ`. -/
theorem hankelDet_silverQSeries_succ_shift {ℓ : ℕ} (hℓ : ℓ < 3) (n : ℕ) :
    hankelDet silverQSeries n (ℓ + 1) = (-1 : ℤ) ^ (n + 1) * hankelDet silverQSeries (n + 3) ℓ := by
  rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2) with rfl | rfl | rfl
  · rw [hankelDet_silverQSeries_add_three_zero, neg_one_pow_mul_self]
  · rw [hankelDet_silverQSeries_two, hankelDet_silverQSeries_one, neg_one_pow_mod_twelve]
    have hm := vec_shift_three (u := ![1, 0, 0, -1, 0, 1, -1, -1, 1, 1, -1, 0])
      (w := ![1, 1, 0, -1, 0, 0, -1, 0, 1, 1, -1, -1]) (by decide) n
    rw [← hm, neg_one_pow_mul_self]
  · rw [hankelDet_silverQSeries_add_three_two, neg_one_pow_mul_self]
/-- Rational `zpow` contiguity identity
$\Delta_n^{(\ell + 1)}(S) = (-1)^{n - 1} \Delta_{n + 3}^{(\ell)}(S)$ for `ℓ < 3`. -/
theorem hankelDet_silverQSeries_succ_shift_rat {ℓ : ℕ} (hℓ : ℓ < 3) (n : ℕ) :
    ((hankelDet silverQSeries n (ℓ + 1) : ℤ) : ℚ) =
      (-1 : ℚ) ^ ((n : ℤ) - 1) * ((hankelDet silverQSeries (n + 3) ℓ : ℤ) : ℚ) := by
  have h := congrArg (Int.cast (R := ℚ)) (hankelDet_silverQSeries_succ_shift hℓ n)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at h; rw [h]; congr 1
  rw [← zpow_natCast, show ((n + 1 : ℕ) : ℤ) = ((n : ℤ) - 1) + 2 by omega,
    zpow_add₀ (by norm_num)]; norm_num

private noncomputable def s4Rat : ℚ⟦X⟧ := (silverShift 4).map (Int.castRingHom ℚ)
private lemma s4Rat_quadratic : X ^ 5 * s4Rat ^ 2 + (1 + 2 * X ^ 2 - X ^ 3) * s4Rat - 1 = 0 := by
  have hm := congrArg (PowerSeries.map (Int.castRingHom ℚ)) silverShift_four_quadratic
  simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, map_ofNat] at hm
  change X ^ 5 * s4Rat ^ 2 + (1 + 2 * X ^ 2 - X ^ 3) * s4Rat = 1 at hm; linear_combination hm
private noncomputable def s4P : ℕ → ℚ⟦X⟧
  | 1 => X - 2 | 2 | 6 => X ^ 2 + 2 * X - 1 | 3 | 5 => -2 * X ^ 2 - 8 | 4 => X ^ 2 + 3 * X + 1
  | 7 => 2 * X - 4 | _ => 0
private noncomputable def s4Q : ℕ → ℚ⟦X⟧
  | 0 => 1 | 1 | 8 => -X ^ 3 | 2 | 4 | 6 => -4 * X ^ 3 | 3 | 5 | 7 => -2 * X ^ 3 | _ => -1
private noncomputable def s4R : ℕ → ℚ⟦X⟧
  | 2 => 4 - 2 * X + 2 * X ^ 3 | 3 => 2 - 3 * X - X ^ 3 | 4 => 4 + 6 * X + 2 * X ^ 2 + 2 * X ^ 3
  | 5 => 2 + 3 * X + X ^ 2 + X ^ 3 | 6 => 4 - 6 * X - 2 * X ^ 3 | 7 => 2 - X + X ^ 3 | _ => 1
private def s4V : ℕ → ℚ
  | 0 => 1 | 1 | 7 => -2 | 2 | 6 => -1 / 4 | 3 | 5 => -4 | 4 => 1 / 4 | _ => -1
private def s4K : ℕ → ℕ | 8 => 3 | _ => 0
private noncomputable def s4U : ℕ → ℚ[X]
  | 1 | 6 => Polynomial.C (1 / 2 : ℚ) | 2 | 5 => Polynomial.C (3 / 2 : ℚ)
  | 3 | 4 => Polynomial.C (-3 / 2 : ℚ) | 8 => 2 * Polynomial.X - Polynomial.X ^ 2 | _ => 0
private noncomputable def s4TwoU : ℕ → ℚ⟦X⟧
  | 1 | 6 => 1 | 2 | 5 => 3 | 3 | 4 => -3 | 8 => 4 * X - 2 * X ^ 2 | _ => 0
private noncomputable def s4FourV : ℕ → ℚ⟦X⟧
  | 0 => 4 | 1 | 7 => -8 | 2 | 6 => -1 | 3 | 5 => -16 | 4 => 1 | _ => -4
private noncomputable def s4H (j : ℕ) : ℚ⟦X⟧ := (s4P j + s4Q j * s4Rat) * Ring.inverse (s4R j)
private lemma s4_mobius_step {N₀ R₀ N₁ R₁ : ℚ⟦X⟧} {v : ℚ} {k : ℕ} {U : ℚ[X]}
    (hR₀ : IsUnit (constantCoeff R₀)) (hR₁ : IsUnit (constantCoeff R₁))
    (hrel : N₀ * ((1 + X * (U : ℚ⟦X⟧)) * R₁ - X ^ (k + 2) * N₁) = C v * X ^ k * R₀ * R₁) :
    N₀ * Ring.inverse R₀ = C v * (X ^ k * Ring.inverse
      (1 + X * (U : ℚ⟦X⟧) - X ^ (k + 2) * (N₁ * Ring.inverse R₁))) := by
  have hu₀ := PowerSeries.isUnit_iff_constantCoeff.mpr hR₀
  have hu₁ := PowerSeries.isUnit_iff_constantCoeff.mpr hR₁
  set D : ℚ⟦X⟧ := 1 + X * (U : ℚ⟦X⟧) - X ^ (k + 2) * (N₁ * Ring.inverse R₁)
  have huD : IsUnit D := PowerSeries.isUnit_iff_constantCoeff.mpr
    (by simp [D, cc_X_pow_sr (by omega : 1 ≤ k + 2)])
  have hDeq : D = ((1 + X * (U : ℚ⟦X⟧)) * R₁ - X ^ (k + 2) * N₁) * Ring.inverse R₁ := by
    dsimp [D]; linear_combination -(1 + X * (U : ℚ⟦X⟧)) * Ring.mul_inverse_cancel R₁ hu₁
  have hHD : (N₀ * Ring.inverse R₀) * D = C v * X ^ k := by
    calc (N₀ * Ring.inverse R₀) * D
        = (N₀ * ((1 + X * (U : ℚ⟦X⟧)) * R₁ - X ^ (k + 2) * N₁)) *
            Ring.inverse R₀ * Ring.inverse R₁ := by rw [hDeq]; ring
      _ = C v * X ^ k * (R₀ * Ring.inverse R₀) * (R₁ * Ring.inverse R₁) := by rw [hrel]; ring
      _ = C v * X ^ k := by
        rw [Ring.mul_inverse_cancel R₀ hu₀, Ring.mul_inverse_cancel R₁ hu₁]; ring
  calc N₀ * Ring.inverse R₀ = ((N₀ * Ring.inverse R₀) * D) * Ring.inverse D := by
        rw [mul_assoc, Ring.mul_inverse_cancel D huD, mul_one]
    _ = C v * (X ^ k * Ring.inverse D) := by rw [hHD, mul_assoc]
private lemma s4_step {j : ℕ} (hj : j < 9) :
    s4H j = C (s4V j) * (X ^ s4K j *
      Ring.inverse (1 + X * (s4U j : ℚ⟦X⟧) - X ^ (s4K j + 2) * s4H (j + 1))) := by
  have huR (m : ℕ) : IsUnit (constantCoeff (s4R m)) := by
    rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
      (m ≠ 2 ∧ m ≠ 3 ∧ m ≠ 4 ∧ m ≠ 5 ∧ m ≠ 6 ∧ m ≠ 7)) with
      rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _, _, _, _, _⟩
    · simp [s4R, map_ofNat]
    · simp [s4R, map_ofNat]
    · simp [s4R, map_ofNat]
    · simp [s4R, map_ofNat]
    · simp [s4R, map_ofNat]
    · simp [s4R, map_ofNat]
    · rw [show s4R m = 1 by simp [s4R]]; simp
  refine s4_mobius_step (huR j) (huR (j + 1)) ?_
  have h4 : IsUnit (4 : ℚ⟦X⟧) := isUnit_iff_exists_inv.mpr
    ⟨C (1 / 4 : ℚ), by rw [← map_ofNat C 4, ← map_mul]; norm_num⟩
  refine h4.mul_left_cancel ?_
  have h2U : 2 * (1 + X * (s4U j : ℚ⟦X⟧)) = 2 + X * s4TwoU j := by
    have hc (q : ℚ) : (2 : ℚ⟦X⟧) * C q = C (2 * q) := by rw [← map_ofNat C 2, ← map_mul]
    have c2 : ((2 : ℚ[X]) : ℚ⟦X⟧) = 2 := by
      rw [show (2 : ℚ[X]) = 1 + 1 by norm_num, Polynomial.coe_add, Polynomial.coe_one]; norm_num
    rw [show 2 * (1 + X * (s4U j : ℚ⟦X⟧)) = 2 + X * (2 * (s4U j : ℚ⟦X⟧)) by ring]; congr 2
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [s4U, s4TwoU] <;> push_cast
    · ring
    · rw [hc]; norm_num
    · rw [hc]; norm_num; exact map_ofNat C 3
    · rw [hc]; norm_num; simp [map_ofNat]
    · rw [hc]; norm_num; simp [map_ofNat]
    · rw [hc]; norm_num; exact map_ofNat C 3
    · rw [hc]; norm_num
    · ring
    · rw [c2]; ring
  have h4V : 4 * (C (s4V j) : ℚ⟦X⟧) = s4FourV j := by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [s4V, s4FourV] <;>
      rw [← map_ofNat C 4, ← map_mul] <;> norm_num <;> simp [map_ofNat]
  rw [show 4 * ((s4P j + s4Q j * s4Rat) * ((1 + X * (s4U j : ℚ⟦X⟧)) * s4R (j + 1) -
        X ^ (s4K j + 2) * (s4P (j + 1) + s4Q (j + 1) * s4Rat))) =
      (s4P j + s4Q j * s4Rat) * (2 * (2 * (1 + X * (s4U j : ℚ⟦X⟧))) * s4R (j + 1) -
        4 * X ^ (s4K j + 2) * (s4P (j + 1) + s4Q (j + 1) * s4Rat)) by ring, h2U,
    show 4 * (C (s4V j) * X ^ s4K j * s4R j * s4R (j + 1)) =
      (4 * C (s4V j)) * X ^ s4K j * s4R j * s4R (j + 1) by ring, h4V]
  have hQ4 := s4Rat_quadratic
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp [s4P, s4Q, s4R, s4K, s4TwoU, s4FourV] <;> simp only [pow_zero] <;>
    first
      | linear_combination 4 * hQ4 | linear_combination -16 * X ^ 3 * hQ4
      | linear_combination -32 * X ^ 3 * hQ4 | linear_combination -8 * X ^ 3 * hQ4
      | linear_combination -4 * X ^ 3 * hQ4
/-- Period-`12` evaluation of the fourth shifted Hankel sequence $\Delta_n^{(4)}(S)$:
`1, 1, -2, -1, 2, -1, -2, 1, 1, 0, 0, 0, ...`. -/
theorem hankelDet_silverQSeries_four (n : ℕ) : hankelDet silverQSeries n 4 =
    (![1, 1, -2, -1, 2, -1, -2, 1, 1, 0, 0, 0] : Fin 12 → ℤ) ⟨n % 12, Nat.mod_lt n (by omega)⟩ := by
  have hcast (m : ℕ) : ((hankelDet silverQSeries m 4 : ℤ) : ℚ) = hankelDet (s4H 0) m 0 := by
    rw [show s4H 0 = s4Rat by simp [s4H, s4P, s4Q, s4R], ← zero_add 4,
      ← hankelDet_silverShift 4 m 0]
    exact PowerSeries.map_hankelDet (Int.castRingHom ℚ) (silverShift 4) m 0
  have hU4 : ∀ j < 9, ∀ d, s4K j + 1 ≤ d → (s4U j).coeff d = 0 := fun j hj d hd ↦ by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨
        j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [s4K, s4U] at hd ⊢ <;>
      try rw [Polynomial.coeff_C, ite_eq_right (by omega : d ≠ 0)]
    · simp
    · simp
    · rw [Polynomial.coeff_sub, show (2 : ℚ[X]) = Polynomial.C 2 from (map_ofNat _ 2).symm,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow,
        ite_eq_right (by omega : 1 ≠ d), ite_eq_right (by omega : d ≠ 2)]; norm_num
  have hper_rat (m : ℕ) : hankelDet (s4H 0) (m + 12) 0 = hankelDet (s4H 0) m 0 := by
    have hc := hankelDet_chain hU4 (fun _ hj ↦ s4_step hj) 9 0 m le_rfl
    have h9 : s4H (0 + 9) = -s4H 0 := by simp [s4H, s4P, s4Q, s4R]
    rw [show chainShift s4K 0 9 = 12 by decide,
      show chainProd s4V 0 9 = -1 by norm_num [chainProd, s4V],
      show chainSign0 s4V s4K 0 9 = 1 by norm_num [chainSign0, chainShift, s4V, s4K], h9,
      PowerSeries.hankelDet_neg, mul_one, neg_one_pow_mul_self] at hc
    exact hc
  refine eval_period_twelve (fun m ↦ hankelDet silverQSeries m 4)
    (fun m ↦ by exact_mod_cast (hcast (m + 12)).trans ((hper_rat m).trans (hcast m).symm))
    ![1, 1, -2, -1, 2, -1, -2, 1, 1, 0, 0, 0] (fun r ↦ ?_) n
  suffices hq : hankelDet (s4H 0) r 0 =
      ((![1, 1, -2, -1, 2, -1, -2, 1, 1, 0, 0, 0] : Fin 12 → ℤ) r : ℚ) by
    exact_mod_cast (hcast r).trans hq
  rw [hankelDet_eq_evalChain hU4 (fun _ hj ↦ s4_step hj) 9 0 r.1 le_rfl
    (by rw [show chainShift s4K 0 9 = 12 by decide]; exact r.2)]
  fin_cases r <;> norm_num [evalChain, s4V, s4K]
/-- `12`-periodicity $\Delta_{n + 12}^{(4)}(S) = \Delta_n^{(4)}(S)$ of the fourth shifted row. -/
theorem hankelDet_silverQSeries_add_twelve_four (n : ℕ) :
    hankelDet silverQSeries (n + 12) 4 = hankelDet silverQSeries n 4 := by
  simp [hankelDet_silverQSeries_four, Nat.add_mod_right]

/-! ### Subsections 1.4 and 4.5(b): Somos-6 Recurrence and Periodic Initial-Value Recovery -/

private lemma vec_somos6 {v : Fin 12 → ℤ}
    (h : ∀ r : Fin 12,
      v ⟨(r + 6) % 12, Nat.mod_lt _ (by omega)⟩ * v r =
        v ⟨(r + 5) % 12, Nat.mod_lt _ (by omega)⟩ * v ⟨(r + 1) % 12, Nat.mod_lt _ (by omega)⟩ -
          v ⟨(r + 3) % 12, Nat.mod_lt _ (by omega)⟩ ^ 2) (n : ℕ) :
    v ⟨(n + 6) % 12, Nat.mod_lt _ (by omega)⟩ * v ⟨n % 12, Nat.mod_lt _ (by omega)⟩ =
      v ⟨(n + 5) % 12, Nat.mod_lt _ (by omega)⟩ * v ⟨(n + 1) % 12, Nat.mod_lt _ (by omega)⟩ -
        v ⟨(n + 3) % 12, Nat.mod_lt _ (by omega)⟩ ^ 2 := by
  simpa only [Nat.add_mod n _ 12] using h ⟨n % 12, Nat.mod_lt n (by omega)⟩
/-- Shifted Hankel determinants $\Delta_n^{(\ell)}(S)$ (`ℓ < 4`) satisfy Somos-`6`. -/
theorem hankelDet_silverQSeries_somos6 {ℓ : ℕ} (hℓ : ℓ < 4) (n : ℕ) :
    hankelDet silverQSeries (n + 6) ℓ * hankelDet silverQSeries n ℓ =
      hankelDet silverQSeries (n + 5) ℓ * hankelDet silverQSeries (n + 1) ℓ -
        hankelDet silverQSeries (n + 3) ℓ ^ 2 := by
  rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3) with rfl | rfl | rfl | rfl <;>
    simp only [hankelDet_silverQSeries_zero, hankelDet_silverQSeries_one,
      hankelDet_silverQSeries_two, hankelDet_silverQSeries_three] <;>
    exact vec_somos6 (by decide) n
/-- Sharpness of `ℓ < 4`: $\Delta_n^{(4)}(S)$ fails Somos-`6` at `n = 1`. -/
theorem hankelDet_silverQSeries_four_not_somos6 :
    hankelDet silverQSeries 7 4 * hankelDet silverQSeries 1 4 ≠
      hankelDet silverQSeries 6 4 * hankelDet silverQSeries 2 4 -
        hankelDet silverQSeries 4 4 ^ 2 := by
  simp only [hankelDet_silverQSeries_four]; decide
private lemma unique_somos6 {a : ℕ → ℤ} {ℓ : ℕ} {v : Fin 12 → ℤ}
    (hv : ∀ m, hankelDet silverQSeries m ℓ = v ⟨m % 12, Nat.mod_lt m (by omega)⟩)
    (hper : ∀ n, a (n + 12) = a n)
    (hsomos : ∀ n, a (n + 6) * a n = a (n + 5) * a (n + 1) - a (n + 3) ^ 2)
    (hinit : ∀ m < 6, a m = hankelDet silverQSeries m ℓ)
    (hrest : (∀ n, a ((n + 6) % 12) * a (n % 12) =
        a ((n + 5) % 12) * a ((n + 1) % 12) - a ((n + 3) % 12) ^ 2) →
      a 0 = v 0 → a 1 = v 1 → a 2 = v 2 → a 3 = v 3 → a 4 = v 4 → a 5 = v 5 →
      a 6 = v 6 ∧ a 7 = v 7 ∧ a 8 = v 8 ∧ a 9 = v 9 ∧ a 10 = v 10 ∧ a 11 = v 11) (n : ℕ) :
    a n = hankelDet silverQSeries n ℓ := by
  have hs (m : ℕ) : a ((m + 6) % 12) * a (m % 12) =
      a ((m + 5) % 12) * a ((m + 1) % 12) - a ((m + 3) % 12) ^ 2 := by
    simp only [← mod12_eq hper]; exact hsomos m
  have hi (m : Fin 6) : a m.1 = v ⟨m.1, by omega⟩ := by
    simpa [hv, Nat.mod_eq_of_lt (by omega : m.1 < 12)] using hinit m.1 m.2
  obtain ⟨h6, h7, h8, h9, h10, h11⟩ := hrest hs (hi 0) (hi 1) (hi 2) (hi 3) (hi 4) (hi 5)
  have h0 := hi 0; have h1 := hi 1; have h2 := hi 2
  have h3 := hi 3; have h4 := hi 4; have h5 := hi 5
  rw [hv]; exact eval_period_twelve a hper v (fun r ↦ by fin_cases r <;> assumption) n
private lemma counterexample_somos6 {ℓ : ℕ} {u v : Fin 12 → ℤ}
    (hv : ∀ m, hankelDet silverQSeries m ℓ = v ⟨m % 12, Nat.mod_lt m (by omega)⟩)
    (hmem : ∀ r : Fin 12, u r ∈ ({-1, 0, 1} : Set ℤ))
    (hs6 : ∀ r : Fin 12, u ⟨(r + 6) % 12, Nat.mod_lt _ (by omega)⟩ * u r =
      u ⟨(r + 5) % 12, Nat.mod_lt _ (by omega)⟩ * u ⟨(r + 1) % 12, Nat.mod_lt _ (by omega)⟩ -
        u ⟨(r + 3) % 12, Nat.mod_lt _ (by omega)⟩ ^ 2)
    (h8 : ∀ r : Fin 8, u ⟨r.1 % 12, Nat.mod_lt _ (by omega)⟩ =
      v ⟨r.1 % 12, Nat.mod_lt _ (by omega)⟩) (hne : u 8 ≠ v 8) :
    let a : ℕ → ℤ := fun n ↦ u ⟨n % 12, Nat.mod_lt n (by omega)⟩
    (∀ n, a (n + 12) = a n) ∧ (∀ n, a n ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ n, a (n + 6) * a n = a (n + 5) * a (n + 1) - a (n + 3) ^ 2) ∧
      (∀ m < 8, a m = hankelDet silverQSeries m ℓ) ∧ a 8 ≠ hankelDet silverQSeries 8 ℓ :=
  ⟨fun _ ↦ by simp [Nat.add_mod_right], fun _ ↦ hmem _, vec_somos6 hs6,
    fun m hm ↦ by rw [hv]; exact h8 ⟨m, hm⟩, by rw [hv]; exact hne⟩
/-- Uniqueness of $\Delta_n(S)$ among `12`-periodic Somos-`6` sequences from `n < 6`. -/
theorem eq_hankelDet_silverQSeries_zero_of_somos6 {a : ℕ → ℤ} (hper : ∀ n, a (n + 12) = a n)
    (hsomos : ∀ n, a (n + 6) * a n = a (n + 5) * a (n + 1) - a (n + 3) ^ 2)
    (hinit : ∀ m < 6, a m = hankelDet silverQSeries m 0) (n : ℕ) :
    a n = hankelDet silverQSeries n 0 :=
  unique_somos6 hankelDet_silverQSeries_zero hper hsomos hinit (fun hs h0 h1 h2 h3 h4 h5 ↦ by
    dsimp at h0 h1 h2 h3 h4 h5 ⊢
    have h6 : a 6 = -1 := by have h := hs 0; dsimp at h; rw [h0, h1, h3, h5] at h; linarith
    have h7 : a 7 = 0 := by have h := hs 1; dsimp at h; rw [h1, h2, h4, h6] at h; linarith
    have h8 : a 8 = 0 := by have h := hs 2; dsimp at h; rw [h2, h3, h5, h7] at h; linarith
    have h9 : a 9 = 1 := by have h := hs 3; dsimp at h; rw [h3, h4, h6, h8] at h; linarith
    have h10 : a 10 = 0 := by have h := hs 4; dsimp at h; rw [h4, h5, h7, h9] at h; linarith
    have h11 : a 11 = -1 := by have h := hs 10; dsimp at h; rw [h4, h3, h1, h10] at h; linarith
    exact ⟨h6, h7, h8, h9, h10, h11⟩) n
/-- Uniqueness of $\Delta_n^{(3)}(S)$ among `12`-periodic Somos-`6` sequences from `n < 6`. -/
theorem eq_hankelDet_silverQSeries_three_of_somos6 {a : ℕ → ℤ} (hper : ∀ n, a (n + 12) = a n)
    (hsomos : ∀ n, a (n + 6) * a n = a (n + 5) * a (n + 1) - a (n + 3) ^ 2)
    (hinit : ∀ m < 6, a m = hankelDet silverQSeries m 3) (n : ℕ) :
    a n = hankelDet silverQSeries n 3 :=
  unique_somos6 hankelDet_silverQSeries_three hper hsomos hinit (fun hs h0 h1 h2 h3 h4 h5 ↦ by
    dsimp at h0 h1 h2 h3 h4 h5 ⊢
    have h6 : a 6 = -1 := by have h := hs 0; dsimp at h; rw [h0, h1, h3, h5] at h; linarith
    have h11 : a 11 = 0 := by have h := hs 11; dsimp at h; rw [h5, h4, h0, h2] at h; linarith
    have h10 : a 10 = 0 := by have h := hs 10; dsimp at h; rw [h4, h3, h1, h11] at h; linarith
    have h9 : a 9 = 1 := by have h := hs 9; dsimp at h; rw [h3, h2, h0, h10] at h; linarith
    have h8 : a 8 = 0 := by have h := hs 7; dsimp at h; rw [h1, h0, h10] at h; linarith
    have h7 : a 7 = -1 := by have h := hs 2; dsimp at h; rw [h2, h3, h5, h8] at h; linarith
    exact ⟨h6, h7, h8, h9, h10, h11⟩) n
/-- Counterexample for `ℓ = 1`: a `12`-periodic `{-1, 0, 1}`-valued Somos-`6` sequence agreeing
with $\Delta_n^{(1)}(S)$ for all `m < 8` yet differing at `n = 8`. -/
theorem somos6_silver_one_nonunique_counterexample :
    let a : ℕ → ℤ := fun n ↦
      (![1, 1, 0, -1, 0, 0, -1, 0, 0, 1, 0, -1] : Fin 12 → ℤ) ⟨n % 12, Nat.mod_lt n (by omega)⟩
    (∀ n, a (n + 12) = a n) ∧ (∀ n, a n ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ n, a (n + 6) * a n = a (n + 5) * a (n + 1) - a (n + 3) ^ 2) ∧
      (∀ m < 8, a m = hankelDet silverQSeries m 1) ∧ a 8 ≠ hankelDet silverQSeries 8 1 :=
  counterexample_somos6 hankelDet_silverQSeries_one (by decide) (by decide) (by decide) (by decide)
/-- Repaired uniqueness for `ℓ = 1`: adding `a 8 = 1` uniquely recovers $\Delta_n^{(1)}(S)$. -/
theorem eq_hankelDet_silverQSeries_one_of_somos6 {a : ℕ → ℤ} (hper : ∀ n, a (n + 12) = a n)
    (hsomos : ∀ n, a (n + 6) * a n = a (n + 5) * a (n + 1) - a (n + 3) ^ 2)
    (hinit : ∀ m < 6, a m = hankelDet silverQSeries m 1) (ha8 : a 8 = 1) (n : ℕ) :
    a n = hankelDet silverQSeries n 1 :=
  unique_somos6 hankelDet_silverQSeries_one hper hsomos hinit (fun hs h0 h1 h2 h3 h4 h5 ↦ by
    dsimp at h0 h1 h2 h3 h4 h5 ⊢
    have h6 : a 6 = -1 := by have h := hs 0; dsimp at h; rw [h0, h1, h3, h5] at h; linarith
    have h7 : a 7 = 0 := by have h := hs 1; dsimp at h; rw [h1, h2, h4, h6] at h; linarith
    have h9 : a 9 = 1 := by have h := hs 3; dsimp at h; rw [h3, h4, h6, ha8] at h; linarith
    have h10 : a 10 = -1 := by have h := hs 5; dsimp at h; rw [h5, h6, ha8] at h; linarith
    have h11 : a 11 = -1 := by have h := hs 10; dsimp at h; rw [h4, h3, h1, h10] at h; linarith
    exact ⟨h6, h7, ha8, h9, h10, h11⟩) n
/-- Counterexample for `ℓ = 2`: a `12`-periodic `{-1, 0, 1}`-valued Somos-`6` sequence agreeing
with $\Delta_n^{(2)}(S)$ for all `m < 8` yet differing at `n = 8`. -/
theorem somos6_silver_two_nonunique_counterexample :
    let a : ℕ → ℤ := fun n ↦
      (![1, 0, 0, -1, 0, 1, -1, -1, 0, 1, 0, 0] : Fin 12 → ℤ) ⟨n % 12, Nat.mod_lt n (by omega)⟩
    (∀ n, a (n + 12) = a n) ∧ (∀ n, a n ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ n, a (n + 6) * a n = a (n + 5) * a (n + 1) - a (n + 3) ^ 2) ∧
      (∀ m < 8, a m = hankelDet silverQSeries m 2) ∧ a 8 ≠ hankelDet silverQSeries 8 2 :=
  counterexample_somos6 hankelDet_silverQSeries_two (by decide) (by decide) (by decide) (by decide)
/-- Repaired uniqueness for `ℓ = 2`: adding `a 8 = 1` uniquely recovers $\Delta_n^{(2)}(S)$. -/
theorem eq_hankelDet_silverQSeries_two_of_somos6 {a : ℕ → ℤ} (hper : ∀ n, a (n + 12) = a n)
    (hsomos : ∀ n, a (n + 6) * a n = a (n + 5) * a (n + 1) - a (n + 3) ^ 2)
    (hinit : ∀ m < 6, a m = hankelDet silverQSeries m 2) (ha8 : a 8 = 1) (n : ℕ) :
    a n = hankelDet silverQSeries n 2 :=
  unique_somos6 hankelDet_silverQSeries_two hper hsomos hinit (fun hs h0 h1 h2 h3 h4 h5 ↦ by
    dsimp at h0 h1 h2 h3 h4 h5 ⊢
    have h6 : a 6 = -1 := by have h := hs 0; dsimp at h; rw [h0, h1, h3, h5] at h; linarith
    have h7 : a 7 = -1 := by have h := hs 2; dsimp at h; rw [h2, h3, h5, ha8] at h; linarith
    have h9 : a 9 = 1 := by have h := hs 3; dsimp at h; rw [h3, h4, h6, ha8] at h; linarith
    have h11 : a 11 = 0 := by have h := hs 11; dsimp at h; rw [h5, h4, h0, h2] at h; linarith
    have h10 : a 10 = -1 := by have h := hs 5; dsimp at h; rw [h5, h6, ha8, h11] at h; linarith
    exact ⟨h6, h7, ha8, h9, h10, h11⟩) n

/-! ### Subsections 5.1 and 5.2: $2$-Periodic J-Fraction and $7$-Glide-Periodic C-Fraction -/

/-- Admissibility of the `2`-periodic J-fraction parameters for `1 - silverShift 2`. -/
theorem isAdmissibleJFraction_one_sub_silverShift_two :
    PowerSeries.IsAdmissibleJFraction (fun i ↦ if i % 2 = 0 then 2 else 3)
      (fun i ↦ if i % 2 = 0 then (0 : ℤ[X]) else Polynomial.X) := by
  rw [PowerSeries.isAdmissibleJFraction_def]
  refine ⟨fun i ↦ by by_cases h : i % 2 = 0 <;> simp [h], fun i d hd ↦ ?_⟩
  by_cases h : i % 2 = 0
  · simp [h]
  · simp only [h, ↓reduceIte] at hd ⊢; rw [Polynomial.coeff_X, ite_eq_right (by omega : 1 ≠ d)]
/-- `2`-periodic J-fraction expansion of `1 - silverShift 2`. -/
theorem one_sub_silverShift_two_eq_jFraction :
    1 - silverShift 2 =
      genJFraction (fun i ↦ if i = 0 then 1 else if i % 2 = 1 then -1 else 1)
        (fun i ↦ if i % 2 = 0 then 2 else 3) (fun i ↦ if i % 2 = 0 then 0 else Polynomial.X) := by
  set W : ℤ⟦X⟧ := 1 - silverShift 2; set D₁ : ℤ⟦X⟧ := 1 + X ^ 2 - X ^ 3 * W
  have hD₁ : IsUnit D₁ := isUnit_of_cc_one_sr
    (by simp [D₁, cc_X_pow_sr (by omega : 1 ≤ 2), cc_X_pow_sr (by omega : 1 ≤ 3)])
  have hW : W = Ring.inverse (1 + X ^ 2 * Ring.inverse D₁) := by
    refine eq_ringInv_of_mul_one_sr ?_
    have hWD : W * (D₁ + X ^ 2) = D₁ := by
      dsimp [W, D₁]; linear_combination -silverShift_two_quadratic
    calc W * (1 + X ^ 2 * Ring.inverse D₁)
        = (W * (D₁ + X ^ 2)) * Ring.inverse D₁ + W * (1 - D₁ * Ring.inverse D₁) := by ring
      _ = 1 := by rw [hWD, Ring.mul_inverse_cancel D₁ hD₁]; ring
  let b : ℕ → ℤ := fun i ↦ if i = 0 then 1 else if i % 2 = 1 then -1 else 1
  let p : ℕ → ℕ := fun i ↦ if i % 2 = 0 then 2 else 3
  let A : ℕ → ℤ[X] := fun i ↦ if i % 2 = 0 then 0 else Polynomial.X
  let a : ℕ → ℤ⟦X⟧ := fun i ↦ if i = 0 then 0 else 1 + X * (A (i - 1) : ℤ⟦X⟧)
  let β : ℕ → ℤ⟦X⟧ := fun i ↦ if i = 0 then C (b 0) else -C (b i) * X ^ p (i - 1)
  let g : ℕ → ℤ⟦X⟧ := fun j ↦ if j = 0 then W else if j = 2 then D₁ else 1 + X ^ 2 * Ring.inverse D₁
  rw [PowerSeries.genJFraction_def]; change g 0 = cfLimit a β
  refine PowerSeries.eq_cfLimit_of_periodic_shift_succ (p := 2) (by omega) (fun j ↦ by simp [a])
    (fun j ↦ by
      dsimp [β]; rw [map_mul, cc_X_pow_sr (isAdmissibleJFraction_one_sub_silverShift_two.1 j),
        mul_zero])
    (fun j ↦ by simp [a, A, show j + 1 + 2 - 1 = j + 2 by omega, Nat.add_mod_right])
    (fun j ↦ by
      simp only [β, b, p, show j + 1 + 2 ≠ 0 by omega, Nat.succ_ne_zero, ↓reduceIte,
        show j + 1 + 2 - 1 = j + 2 by omega, Nat.add_sub_cancel]; simp [Nat.add_mod_right])
    (fun j hj ↦ ?_) (by simp [g])
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simp [g, a, β, b, hW]
  · simp [g, a, β, b, p, A]
  · simp [g, a, β, b, p, A, ← hW, D₁]; ring_nf
/-- Scalar numerator sequence of the `13`-periodic C-fraction of $X^3 S^{(2)}(X)$ over `ℚ`. -/
def silverGlideB (i : ℕ) : ℚ := if i = 0 then 1 else
  -((![2, 1 / 2, -(1 / 2), 2, -2, 1 / 2, 1 / 2, -2, 2, -(1 / 2), 1 / 2, 2, 1] : Fin 13 → ℚ)
    ⟨(i - 1) % 13, Nat.mod_lt _ (by omega)⟩)
/-- Definitional unfolding of `silverGlideB`. -/
theorem silverGlideB_def (i : ℕ) : silverGlideB i = if i = 0 then 1 else
    -((![2, 1 / 2, -(1 / 2), 2, -2, 1 / 2, 1 / 2, -2, 2, -(1 / 2), 1 / 2, 2, 1] : Fin 13 → ℚ)
      ⟨(i - 1) % 13, Nat.mod_lt _ (by omega)⟩) := by rfl
/-- Exponent sequence of the `13`-periodic C-fraction of $X^3 S^{(2)}(X)$. -/
def silverGlideP (i : ℕ) : ℕ :=
  (![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 5] : Fin 13 → ℕ) ⟨i % 13, Nat.mod_lt _ (by omega)⟩
/-- Definitional unfolding of `silverGlideP`. -/
theorem silverGlideP_def (i : ℕ) : silverGlideP i =
    (![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 5] : Fin 13 → ℕ) ⟨i % 13, Nat.mod_lt _ (by omega)⟩ :=
  by rfl
@[simp, grind =] theorem silverGlideB_succ_add_thirteen (i : ℕ) :
    silverGlideB (i + 1 + 13) = silverGlideB (i + 1) := by
  simp only [silverGlideB_def, show i + 1 + 13 ≠ 0 by omega, Nat.succ_ne_zero, ↓reduceIte,
    show i + 1 + 13 - 1 = i + 13 by omega, Nat.add_sub_cancel]; simp [Nat.add_mod_right]
@[simp, grind =] theorem silverGlideP_add_thirteen (i : ℕ) :
    silverGlideP (i + 13) = silverGlideP i := by simp [silverGlideP_def, Nat.add_mod_right]
/-- `7`-glide-periodicity (order reversal of the first seven partial numerators) of
`(silverGlideB, silverGlideP)`. -/
theorem silverGlide_seven_glide_periodic (k : Fin 7) :
    let num : ℕ → ℚ × ℕ := fun i ↦ if i = 0 then (1, 5) else (-silverGlideB i, silverGlideP (i - 1))
    num (7 + k.1) = (![(1 / 2, 1), (-2, 1), (2, 1), (-(1 / 2), 1), (1 / 2, 1), (2, 2), (1, 5)] :
        Fin 7 → ℚ × ℕ) k ∧ num (7 + k.1) = num (6 - k.1) := by
  refine ⟨?_, ?_⟩ <;> fin_cases k <;> ext <;> norm_num [silverGlideB_def, silverGlideP_def]
private lemma rat_cfrac_step_int {N D N' D' : ℚ⟦X⟧} (vn vd : ℤ) (p : ℕ) {idx : ℕ}
    (hb : -silverGlideB (idx + 1) = (vn : ℚ) / vd) (hp : silverGlideP idx = p) (hvd : (vd : ℚ) ≠ 0)
    (hD : constantCoeff D ≠ 0) (hD' : constantCoeff D' ≠ 0) (hE : constantCoeff (D' + N') ≠ 0)
    (hId : (vd : ℚ⟦X⟧) * N * (D' + N') = (vn : ℚ⟦X⟧) * X ^ p * D * D') :
    1 + N * Ring.inverse D =
      1 + -C (silverGlideB (idx + 1)) * X ^ silverGlideP idx *
        Ring.inverse (1 + N' * Ring.inverse D') := by
  have huD := isUnit_rat_ps hD; have huD' := isUnit_rat_ps hD'; have huE := isUnit_rat_ps hE
  have hinv : Ring.inverse (1 + N' * Ring.inverse D') = D' * Ring.inverse (D' + N') :=
    (eq_ringInv_of_mul_one_sr (by
      calc (D' * Ring.inverse (D' + N')) * (1 + N' * Ring.inverse D')
          = (D' + N' * (D' * Ring.inverse D')) * Ring.inverse (D' + N') := by ring
        _ = 1 := by
          rw [Ring.mul_inverse_cancel D' huD', mul_one,
            Ring.mul_inverse_cancel (D' + N') huE])).symm
  rw [show -C (silverGlideB (idx + 1)) = C ((vn : ℚ) / vd) by rw [← map_neg, hb], hp, hinv]
  refine congrArg (1 + ·) (eq_of_C_mul_eq_sr hvd ?_)
  have hCv : C (vd : ℚ) * C ((vn : ℚ) / vd) = vn := by
    rw [← map_mul, mul_div_cancel₀ _ hvd, map_intCast]
  calc C (vd : ℚ) * (N * Ring.inverse D)
      = ((vd : ℚ⟦X⟧) * N * (D' + N')) * Ring.inverse D * Ring.inverse (D' + N') := by
        rw [map_intCast]
        linear_combination -(vd : ℚ⟦X⟧) * N * Ring.inverse D * Ring.mul_inverse_cancel (D' + N') huE
    _ = (vn : ℚ⟦X⟧) * X ^ p * (D * Ring.inverse D) * D' * Ring.inverse (D' + N') := by
        rw [hId]; ring
    _ = C (vd : ℚ) * (C ((vn : ℚ) / vd) * X ^ p * (D' * Ring.inverse (D' + N'))) := by
        rw [Ring.mul_inverse_cancel D huD, ← hCv]; ring
/-- `13`-periodic (`7`-glide-periodic) C-fraction representation of $X^3 S^{(2)}(X)$ over `ℚ⟦X⟧`. -/
theorem X_cube_mul_silverShift_two_map_eq_X_pow_five_mul_cFraction :
    X ^ 3 * (silverShift 2).map (Int.castRingHom ℚ) =
      X ^ 5 * cFraction silverGlideB silverGlideP := by
  have hY0 : constantCoeff (X ^ 3 * (silverShift 2).map (Int.castRingHom ℚ)) = 0 := by
    simp [cc_X_pow_sr (by omega : 1 ≤ 3)]
  have hY : (X ^ 3 * (silverShift 2).map (Int.castRingHom ℚ)) ^ 2 +
      (1 + 2 * X ^ 2 - X ^ 3) * (X ^ 3 * (silverShift 2).map (Int.castRingHom ℚ)) - X ^ 5 = 0 := by
    have hm := congrArg (PowerSeries.map (Int.castRingHom ℚ)) silverShift_two_quadratic
    simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, map_ofNat] at hm
    linear_combination X ^ 3 * hm
  generalize X ^ 3 * (silverShift 2).map (Int.castRingHom ℚ) = Y at hY0 hY ⊢
  let N : Fin 13 → ℚ⟦X⟧ := ![Y, -X ^ 3 + 2 * X ^ 2 + Y, -X ^ 3 + X + 2 * Y,
    -X ^ 3 + 2 * X ^ 2 - X + 2 * Y, 2 * X ^ 2 + 4 * X + 2 * Y, -X ^ 3 + X ^ 2 - 2 * X + Y,
    -X ^ 3 + X ^ 2 + X + 2 * Y, -X ^ 3 + X ^ 2 + X + 2 * Y, -2 * X ^ 3 + 2 * X ^ 2 - 4 * X + 2 * Y,
    X ^ 2 + 2 * X + Y, -X ^ 3 + 2 * X ^ 2 - X + 2 * Y, -X ^ 3 + X + 2 * Y,
    -2 * X ^ 3 + 4 * X ^ 2 + 2 * Y]
  let D : Fin 13 → ℚ⟦X⟧ := ![1, 1, 2 - X + X ^ 3, 2 + 2 * X ^ 2, 2 - 3 * X - X ^ 3, 1,
    2 + 3 * X + X ^ 2 + X ^ 3, 2 - 2 * X + 2 * X ^ 2, 2 + 3 * X + X ^ 2 + X ^ 3, 1,
    2 - 3 * X - X ^ 3, 2 + 2 * X ^ 2, 2 - X + X ^ 3]
  have hcN (r : Fin 13) : constantCoeff (N r) = 0 := by
    fin_cases r <;> simp [N, hY0, cc_X_pow_sr (by omega : 1 ≤ 2), cc_X_pow_sr (by omega : 1 ≤ 3)]
  have hcD (r : Fin 13) : constantCoeff (D r) ≠ 0 := by
    fin_cases r <;>
      simp [D, cc_X_pow_sr (by omega : 1 ≤ 2), cc_X_pow_sr (by omega : 1 ≤ 3), map_ofNat]
  have hcDN (r : Fin 13) : constantCoeff (D r + N r) ≠ 0 := by
    rw [map_add, hcN r, add_zero]; exact hcD r
  let g : ℕ → ℚ⟦X⟧ := fun j ↦ 1 + N ⟨(j + 1) % 13, Nat.mod_lt _ (by omega)⟩ *
    Ring.inverse (D ⟨(j + 1) % 13, Nat.mod_lt _ (by omega)⟩)
  have hp_pos (i : ℕ) : 1 ≤ silverGlideP i := by
    rw [silverGlideP_def]
    exact (by decide : ∀ r : Fin 13,
      1 ≤ (![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 5] : Fin 13 → ℕ) r)
      ⟨i % 13, Nat.mod_lt _ (by omega)⟩
  have hcf : g 0 =
      cfLimit (fun _ ↦ 1) (fun i ↦ -C (silverGlideB (i + 1)) * X ^ silverGlideP i) := by
    refine PowerSeries.eq_cfLimit_of_periodic_shift (p := 13) (by omega) (fun _ ↦ by simp)
      (fun k ↦ by simp [cc_X_pow_sr (hp_pos k)]) (fun _ ↦ rfl) (fun k ↦ by simp)
      (fun j hj ↦ ?_) (by simp [g])
    have step (vn vd : ℤ) (p : ℕ) {idx : ℕ} (r₁ r₂ : Fin 13)
        (hId : (vd : ℚ⟦X⟧) * N r₁ * (D r₂ + N r₂) = (vn : ℚ⟦X⟧) * X ^ p * D r₁ * D r₂)
        (hb : -silverGlideB (idx + 1) = (vn : ℚ) / vd := by rw [silverGlideB_def]; norm_num)
        (hp : silverGlideP idx = p := by rfl) (hvd : (vd : ℚ) ≠ 0 := by norm_num) :
        1 + N r₁ * Ring.inverse (D r₁) = 1 + -C (silverGlideB (idx + 1)) * X ^ silverGlideP idx *
          Ring.inverse (1 + N r₂ * Ring.inverse (D r₂)) :=
      rat_cfrac_step_int vn vd p hb hp hvd (hcD r₁) (hcD r₂) (hcDN r₂) hId
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
        j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact step 2 1 2 1 2 (by dsimp [N, D]; push_cast; linear_combination 2 * hY)
    · exact step 1 2 1 2 3 (by dsimp [N, D]; push_cast; linear_combination 8 * hY)
    · exact step (-1) 2 1 3 4 (by dsimp [N, D]; push_cast; linear_combination 8 * hY)
    · exact step 2 1 1 4 5 (by dsimp [N, D]; push_cast; linear_combination 2 * hY)
    · exact step (-2) 1 1 5 6 (by dsimp [N, D]; push_cast; linear_combination 2 * hY)
    · exact step 1 2 1 6 7 (by dsimp [N, D]; push_cast; linear_combination 8 * hY)
    · exact step 1 2 1 7 8 (by dsimp [N, D]; push_cast; linear_combination 8 * hY)
    · exact step (-2) 1 1 8 9 (by dsimp [N, D]; push_cast; linear_combination 2 * hY)
    · exact step 2 1 1 9 10 (by dsimp [N, D]; push_cast; linear_combination 2 * hY)
    · exact step (-1) 2 1 10 11 (by dsimp [N, D]; push_cast; linear_combination 8 * hY)
    · exact step 1 2 1 11 12 (by dsimp [N, D]; push_cast; linear_combination 8 * hY)
    · exact step 2 1 2 12 0 (by dsimp [N, D]; push_cast; linear_combination 2 * hY)
    · exact step 1 1 5 0 1 (by dsimp [N, D]; push_cast; linear_combination hY)
  rw [PowerSeries.cFraction_eq_mul_inv hp_pos, show silverGlideB 0 = 1 from rfl, map_one, one_mul,
    ← hcf]
  have h0 : Y * g 0 = X ^ 5 := by
    dsimp [g, N, D]; rw [Ring.inverse_one, mul_one]; linear_combination hY
  have hug0 : IsUnit (g 0) :=
    isUnit_rat_ps (by dsimp [g]; rw [map_add, map_one, map_mul, hcN 1]; simp)
  calc Y = (Y * g 0) * Ring.inverse (g 0) := by
        rw [mul_assoc, Ring.mul_inverse_cancel (g 0) hug0, mul_one]
    _ = X ^ 5 * Ring.inverse (g 0) := by rw [h0]

end Papers.arxiv_2312_17009
