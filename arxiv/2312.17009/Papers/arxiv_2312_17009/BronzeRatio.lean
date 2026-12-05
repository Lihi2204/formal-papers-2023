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
# Continued Fractions, Hankel Determinants, and Gale-Robinson Recurrences for the $q$-Bronze Ratio

Formalization of the $14$-periodic admissible H-fraction expansion of $B(q) = [y_3]_q$, the
continued-fraction identities for $B^{(1)}(q)$, the contiguity relations among
$\Delta_n^{(\ell)}(B)$ ($0 \le \ell \le 4$), the unconditional proof under standard Lean axioms of
their $24$-antiperiodicity and $\{-1, 0, 1\}$-evaluations, the fifth row $\Delta_n^{(5)}(B)$, and
the Gale-Robinson recurrence for $\ell < 5$ (`main.tex`, §§4.4–4.5).

## Main declarations

- `Papers.arxiv_2312_17009.bronzeQSeries_eq_add_bronzeShift_six`,
  `Papers.arxiv_2312_17009.bronzeShift_six_quadratic`,
  `Papers.arxiv_2312_17009.qRealShift_metallicNumber_three`: shifted gap decompositions of
  `bronzeQSeries` and quadratic functional equation of `bronzeShift 6`.
- `Papers.arxiv_2312_17009.bronzeV`, `Papers.arxiv_2312_17009.bronzeK`,
  `Papers.arxiv_2312_17009.bronzeU`,
  `Papers.arxiv_2312_17009.isHFractionAdmissible_bronzeU`,
  `Papers.arxiv_2312_17009.bronzeQSeries_eq_hFraction`: admissible $14$-periodic H-fraction of
  $B(q) = [y_3]_q$.
- `Papers.arxiv_2312_17009.bronzeShift_one_eq_flight_two`,
  `Papers.arxiv_2312_17009.bronzeShift_one_eq_flight_self`,
  `Papers.arxiv_2312_17009.bronzeShift_one_ne_unrepaired_flight_two`: continued-fraction
  identities for $B^{(1)}(q)$ and disproof of the unrepaired denominator $1 + q + q^3 B^{(2)}(q)$.
- `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_add_four_zero`,
  `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_eq_one_shift`,
  `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_add_four_one`,
  `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_one_eq_two_shift`,
  `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_add_four_two`,
  `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_add_four_three`,
  `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_shift_relations`,
  `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_contiguity`: contiguity relations among
  $\Delta_n^{(\ell)}(B)$ ($0 \le \ell \le 4$).
- `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_add_twenty_four`,
  `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_add_forty_eight`,
  `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_zero`,
  `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_one`,
  `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_two`,
  `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_three`,
  `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_four`,
  `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_mem`,
  `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_add_twenty_four_five`,
  `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_five`: $24$-antiperiodicity, explicit
  $\{-1, 0, 1\}$-evaluations ($\ell < 5$), and closed evaluation of $\Delta_n^{(5)}(B)$.
- `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_galeRobinson`,
  `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_five_not_galeRobinson`: order-$8$ three-term
  Gale-Robinson recurrence for $\ell < 5$ and sharpness failure at $\ell = 5$.

## Source correspondence

- `main.tex`:
  - Subsection 1.4 (`\label{MainCon}`, `\label{GRk}` at $k = 3$) and Subsection 4.4
    (`\label{Metal3Sec}`, L1801–1875):
    `Papers.arxiv_2312_17009.bronzeQSeries_eq_hFraction`,
    `Papers.arxiv_2312_17009.bronzeShift_one_eq_flight_two`,
    `Papers.arxiv_2312_17009.bronzeShift_one_eq_flight_self`,
    `Papers.arxiv_2312_17009.bronzeShift_one_ne_unrepaired_flight_two`,
    `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_shift_relations`,
    `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_contiguity`,
    `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_add_twenty_four`,
    `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_zero`,
    `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_one`,
    `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_two`,
    `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_three`,
    `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_four`,
    `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_five`.
  - Subsection 4.5(c) (`\label{GRSec}`, L1947–1953):
    `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_galeRobinson`,
    `Papers.arxiv_2312_17009.hankelDet_bronzeQSeries_five_not_galeRobinson`.

## Formalization Notes

- **Bottom denominator in Lemma 4.6 (`\label{FlightLem}`, Subsection 4.4, L1843–1861)**:
  The printed denominator in the bottom level of `\label{FlightLem}` writes $1 + q^2 B^{(1)}(q)$
  (and calls this equal to the second display in `q` and `B^{(2)}(q)`). Since
  $B^{(1)}(q) = 1 + q B^{(2)}(q)$, one has
  $1 + q^2 B^{(1)}(q) = 1 + q^2 + q^3 B^{(2)}(q) \neq 1 + q + q^3 B^{(2)}(q)$. We formalize the
  repaired three-level expansion `Papers.arxiv_2312_17009.bronzeShift_one_eq_flight_two` with
  bottom denominator $1 + q^2 + q^3 B^{(2)}(q)$, confirm the fixed-point form
  `Papers.arxiv_2312_17009.bronzeShift_one_eq_flight_self`, and disprove the unrepaired
  denominator $1 + q + q^3 B^{(2)}(q)$ in
  `Papers.arxiv_2312_17009.bronzeShift_one_ne_unrepaired_flight_two`.
-/

public section

open scoped Matrix Polynomial PowerSeries

namespace Papers.arxiv_2312_17009

open PowerSeries (X C hankelDet constantCoeff)

/-! ### Private Algebraic and Multi-Step H-Fraction Helpers -/

private lemma constantCoeff_X_pow_pos_br {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    constantCoeff ((X : R⟦X⟧) ^ n) = 0 := by
  rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
private lemma eq_of_X_pow_mul_eq_br {R : Type*} [Semiring R] {k : ℕ} {f g : R⟦X⟧}
    (h : X ^ k * f = X ^ k * g) : f = g := by
  ext i; simpa only [PowerSeries.coeff_X_pow_mul] using congrArg (PowerSeries.coeff (i + k)) h
private lemma eq_of_ringInverse_eq_br {R : Type*} [CommRing R] {u v : R⟦X⟧}
    (h : Ring.inverse u = Ring.inverse v) (hu : IsUnit u) (hv : IsUnit v) : u = v := by
  calc u = u * (v * Ring.inverse v) := by rw [Ring.mul_inverse_cancel v hv, mul_one]
    _ = (u * Ring.inverse u) * v := by rw [← h]; ring
    _ = v := by rw [Ring.mul_inverse_cancel u hu, one_mul]
private def idx14 (i : ℕ) : ℕ := if i = 0 then 0 else (i - 1) % 14 + 1
private lemma idx14_succ_add_fourteen (i : ℕ) : idx14 (i + 1 + 14) = idx14 (i + 1) := by
  simp only [idx14, show i + 1 + 14 ≠ 0 by omega, Nat.succ_ne_zero, ↓reduceIte,
    Nat.add_sub_cancel, show i + 1 + 14 - 1 = i + 14 by omega, Nat.add_mod_right]
private lemma forall_of_fin15 {P : ℕ → Prop} (h15 : ∀ j : Fin 15, P j.1)
    (hper : ∀ i, P (i + 1) → P (i + 1 + 14)) (j : ℕ) : P j := by
  induction j using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < 15
    · exact h15 ⟨m, hm⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 + 14 := ⟨m - 15, by omega⟩
      exact hper m' (ih (m' + 1) (by omega))
private lemma mobius_hstep {R : Type*} [CommRing R] {P₀ Q₀ R₀ P₁ Q₁ R₁ Y : R⟦X⟧} {v : R} {k : ℕ}
    {U : R[X]} (hR₀ : IsUnit (constantCoeff R₀)) (hR₁ : IsUnit (constantCoeff R₁))
    (hrel : (P₀ + Q₀ * Y) * ((1 + X * (U : R⟦X⟧)) * R₁ - X ^ (k + 2) * (P₁ + Q₁ * Y)) =
      C v * X ^ k * R₀ * R₁) :
    (P₀ + Q₀ * Y) * Ring.inverse R₀ =
      C v * X ^ k * Ring.inverse (1 + X * (U : R⟦X⟧) - X ^ (k + 2) * ((P₁ + Q₁ * Y) *
        Ring.inverse R₁)) := by
  have hR₀_u : IsUnit R₀ := PowerSeries.isUnit_iff_constantCoeff.mpr hR₀
  have hR₁_u : IsUnit R₁ := PowerSeries.isUnit_iff_constantCoeff.mpr hR₁
  set D : R⟦X⟧ := 1 + X * (U : R⟦X⟧) - X ^ (k + 2) * ((P₁ + Q₁ * Y) * Ring.inverse R₁)
  have hD_u : IsUnit D := PowerSeries.isUnit_iff_constantCoeff.mpr
    (by simp [D, constantCoeff_X_pow_pos_br (by omega : 1 ≤ k + 2)])
  have hD_eq : D = ((1 + X * (U : R⟦X⟧)) * R₁ - X ^ (k + 2) * (P₁ + Q₁ * Y)) * Ring.inverse R₁ := by
    dsimp [D]; linear_combination -(1 + X * (U : R⟦X⟧)) * Ring.mul_inverse_cancel R₁ hR₁_u
  have hHD : ((P₀ + Q₀ * Y) * Ring.inverse R₀) * D = C v * X ^ k := by
    calc ((P₀ + Q₀ * Y) * Ring.inverse R₀) * D
        = ((P₀ + Q₀ * Y) * ((1 + X * (U : R⟦X⟧)) * R₁ - X ^ (k + 2) * (P₁ + Q₁ * Y))) *
            Ring.inverse R₀ * Ring.inverse R₁ := by rw [hD_eq]; ring
      _ = C v * X ^ k * (R₀ * Ring.inverse R₀) * (R₁ * Ring.inverse R₁) := by rw [hrel]; ring
      _ = C v * X ^ k := by
            rw [Ring.mul_inverse_cancel R₀ hR₀_u, Ring.mul_inverse_cancel R₁ hR₁_u]; ring
  calc (P₀ + Q₀ * Y) * Ring.inverse R₀
      = (((P₀ + Q₀ * Y) * Ring.inverse R₀) * D) * Ring.inverse D := by
          rw [mul_assoc, Ring.mul_inverse_cancel D hD_u, mul_one]
    _ = C v * X ^ k * Ring.inverse D := by rw [hHD]
private lemma hankelDet_hstep_zero {R : Type*} [CommRing R] {H H' : R⟦X⟧} {v : R} {k : ℕ}
    {U : R[X]} (h : H = C v * X ^ k * Ring.inverse (1 + X * (U : R⟦X⟧) - X ^ (k + 2) * H'))
    {n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ k) : hankelDet H n 0 = 0 := by
  rw [h, mul_assoc, PowerSeries.hankelDet_C_mul,
    PowerSeries.hankelDet_X_pow_mul_inv_one_add_X_mul_eq_zero hn1 hnk, mul_zero]
private lemma hankelDet_hstep {R : Type*} [CommRing R] {H H' : R⟦X⟧} {v : R} {k : ℕ} {U : R[X]}
    (h : H = C v * X ^ k * Ring.inverse (1 + X * (U : R⟦X⟧) - X ^ (k + 2) * H'))
    (hU : ∀ d, k + 1 ≤ d → U.coeff d = 0) (m : ℕ) :
    hankelDet H (m + k + 1) 0 =
      v ^ (m + k + 1) * (-1 : R) ^ (k * (k + 1) / 2) * hankelDet H' m 0 := by
  rw [h, mul_assoc, PowerSeries.hankelDet_C_mul,
    PowerSeries.hankelDet_X_pow_mul_inv_one_add_X_mul hU H' m, ← mul_assoc]
private def evalStepFuel {R : Type*} [Ring R] (v : ℕ → R) (k : ℕ → ℕ) : ℕ → ℕ → ℕ → R
  | _, _, 0 => 1 | _, 0, _ + 1 => 0
  | j, fuel + 1, n + 1 => if n + 1 ≤ k j then 0
      else v j ^ (n + 1) * (-1 : R) ^ (k j * (k j + 1) / 2) *
        evalStepFuel v k (j + 1) fuel (n - k j)
private lemma hankelDet_eq_evalStepFuel {R : Type*} [CommRing R] {H : ℕ → R⟦X⟧} {v : ℕ → R}
    {k : ℕ → ℕ} {U : ℕ → R[X]}
    (hstep : ∀ j, H j = C (v j) * X ^ k j *
      Ring.inverse (1 + X * (U j : R⟦X⟧) - X ^ (k j + 2) * H (j + 1)))
    (hU : PowerSeries.IsHFractionAdmissible k U) :
    ∀ (fuel j n : ℕ), n ≤ fuel → hankelDet (H j) n 0 = evalStepFuel v k j fuel n
  | _, _, 0, _ => by simp [evalStepFuel]
  | 0, _, _ + 1, hle => by omega
  | fuel + 1, j, m + 1, hle => by
      rw [evalStepFuel]; by_cases hmk : m + 1 ≤ k j
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hmk).elim]
        exact hankelDet_hstep_zero (hstep j) (by omega) hmk
      · rw [ite_eq_right_iff.mpr fun h ↦ (hmk h).elim, show m + 1 = (m - k j) + k j + 1 by omega,
          hankelDet_hstep (hstep j) (hU j) (m - k j),
          hankelDet_eq_evalStepFuel hstep hU fuel (j + 1) (m - k j) (by omega),
          show (m - k j) + k j + 1 = m + 1 by omega]
private def chainShift (k : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0 | j, L + 1 => chainShift k (j + 1) L + k j + 1
private def chainProd {R : Type*} [Ring R] (v : ℕ → R) : ℕ → ℕ → R
  | _, 0 => 1 | j, L + 1 => v j * chainProd v (j + 1) L
private def chainSign0 {R : Type*} [Ring R] (v : ℕ → R) (k : ℕ → ℕ) : ℕ → ℕ → R
  | _, 0 => 1
  | j, L + 1 => v j ^ (chainShift k (j + 1) L + k j + 1) * (-1 : R) ^ (k j * (k j + 1) / 2) *
      chainSign0 v k (j + 1) L
private lemma hankelDet_chain {R : Type*} [CommRing R] {H : ℕ → R⟦X⟧} {v : ℕ → R}
    {k : ℕ → ℕ} {U : ℕ → R[X]}
    (hstep : ∀ j, H j = C (v j) * X ^ k j *
      Ring.inverse (1 + X * (U j : R⟦X⟧) - X ^ (k j + 2) * H (j + 1)))
    (hU : PowerSeries.IsHFractionAdmissible k U) :
    ∀ (L j m : ℕ), hankelDet (H j) (m + chainShift k j L) 0 =
      chainProd v j L ^ m * chainSign0 v k j L * hankelDet (H (j + L)) m 0
  | 0, _, _ => by simp [chainShift, chainProd, chainSign0]
  | L + 1, j, m => by
      have ha : m + (chainShift k (j + 1) L + k j + 1) =
          (m + chainShift k (j + 1) L) + k j + 1 := by omega
      rw [chainShift, chainProd, chainSign0, ha,
        hankelDet_hstep (hstep j) (hU j) (m + chainShift k (j + 1) L),
        hankelDet_chain hstep hU L (j + 1) m, show j + 1 + L = j + (L + 1) by omega, ← ha,
        pow_add (v j) m, mul_pow]; ring

/-! ### Bronze Shift Decompositions and Quadratic Equation for `bronzeShift 6` -/

private lemma coe_polyQInt_three_br : (QAnalogue.polyQInt ℤ 3 : ℤ⟦X⟧) = 1 + X + X ^ 2 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, QAnalogue.polyQInt_succ, QAnalogue.polyQInt_succ,
    QAnalogue.polyQInt_one, pow_one]; push_cast; rfl

/-- Gap decomposition `bronzeQSeries = 1 + X + X ^ 2 + X ^ 6 * bronzeShift 6`. -/
theorem bronzeQSeries_eq_add_bronzeShift_six :
    bronzeQSeries = 1 + X + X ^ 2 + X ^ 6 * bronzeShift 6 := by
  have h := pow_mul_seriesShift_metallicQSeries_of_le_two_mul (n := 3) (ℓ := 6)
    (by omega) (by omega) le_rfl
  rw [← bronzeQSeries_def, ← bronzeShift_def, coe_polyQInt_three_br] at h; linear_combination -h
/-- Decomposition `bronzeShift 1 = 1 + X + X ^ 5 * bronzeShift 6`. -/
theorem bronzeShift_one_eq_add_bronzeShift_six :
    bronzeShift 1 = 1 + X + X ^ 5 * bronzeShift 6 :=
  eq_of_X_pow_mul_eq_br (k := 1) (by
    rw [pow_one]; linear_combination X_mul_bronzeShift_one + bronzeQSeries_eq_add_bronzeShift_six)
/-- Decomposition `bronzeShift 2 = 1 + X ^ 4 * bronzeShift 6`. -/
theorem bronzeShift_two_eq_add_bronzeShift_six : bronzeShift 2 = 1 + X ^ 4 * bronzeShift 6 :=
  eq_of_X_pow_mul_eq_br (k := 2)
    (by linear_combination X_sq_mul_bronzeShift_two + bronzeQSeries_eq_add_bronzeShift_six)
private lemma bronzeShift_eq_mul_six_aux (ℓ : ℕ) (h1 : 3 ≤ ℓ) (h2 : ℓ ≤ 6) :
    X ^ ℓ * bronzeShift ℓ = X ^ 6 * bronzeShift 6 := by
  have h := pow_mul_seriesShift_metallicQSeries_of_le_two_mul (n := 3) (ℓ := ℓ) (by omega) h1 h2
  rw [← bronzeQSeries_def, ← bronzeShift_def, coe_polyQInt_three_br] at h
  linear_combination h + bronzeQSeries_eq_add_bronzeShift_six
/-- Decomposition `bronzeShift 3 = X ^ 3 * bronzeShift 6`. -/
theorem bronzeShift_three_eq_mul_bronzeShift_six : bronzeShift 3 = X ^ 3 * bronzeShift 6 :=
  eq_of_X_pow_mul_eq_br (k := 3)
    (by linear_combination bronzeShift_eq_mul_six_aux 3 le_rfl (by omega))
/-- Decomposition `bronzeShift 4 = X ^ 2 * bronzeShift 6`. -/
theorem bronzeShift_four_eq_mul_bronzeShift_six : bronzeShift 4 = X ^ 2 * bronzeShift 6 :=
  eq_of_X_pow_mul_eq_br (k := 4)
    (by linear_combination bronzeShift_eq_mul_six_aux 4 (by omega) (by omega))
/-- Decomposition `bronzeShift 5 = X * bronzeShift 6`. -/
theorem bronzeShift_five_eq_mul_bronzeShift_six : bronzeShift 5 = X * bronzeShift 6 :=
  eq_of_X_pow_mul_eq_br (k := 5)
    (by linear_combination bronzeShift_eq_mul_six_aux 5 (by omega) (by omega))
/-- Identification `qRealShift (metallicNumber 3) = X ^ 2 * bronzeShift 6`. -/
theorem qRealShift_metallicNumber_three :
    qRealShift (metallicNumber 3) = X ^ 2 * bronzeShift 6 := by
  simpa [bronzeShift_def, bronzeQSeries_def] using
    qRealShift_metallicNumber_eq_pow_mul_seriesShift (n := 3) (by omega)
/-- Shift relation `bronzeShift 1 = 1 + X * bronzeShift 2`. -/
theorem bronzeShift_one_eq_one_add_X_mul_bronzeShift_two :
    bronzeShift 1 = 1 + X * bronzeShift 2 := by
  rw [bronzeShift_one_eq_add_bronzeShift_six, bronzeShift_two_eq_add_bronzeShift_six]; ring
/-- Quadratic functional equation $X^7 (B^{(6)})^2 + (1 + X^2 + 2 X^3 - X^4) B^{(6)} - 1 = 0$. -/
theorem bronzeShift_six_quadratic :
    X ^ 7 * bronzeShift 6 ^ 2 + (1 + X ^ 2 + 2 * X ^ 3 - X ^ 4) * bronzeShift 6 - 1 = 0 :=
  eq_of_X_pow_mul_eq_br (k := 6) (by
    have hq := bronzeQSeries_quadratic
    rw [bronzeQSeries_eq_add_bronzeShift_six] at hq; rw [mul_zero]; linear_combination hq)

/-! ### `14`-Periodic Admissible H-Fraction of $B(q)$ and Continued Fractions of $B^{(1)}(q)$ -/

/-- Scalar numerator sequence $v_i \in \{-1, 1\}$ of the `14`-periodic H-fraction of $B(q)$. -/
def bronzeV (i : ℕ) : ℤ := if i = 0 then 1 else if i % 14 = 7 ∨ i % 14 = 10 then 1 else -1
/-- Definitional unfolding of `bronzeV`. -/
theorem bronzeV_def (i : ℕ) :
    bronzeV i = if i = 0 then 1 else if i % 14 = 7 ∨ i % 14 = 10 then 1 else -1 := by rfl
/-- Exponent sequence $k_i \in \{0, 1, 2, 3\}$ of the `14`-periodic H-fraction of $B(q)$. -/
def bronzeK (i : ℕ) : ℕ :=
  if i % 14 = 1 ∨ i % 14 = 5 ∨ i % 14 = 11 then 1
  else if i % 14 = 7 ∨ i % 14 = 9 then 2 else if i % 14 = 8 then 3 else 0
/-- Definitional unfolding of `bronzeK`. -/
theorem bronzeK_def (i : ℕ) :
    bronzeK i = if i % 14 = 1 ∨ i % 14 = 5 ∨ i % 14 = 11 then 1
      else if i % 14 = 7 ∨ i % 14 = 9 then 2 else if i % 14 = 8 then 3 else 0 := by rfl
/-- Denominator companion polynomials $U_i \in \mathbb{Z}[X]$ of the H-fraction of $B(q)$. -/
noncomputable def bronzeU (i : ℕ) : ℤ[X] :=
  if i = 0 then -1 else if i % 14 = 1 then 1 + Polynomial.X
  else if i % 14 = 3 ∨ i % 14 = 13 then -1 else if i % 14 = 4 ∨ i % 14 = 12 then 1
  else if i % 14 = 5 ∨ i % 14 = 11 then Polynomial.X
  else if i % 14 = 7 ∨ i % 14 = 9 then Polynomial.X + 2 * Polynomial.X ^ 2
  else if i % 14 = 8 then Polynomial.X + 2 * Polynomial.X ^ 2 - Polynomial.X ^ 3 else 0
/-- Definitional unfolding of `bronzeU`. -/
theorem bronzeU_def (i : ℕ) :
    bronzeU i = if i = 0 then -1 else if i % 14 = 1 then 1 + Polynomial.X
      else if i % 14 = 3 ∨ i % 14 = 13 then -1 else if i % 14 = 4 ∨ i % 14 = 12 then 1
      else if i % 14 = 5 ∨ i % 14 = 11 then Polynomial.X
      else if i % 14 = 7 ∨ i % 14 = 9 then Polynomial.X + 2 * Polynomial.X ^ 2
      else if i % 14 = 8 then Polynomial.X + 2 * Polynomial.X ^ 2 - Polynomial.X ^ 3
      else 0 := by rfl
@[simp, grind =] theorem bronzeV_succ_add_fourteen (i : ℕ) :
    bronzeV (i + 1 + 14) = bronzeV (i + 1) := by
  simp only [bronzeV_def, show i + 1 + 14 ≠ 0 by omega, Nat.succ_ne_zero, ↓reduceIte,
    Nat.add_mod_right]
@[simp, grind =] theorem bronzeK_add_fourteen (i : ℕ) : bronzeK (i + 14) = bronzeK i := by
  simp only [bronzeK_def, Nat.add_mod_right]
@[simp, grind =] theorem bronzeU_succ_add_fourteen (i : ℕ) :
    bronzeU (i + 1 + 14) = bronzeU (i + 1) := by
  simp only [bronzeU_def, show i + 1 + 14 ≠ 0 by omega, Nat.succ_ne_zero, ↓reduceIte,
    Nat.add_mod_right]
/-- H-fraction admissibility (`deg U_i ≤ k_i`) of `(bronzeK, bronzeU)`. -/
theorem isHFractionAdmissible_bronzeU : PowerSeries.IsHFractionAdmissible bronzeK bronzeU := by
  rw [PowerSeries.isHFractionAdmissible_def]; refine forall_of_fin15 (fun i d hd ↦ ?_)
    (fun i h ↦ by rwa [bronzeK_add_fourteen, bronzeU_succ_add_fourteen])
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  fin_cases i <;> simp +decide only [bronzeU_def, bronzeK_def, ↓reduceIte] at hd ⊢ <;>
    compute_degree!

private noncomputable def bronzeHPBase : ℕ → ℤ⟦X⟧
  | 0 => 1 + X + X ^ 2 | 1 | 5 => X ^ 2 - X | 2 | 12 => X - 1 | 4 | 6 | 13 => -1 | 7 => X ^ 2
  | 8 | 9 => 0 | 10 => 1 | 11 => -X | _ => -1 - X
private noncomputable def bronzeHQBase : ℕ → ℤ⟦X⟧
  | 0 => X ^ 6 | 2 | 6 | 12 => -X ^ 4 | 8 | 10 => -X ^ 3 | 9 => -X ^ 2 | _ => -X ^ 5
private noncomputable def bronzeHRBase : ℕ → ℤ⟦X⟧
  | 2 | 5 | 13 => 1 - X + X ^ 2 | 4 | 14 => 1 + X + X ^ 3 | 7 | 11 => 1 + X ^ 2 + X ^ 3 | _ => 1
private noncomputable def bronzeH (i : ℕ) : ℤ⟦X⟧ :=
  (bronzeHPBase (idx14 i) + bronzeHQBase (idx14 i) * bronzeShift 6) *
    Ring.inverse (bronzeHRBase (idx14 i))
private lemma bronzeH_succ_add_fourteen (i : ℕ) : bronzeH (i + 1 + 14) = bronzeH (i + 1) := by
  simp only [bronzeH, idx14_succ_add_fourteen]
private lemma isUnit_constantCoeff_bronzeHR (i : ℕ) :
    IsUnit (constantCoeff (bronzeHRBase (idx14 i))) := by
  revert i; refine forall_of_fin15 (fun j ↦ ?_) (fun k h ↦ by rwa [idx14_succ_add_fourteen])
  fin_cases j <;> simp [idx14, bronzeHRBase]
private lemma coe_two_poly_br : ((2 : ℤ[X]) : ℤ⟦X⟧) = 2 := by
  rw [show (2 : ℤ[X]) = 1 + 1 by norm_num, Polynomial.coe_add, Polynomial.coe_one]; norm_num
private lemma bronzeH_step (j : ℕ) :
    bronzeH j = C (bronzeV j) * X ^ bronzeK j *
      Ring.inverse (1 + X * (bronzeU j : ℤ⟦X⟧) - X ^ (bronzeK j + 2) * bronzeH (j + 1)) := by
  revert j; refine forall_of_fin15 (fun m ↦ ?_) (fun i h ↦ by
    rw [bronzeH_succ_add_fourteen, bronzeV_succ_add_fourteen, bronzeK_add_fourteen,
      bronzeU_succ_add_fourteen, show i + 1 + 14 + 1 = (i + 1) + 1 + 14 by omega,
      bronzeH_succ_add_fourteen]; exact h)
  refine mobius_hstep (isUnit_constantCoeff_bronzeHR m.1)
    (isUnit_constantCoeff_bronzeHR (m.1 + 1)) ?_
  have hB := bronzeShift_six_quadratic
  fin_cases m <;>
    simp only [idx14, Nat.reduceEqDiff, ↓reduceIte, bronzeHPBase, bronzeHQBase, bronzeHRBase] <;>
    dsimp [bronzeV, bronzeK, bronzeU] <;> push_cast <;>
    simp only [map_neg, map_one, coe_two_poly_br] <;>
    first
      | linear_combination -X ^ 5 * hB | linear_combination -X ^ 4 * hB
      | linear_combination -X ^ 3 * hB | linear_combination -X ^ 2 * hB
      | linear_combination X ^ 6 * hB
private lemma bronzeH_zero : bronzeH 0 = bronzeQSeries := by
  rw [bronzeH, show bronzeHRBase (idx14 0) = 1 from rfl, Ring.inverse_one, mul_one,
    bronzeQSeries_eq_add_bronzeShift_six]; rfl
private lemma bronzeH_three : bronzeH 3 = -bronzeShift 1 := by
  simp only [bronzeH, idx14, Nat.reduceEqDiff, ↓reduceIte, bronzeHPBase, bronzeHQBase,
    bronzeHRBase, Ring.inverse_one, mul_one, bronzeShift_one_eq_add_bronzeShift_six]; ring
private lemma bronzeH_six : bronzeH 6 = -bronzeShift 2 := by
  simp only [bronzeH, idx14, Nat.reduceEqDiff, ↓reduceIte, bronzeHPBase, bronzeHQBase,
    bronzeHRBase, Ring.inverse_one, mul_one, bronzeShift_two_eq_add_bronzeShift_six]; ring
private lemma bronzeH_eight : bronzeH 8 = -bronzeShift 3 := by
  simp only [bronzeH, idx14, Nat.reduceEqDiff, ↓reduceIte, bronzeHPBase, bronzeHQBase,
    bronzeHRBase, Ring.inverse_one, mul_one, bronzeShift_three_eq_mul_bronzeShift_six]; ring
private lemma bronzeH_nine : bronzeH 9 = -bronzeShift 4 := by
  simp only [bronzeH, idx14, Nat.reduceEqDiff, ↓reduceIte, bronzeHPBase, bronzeHQBase,
    bronzeHRBase, Ring.inverse_one, mul_one, bronzeShift_four_eq_mul_bronzeShift_six]; ring

/-- `14`-periodic admissible H-fraction representation of `bronzeQSeries`. -/
theorem bronzeQSeries_eq_hFraction :
    bronzeQSeries = PowerSeries.hFraction bronzeV bronzeK bronzeU := by
  have h1 : bronzeH 1 = PowerSeries.hFraction (fun i ↦ bronzeV (i + 1))
      (fun i ↦ bronzeK (i + 1)) (fun i ↦ bronzeU (i + 1)) :=
    PowerSeries.eq_hFraction_of_periodic (H := fun j ↦ bronzeH (j + 1)) (p := 14)
      (by omega) bronzeV_succ_add_fourteen
      (fun i ↦ by rw [show i + 14 + 1 = (i + 1) + 14 by omega, bronzeK_add_fourteen])
      bronzeU_succ_add_fourteen (fun j _ ↦ bronzeH_step (j + 1)) (bronzeH_succ_add_fourteen 0)
  rw [← bronzeH_zero, PowerSeries.hFraction_step, ← h1]; exact bronzeH_step 0
/-- Three-level continued-fraction identity for `bronzeShift 1` in terms of `bronzeShift 2`. -/
theorem bronzeShift_one_eq_flight_two :
    bronzeShift 1 = Ring.inverse (1 - X + X ^ 2 * Ring.inverse
      (1 + X + X ^ 3 * Ring.inverse (1 + X ^ 2 + X ^ 3 * bronzeShift 2))) := by
  have hs3 := bronzeH_step 3; have hs4 := bronzeH_step 4; have hs5 := bronzeH_step 5
  rw [bronzeH_three] at hs3; rw [bronzeH_six] at hs5
  dsimp [bronzeV, bronzeK, bronzeU] at hs3 hs4 hs5
  simp only [Polynomial.coe_neg, Polynomial.coe_one, Polynomial.coe_X, map_neg, map_one, pow_zero,
    pow_one, mul_one] at hs3 hs4 hs5
  rw [show 1 + X * (-1 : ℤ⟦X⟧) - X ^ 2 * bronzeH 4 = 1 - X - X ^ 2 * bronzeH 4 by ring] at hs3
  have hb1 : bronzeShift 1 = Ring.inverse (1 - X - X ^ 2 * bronzeH 4) := by linear_combination -hs3
  rw [hb1, hs4, hs5]; congr 1; ring_nf
/-- Three-level fixed-point continued-fraction identity for `bronzeShift 1`. -/
theorem bronzeShift_one_eq_flight_self :
    bronzeShift 1 = Ring.inverse (1 - X + X ^ 2 * Ring.inverse
      (1 + X + X ^ 3 * Ring.inverse (1 + X ^ 2 * bronzeShift 1))) := by
  conv_lhs => rw [bronzeShift_one_eq_flight_two]
  congr 5; rw [bronzeShift_one_eq_one_add_X_mul_bronzeShift_two]; ring_nf
/-- Disproof of the literal bottom denominator $1 + X + X^3 B^{(2)}(X)$ for `bronzeShift 1`. -/
theorem bronzeShift_one_ne_unrepaired_flight_two :
    bronzeShift 1 ≠ Ring.inverse (1 - X + X ^ 2 * Ring.inverse
      (1 + X + X ^ 3 * Ring.inverse (1 + X + X ^ 3 * bronzeShift 2))) := by
  intro hbad; rw [bronzeShift_one_eq_flight_two] at hbad
  have u : ∀ {p : ℤ⟦X⟧}, constantCoeff p = 1 → IsUnit p :=
    fun h ↦ PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [h])
  have hA := eq_of_ringInverse_eq_br hbad (u (by simp)) (u (by simp))
  have hB := eq_of_ringInverse_eq_br (eq_of_X_pow_mul_eq_br (add_left_cancel hA))
    (u (by simp)) (u (by simp))
  have hC := eq_of_ringInverse_eq_br (eq_of_X_pow_mul_eq_br (add_left_cancel hB))
    (u (by simp)) (u (by simp))
  have hc1 := congrArg (PowerSeries.coeff 1) (show (X : ℤ⟦X⟧) ^ 2 = X by linear_combination hC)
  simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X] at hc1

/-! ### Contiguity Identities Among $\Delta_n^{(\ell)}(B)$ ($0 \le \ell \le 4$) -/

private lemma bronzeH_chain (L j m : ℕ) :
    hankelDet (bronzeH j) (m + chainShift bronzeK j L) 0 =
      chainProd bronzeV j L ^ m * chainSign0 bronzeV bronzeK j L *
        hankelDet (bronzeH (j + L)) m 0 :=
  hankelDet_chain bronzeH_step isHFractionAdmissible_bronzeU L j m
private lemma neg_one_pow_even_add (n k : ℕ) : (-1 : ℤ) ^ (n + 2 * k) = (-1 : ℤ) ^ n := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
private lemma neg_one_pow_odd_add (n k : ℕ) : (-1 : ℤ) ^ (n + (2 * k + 1)) = -((-1 : ℤ) ^ n) := by
  rw [pow_add, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, mul_neg_one]
private lemma neg_one_pow_mul_two (n : ℕ) : (-1 : ℤ) ^ (n * 2) = 1 := by
  rw [mul_comm, pow_mul, neg_one_sq, one_pow]
private lemma hankelDet_bronze_eq_neg_bronzeH {ℓ j : ℕ} (hH : bronzeH j = -bronzeShift ℓ)
    (m : ℕ) : hankelDet bronzeQSeries m ℓ = (-1 : ℤ) ^ m * hankelDet (bronzeH j) m 0 := by
  rw [← zero_add ℓ, ← hankelDet_bronzeShift ℓ m 0,
    show bronzeShift ℓ = -bronzeH j by linear_combination hH, PowerSeries.hankelDet_neg]

/-- Contiguity identity $\Delta_{n + 4}(B) = (-1)^{n + 3} \Delta_n^{(1)}(B)$ for all `n : ℕ`. -/
theorem hankelDet_bronzeQSeries_add_four_zero (n : ℕ) :
    hankelDet bronzeQSeries (n + 4) 0 = (-1 : ℤ) ^ (n + 3) * hankelDet bronzeQSeries n 1 := by
  have hc := bronzeH_chain 3 0 n
  rw [show chainShift bronzeK 0 3 = 4 by decide, show chainProd bronzeV 0 3 = 1 by decide,
    show chainSign0 bronzeV bronzeK 0 3 = -1 by decide, bronzeH_zero, one_pow, zero_add] at hc
  rw [hc, hankelDet_bronze_eq_neg_bronzeH bronzeH_three n,
    show n + 3 = n + (2 * 1 + 1) by omega, neg_one_pow_odd_add]
  ring_nf; rw [neg_one_pow_mul_two, mul_one]
/-- Subtracted-index contiguity $\Delta_n(B) = (-1)^{n - 1} \Delta_{n - 4}^{(1)}(B)$ (`4 ≤ n`). -/
theorem hankelDet_bronzeQSeries_eq_one_shift {n : ℕ} (hn : 4 ≤ n) :
    hankelDet bronzeQSeries n 0 = (-1 : ℤ) ^ (n - 1) * hankelDet bronzeQSeries (n - 4) 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simpa [show m + 4 - 1 = m + 3 by omega] using hankelDet_bronzeQSeries_add_four_zero m
/-- Contiguity identity $\Delta_{n + 4}^{(1)}(B) = (-1)^n \Delta_n^{(2)}(B)$ for all `n : ℕ`. -/
theorem hankelDet_bronzeQSeries_add_four_one (n : ℕ) :
    hankelDet bronzeQSeries (n + 4) 1 = (-1 : ℤ) ^ n * hankelDet bronzeQSeries n 2 := by
  have hc := bronzeH_chain 3 3 n
  rw [show chainShift bronzeK 3 3 = 4 by decide, show chainProd bronzeV 3 3 = -1 by decide,
    show chainSign0 bronzeV bronzeK 3 3 = 1 by decide] at hc
  rw [hankelDet_bronze_eq_neg_bronzeH bronzeH_three (n + 4), hc,
    hankelDet_bronze_eq_neg_bronzeH bronzeH_six n, show n + 4 = n + 2 * 2 by omega,
    neg_one_pow_even_add]; ring_nf
/-- Subtracted-index contiguity $\Delta_n^{(1)}(B) = (-1)^n \Delta_{n - 4}^{(2)}(B)$ (`4 ≤ n`). -/
theorem hankelDet_bronzeQSeries_one_eq_two_shift {n : ℕ} (hn : 4 ≤ n) :
    hankelDet bronzeQSeries n 1 = (-1 : ℤ) ^ n * hankelDet bronzeQSeries (n - 4) 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [Nat.add_sub_cancel, hankelDet_bronzeQSeries_add_four_one,
    show m + 4 = m + 2 * 2 by omega, neg_one_pow_even_add]
/-- Contiguity identity $\Delta_{n + 4}^{(2)}(B) = (-1)^{n + 1} \Delta_n^{(3)}(B)$ for `n : ℕ`. -/
theorem hankelDet_bronzeQSeries_add_four_two (n : ℕ) :
    hankelDet bronzeQSeries (n + 4) 2 = (-1 : ℤ) ^ (n + 1) * hankelDet bronzeQSeries n 3 := by
  have hc := bronzeH_chain 2 6 n
  rw [show chainShift bronzeK 6 2 = 4 by decide, show chainProd bronzeV 6 2 = -1 by decide,
    show chainSign0 bronzeV bronzeK 6 2 = -1 by decide] at hc
  rw [hankelDet_bronze_eq_neg_bronzeH bronzeH_six (n + 4), hc,
    hankelDet_bronze_eq_neg_bronzeH bronzeH_eight n, show n + 4 = n + 2 * 2 by omega,
    neg_one_pow_even_add, show n + 1 = n + (2 * 0 + 1) by omega, neg_one_pow_odd_add]; ring_nf
/-- Contiguity identity $\Delta_{n + 4}^{(3)}(B) = (-1)^n \Delta_n^{(4)}(B)$ for all `n : ℕ`. -/
theorem hankelDet_bronzeQSeries_add_four_three (n : ℕ) :
    hankelDet bronzeQSeries (n + 4) 3 = (-1 : ℤ) ^ n * hankelDet bronzeQSeries n 4 := by
  have h := hankelDet_metallicQSeries_add_succ_shift (k := 3) (by omega) n
  rwa [← bronzeQSeries_def, show 3 * (3 + 1) / 2 = 2 * 3 from rfl, neg_one_pow_even_add] at h
/-- Combined four-step contiguity chain for `16 ≤ n`. -/
theorem hankelDet_bronzeQSeries_shift_relations {n : ℕ} (hn : 16 ≤ n) :
    hankelDet bronzeQSeries n 0 = (-1 : ℤ) ^ (n - 1) * hankelDet bronzeQSeries (n - 4) 1 ∧
    hankelDet bronzeQSeries n 0 = -hankelDet bronzeQSeries (n - 8) 2 ∧
    hankelDet bronzeQSeries n 0 = (-1 : ℤ) ^ n * hankelDet bronzeQSeries (n - 12) 3 ∧
    hankelDet bronzeQSeries n 0 = hankelDet bronzeQSeries (n - 16) 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 := ⟨n - 16, by omega⟩
  have e1 := hankelDet_bronzeQSeries_eq_one_shift (n := m + 16) (by omega)
  have e2 : hankelDet bronzeQSeries (m + 16) 0 = -hankelDet bronzeQSeries (m + 8) 2 := by
    rw [e1, show m + 16 - 4 = (m + 8) + 4 by omega, hankelDet_bronzeQSeries_add_four_one (m + 8),
      show m + 16 - 1 = m + (2 * 7 + 1) by omega, neg_one_pow_odd_add,
      show m + 8 = m + 2 * 4 by omega, neg_one_pow_even_add]
    ring_nf; rw [neg_one_pow_mul_two]; ring
  have e3 : hankelDet bronzeQSeries (m + 16) 0 =
      (-1 : ℤ) ^ (m + 16) * hankelDet bronzeQSeries (m + 4) 3 := by
    rw [e2, show m + 8 = (m + 4) + 4 by omega, hankelDet_bronzeQSeries_add_four_two (m + 4),
      show (m + 4) + 1 = m + (2 * 2 + 1) by omega, neg_one_pow_odd_add,
      show m + 16 = m + 2 * 8 by omega, neg_one_pow_even_add]; ring
  have e4 : hankelDet bronzeQSeries (m + 16) 0 = hankelDet bronzeQSeries m 4 := by
    rw [e3, hankelDet_bronzeQSeries_add_four_three m,
      show m + 16 = m + 2 * 8 by omega, neg_one_pow_even_add]
    ring_nf; rw [neg_one_pow_mul_two, mul_one]
  exact ⟨e1, by simpa [show m + 16 - 8 = m + 8 by omega] using e2,
    by simpa [show m + 16 - 12 = m + 4 by omega] using e3,
    by simpa [show m + 16 - 16 = m by omega] using e4⟩
/-- Uniform metallic contiguity identity at `k = 3` (`1 ≤ ℓ ≤ 4`). -/
theorem hankelDet_bronzeQSeries_contiguity {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ 4) (n : ℕ) :
    hankelDet bronzeQSeries n ℓ =
      (-1 : ℤ) ^ (n + 3 * (3 + 2 * ℓ + 1) / 2) * hankelDet bronzeQSeries (n + 4) (ℓ - 1) := by
  rcases (by omega : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4) with rfl | rfl | rfl | rfl
  · rw [show 3 * (3 + 2 * 1 + 1) / 2 = 2 * 4 + 1 from rfl, show 1 - 1 = 0 from rfl,
      hankelDet_bronzeQSeries_add_four_zero, show n + 3 = n + (2 * 1 + 1) by omega,
      neg_one_pow_odd_add, neg_one_pow_odd_add]; ring_nf; rw [neg_one_pow_mul_two, mul_one]
  · rw [show 3 * (3 + 2 * 2 + 1) / 2 = 2 * 6 from rfl, show 2 - 1 = 1 from rfl,
      hankelDet_bronzeQSeries_add_four_one, neg_one_pow_even_add]
    ring_nf; rw [neg_one_pow_mul_two, mul_one]
  · rw [show 3 * (3 + 2 * 3 + 1) / 2 = 2 * 7 + 1 from rfl, show 3 - 1 = 2 from rfl,
      hankelDet_bronzeQSeries_add_four_two, show n + 1 = n + (2 * 0 + 1) by omega,
      neg_one_pow_odd_add, neg_one_pow_odd_add]; ring_nf; rw [neg_one_pow_mul_two, mul_one]
  · rw [show 3 * (3 + 2 * 4 + 1) / 2 = 2 * 9 from rfl, show 4 - 1 = 3 from rfl,
      hankelDet_bronzeQSeries_add_four_three, neg_one_pow_even_add]
    ring_nf; rw [neg_one_pow_mul_two, mul_one]

/-! ### `24`-Antiperiodicity and Explicit `{-1, 0, 1}` Evaluations for `ℓ < 5` -/

/-- `24`-antiperiodic extension of a base `24`-tuple `v : Fin 24 → ℤ` to all `n : ℕ`. -/
def evalAntiperiod24 (v : Fin 24 → ℤ) (n : ℕ) : ℤ :=
  if (n / 24) % 2 = 0 then v ⟨n % 24, Nat.mod_lt n (by omega)⟩
  else -v ⟨n % 24, Nat.mod_lt n (by omega)⟩
/-- Definitional unfolding of `evalAntiperiod24`. -/
theorem evalAntiperiod24_def (v : Fin 24 → ℤ) (n : ℕ) :
    evalAntiperiod24 v n = if (n / 24) % 2 = 0 then v ⟨n % 24, Nat.mod_lt n (by omega)⟩
      else -v ⟨n % 24, Nat.mod_lt n (by omega)⟩ := by rfl
/-- On `n < 24`, `evalAntiperiod24 v n` agrees with `v ⟨n, hn⟩`. -/
theorem evalAntiperiod24_of_lt (v : Fin 24 → ℤ) {n : ℕ} (hn : n < 24) :
    evalAntiperiod24 v n = v ⟨n, hn⟩ := by
  simp only [evalAntiperiod24_def, Nat.div_eq_of_lt hn, Nat.zero_mod, ↓reduceIte]
  congr 1; ext; exact Nat.mod_eq_of_lt hn
@[simp, grind =] theorem evalAntiperiod24_add_twenty_four (v : Fin 24 → ℤ) (n : ℕ) :
    evalAntiperiod24 v (n + 24) = -evalAntiperiod24 v n := by
  have hfin : (⟨(n + 24) % 24, Nat.mod_lt _ (by omega)⟩ : Fin 24) =
      ⟨n % 24, Nat.mod_lt _ (by omega)⟩ := by ext; exact Nat.add_mod_right n 24
  rw [evalAntiperiod24_def, evalAntiperiod24_def, hfin, Nat.add_div_right n (by omega : 0 < 24)]
  by_cases h : (n / 24) % 2 = 0
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, ite_eq_right_iff.mpr fun hc ↦ by omega]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim,
      ite_eq_left_iff.mpr fun hc ↦ absurd (by omega) hc, neg_neg]
/-- `48`-periodicity of `evalAntiperiod24`. -/
theorem evalAntiperiod24_add_forty_eight (v : Fin 24 → ℤ) (n : ℕ) :
    evalAntiperiod24 v (n + 48) = evalAntiperiod24 v n := by
  rw [show n + 48 = (n + 24) + 24 by omega, evalAntiperiod24_add_twenty_four,
    evalAntiperiod24_add_twenty_four, neg_neg]
private lemma eq_evalAntiperiod24_of_antiperiodic (d : ℕ → ℤ) {v : Fin 24 → ℤ}
    (hanti : ∀ n, d (n + 24) = -d n) (hbase : ∀ r : Fin 24, d r.1 = v r) (n : ℕ) :
    d n = evalAntiperiod24 v n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < 24
    · rw [evalAntiperiod24_of_lt v hm]; exact hbase ⟨m, hm⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 24 := ⟨m - 24, by omega⟩
      rw [hanti, evalAntiperiod24_add_twenty_four, ih m' (by omega)]
/-- Twelve-step wrap-around identity $\Delta_{n + 12}^{(4)}(B) = (-1)^n \Delta_n^{(1)}(B)$. -/
theorem hankelDet_bronzeQSeries_add_twelve_four (n : ℕ) :
    hankelDet bronzeQSeries (n + 12) 4 = (-1 : ℤ) ^ n * hankelDet bronzeQSeries n 1 := by
  have hc := bronzeH_chain 8 9 n
  rw [show chainShift bronzeK 9 8 = 12 by decide, show chainProd bronzeV 9 8 = -1 by decide,
    show chainSign0 bronzeV bronzeK 9 8 = 1 by decide,
    show bronzeH (9 + 8) = bronzeH 3 from bronzeH_succ_add_fourteen 2] at hc
  rw [hankelDet_bronze_eq_neg_bronzeH bronzeH_nine (n + 12), hc,
    hankelDet_bronze_eq_neg_bronzeH bronzeH_three n, show n + 12 = n + 2 * 6 by omega,
    neg_one_pow_even_add]; ring_nf
private lemma bronzeH_antiperiod_shift {ℓ j : ℕ} (hj : 1 ≤ j) (hH : bronzeH j = -bronzeShift ℓ)
    (hsh : chainShift bronzeK j 14 = 24) (hpr : chainProd bronzeV j 14 = 1)
    (hsg : chainSign0 bronzeV bronzeK j 14 = -1) (n : ℕ) :
    hankelDet bronzeQSeries (n + 24) ℓ = -hankelDet bronzeQSeries n ℓ := by
  have hc := bronzeH_chain 14 j n
  rw [hsh, hpr, hsg, show j + 14 = (j - 1) + 1 + 14 by omega, bronzeH_succ_add_fourteen,
    show (j - 1) + 1 = j by omega, one_pow] at hc
  rw [hankelDet_bronze_eq_neg_bronzeH hH (n + 24), hc, hankelDet_bronze_eq_neg_bronzeH hH n,
    show n + 24 = n + 2 * 12 by omega, neg_one_pow_even_add]; ring
/-- Unconditional `24`-antiperiodicity $\Delta_{n + 24}^{(\ell)}(B) = -\Delta_n^{(\ell)}(B)$ for
all `ℓ < 5` and `n : ℕ`. -/
theorem hankelDet_bronzeQSeries_add_twenty_four {ℓ : ℕ} (hℓ : ℓ < 5) (n : ℕ) :
    hankelDet bronzeQSeries (n + 24) ℓ = -hankelDet bronzeQSeries n ℓ := by
  rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4) with rfl | rfl | rfl | rfl | rfl
  · by_cases hn : n < 4
    · rw [← bronzeH_zero, hankelDet_eq_evalStepFuel bronzeH_step isHFractionAdmissible_bronzeU 28 0
        (n + 24) (by omega), hankelDet_eq_evalStepFuel bronzeH_step isHFractionAdmissible_bronzeU
        28 0 n (by omega)]
      exact (by decide : ∀ r : Fin 4, evalStepFuel bronzeV bronzeK 0 28 (r.1 + 24) =
        -evalStepFuel bronzeV bronzeK 0 28 r.1) ⟨n, hn⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      rw [show (m + 4) + 24 = (m + 24) + 4 by omega,
        hankelDet_bronzeQSeries_add_four_zero (m + 24), hankelDet_bronzeQSeries_add_four_zero m,
        bronzeH_antiperiod_shift (by omega) bronzeH_three (by decide) (by decide) (by decide) m,
        show (m + 24) + 3 = (m + 3) + 2 * 12 by omega, neg_one_pow_even_add]; ring
  · exact bronzeH_antiperiod_shift (by omega) bronzeH_three (by decide) (by decide) (by decide) n
  · exact bronzeH_antiperiod_shift (by omega) bronzeH_six (by decide) (by decide) (by decide) n
  · exact bronzeH_antiperiod_shift (by omega) bronzeH_eight (by decide) (by decide) (by decide) n
  · exact bronzeH_antiperiod_shift (by omega) bronzeH_nine (by decide) (by decide) (by decide) n
/-- Unconditional `48`-periodicity $\Delta_{n + 48}^{(\ell)}(B) = \Delta_n^{(\ell)}(B)$ (`ℓ < 5`).
-/
theorem hankelDet_bronzeQSeries_add_forty_eight {ℓ : ℕ} (hℓ : ℓ < 5) (n : ℕ) :
    hankelDet bronzeQSeries (n + 48) ℓ = hankelDet bronzeQSeries n ℓ := by
  rw [show n + 48 = (n + 24) + 24 by omega, hankelDet_bronzeQSeries_add_twenty_four hℓ,
    hankelDet_bronzeQSeries_add_twenty_four hℓ, neg_neg]
private lemma eq_antiperiod24_shift (ℓ j : ℕ) (hH : bronzeH j = -bronzeShift ℓ) {v : Fin 24 → ℤ}
    (hdec : ∀ r : Fin 24, (-1 : ℤ) ^ r.1 * evalStepFuel bronzeV bronzeK j 24 r.1 = v r)
    (hℓ : ℓ < 5) (n : ℕ) : hankelDet bronzeQSeries n ℓ = evalAntiperiod24 v n :=
  eq_evalAntiperiod24_of_antiperiodic (fun m ↦ hankelDet bronzeQSeries m ℓ)
    (hankelDet_bronzeQSeries_add_twenty_four hℓ) (fun r ↦ by
      rw [hankelDet_bronze_eq_neg_bronzeH hH r.1,
        hankelDet_eq_evalStepFuel bronzeH_step isHFractionAdmissible_bronzeU 24 j r.1 (by omega)]
      exact hdec r) n
/-- Explicit `24`-antiperiodic evaluation of $\Delta_n(B) = \Delta_n^{(0)}(B)$ for all `n : ℕ`. -/
theorem hankelDet_bronzeQSeries_zero (n : ℕ) :
    hankelDet bronzeQSeries n 0 = evalAntiperiod24
      ![1, 1, 0, -1, -1, 1, 1, 0, -1, -1, 0, 0, 1, 0, 0, 0, 1, 0, 0, -1, -1, 0, 1, 1] n := by
  refine eq_evalAntiperiod24_of_antiperiodic (fun m ↦ hankelDet bronzeQSeries m 0)
    (hankelDet_bronzeQSeries_add_twenty_four (by omega)) (fun r ↦ ?_) n
  rw [← bronzeH_zero,
    hankelDet_eq_evalStepFuel bronzeH_step isHFractionAdmissible_bronzeU 24 0 r.1 (by omega)]
  revert r; decide
/-- Explicit `24`-antiperiodic evaluation of $\Delta_n^{(1)}(B)$ for all `n : ℕ`. -/
theorem hankelDet_bronzeQSeries_one (n : ℕ) :
    hankelDet bronzeQSeries n 1 = evalAntiperiod24
      ![1, 1, -1, 0, 1, -1, 0, 0, -1, 0, 0, 0, -1, 0, 0, -1, 1, 0, -1, 1, 1, -1, 0, 1] n :=
  eq_antiperiod24_shift 1 3 bronzeH_three (by decide) (by omega) n
/-- Explicit `24`-antiperiodic evaluation of $\Delta_n^{(2)}(B)$ for all `n : ℕ`. -/
theorem hankelDet_bronzeQSeries_two (n : ℕ) :
    hankelDet bronzeQSeries n 2 = evalAntiperiod24
      ![1, 1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 1, 0, -1, -1, 1, 1, 0, -1, -1, 1, 1, 0] n :=
  eq_antiperiod24_shift 2 6 bronzeH_six (by decide) (by omega) n
/-- Explicit `24`-antiperiodic evaluation of $\Delta_n^{(3)}(B)$ for all `n : ℕ`. -/
theorem hankelDet_bronzeQSeries_three (n : ℕ) :
    hankelDet bronzeQSeries n 3 = evalAntiperiod24
      ![1, 0, 0, 0, 1, 0, 0, 1, -1, 0, 1, -1, -1, 1, 0, -1, 1, 1, -1, 0, 1, -1, 0, 0] n :=
  eq_antiperiod24_shift 3 8 bronzeH_eight (by decide) (by omega) n
/-- Explicit `24`-antiperiodic evaluation of $\Delta_n^{(4)}(B)$ for all `n : ℕ`. -/
theorem hankelDet_bronzeQSeries_four (n : ℕ) :
    hankelDet bronzeQSeries n 4 = evalAntiperiod24
      ![1, 0, 0, -1, -1, 0, 1, 1, -1, -1, 0, 1, 1, -1, -1, 0, 1, 1, 0, 0, -1, 0, 0, 0] n :=
  eq_antiperiod24_shift 4 9 bronzeH_nine (by decide) (by omega) n
private lemma evalAntiperiod24_mem_three {v : Fin 24 → ℤ}
    (hv : ∀ i : Fin 24, v i ∈ ({-1, 0, 1} : Set ℤ)) (n : ℕ) :
    evalAntiperiod24 v n ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [evalAntiperiod24_def]; have hm := hv ⟨n % 24, Nat.mod_lt n (by omega)⟩
  split_ifs; · exact hm
  rcases hm with h | h | h <;> rw [h] <;> simp
/-- Every shifted Hankel determinant $\Delta_n^{(\ell)}(B)$ with `ℓ < 5` lies in `{-1, 0, 1}`. -/
theorem hankelDet_bronzeQSeries_mem {ℓ : ℕ} (hℓ : ℓ < 5) (n : ℕ) :
    hankelDet bronzeQSeries n ℓ ∈ ({-1, 0, 1} : Set ℤ) := by
  rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [hankelDet_bronzeQSeries_zero, hankelDet_bronzeQSeries_one,
      hankelDet_bronzeQSeries_two, hankelDet_bronzeQSeries_three, hankelDet_bronzeQSeries_four] <;>
    exact evalAntiperiod24_mem_three (by decide) n

/-! ### Fifth Shifted Hankel Sequence $\Delta_n^{(5)}(B)$ -/

private noncomputable def bronze6Rat : ℚ⟦X⟧ := (bronzeShift 6).map (Int.castRingHom ℚ)
private lemma bronze6Rat_quadratic :
    X ^ 7 * bronze6Rat ^ 2 + (1 + X ^ 2 + 2 * X ^ 3 - X ^ 4) * bronze6Rat - 1 = 0 := by
  simpa [bronze6Rat, map_ofNat] using
    congrArg (PowerSeries.map (Int.castRingHom ℚ)) bronzeShift_six_quadratic
private noncomputable def bronze5GPBase : ℕ → ℚ⟦X⟧
  | 1 => X - 2 | 2 | 11 => X ^ 3 + X ^ 2 - 1 | 3 => -2 * X - 4 | 4 | 9 => X ^ 2 - X + 1
  | 5 => X ^ 3 + X | 6 => X ^ 2 | 7 => X | 8 => X ^ 2 + 1 | 10 => -X - 2
  | 12 => 2 * X ^ 2 - 4 * X | _ => 0
private noncomputable def bronze5GQBase : ℕ → ℚ⟦X⟧
  | 0 => X | 1 | 6 | 8 | 13 => -X ^ 4 | 2 | 11 => -4 * X ^ 5 | 3 | 12 => -2 * X ^ 5
  | 7 => -X ^ 3 | 14 => -X | _ => -X ^ 5
private noncomputable def bronze5GRBase : ℕ → ℚ⟦X⟧
  | 2 => 4 - 2 * X + 4 * X ^ 2 - 2 * X ^ 3 + 2 * X ^ 4
  | 3 => 2 + X - 2 * X ^ 2 + X ^ 3 - X ^ 4 | 5 | 9 => 1 - X + 3 * X ^ 2 - X ^ 3 + X ^ 4
  | 6 | 8 => 1 + X + X ^ 3 | 7 => 1 - X + X ^ 2
  | 11 => 4 + 2 * X - 4 * X ^ 2 + 2 * X ^ 3 - 2 * X ^ 4
  | 12 => 2 - X + 2 * X ^ 2 - X ^ 3 + X ^ 4 | _ => 1
private def bronze5GVBase : ℕ → ℚ
  | 1 | 3 | 10 | 12 => -2 | 2 | 11 => -1 / 4 | 13 | 14 => -1 | _ => 1
private def bronze5GKBase : ℕ → ℕ | 0 | 5 | 7 | 12 | 14 => 1 | 6 => 2 | 13 => 4 | _ => 0
private noncomputable def bronze5GUBase : ℕ → ℚ[X]
  | 0 | 12 | 14 => Polynomial.X | 1 | 11 => Polynomial.C (1 / 2 : ℚ)
  | 2 | 10 => Polynomial.C (-1 / 2 : ℚ) | 4 | 8 => 1 | 5 | 7 => 2 * Polynomial.X - 1
  | 6 => 1 + Polynomial.X + 2 * Polynomial.X ^ 2
  | 13 => Polynomial.X + 2 * Polynomial.X ^ 2 - Polynomial.X ^ 3 | _ => 0
private noncomputable def bronze5G2UBase : ℕ → ℚ⟦X⟧
  | 0 | 12 | 14 => 2 * X | 1 | 11 => 1 | 2 | 10 => -1 | 4 | 8 => 2 | 5 | 7 => 4 * X - 2
  | 6 => 2 + 2 * X + 4 * X ^ 2 | 13 => 2 * X + 4 * X ^ 2 - 2 * X ^ 3 | _ => 0
private noncomputable def bronze5G4VBase : ℕ → ℚ⟦X⟧
  | 1 | 3 | 10 | 12 => -8 | 2 | 11 => -1 | 13 | 14 => -4 | _ => 4
private def bronze5GV (j : ℕ) : ℚ := bronze5GVBase (idx14 j)
private def bronze5GK (j : ℕ) : ℕ := bronze5GKBase (idx14 j)
private noncomputable def bronze5GU (j : ℕ) : ℚ[X] := bronze5GUBase (idx14 j)
private noncomputable def bronze5G (j : ℕ) : ℚ⟦X⟧ :=
  (bronze5GPBase (idx14 j) + bronze5GQBase (idx14 j) * bronze6Rat) *
    Ring.inverse (bronze5GRBase (idx14 j))
private lemma isUnit_constantCoeff_bronze5GR (j : ℕ) :
    IsUnit (constantCoeff (bronze5GRBase (idx14 j))) := by
  revert j; refine forall_of_fin15 (fun m ↦ ?_) (fun k h ↦ by rwa [idx14_succ_add_fourteen])
  fin_cases m <;> simp [idx14, bronze5GRBase, map_ofNat]
private lemma coe_two_poly_rat : ((2 : ℚ[X]) : ℚ⟦X⟧) = 2 := by
  rw [show (2 : ℚ[X]) = 1 + 1 by norm_num, Polynomial.coe_add, Polynomial.coe_one]; norm_num
private lemma bronze5G_twoU_eq (j : Fin 15) :
    2 * (1 + X * (bronze5GU j.1 : ℚ⟦X⟧)) = 2 + X * bronze5G2UBase (idx14 j.1) := by
  have hh : (2 : ℚ⟦X⟧) * C (1 / 2 : ℚ) = 1 := by rw [← map_ofNat C 2, ← map_mul]; norm_num
  have hnh : (2 : ℚ⟦X⟧) * C (-1 / 2 : ℚ) = -1 := by rw [← map_ofNat C 2, ← map_mul]; norm_num
  rw [show 2 * (1 + X * (bronze5GU j.1 : ℚ⟦X⟧)) = 2 + X * (2 * (bronze5GU j.1 : ℚ⟦X⟧)) by ring]
  congr 2; fin_cases j <;>
    simp only [bronze5GU, idx14, Nat.reduceEqDiff, ↓reduceIte, bronze5GUBase, bronze5G2UBase] <;>
    push_cast <;> (try rw [coe_two_poly_rat]) <;> first | exact hh | exact hnh | ring
private lemma bronze5G_fourV_eq (j : Fin 15) :
    4 * (C (bronze5GV j.1) : ℚ⟦X⟧) = bronze5G4VBase (idx14 j.1) := by
  fin_cases j <;>
    simp only [bronze5GV, idx14, Nat.reduceEqDiff, ↓reduceIte, bronze5GVBase, bronze5G4VBase] <;>
    rw [← map_ofNat C 4, ← map_mul] <;> norm_num <;> simp [map_ofNat]
private lemma bronze5G_step (j : ℕ) :
    bronze5G j = C (bronze5GV j) * X ^ bronze5GK j *
      Ring.inverse (1 + X * (bronze5GU j : ℚ⟦X⟧) - X ^ (bronze5GK j + 2) * bronze5G (j + 1)) := by
  revert j; refine forall_of_fin15 (fun m ↦ ?_) (fun i h ↦ by
    rw [show i + 1 + 14 + 1 = (i + 1) + 1 + 14 by omega]
    simpa only [bronze5G, bronze5GV, bronze5GK, bronze5GU, idx14_succ_add_fourteen] using h)
  refine mobius_hstep (isUnit_constantCoeff_bronze5GR m.1)
    (isUnit_constantCoeff_bronze5GR (m.1 + 1)) ?_
  have h4 : IsUnit (4 : ℚ⟦X⟧) := isUnit_iff_exists_inv.mpr
    ⟨C (1 / 4 : ℚ), by rw [← map_ofNat C 4, ← map_mul]; norm_num⟩
  refine h4.mul_left_cancel ?_
  set P₀ := bronze5GPBase (idx14 m.1); set Q₀ := bronze5GQBase (idx14 m.1)
  set P₁ := bronze5GPBase (idx14 (m.1 + 1)); set Q₁ := bronze5GQBase (idx14 (m.1 + 1))
  set R₀ := bronze5GRBase (idx14 m.1); set R₁ := bronze5GRBase (idx14 (m.1 + 1))
  rw [show 4 * ((P₀ + Q₀ * bronze6Rat) * ((1 + X * (bronze5GU m.1 : ℚ⟦X⟧)) * R₁ -
      X ^ (bronze5GK m.1 + 2) * (P₁ + Q₁ * bronze6Rat))) =
      (P₀ + Q₀ * bronze6Rat) * (2 * (2 * (1 + X * (bronze5GU m.1 : ℚ⟦X⟧))) * R₁ -
        4 * X ^ (bronze5GK m.1 + 2) * (P₁ + Q₁ * bronze6Rat)) by ring,
    bronze5G_twoU_eq m, show 4 * (C (bronze5GV m.1) * X ^ bronze5GK m.1 * R₀ * R₁) =
      (4 * C (bronze5GV m.1)) * X ^ bronze5GK m.1 * R₀ * R₁ by ring, bronze5G_fourV_eq m]
  have hB := bronze6Rat_quadratic; dsimp [P₀, Q₀, P₁, Q₁, R₀, R₁, bronze5GK]
  fin_cases m <;>
    simp only [idx14, Nat.reduceEqDiff, ↓reduceIte, bronze5GPBase, bronze5GQBase, bronze5GRBase,
      bronze5GKBase, bronze5G2UBase, bronze5G4VBase] <;>
    first
      | linear_combination -4 * X ^ 5 * hB | linear_combination -4 * X ^ 4 * hB
      | linear_combination -32 * X ^ 5 * hB | linear_combination -16 * X ^ 5 * hB
      | linear_combination -16 * X ^ 4 * hB | linear_combination -8 * X ^ 5 * hB
      | linear_combination -4 * X ^ 3 * hB | linear_combination 4 * X * hB
      | linear_combination -4 * X * hB
private lemma adm_bronze5GU : PowerSeries.IsHFractionAdmissible bronze5GK bronze5GU := by
  rw [PowerSeries.isHFractionAdmissible_def]; refine forall_of_fin15 (fun j d hd ↦ ?_)
    (fun i h ↦ by simp only [bronze5GK, bronze5GU, idx14_succ_add_fourteen]; exact h)
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  fin_cases j <;> simp only [bronze5GK, bronze5GU, idx14, Nat.reduceEqDiff, ↓reduceIte,
    bronze5GKBase, bronze5GUBase] at hd ⊢ <;> compute_degree!; omega
private lemma hankelDet_bronzeQSeries_five_rat (n : ℕ) :
    ((hankelDet bronzeQSeries n 5 : ℤ) : ℚ) = hankelDet (bronze5G 0) n 0 := by
  have hz : bronze5G 0 = (bronzeShift 5).map (Int.castRingHom ℚ) := by
    simp only [bronze5G, idx14, ↓reduceIte, bronze5GPBase, bronze5GQBase, bronze5GRBase, zero_add,
      Ring.inverse_one, mul_one, bronzeShift_five_eq_mul_bronzeShift_six, map_mul,
      PowerSeries.map_X, bronze6Rat]
  rw [hz, ← PowerSeries.map_hankelDet (Int.castRingHom ℚ), Int.coe_castRingHom,
    hankelDet_bronzeShift, zero_add]

/-- `24`-antiperiodicity $\Delta_{n + 24}^{(5)}(B) = -\Delta_n^{(5)}(B)$ of $\Delta_n^{(5)}(B)$. -/
theorem hankelDet_bronzeQSeries_add_twenty_four_five (n : ℕ) :
    hankelDet bronzeQSeries (n + 24) 5 = -hankelDet bronzeQSeries n 5 := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_neg, hankelDet_bronzeQSeries_five_rat, hankelDet_bronzeQSeries_five_rat]
  have hc := hankelDet_chain bronze5G_step adm_bronze5GU 14 0 n
  have h14 : bronze5G 14 = -bronze5G 0 := by
    simp only [bronze5G, idx14, Nat.reduceEqDiff, ↓reduceIte, bronze5GPBase, bronze5GQBase,
      bronze5GRBase, zero_add, Ring.inverse_one, mul_one]; ring
  rw [show chainShift bronze5GK 0 14 = 24 by decide,
    show chainProd bronze5GV 0 14 = -1 by norm_num [chainProd, bronze5GV, idx14, bronze5GVBase],
    show chainSign0 bronze5GV bronze5GK 0 14 = -1 by
      norm_num [chainSign0, chainShift, bronze5GV, bronze5GK, idx14, bronze5GVBase, bronze5GKBase],
    zero_add, h14, PowerSeries.hankelDet_neg] at hc
  have h2 : (-1 : ℚ) ^ (n * 2) = 1 := by rw [mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [hc]; ring_nf; rw [h2, mul_one]
/-- Explicit `24`-antiperiodic evaluation of $\Delta_n^{(5)}(B)$ for all `n : ℕ`. -/
theorem hankelDet_bronzeQSeries_five (n : ℕ) :
    hankelDet bronzeQSeries n 5 = evalAntiperiod24
      ![1, 0, -1, 2, 1, -1, 1, 0, -1, 0, 0, -1, 0, 1, -1, 1, 2, -1, 0, 1, 0, 0, 0, 0] n := by
  refine eq_evalAntiperiod24_of_antiperiodic (fun m ↦ hankelDet bronzeQSeries m 5)
    hankelDet_bronzeQSeries_add_twenty_four_five (fun r ↦ ?_) n
  apply Int.cast_injective (α := ℚ)
  rw [hankelDet_bronzeQSeries_five_rat,
    hankelDet_eq_evalStepFuel bronze5G_step adm_bronze5GU 24 0 r.1 (by omega)]
  fin_cases r <;> norm_num [evalStepFuel, bronze5GV, bronze5GK, idx14, bronze5GVBase, bronze5GKBase]

/-! ### Gale-Robinson Recurrence for $\Delta_n^{(\ell)}(B)$ ($\ell < 5$) -/

private lemma evalAntiperiod24_mod_forty_eight (v : Fin 24 → ℤ) (m : ℕ) :
    evalAntiperiod24 v (m % 48) = evalAntiperiod24 v m := by
  induction m using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < 48
    · rw [Nat.mod_eq_of_lt hk]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 48 := ⟨k - 48, by omega⟩
      rw [Nat.add_mod_right, evalAntiperiod24_add_forty_eight, ih k' (by omega)]
private lemma evalAntiperiod24_galeRobinson {v : Fin 24 → ℤ}
    (h : ∀ r : Fin 48, evalAntiperiod24 v ((r.1 + 8) % 48) * evalAntiperiod24 v r.1 =
      evalAntiperiod24 v ((r.1 + 7) % 48) * evalAntiperiod24 v ((r.1 + 1) % 48) -
        evalAntiperiod24 v ((r.1 + 4) % 48) ^ 2) (n : ℕ) :
    evalAntiperiod24 v (n + 8) * evalAntiperiod24 v n =
      evalAntiperiod24 v (n + 7) * evalAntiperiod24 v (n + 1) - evalAntiperiod24 v (n + 4) ^ 2 := by
  simpa only [Nat.mod_add_mod, evalAntiperiod24_mod_forty_eight] using
    h ⟨n % 48, Nat.mod_lt n (by omega)⟩
/-- The first five shifted Hankel determinant sequences $\Delta_n^{(\ell)}(B)$ (`ℓ = 0, 1, 2, 3, 4`)
satisfy the Gale-Robinson recurrence
$\Delta_{n + 8}^{(\ell)} \Delta_n^{(\ell)} = \Delta_{n + 7}^{(\ell)} \Delta_{n + 1}^{(\ell)} -
(\Delta_{n + 4}^{(\ell)})^2$ for all `n : ℕ`. -/
theorem hankelDet_bronzeQSeries_galeRobinson {ℓ : ℕ} (hℓ : ℓ < 5) (n : ℕ) :
    hankelDet bronzeQSeries (n + 8) ℓ * hankelDet bronzeQSeries n ℓ =
      hankelDet bronzeQSeries (n + 7) ℓ * hankelDet bronzeQSeries (n + 1) ℓ -
        hankelDet bronzeQSeries (n + 4) ℓ ^ 2 := by
  rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [hankelDet_bronzeQSeries_zero, hankelDet_bronzeQSeries_one,
      hankelDet_bronzeQSeries_two, hankelDet_bronzeQSeries_three, hankelDet_bronzeQSeries_four] <;>
    exact evalAntiperiod24_galeRobinson (by decide) n
/-- Sharpness of `ℓ < 5` in `hankelDet_bronzeQSeries_galeRobinson`: the sixth row
$\Delta_n^{(5)}(B)$ violates the Gale-Robinson recurrence at `n = 2`. -/
theorem hankelDet_bronzeQSeries_five_not_galeRobinson :
    hankelDet bronzeQSeries 10 5 * hankelDet bronzeQSeries 2 5 ≠
      hankelDet bronzeQSeries 9 5 * hankelDet bronzeQSeries 3 5 -
        hankelDet bronzeQSeries 6 5 ^ 2 := by
  simp only [hankelDet_bronzeQSeries_five]; decide

end Papers.arxiv_2312_17009
