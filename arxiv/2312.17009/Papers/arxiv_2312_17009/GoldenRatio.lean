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
# Continued Fractions, Hankel Determinants, and Somos-4 Recurrences for the $q$-Golden Ratio

Formalization of the C-fraction, J-fraction, and H-fraction expansions of the $q$-deformed golden
ratio $G(q) = [y_1]_q$ and its shifts $G^{(2)}(q), G^{(3)}(q)$, the $4$-antiperiodic
$\{-1, 0, 1\}$-Hankel determinants $\Delta_n^{(\ell)}(G)$ ($\ell < 4$), the closed-form formula for
$\Delta_n^{(4)}(G)$, the Hankel uniqueness characterization of $G(q)$, and the Somos-$4$ recurrence
and periodic initial-value recovery following Valentin Ovsienko and Emmanuel Pedon, *Continued
fractions for $q$-deformed real numbers, $\{-1,0,1\}$-Hankel determinants, and
Somos-Gale-Robinson sequences* (`main.tex`, Subsections 1.2, 1.3,
1.4, 3.3, 4.2, and 4.5).

## Main declarations

- `Papers.arxiv_2312_17009.goldenQSeries_eq_cFraction` ,
  `Papers.arxiv_2312_17009.goldenShift_two_eq_cFraction` ,
  `Papers.arxiv_2312_17009.isAdmissibleJFraction_goldenShift_two`,
  `Papers.arxiv_2312_17009.goldenShift_two_eq_periodic_jFraction` : $2$-periodic C-fraction of
  $G(q)$,
  $3$-periodic C-fraction of $G^{(2)}(q)$, and $2$-periodic admissible J-fraction of $G^{(2)}(q)$.
- `Papers.arxiv_2312_17009.goldenShift2K` , `Papers.arxiv_2312_17009.goldenShift2V` ,
  `Papers.arxiv_2312_17009.goldenShift2U` ,
  `Papers.arxiv_2312_17009.isHFractionAdmissible_goldenShift2U` ,
  `Papers.arxiv_2312_17009.goldenShift_two_eq_hFraction` ,
  `Papers.arxiv_2312_17009.goldenU`, `Papers.arxiv_2312_17009.isHFractionAdmissible_goldenU`,
  `Papers.arxiv_2312_17009.goldenQSeries_eq_hFraction` : $3$-periodic admissible H-fractions for
  $G^{(2)}(q)$ and
  $G(q)$.
- `Papers.arxiv_2312_17009.goldenShift3K` , `Papers.arxiv_2312_17009.goldenShift3V` ,
  `Papers.arxiv_2312_17009.goldenShift3U` ,
  `Papers.arxiv_2312_17009.isHFractionAdmissible_goldenShift3U` ,
  `Papers.arxiv_2312_17009.pos_hFraction_goldenShift3_eq_neg` ,
  `Papers.arxiv_2312_17009.goldenShift_three_ne_pos_hFraction` ,
  `Papers.arxiv_2312_17009.goldenShift_three_eq_hFraction` :
  $2$-periodic admissible H-fraction for $G^{(3)}(q)$ and head-sign disproof for $v_0 = 1$.
- `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_zero` ,
  `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_one` ,
  `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_two` ,
  `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_three` ,
  `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_add_four` ,
  `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_add_eight` ,
  `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_mem` ,
  `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_zero_eq_two` ,
  `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_add_two_eq_one`,
  `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_eq_neg_one_pow_mul_one`,
  `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_contiguity` ,
  `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_four` :
  shifted Hankel determinants $\Delta_n^{(\ell)}(G)$ for $\ell \le 4$ and contiguity identities.
- `Papers.arxiv_2312_17009.eq_map_goldenQSeries_iff_hankelDet` ,
  `Papers.arxiv_2312_17009.eq_goldenQSeries_iff_hankelDet` :
  uniqueness characterization of $G(q)$ from its first four Hankel determinant sequences.
- `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_somos4` ,
  `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_three_not_somos4` ,
  `Papers.arxiv_2312_17009.eq_hankelDet_goldenQSeries_zero_of_somos4`,
  `Papers.arxiv_2312_17009.eq_hankelDet_goldenQSeries_of_somos4` : Somos-$4$ recurrence for
  $\ell < 3$ and
  recovery of each $8$-periodic row from its first four terms.

## Source correspondence

- `main.tex`:
  - Subsection 1.2:
    `Papers.arxiv_2312_17009.goldenQSeries_eq_cFraction` ,
    `Papers.arxiv_2312_17009.goldenShift_two_eq_cFraction` ,
    `Papers.arxiv_2312_17009.isAdmissibleJFraction_goldenShift_two`,
    `Papers.arxiv_2312_17009.goldenShift_two_eq_periodic_jFraction`.
  - Subsection 1.3 and Subsection 4.2:
    `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_zero` ,
    `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_one` ,
    `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_two` ,
    `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_three` ,
    `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_add_four` ,
    `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_add_eight` ,
    `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_mem` ,
    `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_zero_eq_two` ,
    `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_add_two_eq_one`,
    `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_eq_neg_one_pow_mul_one`,
    `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_contiguity` ,
    `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_four` ,
    `Papers.arxiv_2312_17009.eq_map_goldenQSeries_iff_hankelDet` ,
    `Papers.arxiv_2312_17009.eq_goldenQSeries_iff_hankelDet` .
  - Subsection 1.4 and Subsection 4.5(a):
    `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_somos4`,
    `Papers.arxiv_2312_17009.eq_hankelDet_goldenQSeries_zero_of_somos4`,
    `Papers.arxiv_2312_17009.eq_hankelDet_goldenQSeries_of_somos4`.
  - Subsection 3.3:
    `Papers.arxiv_2312_17009.goldenShift2K` , `Papers.arxiv_2312_17009.goldenShift2V` ,
    `Papers.arxiv_2312_17009.goldenShift2U` ,
    `Papers.arxiv_2312_17009.isHFractionAdmissible_goldenShift2U` ,
    `Papers.arxiv_2312_17009.goldenShift_two_eq_hFraction` ,
    `Papers.arxiv_2312_17009.goldenU`, `Papers.arxiv_2312_17009.isHFractionAdmissible_goldenU`,
    `Papers.arxiv_2312_17009.goldenQSeries_eq_hFraction` ,
    `Papers.arxiv_2312_17009.goldenShift3K` , `Papers.arxiv_2312_17009.goldenShift3V` ,
    `Papers.arxiv_2312_17009.goldenShift3U` ,
    `Papers.arxiv_2312_17009.isHFractionAdmissible_goldenShift3U` ,
    `Papers.arxiv_2312_17009.pos_hFraction_goldenShift3_eq_neg`,
    `Papers.arxiv_2312_17009.goldenShift_three_ne_pos_hFraction` ,
    `Papers.arxiv_2312_17009.goldenShift_three_eq_hFraction` .

## Formalization Notes

- **Top numerator sign in `\label{GoldHDShift}` (Subsection 3.3)**:
  The displayed $2$-periodic H-fraction for $G^{(3)}(q)$ writes $+1$ in the outer numerator
  ($v_0 = 1$), which has constant coefficient $+1$ and evaluates to $-G^{(3)}(q)$ rather than
  $G^{(3)}(q) = -1 + 2q - 4q^2 + \cdots$
  (`Papers.arxiv_2312_17009.pos_hFraction_goldenShift3_eq_neg`,
  `Papers.arxiv_2312_17009.goldenShift_three_ne_pos_hFraction` ). Setting $v_0 = -1$ and $v_i =
  1$ for $i \ge 1$
  (`Papers.arxiv_2312_17009.goldenShift3V`) recovers $G^{(3)}(q)$
  (`Papers.arxiv_2312_17009.goldenShift_three_eq_hFraction`)
  and matches $\Delta_1^{(3)}(G) = -1$ in `\label{HankelGoldEq}`.
-/

public section

open scoped Matrix Polynomial PowerSeries

namespace Papers.arxiv_2312_17009

/-! ### Private Algebraic and Continued-Fraction Helpers -/

private lemma constantCoeff_X_pow_pos_gr {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ n) = 0 := by
  rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]

private lemma eq_ringInverse_of_mul_eq_one_gr {R : Type*} [CommRing R] {u v : R⟦X⟧}
    (h : u * v = 1) : u = Ring.inverse v := by
  have hv : IsUnit v := (Units.mkOfMulEqOne v u (mul_comm u v ▸ h)).isUnit
  calc u = u * (v * Ring.inverse v) := by rw [Ring.mul_inverse_cancel v hv, mul_one]
    _ = Ring.inverse v := by rw [← mul_assoc, h, one_mul]

private lemma coe_two_poly_gr : ((2 : ℤ[X]) : ℤ⟦X⟧) = 2 := by
  rw [show (2 : ℤ[X]) = 1 + 1 by norm_num, Polynomial.coe_add, Polynomial.coe_one]; norm_num

private lemma eq_jFraction_of_periodic_succ {R : Type*} [CommRing R] {q : ℕ} (hq : 1 ≤ q)
    {b : ℕ → R} {p : ℕ → ℕ} {A : ℕ → R[X]} {J : ℕ → R⟦X⟧}
    (hp : ∀ i, 1 ≤ p i) (hb_per : ∀ i, b (i + 1 + q) = b (i + 1))
    (hp_per : ∀ i, p (i + q) = p i) (hA_per : ∀ i, A (i + q) = A i)
    (hJ_step : ∀ j < q, J j = PowerSeries.C (b j) *
      Ring.inverse (1 + PowerSeries.X * (A j : R⟦X⟧) - PowerSeries.X ^ p j * J (j + 1)))
    (hJ_per : J q = PowerSeries.C (b q) *
      Ring.inverse (1 + PowerSeries.X * (A 0 : R⟦X⟧) - PowerSeries.X ^ p 0 * J 1)) :
    J 0 = PowerSeries.genJFraction b p A := by
  let a : ℕ → R⟦X⟧ := fun i ↦ if i = 0 then 0 else 1 + PowerSeries.X * (A (i - 1) : R⟦X⟧)
  let β : ℕ → R⟦X⟧ := fun i ↦
    if i = 0 then PowerSeries.C (b 0) else -PowerSeries.C (b i) * PowerSeries.X ^ p (i - 1)
  let g : ℕ → R⟦X⟧ := fun j ↦
    if j = 0 then J 0
    else if j ≤ q then 1 + PowerSeries.X * (A (j - 1) : R⟦X⟧) - PowerSeries.X ^ p (j - 1) * J j
    else 1 + PowerSeries.X * (A 0 : R⟦X⟧) - PowerSeries.X ^ p 0 * J 1
  have ha : ∀ j, IsUnit (PowerSeries.constantCoeff (a (j + 1))) := fun _ ↦ by simp [a]
  have hβ : ∀ j, PowerSeries.constantCoeff (β (j + 1)) = 0 := fun j ↦ by
    simp [β, constantCoeff_X_pow_pos_gr (hp j)]
  have ha_per : ∀ j, a (j + 1 + q) = a (j + 1) := fun j ↦ by
    simp [a, show j + 1 + q - 1 = j + q by omega, hA_per j]
  have hβ_per : ∀ j, β (j + 1 + q) = β (j + 1) := fun j ↦ by
    simp [β, show j + 1 + q - 1 = j + q by omega, hb_per j, hp_per j]
  rw [PowerSeries.genJFraction_def]; change g 0 = PowerSeries.cfLimit a β
  refine PowerSeries.eq_cfLimit_of_periodic_shift_succ hq ha hβ ha_per hβ_per (fun j hj ↦ ?_)
    (by simp [g])
  rcases j with _ | i
  · simp [g, a, β, hJ_step 0 hq]
  · rcases lt_or_eq_of_le hj with hlt | rfl
    · have hg2 : g (i + 2) =
          1 + PowerSeries.X * (A (i + 1) : R⟦X⟧) - PowerSeries.X ^ p (i + 1) * J (i + 2) := by
        simp [g, show i + 2 ≤ q by omega]
      simp only [g, Nat.succ_ne_zero, hj, ↓reduceIte, Nat.add_sub_cancel, hg2, a, β]
      rw [hJ_step (i + 1) hlt]; ring
    · have hg2 : g (i + 2) =
          1 + PowerSeries.X * (A 0 : R⟦X⟧) - PowerSeries.X ^ p 0 * J 1 := by
        simp [g, show ¬ (i + 2 ≤ i + 1) by omega]
      simp only [g, Nat.succ_ne_zero, le_rfl, ↓reduceIte, Nat.add_sub_cancel, hg2, a, β]
      rw [hJ_per]; ring

private lemma goldenQSeries_mul_step_one :
    goldenQSeries *
      (1 - PowerSeries.X ^ 2 * Ring.inverse (1 + PowerSeries.X * goldenQSeries)) = 1 := by
  set D : ℤ⟦X⟧ := 1 + PowerSeries.X * goldenQSeries
  have hD : IsUnit D := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [D]
  have hGD : goldenQSeries * (D - PowerSeries.X ^ 2) = D := by
    dsimp [D]; linear_combination goldenQSeries_quadratic
  calc goldenQSeries * (1 - PowerSeries.X ^ 2 * Ring.inverse D)
      = goldenQSeries * ((D - PowerSeries.X ^ 2) * Ring.inverse D) := by
        have h1 := Ring.mul_inverse_cancel D hD; congr 1; linear_combination -h1
    _ = (goldenQSeries * (D - PowerSeries.X ^ 2)) * Ring.inverse D := by ring
    _ = 1 := by rw [hGD]; exact Ring.mul_inverse_cancel D hD

private lemma goldenShift_two_mul_step_one :
    goldenShift 2 * (1 + PowerSeries.X -
      PowerSeries.X ^ 2 * Ring.inverse (1 + PowerSeries.X + PowerSeries.X ^ 3 * goldenShift 2)) =
      1 := by
  set E : ℤ⟦X⟧ := 1 + PowerSeries.X + PowerSeries.X ^ 3 * goldenShift 2
  have hE : IsUnit E := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [E, constantCoeff_X_pow_pos_gr (by omega : 1 ≤ 3)]
  have hGE : goldenShift 2 * ((1 + PowerSeries.X) * E - PowerSeries.X ^ 2) = E := by
    dsimp [E]; linear_combination (1 + PowerSeries.X) * goldenShift_two_quadratic
  calc goldenShift 2 * (1 + PowerSeries.X - PowerSeries.X ^ 2 * Ring.inverse E)
      = goldenShift 2 * (((1 + PowerSeries.X) * E - PowerSeries.X ^ 2) * Ring.inverse E) := by
        have h1 := Ring.mul_inverse_cancel E hE
        congr 1; linear_combination -(1 + PowerSeries.X) * h1
    _ = (goldenShift 2 * ((1 + PowerSeries.X) * E - PowerSeries.X ^ 2)) * Ring.inverse E := by ring
    _ = 1 := by rw [hGE]; exact Ring.mul_inverse_cancel E hE

/-! ### C-Fractions and $2$-Periodic J-Fraction of $G(q)$ and $G^{(2)}(q)$ -/

/-- `2`-periodic C-fraction representation of `goldenQSeries`:
$G(X) = \cfrac{1}{1 - \cfrac{X^2}{1 + \cfrac{X}{1 - \cfrac{X^2}{1 + \ddots}}}}$. -/
theorem goldenQSeries_eq_cFraction :
    goldenQSeries =
      PowerSeries.cFraction
        (fun i ↦ if i = 0 then 1 else if i % 2 = 1 then 1 else -1)
        (fun i ↦ if i % 2 = 0 then 2 else 1) := by
  rw [← PowerSeries.genJFraction_zero]
  let J : ℕ → ℤ⟦X⟧ := fun j ↦
    if j = 0 then goldenQSeries
    else if j = 1 then Ring.inverse (1 + PowerSeries.X * goldenQSeries) else -goldenQSeries
  have h0 := eq_ringInverse_of_mul_eq_one_gr goldenQSeries_mul_step_one
  refine eq_jFraction_of_periodic_succ (J := J) (q := 2) (by omega)
    (fun i ↦ by by_cases h : i % 2 = 0 <;> simp [h])
    (fun i ↦ by
      simp only [show i + 1 + 2 ≠ 0 by omega, Nat.succ_ne_zero, ↓reduceIte]; rw [Nat.add_mod_right])
    (fun i ↦ by simp [Nat.add_mod_right]) (fun _ ↦ rfl) (fun j hj ↦ ?_) (by simp [J, ← h0])
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simpa [J] using h0
  · simp [J, sub_neg_eq_add]

/-- `3`-periodic C-fraction representation of `goldenShift 2`:
$G^{(2)}(X) = \cfrac{1}{1 + \cfrac{X}{1 + \cfrac{X}{1 + \cfrac{X^3}{1 + \ddots}}}}$. -/
theorem goldenShift_two_eq_cFraction :
    goldenShift 2 =
      PowerSeries.cFraction
        (fun i ↦ if i = 0 then 1 else -1)
        (fun i ↦ if i % 3 = 2 then 3 else 1) := by
  rw [← PowerSeries.genJFraction_zero]
  set D₂ : ℤ⟦X⟧ := 1 + PowerSeries.X ^ 3 * goldenShift 2
  set E : ℤ⟦X⟧ := 1 + PowerSeries.X + PowerSeries.X ^ 3 * goldenShift 2
  have hD₂ : IsUnit D₂ := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [D₂, constantCoeff_X_pow_pos_gr (by omega : 1 ≤ 3)]
  have hE : IsUnit E := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [E, constantCoeff_X_pow_pos_gr (by omega : 1 ≤ 3)]
  have hinv_inner : Ring.inverse (1 + PowerSeries.X * Ring.inverse D₂) = D₂ * Ring.inverse E := by
    refine (eq_ringInverse_of_mul_eq_one_gr ?_).symm
    calc (D₂ * Ring.inverse E) * (1 + PowerSeries.X * Ring.inverse D₂)
        = (D₂ + PowerSeries.X * (D₂ * Ring.inverse D₂)) * Ring.inverse E := by ring
      _ = E * Ring.inverse E := by
        rw [Ring.mul_inverse_cancel D₂ hD₂, mul_one]; congr 1; dsimp [D₂, E]; ring
      _ = 1 := Ring.mul_inverse_cancel E hE
  have h0 : goldenShift 2 =
      Ring.inverse (1 + PowerSeries.X * Ring.inverse (1 + PowerSeries.X * Ring.inverse D₂)) := by
    refine eq_ringInverse_of_mul_eq_one_gr ?_; rw [hinv_inner]
    have hGE : goldenShift 2 * (E + PowerSeries.X * D₂) = E := by
      dsimp [D₂, E]; linear_combination (1 + PowerSeries.X) * goldenShift_two_quadratic
    calc goldenShift 2 * (1 + PowerSeries.X * (D₂ * Ring.inverse E))
        = goldenShift 2 * ((E + PowerSeries.X * D₂) * Ring.inverse E) := by
          have h1 := Ring.mul_inverse_cancel E hE; congr 1; linear_combination -h1
      _ = (goldenShift 2 * (E + PowerSeries.X * D₂)) * Ring.inverse E := by ring
      _ = 1 := by rw [hGE]; exact Ring.mul_inverse_cancel E hE
  let J : ℕ → ℤ⟦X⟧ := fun j ↦
    if j = 0 then goldenShift 2
    else if j = 1 then -Ring.inverse (1 + PowerSeries.X * Ring.inverse D₂)
    else if j = 2 then -Ring.inverse D₂ else -goldenShift 2
  refine eq_jFraction_of_periodic_succ (J := J) (q := 3) (by omega)
    (fun i ↦ by by_cases h : i % 3 = 2 <;> simp [h]) (fun _ ↦ by simp)
    (fun i ↦ by simp [Nat.add_mod_right]) (fun _ ↦ rfl) (fun j hj ↦ ?_)
    (by simp [J, sub_neg_eq_add, ← h0])
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simpa [J, sub_neg_eq_add] using h0
  · simp [J, sub_neg_eq_add]
  · simp [J, D₂, sub_neg_eq_add]

/-- Admissibility of the `2`-periodic generalized J-fraction parameters
`(fun i ↦ if i % 2 = 0 then 2 else 3, fun _ ↦ 1)` for `goldenShift 2`. -/
theorem isAdmissibleJFraction_goldenShift_two :
    PowerSeries.IsAdmissibleJFraction
      (fun i ↦ if i % 2 = 0 then 2 else 3) (fun _ : ℕ ↦ (1 : ℤ[X])) := by
  rw [PowerSeries.isAdmissibleJFraction_def]
  refine ⟨fun i ↦ by by_cases h : i % 2 = 0 <;> simp [h], fun i d hd ↦ ?_⟩
  have hd1 : 1 ≤ d := by by_cases h : i % 2 = 0 <;> simp only [h, ↓reduceIte] at hd <;> omega
  rw [Polynomial.coeff_one, ite_eq_right (by omega : d ≠ 0)]

/-- `2`-periodic generalized J-fraction representation of `goldenShift 2`:
$G^{(2)}(X) = \cfrac{1}{1 + X - \cfrac{X^2}{1 + X + \cfrac{X^3}{1 + X - \ddots}}}$. -/
theorem goldenShift_two_eq_periodic_jFraction :
    goldenShift 2 =
      PowerSeries.genJFraction
        (fun i ↦ if i = 0 then 1 else if i % 2 = 1 then 1 else -1)
        (fun i ↦ if i % 2 = 0 then 2 else 3) (fun _ ↦ 1) := by
  let J : ℕ → ℤ⟦X⟧ := fun j ↦
    if j = 0 then goldenShift 2
    else if j = 1 then Ring.inverse (1 + PowerSeries.X + PowerSeries.X ^ 3 * goldenShift 2)
    else -goldenShift 2
  have h0 := eq_ringInverse_of_mul_eq_one_gr goldenShift_two_mul_step_one
  refine eq_jFraction_of_periodic_succ (J := J) (q := 2) (by omega)
    isAdmissibleJFraction_goldenShift_two.1
    (fun i ↦ by
      simp only [show i + 1 + 2 ≠ 0 by omega, Nat.succ_ne_zero, ↓reduceIte]; rw [Nat.add_mod_right])
    (fun i ↦ by simp [Nat.add_mod_right]) (fun _ ↦ rfl) (fun j hj ↦ ?_) (by simp [J, ← h0])
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simpa [J] using h0
  · simp [J, sub_neg_eq_add]

/-! ### H-Fractions for $G^{(2)}(q)$, $G(q)$, and $G^{(3)}(q)$ -/

/-- Exponent sequence $k_i = 0, 0, 1, 0, 0, 1, \ldots$ of the `3`-periodic H-fraction of
`goldenShift 2` and `goldenQSeries`. -/
def goldenShift2K (i : ℕ) : ℕ := if i % 3 = 2 then 1 else 0

/-- Definitional unfolding of `goldenShift2K`. -/
theorem goldenShift2K_def (i : ℕ) : goldenShift2K i = if i % 3 = 2 then 1 else 0 := by rfl

/-- Scalar numerator sequence $v_i = 1, 1, -1, -1, 1, -1, -1, \ldots$ of the H-fraction of
`goldenShift 2` and `goldenQSeries`. -/
def goldenShift2V (i : ℕ) : ℤ := if i = 0 then 1 else if i % 3 = 1 then 1 else -1

/-- Definitional unfolding of `goldenShift2V`. -/
theorem goldenShift2V_def (i : ℕ) :
    goldenShift2V i = if i = 0 then 1 else if i % 3 = 1 then 1 else -1 := by rfl

/-- Denominator companion polynomials $U_i = 1, 1, 1 - X, 1, 1, 1 - X, \ldots$ of the `3`-periodic
H-fraction of `goldenShift 2`. -/
noncomputable def goldenShift2U (i : ℕ) : ℤ[X] := if i % 3 = 2 then 1 - Polynomial.X else 1

/-- Definitional unfolding of `goldenShift2U`. -/
theorem goldenShift2U_def (i : ℕ) :
    goldenShift2U i = if i % 3 = 2 then 1 - Polynomial.X else 1 := by rfl

@[simp, grind =] theorem goldenShift2K_add_three (i : ℕ) :
    goldenShift2K (i + 3) = goldenShift2K i := by simp [goldenShift2K_def, Nat.add_mod_right]
@[simp, grind =] theorem goldenShift2U_add_three (i : ℕ) :
    goldenShift2U (i + 3) = goldenShift2U i := by simp [goldenShift2U_def, Nat.add_mod_right]
@[simp, grind =] theorem goldenShift2V_succ_add_three (i : ℕ) :
    goldenShift2V (i + 1 + 3) = goldenShift2V (i + 1) := by
  simp only [goldenShift2V_def, show i + 1 + 3 ≠ 0 by omega, Nat.succ_ne_zero, ↓reduceIte]
  rw [Nat.add_mod_right]

/-- H-fraction admissibility (`deg U_i ≤ k_i`) of `(goldenShift2K, goldenShift2U)`. -/
theorem isHFractionAdmissible_goldenShift2U :
    PowerSeries.IsHFractionAdmissible goldenShift2K goldenShift2U := by
  rw [PowerSeries.isHFractionAdmissible_def]; intro i d hd
  rw [goldenShift2K_def] at hd; rw [goldenShift2U_def]
  by_cases h : i % 3 = 2 <;> simp only [h, ↓reduceIte] at hd ⊢
  · rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
      ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
  · rw [Polynomial.coeff_one, ite_eq_right (by omega)]

/-- `3`-periodic H-fraction expansion of `goldenShift 2`. -/
theorem goldenShift_two_eq_hFraction :
    goldenShift 2 = PowerSeries.hFraction goldenShift2V goldenShift2K goldenShift2U := by
  let H : ℕ → ℤ⟦X⟧ := fun j ↦
    if j = 0 then goldenShift 2
    else if j = 1 then Ring.inverse (1 + PowerSeries.X + PowerSeries.X ^ 3 * goldenShift 2)
    else if j = 2 then -PowerSeries.X * goldenShift 2 else -goldenShift 2
  have h0 := eq_ringInverse_of_mul_eq_one_gr goldenShift_two_mul_step_one
  have h2 : goldenShift 2 = Ring.inverse
      (1 + PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 * goldenShift 2) :=
    eq_ringInverse_of_mul_eq_one_gr (by linear_combination goldenShift_two_quadratic)
  refine PowerSeries.eq_hFraction_of_periodic_one_head (H := H) (p := 3) (by omega) rfl
    goldenShift2V_succ_add_three goldenShift2K_add_three goldenShift2U_add_three (fun j hj ↦ ?_)
    (by simp [H, goldenShift2V_def])
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simpa [H, goldenShift2V_def, goldenShift2K_def, goldenShift2U_def] using h0
  · change Ring.inverse (1 + PowerSeries.X + PowerSeries.X ^ 3 * goldenShift 2) =
      PowerSeries.C 1 * PowerSeries.X ^ 0 * Ring.inverse
        (1 + PowerSeries.X * ((1 : ℤ[X]) : ℤ⟦X⟧) -
          PowerSeries.X ^ 2 * (-PowerSeries.X * goldenShift 2))
    rw [pow_zero, map_one, one_mul, one_mul, Polynomial.coe_one, mul_one]; congr 1; ring
  · change -PowerSeries.X * goldenShift 2 =
      PowerSeries.C (-1) * PowerSeries.X ^ 1 * Ring.inverse
        (1 + PowerSeries.X * ((1 - Polynomial.X : ℤ[X]) : ℤ⟦X⟧) -
          PowerSeries.X ^ 3 * (-goldenShift 2))
    rw [pow_one, map_neg, map_one, neg_one_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X]
    conv_lhs => rw [h2]
    congr 2; ring

/-- Denominator companion polynomials $U_0 = 0$ and $U_i = U_i^{(2)}$ ($i \ge 1$) for the
H-fraction of `goldenQSeries`. -/
noncomputable def goldenU (i : ℕ) : ℤ[X] := if i = 0 then 0 else goldenShift2U i

/-- Definitional unfolding of `goldenU`. -/
theorem goldenU_def (i : ℕ) : goldenU i = if i = 0 then 0 else goldenShift2U i := by rfl

@[simp, grind =] theorem goldenU_zero : goldenU 0 = 0 := by rfl
@[simp, grind =] theorem goldenU_succ (i : ℕ) : goldenU (i + 1) = goldenShift2U (i + 1) := by
  simp [goldenU_def]
/-- Starting from index `1`, `goldenU` is `3`-periodic. -/
@[grind =] theorem goldenU_succ_add_three (i : ℕ) :
    goldenU (i + 1 + 3) = goldenU (i + 1) := by
  rw [goldenU_succ, goldenU_succ, ← goldenShift2U_add_three (i + 1)]

/-- H-fraction admissibility (`deg U_i ≤ k_i`) of `(goldenShift2K, goldenU)`. -/
theorem isHFractionAdmissible_goldenU :
    PowerSeries.IsHFractionAdmissible goldenShift2K goldenU := by
  rw [PowerSeries.isHFractionAdmissible_def]; rintro (_ | j) d hd
  · simp [goldenU_zero]
  · rw [goldenU_succ]; exact isHFractionAdmissible_goldenShift2U (j + 1) d hd

/-- H-fraction expansion of `goldenQSeries`, `3`-periodic starting from the second denominator /
third numerator. -/
theorem goldenQSeries_eq_hFraction :
    goldenQSeries = PowerSeries.hFraction goldenShift2V goldenShift2K goldenU := by
  set T : ℤ⟦X⟧ := PowerSeries.hFraction
    (fun i ↦ goldenShift2V (i + 1)) (fun i ↦ goldenShift2K (i + 1))
    (fun i ↦ goldenShift2U (i + 1))
  have hG2_step : goldenShift 2 = Ring.inverse (1 + PowerSeries.X - PowerSeries.X ^ 2 * T) := by
    rw [goldenShift_two_eq_hFraction, PowerSeries.hFraction_step]
    simp [goldenShift2V_def, goldenShift2K_def, goldenShift2U_def, T]
  have huT : IsUnit (1 + PowerSeries.X - PowerSeries.X ^ 2 * T) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [constantCoeff_X_pow_pos_gr (by omega : 1 ≤ 2)]
  have hG2_mul1 : goldenShift 2 * (1 + PowerSeries.X - PowerSeries.X ^ 2 * T) = 1 := by
    rw [hG2_step]; exact Ring.inverse_mul_cancel _ huT
  set E₁ : ℤ⟦X⟧ := Ring.inverse (1 + PowerSeries.X + PowerSeries.X ^ 3 * goldenShift 2)
  have hG2_unit : IsUnit (goldenShift 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, goldenShift_def, constantCoeff_seriesShift,
      goldenQSeries_def, coeff_metallicQSeries_two_mul le_rfl]
    exact isUnit_one
  have hden_eq := hG2_unit.mul_left_cancel (hG2_mul1.trans goldenShift_two_mul_step_one.symm)
  have hX2T : PowerSeries.X ^ 2 * T = PowerSeries.X ^ 2 * E₁ := by linear_combination -hden_eq
  have hE₁_eq : E₁ = Ring.inverse (1 + PowerSeries.X * goldenQSeries) := by
    dsimp [E₁]; congr 1
    calc 1 + PowerSeries.X + PowerSeries.X ^ 3 * goldenShift 2
        = 1 + PowerSeries.X + PowerSeries.X * (PowerSeries.X ^ 2 * goldenShift 2) := by ring
      _ = 1 + PowerSeries.X * goldenQSeries := by rw [X_sq_mul_goldenShift_two]; ring
  rw [PowerSeries.hFraction_step, show (fun i ↦ goldenU (i + 1)) = fun i ↦ goldenShift2U (i + 1)
    from funext goldenU_succ]
  simp only [goldenShift2V_def, ↓reduceIte, map_one, goldenShift2K_def, Nat.zero_mod,
    OfNat.zero_ne_ofNat, pow_zero, one_mul, goldenU_zero, Polynomial.coe_zero, mul_zero, add_zero,
    zero_add]
  change goldenQSeries = Ring.inverse (1 - PowerSeries.X ^ 2 * T)
  rw [hX2T, hE₁_eq]; exact eq_ringInverse_of_mul_eq_one_gr goldenQSeries_mul_step_one

/-- Exponent sequence $k_i = 0, 2, 0, 2, \ldots$ of the `2`-periodic H-fraction of `goldenShift 3`.
-/
def goldenShift3K (i : ℕ) : ℕ := if i % 2 = 0 then 0 else 2

/-- Definitional unfolding of `goldenShift3K`. -/
theorem goldenShift3K_def (i : ℕ) : goldenShift3K i = if i % 2 = 0 then 0 else 2 := by rfl

/-- Repaired scalar numerator sequence $v_0 = -1$ and $v_i = 1$ ($i \ge 1$) of the H-fraction of
`goldenShift 3`. -/
def goldenShift3V (i : ℕ) : ℤ := if i = 0 then -1 else 1

/-- Definitional unfolding of `goldenShift3V`. -/
theorem goldenShift3V_def (i : ℕ) : goldenShift3V i = if i = 0 then -1 else 1 := by rfl

/-- Denominator companion polynomials $U_{2m} = 2$ and $U_{2m+1} = 1 - X + 2 X^2$ of the
`2`-periodic H-fraction of `goldenShift 3`. -/
noncomputable def goldenShift3U (i : ℕ) : ℤ[X] :=
  if i % 2 = 0 then 2 else 1 - Polynomial.X + 2 * Polynomial.X ^ 2

/-- Definitional unfolding of `goldenShift3U`. -/
theorem goldenShift3U_def (i : ℕ) :
    goldenShift3U i = if i % 2 = 0 then 2 else 1 - Polynomial.X + 2 * Polynomial.X ^ 2 := by rfl

@[simp, grind =] theorem goldenShift3K_add_two (i : ℕ) :
    goldenShift3K (i + 2) = goldenShift3K i := by simp [goldenShift3K_def, Nat.add_mod_right]
@[simp, grind =] theorem goldenShift3U_add_two (i : ℕ) :
    goldenShift3U (i + 2) = goldenShift3U i := by simp [goldenShift3U_def, Nat.add_mod_right]
@[simp, grind =] theorem goldenShift3V_succ_add_two (i : ℕ) :
    goldenShift3V (i + 1 + 2) = goldenShift3V (i + 1) := by simp [goldenShift3V_def]

/-- H-fraction admissibility (`deg U_i ≤ k_i`) of `(goldenShift3K, goldenShift3U)`. -/
theorem isHFractionAdmissible_goldenShift3U :
    PowerSeries.IsHFractionAdmissible goldenShift3K goldenShift3U := by
  rw [PowerSeries.isHFractionAdmissible_def]; intro i d hd
  rw [goldenShift3K_def] at hd; rw [goldenShift3U_def]
  by_cases h : i % 2 = 0 <;> simp only [h, ↓reduceIte] at hd ⊢
  · rw [show (2 : ℤ[X]) = Polynomial.C 2 by norm_num, Polynomial.coeff_C,
      ite_eq_right (by omega : d ≠ 0)]
  · rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
      show (2 : ℤ[X]) * Polynomial.X ^ 2 = Polynomial.C 2 * Polynomial.X ^ 2 by norm_num,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num

private lemma neg_goldenShift_three_system :
    let Y : ℤ⟦X⟧ := -goldenShift 3
    let H₁ : ℤ⟦X⟧ := PowerSeries.X ^ 2 * Ring.inverse
      (1 + PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 4 * Y)
    Y = Ring.inverse (1 + 2 * PowerSeries.X - PowerSeries.X ^ 2 * H₁) := by
  intro Y H₁
  set D₁ : ℤ⟦X⟧ :=
    1 + PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 4 * Y
  have hD₁ : IsUnit D₁ := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [D₁, constantCoeff_X_pow_pos_gr (by omega : 1 ≤ 2),
      constantCoeff_X_pow_pos_gr (by omega : 1 ≤ 3), constantCoeff_X_pow_pos_gr (by omega : 1 ≤ 4)]
  have hYD₁ : Y * ((1 + 2 * PowerSeries.X) * D₁ - PowerSeries.X ^ 4) = D₁ := by
    dsimp [Y, D₁]; linear_combination -(1 + 2 * PowerSeries.X) * goldenShift_three_quadratic
  refine eq_ringInverse_of_mul_eq_one_gr ?_
  calc Y * (1 + 2 * PowerSeries.X - PowerSeries.X ^ 2 * H₁)
      = Y * (((1 + 2 * PowerSeries.X) * D₁ - PowerSeries.X ^ 4) * Ring.inverse D₁) := by
        have h1 := Ring.mul_inverse_cancel D₁ hD₁
        dsimp [H₁]; congr 1; linear_combination -(1 + 2 * PowerSeries.X) * h1
    _ = (Y * ((1 + 2 * PowerSeries.X) * D₁ - PowerSeries.X ^ 4)) * Ring.inverse D₁ := by ring
    _ = 1 := by rw [hYD₁]; exact Ring.mul_inverse_cancel D₁ hD₁

/-- With all-positive numerators `v ≡ 1`, `hFraction (fun _ ↦ 1) goldenShift3K goldenShift3U`
evaluates to `-goldenShift 3`. -/
theorem pos_hFraction_goldenShift3_eq_neg :
    PowerSeries.hFraction (fun _ ↦ (1 : ℤ)) goldenShift3K goldenShift3U = -goldenShift 3 := by
  symm
  set Y : ℤ⟦X⟧ := -goldenShift 3
  set H₁ : ℤ⟦X⟧ := PowerSeries.X ^ 2 * Ring.inverse
    (1 + PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 4 * Y)
  let H : ℕ → ℤ⟦X⟧ := fun j ↦ if j % 2 = 0 then Y else H₁
  refine PowerSeries.eq_hFraction_of_periodic (H := H) (p := 2) (by omega)
    (fun _ ↦ rfl) goldenShift3K_add_two goldenShift3U_add_two (fun j hj ↦ ?_) rfl
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [H, Nat.zero_mod, ↓reduceIte, Nat.one_mod, one_ne_zero, map_one,
      goldenShift3K_def, pow_zero, one_mul, goldenShift3U_def, coe_two_poly_gr, zero_add]
    rw [show 1 + PowerSeries.X * (2 : ℤ⟦X⟧) - PowerSeries.X ^ 2 * H₁ =
      1 + 2 * PowerSeries.X - PowerSeries.X ^ 2 * H₁ by ring]
    exact neg_goldenShift_three_system
  · simp only [H, Nat.one_mod, one_ne_zero, ↓reduceIte, Nat.mod_self, map_one,
      goldenShift3K_def, one_mul, goldenShift3U_def, Polynomial.coe_add, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_mul, coe_two_poly_gr,
      Polynomial.coe_pow]
    dsimp [H₁]; congr 2; ring

/-- Disproof of the unnegated `v_0 = 1` H-fraction identity for `goldenShift 3`:
`goldenShift 3` has constant coefficient `-1`, whereas `hFraction (fun _ ↦ 1) ...` has constant
coefficient `1`. -/
theorem goldenShift_three_ne_pos_hFraction :
    goldenShift 3 ≠ PowerSeries.hFraction (fun _ ↦ (1 : ℤ)) goldenShift3K goldenShift3U := by
  rw [pos_hFraction_goldenShift3_eq_neg]; intro h
  have hc := congrArg PowerSeries.constantCoeff h
  rw [map_neg, goldenShift_def, constantCoeff_seriesShift, coeff_three_goldenQSeries] at hc
  omega

/-- Repaired `2`-periodic H-fraction expansion of `goldenShift 3` with `goldenShift3V 0 = -1` and
`goldenShift3V i = 1` for `i ≥ 1`. -/
theorem goldenShift_three_eq_hFraction :
    goldenShift 3 = PowerSeries.hFraction goldenShift3V goldenShift3K goldenShift3U := by
  have hpos := pos_hFraction_goldenShift3_eq_neg
  rw [PowerSeries.hFraction_step] at hpos ⊢
  have hv_tail : (fun i ↦ goldenShift3V (i + 1)) = fun _ ↦ (1 : ℤ) := funext fun _ ↦ rfl
  have hv0 : goldenShift3V 0 = -1 := rfl
  rw [hv_tail, hv0, map_neg, map_one, neg_one_mul]; rw [map_one, one_mul] at hpos
  linear_combination hpos

/-! ### Shifted Hankel Determinants $\Delta_n^{(\ell)}(G)$ ($\ell \le 4$) and Uniqueness -/

/-- Contiguity identity $\Delta_{n + 2}(G) = (-1)^n \Delta_n^{(1)}(G)$ for all `n : ℕ`. -/
theorem hankelDet_goldenQSeries_add_two_eq_one (n : ℕ) :
    PowerSeries.hankelDet goldenQSeries (n + 2) 0 =
      (-1 : ℤ) ^ n * PowerSeries.hankelDet goldenQSeries n 1 := by
  set F₁ : ℤ⟦X⟧ := Ring.inverse (1 + PowerSeries.X * goldenQSeries)
  have hG : goldenQSeries =
      (PowerSeries.X : ℤ⟦X⟧) ^ 0 * Ring.inverse (1 - PowerSeries.X ^ (0 + 2) * F₁) := by
    rw [pow_zero, one_mul, zero_add]
    exact eq_ringInverse_of_mul_eq_one_gr goldenQSeries_mul_step_one
  have hF₁ : F₁ = (PowerSeries.X : ℤ⟦X⟧) ^ 0 *
      Ring.inverse (1 + PowerSeries.X * ((1 : ℤ[X]) : ℤ⟦X⟧) -
        PowerSeries.X ^ (0 + 2) * (-goldenShift 1)) := by
    rw [pow_zero, one_mul, zero_add, Polynomial.coe_one, mul_one]; dsimp [F₁]; congr 1
    calc 1 + PowerSeries.X * goldenQSeries
        = 1 + PowerSeries.X * (1 + PowerSeries.X * goldenShift 1) := by
          rw [show 1 + PowerSeries.X * goldenShift 1 = goldenQSeries by
            linear_combination X_mul_goldenShift_one]
      _ = (1 + PowerSeries.X) - PowerSeries.X ^ 2 * (-goldenShift 1) := by ring
  have hs1 := PowerSeries.hankelDet_X_pow_mul_inv_sub (k := 0) (P := (1 : ℤ⟦X⟧)) (by simp)
    (fun d hd ↦ by rw [PowerSeries.coeff_one, ite_eq_right (by omega)]) F₁ (n + 1)
  have hs2 := PowerSeries.hankelDet_X_pow_mul_inv_one_add_X_mul (k := 0) (U := (1 : ℤ[X]))
    (fun d hd ↦ by rw [Polynomial.coeff_one, ite_eq_right (by omega)]) (-goldenShift 1) n
  conv_lhs => rw [hG, show n + 2 = (n + 1) + 0 + 1 by omega]
  rw [hs1, hF₁, show n + 1 = n + 0 + 1 by omega, hs2, PowerSeries.hankelDet_neg,
    hankelDet_goldenShift, zero_add]; simp

/-- Contiguity identity $\Delta_n(G) = (-1)^n \Delta_{n - 2}^{(1)}(G)$ for `2 ≤ n`. -/
theorem hankelDet_goldenQSeries_eq_neg_one_pow_mul_one {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.hankelDet goldenQSeries n 0 =
      (-1 : ℤ) ^ n * PowerSeries.hankelDet goldenQSeries (n - 2) 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel, hankelDet_goldenQSeries_add_two_eq_one, pow_add,
    show (-1 : ℤ) ^ 2 = 1 by norm_num, mul_one]

private lemma hankelDet_goldenQSeries_two_base_and_step :
    PowerSeries.hankelDet goldenQSeries 0 2 = 1 ∧
      PowerSeries.hankelDet goldenQSeries 1 2 = 1 ∧
      PowerSeries.hankelDet goldenQSeries 2 2 = 1 ∧
      PowerSeries.hankelDet goldenQSeries 3 2 = 0 ∧
      ∀ n : ℕ, PowerSeries.hankelDet goldenQSeries (n + 4) 2 =
        -PowerSeries.hankelDet goldenQSeries n 2 := by
  set G₂ : ℤ⟦X⟧ := goldenShift 2
  set F₁ : ℤ⟦X⟧ := Ring.inverse (1 + PowerSeries.X + PowerSeries.X ^ 3 * G₂)
  set F₂ : ℤ⟦X⟧ := PowerSeries.X * G₂
  have hG₂ : G₂ = (PowerSeries.X : ℤ⟦X⟧) ^ 0 *
      Ring.inverse (1 + PowerSeries.X * (goldenShift2U 0 : ℤ⟦X⟧) -
        PowerSeries.X ^ (0 + 2) * F₁) := by
    rw [pow_zero, one_mul, zero_add, goldenShift2U_def]; simp only [Nat.zero_mod,
      OfNat.zero_ne_ofNat, ↓reduceIte, Polynomial.coe_one, mul_one]
    exact eq_ringInverse_of_mul_eq_one_gr goldenShift_two_mul_step_one
  have hF₁ : F₁ = (PowerSeries.X : ℤ⟦X⟧) ^ 0 *
      Ring.inverse (1 + PowerSeries.X * (goldenShift2U 1 : ℤ⟦X⟧) -
        PowerSeries.X ^ (0 + 2) * (-F₂)) := by
    rw [pow_zero, one_mul, zero_add, goldenShift2U_def]; simp only [Nat.one_mod,
      OfNat.one_ne_ofNat, ↓reduceIte, Polynomial.coe_one, mul_one]; dsimp [F₁, F₂]; congr 1; ring
  have hF₂ : F₂ = (PowerSeries.X : ℤ⟦X⟧) ^ 1 *
      Ring.inverse (1 + PowerSeries.X * (goldenShift2U 2 : ℤ⟦X⟧) -
        PowerSeries.X ^ (1 + 2) * (-G₂)) := by
    rw [pow_one, goldenShift2U_def]; simp only [show 2 % 3 = 2 from rfl, ↓reduceIte,
      Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]; dsimp [F₂, G₂]
    have hinv : goldenShift 2 = Ring.inverse
        (1 + PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 * goldenShift 2) :=
      eq_ringInverse_of_mul_eq_one_gr (by linear_combination goldenShift_two_quadratic)
    conv_lhs => rw [hinv]
    congr 2; ring
  have hsh : ∀ m, PowerSeries.hankelDet goldenQSeries m 2 = PowerSeries.hankelDet G₂ m 0 :=
    fun m ↦ by simp [G₂]
  have hsG : ∀ m, PowerSeries.hankelDet G₂ (m + 1) 0 = PowerSeries.hankelDet F₁ m 0 := fun m ↦ by
    conv_lhs => rw [hG₂, show m + 1 = m + 0 + 1 by omega]
    simpa using PowerSeries.hankelDet_X_pow_mul_inv_one_add_X_mul (k := 0)
      (isHFractionAdmissible_goldenShift2U 0) F₁ m
  have hsF1 : ∀ m, PowerSeries.hankelDet F₁ (m + 1) 0 =
      (-1 : ℤ) ^ m * PowerSeries.hankelDet F₂ m 0 := fun m ↦ by
    conv_lhs => rw [hF₁, show m + 1 = m + 0 + 1 by omega]
    rw [PowerSeries.hankelDet_X_pow_mul_inv_one_add_X_mul (k := 0)
      (isHFractionAdmissible_goldenShift2U 1) (-F₂) m, PowerSeries.hankelDet_neg]; simp
  refine ⟨by simp, by rw [hsh, hsG 0]; simp, by rw [hsh, hsG 1, hsF1 0]; simp, ?_, fun n ↦ ?_⟩
  · rw [hsh, hsG 2, hsF1 1, hF₂,
      PowerSeries.hankelDet_X_pow_mul_inv_one_add_X_mul_eq_zero (k := 1) (n := 1) le_rfl le_rfl]
    simp
  · rw [hsh (n + 4), hsh n, hsG (n + 3), hsF1 (n + 2), hF₂, show n + 2 = n + 1 + 1 by omega,
      PowerSeries.hankelDet_X_pow_mul_inv_one_add_X_mul (k := 1)
        (isHFractionAdmissible_goldenShift2U 2) (-G₂) n, PowerSeries.hankelDet_neg]
    have hsign : (-1 : ℤ) ^ (n + 2) * ((-1 : ℤ) ^ (1 * (1 + 1) / 2) * (-1 : ℤ) ^ n) = -1 := by
      rw [show 1 * (1 + 1) / 2 = 1 from rfl, pow_one]
      calc (-1 : ℤ) ^ (n + 2) * (-1 * (-1 : ℤ) ^ n)
          = -((-1 : ℤ) ^ (n + 2 + n)) := by rw [pow_add]; ring
        _ = -1 := by rw [show n + 2 + n = 2 * (n + 1) by omega, pow_mul, neg_one_sq, one_pow]
    linear_combination PowerSeries.hankelDet G₂ n 0 * hsign

private lemma hankelDet_goldenQSeries_three_base_and_step :
    PowerSeries.hankelDet goldenQSeries 0 3 = 1 ∧
      PowerSeries.hankelDet goldenQSeries 1 3 = -1 ∧
      PowerSeries.hankelDet goldenQSeries 2 3 = 0 ∧
      PowerSeries.hankelDet goldenQSeries 3 3 = 0 ∧
      ∀ n : ℕ, PowerSeries.hankelDet goldenQSeries (n + 4) 3 =
        -PowerSeries.hankelDet goldenQSeries n 3 := by
  set Y : ℤ⟦X⟧ := -goldenShift 3
  set H₁ : ℤ⟦X⟧ := PowerSeries.X ^ 2 * Ring.inverse
    (1 + PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 4 * Y)
  have hY : Y = (PowerSeries.X : ℤ⟦X⟧) ^ 0 *
      Ring.inverse (1 + PowerSeries.X * (goldenShift3U 0 : ℤ⟦X⟧) -
        PowerSeries.X ^ (0 + 2) * H₁) := by
    rw [pow_zero, one_mul, zero_add, goldenShift3U_def]; simp only [Nat.zero_mod, ↓reduceIte,
      coe_two_poly_gr]
    rw [show 1 + PowerSeries.X * (2 : ℤ⟦X⟧) - PowerSeries.X ^ 2 * H₁ =
      1 + 2 * PowerSeries.X - PowerSeries.X ^ 2 * H₁ by ring]
    exact neg_goldenShift_three_system
  have hH₁ : H₁ = (PowerSeries.X : ℤ⟦X⟧) ^ 2 *
      Ring.inverse (1 + PowerSeries.X * (goldenShift3U 1 : ℤ⟦X⟧) -
        PowerSeries.X ^ (2 + 2) * Y) := by
    rw [goldenShift3U_def]; simp only [Nat.one_mod, one_ne_zero, ↓reduceIte, Polynomial.coe_add,
      Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_mul,
      coe_two_poly_gr, Polynomial.coe_pow]; dsimp [H₁]; congr 2; ring
  have hsh : ∀ m, PowerSeries.hankelDet goldenQSeries m 3 =
      (-1 : ℤ) ^ m * PowerSeries.hankelDet Y m 0 := fun m ↦ by
    rw [← zero_add 3, ← hankelDet_goldenShift 3 m 0,
      show goldenShift 3 = -Y by dsimp [Y]; ring, PowerSeries.hankelDet_neg]
  have hsY : ∀ m, PowerSeries.hankelDet Y (m + 1) 0 = PowerSeries.hankelDet H₁ m 0 := fun m ↦ by
    conv_lhs => rw [hY, show m + 1 = m + 0 + 1 by omega]
    simpa using PowerSeries.hankelDet_X_pow_mul_inv_one_add_X_mul (k := 0)
      (isHFractionAdmissible_goldenShift3U 0) H₁ m
  refine ⟨by simp, by rw [hsh 1, hsY 0]; simp, ?_, ?_, fun n ↦ ?_⟩
  · rw [hsh 2, hsY 1, hH₁,
      PowerSeries.hankelDet_X_pow_mul_inv_one_add_X_mul_eq_zero (k := 2) (n := 1) le_rfl
        (by omega), mul_zero]
  · rw [hsh 3, hsY 2, hH₁,
      PowerSeries.hankelDet_X_pow_mul_inv_one_add_X_mul_eq_zero (k := 2) (n := 2) (by omega)
        le_rfl, mul_zero]
  · rw [hsh (n + 4), hsh n, hsY (n + 3), hH₁, show n + 3 = n + 2 + 1 by omega,
      PowerSeries.hankelDet_X_pow_mul_inv_one_add_X_mul (k := 2)
        (isHFractionAdmissible_goldenShift3U 1) Y n]
    have hsign : (-1 : ℤ) ^ (n + 4) * (-1 : ℤ) ^ (2 * (2 + 1) / 2) = -((-1 : ℤ) ^ n) := by
      rw [pow_add, show (-1 : ℤ) ^ 4 = 1 by norm_num, mul_one,
        show 2 * (2 + 1) / 2 = 3 from rfl, show (-1 : ℤ) ^ 3 = -1 by norm_num, mul_neg_one]
    linear_combination PowerSeries.hankelDet Y n 0 * hsign

private lemma mod_eight_period {d : ℕ → ℤ} (hper : ∀ m, d (m + 8) = d m) (q r : ℕ) :
    d (r + 8 * q) = d r := by
  induction q with
  | zero => simp
  | succ q ih => rw [show r + 8 * (q + 1) = (r + 8 * q) + 8 by omega, hper, ih]

private lemma eval_antiperiodic_four (d : ℕ → ℤ) (hanti : ∀ n, d (n + 4) = -d n)
    (v : Fin 8 → ℤ) (hv0 : d 0 = v 0) (hv1 : d 1 = v 1) (hv2 : d 2 = v 2) (hv3 : d 3 = v 3)
    (hv4 : -v 0 = v 4) (hv5 : -v 1 = v 5) (hv6 : -v 2 = v 6) (hv7 : -v 3 = v 7) (n : ℕ) :
    d n = v ⟨n % 8, Nat.mod_lt n (by omega)⟩ := by
  have hper : ∀ m, d (m + 8) = d m := fun m ↦ by
    rw [show m + 8 = (m + 4) + 4 by omega, hanti, hanti, neg_neg]
  conv_lhs => rw [← Nat.mod_add_div n 8, mod_eight_period hper (n / 8) (n % 8)]
  rcases (by omega : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
      n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) with h | h | h | h | h | h | h | h
  · simp [h, hv0]
  · simp [h, hv1]
  · simp [h, hv2]
  · simp [h, hv3]
  · simp only [h]; exact (hanti 0).trans (hv0 ▸ hv4)
  · simp only [h]; exact (hanti 1).trans (hv1 ▸ hv5)
  · simp only [h]; exact (hanti 2).trans (hv2 ▸ hv6)
  · simp only [h]; exact (hanti 3).trans (hv3 ▸ hv7)

/-- Period-`8` evaluation of $\Delta_n^{(2)}(G)$:
`1, 1, 1, 0, -1, -1, -1, 0, ...` for `n = 0, 1, 2, ...`. -/
theorem hankelDet_goldenQSeries_two (n : ℕ) :
    PowerSeries.hankelDet goldenQSeries n 2 =
      (![1, 1, 1, 0, -1, -1, -1, 0] : Fin 8 → ℤ) ⟨n % 8, Nat.mod_lt n (by omega)⟩ := by
  obtain ⟨h0, h1, h2, h3, hstep⟩ := hankelDet_goldenQSeries_two_base_and_step
  exact eval_antiperiodic_four (fun m ↦ PowerSeries.hankelDet goldenQSeries m 2) hstep
    ![1, 1, 1, 0, -1, -1, -1, 0] h0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide) n

/-- Period-`8` evaluation of $\Delta_n^{(3)}(G)$:
`1, -1, 0, 0, -1, 1, 0, 0, ...` for `n = 0, 1, 2, ...`. -/
theorem hankelDet_goldenQSeries_three (n : ℕ) :
    PowerSeries.hankelDet goldenQSeries n 3 =
      (![1, -1, 0, 0, -1, 1, 0, 0] : Fin 8 → ℤ) ⟨n % 8, Nat.mod_lt n (by omega)⟩ := by
  obtain ⟨h0, h1, h2, h3, hstep⟩ := hankelDet_goldenQSeries_three_base_and_step
  exact eval_antiperiodic_four (fun m ↦ PowerSeries.hankelDet goldenQSeries m 3) hstep
    ![1, -1, 0, 0, -1, 1, 0, 0] h0 h1 h2 h3 (by decide) (by decide) (by decide) (by decide) n

/-- Period-`8` evaluation of $\Delta_n^{(1)}(G)$:
`1, 0, -1, 1, -1, 0, 1, -1, ...` for `n = 0, 1, 2, ...`. -/
theorem hankelDet_goldenQSeries_one (n : ℕ) :
    PowerSeries.hankelDet goldenQSeries n 1 =
      (![1, 0, -1, 1, -1, 0, 1, -1] : Fin 8 → ℤ) ⟨n % 8, Nat.mod_lt n (by omega)⟩ := by
  obtain ⟨hd0, hd1, hd2, hd3, hstep2⟩ := hankelDet_goldenQSeries_two_base_and_step
  have hrel : ∀ m, PowerSeries.hankelDet goldenQSeries (m + 2) 1 =
      (-1 : ℤ) ^ (m + 1) * PowerSeries.hankelDet goldenQSeries m 2 := fun m ↦ by
    simpa [goldenQSeries_def] using hankelDet_metallicQSeries_add_succ_shift (k := 1) le_rfl m
  have hb1 : PowerSeries.hankelDet goldenQSeries 1 1 = 0 := by
    rw [goldenQSeries_def]; exact hankelDet_metallicQSeries_shift_eq_zero_of_le le_rfl le_rfl le_rfl
  have hb2 : PowerSeries.hankelDet goldenQSeries 2 1 = -1 := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, hrel 0, hd0]; simp
  have hb3 : PowerSeries.hankelDet goldenQSeries 3 1 = 1 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, hrel 1, hd1]; simp
  refine eval_antiperiodic_four (fun m ↦ PowerSeries.hankelDet goldenQSeries m 1) (fun m ↦ ?_)
    ![1, 0, -1, 1, -1, 0, 1, -1] (by simp) hb1 (by rw [hb2]; rfl) (by rw [hb3]; rfl)
    (by decide) (by decide) (by decide) (by decide) n
  rcases m with _ | _ | k
  · rw [show 0 + 4 = 2 + 2 from rfl, hrel 2, hd2]; simp
  · rw [show 1 + 4 = 3 + 2 from rfl, hrel 3, hd3, hb1]; simp
  · rw [show k + 2 + 4 = (k + 4) + 2 by omega, hrel (k + 4), hrel k, hstep2 k,
      show k + 4 + 1 = (k + 1) + 4 by omega, pow_add, show (-1 : ℤ) ^ 4 = 1 by norm_num]; ring

/-- Period-`8` evaluation of $\Delta_n(G) = \Delta_n^{(0)}(G)$:
`1, 1, 1, 0, -1, -1, -1, 0, ...` for `n = 0, 1, 2, ...`. -/
theorem hankelDet_goldenQSeries_zero (n : ℕ) :
    PowerSeries.hankelDet goldenQSeries n 0 =
      (![1, 1, 1, 0, -1, -1, -1, 0] : Fin 8 → ℤ) ⟨n % 8, Nat.mod_lt n (by omega)⟩ := by
  have h1 : PowerSeries.hankelDet goldenQSeries 1 0 = 1 := by
    rw [PowerSeries.hankelDet_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_goldenQSeries]
  have hstep1 : ∀ k, PowerSeries.hankelDet goldenQSeries (k + 4) 1 =
      -PowerSeries.hankelDet goldenQSeries k 1 := fun k ↦ by
    simp only [hankelDet_goldenQSeries_one]
    simpa only [Nat.add_mod k 4 8] using (by decide : ∀ r : Fin 8,
      (![1, 0, -1, 1, -1, 0, 1, -1] : Fin 8 → ℤ) ⟨(r + 4) % 8, Nat.mod_lt _ (by omega)⟩ =
        -![1, 0, -1, 1, -1, 0, 1, -1] r) ⟨k % 8, Nat.mod_lt k (by omega)⟩
  refine eval_antiperiodic_four (fun m ↦ PowerSeries.hankelDet goldenQSeries m 0) (fun m ↦ ?_)
    ![1, 1, 1, 0, -1, -1, -1, 0] (by simp) h1
    (by rw [hankelDet_goldenQSeries_add_two_eq_one 0]; simp)
    (by rw [hankelDet_goldenQSeries_add_two_eq_one 1, hankelDet_goldenQSeries_one]; decide)
    (by decide) (by decide) (by decide) (by decide) n
  rcases m with _ | _ | k
  · rw [show 0 + 4 = 2 + 2 from rfl, hankelDet_goldenQSeries_add_two_eq_one 2,
      hankelDet_goldenQSeries_one]; decide
  · rw [show 1 + 4 = 3 + 2 from rfl, hankelDet_goldenQSeries_add_two_eq_one 3,
      hankelDet_goldenQSeries_one, h1]; decide
  · rw [show k + 2 + 4 = (k + 4) + 2 by omega, hankelDet_goldenQSeries_add_two_eq_one (k + 4),
      hankelDet_goldenQSeries_add_two_eq_one k, pow_add, show (-1 : ℤ) ^ 4 = 1 by norm_num,
      mul_one, hstep1 k]; ring

/-- Equality $\Delta_n(G) = \Delta_n^{(2)}(G)$ for all `n : ℕ`. -/
theorem hankelDet_goldenQSeries_zero_eq_two (n : ℕ) :
    PowerSeries.hankelDet goldenQSeries n 0 = PowerSeries.hankelDet goldenQSeries n 2 := by
  rw [hankelDet_goldenQSeries_zero, hankelDet_goldenQSeries_two]

/-- `4`-antiperiodicity $\Delta_{n + 4}^{(\ell)}(G) = -\Delta_n^{(\ell)}(G)$ for `ℓ < 4` and all
`n : ℕ`. -/
theorem hankelDet_goldenQSeries_add_four {ℓ : ℕ} (hℓ : ℓ < 4) (n : ℕ) :
    PowerSeries.hankelDet goldenQSeries (n + 4) ℓ =
      -PowerSeries.hankelDet goldenQSeries n ℓ := by
  rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3) with rfl | rfl | rfl | rfl
  · rw [hankelDet_goldenQSeries_zero_eq_two, hankelDet_goldenQSeries_zero_eq_two]
    exact hankelDet_goldenQSeries_two_base_and_step.2.2.2.2 n
  · simp only [hankelDet_goldenQSeries_one]
    simpa only [Nat.add_mod n 4 8] using (by decide : ∀ r : Fin 8,
      (![1, 0, -1, 1, -1, 0, 1, -1] : Fin 8 → ℤ) ⟨(r + 4) % 8, Nat.mod_lt _ (by omega)⟩ =
        -![1, 0, -1, 1, -1, 0, 1, -1] r) ⟨n % 8, Nat.mod_lt n (by omega)⟩
  · exact hankelDet_goldenQSeries_two_base_and_step.2.2.2.2 n
  · exact hankelDet_goldenQSeries_three_base_and_step.2.2.2.2 n

/-- `8`-periodicity $\Delta_{n + 8}^{(\ell)}(G) = \Delta_n^{(\ell)}(G)$ for `ℓ < 4` and all `n : ℕ`.
-/
theorem hankelDet_goldenQSeries_add_eight {ℓ : ℕ} (hℓ : ℓ < 4) (n : ℕ) :
    PowerSeries.hankelDet goldenQSeries (n + 8) ℓ =
      PowerSeries.hankelDet goldenQSeries n ℓ := by
  rw [show n + 8 = (n + 4) + 4 by omega, hankelDet_goldenQSeries_add_four hℓ,
    hankelDet_goldenQSeries_add_four hℓ, neg_neg]

private lemma vec_mem_three {v : Fin 8 → ℤ} (h : ∀ i : Fin 8, v i ∈ ({-1, 0, 1} : Set ℤ))
    (n : ℕ) : v ⟨n % 8, Nat.mod_lt n (by omega)⟩ ∈ ({-1, 0, 1} : Set ℤ) :=
  h ⟨n % 8, Nat.mod_lt n (by omega)⟩

/-- Every shifted Hankel determinant $\Delta_n^{(\ell)}(G)$ with `ℓ < 4` lies in `{-1, 0, 1}`. -/
theorem hankelDet_goldenQSeries_mem {ℓ : ℕ} (hℓ : ℓ < 4) (n : ℕ) :
    PowerSeries.hankelDet goldenQSeries n ℓ ∈ ({-1, 0, 1} : Set ℤ) := by
  rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3) with rfl | rfl | rfl | rfl
  · rw [hankelDet_goldenQSeries_zero]; exact vec_mem_three (by decide) n
  · rw [hankelDet_goldenQSeries_one]; exact vec_mem_three (by decide) n
  · rw [hankelDet_goldenQSeries_two]; exact vec_mem_three (by decide) n
  · rw [hankelDet_goldenQSeries_three]; exact vec_mem_three (by decide) n

/-- Metallic contiguity relation at `k = 1` (`1 ≤ ℓ ≤ 2`):
$\Delta_n^{(\ell)}(G) = (-1)^{n + (2\ell + 2)/2} \Delta_{n + 2}^{(\ell - 1)}(G)$. -/
theorem hankelDet_goldenQSeries_contiguity {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ 2) (n : ℕ) :
    PowerSeries.hankelDet goldenQSeries n ℓ =
      (-1 : ℤ) ^ (n + 1 * (1 + 2 * ℓ + 1) / 2) *
        PowerSeries.hankelDet goldenQSeries (n + 2) (ℓ - 1) := by
  rcases (by omega : ℓ = 1 ∨ ℓ = 2) with rfl | rfl
  · rw [show 1 * (1 + 2 * 1 + 1) / 2 = 2 from rfl, show 1 - 1 = 0 from rfl,
      hankelDet_goldenQSeries_add_two_eq_one, ← mul_assoc, ← pow_add,
      show n + 2 + n = 2 * (n + 1) by omega, pow_mul, neg_one_sq, one_pow, one_mul]
  · have hrel : PowerSeries.hankelDet goldenQSeries (n + 2) 1 =
        (-1 : ℤ) ^ (n + 1) * PowerSeries.hankelDet goldenQSeries n 2 := by
      simpa [goldenQSeries_def] using hankelDet_metallicQSeries_add_succ_shift (k := 1) le_rfl n
    rw [show 1 * (1 + 2 * 2 + 1) / 2 = 3 from rfl, show 2 - 1 = 1 from rfl, hrel, ← mul_assoc,
      ← pow_add, show n + 3 + (n + 1) = 2 * (n + 2) by omega, pow_mul, neg_one_sq, one_pow,
      one_mul]

private lemma hankelDet_four_mul_of_antiperiodic {ℓ : ℕ} (hℓ : ℓ < 4) {c₀ c₁ c₂ c₃ : ℤ}
    (h0 : PowerSeries.hankelDet goldenQSeries 0 ℓ = c₀)
    (h1 : PowerSeries.hankelDet goldenQSeries 1 ℓ = c₁)
    (h2 : PowerSeries.hankelDet goldenQSeries 2 ℓ = c₂)
    (h3 : PowerSeries.hankelDet goldenQSeries 3 ℓ = c₃) (r : ℕ) :
    PowerSeries.hankelDet goldenQSeries (4 * r) ℓ = (-1 : ℤ) ^ r * c₀ ∧
      PowerSeries.hankelDet goldenQSeries (4 * r + 1) ℓ = (-1 : ℤ) ^ r * c₁ ∧
      PowerSeries.hankelDet goldenQSeries (4 * r + 2) ℓ = (-1 : ℤ) ^ r * c₂ ∧
      PowerSeries.hankelDet goldenQSeries (4 * r + 3) ℓ = (-1 : ℤ) ^ r * c₃ := by
  induction r with
  | zero => rw [Nat.mul_zero, zero_add, pow_zero, one_mul, one_mul, one_mul, one_mul]
            exact ⟨h0, h1, h2, h3⟩
  | succ r ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show 4 * (r + 1) = 4 * r + 4 by omega, hankelDet_goldenQSeries_add_four hℓ, ih.1,
        pow_succ]; ring
    · rw [show 4 * (r + 1) + 1 = (4 * r + 1) + 4 by omega, hankelDet_goldenQSeries_add_four hℓ,
        ih.2.1, pow_succ]; ring
    · rw [show 4 * (r + 1) + 2 = (4 * r + 2) + 4 by omega, hankelDet_goldenQSeries_add_four hℓ,
        ih.2.2.1, pow_succ]; ring
    · rw [show 4 * (r + 1) + 3 = (4 * r + 3) + 4 by omega, hankelDet_goldenQSeries_add_four hℓ,
        ih.2.2.2, pow_succ]; ring

private lemma diagHalfWall_golden_rat {m n : ℕ} (hn : 1 ≤ n) (hmn : n ≤ m) (hodd : Odd (m - n)) :
    PaperLib.NumberWall.diagHalfWall
        (fun k ↦ ((PowerSeries.coeff (k - 1) goldenQSeries : ℤ) : ℚ)) m n =
      ((PowerSeries.hankelDet goldenQSeries ((m - n + 1) / 2) (n - 1) : ℤ) : ℚ) := by
  rw [PaperLib.NumberWall.diagHalfWall_eq_hankelDet _ hn hmn hodd,
    PaperLib.NumberWall.hankelDet_def,
    show ((PowerSeries.hankelDet goldenQSeries ((m - n + 1) / 2) (n - 1) : ℤ) : ℚ) =
      Int.castRingHom ℚ (PowerSeries.hankelDet goldenQSeries ((m - n + 1) / 2) (n - 1)) from rfl,
    PowerSeries.map_hankelDet (Int.castRingHom ℚ) goldenQSeries, PowerSeries.hankelDet_eq_det]
  congr 1; ext p q
  rw [PaperLib.NumberWall.hankelMatrix_apply, PowerSeries.hankelMatrix_apply,
    PowerSeries.coeff_map, show n + (p : ℕ) + q - 1 = n - 1 + p + q by omega]
  rfl

private lemma sign_linear_solve {s x a : ℤ} (hs : s ^ 2 = 1) (heq : s * x = a) : x = s * a := by
  linear_combination s * heq - x * hs

private lemma hankelDet_goldenQSeries_four_blocks (r : ℕ) :
    PowerSeries.hankelDet goldenQSeries (4 * r) 4 = (-1 : ℤ) ^ r * (2 * (r : ℤ) + 1) ∧
      PowerSeries.hankelDet goldenQSeries (4 * r + 1) 4 = (-1 : ℤ) ^ r * (2 * (r : ℤ) + 2) ∧
      PowerSeries.hankelDet goldenQSeries (4 * r + 2) 4 = 0 ∧
      PowerSeries.hankelDet goldenQSeries (4 * r + 3) 4 =
        (-1 : ℤ) ^ (r + 1) * (2 * (r : ℤ) + 2) := by
  have h2_block := fun q ↦ hankelDet_four_mul_of_antiperiodic (ℓ := 2) (by omega)
    hankelDet_goldenQSeries_two_base_and_step.1 hankelDet_goldenQSeries_two_base_and_step.2.1
    hankelDet_goldenQSeries_two_base_and_step.2.2.1
    hankelDet_goldenQSeries_two_base_and_step.2.2.2.1 q
  have h3_block := fun q ↦ hankelDet_four_mul_of_antiperiodic (ℓ := 3) (by omega)
    hankelDet_goldenQSeries_three_base_and_step.1 hankelDet_goldenQSeries_three_base_and_step.2.1
    hankelDet_goldenQSeries_three_base_and_step.2.2.1
    hankelDet_goldenQSeries_three_base_and_step.2.2.2.1 q
  have hstep : ∀ q : ℕ, PowerSeries.hankelDet goldenQSeries (4 * q) 4 =
      (-1 : ℤ) ^ q * (2 * (q : ℤ) + 1) →
      PowerSeries.hankelDet goldenQSeries (4 * q + 1) 4 = (-1 : ℤ) ^ q * (2 * (q : ℤ) + 2) ∧
        PowerSeries.hankelDet goldenQSeries (4 * q + 2) 4 = 0 ∧
        PowerSeries.hankelDet goldenQSeries (4 * q + 3) 4 =
          (-1 : ℤ) ^ (q + 1) * (2 * (q : ℤ) + 2) ∧
        PowerSeries.hankelDet goldenQSeries (4 * (q + 1)) 4 =
          (-1 : ℤ) ^ (q + 1) * (2 * ((q + 1 : ℕ) : ℤ) + 1) := fun q hq0 ↦ by
    obtain ⟨_, h2_1, h2_2, h2_3⟩ := h2_block q; obtain ⟨h2_4, h2_5, _, _⟩ := h2_block (q + 1)
    obtain ⟨_, h3_1, h3_2, h3_3⟩ := h3_block q; have h3_4 := (h3_block (q + 1)).1
    rw [mul_one] at h2_1 h2_2 h2_4 h2_5 h3_4; rw [mul_zero] at h2_3 h3_2 h3_3
    have hs2 : ((-1 : ℤ) ^ q) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hs2' : ((-1 : ℤ) ^ (q + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hpow_succ : (-1 : ℤ) ^ (q + 1) = -((-1 : ℤ) ^ q) := by rw [pow_succ]; ring
    have hdj0 := PowerSeries.hankelDet_add_two_mul_hankelDet goldenQSeries (4 * q) 2
    rw [show 2 + 2 = 4 from rfl, show 2 + 1 = 3 from rfl, hq0, h2_2, h2_1, h3_1] at hdj0
    have hq1 : PowerSeries.hankelDet goldenQSeries (4 * q + 1) 4 =
        (-1 : ℤ) ^ q * (2 * (q : ℤ) + 2) :=
      sign_linear_solve hs2 (by linear_combination -hdj0 + (2 * (q : ℤ) + 2) * hs2)
    have hdj1 := PowerSeries.hankelDet_add_two_mul_hankelDet goldenQSeries (4 * q + 1) 2
    rw [show 2 + 2 = 4 from rfl, show 2 + 1 = 3 from rfl,
      show 4 * q + 1 + 2 = 4 * q + 3 by omega, show 4 * q + 1 + 1 = 4 * q + 2 by omega,
      h2_3, h2_2, h3_2] at hdj1
    have hq2 : PowerSeries.hankelDet goldenQSeries (4 * q + 2) 4 = 0 := by
      have hlin : (-1 : ℤ) ^ q * PowerSeries.hankelDet goldenQSeries (4 * q + 2) 4 = 0 := by
        linear_combination -hdj1
      simpa using sign_linear_solve hs2 hlin
    let b : ℕ → ℚ := fun k ↦ ((PowerSeries.coeff (k - 1) goldenQSeries : ℤ) : ℚ)
    have hif := (PaperLib.NumberWall.isDiagNumberWall_diagHalfWall b).2.2.1
      (8 * q + 6) (8 * q + 10) 3 5 (by omega) (by omega) (by omega)
    have hrect0 : ∀ m ∈ Finset.Icc (8 * q + 6) (8 * q + 10), ∀ n ∈ Finset.Icc 3 5,
        (m, n) ≠ (8 * q + 6, 5) → (m, n) ≠ (8 * q + 6, 3) →
        (m, n) ≠ (8 * q + 10, 3) → (m, n) ≠ (8 * q + 10, 5) →
        PaperLib.NumberWall.diagHalfWall b m n = 0 := fun m hm n hn c1 c2 c3 c4 ↦ by
      rw [Finset.mem_Icc] at hm hn
      by_cases hpar : ((m : ℤ) - n) % 2 = 0
      · exact PaperLib.NumberWall.diagHalfWall_of_parity b hpar
      · simp only [ne_eq, Prod.mk.injEq, not_and] at c1 c2 c3 c4
        rcases (by omega : (m = 8 * q + 8 ∧ n = 3) ∨ (m = 8 * q + 7 ∧ n = 4) ∨
            (m = 8 * q + 9 ∧ n = 4) ∨ (m = 8 * q + 8 ∧ n = 5)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [diagHalfWall_golden_rat (by omega) (by omega) ⟨4 * q + 2, by omega⟩,
            show (8 * q + 8 - 3 + 1) / 2 = 4 * q + 3 by omega, h2_3, Int.cast_zero]
        · rw [diagHalfWall_golden_rat (by omega) (by omega) ⟨4 * q + 1, by omega⟩,
            show (8 * q + 7 - 4 + 1) / 2 = 4 * q + 2 by omega, h3_2, Int.cast_zero]
        · rw [diagHalfWall_golden_rat (by omega) (by omega) ⟨4 * q + 2, by omega⟩,
            show (8 * q + 9 - 4 + 1) / 2 = 4 * q + 3 by omega, h3_3, Int.cast_zero]
        · rw [diagHalfWall_golden_rat (by omega) (by omega) ⟨4 * q + 1, by omega⟩,
            show (8 * q + 8 - 5 + 1) / 2 = 4 * q + 2 by omega, hq2, Int.cast_zero]
    have hcross := hif hrect0
    rw [diagHalfWall_golden_rat (by omega) (by omega) ⟨4 * q, by omega⟩,
      diagHalfWall_golden_rat (by omega) (by omega) ⟨4 * q + 3, by omega⟩,
      diagHalfWall_golden_rat (by omega) (by omega) ⟨4 * q + 1, by omega⟩,
      diagHalfWall_golden_rat (by omega) (by omega) ⟨4 * q + 2, by omega⟩,
      show (8 * q + 6 - 5 + 1) / 2 = 4 * q + 1 by omega,
      show (8 * q + 10 - 3 + 1) / 2 = 4 * (q + 1) by omega,
      show (8 * q + 6 - 3 + 1) / 2 = 4 * q + 2 by omega,
      show (8 * q + 10 - 5 + 1) / 2 = 4 * q + 3 by omega] at hcross
    have hcross_int : PowerSeries.hankelDet goldenQSeries (4 * q + 1) 4 *
        PowerSeries.hankelDet goldenQSeries (4 * (q + 1)) 2 =
        PowerSeries.hankelDet goldenQSeries (4 * q + 2) 2 *
          PowerSeries.hankelDet goldenQSeries (4 * q + 3) 4 := by exact_mod_cast hcross
    rw [hq1, h2_4, h2_2, hpow_succ] at hcross_int
    have hq3 : PowerSeries.hankelDet goldenQSeries (4 * q + 3) 4 =
        (-1 : ℤ) ^ (q + 1) * (2 * (q : ℤ) + 2) := by
      have hlin : (-1 : ℤ) ^ q * PowerSeries.hankelDet goldenQSeries (4 * q + 3) 4 =
          -(2 * (q : ℤ) + 2) := by linear_combination -hcross_int - (2 * (q : ℤ) + 2) * hs2
      rw [sign_linear_solve hs2 hlin, hpow_succ]; ring
    have hdj3 := PowerSeries.hankelDet_add_two_mul_hankelDet goldenQSeries (4 * q + 3) 2
    rw [show 2 + 2 = 4 from rfl, show 2 + 1 = 3 from rfl,
      show 4 * q + 3 + 2 = 4 * (q + 1) + 1 by omega, show 4 * q + 3 + 1 = 4 * (q + 1) by omega,
      hq3, h2_5, h2_4, h3_4] at hdj3
    have hq4 : PowerSeries.hankelDet goldenQSeries (4 * (q + 1)) 4 =
        (-1 : ℤ) ^ (q + 1) * (2 * ((q + 1 : ℕ) : ℤ) + 1) :=
      sign_linear_solve hs2' (by push_cast; linear_combination -hdj3 + (2 * (q : ℤ) + 3) * hs2')
    exact ⟨hq1, hq2, hq3, hq4⟩
  have h40 : ∀ q : ℕ, PowerSeries.hankelDet goldenQSeries (4 * q) 4 =
      (-1 : ℤ) ^ q * (2 * (q : ℤ) + 1) := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => exact (hstep q ih).2.2.2
  have hs := hstep r (h40 r); exact ⟨h40 r, hs.1, hs.2.1, hs.2.2.1⟩

/-- Closed-form evaluation of the fourth shifted Hankel sequence $\Delta_n^{(4)}(G)$
(`1, 2, 0, -2, -3, -4, 0, 4, 5, 6, 0, -6, ...`) for all `n : ℕ`. -/
theorem hankelDet_goldenQSeries_four (n : ℕ) :
    PowerSeries.hankelDet goldenQSeries n 4 =
      if n % 4 = 0 then (-1 : ℤ) ^ (n / 4) * (2 * ((n / 4 : ℕ) : ℤ) + 1)
      else if n % 4 = 1 then (-1 : ℤ) ^ (n / 4) * (2 * ((n / 4 : ℕ) : ℤ) + 2)
      else if n % 4 = 2 then 0
      else (-1 : ℤ) ^ (n / 4 + 1) * (2 * ((n / 4 : ℕ) : ℤ) + 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := hankelDet_goldenQSeries_four_blocks (n / 4)
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with hr | hr | hr | hr
  · conv_lhs => rw [show n = 4 * (n / 4) by omega]
    rw [h0, ite_eq_left hr]
  · conv_lhs => rw [show n = 4 * (n / 4) + 1 by omega]
    rw [h1, ite_eq_right (by omega), ite_eq_left hr]
  · conv_lhs => rw [show n = 4 * (n / 4) + 2 by omega]
    rw [h2]; simp [hr]
  · conv_lhs => rw [show n = 4 * (n / 4) + 3 by omega]
    rw [h3]; simp [hr]

private lemma isUnit_vec_entry {R : Type*} [CommRing R] {v : Fin 8 → ℤ} {r : ℕ}
    (h : v ⟨r % 8, Nat.mod_lt _ (by omega)⟩ = 1 ∨ v ⟨r % 8, Nat.mod_lt _ (by omega)⟩ = -1) :
    IsUnit ((v ⟨r % 8, Nat.mod_lt _ (by omega)⟩ : ℤ) : R) := by
  rcases h with heq | heq <;> rw [heq] <;> simp

/-- **Hankel uniqueness characterization of `goldenQSeries`** over any commutative ring `R`:
`goldenQSeries.map (Int.castRingHom R)` is the unique formal power series in `R⟦X⟧` whose first
four shifted Hankel determinant sequences match $\Delta_n^{(\ell)}(G)$ (`ℓ = 0, 1, 2, 3`). -/
theorem eq_map_goldenQSeries_iff_hankelDet {R : Type*} [CommRing R] (f : R⟦X⟧) :
    f = goldenQSeries.map (Int.castRingHom R) ↔
      ∀ ℓ < 4, ∀ n : ℕ,
        PowerSeries.hankelDet f n ℓ = ((PowerSeries.hankelDet goldenQSeries n ℓ : ℤ) : R) := by
  let g : R⟦X⟧ := goldenQSeries.map (Int.castRingHom R)
  have hg_det : ∀ ℓ n : ℕ, PowerSeries.hankelDet g n ℓ =
      ((PowerSeries.hankelDet goldenQSeries n ℓ : ℤ) : R) := fun ℓ n ↦ by
    simpa only [Int.coe_castRingHom] using
      (PowerSeries.map_hankelDet (Int.castRingHom R) goldenQSeries n ℓ).symm
  refine ⟨fun hf ℓ _ n ↦ hf ▸ hg_det ℓ n, fun hf ↦ ?_⟩
  refine PowerSeries.eq_of_forall_isUnit_hankelDet_minor (f := g) (g := f) fun m ↦ ?_
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · by_cases hk : k % 4 = 3
    · refine ⟨k, 2, by omega, by omega, ?_, (hf 2 (by omega) k).trans (hg_det 2 k).symm⟩
      rw [hg_det, hankelDet_goldenQSeries_two]; apply isUnit_vec_entry
      exact (by decide : ∀ r : Fin 8, r.1 % 4 = 2 →
        (![1, 1, 1, 0, -1, -1, -1, 0] : Fin 8 → ℤ) r = 1 ∨
        (![1, 1, 1, 0, -1, -1, -1, 0] : Fin 8 → ℤ) r = -1) _ (by dsimp; omega)
    · refine ⟨k + 1, 0, by omega, by omega, ?_,
        (hf 0 (by omega) (k + 1)).trans (hg_det 0 (k + 1)).symm⟩
      rw [Nat.add_sub_cancel, hg_det, hankelDet_goldenQSeries_zero]; apply isUnit_vec_entry
      exact (by decide : ∀ r : Fin 8, r.1 % 4 ≠ 3 →
        (![1, 1, 1, 0, -1, -1, -1, 0] : Fin 8 → ℤ) r = 1 ∨
        (![1, 1, 1, 0, -1, -1, -1, 0] : Fin 8 → ℤ) r = -1) _ (by dsimp; omega)
  · by_cases hk : k % 4 = 1
    · refine ⟨k, 3, by omega, by omega, ?_, (hf 3 (by omega) k).trans (hg_det 3 k).symm⟩
      rw [hg_det, hankelDet_goldenQSeries_three]; apply isUnit_vec_entry
      exact (by decide : ∀ r : Fin 8, r.1 % 4 = 0 →
        (![1, -1, 0, 0, -1, 1, 0, 0] : Fin 8 → ℤ) r = 1 ∨
        (![1, -1, 0, 0, -1, 1, 0, 0] : Fin 8 → ℤ) r = -1) _ (by dsimp; omega)
    · refine ⟨k + 1, 1, by omega, by omega, ?_,
        (hf 1 (by omega) (k + 1)).trans (hg_det 1 (k + 1)).symm⟩
      rw [Nat.add_sub_cancel, hg_det, hankelDet_goldenQSeries_one]; apply isUnit_vec_entry
      exact (by decide : ∀ r : Fin 8, r.1 % 4 ≠ 1 →
        (![1, 0, -1, 1, -1, 0, 1, -1] : Fin 8 → ℤ) r = 1 ∨
        (![1, 0, -1, 1, -1, 0, 1, -1] : Fin 8 → ℤ) r = -1) _ (by dsimp; omega)

/-- **Hankel uniqueness characterization of `goldenQSeries` in `ℤ⟦X⟧`**: `goldenQSeries` is the
only integer formal power series with shifted Hankel determinants $\Delta_n^{(\ell)}(G)$ for
`ℓ = 0, 1, 2, 3`. -/
theorem eq_goldenQSeries_iff_hankelDet (f : ℤ⟦X⟧) :
    f = goldenQSeries ↔
      ∀ ℓ < 4, ∀ n : ℕ,
        PowerSeries.hankelDet f n ℓ = PowerSeries.hankelDet goldenQSeries n ℓ := by
  have hmap : goldenQSeries.map (Int.castRingHom ℤ) = goldenQSeries := by ext k; simp
  simpa only [hmap, Int.cast_id] using eq_map_goldenQSeries_iff_hankelDet (R := ℤ) f

/-! ### Somos-$4$ Recurrence and $8$-Periodic Initial-Value Recovery -/

private lemma vec_somos4 {v : Fin 8 → ℤ}
    (h : ∀ r : Fin 8,
      v ⟨(r + 4) % 8, Nat.mod_lt _ (by omega)⟩ * v r =
        v ⟨(r + 3) % 8, Nat.mod_lt _ (by omega)⟩ * v ⟨(r + 1) % 8, Nat.mod_lt _ (by omega)⟩ -
          v ⟨(r + 2) % 8, Nat.mod_lt _ (by omega)⟩ ^ 2)
    (n : ℕ) :
    v ⟨(n + 4) % 8, Nat.mod_lt _ (by omega)⟩ * v ⟨n % 8, Nat.mod_lt _ (by omega)⟩ =
      v ⟨(n + 3) % 8, Nat.mod_lt _ (by omega)⟩ * v ⟨(n + 1) % 8, Nat.mod_lt _ (by omega)⟩ -
        v ⟨(n + 2) % 8, Nat.mod_lt _ (by omega)⟩ ^ 2 := by
  simpa only [Nat.add_mod n _ 8] using h ⟨n % 8, Nat.mod_lt n (by omega)⟩

/-- The first three shifted Hankel determinant sequences $\Delta_n^{(\ell)}(G)$ (`ℓ = 0, 1, 2`)
satisfy the Somos-`4` recurrence
$\Delta_{n + 4}^{(\ell)} \Delta_n^{(\ell)} = \Delta_{n + 3}^{(\ell)} \Delta_{n + 1}^{(\ell)} -
(\Delta_{n + 2}^{(\ell)})^2$ for all `n : ℕ`. -/
theorem hankelDet_goldenQSeries_somos4 {ℓ : ℕ} (hℓ : ℓ < 3) (n : ℕ) :
    PowerSeries.hankelDet goldenQSeries (n + 4) ℓ * PowerSeries.hankelDet goldenQSeries n ℓ =
      PowerSeries.hankelDet goldenQSeries (n + 3) ℓ *
        PowerSeries.hankelDet goldenQSeries (n + 1) ℓ -
        PowerSeries.hankelDet goldenQSeries (n + 2) ℓ ^ 2 := by
  rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2) with rfl | rfl | rfl
  · simp only [hankelDet_goldenQSeries_zero]; exact vec_somos4 (by decide) n
  · simp only [hankelDet_goldenQSeries_one]; exact vec_somos4 (by decide) n
  · simp only [hankelDet_goldenQSeries_two]; exact vec_somos4 (by decide) n

/-- Sharpness of `ℓ < 3` in `hankelDet_goldenQSeries_somos4`: the fourth row $\Delta_n^{(3)}(G)$
does not satisfy the Somos-`4` recurrence at `n = 0`. -/
theorem hankelDet_goldenQSeries_three_not_somos4 :
    PowerSeries.hankelDet goldenQSeries 4 3 * PowerSeries.hankelDet goldenQSeries 0 3 ≠
      PowerSeries.hankelDet goldenQSeries 3 3 * PowerSeries.hankelDet goldenQSeries 1 3 -
        PowerSeries.hankelDet goldenQSeries 2 3 ^ 2 := by
  simp only [hankelDet_goldenQSeries_three]; decide

private lemma eq_vec_of_period_eight {a : ℕ → ℤ} (hper : ∀ n, a (n + 8) = a n) {v : Fin 8 → ℤ}
    (ha0 : a 0 = v 0) (ha1 : a 1 = v 1) (ha2 : a 2 = v 2) (ha3 : a 3 = v 3)
    (ha4 : a 4 = v 4) (ha5 : a 5 = v 5) (ha6 : a 6 = v 6) (ha7 : a 7 = v 7) (n : ℕ) :
    a n = v ⟨n % 8, Nat.mod_lt n (by omega)⟩ := by
  conv_lhs => rw [← Nat.mod_add_div n 8, mod_eight_period hper (n / 8) (n % 8)]
  rcases (by omega : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
    n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) with h | h | h | h | h | h | h | h <;>
    simp [h, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]

/-- Any `8`-periodic integer sequence `a : ℕ → ℤ` satisfying the Somos-`4` recurrence with initial
values `a 0 = 1, a 1 = 1, a 2 = 1, a 3 = 0` coincides with $\Delta_n(G)$ for all `n : ℕ`. -/
theorem eq_hankelDet_goldenQSeries_zero_of_somos4 {a : ℕ → ℤ}
    (hper : ∀ n, a (n + 8) = a n)
    (hsomos : ∀ n, a (n + 4) * a n = a (n + 3) * a (n + 1) - a (n + 2) ^ 2)
    (ha0 : a 0 = 1) (ha1 : a 1 = 1) (ha2 : a 2 = 1) (ha3 : a 3 = 0) (n : ℕ) :
    a n = PowerSeries.hankelDet goldenQSeries n 0 := by
  have ha4 : a 4 = -1 := by have h := hsomos 0; rw [ha0, ha1, ha2, ha3] at h; linarith
  have ha5 : a 5 = -1 := by have h := hsomos 1; rw [ha1, ha2, ha3, ha4] at h; linarith
  have ha6 : a 6 = -1 := by have h := hsomos 2; rw [ha2, ha3, ha4, ha5] at h; linarith
  have ha8 : a 8 = 1 := by simpa [ha0] using hper 0
  have ha7 : a 7 = 0 := by have h := hsomos 4; rw [ha8, ha4, ha5, ha6] at h; linarith
  rw [hankelDet_goldenQSeries_zero]
  exact eq_vec_of_period_eight hper ha0 ha1 ha2 ha3 (by rw [ha4]; rfl) (by rw [ha5]; rfl)
    (by rw [ha6]; rfl) ha7 n

/-- For every `ℓ < 3`, any `8`-periodic integer sequence `a : ℕ → ℤ` satisfying the Somos-`4`
recurrence and matching $\Delta_n^{(\ell)}(G)$ on `n < 4` coincides with $\Delta_n^{(\ell)}(G)$ for
all `n : ℕ`. -/
theorem eq_hankelDet_goldenQSeries_of_somos4 {ℓ : ℕ} (hℓ : ℓ < 3) {a : ℕ → ℤ}
    (hper : ∀ n, a (n + 8) = a n)
    (hsomos : ∀ n, a (n + 4) * a n = a (n + 3) * a (n + 1) - a (n + 2) ^ 2)
    (hinit : ∀ m < 4, a m = PowerSeries.hankelDet goldenQSeries m ℓ) (n : ℕ) :
    a n = PowerSeries.hankelDet goldenQSeries n ℓ := by
  rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2) with rfl | rfl | rfl
  · exact eq_hankelDet_goldenQSeries_zero_of_somos4 hper hsomos
      (by rw [hinit 0 (by omega), hankelDet_goldenQSeries_zero]; decide)
      (by rw [hinit 1 (by omega), hankelDet_goldenQSeries_zero]; decide)
      (by rw [hinit 2 (by omega), hankelDet_goldenQSeries_zero]; decide)
      (by rw [hinit 3 (by omega), hankelDet_goldenQSeries_zero]; decide) n
  · have ha0 : a 0 = 1 := by rw [hinit 0 (by omega), hankelDet_goldenQSeries_one]; decide
    have ha1 : a 1 = 0 := by rw [hinit 1 (by omega), hankelDet_goldenQSeries_one]; decide
    have ha2 : a 2 = -1 := by rw [hinit 2 (by omega), hankelDet_goldenQSeries_one]; decide
    have ha3 : a 3 = 1 := by rw [hinit 3 (by omega), hankelDet_goldenQSeries_one]; decide
    have ha4 : a 4 = -1 := by have h := hsomos 0; rw [ha0, ha1, ha2, ha3] at h; linarith
    have ha8 : a 8 = 1 := by simpa [ha0] using hper 0
    have ha9 : a 9 = 0 := by simpa [ha1] using hper 1
    have ha10 : a 10 = -1 := by simpa [ha2] using hper 2
    have ha6 : a 6 = 1 := by
      have h := hsomos 6
      rw [show 6 + 4 = 10 from rfl, show 6 + 3 = 9 from rfl, show 6 + 2 = 8 from rfl,
        ha10, ha9, ha8] at h; linarith
    have ha5 : a 5 = 0 := by have h := hsomos 2; rw [ha6, ha2, ha3, ha4] at h; linarith
    have ha7 : a 7 = -1 := by have h := hsomos 3; rw [ha3, ha6, ha4, ha5] at h; linarith
    rw [hankelDet_goldenQSeries_one]
    exact eq_vec_of_period_eight hper ha0 ha1 (by rw [ha2]; rfl) ha3 (by rw [ha4]; rfl) ha5 ha6
      (by rw [ha7]; rfl) n
  · rw [← hankelDet_goldenQSeries_zero_eq_two]
    exact eq_hankelDet_goldenQSeries_zero_of_somos4 hper hsomos
      (by rw [hinit 0 (by omega), hankelDet_goldenQSeries_two]; decide)
      (by rw [hinit 1 (by omega), hankelDet_goldenQSeries_two]; decide)
      (by rw [hinit 2 (by omega), hankelDet_goldenQSeries_two]; decide)
      (by rw [hinit 3 (by omega), hankelDet_goldenQSeries_two]; decide) n

end Papers.arxiv_2312_17009
