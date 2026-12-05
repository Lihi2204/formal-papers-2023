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

public import Papers.arxiv_2312_17009.ModularInvariance

/-!
# Finite C-Fractions for $q$-Integers, Reciprocals, and $q$-Rationals

Formalization of Subsections 5.3 and 5.4 of Valentin Ovsienko and Emmanuel Pedon,
*Continued fractions for $q$-deformed real numbers, $\{-1,0,1\}$-Hankel determinants, and
Somos-Gale-Robinson sequences* (`main.tex`).

While `PowerSeries.cFraction` models infinite Leighton--Scott C-fractions, positive $q$-integers
$[n]_q$, their reciprocals $[1/n]_q$, and $q$-deformed rational numbers $[r]_q$ admit terminating
C-fraction expansions in formal power series rings. Over any commutative ring `R`, we define the
finite C-fraction denominator `Papers.arxiv_2312_17009.finCFracDen` , the evaluator
`Papers.arxiv_2312_17009.finCFraction` , and
the non-degeneracy predicate `Papers.arxiv_2312_17009.IsAdmissibleFinCFraction` , and apply them
to establish finite
C-fractions for $[n]_q$, $[1/n]_q$ (with repaired top numerator $X^{n-1}$ and disproof of $X^n$),
$[3]_q, [4]_q, [5]_q$, $[1/3]_q, [1/4]_q, [1/5]_q$, $[2/5]_q$, and $[3/5]_q$.

## Main declarations

- `Papers.arxiv_2312_17009.finCFracDen` , `Papers.arxiv_2312_17009.finCFraction` ,
  `Papers.arxiv_2312_17009.IsAdmissibleFinCFraction` ,
  `Papers.arxiv_2312_17009.constantCoeff_finCFracDen` ,
  `Papers.arxiv_2312_17009.isUnit_finCFracDen` ,
  `Papers.arxiv_2312_17009.coeff_finCFraction_eq_zero_of_lt` ,
  `Papers.arxiv_2312_17009.coeff_finCFraction_self` ,
  `Papers.arxiv_2312_17009.map_finCFracDen` , `Papers.arxiv_2312_17009.map_finCFraction` :
  finite C-fraction carrier,
  invertibility, leading-term valuation, and ring-homomorphism functoriality.
- `Papers.arxiv_2312_17009.qIntCFracSteps` ,
  `Papers.arxiv_2312_17009.isAdmissibleFinCFraction_qIntCFracSteps` ,
  `Papers.arxiv_2312_17009.finCFracDen_qIntCFracSteps` ,
  `Papers.arxiv_2312_17009.qRealSeries_natCast_eq_finCFraction` ,
  `Papers.arxiv_2312_17009.length_qIntCFracSteps_odd` ,
  `Papers.arxiv_2312_17009.length_qIntCFracSteps_even` : finite C-fraction
  representation and step-length formulas for positive $q$-integers $[n]_q$.
- `Papers.arxiv_2312_17009.qRealSeries_one_div_nat`, `Papers.arxiv_2312_17009.qRecipCFracSteps`,
  `Papers.arxiv_2312_17009.isAdmissibleFinCFraction_qRecipCFracSteps` ,
  `Papers.arxiv_2312_17009.finCFracDen_qRecipCFracSteps` ,
  `Papers.arxiv_2312_17009.qRealSeries_one_div_nat_eq_finCFraction`,
  `Papers.arxiv_2312_17009.length_qRecipCFracSteps_odd` ,
  `Papers.arxiv_2312_17009.length_qRecipCFracSteps_even` : reciprocal
  $q$-number C-fractions with top numerator $X^{n-1}$.
- `Papers.arxiv_2312_17009.coeff_qRealSeries_one_div_nat_sub_one`,
  `Papers.arxiv_2312_17009.qRealSeries_one_div_nat_ne_printed_pow`,
  `Papers.arxiv_2312_17009.qRealSeries_one_third_ne_printed_pow` : leading-term valuation of
  $[1/n]_q$ and
  disproof of the printed $X^n$ numerator for all `1 ≤ n` and at $n = 3$.
- `Papers.arxiv_2312_17009.qRealSeries_three_cfrac` ,
  `Papers.arxiv_2312_17009.qRealSeries_four_cfrac` ,
  `Papers.arxiv_2312_17009.qRealSeries_five_cfrac` ,
  `Papers.arxiv_2312_17009.qRealSeries_one_third_cfrac` ,
  `Papers.arxiv_2312_17009.qRealSeries_one_fourth_cfrac` ,
  `Papers.arxiv_2312_17009.qRealSeries_one_fifth_cfrac` ,
  `Papers.arxiv_2312_17009.qRealSeries_three_inv` ,
  `Papers.arxiv_2312_17009.qRealSeries_four_inv` ,
  `Papers.arxiv_2312_17009.qRealSeries_five_inv` ,
  `Papers.arxiv_2312_17009.qRealSeries_one_third_inv` ,
  `Papers.arxiv_2312_17009.qRealSeries_one_fourth_inv` ,
  `Papers.arxiv_2312_17009.qRealSeries_one_fifth_inv` : concrete finite
  C-fractions for $n = 3, 4, 5$ and their reciprocals.
- `Papers.arxiv_2312_17009.two_fifths_eq_regCFEvalReal` ,
  `Papers.arxiv_2312_17009.three_fifths_eq_regCFEvalReal` ,
  `Papers.arxiv_2312_17009.qRealSeries_two_fifths_eq_mul_inv` ,
  `Papers.arxiv_2312_17009.qRealSeries_two_fifths_map_rat_cfrac` ,
  `Papers.arxiv_2312_17009.qRealSeries_two_fifths_map_rat_inv` ,
  `Papers.arxiv_2312_17009.isAdmissibleFinCFraction_two_fifths` ,
  `Papers.arxiv_2312_17009.qRealSeries_three_fifths_eq_mul_inv` ,
  `Papers.arxiv_2312_17009.qRealSeries_three_fifths_cfrac` ,
  `Papers.arxiv_2312_17009.qRealSeries_three_fifths_inv` ,
  `Papers.arxiv_2312_17009.isAdmissibleFinCFraction_three_fifths` :
  finite C-fractions for $[2/5]_q$ and $[3/5]_q$.

## Source correspondence

- `main.tex`, Subsections 5.3 & 5.4:
  - Proposition 5.3(i): `Papers.arxiv_2312_17009.qIntCFracSteps`,
    `Papers.arxiv_2312_17009.isAdmissibleFinCFraction_qIntCFracSteps`,
    `Papers.arxiv_2312_17009.qRealSeries_natCast_eq_finCFraction`,
    `Papers.arxiv_2312_17009.length_qIntCFracSteps_odd` ,
    `Papers.arxiv_2312_17009.length_qIntCFracSteps_even` .
  - Proposition 5.3(ii): `Papers.arxiv_2312_17009.qRealSeries_one_div_nat`,
    `Papers.arxiv_2312_17009.qRecipCFracSteps` ,
    `Papers.arxiv_2312_17009.isAdmissibleFinCFraction_qRecipCFracSteps` ,
    `Papers.arxiv_2312_17009.qRealSeries_one_div_nat_eq_finCFraction`,
    `Papers.arxiv_2312_17009.qRealSeries_one_div_nat_ne_printed_pow`,
    `Papers.arxiv_2312_17009.qRealSeries_one_third_ne_printed_pow`.
  - Example 5.4: `Papers.arxiv_2312_17009.qRealSeries_three_cfrac` ,
    `Papers.arxiv_2312_17009.qRealSeries_four_cfrac` ,
    `Papers.arxiv_2312_17009.qRealSeries_five_cfrac` ,
    `Papers.arxiv_2312_17009.qRealSeries_one_third_cfrac` ,
    `Papers.arxiv_2312_17009.qRealSeries_one_fourth_cfrac` ,
    `Papers.arxiv_2312_17009.qRealSeries_one_fifth_cfrac` ,
    `Papers.arxiv_2312_17009.qRealSeries_three_inv` ,
    `Papers.arxiv_2312_17009.qRealSeries_four_inv` ,
    `Papers.arxiv_2312_17009.qRealSeries_five_inv` ,
    `Papers.arxiv_2312_17009.qRealSeries_one_third_inv` ,
    `Papers.arxiv_2312_17009.qRealSeries_one_fourth_inv` ,
    `Papers.arxiv_2312_17009.qRealSeries_one_fifth_inv` .
  - Subsection 5.4: `Papers.arxiv_2312_17009.two_fifths_eq_regCFEvalReal`,
    `Papers.arxiv_2312_17009.three_fifths_eq_regCFEvalReal` ,
    `Papers.arxiv_2312_17009.qRealSeries_two_fifths_map_rat_cfrac` ,
    `Papers.arxiv_2312_17009.qRealSeries_two_fifths_map_rat_inv` ,
    `Papers.arxiv_2312_17009.isAdmissibleFinCFraction_two_fifths` ,
    `Papers.arxiv_2312_17009.qRealSeries_three_fifths_cfrac` ,
    `Papers.arxiv_2312_17009.qRealSeries_three_fifths_inv` ,
    `Papers.arxiv_2312_17009.isAdmissibleFinCFraction_three_fifths`.

## Formalization Notes

- **Statement discrepancy in Proposition 5.3(ii)**: The displayed C-fraction
  for $\left[\frac{1}{n}\right]_q$ on line 2056 prints $q^n$ as the top numerator, whereas the
  proof identity $\left[\frac{1}{n}\right]_q = \frac{1}{[n]_{q^{-1}}} = \frac{q^{n-1}}{[n]_q}$ on
  line 2068 and the concrete evaluations in Example 5.4 on lines 2100--2120 ($q^2, q^3, q^4$ for
  $n = 3, 4, 5$) give the top numerator $q^{n-1}$. We formalize the repaired identity with outer
  exponent $n - 1$ in `Papers.arxiv_2312_17009.qRealSeries_one_div_nat_eq_finCFraction` , and
  prove in
  `Papers.arxiv_2312_17009.qRealSeries_one_div_nat_ne_printed_pow` (and at $n = 3$ in
  `Papers.arxiv_2312_17009.qRealSeries_one_third_ne_printed_pow` ) that the printed $q^n$
  expression differs from
  $\left[\frac{1}{n}\right]_q$ for every $n \ge 1$ because their degree-$(n - 1)$ coefficients are
  $1$ and $0$, respectively.
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2312_17009

/-! ### 1. Finite C-Fraction Carrier, Invertibility, and Valuation -/

section RingInverseHelpers

private lemma eq_ringInverse_of_mul_eq_one {A : Type*} [CommRing A] {d u : A} (hu : IsUnit u)
    (h : d * u = 1) : d = Ring.inverse u := by
  calc
    d = d * (u * Ring.inverse u) := by rw [Ring.mul_inverse_cancel u hu, mul_one]
    _ = (d * u) * Ring.inverse u := by ring
    _ = Ring.inverse u := by rw [h, one_mul]

private lemma ringInverse_eq_of_mul_eq {A : Type*} [CommRing A] {d u v : A} (hv : IsUnit v)
    (h : d * u = v) : Ring.inverse d = u * Ring.inverse v := by
  have hmul : d * (u * Ring.inverse v) = 1 := by
    rw [← mul_assoc, h, Ring.mul_inverse_cancel v hv]
  have hd : IsUnit d := ⟨⟨d, u * Ring.inverse v, hmul, by rw [mul_comm, hmul]⟩, rfl⟩
  symm
  exact eq_ringInverse_of_mul_eq_one hd (by rw [mul_comm, hmul])

private lemma one_sub_mul_ringInverse_eq_inv {A : Type*} [CommRing A] {b u : A} (hu : IsUnit u)
    (h : u - b = 1) : 1 - b * Ring.inverse u = Ring.inverse u :=
  eq_ringInverse_of_mul_eq_one hu <| by
    calc
      (1 - b * Ring.inverse u) * u = u - b * (Ring.inverse u * u) := by ring
      _ = 1 := by rw [Ring.inverse_mul_cancel u hu, mul_one, h]

private lemma ringInverse_one_sub_mul_inv {A : Type*} [CommRing A] {b u v : A}
    (hu : IsUnit u) (hv : IsUnit v) (h : u - b = v) :
    Ring.inverse (1 - b * Ring.inverse u) = u * Ring.inverse v :=
  ringInverse_eq_of_mul_eq hv <| by
    calc
      (1 - b * Ring.inverse u) * u = u - b * (Ring.inverse u * u) := by ring
      _ = v := by rw [Ring.inverse_mul_cancel u hu, mul_one, h]

private lemma isUnit_powerSeries_of_constantCoeff_eq_one {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 1) : IsUnit f := by
  rw [PowerSeries.isUnit_iff_constantCoeff, hf]
  exact isUnit_one

private lemma constantCoeff_ringInverse_of_eq_one {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.constantCoeff (Ring.inverse f) = 1 := by
  have hu : IsUnit f := isUnit_powerSeries_of_constantCoeff_eq_one hf
  have hm := congrArg PowerSeries.constantCoeff (Ring.mul_inverse_cancel f hu)
  rwa [map_mul, hf, one_mul, map_one] at hm

end RingInverseHelpers

section FinCFractionCarrier

variable {R : Type*}

/-- Non-degeneracy predicate for a finite C-fraction `(c₀, p₀, steps)`: the leading numerator
scalar `c₀` is nonzero, and every inner step `(c, p) ∈ steps` has nonzero scalar `c ≠ 0` and
positive exponent `1 ≤ p`. -/
def IsAdmissibleFinCFraction [Zero R] (c₀ : R) (steps : List (R × ℕ)) : Prop :=
  c₀ ≠ 0 ∧ ∀ s ∈ steps, s.1 ≠ 0 ∧ 1 ≤ s.2

/-- Definitional unfolding of `IsAdmissibleFinCFraction`. -/
theorem isAdmissibleFinCFraction_def [Zero R] (c₀ : R) (steps : List (R × ℕ)) :
    IsAdmissibleFinCFraction c₀ steps ↔ c₀ ≠ 0 ∧ ∀ s ∈ steps, s.1 ≠ 0 ∧ 1 ≤ s.2 := Iff.rfl

@[simp, grind =]
theorem isAdmissibleFinCFraction_nil [Zero R] (c₀ : R) :
    IsAdmissibleFinCFraction c₀ ([] : List (R × ℕ)) ↔ c₀ ≠ 0 := by
  simp [isAdmissibleFinCFraction_def]

@[simp, grind =]
theorem isAdmissibleFinCFraction_cons [Zero R] (c₀ : R) (s : R × ℕ) (rest : List (R × ℕ)) :
    IsAdmissibleFinCFraction c₀ (s :: rest) ↔
      s.1 ≠ 0 ∧ 1 ≤ s.2 ∧ IsAdmissibleFinCFraction c₀ rest := by
  simp only [isAdmissibleFinCFraction_def, List.mem_cons, forall_eq_or_imp]
  tauto

/-- Concatenation of admissible finite C-fraction step lists preserves
`IsAdmissibleFinCFraction`. -/
theorem IsAdmissibleFinCFraction.append [Zero R] {c₀ : R} {l₁ l₂ : List (R × ℕ)}
    (h₁ : IsAdmissibleFinCFraction c₀ l₁) (h₂ : IsAdmissibleFinCFraction c₀ l₂) :
    IsAdmissibleFinCFraction c₀ (l₁ ++ l₂) := by
  rw [isAdmissibleFinCFraction_def] at h₁ h₂ ⊢
  refine ⟨h₁.1, fun s hs ↦ ?_⟩
  rcases List.mem_append.mp hs with hs₁ | hs₂
  · exact h₁.2 s hs₁
  · exact h₂.2 s hs₂

/-- Every inner step of a valid finite C-fraction has positive exponent `1 ≤ s.2`. -/
theorem IsAdmissibleFinCFraction.one_le_snd [Zero R] {c₀ : R} {steps : List (R × ℕ)}
    (h : IsAdmissibleFinCFraction c₀ steps) : ∀ s ∈ steps, 1 ≤ s.2 :=
  fun s hs ↦ (h.2 s hs).2

variable [CommRing R]

/-- Formal power series denominator of a finite C-fraction over a commutative ring `R`:
`finCFracDen [] = 1` and
`finCFracDen (s :: rest) = 1 - C s.1 * X ^ s.2 * Ring.inverse (finCFracDen rest)`. -/
noncomputable def finCFracDen : List (R × ℕ) → R⟦X⟧
  | [] => 1
  | s :: rest =>
    1 - PowerSeries.C s.1 * PowerSeries.X ^ s.2 * Ring.inverse (finCFracDen rest)

@[simp, grind =]
theorem finCFracDen_nil : finCFracDen ([] : List (R × ℕ)) = 1 := by rfl

@[simp, grind =]
theorem finCFracDen_cons (s : R × ℕ) (rest : List (R × ℕ)) :
    finCFracDen (s :: rest) =
      1 - PowerSeries.C s.1 * PowerSeries.X ^ s.2 * Ring.inverse (finCFracDen rest) := by rfl

/-- Explicit pair-step unfolding of `finCFracDen`. -/
theorem finCFracDen_cons_pair (c : R) (p : ℕ) (rest : List (R × ℕ)) :
    finCFracDen ((c, p) :: rest) =
      1 - PowerSeries.C c * PowerSeries.X ^ p * Ring.inverse (finCFracDen rest) := by rfl

/-- Finite C-fraction
`c₀ X^{p₀} / (1 - c₁ X^{p₁} / (1 - ... - c_L X^{p_L} / 1))` in `R⟦X⟧` over a commutative ring `R`,
defined as `C c₀ * X ^ p₀ * Ring.inverse (finCFracDen steps)`. -/
noncomputable def finCFraction (c₀ : R) (p₀ : ℕ) (steps : List (R × ℕ)) : R⟦X⟧ :=
  PowerSeries.C c₀ * PowerSeries.X ^ p₀ * Ring.inverse (finCFracDen steps)

/-- Definitional unfolding of `finCFraction`. -/
theorem finCFraction_def (c₀ : R) (p₀ : ℕ) (steps : List (R × ℕ)) :
    finCFraction c₀ p₀ steps =
      PowerSeries.C c₀ * PowerSeries.X ^ p₀ * Ring.inverse (finCFracDen steps) := by rfl

@[simp, grind =]
theorem finCFraction_nil (c₀ : R) (p₀ : ℕ) :
    finCFraction c₀ p₀ ([] : List (R × ℕ)) = PowerSeries.C c₀ * PowerSeries.X ^ p₀ := by
  simp [finCFraction_def]

/-- Recursive fraction-bar step for `finCFraction`. -/
theorem finCFraction_cons (c₀ c₁ : R) (p₀ p₁ : ℕ) (rest : List (R × ℕ)) :
    finCFraction c₀ p₀ ((c₁, p₁) :: rest) =
      PowerSeries.C c₀ * PowerSeries.X ^ p₀ *
        Ring.inverse (1 - finCFraction c₁ p₁ rest) := by
  simp only [finCFraction_def, finCFracDen_cons_pair]

/-- Whenever all inner exponents satisfy `1 ≤ s.2`, `finCFracDen steps` has constant coefficient
`1` in `R⟦X⟧`. -/
theorem constantCoeff_finCFracDen {steps : List (R × ℕ)} (hs : ∀ s ∈ steps, 1 ≤ s.2) :
    PowerSeries.constantCoeff (finCFracDen steps) = 1 := by
  cases steps with
  | nil => simp
  | cons s rest =>
    have hp : s.2 ≠ 0 := by have := hs s List.mem_cons_self; omega
    simp [hp]

/-- Whenever all inner exponents satisfy `1 ≤ s.2`, `finCFracDen steps` is a unit in `R⟦X⟧`. -/
theorem isUnit_finCFracDen {steps : List (R × ℕ)} (hs : ∀ s ∈ steps, 1 ≤ s.2) :
    IsUnit (finCFracDen steps) :=
  isUnit_powerSeries_of_constantCoeff_eq_one (constantCoeff_finCFracDen hs)

/-- Below degree `p₀`, all coefficients of `finCFraction c₀ p₀ steps` vanish. -/
theorem coeff_finCFraction_eq_zero_of_lt (c₀ : R) (p₀ : ℕ) (steps : List (R × ℕ)) {j : ℕ}
    (hj : j < p₀) :
    PowerSeries.coeff j (finCFraction c₀ p₀ steps) = 0 := by
  have hdvd : (PowerSeries.X : R⟦X⟧) ^ p₀ ∣ finCFraction c₀ p₀ steps :=
    ⟨PowerSeries.C c₀ * Ring.inverse (finCFracDen steps), by rw [finCFraction_def]; ring⟩
  exact PowerSeries.X_pow_dvd_iff.mp hdvd j hj

/-- When all inner exponents satisfy `1 ≤ s.2`, the degree-`p₀` coefficient of
`finCFraction c₀ p₀ steps` equals `c₀`. -/
theorem coeff_finCFraction_self (c₀ : R) (p₀ : ℕ) {steps : List (R × ℕ)}
    (hs : ∀ s ∈ steps, 1 ≤ s.2) :
    PowerSeries.coeff p₀ (finCFraction c₀ p₀ steps) = c₀ := by
  set u : R⟦X⟧ := Ring.inverse (finCFracDen steps)
  have hu0 : PowerSeries.constantCoeff (u - 1) = 0 := by
    rw [map_sub, map_one, constantCoeff_ringInverse_of_eq_one (constantCoeff_finCFracDen hs),
      sub_self]
  obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr hu0
  have hu_eq : u = 1 + PowerSeries.X * g := by linear_combination hg
  have hdecomp : finCFraction c₀ p₀ steps =
      PowerSeries.C c₀ * PowerSeries.X ^ p₀ +
        PowerSeries.X ^ (p₀ + 1) * (PowerSeries.C c₀ * g) := by
    rw [finCFraction_def]
    change PowerSeries.C c₀ * PowerSeries.X ^ p₀ * u = _
    rw [hu_eq, pow_succ]
    ring
  have htail : PowerSeries.coeff p₀
      ((PowerSeries.X : R⟦X⟧) ^ (p₀ + 1) * (PowerSeries.C c₀ * g)) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) p₀ (Nat.lt_succ_self p₀)
  rw [hdecomp, map_add, htail, add_zero, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self,
    mul_one]

/-- Ring homomorphisms commute with `finCFracDen` whenever all inner exponents are positive. -/
theorem map_finCFracDen {S : Type*} [CommRing S] (f : R →+* S) {steps : List (R × ℕ)}
    (hs : ∀ s ∈ steps, 1 ≤ s.2) :
    PowerSeries.map f (finCFracDen steps) = finCFracDen (steps.map (Prod.map f id)) := by
  induction steps with
  | nil => simp
  | cons s rest ih =>
    have hrest : ∀ t ∈ rest, 1 ≤ t.2 := fun t ht ↦ hs t (List.mem_cons_of_mem s ht)
    rw [List.map_cons, finCFracDen_cons, finCFracDen_cons, map_sub, map_one, map_mul, map_mul,
      PowerSeries.map_C, map_pow, PowerSeries.map_X,
      (isUnit_finCFracDen hrest).map_ringInverse (PowerSeries.map f), ih hrest]
    rfl

/-- Ring homomorphisms commute with `finCFraction` whenever all inner exponents are positive. -/
theorem map_finCFraction {S : Type*} [CommRing S] (f : R →+* S) (c₀ : R) (p₀ : ℕ)
    {steps : List (R × ℕ)} (hs : ∀ s ∈ steps, 1 ≤ s.2) :
    PowerSeries.map f (finCFraction c₀ p₀ steps) =
      finCFraction (f c₀) p₀ (steps.map (Prod.map f id)) := by
  rw [finCFraction_def, finCFraction_def, map_mul, map_mul, PowerSeries.map_C, map_pow,
    PowerSeries.map_X, (isUnit_finCFracDen hs).map_ringInverse (PowerSeries.map f),
    map_finCFracDen f hs]

end FinCFractionCarrier

/-! ### 2. Finite C-Fractions for Positive $q$-Integers $[n]_q$ -/

/-- Canonical inner C-fraction step list `(c_i, p_i)` in `ℤ × ℕ` representing the positive
$q$-integer `[n]_q = 1 + X + ⋯ + X^{n-1}` via `finCFraction 1 0 (qIntCFracSteps n)`. -/
def qIntCFracSteps : ℕ → List (ℤ × ℕ)
  | 0 => []
  | 1 => []
  | 2 => [(1, 1), (-1, 1)]
  | n + 3 => (1, 1) :: (-1, n + 2) :: (-1, 1) :: qIntCFracSteps (n + 1)

@[simp, grind =]
theorem qIntCFracSteps_zero : qIntCFracSteps 0 = [] := by rfl

@[simp, grind =]
theorem qIntCFracSteps_one : qIntCFracSteps 1 = [] := by rfl

@[simp, grind =]
theorem qIntCFracSteps_two : qIntCFracSteps 2 = [(1, 1), (-1, 1)] := by rfl

@[simp, grind =]
theorem qIntCFracSteps_add_three (n : ℕ) :
    qIntCFracSteps (n + 3) =
      (1, 1) :: (-1, n + 2) :: (-1, 1) :: qIntCFracSteps (n + 1) := by rfl

/-- Every step list `qIntCFracSteps n` defines a valid finite C-fraction with top scalar `1`. -/
theorem isAdmissibleFinCFraction_qIntCFracSteps (n : ℕ) :
    IsAdmissibleFinCFraction (1 : ℤ) (qIntCFracSteps n) := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | m + 3 =>
      rw [qIntCFracSteps_add_three]
      simp only [isAdmissibleFinCFraction_cons, ne_eq, one_ne_zero, not_false_eq_true, le_refl,
        Int.reduceNeg, reduceCtorEq, true_and]
      exact ⟨by omega, ih (m + 1) (by omega)⟩

/-- Exact inner step length `3m` of `qIntCFracSteps (2m + 1)` for every `m : ℕ`. -/
theorem length_qIntCFracSteps_odd (m : ℕ) :
    (qIntCFracSteps (2 * m + 1)).length = 3 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m) + 3 by omega, qIntCFracSteps_add_three]
    simp only [List.length_cons]
    omega

/-- Exact inner step length `3m - 1` of `qIntCFracSteps (2m)` for every `1 ≤ m`. -/
theorem length_qIntCFracSteps_even {m : ℕ} (hm : 1 ≤ m) :
    (qIntCFracSteps (2 * m)).length = 3 * m - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (1 + (k + 1)) = (2 * (1 + k) - 1) + 3 by omega, qIntCFracSteps_add_three,
      show 2 * (1 + k) - 1 + 1 = 2 * (1 + k) by omega]
    simp only [List.length_cons]
    omega

private lemma qRealSeries_natCast_succ_left (k : ℕ) :
    qRealSeries ((k + 1 : ℕ) : ℝ) = 1 + PowerSeries.X * qRealSeries (k : ℝ) := by
  rw [Nat.cast_succ, qRealSeries_add_one (Nat.cast_nonneg k), add_comm]

private lemma qRealSeries_natCast_succ_right (k : ℕ) :
    qRealSeries ((k + 1 : ℕ) : ℝ) = qRealSeries (k : ℝ) + (PowerSeries.X : ℤ⟦X⟧) ^ k := by
  rw [qRealSeries_natCast, qRealSeries_natCast, QAnalogue.polyQInt_succ, Polynomial.coe_add,
    Polynomial.coe_pow, Polynomial.coe_X]

/-- For every `1 ≤ n`, `finCFracDen (qIntCFracSteps n)` is the multiplicative inverse of
`qRealSeries (n : ℝ)` in `ℤ⟦X⟧`. -/
theorem finCFracDen_qIntCFracSteps {n : ℕ} (hn : 1 ≤ n) :
    finCFracDen (qIntCFracSteps n) = Ring.inverse (qRealSeries (n : ℝ)) := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => simp
    | 2 =>
      have hu2 : IsUnit (qRealSeries ((2 : ℕ) : ℝ)) :=
        isUnit_qRealSeries_of_one_le (by norm_num)
      have hq2 : qRealSeries ((2 : ℕ) : ℝ) = 1 + PowerSeries.X := by
        simpa using qRealSeries_natCast_succ_left 1
      rw [qIntCFracSteps_two, finCFracDen_cons_pair, finCFracDen_cons_pair, finCFracDen_nil,
        Ring.inverse_one]
      have hd1 : (1 : ℤ⟦X⟧) - PowerSeries.C (-1 : ℤ) * PowerSeries.X ^ 1 * 1 =
          qRealSeries ((2 : ℕ) : ℝ) := by rw [hq2]; simp [sub_eq_add_neg]
      rw [hd1]
      exact one_sub_mul_ringInverse_eq_inv hu2 (by rw [hq2]; simp)
    | m + 3 =>
      set u₁ : ℤ⟦X⟧ := qRealSeries ((m + 1 : ℕ) : ℝ)
      set u₂ : ℤ⟦X⟧ := qRealSeries ((m + 2 : ℕ) : ℝ)
      set u₃ : ℤ⟦X⟧ := qRealSeries ((m + 3 : ℕ) : ℝ)
      have hu₁ : IsUnit u₁ :=
        isUnit_qRealSeries_of_one_le (by exact_mod_cast (by omega : 1 ≤ m + 1))
      have hu₂ : IsUnit u₂ :=
        isUnit_qRealSeries_of_one_le (by exact_mod_cast (by omega : 1 ≤ m + 2))
      have hu₃ : IsUnit u₃ :=
        isUnit_qRealSeries_of_one_le (by exact_mod_cast (by omega : 1 ≤ m + 3))
      have hih : finCFracDen (qIntCFracSteps (m + 1)) = Ring.inverse u₁ :=
        ih (m + 1) (by omega) (by omega)
      rw [qIntCFracSteps_add_three, finCFracDen_cons_pair, finCFracDen_cons_pair,
        finCFracDen_cons_pair, hih, Ring.inverse_inverse hu₁]
      have hdA : (1 : ℤ⟦X⟧) - PowerSeries.C (-1 : ℤ) * PowerSeries.X ^ 1 * u₁ = u₂ := by
        rw [show u₂ = 1 + PowerSeries.X * u₁ from qRealSeries_natCast_succ_left (m + 1)]
        simp [sub_eq_add_neg]
      rw [hdA, ringInverse_one_sub_mul_inv hu₂ hu₃ (by
        rw [show u₃ = u₂ + PowerSeries.X ^ (m + 2) from qRealSeries_natCast_succ_right (m + 2)]
        simp [sub_eq_add_neg]), ← mul_assoc]
      exact one_sub_mul_ringInverse_eq_inv hu₃ (by
        rw [show u₃ = 1 + PowerSeries.X * u₂ from qRealSeries_natCast_succ_left (m + 2)]
        simp)

/-- Finite C-fraction representation of positive $q$-integers: for every `1 ≤ n`,
`qRealSeries (n : ℝ) = finCFraction 1 0 (qIntCFracSteps n)` in `ℤ⟦X⟧`. -/
theorem qRealSeries_natCast_eq_finCFraction {n : ℕ} (hn : 1 ≤ n) :
    qRealSeries (n : ℝ) = finCFraction (1 : ℤ) 0 (qIntCFracSteps n) := by
  have hu : IsUnit (qRealSeries (n : ℝ)) :=
    isUnit_qRealSeries_of_one_le (by exact_mod_cast hn)
  rw [finCFraction_def, finCFracDen_qIntCFracSteps hn, Ring.inverse_inverse hu]
  simp

/-! ### 3. Reciprocal $q$-Numbers $\left[\frac{1}{n}\right]_q$ and Exponent Discrepancy -/

/-- Power series reciprocal formula `[1 / n]_q = X^{n - 1} * [n]_q⁻¹` in `ℤ⟦X⟧` for `1 ≤ n`. -/
theorem qRealSeries_one_div_nat {n : ℕ} (hn : 1 ≤ n) :
    qRealSeries (1 / (n : ℝ)) =
      (PowerSeries.X : ℤ⟦X⟧) ^ (n - 1) * Ring.inverse (qRealSeries (n : ℝ)) := by
  have hu : IsUnit (qRealSeries (n : ℝ)) :=
    isUnit_qRealSeries_of_one_le (by exact_mod_cast hn)
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [ofPowerSeries_qRealSeries (by positivity), qRealLaurent_one_div_nat hn, map_mul, map_pow,
    ofPowerSeries_X_eq_qUnit, hu.map_ringInverse (HahnSeries.ofPowerSeries ℤ ℤ),
    ofPowerSeries_qRealSeries (Nat.cast_nonneg n), qRealLaurent_natCast,
    ← QAnalogue.signedQInt_natCast]
  have huL : IsUnit (QAnalogue.signedQInt qUnit (n : ℤ)) := by
    rw [QAnalogue.signedQInt_natCast, ← qRealLaurent_natCast,
      ← ofPowerSeries_qRealSeries (Nat.cast_nonneg n)]
    exact hu.map (HahnSeries.ofPowerSeries ℤ ℤ)
  symm
  refine eq_ringInverse_of_mul_eq_one (isUnit_qRecipInt hn) ?_
  rw [qRecipInt_def, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
  set qp : HahnSeries ℤ ℤ := ((qUnit ^ ((n - 1 : ℕ) : ℤ) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ)
  set qn : HahnSeries ℤ ℤ := ((qUnit ^ (1 - (n : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ)
  have hpow : qp * qn = 1 := by
    dsimp only [qp, qn]
    rw [← Units.val_mul, ← zpow_add, show ((n - 1 : ℕ) : ℤ) + (1 - (n : ℤ)) = 0 by omega,
      zpow_zero, Units.val_one]
  calc
    (qp * Ring.inverse (QAnalogue.signedQInt qUnit (n : ℤ))) *
        (qn * QAnalogue.signedQInt qUnit (n : ℤ))
      = (qp * qn) * (Ring.inverse (QAnalogue.signedQInt qUnit (n : ℤ)) *
          QAnalogue.signedQInt qUnit (n : ℤ)) := by ring
    _ = 1 := by rw [hpow, Ring.inverse_mul_cancel _ huL, mul_one]

/-- Canonical inner C-fraction step list `(c_i, p_i)` in `ℤ × ℕ` for the reciprocal $q$-number
`[1 / n]_q`: empty for `n ≤ 1`, and `(-1, 1) :: qIntCFracSteps (n - 1)` for `2 ≤ n`. -/
def qRecipCFracSteps (n : ℕ) : List (ℤ × ℕ) :=
  if n ≤ 1 then [] else (-1, 1) :: qIntCFracSteps (n - 1)

/-- Definitional unfolding of `qRecipCFracSteps`. -/
theorem qRecipCFracSteps_def (n : ℕ) :
    qRecipCFracSteps n = if n ≤ 1 then [] else (-1, 1) :: qIntCFracSteps (n - 1) := by rfl

@[simp, grind =]
theorem qRecipCFracSteps_zero : qRecipCFracSteps 0 = [] := by rfl

@[simp, grind =]
theorem qRecipCFracSteps_one : qRecipCFracSteps 1 = [] := by rfl

@[simp, grind =]
theorem qRecipCFracSteps_add_two (n : ℕ) :
    qRecipCFracSteps (n + 2) = (-1, 1) :: qIntCFracSteps (n + 1) := by rfl

/-- Every step list `qRecipCFracSteps n` defines a valid finite C-fraction with top scalar `1`. -/
theorem isAdmissibleFinCFraction_qRecipCFracSteps (n : ℕ) :
    IsAdmissibleFinCFraction (1 : ℤ) (qRecipCFracSteps n) := by
  rw [qRecipCFracSteps_def]
  split_ifs
  · simp
  · simp [isAdmissibleFinCFraction_qIntCFracSteps (n - 1)]

/-- Exact inner step length `3m` of `qRecipCFracSteps (2m + 1)` for `1 ≤ m`. -/
theorem length_qRecipCFracSteps_odd {m : ℕ} (hm : 1 ≤ m) :
    (qRecipCFracSteps (2 * m + 1)).length = 3 * m := by
  rw [show 2 * m + 1 = (2 * m - 1) + 2 by omega, qRecipCFracSteps_add_two, List.length_cons,
    show 2 * m - 1 + 1 = 2 * m by omega, length_qIntCFracSteps_even hm]
  omega

/-- Exact inner step length `3m + 1` of `qRecipCFracSteps (2m + 2)` for every `m : ℕ`. -/
theorem length_qRecipCFracSteps_even (m : ℕ) :
    (qRecipCFracSteps (2 * m + 2)).length = 3 * m + 1 := by
  rw [qRecipCFracSteps_add_two, List.length_cons, length_qIntCFracSteps_odd m]

/-- For every `1 ≤ n`, `finCFracDen (qRecipCFracSteps n)` equals `qRealSeries (n : ℝ)` in `ℤ⟦X⟧`.
-/
theorem finCFracDen_qRecipCFracSteps {n : ℕ} (hn : 1 ≤ n) :
    finCFracDen (qRecipCFracSteps n) = qRealSeries (n : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hgt
    have hu : IsUnit (qRealSeries ((k + 1 : ℕ) : ℝ)) :=
      isUnit_qRealSeries_of_one_le (by exact_mod_cast (by omega : 1 ≤ k + 1))
    rw [show 2 + k = k + 2 by omega, qRecipCFracSteps_add_two, finCFracDen_cons_pair,
      finCFracDen_qIntCFracSteps (by omega : 1 ≤ k + 1), Ring.inverse_inverse hu,
      qRealSeries_natCast_succ_left (k + 1)]
    simp [sub_eq_add_neg]

/-- Finite C-fraction representation of reciprocal $q$-numbers: for every `1 ≤ n`,
`qRealSeries (1 / (n : ℝ)) = finCFraction 1 (n - 1) (qRecipCFracSteps n)` in `ℤ⟦X⟧`. -/
theorem qRealSeries_one_div_nat_eq_finCFraction {n : ℕ} (hn : 1 ≤ n) :
    qRealSeries (1 / (n : ℝ)) = finCFraction (1 : ℤ) (n - 1) (qRecipCFracSteps n) := by
  rw [qRealSeries_one_div_nat hn, finCFraction_def, finCFracDen_qRecipCFracSteps hn]
  simp

/-- The leading degree-`(n - 1)` coefficient of `qRealSeries (1 / (n : ℝ))` (`1 ≤ n`) equals `1`.
-/
theorem coeff_qRealSeries_one_div_nat_sub_one {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff (n - 1) (qRealSeries (1 / (n : ℝ))) = 1 := by
  rw [qRealSeries_one_div_nat_eq_finCFraction hn]
  exact coeff_finCFraction_self 1 (n - 1) (isAdmissibleFinCFraction_qRecipCFracSteps n).one_le_snd

/-- Disproof of the printed top-numerator exponent `n` for reciprocal $q$-numbers: for every
`1 ≤ n`, `qRealSeries (1 / (n : ℝ)) ≠ finCFraction 1 n (qRecipCFracSteps n)` in `ℤ⟦X⟧` because
their degree-`(n - 1)` coefficients are `1` and `0`, respectively. -/
theorem qRealSeries_one_div_nat_ne_printed_pow {n : ℕ} (hn : 1 ≤ n) :
    qRealSeries (1 / (n : ℝ)) ≠ finCFraction (1 : ℤ) n (qRecipCFracSteps n) := by
  intro heq
  have h1 := coeff_qRealSeries_one_div_nat_sub_one hn
  have h0 : PowerSeries.coeff (n - 1) (finCFraction (1 : ℤ) n (qRecipCFracSteps n)) = 0 :=
    coeff_finCFraction_eq_zero_of_lt 1 n (qRecipCFracSteps n) (by omega)
  rw [heq, h0] at h1
  exact zero_ne_one h1

/-- Concrete `n = 3` counterexample showing `[1 / 3]_q ≠ q^3 / (1 + q / (1 - q / (1 + q)))`. -/
theorem qRealSeries_one_third_ne_printed_pow :
    qRealSeries (1 / 3 : ℝ) ≠ finCFraction (1 : ℤ) 3 [(-1, 1), (1, 1), (-1, 1)] := by
  simpa using qRealSeries_one_div_nat_ne_printed_pow (n := 3) (by omega)

/-! ### 4. Concrete Evaluations for $n = 3, 4, 5$ and $\frac{1}{3}, \frac{1}{4}, \frac{1}{5}$ -/

/-- Finite C-fraction evaluation of `[3]_q` via `finCFraction`. -/
theorem qRealSeries_three_cfrac :
    qRealSeries 3 = finCFraction (1 : ℤ) 0 [(1, 1), (-1, 2), (-1, 1)] := by
  simpa using qRealSeries_natCast_eq_finCFraction (n := 3) (by omega)

/-- Explicit nested `Ring.inverse` C-fraction formula for `[3]_q` in `ℤ⟦X⟧`. -/
theorem qRealSeries_three_inv :
    qRealSeries 3 = Ring.inverse (1 - PowerSeries.X *
      Ring.inverse (1 + PowerSeries.X ^ 2 * Ring.inverse (1 + PowerSeries.X))) := by
  rw [qRealSeries_three_cfrac, finCFraction_def]; simp [sub_eq_add_neg]

/-- Finite C-fraction evaluation of `[4]_q` via `finCFraction`. -/
theorem qRealSeries_four_cfrac :
    qRealSeries 4 = finCFraction (1 : ℤ) 0 [(1, 1), (-1, 3), (-1, 1), (1, 1), (-1, 1)] := by
  simpa using qRealSeries_natCast_eq_finCFraction (n := 4) (by omega)

/-- Explicit nested `Ring.inverse` C-fraction formula for `[4]_q` in `ℤ⟦X⟧`. -/
theorem qRealSeries_four_inv :
    qRealSeries 4 = Ring.inverse (1 - PowerSeries.X * Ring.inverse (1 + PowerSeries.X ^ 3 *
      Ring.inverse (1 + PowerSeries.X *
        Ring.inverse (1 - PowerSeries.X * Ring.inverse (1 + PowerSeries.X))))) := by
  rw [qRealSeries_four_cfrac, finCFraction_def]; simp [sub_eq_add_neg]

/-- Finite C-fraction evaluation of `[5]_q` via `finCFraction`. -/
theorem qRealSeries_five_cfrac :
    qRealSeries 5 =
      finCFraction (1 : ℤ) 0 [(1, 1), (-1, 4), (-1, 1), (1, 1), (-1, 2), (-1, 1)] := by
  simpa using qRealSeries_natCast_eq_finCFraction (n := 5) (by omega)

/-- Explicit nested `Ring.inverse` C-fraction formula for `[5]_q` in `ℤ⟦X⟧`. -/
theorem qRealSeries_five_inv :
    qRealSeries 5 = Ring.inverse (1 - PowerSeries.X * Ring.inverse (1 + PowerSeries.X ^ 4 *
      Ring.inverse (1 + PowerSeries.X * Ring.inverse (1 - PowerSeries.X *
        Ring.inverse (1 + PowerSeries.X ^ 2 * Ring.inverse (1 + PowerSeries.X)))))) := by
  rw [qRealSeries_five_cfrac, finCFraction_def]; simp [sub_eq_add_neg]

/-- Finite C-fraction evaluation of `[1 / 3]_q` via `finCFraction`. -/
theorem qRealSeries_one_third_cfrac :
    qRealSeries (1 / 3 : ℝ) = finCFraction (1 : ℤ) 2 [(-1, 1), (1, 1), (-1, 1)] := by
  simpa using qRealSeries_one_div_nat_eq_finCFraction (n := 3) (by omega)

/-- Explicit nested `Ring.inverse` C-fraction formula for `[1 / 3]_q` in `ℤ⟦X⟧`. -/
theorem qRealSeries_one_third_inv :
    qRealSeries (1 / 3 : ℝ) = PowerSeries.X ^ 2 * Ring.inverse (1 + PowerSeries.X *
      Ring.inverse (1 - PowerSeries.X * Ring.inverse (1 + PowerSeries.X))) := by
  rw [qRealSeries_one_third_cfrac, finCFraction_def]; simp [sub_eq_add_neg]

/-- Finite C-fraction evaluation of `[1 / 4]_q` via `finCFraction`. -/
theorem qRealSeries_one_fourth_cfrac :
    qRealSeries (1 / 4 : ℝ) = finCFraction (1 : ℤ) 3 [(-1, 1), (1, 1), (-1, 2), (-1, 1)] := by
  simpa using qRealSeries_one_div_nat_eq_finCFraction (n := 4) (by omega)

/-- Explicit nested `Ring.inverse` C-fraction formula for `[1 / 4]_q` in `ℤ⟦X⟧`. -/
theorem qRealSeries_one_fourth_inv :
    qRealSeries (1 / 4 : ℝ) = PowerSeries.X ^ 3 * Ring.inverse (1 + PowerSeries.X *
      Ring.inverse (1 - PowerSeries.X *
        Ring.inverse (1 + PowerSeries.X ^ 2 * Ring.inverse (1 + PowerSeries.X)))) := by
  rw [qRealSeries_one_fourth_cfrac, finCFraction_def]; simp [sub_eq_add_neg]

/-- Finite C-fraction evaluation of `[1 / 5]_q` via `finCFraction`. -/
theorem qRealSeries_one_fifth_cfrac :
    qRealSeries (1 / 5 : ℝ) =
      finCFraction (1 : ℤ) 4 [(-1, 1), (1, 1), (-1, 3), (-1, 1), (1, 1), (-1, 1)] := by
  simpa using qRealSeries_one_div_nat_eq_finCFraction (n := 5) (by omega)

/-- Explicit nested `Ring.inverse` C-fraction formula for `[1 / 5]_q` in `ℤ⟦X⟧`. -/
theorem qRealSeries_one_fifth_inv :
    qRealSeries (1 / 5 : ℝ) = PowerSeries.X ^ 4 * Ring.inverse (1 + PowerSeries.X *
      Ring.inverse (1 - PowerSeries.X * Ring.inverse (1 + PowerSeries.X ^ 3 *
        Ring.inverse (1 + PowerSeries.X *
          Ring.inverse (1 - PowerSeries.X * Ring.inverse (1 + PowerSeries.X)))))) := by
  rw [qRealSeries_one_fifth_cfrac, finCFraction_def]; simp [sub_eq_add_neg]

/-! ### 5. Finite C-Fractions for $\left[\frac{2}{5}\right]_q$ and $\left[\frac{3}{5}\right]_q$ -/

/-- Regular continued-fraction expansion `2 / 5 = [0, 2, 2]` in `ℝ`. -/
theorem two_fifths_eq_regCFEvalReal : (2 / 5 : ℝ) = regCFEvalReal 0 [2, 2] := by
  norm_num [regCFEvalReal_cons, regCFEvalReal_nil]

/-- Regular continued-fraction expansion `3 / 5 = [0, 1, 1, 2]` in `ℝ`. -/
theorem three_fifths_eq_regCFEvalReal : (3 / 5 : ℝ) = regCFEvalReal 0 [1, 1, 2] := by
  norm_num [regCFEvalReal_cons, regCFEvalReal_nil]

private lemma signedQInt_qUnit_two :
    QAnalogue.signedQInt qUnit 2 = 1 + (qUnit : HahnSeries ℤ ℤ) := by
  rw [show (2 : ℤ) = 1 + 1 from rfl, QAnalogue.signedQInt_succ, QAnalogue.signedQInt_one, zpow_one]

private lemma qRecipInt_two :
    qRecipInt 2 =
      ((qUnit⁻¹ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) * (1 + (qUnit : HahnSeries ℤ ℤ)) := by
  rw [qRecipInt_def, show (1 : ℤ) - ((2 : ℕ) : ℤ) = -1 by omega, zpow_neg_one,
    Nat.cast_ofNat, signedQInt_qUnit_two]

private lemma isUnit_one_add_qUnit : IsUnit (1 + (qUnit : HahnSeries ℤ ℤ)) := by
  have hps : IsUnit (1 + (PowerSeries.X : ℤ⟦X⟧)) :=
    isUnit_powerSeries_of_constantCoeff_eq_one (by simp)
  simpa [ofPowerSeries_X_eq_qUnit] using hps.map (HahnSeries.ofPowerSeries ℤ ℤ)

/-- Rational generating-series formula
`[2 / 5]_q = (X^2 * (1 + X)) * (1 + X + 2 X^2 + X^3)⁻¹` in `ℤ⟦X⟧`. -/
theorem qRealSeries_two_fifths_eq_mul_inv :
    qRealSeries (2 / 5 : ℝ) =
      (PowerSeries.X ^ 2 * (1 + PowerSeries.X)) *
        Ring.inverse (1 + PowerSeries.X + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) := by
  set P : ℤ⟦X⟧ := 1 + PowerSeries.X + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3
  have hP : IsUnit P := isUnit_powerSeries_of_constantCoeff_eq_one (by simp [P])
  have hPL : IsUnit (HahnSeries.ofPowerSeries ℤ ℤ P) := hP.map (HahnSeries.ofPowerSeries ℤ ℤ)
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [ofPowerSeries_qRealSeries (by norm_num), two_fifths_eq_regCFEvalReal,
    qRealLaurent_regCFEvalReal 0 (by simp), regCFEvalQ_cons, regCFEvalQDual_cons, regCFEvalQ_nil,
    QAnalogue.signedQInt_zero, zero_add, zpow_zero, Units.val_one, one_mul, map_mul, map_mul,
    map_pow, map_add, map_one, ofPowerSeries_X_eq_qUnit,
    hP.map_ringInverse (HahnSeries.ofPowerSeries ℤ ℤ)]
  set q : HahnSeries ℤ ℤ := (qUnit : HahnSeries ℤ ℤ)
  set qi : HahnSeries ℤ ℤ := ((qUnit⁻¹ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ)
  have hqi : qi * q = 1 := Units.inv_mul qUnit
  have hpow2 : ((qUnit ^ (-((2 : ℕ) : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) = qi ^ 2 := by
    rw [zpow_neg, ← inv_zpow, zpow_natCast, Units.val_pow_eq_pow_val]
  have hmapP : HahnSeries.ofPowerSeries ℤ ℤ P = 1 + q + 2 * q ^ 2 + q ^ 3 := by
    simp [P, q, map_ofNat]
  refine ringInverse_eq_of_mul_eq hPL ?_
  rw [qRecipInt_two, hpow2, Nat.cast_ofNat, signedQInt_qUnit_two, hmapP]
  change (qi * (1 + q) + qi ^ 2 * Ring.inverse (1 + q)) * (q ^ 2 * (1 + q)) =
    1 + q + 2 * q ^ 2 + q ^ 3
  calc
    (qi * (1 + q) + qi ^ 2 * Ring.inverse (1 + q)) * (q ^ 2 * (1 + q))
      = (qi * q) * q * (1 + q) ^ 2 +
          (qi * q) ^ 2 * (Ring.inverse (1 + q) * (1 + q)) := by ring
    _ = 1 + q + 2 * q ^ 2 + q ^ 3 := by
      rw [hqi, Ring.inverse_mul_cancel _ isUnit_one_add_qUnit]; ring

/-- Non-degeneracy of the finite C-fraction step list for `[2 / 5]_q` over `ℚ`. -/
theorem isAdmissibleFinCFraction_two_fifths :
    IsAdmissibleFinCFraction (1 : ℚ) [(-2, 2), (-1 / 2, 1), (-1 / 2, 1)] := by
  norm_num

/-- Finite C-fraction representation of `[2 / 5]_q` in `ℚ⟦X⟧` obtained from `2 / 5 = [0, 2, 2]`.
-/
theorem qRealSeries_two_fifths_map_rat_cfrac :
    (qRealSeries (2 / 5 : ℝ)).map (Int.castRingHom ℚ) =
      finCFraction (1 : ℚ) 2 [(-2, 2), (-1 / 2, 1), (-1 / 2, 1)] := by
  set Pℤ : ℤ⟦X⟧ := 1 + PowerSeries.X + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3
  have hPℤ : IsUnit Pℤ := isUnit_powerSeries_of_constantCoeff_eq_one (by simp [Pℤ])
  set Pℚ : ℚ⟦X⟧ := 1 + PowerSeries.X + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3
  have hPℚ : IsUnit Pℚ := isUnit_powerSeries_of_constantCoeff_eq_one (by simp [Pℚ])
  have h1X : IsUnit (1 + (PowerSeries.X : ℚ⟦X⟧)) :=
    isUnit_powerSeries_of_constantCoeff_eq_one (by simp)
  have hlhs : (qRealSeries (2 / 5 : ℝ)).map (Int.castRingHom ℚ) =
      (PowerSeries.X ^ 2 * (1 + PowerSeries.X)) * Ring.inverse Pℚ := by
    rw [qRealSeries_two_fifths_eq_mul_inv]
    change PowerSeries.map (Int.castRingHom ℚ)
        ((PowerSeries.X ^ 2 * (1 + PowerSeries.X)) * Ring.inverse Pℤ) = _
    rw [map_mul, map_mul, map_pow, map_add, map_one, PowerSeries.map_X,
      hPℤ.map_ringInverse (PowerSeries.map (Int.castRingHom ℚ))]
    have hmap : PowerSeries.map (Int.castRingHom ℚ) Pℤ = Pℚ := by simp [Pℤ, Pℚ, map_ofNat]
    rw [hmap]
  rw [hlhs, finCFraction_def, finCFracDen_cons_pair, finCFracDen_cons_pair,
    finCFracDen_cons_pair, finCFracDen_nil, Ring.inverse_one, mul_one, map_one, one_mul, pow_one]
  set d₃ : ℚ⟦X⟧ := 1 - PowerSeries.C (-1 / 2 : ℚ) * PowerSeries.X
  have hd₃ : IsUnit d₃ := isUnit_powerSeries_of_constantCoeff_eq_one (by simp [d₃])
  have hc2 : PowerSeries.C (-2 : ℚ) = -(2 : ℚ⟦X⟧) := by
    rw [show (-2 : ℚ) = -(2 : ℚ) by norm_num, map_neg, map_ofNat]
  have hd₂_sub : d₃ - PowerSeries.C (-1 / 2 : ℚ) * PowerSeries.X = 1 + PowerSeries.X := by
    simp only [d₃]
    have hhalf : (1 : ℚ⟦X⟧) - PowerSeries.C (-1 / 2 : ℚ) * PowerSeries.X -
        PowerSeries.C (-1 / 2 : ℚ) * PowerSeries.X =
        1 + PowerSeries.C (-((-1 / 2 : ℚ) + (-1 / 2 : ℚ))) * PowerSeries.X := by
      rw [map_neg, map_add]; ring
    rw [hhalf]; norm_num
  have hd₁_sub : (1 + PowerSeries.X) - PowerSeries.C (-2 : ℚ) * PowerSeries.X ^ 2 * d₃ = Pℚ := by
    simp only [d₃, Pℚ]
    have htwo : PowerSeries.C (-2 : ℚ) * PowerSeries.C (-1 / 2 : ℚ) = (1 : ℚ⟦X⟧) := by
      rw [← map_mul]; norm_num
    have hexp : (1 + PowerSeries.X) -
        PowerSeries.C (-2 : ℚ) * PowerSeries.X ^ 2 *
          (1 - PowerSeries.C (-1 / 2 : ℚ) * PowerSeries.X) =
        1 + PowerSeries.X - PowerSeries.C (-2 : ℚ) * PowerSeries.X ^ 2 +
          (PowerSeries.C (-2 : ℚ) * PowerSeries.C (-1 / 2 : ℚ)) * PowerSeries.X ^ 3 := by ring
    rw [hexp, htwo, one_mul, hc2]; ring
  rw [ringInverse_one_sub_mul_inv hd₃ h1X hd₂_sub, ← mul_assoc,
    ringInverse_one_sub_mul_inv h1X hPℚ hd₁_sub, ← mul_assoc]

/-- Explicit nested `Ring.inverse` C-fraction formula for `[2 / 5]_q` in `ℚ⟦X⟧`:
`[2 / 5]_q = X^2 * (1 + 2 X^2 * (1 + (1 / 2) X * (1 + (1 / 2) X)⁻¹)⁻¹)⁻¹`. -/
theorem qRealSeries_two_fifths_map_rat_inv :
    (qRealSeries (2 / 5 : ℝ)).map (Int.castRingHom ℚ) =
      PowerSeries.X ^ 2 *
        Ring.inverse
          (1 + 2 * PowerSeries.X ^ 2 *
            Ring.inverse (1 + PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X *
              Ring.inverse (1 + PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X))) := by
  rw [qRealSeries_two_fifths_map_rat_cfrac, finCFraction_def]
  simp only [finCFracDen_cons_pair, finCFracDen_nil, Ring.inverse_one, mul_one, map_one, one_mul,
    pow_one]
  have hc2 : PowerSeries.C (-2 : ℚ) = -(2 : ℚ⟦X⟧) := by
    rw [show (-2 : ℚ) = -(2 : ℚ) by norm_num, map_neg, map_ofNat]
  have hch : PowerSeries.C (-1 / 2 : ℚ) = -PowerSeries.C (1 / 2 : ℚ) := by
    rw [show (-1 / 2 : ℚ) = -(1 / 2 : ℚ) by norm_num, map_neg]
  rw [hc2, hch]
  simp only [neg_mul, sub_neg_eq_add]

/-- Rational generating-series formula
`[3 / 5]_q = (X * (1 + X + X^2)) * (1 + 2 X + X^2 + X^3)⁻¹` in `ℤ⟦X⟧`. -/
theorem qRealSeries_three_fifths_eq_mul_inv :
    qRealSeries (3 / 5 : ℝ) =
      (PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2)) *
        Ring.inverse (1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3) := by
  set Q : ℤ⟦X⟧ := 1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3
  have hQ : IsUnit Q := isUnit_powerSeries_of_constantCoeff_eq_one (by simp [Q])
  have hQL : IsUnit (HahnSeries.ofPowerSeries ℤ ℤ Q) := hQ.map (HahnSeries.ofPowerSeries ℤ ℤ)
  have h3L : IsUnit (1 + (qUnit : HahnSeries ℤ ℤ) + (qUnit : HahnSeries ℤ ℤ) ^ 2) := by
    have hps : IsUnit (1 + (PowerSeries.X : ℤ⟦X⟧) + PowerSeries.X ^ 2) :=
      isUnit_powerSeries_of_constantCoeff_eq_one (by simp)
    simpa [ofPowerSeries_X_eq_qUnit] using hps.map (HahnSeries.ofPowerSeries ℤ ℤ)
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [ofPowerSeries_qRealSeries (by norm_num), three_fifths_eq_regCFEvalReal,
    qRealLaurent_regCFEvalReal 0 (by simp), regCFEvalQ_cons, regCFEvalQDual_cons,
    regCFEvalQ_cons, regCFEvalQDual_nil, QAnalogue.signedQInt_zero, zero_add, zpow_zero,
    Units.val_one, one_mul, Nat.cast_one, QAnalogue.signedQInt_one, zpow_one, qRecipInt_one,
    zpow_neg_one, map_mul, map_mul, map_add, map_add, map_one, map_pow, ofPowerSeries_X_eq_qUnit,
    hQ.map_ringInverse (HahnSeries.ofPowerSeries ℤ ℤ)]
  set q : HahnSeries ℤ ℤ := (qUnit : HahnSeries ℤ ℤ)
  set qi : HahnSeries ℤ ℤ := ((qUnit⁻¹ : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ)
  have hqi : qi * q = 1 := Units.inv_mul qUnit
  have hmapQ : HahnSeries.ofPowerSeries ℤ ℤ Q = 1 + 2 * q + q ^ 2 + q ^ 3 := by
    simp [Q, q, map_ofNat]
  have hr2 : Ring.inverse (qRecipInt 2) = q * Ring.inverse (1 + q) := by
    refine ringInverse_eq_of_mul_eq isUnit_one_add_qUnit ?_
    rw [qRecipInt_two]
    calc
      (qi * (1 + q)) * q = (qi * q) * (1 + q) := by ring
      _ = 1 + q := by rw [hqi, one_mul]
  have hm1 : Ring.inverse (1 + q * Ring.inverse (qRecipInt 2)) =
      (1 + q) * Ring.inverse (1 + q + q ^ 2) := by
    rw [hr2, ← mul_assoc, show (1 : HahnSeries ℤ ℤ) + q * q * Ring.inverse (1 + q) =
      1 - (-q ^ 2) * Ring.inverse (1 + q) by ring]
    exact ringInverse_one_sub_mul_inv isUnit_one_add_qUnit h3L (by ring)
  rw [hm1]
  refine ringInverse_eq_of_mul_eq hQL ?_
  rw [hmapQ]
  calc
    (1 + qi * ((1 + q) * Ring.inverse (1 + q + q ^ 2))) * (q * (1 + q + q ^ 2))
      = q * (1 + q + q ^ 2) +
          (qi * q) * (1 + q) * (Ring.inverse (1 + q + q ^ 2) * (1 + q + q ^ 2)) := by ring
    _ = 1 + 2 * q + q ^ 2 + q ^ 3 := by
      rw [hqi, Ring.inverse_mul_cancel _ h3L]; ring

/-- Non-degeneracy of the finite C-fraction step list for `[3 / 5]_q` over `ℤ`. -/
theorem isAdmissibleFinCFraction_three_fifths :
    IsAdmissibleFinCFraction (1 : ℤ) [(-1, 1), (-1, 1), (-1, 2)] := by
  simp

/-- Finite C-fraction representation of `[3 / 5]_q` in `ℤ⟦X⟧` obtained from `3 / 5 = [0, 1, 1, 2]`.
-/
theorem qRealSeries_three_fifths_cfrac :
    qRealSeries (3 / 5 : ℝ) = finCFraction (1 : ℤ) 1 [(-1, 1), (-1, 1), (-1, 2)] := by
  set Q : ℤ⟦X⟧ := 1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3
  have hQ : IsUnit Q := isUnit_powerSeries_of_constantCoeff_eq_one (by simp [Q])
  have h1X2 : IsUnit (1 + (PowerSeries.X : ℤ⟦X⟧) ^ 2) :=
    isUnit_powerSeries_of_constantCoeff_eq_one (by simp)
  have h1XX2 : IsUnit (1 + (PowerSeries.X : ℤ⟦X⟧) + PowerSeries.X ^ 2) :=
    isUnit_powerSeries_of_constantCoeff_eq_one (by simp)
  rw [qRealSeries_three_fifths_eq_mul_inv, finCFraction_def, finCFracDen_cons_pair,
    finCFracDen_cons_pair, finCFracDen_cons_pair, finCFracDen_nil, Ring.inverse_one, mul_one,
    map_one, one_mul, pow_one]
  have hd₃_eq : (1 : ℤ⟦X⟧) - PowerSeries.C (-1 : ℤ) * PowerSeries.X ^ 2 =
      1 + PowerSeries.X ^ 2 := by simp [sub_eq_add_neg]
  rw [hd₃_eq, ringInverse_one_sub_mul_inv h1X2 h1XX2 (by simp; ring), ← mul_assoc,
    ringInverse_one_sub_mul_inv h1XX2 hQ (by simp [Q]; ring), ← mul_assoc]

/-- Explicit nested `Ring.inverse` C-fraction formula for `[3 / 5]_q` in `ℤ⟦X⟧`:
`[3 / 5]_q = X * (1 + X * (1 + X * (1 + X^2)⁻¹)⁻¹)⁻¹`. -/
theorem qRealSeries_three_fifths_inv :
    qRealSeries (3 / 5 : ℝ) =
      PowerSeries.X *
        Ring.inverse
          (1 + PowerSeries.X *
            Ring.inverse (1 + PowerSeries.X * Ring.inverse (1 + PowerSeries.X ^ 2))) := by
  rw [qRealSeries_three_fifths_cfrac, finCFraction_def]
  simp [sub_eq_add_neg]

end Papers.arxiv_2312_17009
