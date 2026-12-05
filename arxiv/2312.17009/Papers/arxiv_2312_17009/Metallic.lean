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

public import PaperLib.RingTheory.PowerSeries.HankelFraction
public import Papers.arxiv_2312_17009.GapTheorem
public import Papers.arxiv_2312_17009.ModularInvariance

/-!
# Metallic $q$-Irrationals, Quadratic Functional Equations, and Radical Formulas

Formalization of metallic $q$-deformed irrationals, quadratic functional equations, formal
square-root generating functions, gap expansions, Hirzebruch--Jung continued fractions, shifted
functional equations, and Catalan substitution following Valentin Ovsienko and Emmanuel Pedon,
*Continued fractions for $q$-deformed real numbers, $\{-1,0,1\}$-Hankel determinants, and
Somos-Gale-Robinson sequences* (`main.tex`, Subsections 1.2, 2.1,
and 2.4).

## Main declarations

- `Papers.arxiv_2312_17009.seriesShift` ,
  `Papers.arxiv_2312_17009.hankelDet_seriesShift` ,
  `Papers.arxiv_2312_17009.metallicNumber` ,
  `Papers.arxiv_2312_17009.irrational_metallicNumber`,
  `Papers.arxiv_2312_17009.regCFSeq_metallicNumber`,
  `Papers.arxiv_2312_17009.metallicNumber_bounds` : coefficient-shift operator and metallic
  irrationals $y_n$.
- `Papers.arxiv_2312_17009.metallicQSeries` , `Papers.arxiv_2312_17009.goldenQSeries` ,
  `Papers.arxiv_2312_17009.silverQSeries` ,
  `Papers.arxiv_2312_17009.bronzeQSeries` , `Papers.arxiv_2312_17009.platinumQSeries` ,
  `Papers.arxiv_2312_17009.goldenShift` ,
  `Papers.arxiv_2312_17009.silverShift` , `Papers.arxiv_2312_17009.bronzeShift` ,
  `Papers.arxiv_2312_17009.platinumShift` : metallic $q$-series.
- `Papers.arxiv_2312_17009.metallicQSeries_quadratic` ,
  `Papers.arxiv_2312_17009.eq_map_metallicQSeries_iff` ,
  `Papers.arxiv_2312_17009.eq_metallicQSeries_iff`,
  `Papers.arxiv_2312_17009.two_mul_X_mul_metallicQSeries_map_eq_add_posSqrt`,
  `Papers.arxiv_2312_17009.coeff_metallicQSeries_of_lt` ,
  `Papers.arxiv_2312_17009.coeff_metallicQSeries_eq_zero` ,
  `Papers.arxiv_2312_17009.coeff_metallicQSeries_two_mul` ,
  `Papers.arxiv_2312_17009.metallicQSeries_neg_coeff_counterexample` :
  quadratic functional equation, radical formula, length-$n$ gap, and sign counterexamples.
- `Papers.arxiv_2312_17009.goldenQSeries_eq_hj_inv_cfLimit` ,
  `Papers.arxiv_2312_17009.silverQSeries_eq_hj_inv_cfLimit` ,
  `Papers.arxiv_2312_17009.qRealSeries_sqrt_two_eq_silverShift_one`,
  `Papers.arxiv_2312_17009.goldenQSeries_eq_catalanSeries_subst` : Hirzebruch--Jung expansions,
  shifted functional
  equations, discriminant factorizations, and Catalan substitution.

## Source correspondence

- `main.tex`:
  - Subsection 1.2 (`\label{GoEq}`, Catalan relation):
    `Papers.arxiv_2312_17009.metallicNumber` , `Papers.arxiv_2312_17009.goldenQSeries` ,
    `Papers.arxiv_2312_17009.silverQSeries` ,
    `Papers.arxiv_2312_17009.goldenShift`, `Papers.arxiv_2312_17009.silverShift`,
    `Papers.arxiv_2312_17009.two_mul_X_mul_goldenQSeries_map_eq`,
    `Papers.arxiv_2312_17009.goldenQSeries_eq_catalanSeries_subst` ,
    `Papers.arxiv_2312_17009.X_mul_goldenShift_one` ,
    `Papers.arxiv_2312_17009.X_sq_mul_goldenShift_two` ,
    `Papers.arxiv_2312_17009.X_cube_mul_goldenShift_three` ,
    `Papers.arxiv_2312_17009.two_mul_X_mul_silverQSeries_map_eq` ,
    `Papers.arxiv_2312_17009.X_mul_silverShift_one` ,
    `Papers.arxiv_2312_17009.X_sq_mul_silverShift_two` ,
    `Papers.arxiv_2312_17009.X_cube_mul_silverShift_three` ,
    `Papers.arxiv_2312_17009.X_pow_four_mul_silverShift_four`.
  - Subsection 2.1:
    `Papers.arxiv_2312_17009.hjUpperSeq_golden` ,
    `Papers.arxiv_2312_17009.goldenQSeries_eq_hj_inv_cfLimit` ,
    `Papers.arxiv_2312_17009.goldenQSeries_regCF_step` ,
    `Papers.arxiv_2312_17009.hjUpperSeq_silver_succ` ,
    `Papers.arxiv_2312_17009.silverQSeries_eq_hj_inv_cfLimit` ,
    `Papers.arxiv_2312_17009.silverQSeries_regCF_step` ,
    `Papers.arxiv_2312_17009.qRealSeries_sqrt_two_eq_silverShift_one`.
  - Subsection 2.4:
    `Papers.arxiv_2312_17009.metallicQSeries_quadratic` ,
    `Papers.arxiv_2312_17009.eq_map_metallicQSeries_iff` ,
    `Papers.arxiv_2312_17009.eq_metallicQSeries_iff`,
    `Papers.arxiv_2312_17009.two_mul_X_mul_metallicQSeries_map_eq_add_posSqrt`,
    `Papers.arxiv_2312_17009.coeff_metallicQSeries_of_lt` ,
    `Papers.arxiv_2312_17009.coeff_metallicQSeries_eq_zero` ,
    `Papers.arxiv_2312_17009.coeff_metallicQSeries_two_mul` ,
    `Papers.arxiv_2312_17009.goldenQSeries_quadratic` ,
    `Papers.arxiv_2312_17009.goldenShift_one_quadratic` ,
    `Papers.arxiv_2312_17009.goldenShift_two_quadratic` ,
    `Papers.arxiv_2312_17009.goldenShift_three_quadratic` ,
    `Papers.arxiv_2312_17009.silverQSeries_quadratic` ,
    `Papers.arxiv_2312_17009.silverShift_one_quadratic` ,
    `Papers.arxiv_2312_17009.silverShift_two_quadratic` ,
    `Papers.arxiv_2312_17009.silverShift_three_quadratic` ,
    `Papers.arxiv_2312_17009.silverShift_four_quadratic` ,
    `Papers.arxiv_2312_17009.two_mul_X_mul_bronzeQSeries_map_eq` ,
    `Papers.arxiv_2312_17009.bronzeQSeries_quadratic` ,
    `Papers.arxiv_2312_17009.bronzeShift_one_quadratic` ,
    `Papers.arxiv_2312_17009.two_mul_X_mul_platinumQSeries_map_eq` ,
    `Papers.arxiv_2312_17009.platinumQSeries_quadratic` ,
    `Papers.arxiv_2312_17009.qRealSeries_sqrt_five_eq_platinumShift_two` .

## Formalization Notes

- **Sign of higher-degree coefficients in `\label{GapY}` (Subsection 2.4, Corollary 2.6)**:
  The prose states $\kappa_i \in \mathbb{Z}_{\ge 0}$ for $i \ge 2n + 1$, whereas `\label{GapThm}`
  and `\label{SilverSerEq}` have signed coefficients $\kappa_i \in \mathbb{Z}$,
  e.g. $[q^3] G(q) = -1 < 0$ and $[q^6] S(q) = -2 < 0$
  (`Papers.arxiv_2312_17009.metallicQSeries_neg_coeff_counterexample`).
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2312_17009

/-! ### Formal Coefficient Shift Operator -/

section SeriesShift

section Semiring

variable {R : Type*} [Semiring R]

/-- Coefficient-shift operator sending $f = \sum_{i \ge 0} c_i X^i \in R\llbracket X \rrbracket$ to
$f^{(\ell)} = \sum_{i \ge 0} c_{i + \ell} X^i$. -/
noncomputable def seriesShift (f : R⟦X⟧) (ℓ : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun i ↦ PowerSeries.coeff (i + ℓ) f

/-- Definitional unfolding of `seriesShift`. -/
theorem seriesShift_def (f : R⟦X⟧) (ℓ : ℕ) :
    seriesShift f ℓ = PowerSeries.mk fun i ↦ PowerSeries.coeff (i + ℓ) f := by rfl

@[simp, grind =] theorem coeff_seriesShift (f : R⟦X⟧) (ℓ i : ℕ) :
    PowerSeries.coeff i (seriesShift f ℓ) = PowerSeries.coeff (i + ℓ) f := PowerSeries.coeff_mk i _
@[simp, grind =] theorem constantCoeff_seriesShift (f : R⟦X⟧) (ℓ : ℕ) :
    PowerSeries.constantCoeff (seriesShift f ℓ) = PowerSeries.coeff ℓ f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesShift, zero_add]
@[simp, grind =] theorem seriesShift_zero (f : R⟦X⟧) : seriesShift f 0 = f := by ext i; simp
@[simp, grind =] theorem seriesShift_add (f : R⟦X⟧) (ℓ₁ ℓ₂ : ℕ) :
    seriesShift (seriesShift f ℓ₁) ℓ₂ = seriesShift f (ℓ₁ + ℓ₂) := by
  ext i; simp [Nat.add_assoc, Nat.add_comm ℓ₂ ℓ₁]

/-- Compatibility of `seriesShift` with `PowerSeries.map`. -/
theorem map_seriesShift {S : Type*} [Semiring S] (φ : R →+* S) (f : R⟦X⟧) (ℓ : ℕ) :
    (seriesShift f ℓ).map φ = seriesShift (f.map φ) ℓ := by ext i; simp

/-- Truncation-plus-tail decomposition of any formal power series at degree `ℓ`. -/
theorem eq_sum_range_add_pow_mul_seriesShift (f : R⟦X⟧) (ℓ : ℕ) :
    f = (∑ j ∈ Finset.range ℓ, PowerSeries.C (PowerSeries.coeff j f) * PowerSeries.X ^ j) +
      PowerSeries.X ^ ℓ * seriesShift f ℓ := by
  ext i; rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
  by_cases hi : i < ℓ
  · rw [ite_eq_right (by omega : ¬ ℓ ≤ i), add_zero,
      Finset.sum_eq_single i (fun j _ hj ↦ by simp [PowerSeries.coeff_X_pow, Ne.symm hj])
        (fun hmem ↦ (hmem (Finset.mem_range.mpr hi)).elim)]
    simp [PowerSeries.coeff_X_pow]
  · rw [Finset.sum_eq_zero (fun j hj ↦ by
        have hlt := Finset.mem_range.mp hj
        simp [PowerSeries.coeff_X_pow, show i ≠ j by omega]),
      zero_add, ite_eq_left (by omega : ℓ ≤ i), coeff_seriesShift,
      Nat.sub_add_cancel (by omega : ℓ ≤ i)]

end Semiring

@[simp, grind =] theorem hankelDet_seriesShift {R : Type*} [CommRing R] (f : R⟦X⟧) (ℓ n m : ℕ) :
    PowerSeries.hankelDet (seriesShift f ℓ) n m = PowerSeries.hankelDet f n (m + ℓ) :=
  PowerSeries.hankelDet_shift (fun i ↦ coeff_seriesShift f ℓ i) n m

end SeriesShift

/-! ### Metallic Irrationals and Named $q$-Series -/

/-- The `n`-th metallic number $y_n = \frac{n + \sqrt{n^2 + 4}}{2} \in \mathbb{R}$. -/
noncomputable def metallicNumber (n : ℕ) : ℝ := ((n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + 4)) / 2
/-- Definitional unfolding of `metallicNumber`. -/
theorem metallicNumber_def (n : ℕ) :
    metallicNumber n = ((n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 + 4)) / 2 := by rfl

/-- Every metallic number is strictly positive. -/
theorem metallicNumber_pos (n : ℕ) : 0 < metallicNumber n := by
  rw [metallicNumber_def]
  have hs : 0 < Real.sqrt ((n : ℝ) ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Quadratic relation $y_n^2 - n y_n - 1 = 0$ satisfied by `metallicNumber n`. -/
theorem metallicNumber_sq (n : ℕ) :
    metallicNumber n ^ 2 - (n : ℝ) * metallicNumber n - 1 = 0 := by
  have hsq : Real.sqrt ((n : ℝ) ^ 2 + 4) ^ 2 = (n : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  rw [metallicNumber_def]; linear_combination (1 / 4 : ℝ) * hsq

/-- Fixed-point relation $y_n = n + y_n^{-1}$ for `metallicNumber n`. -/
theorem metallicNumber_eq_add_inv (n : ℕ) :
    metallicNumber n = (n : ℝ) + (metallicNumber n)⁻¹ := by
  have hne : metallicNumber n ≠ 0 := (metallicNumber_pos n).ne'
  apply eq_of_sub_eq_zero; field_simp [hne]; linear_combination metallicNumber_sq n

/-- Strict lower bound `n < metallicNumber n` for all `n : ℕ`. -/
theorem natCast_lt_metallicNumber (n : ℕ) : (n : ℝ) < metallicNumber n := by
  linarith [metallicNumber_eq_add_inv n, inv_pos.mpr (metallicNumber_pos n)]

/-- Every metallic number satisfies `1 ≤ metallicNumber n`. -/
theorem one_le_metallicNumber (n : ℕ) : 1 ≤ metallicNumber n := by
  cases n with
  | zero =>
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [metallicNumber_def, Nat.cast_zero, zero_pow two_ne_zero, zero_add, zero_add, h4]; norm_num
  | succ m =>
    exact (by exact_mod_cast Nat.succ_pos m : (1 : ℝ) ≤ (m + 1 : ℕ)).trans
      (natCast_lt_metallicNumber (m + 1)).le

/-- Strict upper bound `metallicNumber n < n + 1` for `1 ≤ n`. -/
theorem metallicNumber_lt_add_one {n : ℕ} (hn : 1 ≤ n) : metallicNumber n < (n : ℝ) + 1 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : Real.sqrt ((n : ℝ) ^ 2 + 4) ^ 2 < ((n : ℝ) + 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; nlinarith
  rw [metallicNumber_def]; nlinarith [Real.sqrt_nonneg ((n : ℝ) ^ 2 + 4)]

/-- Sharp rational bounds `n + 1 / (n + 1) < metallicNumber n < n + 1 / n` for `1 ≤ n`. -/
theorem metallicNumber_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) + 1 / ((n : ℝ) + 1) < metallicNumber n ∧
      metallicNumber n < (n : ℝ) + 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo : 1 / ((n : ℝ) + 1) < (metallicNumber n)⁻¹ := by
    simpa [one_div] using inv_strictAnti₀ (metallicNumber_pos n) (metallicNumber_lt_add_one hn)
  have hhi : (metallicNumber n)⁻¹ < 1 / (n : ℝ) := by
    simpa [one_div] using inv_strictAnti₀ hn_pos (natCast_lt_metallicNumber n)
  have heq := metallicNumber_eq_add_inv n; exact ⟨by linarith, by linarith⟩

@[simp, grind =] theorem floor_metallicNumber {n : ℕ} (hn : 1 ≤ n) :
    ⌊metallicNumber n⌋ = (n : ℤ) :=
  Int.floor_eq_iff.mpr ⟨by exact_mod_cast (natCast_lt_metallicNumber n).le,
    by exact_mod_cast metallicNumber_lt_add_one hn⟩

/-- Irrationality of `metallicNumber n` for `1 ≤ n`. -/
theorem irrational_metallicNumber {n : ℕ} (hn : 1 ≤ n) : Irrational (metallicNumber n) := by
  have hnsq : ¬IsSquare (n ^ 2 + 4) := by
    rintro ⟨m, hm⟩; rw [sq] at hm
    have hlo : n < m := by nlinarith
    have hhi : m < n + 2 := by nlinarith
    obtain rfl : m = n + 1 := by omega
    ring_nf at hm; omega
  have hsqrt : Irrational (Real.sqrt ((n : ℝ) ^ 2 + 4)) := by
    rw [show ((n : ℝ) ^ 2 + 4) = ((n ^ 2 + 4 : ℕ) : ℝ) by push_cast; ring]
    exact irrational_sqrt_natCast_iff.mpr hnsq
  rintro ⟨q, hq⟩; exact hsqrt ⟨2 * q - (n : ℚ), by push_cast; linarith [metallicNumber_def n]⟩

@[simp, grind =] theorem regCFNext_metallicNumber {n : ℕ} (hn : 1 ≤ n) :
    regCFNext (metallicNumber n) = metallicNumber n := by
  have hsub : metallicNumber n - (n : ℝ) = (metallicNumber n)⁻¹ := by
    linarith [metallicNumber_eq_add_inv n]
  rw [regCFNext_def, floor_metallicNumber hn, Int.cast_natCast, hsub, inv_inv]

@[simp, grind =] theorem regCFIter_metallicNumber {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    regCFIter (metallicNumber n) k = metallicNumber n := by
  induction k with
  | zero => exact regCFIter_zero _
  | succ k ih => rw [regCFIter_succ, regCFNext_metallicNumber hn, ih]

/-- For `1 ≤ n`, `metallicNumber n` has the `1`-periodic regular continued-fraction expansion
`[n, n, n, ...]`. -/
@[simp, grind =] theorem regCFSeq_metallicNumber {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    regCFSeq (metallicNumber n) k = (n : ℤ) := by
  rw [regCFSeq_def, regCFIter_metallicNumber hn, floor_metallicNumber hn]

/-- The $q$-deformed `n`-th metallic number $[y_n]_q \in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def metallicQSeries (n : ℕ) : ℤ⟦X⟧ := qRealSeries (metallicNumber n)
/-- Definitional unfolding of `metallicQSeries`. -/
theorem metallicQSeries_def (n : ℕ) : metallicQSeries n = qRealSeries (metallicNumber n) := by rfl
@[simp, grind =] theorem constantCoeff_metallicQSeries (n : ℕ) :
    PowerSeries.constantCoeff (metallicQSeries n) = 1 :=
  constantCoeff_qRealSeries_of_one_le (one_le_metallicNumber n)
/-- Every metallic $q$-series is a unit in `ℤ⟦X⟧`. -/
theorem isUnit_metallicQSeries (n : ℕ) : IsUnit (metallicQSeries n) :=
  isUnit_qRealSeries_of_one_le (one_le_metallicNumber n)

/-- The $q$-deformed golden ratio $G(q) = [y_1]_q \in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def goldenQSeries : ℤ⟦X⟧ := metallicQSeries 1
/-- Definitional unfolding of `goldenQSeries`. -/
theorem goldenQSeries_def : goldenQSeries = metallicQSeries 1 := by rfl
@[simp, grind =] theorem constantCoeff_goldenQSeries :
    PowerSeries.constantCoeff goldenQSeries = 1 := constantCoeff_metallicQSeries 1
/-- `goldenQSeries` is a unit in `ℤ⟦X⟧`. -/
theorem isUnit_goldenQSeries : IsUnit goldenQSeries := isUnit_metallicQSeries 1

/-- The $q$-deformed silver ratio $S(q) = [y_2]_q \in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def silverQSeries : ℤ⟦X⟧ := metallicQSeries 2
/-- Definitional unfolding of `silverQSeries`. -/
theorem silverQSeries_def : silverQSeries = metallicQSeries 2 := by rfl
@[simp, grind =] theorem constantCoeff_silverQSeries :
    PowerSeries.constantCoeff silverQSeries = 1 := constantCoeff_metallicQSeries 2
/-- `silverQSeries` is a unit in `ℤ⟦X⟧`. -/
theorem isUnit_silverQSeries : IsUnit silverQSeries := isUnit_metallicQSeries 2

/-- The $q$-deformed bronze ratio $B(q) = [y_3]_q \in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def bronzeQSeries : ℤ⟦X⟧ := metallicQSeries 3
/-- Definitional unfolding of `bronzeQSeries`. -/
theorem bronzeQSeries_def : bronzeQSeries = metallicQSeries 3 := by rfl
@[simp, grind =] theorem constantCoeff_bronzeQSeries :
    PowerSeries.constantCoeff bronzeQSeries = 1 := constantCoeff_metallicQSeries 3

/-- The $q$-deformed platinum ratio $P(q) = [y_4]_q \in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def platinumQSeries : ℤ⟦X⟧ := metallicQSeries 4
/-- Definitional unfolding of `platinumQSeries`. -/
theorem platinumQSeries_def : platinumQSeries = metallicQSeries 4 := by rfl
@[simp, grind =] theorem constantCoeff_platinumQSeries :
    PowerSeries.constantCoeff platinumQSeries = 1 := constantCoeff_metallicQSeries 4

/-- The `ℓ`-th shifted golden $q$-series $G^{(\ell)}(q) \in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def goldenShift (ℓ : ℕ) : ℤ⟦X⟧ := seriesShift goldenQSeries ℓ
/-- Definitional unfolding of `goldenShift`. -/
theorem goldenShift_def (ℓ : ℕ) : goldenShift ℓ = seriesShift goldenQSeries ℓ := by rfl
@[simp, grind =] theorem goldenShift_zero : goldenShift 0 = goldenQSeries := seriesShift_zero _
@[simp, grind =] theorem seriesShift_goldenShift (ℓ₁ ℓ₂ : ℕ) :
    seriesShift (goldenShift ℓ₁) ℓ₂ = goldenShift (ℓ₁ + ℓ₂) := seriesShift_add _ ℓ₁ ℓ₂
@[simp, grind =] theorem coeff_goldenShift (ℓ i : ℕ) :
    PowerSeries.coeff i (goldenShift ℓ) = PowerSeries.coeff (i + ℓ) goldenQSeries :=
  coeff_seriesShift _ ℓ i
@[simp, grind =] theorem hankelDet_goldenShift (ℓ n m : ℕ) :
    PowerSeries.hankelDet (goldenShift ℓ) n m = PowerSeries.hankelDet goldenQSeries n (m + ℓ) :=
  hankelDet_seriesShift _ ℓ n m

/-- The `ℓ`-th shifted silver $q$-series $S^{(\ell)}(q) \in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def silverShift (ℓ : ℕ) : ℤ⟦X⟧ := seriesShift silverQSeries ℓ
/-- Definitional unfolding of `silverShift`. -/
theorem silverShift_def (ℓ : ℕ) : silverShift ℓ = seriesShift silverQSeries ℓ := by rfl
@[simp, grind =] theorem silverShift_zero : silverShift 0 = silverQSeries := seriesShift_zero _
@[simp, grind =] theorem seriesShift_silverShift (ℓ₁ ℓ₂ : ℕ) :
    seriesShift (silverShift ℓ₁) ℓ₂ = silverShift (ℓ₁ + ℓ₂) := seriesShift_add _ ℓ₁ ℓ₂
@[simp, grind =] theorem coeff_silverShift (ℓ i : ℕ) :
    PowerSeries.coeff i (silverShift ℓ) = PowerSeries.coeff (i + ℓ) silverQSeries :=
  coeff_seriesShift _ ℓ i
@[simp, grind =] theorem hankelDet_silverShift (ℓ n m : ℕ) :
    PowerSeries.hankelDet (silverShift ℓ) n m = PowerSeries.hankelDet silverQSeries n (m + ℓ) :=
  hankelDet_seriesShift _ ℓ n m

/-- The `ℓ`-th shifted bronze $q$-series $B^{(\ell)}(q) \in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def bronzeShift (ℓ : ℕ) : ℤ⟦X⟧ := seriesShift bronzeQSeries ℓ
/-- Definitional unfolding of `bronzeShift`. -/
theorem bronzeShift_def (ℓ : ℕ) : bronzeShift ℓ = seriesShift bronzeQSeries ℓ := by rfl
@[simp, grind =] theorem bronzeShift_zero : bronzeShift 0 = bronzeQSeries := seriesShift_zero _
@[simp, grind =] theorem seriesShift_bronzeShift (ℓ₁ ℓ₂ : ℕ) :
    seriesShift (bronzeShift ℓ₁) ℓ₂ = bronzeShift (ℓ₁ + ℓ₂) := seriesShift_add _ ℓ₁ ℓ₂
@[simp, grind =] theorem coeff_bronzeShift (ℓ i : ℕ) :
    PowerSeries.coeff i (bronzeShift ℓ) = PowerSeries.coeff (i + ℓ) bronzeQSeries :=
  coeff_seriesShift _ ℓ i
@[simp, grind =] theorem hankelDet_bronzeShift (ℓ n m : ℕ) :
    PowerSeries.hankelDet (bronzeShift ℓ) n m = PowerSeries.hankelDet bronzeQSeries n (m + ℓ) :=
  hankelDet_seriesShift _ ℓ n m

/-- The `ℓ`-th shifted platinum $q$-series $P^{(\ell)}(q) \in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def platinumShift (ℓ : ℕ) : ℤ⟦X⟧ := seriesShift platinumQSeries ℓ
/-- Definitional unfolding of `platinumShift`. -/
theorem platinumShift_def (ℓ : ℕ) : platinumShift ℓ = seriesShift platinumQSeries ℓ := by rfl
@[simp, grind =] theorem platinumShift_zero :
    platinumShift 0 = platinumQSeries := seriesShift_zero _
@[simp, grind =] theorem seriesShift_platinumShift (ℓ₁ ℓ₂ : ℕ) :
    seriesShift (platinumShift ℓ₁) ℓ₂ = platinumShift (ℓ₁ + ℓ₂) := seriesShift_add _ ℓ₁ ℓ₂
@[simp, grind =] theorem coeff_platinumShift (ℓ i : ℕ) :
    PowerSeries.coeff i (platinumShift ℓ) = PowerSeries.coeff (i + ℓ) platinumQSeries :=
  coeff_seriesShift _ ℓ i
@[simp, grind =] theorem hankelDet_platinumShift (ℓ n m : ℕ) :
    PowerSeries.hankelDet (platinumShift ℓ) n m =
      PowerSeries.hankelDet platinumQSeries n (m + ℓ) :=
  hankelDet_seriesShift _ ℓ n m

/-! ### Quadratic Functional Equation, Square-Root Formula, and Gap Expansion -/

private lemma coe_polyQInt_eq_qInt {R : Type*} [Semiring R] (n : ℕ) :
    ((QAnalogue.polyQInt R n : R[X]) : R⟦X⟧) = QAnalogue.qInt (PowerSeries.X : R⟦X⟧) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QAnalogue.polyQInt_succ, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X, ih,
      QAnalogue.qInt_succ]

private lemma one_sub_X_mul_coe_polyQInt {R : Type*} [Ring R] (n : ℕ) :
    (1 - PowerSeries.X) * (QAnalogue.polyQInt R n : R⟦X⟧) = 1 - (PowerSeries.X : R⟦X⟧) ^ n := by
  rw [coe_polyQInt_eq_qInt, QAnalogue.one_sub_mul_qInt]
private lemma map_coe_polyQInt {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (n : ℕ) :
    ((QAnalogue.polyQInt R n : R[X]) : R⟦X⟧).map φ = (QAnalogue.polyQInt S n : S⟦X⟧) := by
  ext k; rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe,
    ← Polynomial.coeff_map, QAnalogue.map_polyQInt]
private lemma constantCoeff_X_pow_pos {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ n) = 0 := by
  rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]
private lemma eq_of_X_pow_mul_eq {R : Type*} [Semiring R] {k : ℕ} {f g : R⟦X⟧}
    (h : PowerSeries.X ^ k * f = PowerSeries.X ^ k * g) : f = g := by
  ext i; simpa only [PowerSeries.coeff_X_pow_mul] using congrArg (PowerSeries.coeff (i + k)) h

/-- Two-step regular continued-fraction fixed-point equation for `metallicQSeries n` (`1 ≤ n`). -/
theorem metallicQSeries_regCF_step {n : ℕ} (hn : 1 ≤ n) :
    metallicQSeries n =
      (QAnalogue.polyQInt ℤ n : ℤ⟦X⟧) + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n) *
        Ring.inverse ((PowerSeries.X : ℤ⟦X⟧) * (QAnalogue.polyQInt ℤ n : ℤ⟦X⟧) +
          Ring.inverse (metallicQSeries n)) := by
  set y : ℝ := metallicNumber n; set Y : ℤ⟦X⟧ := metallicQSeries n
  have hy0 : 0 < y := metallicNumber_pos n; have hY : IsUnit Y := isUnit_metallicQSeries n
  have hinvY_const : PowerSeries.constantCoeff (Ring.inverse Y) = 1 := by
    have hm := congrArg PowerSeries.constantCoeff (Ring.mul_inverse_cancel Y hY)
    rwa [map_mul, constantCoeff_metallicQSeries, one_mul, map_one] at hm
  set D : ℤ⟦X⟧ := (PowerSeries.X : ℤ⟦X⟧) * (QAnalogue.polyQInt ℤ n : ℤ⟦X⟧) + Ring.inverse Y
  have hD : IsUnit D := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [D, hinvY_const]
  have hy_two : y = ((n : ℤ) : ℝ) + ((n : ℝ) + y⁻¹)⁻¹ := by
    rw [Int.cast_natCast, ← metallicNumber_eq_add_inv n]; exact metallicNumber_eq_add_inv n
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  have hY_eq : HahnSeries.ofPowerSeries ℤ ℤ Y = qRealLaurent y := ofPowerSeries_qRealSeries hy0.le
  rw [hY_eq]; conv_lhs => rw [hy_two]
  rw [qRealLaurent_regCF_two_step (n : ℤ) hn hy0, map_add, map_mul, map_pow,
    ofPowerSeries_polyQInt, ofPowerSeries_X_eq_qUnit,
    hD.map_ringInverse (HahnSeries.ofPowerSeries ℤ ℤ)]
  congr 1
  have hD_map : HahnSeries.ofPowerSeries ℤ ℤ D =
      ((qUnit ^ (n : ℤ) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
        (qRecipInt n + ((qUnit ^ (-(n : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
          Ring.inverse (qRealLaurent y)) := by
    simp only [D, map_add, map_mul, ofPowerSeries_X_eq_qUnit, ofPowerSeries_polyQInt,
      hY.map_ringInverse (HahnSeries.ofPowerSeries ℤ ℤ), hY_eq]
    have hpow1 : ((qUnit ^ (n : ℤ) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
        ((qUnit ^ (1 - (n : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) =
        (qUnit : HahnSeries ℤ ℤ) := by
      rw [← Units.val_mul, ← zpow_add, show (n : ℤ) + (1 - (n : ℤ)) = 1 by omega, zpow_one]
    have hpow2 : ((qUnit ^ (n : ℤ) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
        ((qUnit ^ (-(n : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    rw [qRecipInt_def, mul_add, ← mul_assoc, hpow1, ← mul_assoc, hpow2, one_mul]
  have hpow_2n : (qUnit : HahnSeries ℤ ℤ) ^ (2 * n) =
      ((qUnit ^ (n : ℤ) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
        ((qUnit ^ (n : ℤ) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, two_mul, Nat.cast_add, zpow_add, Units.val_mul]
  rw [hD_map, Ring.inverse_mul (Or.inl (qUnit ^ (n : ℤ)).isUnit), hpow_2n]
  have hqn := Ring.mul_inverse_cancel _ (qUnit ^ (n : ℤ)).isUnit
  linear_combination
    -((qUnit ^ (n : ℤ) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
      Ring.inverse (qRecipInt n + ((qUnit ^ (-(n : ℤ)) : (HahnSeries ℤ ℤ)ˣ) : HahnSeries ℤ ℤ) *
        Ring.inverse (qRealLaurent y)) * hqn

/-- Quadratic functional equation satisfied by `metallicQSeries n` for `1 ≤ n`:
$X [y_n]_X^2 + ((1 + X^n)(1 - X) - X [n]_X) [y_n]_X = 1$. -/
theorem metallicQSeries_quadratic {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.X * metallicQSeries n ^ 2 +
      ((1 + PowerSeries.X ^ n) * (1 - PowerSeries.X) -
        PowerSeries.X * (QAnalogue.polyQInt ℤ n : ℤ⟦X⟧)) * metallicQSeries n = 1 := by
  set Y : ℤ⟦X⟧ := metallicQSeries n
  set P : ℤ⟦X⟧ := (QAnalogue.polyQInt ℤ n : ℤ⟦X⟧)
  have hY : IsUnit Y := isUnit_metallicQSeries n
  have hYinv : Ring.inverse Y * Y = 1 := Ring.inverse_mul_cancel Y hY
  have hinvY_const : PowerSeries.constantCoeff (Ring.inverse Y) = 1 := by
    have hm := congrArg PowerSeries.constantCoeff hYinv
    rwa [map_mul, constantCoeff_metallicQSeries, mul_one, map_one] at hm
  set D : ℤ⟦X⟧ := PowerSeries.X * P + Ring.inverse Y
  have hD : IsUnit D := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [D, hinvY_const]
  have hstep : Y - P = PowerSeries.X ^ (2 * n) * Ring.inverse D := by
    linear_combination metallicQSeries_regCF_step hn
  have hclear1 : (Y - P) * D = PowerSeries.X ^ (2 * n) := by
    rw [hstep, mul_assoc, Ring.inverse_mul_cancel D hD, mul_one]
  have hclear2 : (Y - P) * (PowerSeries.X * P * Y + 1) = PowerSeries.X ^ (2 * n) * Y := by
    calc (Y - P) * (PowerSeries.X * P * Y + 1)
        = (Y - P) * D * Y - (Y - P) * (Ring.inverse Y * Y - 1) := by dsimp [D]; ring
      _ = PowerSeries.X ^ (2 * n) * Y := by rw [hclear1, hYinv, sub_self, mul_zero, sub_zero]
  have htelesc : (1 + PowerSeries.X ^ n) * ((1 - PowerSeries.X) * P) =
      1 - PowerSeries.X ^ (2 * n) := by rw [one_sub_X_mul_coe_polyQInt, two_mul, pow_add]; ring
  have hmulP : P * (PowerSeries.X * Y ^ 2 +
      ((1 + PowerSeries.X ^ n) * (1 - PowerSeries.X) - PowerSeries.X * P) * Y - 1) = 0 := by
    linear_combination hclear2 + Y * htelesc
  have hP_unit : IsUnit P := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_polyQInt_powerSeries hn]
    exact isUnit_one
  exact eq_of_sub_eq_zero (hP_unit.mul_right_eq_zero.mp hmulP)

/-- Over any commutative ring `R`, `(metallicQSeries n).map (Int.castRingHom R)` is the unique
formal power series satisfying the `n`-th metallic quadratic functional equation (`1 ≤ n`). -/
theorem eq_map_metallicQSeries_iff {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (Y : R⟦X⟧) :
    Y = (metallicQSeries n).map (Int.castRingHom R) ↔
      PowerSeries.X * Y ^ 2 + ((1 + PowerSeries.X ^ n) * (1 - PowerSeries.X) -
        PowerSeries.X * (QAnalogue.polyQInt R n : R⟦X⟧)) * Y = 1 := by
  let M : R⟦X⟧ := (metallicQSeries n).map (Int.castRingHom R)
  let Q : R⟦X⟧ := (1 + PowerSeries.X ^ n) * (1 - PowerSeries.X) -
    PowerSeries.X * (QAnalogue.polyQInt R n : R⟦X⟧)
  have hM : PowerSeries.X * M ^ 2 + Q * M = 1 := by
    simpa only [M, Q, map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X,
      map_coe_polyQInt] using
      congrArg (PowerSeries.map (Int.castRingHom R)) (metallicQSeries_quadratic hn)
  refine ⟨fun hY ↦ hY ▸ hM, fun hY ↦ ?_⟩
  have hprod : (Y - M) * (PowerSeries.X * (Y + M) + Q) = 0 := by linear_combination hY - hM
  have hunit : IsUnit (PowerSeries.X * (Y + M) + Q) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [Q, constantCoeff_X_pow_pos hn]
  refine sub_eq_zero.mp ?_
  calc Y - M = (Y - M) * ((PowerSeries.X * (Y + M) + Q) *
        Ring.inverse (PowerSeries.X * (Y + M) + Q)) := by
        rw [Ring.mul_inverse_cancel _ hunit, mul_one]
    _ = 0 := by rw [← mul_assoc, hprod, zero_mul]

/-- Uniqueness characterization of `metallicQSeries n` in `ℤ⟦X⟧` (`1 ≤ n`). -/
theorem eq_metallicQSeries_iff {n : ℕ} (hn : 1 ≤ n) (Y : ℤ⟦X⟧) :
    Y = metallicQSeries n ↔
      PowerSeries.X * Y ^ 2 + ((1 + PowerSeries.X ^ n) * (1 - PowerSeries.X) -
        PowerSeries.X * (QAnalogue.polyQInt ℤ n : ℤ⟦X⟧)) * Y = 1 := by
  have hmap : (metallicQSeries n).map (Int.castRingHom ℤ) = metallicQSeries n := by ext k; simp
  simpa only [hmap] using eq_map_metallicQSeries_iff (R := ℤ) hn Y

/-- Explicit formal square-root expression for `2 * X * (metallicQSeries n).map (Int.castRingHom R)`
over any commutative ring `R` in which `2` is invertible (`1 ≤ n`). -/
theorem two_mul_X_mul_metallicQSeries_map_eq_add_posSqrt {R : Type*} [CommRing R]
    [Invertible (2 : R)] {n : ℕ} (hn : 1 ≤ n) :
    2 * PowerSeries.X * (metallicQSeries n).map (Int.castRingHom R) =
      (PowerSeries.X * (QAnalogue.polyQInt R n : R⟦X⟧) +
          (PowerSeries.X ^ n + 1) * (PowerSeries.X - 1)) +
        PowerSeries.posSqrt ((PowerSeries.X * (QAnalogue.polyQInt R n : R⟦X⟧) +
          (PowerSeries.X ^ n + 1) * (PowerSeries.X - 1)) ^ 2 + 4 * PowerSeries.X) := by
  let M : R⟦X⟧ := (metallicQSeries n).map (Int.castRingHom R)
  let B : R⟦X⟧ :=
    PowerSeries.X * (QAnalogue.polyQInt R n : R⟦X⟧) + (PowerSeries.X ^ n + 1) * (PowerSeries.X - 1)
  have hM : PowerSeries.X * M ^ 2 - B * M = 1 := by
    have h := (eq_map_metallicQSeries_iff (R := R) hn M).mp rfl
    dsimp [M, B] at h ⊢; linear_combination h
  have hsq : (2 * PowerSeries.X * M - B) ^ 2 = B ^ 2 + 4 * PowerSeries.X := by
    linear_combination 4 * PowerSeries.X * hM
  have hsub := PowerSeries.sub_eq_posSqrt_of_constantCoeff_eq_neg_one (by simp)
    (by simp [B, constantCoeff_X_pow_pos hn]) hsq
  linear_combination hsub

/-- Below degree `2 * n` (`1 ≤ n`), the coefficients of `metallicQSeries n` equal `1` below degree
`n` and `0` in `[n, 2 * n)`. -/
theorem coeff_metallicQSeries_of_lt_two_mul {n : ℕ} (hn : 1 ≤ n) {i : ℕ} (hi : i < 2 * n) :
    PowerSeries.coeff i (metallicQSeries n) = if i < n then 1 else 0 := by
  obtain ⟨_, hhi⟩ := metallicNumber_bounds hn
  rw [metallicQSeries_def,
    coeff_qRealSeries_eq_of_lt hn (natCast_lt_metallicNumber n).le hhi (by omega),
    coeff_polyQInt_powerSeries]

/-- Initial block of ones: `coeff i (metallicQSeries n) = 1` for `i < n`. -/
theorem coeff_metallicQSeries_of_lt {n i : ℕ} (hi : i < n) :
    PowerSeries.coeff i (metallicQSeries n) = 1 := by
  rw [coeff_metallicQSeries_of_lt_two_mul (by omega) (by omega), ite_eq_left hi]

/-- Length-`n` gap: `coeff i (metallicQSeries n) = 0` for `n ≤ i < 2 * n`. -/
theorem coeff_metallicQSeries_eq_zero {n i : ℕ} (hni : n ≤ i) (hi : i < 2 * n) :
    PowerSeries.coeff i (metallicQSeries n) = 0 := by
  rw [coeff_metallicQSeries_of_lt_two_mul (by omega) hi, ite_eq_right (by omega)]

/-- Post-gap leading coefficient: `coeff (2 * n) (metallicQSeries n) = 1` for `1 ≤ n`. -/
theorem coeff_metallicQSeries_two_mul {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff (2 * n) (metallicQSeries n) = 1 := by
  obtain ⟨hlo, hhi⟩ := metallicNumber_bounds hn
  rw [metallicQSeries_def, two_mul]; exact coeff_qRealSeries_add_eq_one hn hlo.le hhi

/-- Exact gap decomposition of `metallicQSeries n` (`1 ≤ n`):
$[y_n]_X = [n]_X + X^{2n} + X^{2n + 1} [y_n]_X^{(2n + 1)}$. -/
theorem metallicQSeries_eq_polyQInt_add_pow_add {n : ℕ} (hn : 1 ≤ n) :
    metallicQSeries n = (QAnalogue.polyQInt ℤ n : ℤ⟦X⟧) + PowerSeries.X ^ (2 * n) +
      PowerSeries.X ^ (2 * n + 1) * seriesShift (metallicQSeries n) (2 * n + 1) := by
  ext i
  rw [map_add, map_add, coeff_polyQInt_powerSeries, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X_pow_mul']
  by_cases hi2n : i < 2 * n
  · rw [coeff_metallicQSeries_of_lt_two_mul hn hi2n, ite_eq_right (by omega : i ≠ 2 * n),
      ite_eq_right (by omega : ¬ 2 * n + 1 ≤ i), add_zero, add_zero]
  · by_cases hieq : i = 2 * n
    · subst hieq
      rw [coeff_metallicQSeries_two_mul hn, ite_eq_right (by omega : ¬ 2 * n < n),
        ite_eq_left rfl, ite_eq_right (by omega : ¬ 2 * n + 1 ≤ 2 * n), zero_add, add_zero]
    · rw [ite_eq_right (by omega : ¬ i < n), ite_eq_right hieq, zero_add, zero_add,
        ite_eq_left (by omega : 2 * n + 1 ≤ i), coeff_seriesShift,
        Nat.sub_add_cancel (by omega : 2 * n + 1 ≤ i)]

/-- Shifted numerator relation below degree `n`:
`X ^ ℓ * seriesShift (metallicQSeries n) ℓ = metallicQSeries n - [ℓ]_X` for `ℓ ≤ n`. -/
theorem pow_mul_seriesShift_metallicQSeries_of_le {n ℓ : ℕ} (hℓ : ℓ ≤ n) :
    PowerSeries.X ^ ℓ * seriesShift (metallicQSeries n) ℓ =
      metallicQSeries n - (QAnalogue.polyQInt ℤ ℓ : ℤ⟦X⟧) := by
  ext i; rw [PowerSeries.coeff_X_pow_mul', map_sub, coeff_polyQInt_powerSeries]
  by_cases hi : i < ℓ
  · rw [ite_eq_right (by omega : ¬ ℓ ≤ i), ite_eq_left hi,
      coeff_metallicQSeries_of_lt (by omega : i < n), sub_self]
  · rw [ite_eq_left (by omega : ℓ ≤ i), ite_eq_right hi, sub_zero, coeff_seriesShift,
      Nat.sub_add_cancel (by omega : ℓ ≤ i)]

/-- Shifted numerator relation across the gap `n ≤ ℓ ≤ 2 * n` (`1 ≤ n`):
`X ^ ℓ * seriesShift (metallicQSeries n) ℓ = metallicQSeries n - [n]_X`. -/
theorem pow_mul_seriesShift_metallicQSeries_of_le_two_mul {n ℓ : ℕ} (hn : 1 ≤ n)
    (hnℓ : n ≤ ℓ) (hℓ : ℓ ≤ 2 * n) :
    PowerSeries.X ^ ℓ * seriesShift (metallicQSeries n) ℓ =
      metallicQSeries n - (QAnalogue.polyQInt ℤ n : ℤ⟦X⟧) := by
  ext i; rw [PowerSeries.coeff_X_pow_mul', map_sub, coeff_polyQInt_powerSeries]
  by_cases hi : i < ℓ
  · rw [ite_eq_right (by omega : ¬ ℓ ≤ i),
      coeff_metallicQSeries_of_lt_two_mul hn (by omega : i < 2 * n), sub_self]
  · rw [ite_eq_left (by omega : ℓ ≤ i), ite_eq_right (by omega : ¬ i < n), sub_zero,
      coeff_seriesShift, Nat.sub_add_cancel (by omega : ℓ ≤ i)]

/-! ### Golden, Silver, Bronze, and Platinum Specializations -/

private lemma coe_polyQInt_two {R : Type*} [Semiring R] :
    (QAnalogue.polyQInt R 2 : R⟦X⟧) = 1 + PowerSeries.X := by
  rw [QAnalogue.polyQInt_succ, QAnalogue.polyQInt_one, pow_one, Polynomial.coe_add,
    Polynomial.coe_one, Polynomial.coe_X]
private lemma coe_polyQInt_three {R : Type*} [Semiring R] :
    (QAnalogue.polyQInt R 3 : R⟦X⟧) = 1 + PowerSeries.X + PowerSeries.X ^ 2 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, QAnalogue.polyQInt_succ, Polynomial.coe_add,
    Polynomial.coe_pow, Polynomial.coe_X, coe_polyQInt_two]
private lemma coe_polyQInt_four {R : Type*} [Semiring R] :
    (QAnalogue.polyQInt R 4 : R⟦X⟧) =
      1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, QAnalogue.polyQInt_succ, Polynomial.coe_add,
    Polynomial.coe_pow, Polynomial.coe_X, coe_polyQInt_three]
private lemma eq_of_X_pow_mul_quad {ℓ : ℕ} {F G P Q R_rhs : ℤ⟦X⟧}
    (hF : PowerSeries.X ^ ℓ * F = G - P)
    (hId : PowerSeries.X * (G - P) ^ 2 + Q * (G - P) = PowerSeries.X ^ ℓ * R_rhs) :
    PowerSeries.X ^ (ℓ + 1) * F ^ 2 + Q * F = R_rhs := by
  apply eq_of_X_pow_mul_eq (k := ℓ)
  calc PowerSeries.X ^ ℓ * (PowerSeries.X ^ (ℓ + 1) * F ^ 2 + Q * F)
      = PowerSeries.X * (PowerSeries.X ^ ℓ * F) ^ 2 + Q * (PowerSeries.X ^ ℓ * F) := by ring
    _ = PowerSeries.X * (G - P) ^ 2 + Q * (G - P) := by rw [hF]
    _ = PowerSeries.X ^ ℓ * R_rhs := hId
private lemma two_mul_X_mul_metallic_map_eq_of_factor {R : Type*} [CommRing R] [Invertible (2 : R)]
    {n : ℕ} (hn : 1 ≤ n) {B D : R⟦X⟧}
    (hB : PowerSeries.X * (QAnalogue.polyQInt R n : R⟦X⟧) +
      (PowerSeries.X ^ n + 1) * (PowerSeries.X - 1) = B)
    (hD : B ^ 2 + 4 * PowerSeries.X = D) :
    2 * PowerSeries.X * (metallicQSeries n).map (Int.castRingHom R) =
      B + PowerSeries.posSqrt D := by
  rw [two_mul_X_mul_metallicQSeries_map_eq_add_posSqrt (R := R) hn, hB, hD]

/-- Strict upper Hirzebruch--Jung digit sequence `⟦2, 3, 3, 3, ...⟧` of `metallicNumber 1`. -/
theorem hjUpperSeq_golden (k : ℕ) :
    hjUpperSeq (metallicNumber 1) k = if k = 0 then 2 else 3 := by
  set φ : ℝ := metallicNumber 1
  have hfl : ⌊φ⌋ = 1 := floor_metallicNumber le_rfl
  have hnext : hjUpperNext φ = φ + ((1 : ℤ) : ℝ) := by
    have hmul : (2 - φ) * (φ + 1) = 1 := by linear_combination -(metallicNumber_sq 1)
    rw [hjUpperNext_def, hfl]; norm_num; exact (eq_inv_of_mul_eq_one_right hmul).symm
  cases k with
  | zero => simp [hjUpperSeq_zero, hfl]
  | succ m =>
    have hiter : ∀ j : ℕ, hjUpperIter φ (j + 1) = φ + ((1 : ℤ) : ℝ) := fun j ↦ by
      induction j with
      | zero => simpa using hnext
      | succ j ih => rw [hjUpperIter_succ_right, ih, hjUpperNext_add_int, hnext]
    rw [ite_eq_right (Nat.succ_ne_zero m), hjUpperSeq_def, hiter m, hjUpperDigit_add_int,
      hjUpperDigit_def, hfl]; omega

/-- Hirzebruch--Jung continued-fraction quotient expansion of `goldenQSeries`. -/
theorem goldenQSeries_eq_hj_inv_cfLimit :
    goldenQSeries = 1 + PowerSeries.X - PowerSeries.X * Ring.inverse
      (PowerSeries.cfLimit (fun _ ↦ (1 + PowerSeries.X + PowerSeries.X ^ 2 : ℤ⟦X⟧))
        (fun _ ↦ -(PowerSeries.X : ℤ⟦X⟧) ^ 2)) := by
  have ha : (fun j : ℕ ↦
        (QAnalogue.polyQInt ℤ (hjUpperSeq (metallicNumber 1) (j + 1)).toNat : ℤ⟦X⟧)) =
      fun _ : ℕ ↦ (1 + PowerSeries.X + PowerSeries.X ^ 2 : ℤ⟦X⟧) := funext fun j ↦ by
    rw [hjUpperSeq_golden (j + 1), ite_eq_right (Nat.succ_ne_zero j)]; exact coe_polyQInt_three
  have hb : (fun j : ℕ ↦
        -(PowerSeries.X : ℤ⟦X⟧) ^ ((hjUpperSeq (metallicNumber 1) (j + 1)).toNat - 1)) =
      fun _ : ℕ ↦ -(PowerSeries.X : ℤ⟦X⟧) ^ 2 := funext fun j ↦ by
    rw [hjUpperSeq_golden (j + 1), ite_eq_right (Nat.succ_ne_zero j)]; rfl
  rw [goldenQSeries_def, metallicQSeries_def, qRealSeries_def, floor_metallicNumber le_rfl,
    qRealDenom_def, ha, hb]
  change (QAnalogue.polyQInt ℤ 2 : ℤ⟦X⟧) - PowerSeries.X ^ 1 * _ = _; rw [coe_polyQInt_two, pow_one]

/-- Two-step regular continued-fraction equation for `goldenQSeries`. -/
theorem goldenQSeries_regCF_step :
    goldenQSeries = 1 + PowerSeries.X ^ 2 *
      Ring.inverse (PowerSeries.X + Ring.inverse goldenQSeries) := by
  simpa [goldenQSeries_def] using metallicQSeries_regCF_step (n := 1) le_rfl

/-- Initial Hirzebruch--Jung digit `hjUpperSeq (metallicNumber 2) 0 = 3` of the silver ratio. -/
theorem hjUpperSeq_silver_zero : hjUpperSeq (metallicNumber 2) 0 = 3 := by
  rw [hjUpperSeq_zero, floor_metallicNumber (by omega : 1 ≤ 2)]; omega

/-- `2`-periodic Hirzebruch--Jung tail `2, 4, 2, 4, ...` of the silver ratio `metallicNumber 2`. -/
theorem hjUpperSeq_silver_succ (k : ℕ) :
    hjUpperSeq (metallicNumber 2) (k + 1) = if k % 2 = 0 then 2 else 4 := by
  set σ : ℝ := metallicNumber 2; set z₁ : ℝ := (σ + 1) / 2
  have hflσ : ⌊σ⌋ = 2 := floor_metallicNumber (by omega : 1 ≤ 2)
  have hσ_lo : (2 : ℝ) < σ := by simpa using natCast_lt_metallicNumber 2
  have hσ_hi : σ < 3 := by
    have h := metallicNumber_lt_add_one (n := 2) (by omega); norm_num at h; exact h
  have hmul : (3 - σ) * z₁ = 1 := by
    dsimp [z₁]; linear_combination -(1 / 2 : ℝ) * metallicNumber_sq 2
  have hnext0 : hjUpperNext σ = z₁ := by
    rw [hjUpperNext_def, hflσ]; norm_num; exact (eq_inv_of_mul_eq_one_right hmul).symm
  have hflz₁ : ⌊z₁⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by dsimp [z₁]; norm_num; linarith, by dsimp [z₁]; norm_num; linarith⟩
  have hnext1 : hjUpperNext z₁ = σ + ((1 : ℤ) : ℝ) := by
    have hmul2 : (2 - z₁) * (σ + 1) = 1 := by
      dsimp [z₁]; linear_combination -(1 / 2 : ℝ) * metallicNumber_sq 2
    rw [hjUpperNext_def, hflz₁]; norm_num; exact (eq_inv_of_mul_eq_one_right hmul2).symm
  have hiter : ∀ j : ℕ, hjUpperIter σ (j + 1) =
      if j % 2 = 0 then z₁ else σ + ((1 : ℤ) : ℝ) := fun j ↦ by
    induction j with
    | zero => simpa using hnext0
    | succ j ih =>
      rw [hjUpperIter_succ_right, ih]
      by_cases hj : j % 2 = 0
      · rw [ite_eq_left hj, hnext1, ite_eq_right (by omega : (j + 1) % 2 ≠ 0)]
      · rw [ite_eq_right hj, hjUpperNext_add_int, hnext0, ite_eq_left (by omega : (j + 1) % 2 = 0)]
  rw [hjUpperSeq_def, hiter k]; by_cases hk : k % 2 = 0 <;> simp [hk, hjUpperDigit_def, hflz₁, hflσ]

/-- `2`-periodic Hirzebruch--Jung continued-fraction quotient expansion of `silverQSeries`. -/
theorem silverQSeries_eq_hj_inv_cfLimit :
    silverQSeries = (QAnalogue.polyQInt ℤ 3 : ℤ⟦X⟧) - PowerSeries.X ^ 2 * Ring.inverse
      (PowerSeries.cfLimit
        (fun k ↦ if k % 2 = 0 then (1 + PowerSeries.X : ℤ⟦X⟧)
          else 1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3)
        (fun k ↦ if k % 2 = 0 then -(PowerSeries.X : ℤ⟦X⟧) else -PowerSeries.X ^ 3)) := by
  have ha : (fun k : ℕ ↦
        (QAnalogue.polyQInt ℤ (hjUpperSeq (metallicNumber 2) (k + 1)).toNat : ℤ⟦X⟧)) =
      fun k : ℕ ↦ if k % 2 = 0 then (1 + PowerSeries.X : ℤ⟦X⟧)
        else 1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := funext fun k ↦ by
    rw [hjUpperSeq_silver_succ k]
    by_cases hk : k % 2 = 0 <;> simp [hk, coe_polyQInt_two, coe_polyQInt_four]
  have hb : (fun k : ℕ ↦
        -(PowerSeries.X : ℤ⟦X⟧) ^ ((hjUpperSeq (metallicNumber 2) (k + 1)).toNat - 1)) =
      fun k : ℕ ↦ if k % 2 = 0 then -(PowerSeries.X : ℤ⟦X⟧) else -PowerSeries.X ^ 3 :=
    funext fun k ↦ by rw [hjUpperSeq_silver_succ k]; by_cases hk : k % 2 = 0 <;> simp [hk]
  rw [silverQSeries_def, metallicQSeries_def, qRealSeries_def,
    floor_metallicNumber (by omega : 1 ≤ 2), qRealDenom_def, ha, hb]; rfl

/-- Two-step regular continued-fraction equation for `silverQSeries`. -/
theorem silverQSeries_regCF_step :
    silverQSeries = 1 + PowerSeries.X + PowerSeries.X ^ 4 *
      Ring.inverse (PowerSeries.X + PowerSeries.X ^ 2 + Ring.inverse silverQSeries) := by
  simpa [silverQSeries_def, coe_polyQInt_two, mul_add, pow_two] using
    metallicQSeries_regCF_step (n := 2) (by omega)

/-- Identification `metallicNumber 2 = √2 + 1`. -/
theorem metallicNumber_two : metallicNumber 2 = Real.sqrt 2 + 1 := by
  have h8 : Real.sqrt ((2 : ℝ) ^ 2 + 4) = 2 * Real.sqrt 2 := by
    rw [show (2 : ℝ) ^ 2 + 4 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [metallicNumber_def, Nat.cast_ofNat, h8]; ring

/-- Identification `qRealSeries (Real.sqrt 2) = silverShift 1` (`[\sqrt{2}]_q = S^{(1)}(q)`). -/
theorem qRealSeries_sqrt_two_eq_silverShift_one : qRealSeries (Real.sqrt 2) = silverShift 1 := by
  have hS : silverQSeries = PowerSeries.X * qRealSeries (Real.sqrt 2) + 1 := by
    rw [silverQSeries_def, metallicQSeries_def, metallicNumber_two,
      qRealSeries_add_one (Real.sqrt_nonneg 2)]
  ext i; have hc := congrArg (PowerSeries.coeff (i + 1)) hS
  rwa [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
    ite_eq_right (Nat.succ_ne_zero i), add_zero, ← coeff_silverShift 1 i, eq_comm] at hc

/-- Identification `metallicNumber 4 = √5 + 2`. -/
theorem metallicNumber_four : metallicNumber 4 = Real.sqrt 5 + 2 := by
  have h20 : Real.sqrt ((4 : ℝ) ^ 2 + 4) = 2 * Real.sqrt 5 := by
    rw [show (4 : ℝ) ^ 2 + 4 = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [metallicNumber_def, Nat.cast_ofNat, h20]; ring

/-- Identification `qRealSeries (Real.sqrt 5) = platinumShift 2` (`[\sqrt{5}]_q = P^{(2)}(q)`). -/
theorem qRealSeries_sqrt_five_eq_platinumShift_two :
    qRealSeries (Real.sqrt 5) = platinumShift 2 := by
  have hP : platinumQSeries =
      PowerSeries.X ^ 2 * qRealSeries (Real.sqrt 5) + (1 + PowerSeries.X) := by
    rw [platinumQSeries_def, metallicQSeries_def, metallicNumber_four,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, qRealSeries_add_nat (Real.sqrt_nonneg 5) 2,
      coe_polyQInt_two]
  ext i; have hc := congrArg (PowerSeries.coeff (i + 2)) hP
  rwa [map_add, map_add, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_one,
    ite_eq_right (by omega : i + 2 ≠ 0), PowerSeries.coeff_X, ite_eq_right (by omega : i + 2 ≠ 1),
    add_zero, add_zero, ← coeff_platinumShift 2 i, eq_comm] at hc

/-- First shifted golden numerator identity `X * goldenShift 1 = goldenQSeries - 1`. -/
theorem X_mul_goldenShift_one : PowerSeries.X * goldenShift 1 = goldenQSeries - 1 := by
  simpa [goldenShift_def, goldenQSeries_def] using
    pow_mul_seriesShift_metallicQSeries_of_le (n := 1) (ℓ := 1) le_rfl

/-- Second shifted golden numerator identity `X ^ 2 * goldenShift 2 = goldenQSeries - 1`. -/
theorem X_sq_mul_goldenShift_two : PowerSeries.X ^ 2 * goldenShift 2 = goldenQSeries - 1 := by
  simpa [goldenShift_def, goldenQSeries_def] using
    pow_mul_seriesShift_metallicQSeries_of_le_two_mul (n := 1) (ℓ := 2) le_rfl (by omega) le_rfl

/-- Third shifted golden numerator identity `X ^ 3 * goldenShift 3 = goldenQSeries - 1 - X ^ 2`. -/
theorem X_cube_mul_goldenShift_three :
    PowerSeries.X ^ 3 * goldenShift 3 = goldenQSeries - 1 - PowerSeries.X ^ 2 := by
  have h := metallicQSeries_eq_polyQInt_add_pow_add (n := 1) le_rfl
  rw [← goldenQSeries_def, QAnalogue.polyQInt_one, Polynomial.coe_one,
    show 2 * 1 + 1 = 3 from rfl, ← goldenShift_def] at h; linear_combination -h

/-- First shifted silver numerator identity `X * silverShift 1 = silverQSeries - 1`. -/
theorem X_mul_silverShift_one : PowerSeries.X * silverShift 1 = silverQSeries - 1 := by
  simpa [silverShift_def, silverQSeries_def] using
    pow_mul_seriesShift_metallicQSeries_of_le (n := 2) (ℓ := 1) (by omega)

/-- Second shifted silver numerator identity `X ^ 2 * silverShift 2 = silverQSeries - 1 - X`. -/
theorem X_sq_mul_silverShift_two :
    PowerSeries.X ^ 2 * silverShift 2 = silverQSeries - 1 - PowerSeries.X := by
  have h := pow_mul_seriesShift_metallicQSeries_of_le (n := 2) (ℓ := 2) le_rfl
  rw [← silverQSeries_def, ← silverShift_def, coe_polyQInt_two] at h; linear_combination h

/-- Third shifted silver numerator identity `X ^ 3 * silverShift 3 = silverQSeries - 1 - X`. -/
theorem X_cube_mul_silverShift_three :
    PowerSeries.X ^ 3 * silverShift 3 = silverQSeries - 1 - PowerSeries.X := by
  have h := pow_mul_seriesShift_metallicQSeries_of_le_two_mul (n := 2) (ℓ := 3)
    (by omega) (by omega) (by omega)
  rw [← silverQSeries_def, ← silverShift_def, coe_polyQInt_two] at h; linear_combination h

/-- Fourth shifted silver numerator identity `X ^ 4 * silverShift 4 = silverQSeries - 1 - X`. -/
theorem X_pow_four_mul_silverShift_four :
    PowerSeries.X ^ 4 * silverShift 4 = silverQSeries - 1 - PowerSeries.X := by
  have h := pow_mul_seriesShift_metallicQSeries_of_le_two_mul (n := 2) (ℓ := 4)
    (by omega) (by omega) le_rfl
  rw [← silverQSeries_def, ← silverShift_def, coe_polyQInt_two] at h; linear_combination h

/-- First shifted bronze numerator identity `X * bronzeShift 1 = bronzeQSeries - 1`. -/
theorem X_mul_bronzeShift_one : PowerSeries.X * bronzeShift 1 = bronzeQSeries - 1 := by
  simpa [bronzeShift_def, bronzeQSeries_def] using
    pow_mul_seriesShift_metallicQSeries_of_le (n := 3) (ℓ := 1) (by omega)

/-- Second shifted bronze numerator identity `X ^ 2 * bronzeShift 2 = bronzeQSeries - 1 - X`. -/
theorem X_sq_mul_bronzeShift_two :
    PowerSeries.X ^ 2 * bronzeShift 2 = bronzeQSeries - 1 - PowerSeries.X := by
  have h := pow_mul_seriesShift_metallicQSeries_of_le (n := 3) (ℓ := 2) (by omega)
  rw [← bronzeQSeries_def, ← bronzeShift_def, coe_polyQInt_two] at h; linear_combination h

/-- Quadratic functional equation `X * G^2 + (1 - X - X^2) * G = 1` for `goldenQSeries`. -/
theorem goldenQSeries_quadratic :
    PowerSeries.X * goldenQSeries ^ 2 +
      (1 - PowerSeries.X - PowerSeries.X ^ 2) * goldenQSeries = 1 := by
  have h := metallicQSeries_quadratic (n := 1) le_rfl
  rw [← goldenQSeries_def, QAnalogue.polyQInt_one, Polynomial.coe_one] at h; linear_combination h

/-- Quadratic functional equation for `goldenShift 1`. -/
theorem goldenShift_one_quadratic :
    PowerSeries.X ^ 2 * goldenShift 1 ^ 2 +
      (1 + PowerSeries.X - PowerSeries.X ^ 2) * goldenShift 1 = PowerSeries.X :=
  eq_of_X_pow_mul_quad (by simpa using X_mul_goldenShift_one)
    (by linear_combination goldenQSeries_quadratic)

/-- Quadratic functional equation for `goldenShift 2`. -/
theorem goldenShift_two_quadratic :
    PowerSeries.X ^ 3 * goldenShift 2 ^ 2 +
      (1 + PowerSeries.X - PowerSeries.X ^ 2) * goldenShift 2 = 1 :=
  eq_of_X_pow_mul_quad X_sq_mul_goldenShift_two (by linear_combination goldenQSeries_quadratic)

/-- Quadratic functional equation for `goldenShift 3`. -/
theorem goldenShift_three_quadratic :
    PowerSeries.X ^ 4 * goldenShift 3 ^ 2 +
      (1 + PowerSeries.X - PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) * goldenShift 3 =
      -1 + PowerSeries.X - PowerSeries.X ^ 2 :=
  eq_of_X_pow_mul_quad (G := goldenQSeries) (P := 1 + PowerSeries.X ^ 2)
    (by linear_combination X_cube_mul_goldenShift_three)
    (by linear_combination goldenQSeries_quadratic)

/-- Quadratic functional equation `X * S^2 + (1 - 2*X - X^3) * S = 1` for `silverQSeries`. -/
theorem silverQSeries_quadratic :
    PowerSeries.X * silverQSeries ^ 2 +
      (1 - 2 * PowerSeries.X - PowerSeries.X ^ 3) * silverQSeries = 1 := by
  have h := metallicQSeries_quadratic (n := 2) (by omega)
  rw [← silverQSeries_def, coe_polyQInt_two] at h; linear_combination h

/-- Quadratic functional equation for `silverShift 1`. -/
theorem silverShift_one_quadratic :
    PowerSeries.X ^ 2 * silverShift 1 ^ 2 + (1 - PowerSeries.X ^ 3) * silverShift 1 =
      1 + PowerSeries.X ^ 2 :=
  eq_of_X_pow_mul_quad (by simpa using X_mul_silverShift_one)
    (by linear_combination silverQSeries_quadratic)

/-- Quadratic functional equation for `silverShift 2`. -/
theorem silverShift_two_quadratic :
    PowerSeries.X ^ 3 * silverShift 2 ^ 2 +
      (1 + 2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * silverShift 2 = PowerSeries.X ^ 2 :=
  eq_of_X_pow_mul_quad (G := silverQSeries) (P := 1 + PowerSeries.X)
    (by linear_combination X_sq_mul_silverShift_two) (by linear_combination silverQSeries_quadratic)

/-- Quadratic functional equation for `silverShift 3`. -/
theorem silverShift_three_quadratic :
    PowerSeries.X ^ 4 * silverShift 3 ^ 2 +
      (1 + 2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * silverShift 3 = PowerSeries.X :=
  eq_of_X_pow_mul_quad (G := silverQSeries) (P := 1 + PowerSeries.X)
    (by linear_combination X_cube_mul_silverShift_three)
    (by linear_combination silverQSeries_quadratic)

/-- Quadratic functional equation for `silverShift 4`. -/
theorem silverShift_four_quadratic :
    PowerSeries.X ^ 5 * silverShift 4 ^ 2 +
      (1 + 2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * silverShift 4 = 1 :=
  eq_of_X_pow_mul_quad (G := silverQSeries) (P := 1 + PowerSeries.X)
    (by linear_combination X_pow_four_mul_silverShift_four)
    (by linear_combination silverQSeries_quadratic)

/-- Quadratic functional equation `X * B^2 + (1 - 2*X - X^2 - X^4) * B = 1` for `bronzeQSeries`. -/
theorem bronzeQSeries_quadratic :
    PowerSeries.X * bronzeQSeries ^ 2 +
      (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 4) * bronzeQSeries = 1 := by
  have h := metallicQSeries_quadratic (n := 3) (by omega)
  rw [← bronzeQSeries_def, coe_polyQInt_three] at h; linear_combination h

/-- Quadratic functional equation for `bronzeShift 1`. -/
theorem bronzeShift_one_quadratic :
    PowerSeries.X ^ 2 * bronzeShift 1 ^ 2 +
      (1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 4) * bronzeShift 1 =
      1 + PowerSeries.X + PowerSeries.X ^ 3 :=
  eq_of_X_pow_mul_quad (by simpa using X_mul_bronzeShift_one)
    (by linear_combination bronzeQSeries_quadratic)

/-- Quadratic functional equation `X * P^2 + (1 - 2*X - X^2 - X^3 - X^5) * P = 1` for
`platinumQSeries`. -/
theorem platinumQSeries_quadratic :
    PowerSeries.X * platinumQSeries ^ 2 +
      (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 - PowerSeries.X ^ 5) *
        platinumQSeries = 1 := by
  have h := metallicQSeries_quadratic (n := 4) (by omega)
  rw [← platinumQSeries_def, coe_polyQInt_four] at h; linear_combination h

/-- Factored square-root formula for `goldenQSeries.map (Int.castRingHom R)` when `2` is a unit. -/
theorem two_mul_X_mul_goldenQSeries_map_eq {R : Type*} [CommRing R] [Invertible (2 : R)] :
    2 * PowerSeries.X * goldenQSeries.map (Int.castRingHom R) =
      PowerSeries.X ^ 2 + PowerSeries.X - 1 + PowerSeries.posSqrt
        ((1 - PowerSeries.X + PowerSeries.X ^ 2) *
          (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)) := by
  rw [goldenQSeries_def]
  exact two_mul_X_mul_metallic_map_eq_of_factor le_rfl
    (by rw [QAnalogue.polyQInt_one, Polynomial.coe_one]; ring) (by ring)

/-- Factored square-root formula for `silverQSeries.map (Int.castRingHom R)` when `2` is a unit. -/
theorem two_mul_X_mul_silverQSeries_map_eq {R : Type*} [CommRing R] [Invertible (2 : R)] :
    2 * PowerSeries.X * silverQSeries.map (Int.castRingHom R) =
      PowerSeries.X ^ 3 + 2 * PowerSeries.X - 1 + PowerSeries.posSqrt
        ((1 - PowerSeries.X + PowerSeries.X ^ 2) *
          (1 + PowerSeries.X + 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4)) := by
  rw [silverQSeries_def]
  exact two_mul_X_mul_metallic_map_eq_of_factor (by omega)
    (by rw [coe_polyQInt_two]; ring) (by ring)

/-- Factored square-root formula for `bronzeQSeries.map (Int.castRingHom R)` when `2` is a unit. -/
theorem two_mul_X_mul_bronzeQSeries_map_eq {R : Type*} [CommRing R] [Invertible (2 : R)] :
    2 * PowerSeries.X * bronzeQSeries.map (Int.castRingHom R) =
      PowerSeries.X ^ 4 + PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1 + PowerSeries.posSqrt
        ((1 - PowerSeries.X + PowerSeries.X ^ 2) *
          (1 + PowerSeries.X + 2 * PowerSeries.X ^ 2 + 5 * PowerSeries.X ^ 3 +
            2 * PowerSeries.X ^ 4 + PowerSeries.X ^ 5 + PowerSeries.X ^ 6)) := by
  rw [bronzeQSeries_def]
  exact two_mul_X_mul_metallic_map_eq_of_factor (by omega)
    (by rw [coe_polyQInt_three]; ring) (by ring)

/-- Factored square-root formula for `platinumQSeries.map (Int.castRingHom R)` when `2` is a unit.
-/
theorem two_mul_X_mul_platinumQSeries_map_eq {R : Type*} [CommRing R] [Invertible (2 : R)] :
    2 * PowerSeries.X * platinumQSeries.map (Int.castRingHom R) =
      PowerSeries.X ^ 5 + PowerSeries.X ^ 3 + PowerSeries.X ^ 2 + 2 * PowerSeries.X - 1 +
        PowerSeries.posSqrt ((1 - PowerSeries.X + PowerSeries.X ^ 2) *
          (1 + PowerSeries.X + 2 * PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3 +
            6 * PowerSeries.X ^ 4 + 3 * PowerSeries.X ^ 5 + 2 * PowerSeries.X ^ 6 +
            PowerSeries.X ^ 7 + PowerSeries.X ^ 8)) := by
  rw [platinumQSeries_def]
  exact two_mul_X_mul_metallic_map_eq_of_factor (by omega)
    (by rw [coe_polyQInt_four]; ring) (by ring)

/-- Catalan substitution formula for `goldenQSeries.map (Int.castRingHom R)` over any commutative
ring `R`: $G(X) = 1 + X - X (1 + X + X^2)^{-1} C(X^2 (1 + X + X^2)^{-2})$. -/
theorem goldenQSeries_map_eq_catalanSeries_subst (R : Type*) [CommRing R] :
    goldenQSeries.map (Int.castRingHom R) = 1 + PowerSeries.X -
      PowerSeries.X * Ring.inverse (1 + PowerSeries.X + PowerSeries.X ^ 2) *
        (PowerSeries.catalanSeries.map (Nat.castRingHom R)).subst
          ((PowerSeries.X * Ring.inverse (1 + PowerSeries.X + PowerSeries.X ^ 2)) ^ 2) := by
  set W : R⟦X⟧ := 1 + PowerSeries.X + PowerSeries.X ^ 2
  set Winv : R⟦X⟧ := Ring.inverse W
  set u : R⟦X⟧ := PowerSeries.X * Winv
  set CR : R⟦X⟧ := PowerSeries.catalanSeries.map (Nat.castRingHom R)
  set S : R⟦X⟧ := CR.subst (u ^ 2)
  set A : R⟦X⟧ := 1 + PowerSeries.X - u * S
  have hW : IsUnit W := by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [W]
  have hWW : W * Winv = 1 := Ring.mul_inverse_cancel W hW
  have hu2 : PowerSeries.HasSubst (u ^ 2) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero'; simp [u]
  have hCeq : CR ^ 2 * PowerSeries.X + 1 = CR := by
    simpa [CR] using
      congrArg (PowerSeries.map (Nat.castRingHom R)) PowerSeries.catalanSeries_sq_mul_X_add_one
  have hSeq : S ^ 2 * u ^ 2 + 1 = S := by
    simpa only [S, map_add, map_mul, map_pow, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hu2] using congrArg (PowerSeries.substAlgHom hu2) hCeq
  have huS : u * S = 1 + PowerSeries.X - A := by dsimp [A]; ring
  have hS_quad : (1 + PowerSeries.X - A) ^ 2 + 1 = S := by rw [← huS]; linear_combination hSeq
  have hmulW : PowerSeries.X * ((1 + PowerSeries.X - A) ^ 2 + 1) = W * (1 + PowerSeries.X - A) := by
    calc PowerSeries.X * ((1 + PowerSeries.X - A) ^ 2 + 1)
        = (W * Winv) * (PowerSeries.X * S) := by rw [hWW, one_mul, ← hS_quad]
      _ = W * (u * S) := by dsimp [u]; ring
      _ = W * (1 + PowerSeries.X - A) := by rw [huS]
  symm; rw [goldenQSeries_def]
  refine (eq_map_metallicQSeries_iff (R := R) (n := 1) le_rfl A).mpr ?_
  rw [QAnalogue.polyQInt_one, Polynomial.coe_one, pow_one]; dsimp [W] at hmulW
  linear_combination hmulW

/-- Catalan substitution formula for `goldenQSeries` in `ℤ⟦X⟧`. -/
theorem goldenQSeries_eq_catalanSeries_subst :
    goldenQSeries = 1 + PowerSeries.X -
      PowerSeries.X * Ring.inverse (1 + PowerSeries.X + PowerSeries.X ^ 2) *
        (PowerSeries.catalanSeries.map (Nat.castRingHom ℤ)).subst
          ((PowerSeries.X * Ring.inverse (1 + PowerSeries.X + PowerSeries.X ^ 2)) ^ 2) := by
  have h := goldenQSeries_map_eq_catalanSeries_subst ℤ
  rwa [show goldenQSeries.map (Int.castRingHom ℤ) = goldenQSeries by ext k; simp] at h

/-- Evaluation `coeff 3 goldenQSeries = -1`. -/
theorem coeff_three_goldenQSeries : PowerSeries.coeff 3 goldenQSeries = -1 := by
  have hc0 : PowerSeries.coeff 0 (goldenShift 2) = 1 := by
    rw [coeff_goldenShift, zero_add, goldenQSeries_def]; exact coeff_metallicQSeries_two_mul le_rfl
  have hexp : goldenShift 2 + PowerSeries.X * goldenShift 2 - PowerSeries.X ^ 2 * goldenShift 2 +
      PowerSeries.X ^ 3 * goldenShift 2 ^ 2 = 1 := by linear_combination goldenShift_two_quadratic
  have hc1 := congrArg (PowerSeries.coeff 1) hexp
  rw [map_add, map_sub, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_right (by omega : ¬ 2 ≤ 1), PowerSeries.coeff_X_pow_mul',
    ite_eq_right (by omega : ¬ 3 ≤ 1), hc0, PowerSeries.coeff_one,
    ite_eq_right one_ne_zero] at hc1
  rw [← coeff_goldenShift 2 1]; omega

/-- Evaluation `coeff 6 silverQSeries = -2`. -/
theorem coeff_six_silverQSeries : PowerSeries.coeff 6 silverQSeries = -2 := by
  have hc0 : PowerSeries.coeff 0 (silverShift 4) = 1 := by
    rw [coeff_silverShift, zero_add, silverQSeries_def]
    exact coeff_metallicQSeries_two_mul (by omega)
  have hexp : silverShift 4 + PowerSeries.X ^ 2 * (silverShift 4 + silverShift 4) -
      PowerSeries.X ^ 3 * silverShift 4 + PowerSeries.X ^ 5 * silverShift 4 ^ 2 = 1 := by
    linear_combination silverShift_four_quadratic
  have hc2 := congrArg (PowerSeries.coeff 2) hexp
  rw [map_add, map_sub, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_left (le_rfl : 2 ≤ 2),
    Nat.sub_self, map_add, hc0, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega : ¬ 3 ≤ 2),
    PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega : ¬ 5 ≤ 2), PowerSeries.coeff_one,
    ite_eq_right (by omega : 2 ≠ 0)] at hc2
  rw [← coeff_silverShift 4 2]; omega

/-- Negative post-gap coefficient witnesses for `goldenQSeries` (`coeff 3 = -1 < 0`) and
`silverQSeries` (`coeff 6 = -2 < 0`). -/
theorem metallicQSeries_neg_coeff_counterexample :
    PowerSeries.coeff 3 goldenQSeries = -1 ∧ PowerSeries.coeff 3 goldenQSeries < 0 ∧
      PowerSeries.coeff 6 silverQSeries = -2 ∧ PowerSeries.coeff 6 silverQSeries < 0 :=
  ⟨coeff_three_goldenQSeries, by rw [coeff_three_goldenQSeries]; omega,
    coeff_six_silverQSeries, by rw [coeff_six_silverQSeries]; omega⟩

end Papers.arxiv_2312_17009
