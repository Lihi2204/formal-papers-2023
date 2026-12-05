module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, "On quotients of numerical
   semigroups for almost arithmetic progressions", arXiv:2312.06096,
   https://arxiv.org/abs/2312.06096, DOI: https://doi.org/10.1142/S0218196725500341. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2312_06096.Reduction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quotients of Numerical Semigroups for Symmetric Pairs

Formalization of Section 1 and Section 3 ( and the worked example on line 416)
of Feihu Liu, *On quotients of numerical semigroups for almost arithmetic progressions*,
`arXiv:2312.06096` (`main.tex`).

## Main declarations

- `Papers.arxiv_2312_06096.closure_insert_range_symm`,
  `Papers.arxiv_2312_06096.isCoeffsRepr_symm_pair`,
  `Papers.arxiv_2312_06096.minIntCoeffSum_symm_pair`: generator reindexing, universal `ℤ`
  representability, and `O_B(M) = |M|` for `B = (-1, 1)`.
- `Papers.arxiv_2312_06096.aperyElem_numericalQuotient_symm_pair`: explicit Apéry elements
  `N_{dr, p} = min ((h a + d) r) ((a / p - r) (h a - d))` for `⟨a, h a - d, h a + d⟩ / p`.
- `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_symm_pair`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_symm_pair`,
  `Papers.arxiv_2312_06096.two_mul_mul_numericalGenus_numericalQuotient_symm_pair`: Frobenius
  number, rational genus formula, and cleared-denominator identity.
- `Papers.arxiv_2312_06096.example_numericalQuotient_symm_pair`: concrete worked example for
  `a = 1120, h = 7, d = 9, p = 28` (`line 416`).

## Source correspondence

Specification file: `main.tex` (`arXiv:2312.06096`).

- Section 1 / Section 3 (, `lines 195–202, 403–413`):
  `Papers.arxiv_2312_06096.aperyElem_numericalQuotient_symm_pair`,
  `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_symm_pair`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_symm_pair`,
  `Papers.arxiv_2312_06096.two_mul_mul_numericalGenus_numericalQuotient_symm_pair`.
- Section 3 (`Example`, `lines 415–417`):
  `Papers.arxiv_2312_06096.example_numericalQuotient_symm_pair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_06096

open AddSubmonoid

section SymmetricPair

private lemma insert_range_symm_eq {a h d : ℕ} (hd : (d : ℤ) < (h : ℤ) * a) :
    ({a, h * a - d, h * a + d} : Set ℕ) =
      insert a (Set.range fun i : Fin 2 ↦ ((h : ℤ) * a + (d : ℤ) * ![-1, 1] i).toNat) := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 : ((h : ℤ) * a + (d : ℤ) * (-1)).toNat = h * a - d := by omega
  have h1 : ((h : ℤ) * a + (d : ℤ) * 1).toNat = h * a + d := by omega
  rw [h0, h1]
  tauto

/-- Equivalence between `AddSubmonoid.closure {a, h * a - d, h * a + d}` and the indexed
`ℤ`-shifted generator form `AddSubmonoid.closure (insert a (Set.range fun i : Fin 2 ↦ ...))` when
`(d : ℤ) < h * a`. -/
theorem closure_insert_range_symm {a h d : ℕ} (hd : (d : ℤ) < (h : ℤ) * a) :
    AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ) =
      AddSubmonoid.closure (insert a (Set.range fun i : Fin 2 ↦
        ((h : ℤ) * a + (d : ℤ) * ![-1, 1] i).toNat)) := by
  rw [insert_range_symm_eq hd]

/-- Every integer `M` is representable by `![-1, 1] : Fin 2 → ℤ`. -/
theorem isCoeffsRepr_symm_pair (M : ℤ) : IsCoeffsRepr (![-1, 1] : Fin 2 → ℤ) M := by
  rw [isCoeffsRepr_iff]
  rcases le_or_gt 0 M with hM | hM
  · refine ⟨![0, M.toNat], ?_⟩
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, zero_mul, zero_add,
      mul_one]
    exact Int.toNat_of_nonneg hM
  · refine ⟨![(-M).toNat, 0], ?_⟩
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, zero_mul, add_zero]
    rw [Int.toNat_of_nonneg (by omega)]
    ring

/-- For `b = ![-1, 1]`, the minimum nonnegative coefficient sum for `M : ℤ` is `M.natAbs`. -/
theorem minIntCoeffSum_symm_pair (M : ℤ) :
    minIntCoeffSum (![-1, 1] : Fin 2 → ℤ) M = M.natAbs := by
  refine minIntCoeffSum_eq_of_isLeast ⟨?_, ?_⟩
  · rcases le_or_gt 0 M with hM | hM
    · refine ⟨![0, M.toNat], ?_, ?_⟩
      · rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, zero_mul, zero_add,
          mul_one]
        exact Int.toNat_of_nonneg hM
      · rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
        omega
    · refine ⟨![(-M).toNat, 0], ?_, ?_⟩
      · rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, zero_mul, add_zero]
        rw [Int.toNat_of_nonneg (by omega)]
        ring
      · rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
        omega
  · rintro s ⟨x, hx, rfl⟩
    rw [Fin.sum_univ_two] at hx ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx
    omega

private lemma quotientAperyCand_symm_pair_zero {a h d p r : ℕ} (hpa : p ∣ a) :
    quotientAperyCand a h p r (d : ℤ) ![-1, 1] 0 = (((h * a + d) * r : ℕ) : ℤ) := by
  rw [quotientAperyCand_def, minIntCoeffSum_symm_pair]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain rfl := zero_dvd_iff.mp hpa
    simp [mul_comm]
  · have hpa_eq : p * (a / p) = a := Nat.mul_div_cancel' hpa
    have hhap_eq : h * a / p = h * (a / p) := by
      conv_lhs => rw [← hpa_eq, mul_left_comm, Nat.mul_div_cancel_left _ hp]
    have hnat : ((0 : ℤ) * a + r * p).natAbs = r * p := by
      rw [zero_mul, zero_add]
      exact_mod_cast Int.natAbs_natCast (r * p)
    rw [hnat, zero_mul, zero_add, hhap_eq]
    have hpa_z : (p : ℤ) * (a / p : ℕ) = a := by exact_mod_cast hpa_eq
    push_cast
    calc
      (r : ℤ) * p * ((h : ℤ) * (a / p : ℕ)) + r * d
        = (r : ℤ) * ((h : ℤ) * ((p : ℤ) * (a / p : ℕ)) + d) := by ring
      _ = ((h : ℤ) * a + d) * r := by rw [hpa_z]; ring

private lemma quotientAperyCand_symm_pair_neg_one {a h d p r : ℕ}
    (hp : 0 < p) (hpa : p ∣ a) (hd_lt : d ≤ h * a) (hr : r < a / p) :
    quotientAperyCand a h p r (d : ℤ) ![-1, 1] (-1) =
      (((a / p - r) * (h * a - d) : ℕ) : ℤ) := by
  rw [quotientAperyCand_def, minIntCoeffSum_symm_pair]
  have hpa_eq : p * (a / p) = a := Nat.mul_div_cancel' hpa
  have hpa_eq' : (a / p) * p = a := Nat.div_mul_cancel hpa
  have hhap_eq : h * a / p = h * (a / p) := by
    conv_lhs => rw [← hpa_eq, mul_left_comm, Nat.mul_div_cancel_left _ hp]
  have hrp_lt : r * p < a := by
    calc
      r * p < (a / p) * p := Nat.mul_lt_mul_of_pos_right hr hp
      _ = a := hpa_eq'
  have hnat : ((-1 : ℤ) * a + r * p).natAbs = a - r * p := by
    have hneg : (-1 : ℤ) * a + r * p = -((a - r * p : ℕ) : ℤ) := by
      push_cast [hrp_lt.le]; ring
    rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]
  have ha_sub : a - r * p = (a / p - r) * p := by
    rw [Nat.sub_mul, hpa_eq']
  rw [hnat, ha_sub, hhap_eq]
  push_cast [hr.le, hd_lt]
  have hpa_z : (p : ℤ) * ((a : ℤ) / p) = a :=
    Int.mul_ediv_cancel' (Int.natCast_dvd_natCast.mpr hpa)
  linear_combination (((a : ℤ) / p) - r) * (h : ℤ) * hpa_z

private lemma quotientAperyCand_symm_pair_ge {a h d p r : ℕ}
    (hp : 0 < p) (hpa : p ∣ a) (hsub : 1 < (h : ℤ) * a - d) (hr : r < a / p) (m : ℤ) :
    min ((((h * a + d) * r : ℕ) : ℤ)) ((((a / p - r) * (h * a - d) : ℕ) : ℤ)) ≤
      quotientAperyCand a h p r (d : ℤ) ![-1, 1] m := by
  have hd_lt : d ≤ h * a := by omega
  have hpa_eq : p * (a / p) = a := Nat.mul_div_cancel' hpa
  have hpa_z : (p : ℤ) * ((a : ℤ) / p) = a :=
    Int.mul_ediv_cancel' (Int.natCast_dvd_natCast.mpr hpa)
  have hhap_eq : h * a / p = h * (a / p) := by
    conv_lhs => rw [← hpa_eq, mul_left_comm, Nat.mul_div_cancel_left _ hp]
  have hrp_lt : r * p < a := by
    calc
      r * p < (a / p) * p := Nat.mul_lt_mul_of_pos_right hr hp
      _ = a := by rw [mul_comm, hpa_eq]
  rcases le_or_gt 0 m with hm | hm
  · refine min_le_of_left_le ?_
    rw [quotientAperyCand_def, minIntCoeffSum_symm_pair, hhap_eq]
    have hm_nonneg : 0 ≤ m * a + r * p := by positivity
    rw [Int.natAbs_of_nonneg hm_nonneg]
    have hdiff :
        (m * a + r * p) * ((h * (a / p) : ℕ) : ℤ) + (m * (a / p : ℕ) + r) * d -
            (((h * a + d) * r : ℕ) : ℤ) =
          m * (a / p : ℕ) * ((h : ℤ) * a + d) := by
      push_cast
      linear_combination (r : ℤ) * (h : ℤ) * hpa_z
    have hnonneg : 0 ≤ m * (a / p : ℕ) * ((h : ℤ) * a + d) := by positivity
    linarith
  · refine min_le_of_right_le ?_
    rw [quotientAperyCand_def, minIntCoeffSum_symm_pair, hhap_eq]
    have hm1 : m ≤ -1 := by omega
    have hm_neg : m * a + r * p < 0 := by
      have hma : m * (a : ℤ) ≤ -1 * a := mul_le_mul_of_nonneg_right hm1 (Int.natCast_nonneg a)
      linarith [show (r : ℤ) * p < a by exact_mod_cast hrp_lt]
    have hnat : ((m * a + r * p).natAbs : ℤ) = -(m * a + r * p) := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
    rw [hnat]
    have hdiff :
        -(m * a + r * p) * ((h * (a / p) : ℕ) : ℤ) + (m * (a / p : ℕ) + r) * d -
            (((a / p - r) * (h * a - d) : ℕ) : ℤ) =
          (-1 - m) * (a / p : ℕ) * ((h : ℤ) * a - d) := by
      push_cast [hr.le, hd_lt]
      linear_combination -(r : ℤ) * (h : ℤ) * hpa_z
    have h1m : 0 ≤ -1 - m := by omega
    have hsub0 : 0 ≤ (h : ℤ) * a - d := by omega
    have hnonneg : 0 ≤ (-1 - m) * (a / p : ℕ) * ((h : ℤ) * a - d) := by positivity
    linarith

/-- Explicit Apéry elements of `⟨a, h a - d, h a + d⟩ / p` for `r < a / p`:
`N_{dr, p} = min ((h * a + d) * r) ((a / p - r) * (h * a - d))`. -/
theorem aperyElem_numericalQuotient_symm_pair {a h d p r : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hp : 0 < p) (hpa : p ∣ a)
    (hsub : 1 < (h : ℤ) * a - d)
    (hgcd : Nat.setGcd ({a, h * a - d, h * a + d} : Set ℕ) = 1)
    (hr : r < a / p) :
    aperyElem (numericalQuotient (AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)) p)
        (a / p) (d * r) =
      min ((h * a + d) * r) ((a / p - r) * (h * a - d)) := by
  have hpos : ∀ i : Fin 2, 0 < (h : ℤ) * a + (d : ℤ) * ![-1, 1] i := by
    intro i
    fin_cases i <;> simp <;> omega
  have hdz : (d : ℤ) < (h : ℤ) * a := by omega
  have hgcd_z : Nat.setGcd (insert a (Set.range fun i : Fin 2 ↦
      ((h : ℤ) * a + (d : ℤ) * ![-1, 1] i).toNat)) = 1 := by
    rw [← insert_range_symm_eq hdz]
    exact hgcd
  have hw_mem :
      ∃ m₀ : ℤ, IsCoeffsRepr (![-1, 1] : Fin 2 → ℤ) (m₀ * a + r * p) ∧
        min ((((h * a + d) * r : ℕ) : ℤ)) ((((a / p - r) * (h * a - d) : ℕ) : ℤ)) =
          quotientAperyCand a h p r (d : ℤ) ![-1, 1] m₀ := by
    rcases le_or_gt (((h * a + d) * r : ℕ) : ℤ)
        (((a / p - r) * (h * a - d) : ℕ) : ℤ) with hle | hgt
    · refine ⟨0, isCoeffsRepr_symm_pair _, ?_⟩
      rw [min_eq_left hle, quotientAperyCand_symm_pair_zero hpa]
    · refine ⟨-1, isCoeffsRepr_symm_pair _, ?_⟩
      rw [min_eq_right hgt.le, quotientAperyCand_symm_pair_neg_one hp hpa (by omega) hr]
  have hw := aperyElem_numericalQuotient_int_eq_of_isLeast ha hp hpa hpos hgcd_z hw_mem
    (fun m _ ↦ quotientAperyCand_symm_pair_ge hp hpa hsub hr m)
  have hr_eq : ((d : ℤ) * (r : ℤ) % ((a / p : ℕ) : ℤ)).toNat = (d * r) % (a / p) := by norm_cast
  rw [← closure_insert_range_symm hdz, hr_eq, aperyElem_mod] at hw
  rw [← Int.ofNat_inj, hw, Nat.cast_min]

private lemma symm_pair_diff_eq {a p r : ℕ} (h d : ℕ) (hpa : p ∣ a) (hd_lt : d ≤ h * a)
    (hr : r ≤ a / p) :
    ((((h * a + d) * r : ℕ) : ℤ) - (((a / p - r) * (h * a - d) : ℕ) : ℤ)) =
      ((a / p : ℕ) : ℤ) * (((2 * h * p : ℕ) : ℤ) * r - ((h * a - d : ℕ) : ℤ)) := by
  have hpa_z : (p : ℤ) * ((a : ℤ) / p) = a :=
    Int.mul_ediv_cancel' (Int.natCast_dvd_natCast.mpr hpa)
  push_cast [hr, hd_lt]
  linear_combination -2 * (h : ℤ) * r * hpa_z

private lemma symm_pair_apery_of_le {a h d p r : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hp : 0 < p) (hpa : p ∣ a)
    (hsub : 1 < (h : ℤ) * a - d)
    (hgcd : Nat.setGcd ({a, h * a - d, h * a + d} : Set ℕ) = 1)
    (hr : r < a / p) (hrs : r ≤ (h * a - d) / (2 * h * p)) :
    aperyElem (numericalQuotient (AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)) p)
        (a / p) (d * r) =
      (h * a + d) * r := by
  rw [aperyElem_numericalQuotient_symm_pair ha hd hp hpa hsub hgcd hr]
  have hv_le : (2 * h * p) * r ≤ h * a - d :=
    (Nat.mul_le_mul_left (2 * h * p) hrs).trans (Nat.mul_div_le (h * a - d) (2 * h * p))
  have hdiff := symm_pair_diff_eq h d hpa (by omega) hr.le
  have hv_le_z : ((2 * h * p : ℕ) : ℤ) * r ≤ ((h * a - d : ℕ) : ℤ) := by exact_mod_cast hv_le
  have hprod : ((a / p : ℕ) : ℤ) * (((2 * h * p : ℕ) : ℤ) * r - ((h * a - d : ℕ) : ℤ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by omega)
  have hle_z : (((h * a + d) * r : ℕ) : ℤ) ≤ (((a / p - r) * (h * a - d) : ℕ) : ℤ) := by
    linarith
  exact min_eq_left (Int.ofNat_le.mp hle_z)

private lemma symm_pair_apery_of_gt {a h d p r : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hh : 0 < h) (hp : 0 < p) (hpa : p ∣ a)
    (hsub : 1 < (h : ℤ) * a - d)
    (hgcd : Nat.setGcd ({a, h * a - d, h * a + d} : Set ℕ) = 1)
    (hr : r < a / p) (hrs : (h * a - d) / (2 * h * p) < r) :
    aperyElem (numericalQuotient (AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)) p)
        (a / p) (d * r) =
      (a / p - r) * (h * a - d) := by
  rw [aperyElem_numericalQuotient_symm_pair ha hd hp hpa hsub hgcd hr]
  have hv_pos : 0 < 2 * h * p := by positivity
  have hv_lt : h * a - d < (2 * h * p) * r := by
    calc
      h * a - d < (2 * h * p) * ((h * a - d) / (2 * h * p) + 1) :=
        Nat.lt_mul_div_succ (h * a - d) hv_pos
      _ ≤ (2 * h * p) * r := Nat.mul_le_mul_left _ hrs
  have hdiff := symm_pair_diff_eq h d hpa (by omega) hr.le
  have hv_lt_z : ((h * a - d : ℕ) : ℤ) < ((2 * h * p : ℕ) : ℤ) * r := by exact_mod_cast hv_lt
  have hprod : 0 ≤ ((a / p : ℕ) : ℤ) * (((2 * h * p : ℕ) : ℤ) * r - ((h * a - d : ℕ) : ℤ)) :=
    mul_nonneg (Int.natCast_nonneg _) (by omega)
  have hle_z : (((a / p - r) * (h * a - d) : ℕ) : ℤ) ≤ (((h * a + d) * r : ℕ) : ℤ) := by
    linarith
  exact min_eq_right (Int.ofNat_le.mp hle_z)

private lemma symm_pair_u_lt_mul {a h d p : ℕ} (ha : 0 < a) (hd : 0 < d) (hh : 0 < h)
    (hpa : p ∣ a) :
    h * a - d < (2 * h * p) * (a / p) := by
  have hpa_eq : p * (a / p) = a := Nat.mul_div_cancel' hpa
  have h1 : (2 * h * p) * (a / p) = 2 * (h * a) := by
    calc
      (2 * h * p) * (a / p) = 2 * (h * (p * (a / p))) := by ring
      _ = 2 * (h * a) := by rw [hpa_eq]
  rw [h1]
  have hha : 0 < h * a := Nat.mul_pos hh ha
  omega

private lemma symm_pair_s_lt_div {a h d p : ℕ} (ha : 0 < a) (hd : 0 < d) (hh : 0 < h)
    (hpa : p ∣ a) :
    (h * a - d) / (2 * h * p) < a / p :=
  Nat.div_lt_of_lt_mul (symm_pair_u_lt_mul ha hd hh hpa)

private lemma symm_pair_ceil_le_div {a h d p : ℕ} (ha : 0 < a) (hd : 0 < d) (hh : 0 < h)
    (hp : 0 < p) (hpa : p ∣ a) :
    (h * a - d + 2 * h * p - 1) / (2 * h * p) ≤ a / p := by
  have hu_lt := symm_pair_u_lt_mul ha hd hh hpa
  have hv_pos : 0 < 2 * h * p := by positivity
  have hlt : h * a - d + 2 * h * p - 1 < (2 * h * p) * (a / p + 1) := by
    rw [mul_add, mul_one]
    omega
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)

/-- **Frobenius number of `⟨a, h a - d, h a + d⟩ / p`**: for `0 < a, d, h, p`,
`a.Coprime d`, `gcd(a, ha - d, ha + d) = 1`, `ha - d > 1`, and `p ∣ a`,
`F(⟨a, ha - d, ha + d⟩ / p)` equals
`max (⌊(ha - d) / (2hp)⌋ (ha + d) - a / p, (a / p - ⌈(ha - d) / (2hp)⌉) (ha - d) - a / p)`. -/
theorem numericalFrobenius_numericalQuotient_symm_pair {a h d p : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hh : 0 < h) (hp : 0 < p) (had : a.Coprime d)
    (hgcd : Nat.setGcd ({a, h * a - d, h * a + d} : Set ℕ) = 1)
    (hsub : 1 < (h : ℤ) * a - d) (hpa : p ∣ a) :
    let s : ℕ := (h * a - d) / (2 * h * p)
    (numericalQuotient
        (AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)) p).numericalFrobenius =
      max ((s : ℤ) * ((h : ℤ) * a + d) - (a / p : ℕ))
        ((((a / p : ℕ) : ℤ) - (((h * a - d + 2 * h * p - 1) / (2 * h * p) : ℕ) : ℤ)) *
          ((h : ℤ) * a - d) - (a / p : ℕ)) := by
  intro s
  let S := AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)
  let Q := numericalQuotient S p
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_closure_iff _).mpr hgcd
  have hQ : Q.IsNumericalSemigroup := isNumericalSemigroup_numericalQuotient hS p
  have hap_pos : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha hpa) hp
  have hap_mem : a / p ∈ Q := by
    rw [mem_numericalQuotient_iff, Nat.mul_div_cancel' hpa]
    exact subset_closure (Set.mem_insert a _)
  have hap_cop : (a / p).Coprime d := had.coprime_dvd_left (Nat.div_dvd_of_dvd hpa)
  rw [numericalFrobenius_eq_sup_aperyElem_mul hQ hap_mem hap_pos hap_cop]
  let c : ℕ := (h * a - d + 2 * h * p - 1) / (2 * h * p)
  have hs_lt : s < a / p := symm_pair_s_lt_div ha hd hh hpa
  have hc_le : c ≤ a / p := symm_pair_ceil_le_div ha hd hh hp hpa
  have hv_pos : 0 < 2 * h * p := by positivity
  have hsup_eq :
      (Finset.range (a / p)).sup (fun r ↦ aperyElem Q (a / p) (d * r)) =
        max ((h * a + d) * s) ((a / p - c) * (h * a - d)) := by
    apply le_antisymm
    · refine Finset.sup_le fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rcases le_or_gt r s with hrs | hrs
      · rw [symm_pair_apery_of_le ha hd hp hpa hsub hgcd hr hrs]
        exact le_max_of_le_left (Nat.mul_le_mul_left _ hrs)
      · rw [symm_pair_apery_of_gt ha hd hh hp hpa hsub hgcd hr hrs]
        have hv_lt : h * a - d < (2 * h * p) * r := by
          calc
            h * a - d < (2 * h * p) * (s + 1) := Nat.lt_mul_div_succ (h * a - d) hv_pos
            _ ≤ (2 * h * p) * r := Nat.mul_le_mul_left _ hrs
        have hcr : c ≤ r := by
          have hlt : h * a - d + 2 * h * p - 1 < (2 * h * p) * (r + 1) := by
            rw [mul_add, mul_one]
            omega
          exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)
        exact le_max_of_le_right (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hcr (a / p)))
    · refine max_le ?_ ?_
      · rw [← symm_pair_apery_of_le ha hd hp hpa hsub hgcd hs_lt le_rfl]
        exact Finset.le_sup (f := fun r ↦ aperyElem Q (a / p) (d * r))
          (Finset.mem_range.mpr hs_lt)
      · rcases eq_or_lt_of_le hc_le with hcq | hcq
        · simp [hcq]
        · have hcu : h * a - d ≤ (2 * h * p) * c := by
            have hdiv := Nat.div_add_mod (h * a - d + 2 * h * p - 1) (2 * h * p)
            have hmod := Nat.mod_lt (h * a - d + 2 * h * p - 1) hv_pos
            dsimp only [c]
            omega
          have hc_ap : aperyElem Q (a / p) (d * c) = (a / p - c) * (h * a - d) := by
            rw [aperyElem_numericalQuotient_symm_pair ha hd hp hpa hsub hgcd hcq]
            have hdiff := symm_pair_diff_eq h d hpa (by omega) hcq.le
            have hcu_z : ((h * a - d : ℕ) : ℤ) ≤ ((2 * h * p : ℕ) : ℤ) * c := by exact_mod_cast hcu
            have hprod : 0 ≤ ((a / p : ℕ) : ℤ) *
                (((2 * h * p : ℕ) : ℤ) * c - ((h * a - d : ℕ) : ℤ)) :=
              mul_nonneg (Int.natCast_nonneg _) (by omega)
            have hle_z : (((a / p - c) * (h * a - d) : ℕ) : ℤ) ≤ (((h * a + d) * c : ℕ) : ℤ) := by
              linarith
            exact min_eq_right (Int.ofNat_le.mp hle_z)
          rw [← hc_ap]
          exact Finset.le_sup (f := fun r ↦ aperyElem Q (a / p) (d * r))
            (Finset.mem_range.mpr hcq)
  rw [hsup_eq, Nat.cast_max, max_sub_sub_right]
  have hd_lt : d ≤ h * a := by omega
  congr 2
  · push_cast
    ring
  · dsimp only [c]
    rw [Nat.cast_mul, Nat.cast_sub hc_le, Nat.cast_sub hd_lt, Nat.cast_mul]

private lemma two_mul_sum_Ico_one {n : ℕ} (hn : 1 ≤ n) :
    2 * ∑ r ∈ Finset.Ico 1 n, r = n * (n - 1) := by
  have hrange : ∑ r ∈ Finset.range n, r = ∑ r ∈ Finset.Ico 1 n, r := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hn, zero_add]
  rw [← hrange, mul_comm, Finset.sum_range_id_mul_two]

/-- **Genus of `⟨a, h a - d, h a + d⟩ / p`**: for `0 < a, d, h, p`,
`a.Coprime d`, `gcd(a, ha - d, ha + d) = 1`, `ha - d > 1`, `p ∣ a`, and
`s = ⌊(h a - d) / (2 h p)⌋`,
`g(⟨a, ha - d, ha + d⟩ / p) = (ha+d)ps(s+1)/(2a) + (ha-d)(a-sp)(a-sp-p)/(2pa) - (a-p)/(2p)`. -/
theorem numericalGenus_numericalQuotient_symm_pair {a h d p : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hh : 0 < h) (hp : 0 < p) (had : a.Coprime d)
    (hgcd : Nat.setGcd ({a, h * a - d, h * a + d} : Set ℕ) = 1)
    (hsub : 1 < (h : ℤ) * a - d) (hpa : p ∣ a) :
    let s : ℕ := (h * a - d) / (2 * h * p)
    ((numericalQuotient
        (AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)) p).numericalGenus : ℚ) =
      ((h * a + d : ℚ) * p * s * (s + 1)) / (2 * a) +
        ((h * a - d : ℚ) * (a - s * p) * (a - s * p - p)) / (2 * p * a) -
        ((a : ℚ) - p) / (2 * p) := by
  intro s
  let S := AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)
  let Q := numericalQuotient S p
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_closure_iff _).mpr hgcd
  have hQ : Q.IsNumericalSemigroup := isNumericalSemigroup_numericalQuotient hS p
  have hap_pos : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha hpa) hp
  have hap_mem : a / p ∈ Q := by
    rw [mem_numericalQuotient_iff, Nat.mul_div_cancel' hpa]
    exact subset_closure (Set.mem_insert a _)
  have hap_cop : (a / p).Coprime d := had.coprime_dvd_left (Nat.div_dvd_of_dvd hpa)
  rw [numericalGenus_cast_rat_eq_aperyElem_mul hQ hap_mem hap_pos hap_cop]
  have hs_lt : s < a / p := symm_pair_s_lt_div ha hd hh hpa
  rw [← Finset.sum_Ico_consecutive (f := fun r ↦ (aperyElem Q (a / p) (d * r) : ℚ))
    (Nat.succ_pos s) (Nat.succ_le_of_lt hs_lt)]
  have hsum1 :
      ∑ r ∈ Finset.Ico 1 (s + 1), (aperyElem Q (a / p) (d * r) : ℚ) =
        ((h : ℚ) * a + d) * ((s : ℚ) * ((s : ℚ) + 1) / 2) := by
    have hcongr :
        ∑ r ∈ Finset.Ico 1 (s + 1), (aperyElem Q (a / p) (d * r) : ℚ) =
          ∑ r ∈ Finset.Ico 1 (s + 1), ((h : ℚ) * a + d) * (r : ℚ) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      have hr_lt : r < a / p := lt_of_lt_of_le hr.2 (Nat.succ_le_of_lt hs_lt)
      rw [symm_pair_apery_of_le ha hd hp hpa hsub hgcd hr_lt (Nat.lt_succ_iff.mp hr.2)]
      push_cast
      rfl
    rw [hcongr, ← Finset.mul_sum]
    have hnat : ((2 * ∑ r ∈ Finset.Ico 1 (s + 1), r : ℕ) : ℚ) =
        (((s + 1) * s : ℕ) : ℚ) := by
      rw [two_mul_sum_Ico_one (Nat.succ_pos s)]
      simp
    push_cast at hnat
    have hsum_r : ∑ r ∈ Finset.Ico 1 (s + 1), (r : ℚ) = (s : ℚ) * ((s : ℚ) + 1) / 2 := by
      linarith
    rw [hsum_r]
  have hsum2 :
      ∑ r ∈ Finset.Ico (s + 1) (a / p), (aperyElem Q (a / p) (d * r) : ℚ) =
        ((h : ℚ) * a - d) * ((((a / p : ℕ) : ℚ) - s) * (((a / p : ℕ) : ℚ) - s - 1) / 2) := by
    have hcongr :
        ∑ r ∈ Finset.Ico (s + 1) (a / p), (aperyElem Q (a / p) (d * r) : ℚ) =
          ∑ r ∈ Finset.Ico (s + 1) (a / p),
            ((h : ℚ) * a - d) * ((a / p - r : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      rw [symm_pair_apery_of_gt ha hd hh hp hpa hsub hgcd hr.2 hr.1]
      have hd_lt : d ≤ h * a := by omega
      push_cast [hd_lt]
      ring
    have hbij :
        ∑ r ∈ Finset.Ico (s + 1) (a / p), (a / p - r) =
          ∑ j ∈ Finset.Ico 1 (a / p - s), j := by
      refine Finset.sum_nbij' (fun r ↦ a / p - r) (fun j ↦ a / p - j) ?_ ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj ⊢
        have hj_lt : j < a / p := lt_of_lt_of_le hj.2 (Nat.sub_le _ _)
        omega
      · intro r hr; simp only [Finset.mem_Ico] at hr; exact Nat.sub_sub_self hr.2.le
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        exact Nat.sub_sub_self (lt_of_lt_of_le hj.2 (Nat.sub_le _ _)).le
      · intro r _; rfl
    have hnat : ((2 * ∑ j ∈ Finset.Ico 1 (a / p - s), j : ℕ) : ℚ) =
        (((a / p - s) * (a / p - s - 1) : ℕ) : ℚ) := by
      rw [two_mul_sum_Ico_one (Nat.sub_pos_of_lt hs_lt)]
    have hsum_q :
        ∑ r ∈ Finset.Ico (s + 1) (a / p), ((a / p - r : ℕ) : ℚ) =
          (((a / p : ℕ) : ℚ) - s) * (((a / p : ℕ) : ℚ) - s - 1) / 2 := by
      have hcast_bij :
          ∑ r ∈ Finset.Ico (s + 1) (a / p), ((a / p - r : ℕ) : ℚ) =
            ∑ j ∈ Finset.Ico 1 (a / p - s), (j : ℚ) := by
        rw [← Nat.cast_sum, hbij, Nat.cast_sum]
      rw [hcast_bij]
      have hqs1 : 1 ≤ a / p - s := Nat.sub_pos_of_lt hs_lt
      push_cast [hs_lt.le, hqs1] at hnat
      linarith
    rw [hcongr, ← Finset.mul_sum, hsum_q]
  have hp_q0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpa_q : ((a / p : ℕ) : ℚ) = (a : ℚ) / (p : ℚ) :=
    Nat.cast_div hpa hp_q0
  rw [hsum1, hsum2, hpa_q]
  field_simp

/-- Cleared-denominator natural-number identity for the genus of `⟨a, h a - d, h a + d⟩ / p`. -/
theorem two_mul_mul_numericalGenus_numericalQuotient_symm_pair {a h d p : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hh : 0 < h) (hp : 0 < p) (had : a.Coprime d)
    (hgcd : Nat.setGcd ({a, h * a - d, h * a + d} : Set ℕ) = 1)
    (hsub : 1 < (h : ℤ) * a - d) (hpa : p ∣ a) :
    let s : ℕ := (h * a - d) / (2 * h * p)
    2 * p * a *
        (numericalQuotient
          (AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)) p).numericalGenus +
        a * (a - p) =
      p * p * (h * a + d) * s * (s + 1) +
        (h * a - d) * (a - s * p) * (a - s * p - p) := by
  intro s
  have hrat := numericalGenus_numericalQuotient_symm_pair ha hd hh hp had hgcd hsub hpa
  dsimp only at hrat
  have hs_lt : s < a / p := symm_pair_s_lt_div ha hd hh hpa
  have hpa_eq : p * (a / p) = a := Nat.mul_div_cancel' hpa
  have hsp_le : s * p + p ≤ a := by
    calc
      s * p + p = (s + 1) * p := by ring
      _ ≤ (a / p) * p := Nat.mul_le_mul_right p hs_lt
      _ = a := by rw [mul_comm, hpa_eq]
  have hpa_le : p ≤ a := Nat.le_of_dvd ha hpa
  have hd_lt : d ≤ h * a := by omega
  have hsp1 : s * p ≤ a := by omega
  have hsp2 : p ≤ a - s * p := by omega
  have hrat2 :
      ((2 * p * a *
          (numericalQuotient
            (AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)) p).numericalGenus +
          a * (a - p) : ℕ) : ℚ) =
        ((p * p * (h * a + d) * s * (s + 1) +
          (h * a - d) * (a - s * p) * (a - s * p - p) : ℕ) : ℚ) := by
    have hs_def : s = (h * a - d) / (2 * h * p) := rfl
    push_cast [hpa_le, hd_lt, hsp1, hsp2]
    rw [hrat, hs_def]
    field_simp
    ring
  exact_mod_cast hrat2

/-- Concrete evaluation for `a = 1120, h = 7, d = 9, p = 28`: `A = (1120, 7831, 7849)` satisfies
`F(⟨A⟩ / 28) = 156580` and `g(⟨A⟩ / 28) = 78376`. -/
theorem example_numericalQuotient_symm_pair :
    (numericalQuotient
        (AddSubmonoid.closure ({1120, 7831, 7849} : Set ℕ)) 28).numericalFrobenius = 156580 ∧
      (numericalQuotient
          (AddSubmonoid.closure ({1120, 7831, 7849} : Set ℕ)) 28).numericalGenus = 78376 := by
  have hset : ({1120, 7831, 7849} : Set ℕ) =
      {1120, 7 * 1120 - 9, 7 * 1120 + 9} := by norm_num
  have hgcd : Nat.setGcd ({1120, 7 * 1120 - 9, 7 * 1120 + 9} : Set ℕ) = 1 := by
    have h1 : Nat.setGcd ({1120, 7 * 1120 - 9, 7 * 1120 + 9} : Set ℕ) ∣ 1120 :=
      Nat.setGcd_dvd_of_mem (Set.mem_insert 1120 _)
    have h2 : Nat.setGcd ({1120, 7 * 1120 - 9, 7 * 1120 + 9} : Set ℕ) ∣ 7831 :=
      Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    exact Nat.dvd_one.mp ((Nat.dvd_gcd h1 h2).trans (by decide))
  rw [hset]
  refine ⟨?_, ?_⟩
  · have hF := numericalFrobenius_numericalQuotient_symm_pair (a := 1120) (h := 7) (d := 9)
      (p := 28) (by decide) (by decide) (by decide) (by decide) (by decide) hgcd (by decide)
      (by decide)
    dsimp only at hF
    rw [hF]
    norm_num
  · have hg := numericalGenus_numericalQuotient_symm_pair (a := 1120) (h := 7) (d := 9)
      (p := 28) (by decide) (by decide) (by decide) (by decide) (by decide) hgcd (by decide)
      (by decide)
    dsimp only at hg
    have hq : ((numericalQuotient
        (AddSubmonoid.closure ({1120, 7 * 1120 - 9, 7 * 1120 + 9} : Set ℕ))
        28).numericalGenus : ℚ) = (78376 : ℕ) := by
      rw [hg]
      norm_num
    exact_mod_cast hq

end SymmetricPair

end Papers.arxiv_2312_06096
