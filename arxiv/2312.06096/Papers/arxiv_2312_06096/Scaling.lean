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
# Multiplier Scaling and Section 4 Negative-Difference Remarks

Formalization of the multiplier scaling theorem, its `p = 1` specialization, and the Section 4
concluding remark (`lines 449–451`) on negative
differences `d < 0` in Feihu Liu,
*On quotients of numerical semigroups for almost arithmetic progressions*, `arXiv:2312.06096`
(`main.tex`).

## Main declarations

- `Papers.arxiv_2312_06096.aperyElem_numericalQuotient_closure_mul`,
  `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_closure_mul`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_closure_mul`: multiplier scaling
  theorem for `⟨a, d b₁, …, d bₖ⟩ / p`.
- `Papers.arxiv_2312_06096.numericalFrobenius_closure_mul`,
  `Papers.arxiv_2312_06096.numericalGenus_closure_mul`: `p = 1` specialization.
- `Papers.arxiv_2312_06096.not_almostArith_frobenius_neg_one`,
  `Papers.arxiv_2312_06096.not_almostArith_frobenius_neg_p_gt_one`: Section 4 counterexamples
  showing that the positive-`d` almost-arithmetic-progression Frobenius formula fails when `d < 0`.

## Source correspondence

Specification file: `main.tex` (`arXiv:2312.06096`).

- Section 2 (, `lines 159–165, 266–286`):
  `Papers.arxiv_2312_06096.aperyElem_numericalQuotient_closure_mul`,
  `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_closure_mul`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_closure_mul`.
- Section 2 (, `lines 289–295`):
  `Papers.arxiv_2312_06096.numericalFrobenius_closure_mul`,
  `Papers.arxiv_2312_06096.numericalGenus_closure_mul`.
- Section 4 (Concluding Remark, `lines 449–451`):
  `Papers.arxiv_2312_06096.not_almostArith_frobenius_neg_one`,
  `Papers.arxiv_2312_06096.not_almostArith_frobenius_neg_p_gt_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_06096

open AddSubmonoid

section ScalingTheorem

/-- Apéry-element scaling for `⟨a, d b₁, …, d bₖ⟩ / p`:
`N_{dr, p}(a, dB) = d * N_{r, p}(a, B)` for all `0 ≤ r < a / p`. -/
theorem aperyElem_numericalQuotient_closure_mul {k a d p r : ℕ} {b : Fin k → ℕ}
    (ha : 0 < a) (hd : 0 < d) (hp : 0 < p) (hpa : p ∣ a) (hb : ∀ i, 0 < b i)
    (hgcd : Nat.setGcd (insert a (Set.range fun i ↦ d * b i)) = 1) (hr : r < a / p) :
    aperyElem (numericalQuotient
          (AddSubmonoid.closure (insert a (Set.range fun i ↦ d * b i))) p) (a / p) (d * r) =
      d * aperyElem (numericalQuotient
          (AddSubmonoid.closure (insert a (Set.range b))) p) (a / p) r := by
  have hgcd1 : Nat.setGcd (insert a (Set.range b)) = 1 :=
    (coprime_of_setGcd_insert_range_mul hgcd).2
  have hd_pos : ∀ i, 0 < 0 * a + d * b i := fun i ↦ by simpa using Nat.mul_pos hd (hb i)
  have h1_pos : ∀ i, 0 < 0 * a + 1 * b i := fun i ↦ by simpa using hb i
  have hgcd_d : Nat.setGcd (insert a (Set.range fun i ↦ 0 * a + d * b i)) = 1 := by
    simpa using hgcd
  have hgcd_1 : Nat.setGcd (insert a (Set.range fun i ↦ 0 * a + 1 * b i)) = 1 := by
    simpa using hgcd1
  have hleast_d := isLeast_aperyElem_numericalQuotient ha hp hpa hd_pos hgcd_d hr
  have hleast_1 := isLeast_aperyElem_numericalQuotient ha hp hpa h1_pos hgcd_1 hr
  have hcand_d : ∀ m, natQuotientAperyCand a 0 d p b r m = (m * (a / p) + r) * d := fun m ↦ by simp
  have hcand_1 : ∀ m, natQuotientAperyCand a 0 1 p b r m = m * (a / p) + r := fun m ↦ by simp
  have hset_d :
      aperyElem (numericalQuotient
            (AddSubmonoid.closure (insert a (Set.range fun i ↦ d * b i))) p) (a / p) (d * r) =
        aperyElem (numericalQuotient
            (AddSubmonoid.closure (insert a (Set.range fun i ↦ 0 * a + d * b i))) p)
          (a / p) (d * r) := by
    congr 3; ext n; simp
  have hset_1 :
      aperyElem (numericalQuotient (AddSubmonoid.closure (insert a (Set.range b))) p) (a / p) r =
        aperyElem (numericalQuotient
            (AddSubmonoid.closure (insert a (Set.range fun i ↦ 0 * a + 1 * b i))) p)
          (a / p) (1 * r) := by
    congr 3
    · ext n; simp
    · simp
  rw [hset_d, hset_1]
  apply le_antisymm
  · rcases hleast_1.1 with ⟨m, hm, hmeq⟩
    rw [hcand_1] at hmeq
    have hle := hleast_d.2 ⟨m, hm, rfl⟩
    rw [hcand_d] at hle
    rw [hmeq, mul_comm d (m * (a / p) + r)]
    exact hle
  · rcases hleast_d.1 with ⟨m, hm, hmeq⟩
    rw [hcand_d] at hmeq
    have hle := hleast_1.2 ⟨m, hm, rfl⟩
    rw [hcand_1] at hle
    have hmul :
        d * aperyElem (numericalQuotient
            (AddSubmonoid.closure (insert a (Set.range fun i ↦ 0 * a + 1 * b i))) p)
            (a / p) (1 * r) ≤
          d * (m * (a / p) + r) := Nat.mul_le_mul_left d hle
    rw [mul_comm d (m * (a / p) + r), ← hmeq] at hmul
    exact hmul

/-- **Multiplier scaling for quotient Frobenius numbers**:
for `0 < a, d, p`, `p ∣ a`, `0 < bᵢ`, and `gcd(a, d b₁, …, d bₖ) = 1`,
`F(⟨a, d b₁, …, d bₖ⟩ / p) = d * F(⟨a, b₁, …, bₖ⟩ / p) + a * (d - 1) / p`. -/
theorem numericalFrobenius_numericalQuotient_closure_mul {k a d p : ℕ} {b : Fin k → ℕ}
    (ha : 0 < a) (hd : 0 < d) (hp : 0 < p) (hpa : p ∣ a) (hb : ∀ i, 0 < b i)
    (hgcd : Nat.setGcd (insert a (Set.range fun i ↦ d * b i)) = 1) :
    (numericalQuotient
        (AddSubmonoid.closure (insert a (Set.range fun i ↦ d * b i))) p).numericalFrobenius =
      (d : ℤ) *
          (numericalQuotient (AddSubmonoid.closure (insert a (Set.range b))) p).numericalFrobenius +
        ((a * (d - 1) / p : ℕ) : ℤ) := by
  obtain ⟨had, hgcd1⟩ := coprime_of_setGcd_insert_range_mul hgcd
  let Sd := numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i ↦ d * b i))) p
  let S1 := numericalQuotient (AddSubmonoid.closure (insert a (Set.range b))) p
  have hSd : Sd.IsNumericalSemigroup :=
    isNumericalSemigroup_numericalQuotient ((isNumericalSemigroup_closure_iff _).mpr hgcd) p
  have hS1 : S1.IsNumericalSemigroup :=
    isNumericalSemigroup_numericalQuotient ((isNumericalSemigroup_closure_iff _).mpr hgcd1) p
  have hap_pos : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha hpa) hp
  have hap_mem_Sd : a / p ∈ Sd := by
    rw [mem_numericalQuotient_iff, Nat.mul_div_cancel' hpa]
    exact subset_closure (Set.mem_insert a _)
  have hap_mem_S1 : a / p ∈ S1 := by
    rw [mem_numericalQuotient_iff, Nat.mul_div_cancel' hpa]
    exact subset_closure (Set.mem_insert a _)
  have hap_cop_d : (a / p).Coprime d := had.coprime_dvd_left (Nat.div_dvd_of_dvd hpa)
  have hap_cop_1 : (a / p).Coprime 1 := Nat.coprime_one_right _
  rw [numericalFrobenius_eq_sup_aperyElem_mul hSd hap_mem_Sd hap_pos hap_cop_d,
    numericalFrobenius_eq_sup_aperyElem_mul hS1 hap_mem_S1 hap_pos hap_cop_1]
  have hsup_eq :
      (Finset.range (a / p)).sup (fun r ↦ aperyElem Sd (a / p) (d * r)) =
        d * (Finset.range (a / p)).sup (fun r ↦ aperyElem S1 (a / p) (1 * r)) := by
    apply le_antisymm
    · refine Finset.sup_le fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [aperyElem_numericalQuotient_closure_mul ha hd hp hpa hb hgcd hr]
      refine Nat.mul_le_mul_left d ?_
      simpa using Finset.le_sup (f := fun r ↦ aperyElem S1 (a / p) (1 * r))
        (Finset.mem_range.mpr hr)
    · obtain ⟨r₀, hr₀_mem, hr₀_max⟩ := Finset.exists_mem_eq_sup (Finset.range (a / p))
        ⟨0, Finset.mem_range.mpr hap_pos⟩ (fun r ↦ aperyElem S1 (a / p) (1 * r))
      rw [Finset.mem_range] at hr₀_mem
      rw [hr₀_max, one_mul,
        ← aperyElem_numericalQuotient_closure_mul ha hd hp hpa hb hgcd hr₀_mem]
      exact Finset.le_sup (f := fun r ↦ aperyElem Sd (a / p) (d * r))
        (Finset.mem_range.mpr hr₀_mem)
  rw [hsup_eq]
  have hdiv_eq : a * (d - 1) / p = (a / p) * (d - 1) := by
    obtain ⟨q, rfl⟩ := hpa
    rw [mul_assoc, Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp]
  rw [hdiv_eq]
  push_cast [hd]
  ring

/-- **Multiplier scaling for quotient genera**:
for `0 < a, d, p`, `p ∣ a`, `0 < bᵢ`, and `gcd(a, d b₁, …, d bₖ) = 1`,
`g(⟨a, d b₁, …, d bₖ⟩ / p) = d * g(⟨a, b₁, …, bₖ⟩ / p) + (a - p) * (d - 1) / (2 * p)`. -/
theorem numericalGenus_numericalQuotient_closure_mul {k a d p : ℕ} {b : Fin k → ℕ}
    (ha : 0 < a) (hd : 0 < d) (hp : 0 < p) (hpa : p ∣ a) (hb : ∀ i, 0 < b i)
    (hgcd : Nat.setGcd (insert a (Set.range fun i ↦ d * b i)) = 1) :
    (numericalQuotient
        (AddSubmonoid.closure (insert a (Set.range fun i ↦ d * b i))) p).numericalGenus =
      d * (numericalQuotient (AddSubmonoid.closure (insert a (Set.range b))) p).numericalGenus +
        (a - p) * (d - 1) / (2 * p) := by
  obtain ⟨had, hgcd1⟩ := coprime_of_setGcd_insert_range_mul hgcd
  let Sd := numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i ↦ d * b i))) p
  let S1 := numericalQuotient (AddSubmonoid.closure (insert a (Set.range b))) p
  have hSd : Sd.IsNumericalSemigroup :=
    isNumericalSemigroup_numericalQuotient ((isNumericalSemigroup_closure_iff _).mpr hgcd) p
  have hS1 : S1.IsNumericalSemigroup :=
    isNumericalSemigroup_numericalQuotient ((isNumericalSemigroup_closure_iff _).mpr hgcd1) p
  have hap_pos : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha hpa) hp
  have hap_mem_Sd : a / p ∈ Sd := by
    rw [mem_numericalQuotient_iff, Nat.mul_div_cancel' hpa]
    exact subset_closure (Set.mem_insert a _)
  have hap_mem_S1 : a / p ∈ S1 := by
    rw [mem_numericalQuotient_iff, Nat.mul_div_cancel' hpa]
    exact subset_closure (Set.mem_insert a _)
  have hap_cop_d : (a / p).Coprime d := had.coprime_dvd_left (Nat.div_dvd_of_dvd hpa)
  have hap_cop_1 : (a / p).Coprime 1 := Nat.coprime_one_right _
  have hrat_d := numericalGenus_cast_rat_eq_aperyElem_mul hSd hap_mem_Sd hap_pos hap_cop_d
  have hrat_1 := numericalGenus_cast_rat_eq_aperyElem_mul hS1 hap_mem_S1 hap_pos hap_cop_1
  have hsum :
      ∑ r ∈ Finset.Ico 1 (a / p), (aperyElem Sd (a / p) (d * r) : ℚ) =
        (d : ℚ) * ∑ r ∈ Finset.Ico 1 (a / p), (aperyElem S1 (a / p) (1 * r) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    have hr_eq := aperyElem_numericalQuotient_closure_mul ha hd hp hpa hb hgcd hr.2
    simp only [one_mul] at hr_eq ⊢
    exact_mod_cast hr_eq
  have hdvd_2p : 2 * p ∣ (a - p) * (d - 1) := two_mul_dvd_sub_mul_sub_one hpa had
  have hpa_le : p ≤ a := Nat.le_of_dvd ha hpa
  have hap_q0 : ((a / p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hap_pos.ne'
  have hrat_eq :
      (Sd.numericalGenus : ℚ) =
        (d : ℚ) * (S1.numericalGenus : ℚ) + (((a - p) * (d - 1) / (2 * p) : ℕ) : ℚ) := by
    have hdiv_cast : (((a - p) * (d - 1) / (2 * p) : ℕ) : ℚ) =
        ((a : ℚ) - (p : ℚ)) * ((d : ℚ) - 1) / (2 * (p : ℚ)) := by
      rw [Nat.cast_div hdvd_2p (by positivity)]
      push_cast [hpa_le, hd]
      rfl
    have hpa_q : ((a / p : ℕ) : ℚ) = (a : ℚ) / (p : ℚ) := by
      rw [Nat.cast_div hpa (Nat.cast_ne_zero.mpr hp.ne')]
    have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    rw [hrat_d, hsum, hdiv_cast, hrat_1, hpa_q]
    field_simp
    ring
  exact_mod_cast hrat_eq

/-- **Multiplier scaling for Frobenius numbers** (`p = 1` case of ,
Corollary `\ref{CorolFNGrnus}`):
`F(⟨a, d b₁, …, d bₖ⟩) = d * F(⟨a, b₁, …, bₖ⟩) + a * (d - 1)`. -/
theorem numericalFrobenius_closure_mul {k a d : ℕ} {b : Fin k → ℕ}
    (ha : 0 < a) (hd : 0 < d) (hb : ∀ i, 0 < b i)
    (hgcd : Nat.setGcd (insert a (Set.range fun i ↦ d * b i)) = 1) :
    (AddSubmonoid.closure (insert a (Set.range fun i ↦ d * b i))).numericalFrobenius =
      (d : ℤ) * (AddSubmonoid.closure (insert a (Set.range b))).numericalFrobenius +
        (a : ℤ) * ((d : ℤ) - 1) := by
  have h := numericalFrobenius_numericalQuotient_closure_mul ha hd one_pos (one_dvd a) hb hgcd
  simpa [Nat.cast_sub hd] using h

/-- **Multiplier scaling for genera** (`p = 1` case of ,
Corollary `\ref{CorolFNGrnus}`):
`g(⟨a, d b₁, …, d bₖ⟩) = d * g(⟨a, b₁, …, bₖ⟩) + (a - 1) * (d - 1) / 2`. -/
theorem numericalGenus_closure_mul {k a d : ℕ} {b : Fin k → ℕ}
    (ha : 0 < a) (hd : 0 < d) (hb : ∀ i, 0 < b i)
    (hgcd : Nat.setGcd (insert a (Set.range fun i ↦ d * b i)) = 1) :
    (AddSubmonoid.closure (insert a (Set.range fun i ↦ d * b i))).numericalGenus =
      d * (AddSubmonoid.closure (insert a (Set.range b))).numericalGenus +
        (a - 1) * (d - 1) / 2 := by
  have h := numericalGenus_numericalQuotient_closure_mul ha hd one_pos (one_dvd a) hb hgcd
  simpa using h

end ScalingTheorem

section ConcludingRemarkAndWitnesses

/-- Section 4 counterexample (`p = 1`): for `A = (5, 4, 3)` (`a = 5, h = 1, d = -1, k = 2, p = 1`),
every generator `h a + d i > 1` and `gcd(A) = 1`, yet `F(⟨A⟩ / 1) = 2 ≠ 1` (the value of the
positive-`d` almost-arithmetic-progression formula). -/
theorem not_almostArith_frobenius_neg_one :
    let g : Fin 2 → ℕ := fun i ↦ ((1 : ℤ) * 5 + (-1 : ℤ) * (i.1 + 1)).toNat
    (∀ i : Fin 2, 1 < (1 : ℤ) * 5 + (-1 : ℤ) * (i.1 + 1)) ∧
      Nat.setGcd (insert 5 (Set.range g)) = 1 ∧
      (numericalQuotient (AddSubmonoid.closure (insert 5 (Set.range g))) 1).numericalFrobenius =
        2 ∧
      (numericalQuotient (AddSubmonoid.closure (insert 5 (Set.range g))) 1).numericalFrobenius ≠
        (((5 - 1 + 2 - 1) / 2 : ℕ) : ℤ) * ((1 * 5 / 1 : ℕ) : ℤ) +
          ((5 : ℤ) * (-1 - 1) / 1) - (-1) := by
  intro g
  have hg0 : g 0 = 4 := by decide
  have hg1 : g 1 = 3 := by decide
  have hgcd : Nat.setGcd (insert 5 (Set.range g)) = 1 := by
    have h5 : Nat.setGcd (insert 5 (Set.range g)) ∣ 5 :=
      Nat.setGcd_dvd_of_mem (Set.mem_insert 5 (Set.range g))
    have h4 : Nat.setGcd (insert 5 (Set.range g)) ∣ 4 :=
      hg0 ▸ Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem 5 (Set.mem_range_self 0))
    exact Nat.dvd_one.mp (Nat.dvd_sub h5 h4)
  have hval :
      (numericalQuotient (AddSubmonoid.closure (insert 5 (Set.range g))) 1).numericalFrobenius =
        2 := by
    rw [numericalQuotient_one]
    apply (numericalFrobenius_eq_natCast_iff _ 2).mpr
    constructor
    · rw [mem_closure_insert_range_iff]
      rintro ⟨u, x, hx⟩
      rw [Fin.sum_univ_two, hg0, hg1] at hx
      omega
    · intro n hn
      rw [mem_closure_insert_range_iff]
      have hdiv : ∀ m ≥ 3, ∃ u x₀ x₁, m = u * 5 + (x₀ * 4 + x₁ * 3) := by
        intro m hm
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          rcases le_or_gt m 5 with hm5 | hm5
          · interval_cases m
            · exact ⟨0, 0, 1, by omega⟩
            · exact ⟨0, 1, 0, by omega⟩
            · exact ⟨1, 0, 0, by omega⟩
          · obtain ⟨u, x₀, x₁, hmeq⟩ := ih (m - 3) (by omega) (by omega)
            exact ⟨u, x₀, x₁ + 1, by omega⟩
      obtain ⟨u, x₀, x₁, hmeq⟩ := hdiv n hn
      refine ⟨u, ![x₀, x₁], ?_⟩
      rw [Fin.sum_univ_two, hg0, hg1]
      simpa using hmeq
  refine ⟨fun i ↦ by fin_cases i <;> decide, hgcd, hval, ?_⟩
  rw [hval]
  norm_num

/-- Section 4 counterexample (`p > 1`): for `A = (14, 13, 12, 11)` (`a = 14, h = 1, d = -1,
k = 3, p = 2`), every generator `h a + d i > 1`, `gcd(A) = 1`, and `p ∣ a`, yet
`F(⟨A⟩ / 2) = 16 ≠ 15` (the value of the positive-`d` formula). -/
theorem not_almostArith_frobenius_neg_p_gt_one :
    let g : Fin 3 → ℕ := fun i ↦ ((1 : ℤ) * 14 + (-1 : ℤ) * (i.1 + 1)).toNat
    (∀ i : Fin 3, 1 < (1 : ℤ) * 14 + (-1 : ℤ) * (i.1 + 1)) ∧
      Nat.setGcd (insert 14 (Set.range g)) = 1 ∧
      (numericalQuotient (AddSubmonoid.closure (insert 14 (Set.range g))) 2).numericalFrobenius =
        16 ∧
      (numericalQuotient (AddSubmonoid.closure (insert 14 (Set.range g))) 2).numericalFrobenius ≠
        (((14 - 2 + 3 - 1) / 3 : ℕ) : ℤ) * ((1 * 14 / 2 : ℕ) : ℤ) +
          ((14 : ℤ) * (-1 - 1) / 2) - (-1) := by
  intro g
  have hg0 : g 0 = 13 := by decide
  have hg1 : g 1 = 12 := by decide
  have hg2 : g 2 = 11 := by decide
  have hgcd : Nat.setGcd (insert 14 (Set.range g)) = 1 := by
    have h14 : Nat.setGcd (insert 14 (Set.range g)) ∣ 14 :=
      Nat.setGcd_dvd_of_mem (Set.mem_insert 14 (Set.range g))
    have h13 : Nat.setGcd (insert 14 (Set.range g)) ∣ 13 :=
      hg0 ▸ Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem 14 (Set.mem_range_self 0))
    exact Nat.dvd_one.mp (Nat.dvd_sub h14 h13)
  have h16 :
      (numericalQuotient (AddSubmonoid.closure (insert 14 (Set.range g))) 2).numericalFrobenius =
        16 := by
    apply (numericalFrobenius_eq_natCast_iff _ 16).mpr
    constructor
    · rw [mem_numericalQuotient_iff, mem_closure_insert_range_iff]
      rintro ⟨u, x, hx⟩
      rw [Fin.sum_univ_three, hg0, hg1, hg2] at hx
      omega
    · intro n hn
      rw [mem_numericalQuotient_iff, mem_closure_insert_range_iff]
      have hreach : ∀ m ≥ 17, ∃ u x₀ x₁ x₂, 2 * m = u * 14 + (x₀ * 13 + x₁ * 12 + x₂ * 11) := by
        intro m hm
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          rcases le_or_gt m 23 with hm23 | hm23
          · interval_cases m
            · exact ⟨0, 0, 1, 2, by omega⟩
            · exact ⟨0, 0, 3, 0, by omega⟩
            · exact ⟨0, 2, 1, 0, by omega⟩
            · exact ⟨1, 2, 0, 0, by omega⟩
            · exact ⟨3, 0, 0, 0, by omega⟩
            · exact ⟨0, 0, 0, 4, by omega⟩
            · exact ⟨0, 0, 2, 2, by omega⟩
          · obtain ⟨u, x₀, x₁, x₂, hmeq⟩ := ih (m - 7) (by omega) (by omega)
            exact ⟨u + 1, x₀, x₁, x₂, by omega⟩
      obtain ⟨u, x₀, x₁, x₂, hmeq⟩ := hreach n hn
      refine ⟨u, ![x₀, x₁, x₂], ?_⟩
      rw [Fin.sum_univ_three, hg0, hg1, hg2]
      simpa using hmeq
  refine ⟨fun i ↦ by fin_cases i <;> decide, hgcd, h16, ?_⟩
  rw [h16]
  norm_num

/-- Negative witness: `1` is not representable by `b = ![3, 4]`, so the feasibility guard
`¬ IsCoeffsReprNat ![3, 4] 1` excludes `m = 0` from Proposition `\ref{0202}` even though
unguarded `minCoeffSum ![3, 4] 1 = 0`. -/
example : ¬ IsCoeffsReprNat ![3, 4] 1 ∧ minCoeffSum ![3, 4] 1 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [isCoeffsReprNat_iff]
    rintro ⟨x, hx⟩
    rw [Fin.sum_univ_two] at hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx
    omega
  · rw [minCoeffSum_def]
    have h_empty : {s : ℕ | ∃ x : Fin 2 → ℕ, ∑ i, x i * ![3, 4] i = 1 ∧ ∑ i, x i = s} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx _
      rw [Fin.sum_univ_two] at hx
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx
      omega
    rw [h_empty, Nat.sInf_empty]

/-- Positive witness for Theorem `\ref{FNgenusD}`: `⟨4, 5⟩ / 2 = ⟨2, 5⟩` via scaling with
`a = 4, d = 5, p = 2, b = ![1]`. -/
example :
    (numericalQuotient (AddSubmonoid.closure (insert 4 (Set.range fun i : Fin 1 ↦ 5 * ![1] i)))
        2).numericalFrobenius = 3 ∧
      (numericalQuotient (AddSubmonoid.closure (insert 4 (Set.range fun i : Fin 1 ↦ 5 * ![1] i)))
        2).numericalGenus = 2 := by
  have hgcd : Nat.setGcd (insert 4 (Set.range fun i : Fin 1 ↦ 5 * ![1] i)) = 1 := by
    have h4 : Nat.setGcd (insert 4 (Set.range fun i : Fin 1 ↦ 5 * ![1] i)) ∣ 4 :=
      Nat.setGcd_dvd_of_mem (Set.mem_insert 4 (Set.range fun i : Fin 1 ↦ 5 * ![1] i))
    have h5 : Nat.setGcd (insert 4 (Set.range fun i : Fin 1 ↦ 5 * ![1] i)) ∣ 5 :=
      Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem 4 (Set.mem_range_self 0))
    exact Nat.dvd_one.mp (Nat.dvd_sub h5 h4)
  have h1 : AddSubmonoid.closure (insert 4 (Set.range (![1] : Fin 1 → ℕ))) = ⊤ := by
    refine top_unique fun n _ ↦ ?_
    have hmem1 : (1 : ℕ) ∈ AddSubmonoid.closure (insert 4 (Set.range (![1] : Fin 1 → ℕ))) :=
      subset_closure (Set.mem_insert_of_mem 4 (Set.mem_range_self (0 : Fin 1)))
    simpa [smul_eq_mul] using nsmul_mem hmem1 n
  refine ⟨?_, ?_⟩
  · rw [numericalFrobenius_numericalQuotient_closure_mul (by decide) (by decide) (by decide)
      (by decide) (fun i ↦ by fin_cases i; decide) hgcd, h1, numericalQuotient_top,
      numericalFrobenius_top]
    norm_num
  · rw [numericalGenus_numericalQuotient_closure_mul (by decide) (by decide) (by decide)
      (by decide) (fun i ↦ by fin_cases i; decide) hgcd, h1, numericalQuotient_top,
      numericalGenus_top]

end ConcludingRemarkAndWitnesses

end Papers.arxiv_2312_06096
