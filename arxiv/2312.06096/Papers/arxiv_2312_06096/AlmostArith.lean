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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quotients of Numerical Semigroups for Almost Arithmetic Progressions

Formalization of the almost arithmetic progression theorem ( in Sections 1
and 3), the partial solution to Open Problem  (`h = 1`, `p ∣ a`), the worked
example (`a = 84, h = 3, d = 101, k = 4` for `p = 14` and `p = 21`), and the `p = 1` / `h = 1`
Selmer–Roberts–Brauer specialization remarks of Feihu Liu, *On quotients of numerical semigroups
for almost arithmetic progressions*, `arXiv:2312.06096` (`main.tex`).

## Main declarations

- `Papers.arxiv_2312_06096.coprime_of_setGcd_almostArith`,
  `Papers.arxiv_2312_06096.setGcd_almostArith_eq_one_of_coprime`,
  `Papers.arxiv_2312_06096.setGcd_almostArith_eq_one_iff_coprime`: equivalence between
  `gcd(A) = 1` and `a.Coprime d` for `A = (a, h a + d, …, h a + k d)`.
- `Papers.arxiv_2312_06096.isCoeffsReprNat_range_succ`,
  `Papers.arxiv_2312_06096.minCoeffSum_range_succ`,
  `Papers.arxiv_2312_06096.monotone_natQuotientAperyCand_range_succ`: closed-form evaluation
  `O_B(M) = ⌈M / k⌉` for `B = (1, …, k)` and monotonicity of `N_{dr, p}(m)`.
- `Papers.arxiv_2312_06096.aperyElem_numericalQuotient_almostArith`: explicit quotient Apéry
  elements `N_{dr, p} = ⌈r p / k⌉ * (h a / p) + r d` for `r < a / p`.
- `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_almostArith`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_almostArith`: closed formulas for the
  Frobenius number and genus of `⟨a, h a + d, …, h a + k d⟩ / p` when `p ∣ a`.
- `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_arith`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_arith`: partial solution
  (`h = 1`, `p ∣ a`) to Open Problem .
- `Papers.arxiv_2312_06096.numericalFrobenius_almostArith`,
  `Papers.arxiv_2312_06096.numericalGenus_almostArith`,
  `Papers.arxiv_2312_06096.numericalFrobenius_arith`,
  `Papers.arxiv_2312_06096.numericalGenus_arith`: `p = 1` (Selmer) and `p = 1, h = 1`
  (Roberts–Brauer) specializations.
- `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_almostArith_84_14`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_almostArith_84_14`,
  `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_almostArith_84_21`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_almostArith_84_21`: worked examples
  for `a = 84, h = 3, d = 101, k = 4` at `p = 14` and `p = 21`.

## Source correspondence

Specification file: `main.tex` (`arXiv:2312.06096`).

- Section 1 (, `lines 152–156, 175`):
  `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_arith`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_arith`.
- Sections 1 and 3 (, `lines 168–173, 313–334`):
  `Papers.arxiv_2312_06096.minCoeffSum_range_succ`,
  `Papers.arxiv_2312_06096.monotone_natQuotientAperyCand_range_succ`,
  `Papers.arxiv_2312_06096.aperyElem_numericalQuotient_almostArith`,
  `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_almostArith`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_almostArith`.
- Section 3 (Example, `line 337`):
  `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_almostArith_84_14`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_almostArith_84_14`,
  `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_almostArith_84_21`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_almostArith_84_21`.
- Section 3 (Selmer–Roberts–Brauer specializations, `line 343`):
  `Papers.arxiv_2312_06096.numericalFrobenius_almostArith`,
  `Papers.arxiv_2312_06096.numericalGenus_almostArith`,
  `Papers.arxiv_2312_06096.numericalFrobenius_arith`,
  `Papers.arxiv_2312_06096.numericalGenus_arith`.

## Formalization Notes

Minor typographical note at `main.tex:337`: the worked example sets `p = 14` and computes the
values `823` and `412` (which match `⟨A⟩ / 14`), while printing `\langle A\rangle / 21` in the
display formula before treating `p = 21` (`491` and `249`) in the next sentence.
-/

public section

namespace Papers.arxiv_2312_06096

open AddSubmonoid

section GcdAndMinCoeffSum

/-- If `insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1))` has gcd `1`, then
`a.Coprime d`. -/
theorem coprime_of_setGcd_almostArith {k a h d : ℕ}
    (hgcd : Nat.setGcd (insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1))) = 1) :
    a.Coprime d := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hc : a.gcd d ∣
      Nat.setGcd (insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1))) := by
    rw [Nat.dvd_setGcd_iff]
    rintro m (hm | ⟨i, rfl⟩)
    · exact hm ▸ Nat.gcd_dvd_left a d
    · exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a d) _)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a d) _)
  rw [hgcd] at hc
  exact Nat.dvd_one.mp hc

/-- Conversely, when `1 ≤ k` and `a.Coprime d`, the almost arithmetic progression generators
`insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1))` have gcd `1`. -/
theorem setGcd_almostArith_eq_one_of_coprime {k a h d : ℕ} (hk : 1 ≤ k) (had : a.Coprime d) :
    Nat.setGcd (insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1))) = 1 := by
  set g := Nat.setGcd (insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1)))
  have hga : g ∣ a := Nat.setGcd_dvd_of_mem (Set.mem_insert a _)
  have hg1_raw : g ∣ h * a + d * ((⟨0, hk⟩ : Fin k).1 + 1) :=
    Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem a (Set.mem_range_self (⟨0, hk⟩ : Fin k)))
  have hg1 : g ∣ h * a + d := by simpa using hg1_raw
  have hgd : g ∣ d := (Nat.dvd_add_right (dvd_mul_of_dvd_right hga h)).mp hg1
  exact Nat.dvd_one.mp (had.gcd_eq_one ▸ Nat.dvd_gcd hga hgd)

/-- Equivalence between `Nat.setGcd = 1` for `A = (a, h a + d, …, h a + k d)` and
`a.Coprime d` when `1 ≤ k`. -/
theorem setGcd_almostArith_eq_one_iff_coprime {k a h d : ℕ} (hk : 1 ≤ k) :
    Nat.setGcd (insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1))) = 1 ↔ a.Coprime d :=
  ⟨coprime_of_setGcd_almostArith, setGcd_almostArith_eq_one_of_coprime hk⟩

/-- Every natural number `M` is representable by `b i = i.1 + 1` whenever `1 ≤ k`. -/
theorem isCoeffsReprNat_range_succ {k : ℕ} (hk : 1 ≤ k) (M : ℕ) :
    IsCoeffsReprNat (fun i : Fin k ↦ i.1 + 1) M := by
  rw [isCoeffsReprNat_iff]
  refine ⟨Pi.single ⟨0, hk⟩ M, ?_⟩
  simp [Pi.single_apply]

/-- Minimum coefficient sum `O_B(M) = ⌈M / k⌉ = (M + k - 1) / k` for `B = (1, 2, …, k)` when
`1 ≤ k`. -/
theorem minCoeffSum_range_succ {k : ℕ} (hk : 1 ≤ k) (M : ℕ) :
    minCoeffSum (fun i : Fin k ↦ i.1 + 1) M = (M + k - 1) / k := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [minCoeffSum_zero, zero_add, Nat.div_eq_of_lt (by omega)]
  · rw [minCoeffSum_eq_iff (isCoeffsReprNat_range_succ hk M)]
    let s : ℕ := (M - 1) / k
    let t : ℕ := (M - 1) % k + 1
    have ht_ge : 1 ≤ t := by omega
    have ht_le : t ≤ k := by
      have hmod : (M - 1) % k < k := Nat.mod_lt (M - 1) hk
      omega
    have hdiv : s * k + (M - 1) % k = M - 1 := by
      simpa [s, mul_comm] using Nat.div_add_mod (M - 1) k
    have hM_eq : s * k + t = M := by
      dsimp [t]
      omega
    have hceil_eq : (M + k - 1) / k = s + 1 := by
      have hnum : M + k - 1 = (M - 1) % k + (s + 1) * k := by
        rw [add_mul, one_mul]
        omega
      rw [hnum, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (Nat.mod_lt _ hk), zero_add]
    rw [hceil_eq]
    constructor
    · let k' : Fin k := ⟨k - 1, by omega⟩
      let t' : Fin k := ⟨t - 1, by omega⟩
      let x : Fin k → ℕ := fun i ↦ (if i = k' then s else 0) + (if i = t' then 1 else 0)
      refine ⟨x, ?_, ?_⟩
      · have hmul : ∀ i : Fin k, x i * (i.1 + 1) =
            (if i = k' then s * (i.1 + 1) else 0) + (if i = t' then 1 * (i.1 + 1) else 0) := by
          intro i
          dsimp [x]
          split_ifs <;> ring
        simp_rw [hmul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hk'_val : k'.1 + 1 = k := by dsimp [k']; omega
        have ht'_val : t'.1 + 1 = t := by dsimp [t']; omega
        rw [hk'_val, ht'_val, one_mul, hM_eq]
      · simp [x, Finset.sum_add_distrib]
    · intro y hy
      have hle_sum : M ≤ (∑ i : Fin k, y i) * k := by
        calc
          M = ∑ i : Fin k, y i * (i.1 + 1) := hy.symm
          _ ≤ ∑ i : Fin k, y i * k :=
            Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (by omega)
          _ = (∑ i : Fin k, y i) * k := (Finset.sum_mul Finset.univ y k).symm
      by_contra! hlt
      have hmul_le : (∑ i : Fin k, y i) * k ≤ s * k := Nat.mul_le_mul_right k (by omega)
      omega

/-- Monotonicity of `m ↦ natQuotientAperyCand a h d p (fun i : Fin k ↦ i.1 + 1) r m` when
`1 ≤ k`. -/
theorem monotone_natQuotientAperyCand_range_succ {a h d p r k : ℕ} (hk : 1 ≤ k) :
    Monotone (natQuotientAperyCand a h d p (fun i : Fin k ↦ i.1 + 1) r) := by
  intro m₁ m₂ hm
  rw [natQuotientAperyCand_eq, natQuotientAperyCand_eq,
    minCoeffSum_range_succ hk, minCoeffSum_range_succ hk]
  refine Nat.add_le_add ?_ ?_
  · refine Nat.mul_le_mul_right _ (Nat.div_le_div_right ?_)
    have hmul : m₁ * a + r * p ≤ m₂ * a + r * p :=
      Nat.add_le_add_right (Nat.mul_le_mul_right a hm) _
    omega
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _)

end GcdAndMinCoeffSum

section AlmostArithQuotient

/-- Explicit Apéry-set elements for `⟨a, h a + d, …, h a + k d⟩ / p` when `p ∣ a`:
`N_{dr, p} = ⌈r p / k⌉ * (h a / p) + r d` for `0 ≤ r < a / p`. -/
theorem aperyElem_numericalQuotient_almostArith {k a h d p r : ℕ}
    (ha : 0 < a) (hh : 0 < h) (hd : 0 < d) (hk : 1 ≤ k) (hp : 0 < p) (hpa : p ∣ a)
    (hgcd : Nat.setGcd (insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1))) = 1)
    (hr : r < a / p) :
    aperyElem (numericalQuotient
          (AddSubmonoid.closure (insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1)))) p)
        (a / p) (d * r) =
      (r * p + k - 1) / k * (h * a / p) + r * d := by
  have hpos : ∀ i : Fin k, 0 < h * a + d * (i.1 + 1) := fun i ↦
    add_pos (Nat.mul_pos hh ha) (Nat.mul_pos hd (Nat.succ_pos i.1))
  have hm₀ : IsCoeffsReprNat (fun i : Fin k ↦ i.1 + 1) (0 * a + r * p) :=
    isCoeffsReprNat_range_succ hk _
  have hmin : ∀ m : ℕ, IsCoeffsReprNat (fun i : Fin k ↦ i.1 + 1) (m * a + r * p) →
      natQuotientAperyCand a h d p (fun i : Fin k ↦ i.1 + 1) r 0 ≤
        natQuotientAperyCand a h d p (fun i : Fin k ↦ i.1 + 1) r m :=
    fun m _ ↦ monotone_natQuotientAperyCand_range_succ hk (Nat.zero_le m)
  rw [aperyElem_numericalQuotient_eq_of_isLeast ha hp hpa hpos hgcd hr hm₀ hmin,
    natQuotientAperyCand_eq, minCoeffSum_range_succ hk]
  simp only [zero_mul, zero_add]

/-- **Frobenius number of quotients of almost arithmetic progressions**:
for `0 < a, h, d, p`, `1 ≤ k ≤ a - 1`, `p ∣ a`, and `gcd(a, h a + d, …, h a + k d) = 1`,
`F(⟨a, h a + d, …, h a + k d⟩ / p) = ⌈(a - p) / k⌉ * (h a / p) + a * (d - 1) / p - d`. -/
theorem numericalFrobenius_numericalQuotient_almostArith {k a h d p : ℕ}
    (ha : 0 < a) (hh : 0 < h) (hd : 0 < d) (hk : 1 ≤ k) (hka : k ≤ a - 1)
    (hp : 0 < p) (hpa : p ∣ a)
    (hgcd : Nat.setGcd (insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1))) = 1) :
    (numericalQuotient
        (AddSubmonoid.closure (insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1))))
        p).numericalFrobenius =
      (((a - p + k - 1) / k : ℕ) : ℤ) * ((h * a / p : ℕ) : ℤ) +
        ((a * (d - 1) / p : ℕ) : ℤ) - d := by
  let S := numericalQuotient
    (AddSubmonoid.closure (insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1)))) p
  have had : a.Coprime d := coprime_of_setGcd_almostArith hgcd
  have hS : S.IsNumericalSemigroup :=
    isNumericalSemigroup_numericalQuotient ((isNumericalSemigroup_closure_iff _).mpr hgcd) p
  have ha1 : 1 < a := Nat.sub_pos_iff_lt.mp (lt_of_lt_of_le hk hka)
  have hap_pos : 0 < a / p := Nat.div_pos (Nat.le_of_dvd (lt_trans one_pos ha1) hpa) hp
  have hap_mem : a / p ∈ S := by
    rw [mem_numericalQuotient_iff, Nat.mul_div_cancel' hpa]
    exact subset_closure (Set.mem_insert a _)
  have hap_cop_d : (a / p).Coprime d := had.coprime_dvd_left (Nat.div_dvd_of_dvd hpa)
  rw [numericalFrobenius_eq_sup_aperyElem_mul hS hap_mem hap_pos hap_cop_d]
  have hlast_lt : a / p - 1 < a / p := Nat.sub_lt hap_pos one_pos
  have hsup_eq :
      (Finset.range (a / p)).sup (fun r ↦ aperyElem S (a / p) (d * r)) =
        aperyElem S (a / p) (d * (a / p - 1)) := by
    apply le_antisymm
    · refine Finset.sup_le fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [aperyElem_numericalQuotient_almostArith ha hh hd hk hp hpa hgcd hr,
        aperyElem_numericalQuotient_almostArith ha hh hd hk hp hpa hgcd hlast_lt]
      refine Nat.add_le_add ?_ (Nat.mul_le_mul_right d (by omega))
      refine Nat.mul_le_mul_right _ (Nat.div_le_div_right ?_)
      have hmul : r * p ≤ (a / p - 1) * p := Nat.mul_le_mul_right p (by omega)
      omega
    · exact Finset.le_sup (f := fun r ↦ aperyElem S (a / p) (d * r))
        (Finset.mem_range.mpr hlast_lt)
  rw [hsup_eq, aperyElem_numericalQuotient_almostArith ha hh hd hk hp hpa hgcd hlast_lt]
  have hmul_sub : (a / p - 1) * p = a - p := by
    rw [Nat.sub_mul, one_mul, Nat.div_mul_cancel hpa]
  have hdiv_eq : a * (d - 1) / p = (a / p) * (d - 1) := by
    obtain ⟨q, rfl⟩ := hpa
    rw [mul_assoc, Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp]
  rw [hmul_sub, hdiv_eq]
  push_cast [hap_pos, hd]
  ring

/-- **Genus of quotients of almost arithmetic progressions**:
for `0 < a, h, d, p`, `1 ≤ k ≤ a - 1`, `p ∣ a`, and `gcd(a, h a + d, …, h a + k d) = 1`,
`g(⟨a, h a + d, …, h a + k d⟩ / p) =`
`h * ∑ r ∈ Ico 1 (a / p), ⌈r p / k⌉ + (a - p) * (d - 1) / (2 * p)`. -/
theorem numericalGenus_numericalQuotient_almostArith {k a h d p : ℕ}
    (ha : 0 < a) (hh : 0 < h) (hd : 0 < d) (hk : 1 ≤ k) (hka : k ≤ a - 1)
    (hp : 0 < p) (hpa : p ∣ a)
    (hgcd : Nat.setGcd (insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1))) = 1) :
    (numericalQuotient
        (AddSubmonoid.closure (insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1))))
        p).numericalGenus =
      h * ∑ r ∈ Finset.Ico 1 (a / p), (r * p + k - 1) / k + (a - p) * (d - 1) / (2 * p) := by
  let S := numericalQuotient
    (AddSubmonoid.closure (insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1)))) p
  have had : a.Coprime d := coprime_of_setGcd_almostArith hgcd
  have hS : S.IsNumericalSemigroup :=
    isNumericalSemigroup_numericalQuotient ((isNumericalSemigroup_closure_iff _).mpr hgcd) p
  have ha1 : 1 < a := Nat.sub_pos_iff_lt.mp (lt_of_lt_of_le hk hka)
  have hpa_le : p ≤ a := Nat.le_of_dvd (lt_trans one_pos ha1) hpa
  have hap_pos : 0 < a / p := Nat.div_pos hpa_le hp
  have hap_mem : a / p ∈ S := by
    rw [mem_numericalQuotient_iff, Nat.mul_div_cancel' hpa]
    exact subset_closure (Set.mem_insert a _)
  have hap_cop_d : (a / p).Coprime d := had.coprime_dvd_left (Nat.div_dvd_of_dvd hpa)
  have hrat := numericalGenus_cast_rat_eq_aperyElem_mul hS hap_mem hap_pos hap_cop_d
  have hha_eq : h * a / p = h * (a / p) := Nat.mul_div_assoc h hpa
  have hsum :
      ∑ r ∈ Finset.Ico 1 (a / p), (aperyElem S (a / p) (d * r) : ℚ) =
        (h : ℚ) * ((a / p : ℕ) : ℚ) *
          (∑ r ∈ Finset.Ico 1 (a / p), (((r * p + k - 1) / k : ℕ) : ℚ)) +
          (d : ℚ) * ∑ r ∈ Finset.Ico 1 (a / p), (r : ℚ) := by
    have hterm :
        ∑ r ∈ Finset.Ico 1 (a / p), (aperyElem S (a / p) (d * r) : ℚ) =
          ∑ r ∈ Finset.Ico 1 (a / p),
            ((h : ℚ) * ((a / p : ℕ) : ℚ) * (((r * p + k - 1) / k : ℕ) : ℚ) +
              (d : ℚ) * (r : ℚ)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      rw [aperyElem_numericalQuotient_almostArith ha hh hd hk hp hpa hgcd hr.2, hha_eq]
      push_cast
      ring
    rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_id :
      ∑ r ∈ Finset.Ico 1 (a / p), (r : ℚ) =
        ((a / p : ℕ) : ℚ) * (((a / p : ℕ) : ℚ) - 1) / 2 := by
    have hnat : 2 * ∑ r ∈ Finset.Ico 1 (a / p), r = (a / p) * (a / p - 1) := by
      have hsplit : ∑ r ∈ Finset.range (a / p), r = ∑ r ∈ Finset.Ico 1 (a / p), r := by
        rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hap_pos, zero_add]
      rw [← hsplit, mul_comm 2 _, Finset.sum_range_id_mul_two (a / p)]
    have hq : ((2 * ∑ r ∈ Finset.Ico 1 (a / p), r : ℕ) : ℚ) =
        (((a / p) * (a / p - 1) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast [hap_pos] at hq
    linarith
  have hdvd_2p : 2 * p ∣ (a - p) * (d - 1) := two_mul_dvd_sub_mul_sub_one hpa had
  have hdiv_cast : (((a - p) * (d - 1) / (2 * p) : ℕ) : ℚ) =
      ((a : ℚ) - (p : ℚ)) * ((d : ℚ) - 1) / (2 * (p : ℚ)) := by
    rw [Nat.cast_div hdvd_2p (by positivity)]
    push_cast [hpa_le, hd]
    rfl
  have hpa_q : ((a / p : ℕ) : ℚ) = (a : ℚ) / (p : ℚ) := by
    rw [Nat.cast_div hpa (Nat.cast_ne_zero.mpr hp.ne')]
  have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hap_q0 : ((a / p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hap_pos.ne'
  have hrat_eq :
      (S.numericalGenus : ℚ) =
        ((h * ∑ r ∈ Finset.Ico 1 (a / p), (r * p + k - 1) / k +
          (a - p) * (d - 1) / (2 * p) : ℕ) : ℚ) := by
    push_cast
    rw [hrat, hsum, hsum_id, hdiv_cast]
    field_simp
    rw [hpa_q]
    field_simp
    ring
  exact_mod_cast hrat_eq

end AlmostArithQuotient

section OpenProbAndSpecializations

/-- Partial solution to Open Problem  (`h = 1`, `p ∣ a`), Frobenius number:
for `0 < a, d, p`, `a.Coprime d`, `3 ≤ k ≤ a - 2`, and `p ∣ a`,
`F(⟨a, a + d, …, a + k d⟩ / p) = ⌈(a - p) / k⌉ * (a / p) + a * (d - 1) / p - d`. -/
theorem numericalFrobenius_numericalQuotient_arith {k a d p : ℕ}
    (ha : 0 < a) (hd : 0 < d) (had : a.Coprime d) (hk : 3 ≤ k) (hka : k ≤ a - 2)
    (hp : 0 < p) (hpa : p ∣ a) :
    (numericalQuotient
        (AddSubmonoid.closure (insert a (Set.range fun i : Fin k ↦ a + d * (i.1 + 1))))
        p).numericalFrobenius =
      (((a - p + k - 1) / k : ℕ) : ℤ) * ((a / p : ℕ) : ℤ) +
        ((a * (d - 1) / p : ℕ) : ℤ) - d := by
  have hk1 : 1 ≤ k := by omega
  have hka1 : k ≤ a - 1 := by omega
  have hgcd := setGcd_almostArith_eq_one_of_coprime (h := 1) hk1 had
  have hfun : (fun i : Fin k ↦ a + d * (i.1 + 1)) = fun i : Fin k ↦ 1 * a + d * (i.1 + 1) :=
    funext fun i ↦ by rw [one_mul]
  rw [hfun]
  simpa using numericalFrobenius_numericalQuotient_almostArith
    ha one_pos hd hk1 hka1 hp hpa hgcd

/-- Partial solution to Open Problem  (`h = 1`, `p ∣ a`), genus:
for `0 < a, d, p`, `a.Coprime d`, `3 ≤ k ≤ a - 2`, and `p ∣ a`,
`g(⟨a, a + d, …, a + k d⟩ / p) = ∑ r ∈ Ico 1 (a / p), ⌈r p / k⌉ + (a - p) * (d - 1) / (2 * p)`.
-/
theorem numericalGenus_numericalQuotient_arith {k a d p : ℕ}
    (ha : 0 < a) (hd : 0 < d) (had : a.Coprime d) (hk : 3 ≤ k) (hka : k ≤ a - 2)
    (hp : 0 < p) (hpa : p ∣ a) :
    (numericalQuotient
        (AddSubmonoid.closure (insert a (Set.range fun i : Fin k ↦ a + d * (i.1 + 1))))
        p).numericalGenus =
      ∑ r ∈ Finset.Ico 1 (a / p), (r * p + k - 1) / k + (a - p) * (d - 1) / (2 * p) := by
  have hk1 : 1 ≤ k := by omega
  have hka1 : k ≤ a - 1 := by omega
  have hgcd := setGcd_almostArith_eq_one_of_coprime (h := 1) hk1 had
  have hfun : (fun i : Fin k ↦ a + d * (i.1 + 1)) = fun i : Fin k ↦ 1 * a + d * (i.1 + 1) :=
    funext fun i ↦ by rw [one_mul]
  rw [hfun]
  simpa using numericalGenus_numericalQuotient_almostArith
    ha one_pos hd hk1 hka1 hp hpa hgcd

/-- **Selmer's Frobenius formula** (`p = 1` specialization of ):
for `0 < a, h, d`, `1 ≤ k ≤ a - 1`, and `gcd(a, h a + d, …, h a + k d) = 1`,
`F(⟨a, h a + d, …, h a + k d⟩) = ⌈(a - 1) / k⌉ * (h a) + a * (d - 1) - d`. -/
theorem numericalFrobenius_almostArith {k a h d : ℕ}
    (ha : 0 < a) (hh : 0 < h) (hd : 0 < d) (hk : 1 ≤ k) (hka : k ≤ a - 1)
    (hgcd : Nat.setGcd (insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1))) = 1) :
    (AddSubmonoid.closure
        (insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1)))).numericalFrobenius =
      (((a - 1 + k - 1) / k : ℕ) : ℤ) * ((h : ℤ) * a) + (a : ℤ) * (d - 1) - d := by
  have hF := numericalFrobenius_numericalQuotient_almostArith
    ha hh hd hk hka one_pos (one_dvd a) hgcd
  rw [numericalQuotient_one] at hF
  simpa [Nat.cast_sub hd] using hF

/-- **Selmer's genus formula** (`p = 1` specialization of ):
for `0 < a, h, d`, `1 ≤ k ≤ a - 1`, and `gcd(a, h a + d, …, h a + k d) = 1`,
`g(⟨a, h a + d, …, h a + k d⟩) = h * ∑ r ∈ Ico 1 a, ⌈r / k⌉ + (a - 1) * (d - 1) / 2`. -/
theorem numericalGenus_almostArith {k a h d : ℕ}
    (ha : 0 < a) (hh : 0 < h) (hd : 0 < d) (hk : 1 ≤ k) (hka : k ≤ a - 1)
    (hgcd : Nat.setGcd (insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1))) = 1) :
    (AddSubmonoid.closure
        (insert a (Set.range fun i : Fin k ↦ h * a + d * (i.1 + 1)))).numericalGenus =
      h * ∑ r ∈ Finset.Ico 1 a, (r + k - 1) / k + (a - 1) * (d - 1) / 2 := by
  have hg := numericalGenus_numericalQuotient_almostArith
    ha hh hd hk hka one_pos (one_dvd a) hgcd
  rw [numericalQuotient_one] at hg
  simpa using hg

/-- **Roberts–Brauer Frobenius formula** (`p = 1, h = 1` specialization of ):
for `0 < a, d`, `a.Coprime d`, and `1 ≤ k ≤ a - 1`,
`F(⟨a, a + d, …, a + k d⟩) = ⌈(a - 1) / k⌉ * a + a * (d - 1) - d`. -/
theorem numericalFrobenius_arith {k a d : ℕ}
    (ha : 0 < a) (hd : 0 < d) (had : a.Coprime d) (hk : 1 ≤ k) (hka : k ≤ a - 1) :
    (AddSubmonoid.closure
        (insert a (Set.range fun i : Fin k ↦ a + d * (i.1 + 1)))).numericalFrobenius =
      (((a - 1 + k - 1) / k : ℕ) : ℤ) * a + (a : ℤ) * (d - 1) - d := by
  have hgcd := setGcd_almostArith_eq_one_of_coprime (h := 1) hk had
  have hfun : (fun i : Fin k ↦ a + d * (i.1 + 1)) = fun i : Fin k ↦ 1 * a + d * (i.1 + 1) :=
    funext fun i ↦ by rw [one_mul]
  rw [hfun]
  simpa using numericalFrobenius_almostArith ha one_pos hd hk hka hgcd

/-- **Roberts–Brauer genus formula** (`p = 1, h = 1` specialization of ):
for `0 < a, d`, `a.Coprime d`, and `1 ≤ k ≤ a - 1`,
`g(⟨a, a + d, …, a + k d⟩) = ∑ r ∈ Ico 1 a, ⌈r / k⌉ + (a - 1) * (d - 1) / 2`. -/
theorem numericalGenus_arith {k a d : ℕ}
    (ha : 0 < a) (hd : 0 < d) (had : a.Coprime d) (hk : 1 ≤ k) (hka : k ≤ a - 1) :
    (AddSubmonoid.closure
        (insert a (Set.range fun i : Fin k ↦ a + d * (i.1 + 1)))).numericalGenus =
      ∑ r ∈ Finset.Ico 1 a, (r + k - 1) / k + (a - 1) * (d - 1) / 2 := by
  have hgcd := setGcd_almostArith_eq_one_of_coprime (h := 1) hk had
  have hfun : (fun i : Fin k ↦ a + d * (i.1 + 1)) = fun i : Fin k ↦ 1 * a + d * (i.1 + 1) :=
    funext fun i ↦ by rw [one_mul]
  rw [hfun]
  simpa using numericalGenus_almostArith ha one_pos hd hk hka hgcd

end OpenProbAndSpecializations

section ExamplesAndWitnesses

private lemma setGcd_almostArith_84_101 :
    Nat.setGcd (insert 84 (Set.range fun i : Fin 4 ↦ 3 * 84 + 101 * (i.1 + 1))) = 1 :=
  setGcd_almostArith_eq_one_of_coprime (by decide) (by decide)

/-- Worked example (`line 337`, `p = 14`): for `A = (84, 353, 454, 555, 656)`,
`F(⟨A⟩ / 14) = 823`. -/
theorem numericalFrobenius_numericalQuotient_almostArith_84_14 :
    (numericalQuotient
        (AddSubmonoid.closure (insert 84 (Set.range fun i : Fin 4 ↦ 3 * 84 + 101 * (i.1 + 1))))
        14).numericalFrobenius = 823 := by
  rw [numericalFrobenius_numericalQuotient_almostArith (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) setGcd_almostArith_84_101]
  norm_num

/-- Worked example (`line 337`, `p = 14`): for `A = (84, 353, 454, 555, 656)`,
`g(⟨A⟩ / 14) = 412`. -/
theorem numericalGenus_numericalQuotient_almostArith_84_14 :
    (numericalQuotient
        (AddSubmonoid.closure (insert 84 (Set.range fun i : Fin 4 ↦ 3 * 84 + 101 * (i.1 + 1))))
        14).numericalGenus = 412 := by
  rw [numericalGenus_numericalQuotient_almostArith (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) setGcd_almostArith_84_101]
  decide

/-- Worked example (`line 337`, `p = 21`): for `A = (84, 353, 454, 555, 656)`,
`F(⟨A⟩ / 21) = 491`. -/
theorem numericalFrobenius_numericalQuotient_almostArith_84_21 :
    (numericalQuotient
        (AddSubmonoid.closure (insert 84 (Set.range fun i : Fin 4 ↦ 3 * 84 + 101 * (i.1 + 1))))
        21).numericalFrobenius = 491 := by
  rw [numericalFrobenius_numericalQuotient_almostArith (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) setGcd_almostArith_84_101]
  norm_num

/-- Worked example (`line 337`, `p = 21`): for `A = (84, 353, 454, 555, 656)`,
`g(⟨A⟩ / 21) = 249`. -/
theorem numericalGenus_numericalQuotient_almostArith_84_21 :
    (numericalQuotient
        (AddSubmonoid.closure (insert 84 (Set.range fun i : Fin 4 ↦ 3 * 84 + 101 * (i.1 + 1))))
        21).numericalGenus = 249 := by
  rw [numericalGenus_numericalQuotient_almostArith (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) setGcd_almostArith_84_101]
  decide

/-- Concrete check of the generator values `A = (84, 353, 454, 555, 656)` for
`a = 84, h = 3, d = 101, k = 4`. -/
example :
    insert 84 (Set.range fun i : Fin 4 ↦ 3 * 84 + 101 * (i.1 + 1)) =
      ({84, 353, 454, 555, 656} : Set ℕ) := by
  ext n
  simp only [Set.mem_insert_iff, Set.mem_range, Fin.exists_fin_succ, Fin.isValue,
    Fin.val_zero, zero_add, mul_one, Fin.val_succ, IsEmpty.exists_iff, or_false,
    Set.mem_singleton_iff]
  omega

/-- Positive witness for the Open Problem (`h = 1`) partial solution:
`a = 6, d = 5, k = 3, p = 2` (`⟨6, 11, 16, 21⟩ / 2 = ⟨3, 8, 11⟩` has `F = 13` and `g = 7`). -/
example :
    (numericalQuotient
        (AddSubmonoid.closure (insert 6 (Set.range fun i : Fin 3 ↦ 6 + 5 * (i.1 + 1))))
        2).numericalFrobenius = 13 ∧
      (numericalQuotient
          (AddSubmonoid.closure (insert 6 (Set.range fun i : Fin 3 ↦ 6 + 5 * (i.1 + 1))))
          2).numericalGenus = 7 := by
  refine ⟨?_, ?_⟩
  · rw [numericalFrobenius_numericalQuotient_arith (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    norm_num
  · rw [numericalGenus_numericalQuotient_arith (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide

/-- Positive witness for the Roberts–Brauer (`p = 1, h = 1`) specialization:
`⟨4, 7, 10⟩` (`a = 4, d = 3, k = 2`) has `F = 13` and `g = 7`. -/
example :
    (AddSubmonoid.closure
        (insert 4 (Set.range fun i : Fin 2 ↦ 4 + 3 * (i.1 + 1)))).numericalFrobenius = 13 ∧
      (AddSubmonoid.closure
          (insert 4 (Set.range fun i : Fin 2 ↦ 4 + 3 * (i.1 + 1)))).numericalGenus = 7 := by
  refine ⟨?_, ?_⟩
  · rw [numericalFrobenius_arith (by decide) (by decide) (by decide) (by decide) (by decide)]
    norm_num
  · rw [numericalGenus_arith (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide

/-- Sharpness witness for `p ∣ a`: when `a = 4, h = 1, d = 1, k = 1, p = 3` (`3 ∤ 4`),
`⟨4, 5⟩ / 3` has `F = 2 ≠ 0` (the value obtained by substituting into the `p ∣ a` formula). -/
example :
    (numericalQuotient
        (AddSubmonoid.closure (insert 4 (Set.range fun i : Fin 1 ↦ 1 * 4 + 1 * (i.1 + 1))))
        3).numericalFrobenius = 2 ∧
      (numericalQuotient
          (AddSubmonoid.closure (insert 4 (Set.range fun i : Fin 1 ↦ 1 * 4 + 1 * (i.1 + 1))))
          3).numericalFrobenius ≠
        (((4 - 3 + 1 - 1) / 1 : ℕ) : ℤ) * ((1 * 4 / 3 : ℕ) : ℤ) +
          ((4 * (1 - 1) / 3 : ℕ) : ℤ) - 1 := by
  have hF :
      (numericalQuotient
          (AddSubmonoid.closure (insert 4 (Set.range fun i : Fin 1 ↦ 1 * 4 + 1 * (i.1 + 1))))
          3).numericalFrobenius = 2 := by
    apply (numericalFrobenius_eq_natCast_iff _ 2).mpr
    constructor
    · rw [mem_numericalQuotient_iff, mem_closure_insert_range_iff]
      rintro ⟨u, x, hx⟩
      rw [Fin.sum_univ_one] at hx
      omega
    · intro n hn
      rw [mem_numericalQuotient_iff, mem_closure_insert_range_iff]
      have hreach : ∀ m ≥ 3, ∃ u : ℕ, ∃ x : Fin 1 → ℕ, 3 * m = u * 4 + ∑ i, x i * 5 := by
        intro m hm
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          rcases le_or_gt m 6 with hm6 | hm6
          · interval_cases m
            · exact ⟨1, ![1], by simp⟩
            · exact ⟨3, ![0], by simp⟩
            · exact ⟨0, ![3], by simp⟩
            · exact ⟨2, ![2], by simp⟩
          · obtain ⟨u, x, hmeq⟩ := ih (m - 4) (by omega) (by omega)
            exact ⟨u + 3, x, by omega⟩
      obtain ⟨u, x, hx⟩ := hreach n hn
      refine ⟨u, x, ?_⟩
      simpa using hx
  refine ⟨hF, ?_⟩
  rw [hF]
  norm_num

end ExamplesAndWitnesses

end Papers.arxiv_2312_06096
