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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quotients of Numerical Semigroups for Odd-Term Almost Arithmetic Progressions

Formalization of Section 1 and Section 3 ( and the worked example on line
445) of Feihu Liu, *On quotients of numerical semigroups for almost arithmetic progressions*,
`arXiv:2312.06096` (`main.tex`).

## Main declarations

- `Papers.arxiv_2312_06096.isCoeffsReprNat_odd_terms`,
  `Papers.arxiv_2312_06096.minCoeffSum_odd_terms`,
  `Papers.arxiv_2312_06096.minCoeffSum_odd_terms_of_pos`,
  `Papers.arxiv_2312_06096.natQuotientAperyCand_odd_terms_mono`: representability, parity-split
  coefficient-sum evaluation `O_B(M)`, and monotonicity of `N_{dr, p}(m)` for
  `B = (1, 3, …, 2k + 1)`.
- `Papers.arxiv_2312_06096.aperyElem_numericalQuotient_odd_terms`: explicit Apéry elements
  `N_{dr, p}` of `⟨a, h a + d, h a + 3 d, …, h a + (2k + 1) d⟩ / p` for `r < a / p`.
- `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_odd_terms_eq_div`,
  `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_odd_terms`: Frobenius number
  formula when `p ∣ a` and `a - p = (2k + 1) s' + t'` with `Even t'`.
- `Papers.arxiv_2312_06096.example_numericalQuotient_odd_terms`: concrete worked example for
  `a = 33, h = 4, d = 5, k = 2, p = 11` (`line 445`).

## Source correspondence

Specification file: `main.tex` (`arXiv:2312.06096`).

- Section 1 / Section 3 (, `lines 204–208, 419–441`):
  `Papers.arxiv_2312_06096.minCoeffSum_odd_terms`,
  `Papers.arxiv_2312_06096.aperyElem_numericalQuotient_odd_terms`,
  `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_odd_terms_eq_div`,
  `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_odd_terms`.
- Section 3 (`Example`, `lines 444–446`):
  `Papers.arxiv_2312_06096.example_numericalQuotient_odd_terms`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_06096

open AddSubmonoid

section OddTerms

/-- Every natural number `M` is representable by `fun i : Fin (k + 1) ↦ 2 * i.1 + 1` since the
`i = 0` coefficient is `1`. -/
theorem isCoeffsReprNat_odd_terms (k M : ℕ) :
    IsCoeffsReprNat (fun i : Fin (k + 1) ↦ 2 * i.1 + 1) M := by
  rw [isCoeffsReprNat_iff]
  refine ⟨Pi.single 0 M, ?_⟩
  simp [Pi.single_apply]

/-- Minimum coefficient sum `O_B(M)` for odd coefficients `b i = 2 * i + 1` (`0 ≤ i ≤ k`):
for `M = (2 * k + 1) * s + t` with `1 ≤ t ≤ 2 * k + 1`, `O_B(M) = s + 1` when `t` is odd and
`O_B(M) = s + 2` when `t` is even. -/
theorem minCoeffSum_odd_terms {k M s t : ℕ}
    (hM : M = (2 * k + 1) * s + t) (ht_lo : 1 ≤ t) (ht_hi : t ≤ 2 * k + 1) :
    minCoeffSum (fun i : Fin (k + 1) ↦ 2 * i.1 + 1) M =
      if Odd t then s + 1 else s + 2 := by
  let b : Fin (k + 1) → ℕ := fun i ↦ 2 * i.1 + 1
  have hsingle_b : ∀ (i₀ : Fin (k + 1)) (c : ℕ),
      ∑ i, (Pi.single i₀ c : Fin (k + 1) → ℕ) i * b i = c * b i₀ := by
    intro i₀ c
    simp [Pi.single_apply, ite_mul, zero_mul]
  have hsingle_id : ∀ (i₀ : Fin (k + 1)) (c : ℕ),
      ∑ i : Fin (k + 1), (Pi.single i₀ c : Fin (k + 1) → ℕ) i = c := by
    intro i₀ c
    simp [Pi.single_apply]
  have hge_s1 : ∀ x : Fin (k + 1) → ℕ, ∑ i, x i * b i = M → s + 1 ≤ ∑ i, x i := by
    intro x hx
    have hle : M ≤ (∑ i, x i) * (2 * k + 1) := by
      calc
        M = ∑ i, x i * b i := hx.symm
        _ ≤ ∑ i, x i * (2 * k + 1) := by
          refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (x i) ?_
          have hi : i.1 ≤ k := Nat.lt_succ_iff.mp i.2
          dsimp only [b]
          omega
        _ = (∑ i, x i) * (2 * k + 1) := (Finset.sum_mul Finset.univ x (2 * k + 1)).symm
    have hlt : s * (2 * k + 1) < (∑ i, x i) * (2 * k + 1) := by
      calc
        s * (2 * k + 1) = (2 * k + 1) * s := mul_comm _ _
        _ < (2 * k + 1) * s + t := by omega
        _ = M := hM.symm
        _ ≤ (∑ i, x i) * (2 * k + 1) := hle
    exact Nat.lt_of_mul_lt_mul_right hlt
  split_ifs with ht_odd
  · refine minCoeffSum_eq_of_isLeast ⟨?_, fun w ⟨x, hx, hxw⟩ ↦ hxw ▸ hge_s1 x hx⟩
    obtain ⟨j, hj⟩ := ht_odd
    have hj_le : j ≤ k := by omega
    let kFin : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    let jFin : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj_le⟩
    let x₁ : Fin (k + 1) → ℕ := Pi.single kFin s
    let x₂ : Fin (k + 1) → ℕ := Pi.single jFin 1
    let x : Fin (k + 1) → ℕ := x₁ + x₂
    refine ⟨x, ?_, ?_⟩
    · have hsum : ∑ i, x i * b i = (∑ i, x₁ i * b i) + (∑ i, x₂ i * b i) := by
        simp only [x, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [hsum]
      dsimp only [x₁, x₂]
      rw [hsingle_b, hsingle_b]
      dsimp only [b, kFin, jFin]
      rw [mul_comm s]
      omega
    · have hsum : ∑ i, x i = (∑ i, x₁ i) + (∑ i, x₂ i) := by
        simp only [x, Pi.add_apply, Finset.sum_add_distrib]
      rw [hsum]
      dsimp only [x₁, x₂]
      rw [hsingle_id, hsingle_id]
  · have ht_even : Even t := Nat.not_odd_iff_even.mp ht_odd
    obtain ⟨t0, ht0⟩ := ht_even
    have hj_le : t0 - 1 ≤ k := by omega
    refine minCoeffSum_eq_of_isLeast ⟨?_, fun w ⟨x, hx, hxw⟩ ↦ ?_⟩
    · let kFin : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
      let jFin : Fin (k + 1) := ⟨t0 - 1, Nat.lt_succ_of_le hj_le⟩
      let x₁ : Fin (k + 1) → ℕ := Pi.single kFin s
      let x₂ : Fin (k + 1) → ℕ := Pi.single jFin 1
      let x₃ : Fin (k + 1) → ℕ := Pi.single 0 1
      let x : Fin (k + 1) → ℕ := x₁ + x₂ + x₃
      refine ⟨x, ?_, ?_⟩
      · have hsum : ∑ i, x i * b i =
            (∑ i, x₁ i * b i) + (∑ i, x₂ i * b i) + (∑ i, x₃ i * b i) := by
          simp only [x, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rw [hsum]
        dsimp only [x₁, x₂, x₃]
        rw [hsingle_b, hsingle_b, hsingle_b]
        dsimp only [b, kFin, jFin]
        simp only [Fin.val_zero, mul_zero, zero_add]
        rw [mul_comm s]
        omega
      · have hsum : ∑ i, x i = (∑ i, x₁ i) + (∑ i, x₂ i) + (∑ i, x₃ i) := by
          simp only [x, Pi.add_apply, Finset.sum_add_distrib]
        rw [hsum]
        dsimp only [x₁, x₂, x₃]
        rw [hsingle_id, hsingle_id, hsingle_id]
    · rw [← hxw]
      have hge := hge_s1 x hx
      have hparity : M = 2 * (∑ i, x i * i.1) + ∑ i, x i := by
        calc
          M = ∑ i, x i * (2 * i.1 + 1) := hx.symm
          _ = ∑ i, (2 * (x i * i.1) + x i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          _ = 2 * (∑ i, x i * i.1) + ∑ i, x i := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hM_par : M = 2 * (k * s + t0) + s := by
        rw [hM, ht0]
        ring
      have hne : ∑ i, x i ≠ s + 1 := by omega
      omega

/-- Positive-integer evaluation of `minCoeffSum` for odd terms `b i = 2 * i + 1`. -/
theorem minCoeffSum_odd_terms_of_pos {k M : ℕ} (hM : 0 < M) :
    minCoeffSum (fun i : Fin (k + 1) ↦ 2 * i.1 + 1) M =
      if Odd ((M - 1) % (2 * k + 1) + 1) then (M - 1) / (2 * k + 1) + 1
      else (M - 1) / (2 * k + 1) + 2 := by
  have hdiv : M = (2 * k + 1) * ((M - 1) / (2 * k + 1)) + ((M - 1) % (2 * k + 1) + 1) := by
    have := Nat.div_add_mod (M - 1) (2 * k + 1)
    omega
  have hmod_lt : (M - 1) % (2 * k + 1) < 2 * k + 1 := Nat.mod_lt _ (by omega)
  exact minCoeffSum_odd_terms hdiv (by omega) (by omega)

private lemma minCoeffSum_odd_terms_ge {k M : ℕ} (hM : 0 < M) :
    (M - 1) / (2 * k + 1) + 1 ≤ minCoeffSum (fun i : Fin (k + 1) ↦ 2 * i.1 + 1) M := by
  rw [minCoeffSum_odd_terms_of_pos hM]
  split_ifs <;> omega

private lemma minCoeffSum_odd_terms_le {k M : ℕ} (hM : 0 < M) :
    minCoeffSum (fun i : Fin (k + 1) ↦ 2 * i.1 + 1) M ≤ (M - 1) / (2 * k + 1) + 2 := by
  rw [minCoeffSum_odd_terms_of_pos hM]
  split_ifs <;> omega

/-- Monotonicity of `natQuotientAperyCand` in `m` for odd-term progressions when
`2 * k + 1 ≤ a - 1`. -/
theorem natQuotientAperyCand_odd_terms_mono {a h d k p r m : ℕ}
    (ha : 2 < a) (hka : 2 * k + 1 ≤ a - 1) :
    natQuotientAperyCand a h d p (fun i : Fin (k + 1) ↦ 2 * i.1 + 1) r m ≤
      natQuotientAperyCand a h d p (fun i : Fin (k + 1) ↦ 2 * i.1 + 1) r (m + 1) := by
  rw [natQuotientAperyCand_eq, natQuotientAperyCand_eq]
  have hmc_le :
      minCoeffSum (fun i : Fin (k + 1) ↦ 2 * i.1 + 1) (m * a + r * p) ≤
        minCoeffSum (fun i : Fin (k + 1) ↦ 2 * i.1 + 1) ((m + 1) * a + r * p) := by
    rcases Nat.eq_zero_or_pos (m * a + r * p) with h0 | hpos
    · rw [h0, minCoeffSum_zero]
      exact Nat.zero_le _
    · have hpos' : 0 < (m + 1) * a + r * p := by
        rw [add_mul, one_mul]
        omega
      have h1 := minCoeffSum_odd_terms_le (k := k) hpos
      have h2 := minCoeffSum_odd_terms_ge (k := k) hpos'
      have hdiv_le : (m * a + r * p - 1) / (2 * k + 1) + 1 ≤
          ((m + 1) * a + r * p - 1) / (2 * k + 1) := by
        have hstep : m * a + r * p - 1 + 1 * (2 * k + 1) ≤ (m + 1) * a + r * p - 1 := by
          rw [add_mul, one_mul]
          omega
        calc
          (m * a + r * p - 1) / (2 * k + 1) + 1
            = (m * a + r * p - 1 + 1 * (2 * k + 1)) / (2 * k + 1) :=
              (Nat.add_mul_div_right _ _ (by omega)).symm
          _ ≤ ((m + 1) * a + r * p - 1) / (2 * k + 1) :=
            Nat.div_le_div_right hstep
      omega
  have hmul_le :
      (m * (a / p) + r) * d ≤ ((m + 1) * (a / p) + r) * d := by
    refine Nat.mul_le_mul_right d ?_
    rw [add_mul, one_mul, add_right_comm]
    exact Nat.le_add_right _ _
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hmc_le) hmul_le

private lemma natQuotientAperyCand_odd_terms_zero_le {a h d k p r m : ℕ}
    (ha : 2 < a) (hka : 2 * k + 1 ≤ a - 1) :
    natQuotientAperyCand a h d p (fun i : Fin (k + 1) ↦ 2 * i.1 + 1) r 0 ≤
      natQuotientAperyCand a h d p (fun i : Fin (k + 1) ↦ 2 * i.1 + 1) r m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (natQuotientAperyCand_odd_terms_mono ha hka)

/-- Explicit Apéry elements of `⟨a, h a + d, h a + 3 d, …, h a + (2k + 1) d⟩ / p` for
`r < a / p`. -/
theorem aperyElem_numericalQuotient_odd_terms {a h d k p r : ℕ}
    (ha : 2 < a) (hh : 0 < h) (hka : 2 * k + 1 ≤ a - 1) (hp : 0 < p) (hpa : p ∣ a)
    (hgcd : Nat.setGcd (insert a (Set.range fun i : Fin (k + 1) ↦
      h * a + d * (2 * i.1 + 1))) = 1)
    (hr : r < a / p) :
    aperyElem (numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k + 1) ↦
        h * a + d * (2 * i.1 + 1)))) p) (a / p) (d * r) =
      minCoeffSum (fun i : Fin (k + 1) ↦ 2 * i.1 + 1) (r * p) * (h * a / p) + r * d := by
  have hpos : ∀ i : Fin (k + 1), 0 < h * a + d * (2 * i.1 + 1) := by
    intro i
    have ha0 : 0 < a := by omega
    exact Nat.add_pos_left (Nat.mul_pos hh ha0) _
  have hleast := aperyElem_numericalQuotient_eq_of_isLeast (b := fun i : Fin (k + 1) ↦ 2 * i.1 + 1)
    (by omega) hp hpa hpos hgcd hr (isCoeffsReprNat_odd_terms k (0 * a + r * p))
    (fun m _ ↦ natQuotientAperyCand_odd_terms_zero_le ha hka)
  rw [hleast, natQuotientAperyCand_eq, zero_mul, zero_add, zero_mul, zero_add]

private lemma odd_terms_mul_num_eq {a h d k p : ℕ} (hpa : p ∣ a) :
    (h : ℤ) * a * (((a - p - 1) / (2 * k + 1) + 2 : ℕ) : ℤ) + ((a - p : ℕ) : ℤ) * d - a =
      (p : ℤ) * (((h * (a / p) * ((a - p - 1) / (2 * k + 1) + 2) +
        (a / p - 1) * d : ℕ) : ℤ) - (a / p : ℕ)) := by
  set q : ℕ := a / p
  have hpa_eq : p * q = a := Nat.mul_div_cancel' hpa
  have hpa_z : (p : ℤ) * q = a := by exact_mod_cast hpa_eq
  have hap_sub : p * (q - 1) = a - p := by
    rw [Nat.mul_sub_left_distrib, mul_one, hpa_eq]
  have hap_sub_z : (p : ℤ) * ((q - 1 : ℕ) : ℤ) = ((a - p : ℕ) : ℤ) := by
    exact_mod_cast hap_sub
  push_cast
  rw [← hpa_z, ← hap_sub_z]
  ring

/-- Divisor-reduced Frobenius formula for odd-term almost arithmetic progression quotients:
`F(⟨A⟩ / p) = h * (a / p) * (⌊(a - p - 1) / (2k + 1)⌋ + 2) + (a / p - 1) * d - a / p`. -/
theorem numericalFrobenius_numericalQuotient_odd_terms_eq_div {a h d k p s' t' : ℕ}
    (ha : 2 < a) (hh : 0 < h) (hd : 0 < d) (hk : 1 ≤ k) (hka : 2 * k + 1 ≤ a - 1)
    (hp : 0 < p) (hpa : p ∣ a)
    (hgcd : Nat.setGcd (insert a (Set.range fun i : Fin (k + 1) ↦
      h * a + d * (2 * i.1 + 1))) = 1)
    (ht_eq : a - p = (2 * k + 1) * s' + t') (ht_lo : 1 ≤ t') (ht_hi : t' ≤ 2 * k + 1)
    (ht_even : Even t') :
    (numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k + 1) ↦
        h * a + d * (2 * i.1 + 1)))) p).numericalFrobenius =
      ((h * (a / p) * ((a - p - 1) / (2 * k + 1) + 2) + (a / p - 1) * d : ℕ) : ℤ) -
        (a / p : ℕ) := by
  let g : Fin (k + 1) → ℕ := fun i ↦ h * a + d * (2 * i.1 + 1)
  let S := AddSubmonoid.closure (insert a (Set.range g))
  let Q := numericalQuotient S p
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_closure_iff _).mpr hgcd
  have hQ : Q.IsNumericalSemigroup := isNumericalSemigroup_numericalQuotient hS p
  have ha0 : 0 < a := by omega
  have hap_pos : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha0 hpa) hp
  have hap_mem : a / p ∈ Q := by
    rw [mem_numericalQuotient_iff, Nat.mul_div_cancel' hpa]
    exact subset_closure (Set.mem_insert a _)
  have had : a.Coprime d := by
    have hnonneg : ∀ i : Fin (k + 1), 0 ≤ (h : ℤ) * a + (d : ℤ) * ((2 * i.1 + 1 : ℕ) : ℤ) :=
      fun i ↦ by positivity
    have hfun : (fun i : Fin (k + 1) ↦
        ((h : ℤ) * a + (d : ℤ) * ((2 * i.1 + 1 : ℕ) : ℤ)).toNat) = g := by
      funext i
      exact_mod_cast Int.toNat_of_nonneg (hnonneg i)
    have hgcd_z : Nat.setGcd (insert a (Set.range fun i : Fin (k + 1) ↦
        ((h : ℤ) * a + (d : ℤ) * ((2 * i.1 + 1 : ℕ) : ℤ)).toNat)) = 1 := by
      rw [hfun]
      exact hgcd
    simpa using coprime_of_setGcd_insert_range_int hnonneg hgcd_z
  have hap_cop : (a / p).Coprime d := had.coprime_dvd_left (Nat.div_dvd_of_dvd hpa)
  rw [numericalFrobenius_eq_sup_aperyElem_mul hQ hap_mem hap_pos hap_cop]
  have hpa_eq : p * (a / p) = a := Nat.mul_div_cancel' hpa
  have hap_sub : (a / p - 1) * p = a - p := by
    rw [Nat.sub_mul, one_mul, mul_comm (a / p) p, hpa_eq]
  have hmc_last :
      minCoeffSum (fun i : Fin (k + 1) ↦ 2 * i.1 + 1) (a - p) =
        (a - p - 1) / (2 * k + 1) + 2 := by
    rw [minCoeffSum_odd_terms ht_eq ht_lo ht_hi,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr ht_even)]
    have hs'_eq : (a - p - 1) / (2 * k + 1) = s' := by
      have hsub1 : a - p - 1 = (t' - 1) + (2 * k + 1) * s' := by omega
      rw [hsub1, mul_comm (2 * k + 1) s', Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt (by omega), zero_add]
    rw [hs'_eq]
  have hsup_eq :
      (Finset.range (a / p)).sup (fun r ↦ aperyElem Q (a / p) (d * r)) =
        aperyElem Q (a / p) (d * (a / p - 1)) := by
    apply le_antisymm
    · refine Finset.sup_le fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp
      · have hlast_lt : a / p - 1 < a / p := by omega
        rw [aperyElem_numericalQuotient_odd_terms ha hh hka hp hpa hgcd hr,
          aperyElem_numericalQuotient_odd_terms ha hh hka hp hpa hgcd hlast_lt,
          hap_sub, hmc_last]
        have hr_le : r ≤ a / p - 1 := Nat.le_pred_of_lt hr
        have hrp_pos : 0 < r * p := Nat.mul_pos hr_pos hp
        have hrp_le : r * p ≤ a - p := by
          calc
            r * p ≤ (a / p - 1) * p := Nat.mul_le_mul_right p hr_le
            _ = a - p := hap_sub
        have hmc_le : minCoeffSum (fun i : Fin (k + 1) ↦ 2 * i.1 + 1) (r * p) ≤
            (a - p - 1) / (2 * k + 1) + 2 :=
          (minCoeffSum_odd_terms_le hrp_pos).trans
            (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 2)
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hmc_le) (Nat.mul_le_mul_right d hr_le)
    · exact Finset.le_sup (f := fun r ↦ aperyElem Q (a / p) (d * r))
        (Finset.mem_range.mpr (by omega : a / p - 1 < a / p))
  have hhap_eq : h * a / p = h * (a / p) := by
    conv_lhs => rw [← hpa_eq, mul_left_comm, Nat.mul_div_cancel_left _ hp]
  rw [hsup_eq, aperyElem_numericalQuotient_odd_terms ha hh hka hp hpa hgcd
    (by omega : a / p - 1 < a / p), hap_sub, hmc_last, hhap_eq]
  push_cast
  ring

/-- **Frobenius number of odd-term almost arithmetic progression quotients**: for `a > 2`, `0 <
h, d, p`, `1 ≤ k`, `2k + 1 ≤ a - 1`, `p ∣ a`, coprime
generators `A = (a, ha + d, ha + 3d, …, ha + (2k + 1) d)`, and `a - p = (2k + 1) s' + t'` with
`1 ≤ t' ≤ 2k + 1` and `Even t'`,
`F(⟨A⟩ / p) = (h * a * (⌊(a - p - 1) / (2k + 1)⌋ + 2) + (a - p) * d - a) / p`. -/
theorem numericalFrobenius_numericalQuotient_odd_terms {a h d k p s' t' : ℕ}
    (ha : 2 < a) (hh : 0 < h) (hd : 0 < d) (hk : 1 ≤ k) (hka : 2 * k + 1 ≤ a - 1)
    (hp : 0 < p) (hpa : p ∣ a)
    (hgcd : Nat.setGcd (insert a (Set.range fun i : Fin (k + 1) ↦
      h * a + d * (2 * i.1 + 1))) = 1)
    (ht_eq : a - p = (2 * k + 1) * s' + t') (ht_lo : 1 ≤ t') (ht_hi : t' ≤ 2 * k + 1)
    (ht_even : Even t') :
    (numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k + 1) ↦
        h * a + d * (2 * i.1 + 1)))) p).numericalFrobenius =
      ((h : ℤ) * a * (((a - p - 1) / (2 * k + 1) + 2 : ℕ) : ℤ) +
        ((a - p : ℕ) : ℤ) * d - a) / p := by
  rw [numericalFrobenius_numericalQuotient_odd_terms_eq_div ha hh hd hk hka hp hpa hgcd ht_eq
    ht_lo ht_hi ht_even, odd_terms_mul_num_eq hpa,
    Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hp.ne')]

/-- Concrete evaluation for `a = 33, h = 4, d = 5, k = 2, p = 11`:
`A = (33, 137, 147, 157)` satisfies `F(⟨A⟩ / 11) = 79`. -/
theorem example_numericalQuotient_odd_terms :
    (numericalQuotient
        (AddSubmonoid.closure ({33, 137, 147, 157} : Set ℕ)) 11).numericalFrobenius = 79 := by
  have hset : ({33, 137, 147, 157} : Set ℕ) =
      insert 33 (Set.range fun i : Fin 3 ↦ 4 * 33 + 5 * (2 * i.1 + 1)) := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
      Fin.val_zero, Fin.val_succ]
    norm_num
    tauto
  have hgcd : Nat.setGcd
      (insert 33 (Set.range fun i : Fin 3 ↦ 4 * 33 + 5 * (2 * i.1 + 1))) = 1 := by
    have h1 : Nat.setGcd
        (insert 33 (Set.range fun i : Fin 3 ↦ 4 * 33 + 5 * (2 * i.1 + 1))) ∣ 33 :=
      Nat.setGcd_dvd_of_mem (Set.mem_insert 33 _)
    have h2 : Nat.setGcd
        (insert 33 (Set.range fun i : Fin 3 ↦ 4 * 33 + 5 * (2 * i.1 + 1))) ∣ 137 := by
      have h0 : 4 * 33 + 5 * (2 * (0 : Fin 3).1 + 1) = 137 := by norm_num
      exact h0 ▸ Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem 33 (Set.mem_range_self 0))
    exact Nat.dvd_one.mp ((Nat.dvd_gcd h1 h2).trans (by decide))
  rw [hset]
  have hF := numericalFrobenius_numericalQuotient_odd_terms (a := 33) (h := 4) (d := 5) (k := 2)
    (p := 11) (s' := 4) (t' := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hgcd (by decide) (by decide) (by decide) (by decide)
  rw [hF]
  norm_num

end OddTerms

end Papers.arxiv_2312_06096
