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
import Mathlib.Tactic.Ring

/-!
# Quotients of Numerical Semigroups for Almost Arithmetic Progressions with Initial Gaps

Formalization of Sections 1 and 3 (, lines 176–193 and 347–392) of
Feihu Liu, *On quotients of numerical semigroups for almost arithmetic progressions*,
`arXiv:2312.06096` (`main.tex`), for almost arithmetic
progressions with initial gaps `A = (a, h a + (K + 1) d, h a + (K + 2) d, …, h a + k d)`.

## Main declarations

- `Papers.arxiv_2312_06096.coprime_of_setGcd_initialGaps`,
  `Papers.arxiv_2312_06096.setGcd_initialGaps_eq_one_of_coprime`,
  `Papers.arxiv_2312_06096.setGcd_initialGaps_eq_one_iff_coprime`: coprimality equivalence
  between `gcd(A) = 1` and `a.Coprime d`.
- `Papers.arxiv_2312_06096.isCoeffsReprNat_initialGaps_iff`,
  `Papers.arxiv_2312_06096.minCoeffSum_initialGaps`: representability and exact evaluation
  of the coefficient-sum minimization `O_B(M)` for `B = (K + 1, K + 2, …, k)`.
- `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_initialGaps_gt`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_initialGaps_gt`: unconditional
  `p > K` branch without assuming `K < a`.
- `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_initialGaps_le`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_initialGaps_le`,
  `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_initialGaps`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_initialGaps`: sharp repaired
  `p ≤ K` and piecewise Frobenius and genus formulas under `K < a`.

## Source correspondence

Specification file: `main.tex` (`arXiv:2312.06096`).

- Sections 1 and 3 (, `lines 176–193`, `347–392`):
  `Papers.arxiv_2312_06096.coprime_of_setGcd_initialGaps`,
  `Papers.arxiv_2312_06096.isCoeffsReprNat_initialGaps_iff`,
  `Papers.arxiv_2312_06096.minCoeffSum_initialGaps`,
  `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_initialGaps_gt`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_initialGaps_gt`,
  `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_initialGaps_le`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_initialGaps_le`,
  `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_initialGaps`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_initialGaps`.

## Formalization Notes

In `main.tex` (, lines 176–193; proof at
lines 375–391), the `p ≤ K` branch of the Frobenius and genus formulas omits `K < a` (needed so
that `⌊K / p⌋ ≤ a / p - 1`). Counterexamples without `K < a`, universal negations, worked
examples, specializations, and sharpness witnesses live in `InitialGapsExamples.lean`.
-/

public section

namespace Papers.arxiv_2312_06096

open AddSubmonoid

section InitialGapsMinimization

/-- Coprimality extraction for initial-gap progressions: if
`insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))` has gcd `1`,
then `a.Coprime d`. -/
theorem coprime_of_setGcd_initialGaps {a h d K k : ℕ}
    (hgcd :
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) = 1) :
    a.Coprime d := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hdvd : a.gcd d ∣
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) := by
    rw [Nat.dvd_setGcd_iff]
    rintro m (hm | ⟨i, rfl⟩)
    · rw [hm]
      exact Nat.gcd_dvd_left a d
    · exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a d) h)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a d) _)
  rw [hgcd] at hdvd
  exact Nat.dvd_one.mp hdvd

/-- Conversely, when `0 < k`, `K ≤ (k - 1) / 2`, and `a.Coprime d`, the initial-gap progression
generators `insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))` have gcd `1`.
-/
theorem setGcd_initialGaps_eq_one_of_coprime {a h d K k : ℕ} (hk : 0 < k)
    (hKk : K ≤ (k - 1) / 2) (had : a.Coprime d) :
    Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) = 1 := by
  have h2K1 : 2 * K + 1 ≤ k := by omega
  let S_set : Set ℕ :=
    insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))
  have ha_dvd : Nat.setGcd S_set ∣ a := Nat.setGcd_dvd_of_mem (Set.mem_insert a _)
  have hg0_dvd : Nat.setGcd S_set ∣ h * a + d * (K + 1) := by
    have hmem : h * a + d * (K + 1 + (⟨0, by omega⟩ : Fin (k - K)).1) ∈ S_set :=
      Set.mem_insert_of_mem a (Set.mem_range_self (⟨0, by omega⟩ : Fin (k - K)))
    simpa using Nat.setGcd_dvd_of_mem hmem
  have hd_dvd : Nat.setGcd S_set ∣ d := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have hg0 : Nat.setGcd S_set ∣ h * a + d := by simpa using hg0_dvd
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right ha_dvd h)).mp hg0
    · have hg1_dvd : Nat.setGcd S_set ∣ h * a + d * (K + 2) := by
        have hmem : h * a + d * (K + 1 + (⟨1, by omega⟩ : Fin (k - K)).1) ∈ S_set :=
          Set.mem_insert_of_mem a (Set.mem_range_self (⟨1, by omega⟩ : Fin (k - K)))
        simpa [add_assoc] using Nat.setGcd_dvd_of_mem hmem
      have hd_eq : h * a + d * (K + 2) = (h * a + d * (K + 1)) + d := by ring
      exact (Nat.dvd_add_right hg0_dvd).mp (hd_eq ▸ hg1_dvd)
  have h_dvd_one : Nat.setGcd S_set ∣ 1 := by
    rw [← had.gcd_eq_one]
    exact Nat.dvd_gcd ha_dvd hd_dvd
  exact Nat.dvd_one.mp h_dvd_one

/-- Equivalence between `Nat.setGcd = 1` for `A = (a, h a + (K + 1) d, …, h a + k d)` and
`a.Coprime d` when `0 < k` and `K ≤ (k - 1) / 2`. -/
theorem setGcd_initialGaps_eq_one_iff_coprime {a h d K k : ℕ} (hk : 0 < k)
    (hKk : K ≤ (k - 1) / 2) :
    Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) = 1 ↔
      a.Coprime d :=
  ⟨coprime_of_setGcd_initialGaps, setGcd_initialGaps_eq_one_of_coprime hk hKk⟩

private lemma sum_pi_single_mul {n : ℕ} (i₀ : Fin n) (c : ℕ) (w : Fin n → ℕ) :
    ∑ i : Fin n, (Pi.single i₀ c : Fin n → ℕ) i * w i = c * w i₀ := by
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

private lemma exists_repr_initialGaps_eq_ceil {K k M : ℕ} (hk : 0 < k)
    (hKk : K ≤ (k - 1) / 2) (hM : K + 1 ≤ M) :
    ∃ x : Fin (k - K) → ℕ,
      (∑ i, x i * (K + 1 + i.1) = M) ∧ ∑ i, x i = (M + k - 1) / k := by
  have h2K1 : 2 * K + 1 ≤ k := by omega
  have hk_ge : K + 1 ≤ k := by omega
  set s : ℕ := (M - 1) / k
  set t : ℕ := (M - 1) % k + 1
  have ht_pos : 1 ≤ t := by omega
  have ht_le : t ≤ k := by
    have := Nat.mod_lt (M - 1) hk
    omega
  have hM_eq : s * k + t = M := by
    have hdiv := Nat.div_add_mod (M - 1) k
    have hM1 : 1 ≤ M := by omega
    rw [mul_comm k s] at hdiv
    omega
  have hceil_eq : (M + k - 1) / k = s + 1 := by
    have hM1 : 1 ≤ M := by omega
    rw [show M + k - 1 = (M - 1) + k by omega, Nat.add_div_right _ hk]
  let i_k : Fin (k - K) := ⟨k - K - 1, by omega⟩
  have hb_k : K + 1 + i_k.1 = k := by
    dsimp [i_k]
    omega
  by_cases htK : K + 1 ≤ t
  · let i_t : Fin (k - K) := ⟨t - (K + 1), by omega⟩
    have hb_t : K + 1 + i_t.1 = t := by
      dsimp [i_t]
      omega
    refine ⟨(Pi.single i_k s : Fin (k - K) → ℕ) + Pi.single i_t 1, ?_, ?_⟩
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, sum_pi_single_mul, hb_k, hb_t,
        one_mul, hM_eq]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ↓reduceIte, hceil_eq]
  · have ht_leK : t ≤ K := by omega
    have hs_pos : 1 ≤ s := by
      by_contra hs0
      have hs_eq : s = 0 := Nat.lt_one_iff.mp (not_le.mp hs0)
      rw [hs_eq, zero_mul, zero_add] at hM_eq
      omega
    let j : ℕ := k + t - K - 1
    have hj_ge : K + 1 ≤ j := by omega
    have hj_lt : j < k := by omega
    let i0 : Fin (k - K) := ⟨0, by omega⟩
    let i1 : Fin (k - K) := ⟨j - (K + 1), by omega⟩
    have hb0 : K + 1 + i0.1 = K + 1 := rfl
    have hb1 : K + 1 + i1.1 = j := by
      dsimp [i1]
      omega
    refine ⟨(Pi.single i_k (s - 1) : Fin (k - K) → ℕ) + Pi.single i0 1 + Pi.single i1 1, ?_, ?_⟩
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, sum_pi_single_mul, hb_k, hb0, hb1,
        one_mul]
      have hs_eq : (s - 1) * k + k = s * k := by
        rw [← add_one_mul, Nat.sub_add_cancel hs_pos]
      omega
    · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ↓reduceIte, hceil_eq]
      omega

/-- Representability characterization for initial gaps `B = (K + 1, K + 2, …, k)`:
a natural number `M` is representable as a nonnegative integer combination of `K + 1, …, k`
if and only if `M = 0 ∨ K + 1 ≤ M`. -/
theorem isCoeffsReprNat_initialGaps_iff {K k M : ℕ} (hk : 0 < k) (hKk : K ≤ (k - 1) / 2) :
    IsCoeffsReprNat (fun i : Fin (k - K) ↦ K + 1 + i.1) M ↔ M = 0 ∨ K + 1 ≤ M := by
  rw [isCoeffsReprNat_iff]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx0 : ∀ i : Fin (k - K), x i = 0
    · left
      simp [hx0]
    · right
      push Not at hx0
      obtain ⟨i₀, hi₀⟩ := hx0
      have hi_le : K + 1 ≤ x i₀ * (K + 1 + i₀.1) := by
        calc
          K + 1 = 1 * (K + 1) := (one_mul _).symm
          _ ≤ x i₀ * (K + 1 + i₀.1) :=
            Nat.mul_le_mul (Nat.pos_of_ne_zero hi₀) (Nat.le_add_right _ _)
      exact le_trans hi_le (Finset.single_le_sum (f := fun i ↦ x i * (K + 1 + i.1))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  · rintro (rfl | hM)
    · exact ⟨0, by simp⟩
    · obtain ⟨x, hx, _⟩ := exists_repr_initialGaps_eq_ceil hk hKk hM
      exact ⟨x, hx⟩

/-- Exact evaluation of `minCoeffSum` for initial gaps `B = (K + 1, K + 2, …, k)`:
whenever `M = 0 ∨ K + 1 ≤ M`, `minCoeffSum (fun i ↦ K + 1 + i.1) M = (M + k - 1) / k`. -/
theorem minCoeffSum_initialGaps {K k M : ℕ} (hk : 0 < k) (hKk : K ≤ (k - 1) / 2)
    (hM : M = 0 ∨ K + 1 ≤ M) :
    minCoeffSum (fun i : Fin (k - K) ↦ K + 1 + i.1) M = (M + k - 1) / k := by
  rcases hM with rfl | hM
  · rw [minCoeffSum_zero]
    exact (Nat.div_eq_of_lt (by omega)).symm
  · have hrepr : IsCoeffsReprNat (fun i : Fin (k - K) ↦ K + 1 + i.1) M :=
      (isCoeffsReprNat_initialGaps_iff hk hKk).mpr (Or.inr hM)
    rw [minCoeffSum_eq_iff hrepr ((M + k - 1) / k)]
    refine ⟨exists_repr_initialGaps_eq_ceil hk hKk hM, fun x hx ↦ ?_⟩
    have h2K1 : 2 * K + 1 ≤ k := by omega
    have hM_le : M ≤ (∑ i, x i) * k := by
      calc
        M = ∑ i : Fin (k - K), x i * (K + 1 + i.1) := hx.symm
        _ ≤ ∑ i : Fin (k - K), x i * k := by
          refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ ?_
          omega
        _ = (∑ i, x i) * k := (Finset.sum_mul _ _ _).symm
    have hlt : M + k - 1 < k * ((∑ i, x i) + 1) := by
      rw [mul_add, mul_one, mul_comm k (∑ i, x i)]
      omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)

end InitialGapsMinimization

section InitialGapsMainTheorem

private lemma natQuotientAperyCand_initialGaps_eq {a h d K k p r m : ℕ}
    (hk : 0 < k) (hKk : K ≤ (k - 1) / 2) (hM : m * a + r * p = 0 ∨ K + 1 ≤ m * a + r * p) :
    natQuotientAperyCand a h d p (fun i : Fin (k - K) ↦ K + 1 + i.1) r m =
      ((m * a + r * p + k - 1) / k) * (h * a / p) + (m * (a / p) + r) * d := by
  rw [natQuotientAperyCand_eq, minCoeffSum_initialGaps hk hKk hM]

private lemma natQuotientAperyCand_initialGaps_mono {a h d K k p r m₀ m : ℕ}
    (hk : 0 < k) (hKk : K ≤ (k - 1) / 2)
    (hm₀ : m₀ * a + r * p = 0 ∨ K + 1 ≤ m₀ * a + r * p)
    (hm : m * a + r * p = 0 ∨ K + 1 ≤ m * a + r * p) (hle : m₀ ≤ m) :
    natQuotientAperyCand a h d p (fun i : Fin (k - K) ↦ K + 1 + i.1) r m₀ ≤
      natQuotientAperyCand a h d p (fun i : Fin (k - K) ↦ K + 1 + i.1) r m := by
  rw [natQuotientAperyCand_initialGaps_eq hk hKk hm₀, natQuotientAperyCand_initialGaps_eq hk hKk hm]
  refine Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.div_le_div_right ?_))
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) _))
  have ha_le : m₀ * a ≤ m * a := Nat.mul_le_mul_right a hle
  omega

private lemma aperyElem_initialGaps_of_gt {a h d K k p r : ℕ}
    (ha : 2 ≤ a) (hh : 0 < h) (hk : 0 < k) (hKk : K ≤ (k - 1) / 2)
    (hp : 0 < p) (hpa : p ∣ a)
    (hgcd :
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) = 1)
    (hr : r < a / p) (hrp : K < r * p) :
    aperyElem (numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
        h * a + d * (K + 1 + i.1)))) p) (a / p) (d * r) =
      ((r * p + k - 1) / k) * (h * a / p) + r * d := by
  have ha_pos : 0 < a := by omega
  have hpos : ∀ i : Fin (k - K), 0 < h * a + d * (K + 1 + i.1) := fun i ↦ by
    have := Nat.mul_pos hh ha_pos
    omega
  have hm0_repr : IsCoeffsReprNat (fun i : Fin (k - K) ↦ K + 1 + i.1) (0 * a + r * p) :=
    (isCoeffsReprNat_initialGaps_iff hk hKk).mpr (Or.inr (by omega))
  have hmin : ∀ m : ℕ, IsCoeffsReprNat (fun i : Fin (k - K) ↦ K + 1 + i.1) (m * a + r * p) →
      natQuotientAperyCand a h d p (fun i : Fin (k - K) ↦ K + 1 + i.1) r 0 ≤
        natQuotientAperyCand a h d p (fun i : Fin (k - K) ↦ K + 1 + i.1) r m := by
    intro m hm
    rw [isCoeffsReprNat_initialGaps_iff hk hKk] at hm
    exact natQuotientAperyCand_initialGaps_mono hk hKk (Or.inr (by omega)) hm (Nat.zero_le m)
  have heq := aperyElem_numericalQuotient_eq_of_isLeast ha_pos hp hpa hpos hgcd hr hm0_repr hmin
  rw [heq, natQuotientAperyCand_initialGaps_eq hk hKk (Or.inr (by omega))]
  simp

private lemma aperyElem_initialGaps_of_le {a h d K k p r : ℕ}
    (ha : 2 ≤ a) (hh : 0 < h) (hk : 0 < k) (hKk : K ≤ (k - 1) / 2)
    (hp : 0 < p) (hpa : p ∣ a) (hKa : K < a)
    (hgcd :
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) = 1)
    (hr1 : 1 ≤ r) (hr : r < a / p) (hrK : r ≤ K / p) :
    aperyElem (numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
        h * a + d * (K + 1 + i.1)))) p) (a / p) (d * r) =
      ((a + r * p + k - 1) / k) * (h * a / p) + (a / p + r) * d := by
  have ha_pos : 0 < a := by omega
  have hpos : ∀ i : Fin (k - K), 0 < h * a + d * (K + 1 + i.1) := fun i ↦ by
    have := Nat.mul_pos hh ha_pos
    omega
  have hm1_repr : IsCoeffsReprNat (fun i : Fin (k - K) ↦ K + 1 + i.1) (1 * a + r * p) :=
    (isCoeffsReprNat_initialGaps_iff hk hKk).mpr (Or.inr (by omega))
  have hrp_le : r * p ≤ K := by
    calc
      r * p ≤ (K / p) * p := Nat.mul_le_mul_right p hrK
      _ ≤ K := Nat.div_mul_le_self K p
  have hrp_pos : 0 < r * p := Nat.mul_pos hr1 hp
  have hmin : ∀ m : ℕ, IsCoeffsReprNat (fun i : Fin (k - K) ↦ K + 1 + i.1) (m * a + r * p) →
      natQuotientAperyCand a h d p (fun i : Fin (k - K) ↦ K + 1 + i.1) r 1 ≤
        natQuotientAperyCand a h d p (fun i : Fin (k - K) ↦ K + 1 + i.1) r m := by
    intro m hm
    rw [isCoeffsReprNat_initialGaps_iff hk hKk] at hm
    have hm_pos : 1 ≤ m := by
      by_contra hlt
      have hm0 : m = 0 := by omega
      rw [hm0, zero_mul, zero_add] at hm
      omega
    exact natQuotientAperyCand_initialGaps_mono hk hKk (Or.inr (by omega)) hm hm_pos
  have heq := aperyElem_numericalQuotient_eq_of_isLeast ha_pos hp hpa hpos hgcd hr hm1_repr hmin
  rw [heq, natQuotientAperyCand_initialGaps_eq hk hKk (Or.inr (by omega))]
  simp

private lemma two_mul_sum_Ico_one_rat (n : ℕ) (hn : 1 ≤ n) :
    2 * ∑ r ∈ Finset.Ico 1 n, (r : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, mul_add, ih]
    push_cast
    ring

private lemma initialGaps_quotient_setup {a h d K k p : ℕ}
    (ha : 2 ≤ a) (hp : 0 < p) (hpa : p ∣ a)
    (hgcd :
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) = 1) :
    let Q : AddSubmonoid ℕ :=
      numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
        h * a + d * (K + 1 + i.1)))) p
    Q.IsNumericalSemigroup ∧ a.Coprime d ∧ 0 < a / p ∧ a / p ∈ Q ∧ (a / p).Coprime d := by
  intro Q
  have ha_pos : 0 < a := by omega
  have hQ : Q.IsNumericalSemigroup :=
    isNumericalSemigroup_numericalQuotient ((isNumericalSemigroup_closure_iff _).mpr hgcd) p
  have had : a.Coprime d := coprime_of_setGcd_initialGaps hgcd
  have hap_pos : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha_pos hpa) hp
  have hap_mem : a / p ∈ Q := by
    rw [mem_numericalQuotient_iff, Nat.mul_div_cancel' hpa]
    exact subset_closure (Set.mem_insert a _)
  exact ⟨hQ, had, hap_pos, hap_mem, had.coprime_dvd_left (Nat.div_dvd_of_dvd hpa)⟩

/-- **Unconditional `p > K` Frobenius formula for almost arithmetic progressions with initial gaps**
(, `p > K` branch without assuming `K < a`):
`F(⟨a, h a + (K + 1) d, …, h a + k d⟩ / p) = ⌈(a - p) / k⌉ * (h a / p) + a * (d - 1) / p - d`.
-/
theorem numericalFrobenius_numericalQuotient_initialGaps_gt {a h d K k p : ℕ}
    (ha : 2 ≤ a) (hh : 0 < h) (hd : 0 < d) (hk : 0 < k)
    (hKk : K ≤ (k - 1) / 2) (hp : 0 < p) (hpa : p ∣ a) (hpK : K < p)
    (hgcd :
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) = 1) :
    (numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
        h * a + d * (K + 1 + i.1)))) p).numericalFrobenius =
      (((a - p + k - 1) / k : ℕ) : ℤ) * ((h * a / p : ℕ) : ℤ) +
        ((a * (d - 1) / p : ℕ) : ℤ) - (d : ℤ) := by
  obtain ⟨hQ, _, hap_pos, hap_mem, hap_cop_d⟩ := initialGaps_quotient_setup ha hp hpa hgcd
  let Q : AddSubmonoid ℕ :=
    numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
      h * a + d * (K + 1 + i.1)))) p
  rw [numericalFrobenius_eq_sup_aperyElem_mul hQ hap_mem hap_pos hap_cop_d]
  have hdiv_eq : a * (d - 1) / p = (a / p) * (d - 1) := by
    obtain ⟨q, rfl⟩ := hpa
    rw [mul_assoc, Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp]
  have hsub_mul : (a / p - 1) * p = a - p := by
    obtain ⟨q, rfl⟩ := hpa
    rw [Nat.mul_div_cancel_left _ hp, Nat.sub_mul, one_mul, mul_comm p q]
  rcases eq_or_lt_of_le (by omega : 1 ≤ a / p) with hap1 | hap_gt
  · have ha_eq_p : a = p := by
      have := Nat.mul_div_cancel' hpa
      rw [← hap1, mul_one] at this
      exact this.symm
    have hsup0 : (Finset.range (a / p)).sup (fun r ↦ aperyElem Q (a / p) (d * r)) = 0 := by
      rw [← hap1, Finset.range_one, Finset.sup_singleton, mul_zero, aperyElem_zero_mod]
    rw [hsup0, ← hap1, hdiv_eq, ← hap1, ha_eq_p, Nat.sub_self, zero_add,
      Nat.div_eq_of_lt (by omega)]
    push_cast [hd]
    ring
  · have hsup : (Finset.range (a / p)).sup (fun r ↦ aperyElem Q (a / p) (d * r)) =
        ((a - p + k - 1) / k) * (h * a / p) + (a / p - 1) * d := by
      have hr_max : aperyElem Q (a / p) (d * (a / p - 1)) =
          ((a - p + k - 1) / k) * (h * a / p) + (a / p - 1) * d := by
        have hrp : K < (a / p - 1) * p := by
          have : 1 ≤ a / p - 1 := by omega
          calc
            K < p := hpK
            _ = 1 * p := (one_mul p).symm
            _ ≤ (a / p - 1) * p := Nat.mul_le_mul_right p this
        rw [aperyElem_initialGaps_of_gt ha hh hk hKk hp hpa hgcd (by omega) hrp, hsub_mul]
      apply le_antisymm
      · refine Finset.sup_le fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · simp
        · have hrp : K < r * p := by
            calc
              K < p := hpK
              _ = 1 * p := (one_mul p).symm
              _ ≤ r * p := Nat.mul_le_mul_right p hr_pos
          rw [aperyElem_initialGaps_of_gt ha hh hk hKk hp hpa hgcd hr hrp]
          refine Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.div_le_div_right ?_))
            (Nat.mul_le_mul_right _ (by omega))
          have hmul : r * p ≤ (a / p - 1) * p := Nat.mul_le_mul_right p (by omega)
          omega
      · rw [← hr_max]
        exact Finset.le_sup (f := fun r ↦ aperyElem Q (a / p) (d * r))
          (Finset.mem_range.mpr (by omega))
    rw [hsup, hdiv_eq]
    push_cast [hap_pos, hd]
    ring

/-- **Unconditional `p > K` genus formula for almost arithmetic progressions with initial gaps**
(, `p > K` branch without assuming `K < a`):
`g(⟨a, h a + (K + 1) d, …, h a + k d⟩ / p)` equals
`h * ∑_{r=1}^{a/p - 1} ⌈rp / k⌉ + (a - p) * (d - 1) / (2 * p)`. -/
theorem numericalGenus_numericalQuotient_initialGaps_gt {a h d K k p : ℕ}
    (ha : 2 ≤ a) (hh : 0 < h) (hd : 0 < d) (hk : 0 < k)
    (hKk : K ≤ (k - 1) / 2) (hp : 0 < p) (hpa : p ∣ a) (hpK : K < p)
    (hgcd :
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) = 1) :
    (numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
        h * a + d * (K + 1 + i.1)))) p).numericalGenus =
      h * ∑ r ∈ Finset.Ico 1 (a / p), (r * p + k - 1) / k + (a - p) * (d - 1) / (2 * p) := by
  obtain ⟨hQ, had, hap_pos, hap_mem, hap_cop_d⟩ := initialGaps_quotient_setup ha hp hpa hgcd
  let Q : AddSubmonoid ℕ :=
    numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
      h * a + d * (K + 1 + i.1)))) p
  have ha_pos : 0 < a := by omega
  have hrat := numericalGenus_cast_rat_eq_aperyElem_mul hQ hap_mem hap_pos hap_cop_d
  have hsum :
      ∑ r ∈ Finset.Ico 1 (a / p), (aperyElem Q (a / p) (d * r) : ℚ) =
        ((h * a / p : ℕ) : ℚ) * (∑ r ∈ Finset.Ico 1 (a / p), ((r * p + k - 1) / k : ℕ) : ℚ) +
          (d : ℚ) * ∑ r ∈ Finset.Ico 1 (a / p), (r : ℚ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    have hrp : K < r * p := by
      calc
        K < p := hpK
        _ = 1 * p := (one_mul p).symm
        _ ≤ r * p := Nat.mul_le_mul_right p hr.1
    rw [aperyElem_initialGaps_of_gt ha hh hk hKk hp hpa hgcd hr.2 hrp]
    push_cast
    ring
  have hdvd_2p : 2 * p ∣ (a - p) * (d - 1) := two_mul_dvd_sub_mul_sub_one hpa had
  have hpa_le : p ≤ a := Nat.le_of_dvd ha_pos hpa
  have hap_q : ((a / p : ℕ) : ℚ) = (a : ℚ) / (p : ℚ) :=
    Nat.cast_div hpa (Nat.cast_ne_zero.mpr hp.ne')
  have hhap_q : ((h * a / p : ℕ) : ℚ) = (h : ℚ) * (a : ℚ) / (p : ℚ) := by
    rw [Nat.cast_div (dvd_mul_of_dvd_right hpa h) (Nat.cast_ne_zero.mpr hp.ne')]
    push_cast
    rfl
  have hdiv_cast : (((a - p) * (d - 1) / (2 * p) : ℕ) : ℚ) =
      ((a : ℚ) - (p : ℚ)) * ((d : ℚ) - 1) / (2 * (p : ℚ)) := by
    rw [Nat.cast_div hdvd_2p (by positivity)]
    push_cast [hpa_le, hd]
    rfl
  have hsum_r : ∑ r ∈ Finset.Ico 1 (a / p), (r : ℚ) =
      ((a / p : ℕ) : ℚ) * (((a / p : ℕ) : ℚ) - 1) / 2 := by
    have h2 := two_mul_sum_Ico_one_rat (a / p) hap_pos
    linarith
  have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have ha_q : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
  have hrat_eq :
      (Q.numericalGenus : ℚ) =
        ((h * ∑ r ∈ Finset.Ico 1 (a / p), (r * p + k - 1) / k +
          (a - p) * (d - 1) / (2 * p) : ℕ) : ℚ) := by
    push_cast
    rw [hrat, hsum, hsum_r, hhap_q, hap_q, hdiv_cast]
    field_simp
    ring
  exact_mod_cast hrat_eq

/-- **Sharp `p ≤ K` Frobenius formula for almost arithmetic progressions with initial gaps**
(, `p ≤ K` branch with `K < a`):
`F(⟨a, h a + (K + 1) d, …, h a + k d⟩ / p)` equals
`⌈(a + ⌊K / p⌋ * p) / k⌉ * (h a / p) + a * (d - 1) / p + ⌊K / p⌋ * d`. -/
theorem numericalFrobenius_numericalQuotient_initialGaps_le {a h d K k p : ℕ}
    (ha : 2 ≤ a) (hh : 0 < h) (hd : 0 < d) (hk : 0 < k)
    (hKk : K ≤ (k - 1) / 2) (hp : 0 < p) (hpa : p ∣ a) (hpK : p ≤ K) (hKa : K < a)
    (hgcd :
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) = 1) :
    (numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
        h * a + d * (K + 1 + i.1)))) p).numericalFrobenius =
      (((a + (K / p) * p + k - 1) / k : ℕ) : ℤ) * ((h * a / p : ℕ) : ℤ) +
        ((a * (d - 1) / p : ℕ) : ℤ) + ((K / p : ℕ) : ℤ) * (d : ℤ) := by
  obtain ⟨hQ, _, hap_pos, hap_mem, hap_cop_d⟩ := initialGaps_quotient_setup ha hp hpa hgcd
  let Q : AddSubmonoid ℕ :=
    numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
      h * a + d * (K + 1 + i.1)))) p
  rw [numericalFrobenius_eq_sup_aperyElem_mul hQ hap_mem hap_pos hap_cop_d]
  set c : ℕ := K / p
  have hc1 : 1 ≤ c := Nat.div_pos hpK hp
  have hpa_eq : (a / p) * p = a := by rw [mul_comm]; exact Nat.mul_div_cancel' hpa
  have hca : c < a / p := by
    rw [Nat.div_lt_iff_lt_mul hp, hpa_eq]
    exact hKa
  have hsup : (Finset.range (a / p)).sup (fun r ↦ aperyElem Q (a / p) (d * r)) =
      ((a + c * p + k - 1) / k) * (h * a / p) + (a / p + c) * d := by
    have hc_val : aperyElem Q (a / p) (d * c) =
        ((a + c * p + k - 1) / k) * (h * a / p) + (a / p + c) * d :=
      aperyElem_initialGaps_of_le ha hh hk hKk hp hpa hKa hgcd hc1 hca le_rfl
    apply le_antisymm
    · refine Finset.sup_le fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp
      · by_cases hrc : r ≤ c
        · rw [aperyElem_initialGaps_of_le ha hh hk hKk hp hpa hKa hgcd hr_pos hr hrc]
          refine Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.div_le_div_right ?_))
            (Nat.mul_le_mul_right _ (Nat.add_le_add_left hrc _))
          have hmul : r * p ≤ c * p := Nat.mul_le_mul_right p hrc
          omega
        · have hcr : c + 1 ≤ r := by omega
          have hrp : K < r * p := by
            have hK_lt : K < (c + 1) * p := by
              rw [add_mul, one_mul]
              exact Nat.lt_div_mul_add hp
            exact lt_of_lt_of_le hK_lt (Nat.mul_le_mul_right p hcr)
          rw [aperyElem_initialGaps_of_gt ha hh hk hKk hp hpa hgcd hr hrp]
          refine Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.div_le_div_right ?_))
            (Nat.mul_le_mul_right _ (by omega))
          have hmul : r * p ≤ (a / p) * p := Nat.mul_le_mul_right p hr.le
          omega
    · rw [← hc_val]
      exact Finset.le_sup (f := fun r ↦ aperyElem Q (a / p) (d * r)) (Finset.mem_range.mpr hca)
  have hdiv_eq : a * (d - 1) / p = (a / p) * (d - 1) := by
    obtain ⟨q, rfl⟩ := hpa
    rw [mul_assoc, Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp]
  rw [hsup, hdiv_eq]
  push_cast [hd]
  ring

/-- **Sharp `p ≤ K` genus formula for almost arithmetic progressions with initial gaps**
(, `p ≤ K` branch with `K < a`):
`g(⟨a, h a + (K + 1) d, …, h a + k d⟩ / p)` equals
`h * (∑_{r=1}^{⌊K/p⌋} ⌈(a + rp)/k⌉ + ∑_{r=⌊K/p⌋+1}^{a/p - 1} ⌈rp/k⌉)`
`+ (a - p) * (d - 1) / (2 * p) + ⌊K / p⌋ * d`. -/
theorem numericalGenus_numericalQuotient_initialGaps_le {a h d K k p : ℕ}
    (ha : 2 ≤ a) (hh : 0 < h) (hd : 0 < d) (hk : 0 < k)
    (hKk : K ≤ (k - 1) / 2) (hp : 0 < p) (hpa : p ∣ a) (hpK : p ≤ K) (hKa : K < a)
    (hgcd :
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) = 1) :
    (numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
        h * a + d * (K + 1 + i.1)))) p).numericalGenus =
      h * (∑ r ∈ Finset.Ico 1 (K / p + 1), (a + r * p + k - 1) / k +
          ∑ r ∈ Finset.Ico (K / p + 1) (a / p), (r * p + k - 1) / k) +
        (a - p) * (d - 1) / (2 * p) + (K / p) * d := by
  obtain ⟨hQ, had, hap_pos, hap_mem, hap_cop_d⟩ := initialGaps_quotient_setup ha hp hpa hgcd
  let Q : AddSubmonoid ℕ :=
    numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
      h * a + d * (K + 1 + i.1)))) p
  have ha_pos : 0 < a := by omega
  have hrat := numericalGenus_cast_rat_eq_aperyElem_mul hQ hap_mem hap_pos hap_cop_d
  set c : ℕ := K / p
  have hc1 : 1 ≤ c := Nat.div_pos hpK hp
  have hpa_eq : (a / p) * p = a := by rw [mul_comm]; exact Nat.mul_div_cancel' hpa
  have hca : c < a / p := by
    rw [Nat.div_lt_iff_lt_mul hp, hpa_eq]
    exact hKa
  have hsplit := Finset.sum_Ico_consecutive (fun r ↦ (aperyElem Q (a / p) (d * r) : ℚ))
    (by omega : 1 ≤ c + 1) (by omega : c + 1 ≤ a / p)
  have hsum1 :
      ∑ r ∈ Finset.Ico 1 (c + 1), (aperyElem Q (a / p) (d * r) : ℚ) =
        ((h * a / p : ℕ) : ℚ) *
            (∑ r ∈ Finset.Ico 1 (c + 1), ((a + r * p + k - 1) / k : ℕ) : ℚ) +
          (c : ℚ) * ((a / p : ℕ) : ℚ) * (d : ℚ) +
          (d : ℚ) * ∑ r ∈ Finset.Ico 1 (c + 1), (r : ℚ) := by
    have hconst : ∑ _r ∈ Finset.Ico 1 (c + 1), ((a / p : ℕ) : ℚ) * (d : ℚ) =
        (c : ℚ) * ((a / p : ℕ) : ℚ) * (d : ℚ) := by
      simp only [Finset.sum_const, Nat.card_Ico, add_tsub_cancel_right, nsmul_eq_mul]
      ring
    rw [Finset.mul_sum, Finset.mul_sum, ← hconst, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    rw [aperyElem_initialGaps_of_le ha hh hk hKk hp hpa hKa hgcd hr.1 (by omega) (by omega)]
    push_cast
    ring
  have hsum2 :
      ∑ r ∈ Finset.Ico (c + 1) (a / p), (aperyElem Q (a / p) (d * r) : ℚ) =
        ((h * a / p : ℕ) : ℚ) *
            (∑ r ∈ Finset.Ico (c + 1) (a / p), ((r * p + k - 1) / k : ℕ) : ℚ) +
          (d : ℚ) * ∑ r ∈ Finset.Ico (c + 1) (a / p), (r : ℚ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    have hrp : K < r * p := by
      have hK_lt : K < (c + 1) * p := by
        rw [add_mul, one_mul]
        exact Nat.lt_div_mul_add hp
      exact lt_of_lt_of_le hK_lt (Nat.mul_le_mul_right p hr.1)
    rw [aperyElem_initialGaps_of_gt ha hh hk hKk hp hpa hgcd hr.2 hrp]
    push_cast
    ring
  have hsum_r_split :
      ∑ r ∈ Finset.Ico 1 (c + 1), (r : ℚ) + ∑ r ∈ Finset.Ico (c + 1) (a / p), (r : ℚ) =
        ∑ r ∈ Finset.Ico 1 (a / p), (r : ℚ) :=
    Finset.sum_Ico_consecutive (fun r ↦ (r : ℚ)) (by omega : 1 ≤ c + 1) (by omega : c + 1 ≤ a / p)
  have hsum_r : ∑ r ∈ Finset.Ico 1 (a / p), (r : ℚ) =
      ((a / p : ℕ) : ℚ) * (((a / p : ℕ) : ℚ) - 1) / 2 := by
    have h2 := two_mul_sum_Ico_one_rat (a / p) hap_pos
    linarith
  have hdvd_2p : 2 * p ∣ (a - p) * (d - 1) := two_mul_dvd_sub_mul_sub_one hpa had
  have hpa_le : p ≤ a := Nat.le_of_dvd ha_pos hpa
  have hap_q : ((a / p : ℕ) : ℚ) = (a : ℚ) / (p : ℚ) :=
    Nat.cast_div hpa (Nat.cast_ne_zero.mpr hp.ne')
  have hhap_q : ((h * a / p : ℕ) : ℚ) = (h : ℚ) * (a : ℚ) / (p : ℚ) := by
    rw [Nat.cast_div (dvd_mul_of_dvd_right hpa h) (Nat.cast_ne_zero.mpr hp.ne')]
    push_cast
    rfl
  have hdiv_cast : (((a - p) * (d - 1) / (2 * p) : ℕ) : ℚ) =
      ((a : ℚ) - (p : ℚ)) * ((d : ℚ) - 1) / (2 * (p : ℚ)) := by
    rw [Nat.cast_div hdvd_2p (by positivity)]
    push_cast [hpa_le, hd]
    rfl
  have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have ha_q : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
  have hsum_all :
      ∑ r ∈ Finset.Ico 1 (a / p), (aperyElem Q (a / p) (d * r) : ℚ) =
        ((h * a / p : ℕ) : ℚ) *
            ((∑ r ∈ Finset.Ico 1 (c + 1), ((a + r * p + k - 1) / k : ℕ) : ℚ) +
              (∑ r ∈ Finset.Ico (c + 1) (a / p), ((r * p + k - 1) / k : ℕ) : ℚ)) +
          (c : ℚ) * ((a / p : ℕ) : ℚ) * (d : ℚ) +
          (d : ℚ) * (((a / p : ℕ) : ℚ) * (((a / p : ℕ) : ℚ) - 1) / 2) := by
    rw [← hsplit, hsum1, hsum2, ← hsum_r, ← hsum_r_split]
    ring
  have hrat_eq :
      (Q.numericalGenus : ℚ) =
        ((h * (∑ r ∈ Finset.Ico 1 (c + 1), (a + r * p + k - 1) / k +
            ∑ r ∈ Finset.Ico (c + 1) (a / p), (r * p + k - 1) / k) +
          (a - p) * (d - 1) / (2 * p) + c * d : ℕ) : ℚ) := by
    push_cast
    rw [hrat, hsum_all, hhap_q, hap_q, hdiv_cast]
    field_simp
    ring
  exact_mod_cast hrat_eq

/-- **Piecewise Frobenius formula for almost arithmetic progressions with initial gaps**
(repaired Theorem  with `K < a`):
gives `F(⟨a, h a + (K + 1) d, …, h a + k d⟩ / p)` in both branches `K < p` and `p ≤ K`. -/
theorem numericalFrobenius_numericalQuotient_initialGaps {a h d K k p : ℕ}
    (ha : 2 ≤ a) (hh : 0 < h) (hd : 0 < d) (hk : 0 < k)
    (hKk : K ≤ (k - 1) / 2) (hp : 0 < p) (hpa : p ∣ a) (hKa : K < a)
    (hgcd :
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) = 1) :
    (numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
        h * a + d * (K + 1 + i.1)))) p).numericalFrobenius =
      if K < p then
        (((a - p + k - 1) / k : ℕ) : ℤ) * ((h * a / p : ℕ) : ℤ) +
          ((a * (d - 1) / p : ℕ) : ℤ) - (d : ℤ)
      else
        (((a + (K / p) * p + k - 1) / k : ℕ) : ℤ) * ((h * a / p : ℕ) : ℤ) +
          ((a * (d - 1) / p : ℕ) : ℤ) + ((K / p : ℕ) : ℤ) * (d : ℤ) := by
  by_cases hpK : K < p
  · simp only [hpK, ↓reduceIte]
    exact numericalFrobenius_numericalQuotient_initialGaps_gt ha hh hd hk hKk hp hpa hpK hgcd
  · simp only [hpK, ↓reduceIte]
    exact numericalFrobenius_numericalQuotient_initialGaps_le ha hh hd hk hKk hp hpa
      (le_of_not_gt hpK) hKa hgcd

/-- **Piecewise genus formula for almost arithmetic progressions with initial gaps**
(repaired Theorem  with `K < a`):
gives `g(⟨a, h a + (K + 1) d, …, h a + k d⟩ / p)` in both branches `K < p` and `p ≤ K`. -/
theorem numericalGenus_numericalQuotient_initialGaps {a h d K k p : ℕ}
    (ha : 2 ≤ a) (hh : 0 < h) (hd : 0 < d) (hk : 0 < k)
    (hKk : K ≤ (k - 1) / 2) (hp : 0 < p) (hpa : p ∣ a) (hKa : K < a)
    (hgcd :
      Nat.setGcd (insert a (Set.range fun i : Fin (k - K) ↦ h * a + d * (K + 1 + i.1))) = 1) :
    (numericalQuotient (AddSubmonoid.closure (insert a (Set.range fun i : Fin (k - K) ↦
        h * a + d * (K + 1 + i.1)))) p).numericalGenus =
      if K < p then
        h * ∑ r ∈ Finset.Ico 1 (a / p), (r * p + k - 1) / k + (a - p) * (d - 1) / (2 * p)
      else
        h * (∑ r ∈ Finset.Ico 1 (K / p + 1), (a + r * p + k - 1) / k +
            ∑ r ∈ Finset.Ico (K / p + 1) (a / p), (r * p + k - 1) / k) +
          (a - p) * (d - 1) / (2 * p) + (K / p) * d := by
  by_cases hpK : K < p
  · simp only [hpK, ↓reduceIte]
    exact numericalGenus_numericalQuotient_initialGaps_gt ha hh hd hk hKk hp hpa hpK hgcd
  · simp only [hpK, ↓reduceIte]
    exact numericalGenus_numericalQuotient_initialGaps_le ha hh hd hk hKk hp hpa
      (le_of_not_gt hpK) hKa hgcd

end InitialGapsMainTheorem

end Papers.arxiv_2312_06096
