module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Bounds
   for orders of zeros of a class of Eisenstein series and their applications on dual pairs of
   eta quotients", arXiv:2306.10218, https://arxiv.org/abs/2306.10218, DOI:
   https://doi.org/10.1090/proc/16533. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10218.EtaCuspOrder
public import Papers.arxiv_2306_10218.VanishingBound

/-!
# Candidate Elimination and Ligozat Classification for Primitive Eta Quotients

Formalization of Theorem 1.3 and the forward exponent classification feeding
Corollary 1.4 of Akbary–Aygin (`arXiv:2306.10218`).

## Main declarations

- `primitiveSpace_not_vanish_zero_and_one`, `primitiveSpace_not_vanish_penult_and_top`:
  adjacent-cusp nonvanishing constraints for primitive Eisenstein series in `𝒫_k(p^m)`.
- `valence_lt_bound_cases`: exact arithmetic reduction of Theorem 1.1 and the valence formula to
  the 9 candidate triples `(k, p, m)`.
- `no_etaQuotient_primitiveSpace_2_5`, `no_etaQuotient_primitiveSpace_2_25`,
  `no_etaQuotient_primitiveSpace_6_4`: elimination of the 3 non-surviving triples.
- `theorem_1_3`, `theorem_1_3_etaQuotient`: **Theorem 1.3**, restricting
  primitive prime-power eta quotients to `(k, p^m) ∈ {(2,4), (2,8), (2,9), (2,16), (4,2), (4,4)}`.
- `primitive_etaQuotient_2_4_exps`, `primitive_etaQuotient_2_8_exps`,
  `primitive_etaQuotient_2_9_exps`, `primitive_etaQuotient_2_16_exps`,
  `primitive_etaQuotient_4_2_exps`, `primitive_etaQuotient_4_4_exps`: complete Ligozat
  classification of exponent tuples on all 6 surviving pairs.

## Axioms

All results in this module use only standard Lean axioms.
-/

public section

open scoped ArithmeticFunction.sigma MatrixGroups ModularForm Manifold Pointwise Topology
open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti.ModularForm (CuspTranslationOrbit orderAtCuspTranslationOrbit
  orderAtCuspTranslationOrbit_nonneg)

namespace Papers.arxiv_2306_10218

/-! ### Adjacent-cusp nonvanishing for primitive Eisenstein series -/

private lemma bernoulli_factor_ne_zero {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) :
    (-(bernoulli k : ℂ) / (2 * (k : ℂ))) ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast bernoulli_ne_zero_of_even_pos hk hk2))
    (mul_ne_zero two_ne_zero (by exact_mod_cast (show k ≠ 0 by omega)))

private lemma prime_pow_constCoeff_sum_eq_zero {p : ℕ} (hp : p.Prime) {m k i : ℕ}
    (hk : Even k) (hk2 : 2 ≤ k)
    {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k} {r : ℕ → ℚ}
    (hr2 : k = 2 → ∑ t ∈ (p ^ m).divisors, r t / (t : ℚ) = 0)
    (hfeq : ∀ z : ℍ, f z = ∑ t ∈ (p ^ m).divisors.attach,
      (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z))
    {M : SL(2, ℤ)} (hM : M 1 0 = (p ^ i : ℤ))
    (hord : 1 ≤ orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z (p ^ m) M)) :
    ∑ j ∈ Finset.range (m + 1),
      (if j ≤ i then (1 : ℂ) else (((p : ℂ) ^ (j - i)) ^ k)⁻¹) * (r (p ^ j) : ℂ) = 0 := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have hc0 : PowerSeries.coeff 0
      (UpperHalfPlane.qExpansion (((p ^ m) / Nat.gcd (p ^ m) ((M 1 0).natAbs ^ 2) : ℕ) : ℝ)
        ((f : ℍ → ℂ) ∣[(k : ℤ)] M)) = 0 :=
    qExpansion_coeff_eq_zero_of_lt_orderAtCuspTranslationOrbit f M (n := 0) (by omega)
  rw [eisensteinSpace_prime_pow_constCoeff_eq hp hk hk2 f r hr2 hfeq hM] at hc0
  exact (mul_eq_zero.mp hc0).resolve_left (bernoulli_factor_ne_zero hk hk2)

private lemma prime_pow_constCoeff_prefix_eq_zero {p : ℕ} (hp : p.Prime) {m k i : ℕ}
    (hk2 : 2 ≤ k) (hi : i < m) (r : ℕ → ℚ)
    (hSi : ∑ j ∈ Finset.range (m + 1),
      (if j ≤ i then (1 : ℂ) else (((p : ℂ) ^ (j - i)) ^ k)⁻¹) * (r (p ^ j) : ℂ) = 0)
    (hSi1 : ∑ j ∈ Finset.range (m + 1),
      (if j ≤ i + 1 then (1 : ℂ) else (((p : ℂ) ^ (j - (i + 1))) ^ k)⁻¹) * (r (p ^ j) : ℂ) =
      0) :
    ∑ j ∈ Finset.range (i + 1), (r (p ^ j) : ℂ) = 0 := by
  let α : ℂ := ((p : ℂ) ^ k)⁻¹
  have hpk_ne_one : (p : ℂ) ^ k ≠ 1 := by
    have hgt : 1 < p ^ k :=
      lt_of_lt_of_le hp.one_lt (by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ k by omega))
    exact_mod_cast hgt.ne'
  have h1α : 1 - α ≠ 0 := fun h ↦
    hpk_ne_one (by simpa [α] using congrArg Inv.inv (sub_eq_zero.mp h).symm)
  have hsub :
      (∑ j ∈ Finset.range (m + 1),
        (if j ≤ i then (1 : ℂ) else (((p : ℂ) ^ (j - i)) ^ k)⁻¹) * (r (p ^ j) : ℂ)) -
      α * (∑ j ∈ Finset.range (m + 1),
        (if j ≤ i + 1 then (1 : ℂ) else (((p : ℂ) ^ (j - (i + 1))) ^ k)⁻¹) *
          (r (p ^ j) : ℂ)) =
      (1 - α) * ∑ j ∈ Finset.range (i + 1), (r (p ^ j) : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_subset (Finset.range_mono (show i + 1 ≤ m + 1 by omega))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [hji, show j ≤ i + 1 by omega]; ring
    · intro j _ hnot
      have hnot_le : ¬ j ≤ i := by simp only [Finset.mem_range, not_lt] at hnot; omega
      simp only [hnot_le, ite_false]
      by_cases hji1 : j ≤ i + 1
      · obtain rfl : j = i + 1 := by omega
        simp [α]
      · simp only [hji1, ite_false]
        rw [show ((p : ℂ) ^ (j - i)) ^ k = (p : ℂ) ^ k * ((p : ℂ) ^ (j - (i + 1))) ^ k by
          rw [← mul_pow, ← pow_succ', show j - (i + 1) + 1 = j - i by omega], mul_inv]
        simp only [α]; ring
  rw [hSi, hSi1, mul_zero, sub_zero] at hsub
  exact (mul_eq_zero.mp hsub.symm).resolve_left h1α

/-- A primitive Eisenstein series in `𝒫_k(p^m)` (`m ≥ 1`, `k ≥ 2` even) cannot vanish
simultaneously at a cusp with `M₀ 1 0 = 1` and a cusp with `M₁ 1 0 = p`. -/
theorem primitiveSpace_not_vanish_zero_and_one {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m)
    {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k}
    (hf : f ∈ primitiveSpace k (p ^ m))
    {M₀ M₁ : SL(2, ℤ)} (hM₀ : M₀ 1 0 = 1) (hM₁ : M₁ 1 0 = (p : ℤ)) :
    ¬ (1 ≤ orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z (p ^ m) M₀) ∧
      1 ≤ orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z (p ^ m) M₁)) := by
  obtain ⟨hf_eis, hf_not_old⟩ := mem_primitiveSpace_iff.mp hf
  obtain ⟨r, hr2, hfeq⟩ := mem_eisensteinSpace_iff.mp hf_eis
  rintro ⟨hord₀, hord₁⟩
  have hS0 := prime_pow_constCoeff_sum_eq_zero hp hk hk2 hr2 hfeq
    (i := 0) (by simpa using hM₀) hord₀
  have hS1 := prime_pow_constCoeff_sum_eq_zero hp hk hk2 hr2 hfeq
    (i := 1) (by simpa using hM₁) hord₁
  have hpref := prime_pow_constCoeff_prefix_eq_zero hp hk2 (i := 0) (by omega) r hS0 hS1
  have hr1 : r 1 = 0 := by exact_mod_cast (by simpa using hpref : (r 1 : ℂ) = 0)
  exact hf_not_old (mem_oldSpace_of_coeff_one_eq_zero hp hm hk2 hr2 hfeq hr1)

/-- A primitive Eisenstein series in `𝒫_k(p^m)` (`m ≥ 1`, `k ≥ 2` even) cannot vanish
simultaneously at a cusp with `M₁ 1 0 = p^(m - 1)` and a cusp with `M₂ 1 0 = p^m`. -/
theorem primitiveSpace_not_vanish_penult_and_top {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m)
    {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k}
    (hf : f ∈ primitiveSpace k (p ^ m))
    {M₁ M₂ : SL(2, ℤ)} (hM₁ : M₁ 1 0 = (p ^ (m - 1) : ℤ)) (hM₂ : M₂ 1 0 = (p ^ m : ℤ)) :
    ¬ (1 ≤ orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z (p ^ m) M₁) ∧
      1 ≤ orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z (p ^ m) M₂)) := by
  obtain ⟨hf_eis, hf_not_old⟩ := mem_primitiveSpace_iff.mp hf
  obtain ⟨r, hr2, hfeq⟩ := mem_eisensteinSpace_iff.mp hf_eis
  rintro ⟨hord₁, hord₂⟩
  have hS1 := prime_pow_constCoeff_sum_eq_zero hp hk hk2 hr2 hfeq hM₁ hord₁
  have hS2 := prime_pow_constCoeff_sum_eq_zero hp hk hk2 hr2 hfeq hM₂ hord₂
  have hS2' : ∑ j ∈ Finset.range (m + 1),
      (if j ≤ (m - 1) + 1 then (1 : ℂ) else (((p : ℂ) ^ (j - ((m - 1) + 1))) ^ k)⁻¹) *
        (r (p ^ j) : ℂ) = 0 := by
    simpa only [Nat.sub_add_cancel hm] using hS2
  have hpref := prime_pow_constCoeff_prefix_eq_zero hp hk2 (i := m - 1) (by omega) r hS1 hS2'
  rw [Nat.sub_add_cancel hm] at hpref
  have htot : ∑ j ∈ Finset.range (m + 1), (r (p ^ j) : ℂ) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun j hj ↦ ?_) hS2
    simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
  rw [Finset.sum_range_succ, hpref, zero_add] at htot
  have hrm : r (p ^ m) = 0 := by exact_mod_cast htot
  exact hf_not_old (mem_oldSpace_of_coeff_top_eq_zero hp hm hk2 hr2 hfeq hrm)

/-! ### Exact arithmetic reduction of the valence inequality -/

/-- Comparing Theorem 1.1 with the valence formula for an eta quotient in `𝒫_k(p^m)` (`p` prime,
`k ≥ 2` even) restricts `(k, p, m)` to 9 exact triples. -/
theorem valence_lt_bound_cases {p : ℕ} (hp : p.Prime) (m : ℕ) {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k}
    (hf : f ∈ primitiveSpace k (p ^ m))
    (heta : ∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∃ r : ℕ → ℤ, ∀ z : ℍ, f z = c₀ * etaQuotient (p ^ m) r z) :
    (k, p, m) = (2, 2, 2) ∨ (k, p, m) = (2, 2, 3) ∨ (k, p, m) = (2, 2, 4) ∨
      (k, p, m) = (2, 3, 2) ∨ (k, p, m) = (2, 5, 1) ∨ (k, p, m) = (2, 5, 2) ∨
      (k, p, m) = (4, 2, 1) ∨ (k, p, m) = (4, 2, 2) ∨ (k, p, m) = (6, 2, 2) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  obtain ⟨c₀, hc₀, r, hfeq⟩ := heta
  have hf_nz : ∀ z : ℍ, f z ≠ 0 := fun z ↦ by
    rw [hfeq z]; exact mul_ne_zero hc₀ (etaQuotient_ne_zero _ _ _)
  have hf0 : f ≠ 0 := fun h ↦ hf_nz UpperHalfPlane.I (by rw [h]; rfl)
  have hval := sum_orderAtCuspTranslationOrbit_of_ne_zero_prime_pow hp m f hf_nz
  have hbd := theorem_1_1 hp m hk hk2 hf hf0
  set S : ℤ := ∑ c : CuspTranslationOrbit ((Gamma0 (p ^ m)).map (mapGL ℝ)),
    orderAtCuspTranslationOrbit f c
  have hSq : (S : ℚ) = ∑ c : CuspTranslationOrbit ((Gamma0 (p ^ m)).map (mapGL ℝ)),
      (orderAtCuspTranslationOrbit f c : ℚ) := by simp [S]
  rw [← hSq] at hval
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp only [↓reduceIte, pow_zero, Int.cast_natCast] at hval hbd
    have h12 : (12 : ℤ) * S = (k : ℤ) := by
      exact_mod_cast (show (12 : ℚ) * (S : ℚ) = (k : ℚ) by linarith)
    omega
  · have hm0 : m ≠ 0 := hmpos.ne'
    have hpm1 : p ^ m ≠ 1 := (one_lt_pow₀ hp.one_lt hm0).ne'
    simp only [hm0, ↓reduceIte, Int.cast_natCast] at hval
    rw [ite_eq_right hpm1] at hbd
    have h12 : (12 : ℤ) * S = (k : ℤ) * (((p ^ m : ℕ) : ℤ) + ((p ^ (m - 1) : ℕ) : ℤ)) := by
      exact_mod_cast (show (12 : ℚ) * (S : ℚ) =
        (k : ℚ) * (((p ^ m : ℕ) : ℚ) + ((p ^ (m - 1) : ℕ) : ℚ)) by linarith)
    have hpow_fac : p ^ m + p ^ (m - 1) = p ^ (m - 1) * (p + 1) := by
      rw [mul_add, mul_one, ← pow_succ, Nat.sub_add_cancel hmpos]
    have hS_nonneg : 0 ≤ S := by
      have hpos : (0 : ℤ) ≤ (k : ℤ) * (((p ^ m : ℕ) : ℤ) + ((p ^ (m - 1) : ℕ) : ℤ)) := by
        positivity
      omega
    have hS_nat : 12 * S.toNat = k * (p ^ (m - 1) * (p + 1)) := by
      have hcast : ((12 * S.toNat : ℕ) : ℤ) = ((k * (p ^ (m - 1) * (p + 1)) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Int.toNat_of_nonneg hS_nonneg, h12, ← Nat.cast_add,
          hpow_fac, ← Nat.cast_mul]
      exact_mod_cast hcast
    obtain ⟨t, rfl⟩ := hk
    by_cases h4 : p ^ m = 4
    · rw [ite_eq_left h4] at hbd
      have hdvd : p ∣ 2 ^ 2 := by
        rw [show 2 ^ 2 = 4 by norm_num, ← h4]; exact dvd_pow_self p hm0
      obtain rfl : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)
      obtain rfl : m = 2 := Nat.pow_right_injective (by norm_num) (show 2 ^ m = 2 ^ 2 from h4)
      have hlt : S.toNat < 4 := by omega
      rcases (show t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl <;> simp
    · rw [ite_eq_right h4] at hbd
      have hlt_nat : (t + t) * (p ^ (m - 1) * (p + 1)) <
          12 * (p ^ ((m - 1) / 2) * (p ^ (m - 1 - 2 * ((m - 1) / 2)) + 1)) := by
        have hS_lt : S.toNat < p ^ ((m - 1) / 2) * (p ^ (m - 1 - 2 * ((m - 1) / 2)) + 1) := by
          have : (S : ℤ) < ((p ^ ((m - 1) / 2) * (p ^ (m - 1 - 2 * ((m - 1) / 2)) + 1) : ℕ) : ℤ) :=
            by push_cast; exact hbd
          omega
        omega
      have hp2 : 2 ≤ p := hp.two_le
      rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨h, rfl⟩
      · obtain ⟨h, hm_eq⟩ : ∃ h, m = 2 * h + 2 := ⟨q - 1, by omega⟩
        subst hm_eq
        rw [show (2 * h + 2 - 1) / 2 = h by omega,
          show 2 * h + 2 - 1 - 2 * h = 1 by omega, pow_one,
          show 2 * h + 2 - 1 = h + (h + 1) by omega, pow_add] at hlt_nat
        have hcancel : (t + t) * p ^ (h + 1) < 12 := by
          apply Nat.lt_of_mul_lt_mul_left (a := p ^ h * (p + 1))
          have hlhs : p ^ h * (p + 1) * ((t + t) * p ^ (h + 1)) =
              (t + t) * (p ^ h * p ^ (h + 1) * (p + 1)) := by ring
          have hrhs : p ^ h * (p + 1) * 12 = 12 * (p ^ h * (p + 1)) := by ring
          rw [hlhs, hrhs]; exact hlt_nat
        have hh : h ≤ 1 := by
          by_contra hh2
          have hpow : 8 ≤ p ^ (h + 1) :=
            le_trans (by norm_num : 8 ≤ 2 ^ 3)
              (le_trans (Nat.pow_le_pow_left hp2 3) (Nat.pow_le_pow_right hp.pos (by omega)))
          nlinarith
        rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
        · simp only [Nat.mul_zero, zero_add, pow_one] at h4 hcancel
          have hp_ne2 : p ≠ 2 := fun h2' ↦ h4 (by subst h2'; norm_num)
          have hp_le5 : p ≤ 5 := by nlinarith
          have hp_ne4 : p ≠ 4 := fun h4' ↦ by subst h4'; exact absurd hp (by decide)
          rcases (show p = 3 ∨ p = 5 by omega) with rfl | rfl <;>
            · obtain rfl : t = 1 := by omega
              simp
        · simp only [show (1 : ℕ) + 1 = 2 by rfl] at hcancel
          obtain rfl : p = 2 := by
            by_contra hpne; have : 3 ≤ p := by omega
            nlinarith
          obtain rfl : t = 1 := by omega
          simp
      · rw [show (2 * h + 1 - 1) / 2 = h by omega,
          show 2 * h + 1 - 1 - 2 * h = 0 by omega, pow_zero,
          show 2 * h + 1 - 1 = h + h by omega, pow_add] at hlt_nat
        have hcancel : (t + t) * p ^ h * (p + 1) < 24 := by
          apply Nat.lt_of_mul_lt_mul_left (a := p ^ h)
          have hlhs : p ^ h * ((t + t) * p ^ h * (p + 1)) =
              (t + t) * (p ^ h * p ^ h * (p + 1)) := by ring
          have hrhs : p ^ h * 24 = 12 * (p ^ h * (1 + 1)) := by ring
          rw [hlhs, hrhs]; exact hlt_nat
        have hh : h ≤ 1 := by
          by_contra hh2
          have hpow : 4 ≤ p ^ h :=
            le_trans (by norm_num : 4 ≤ 2 ^ 2)
              (le_trans (Nat.pow_le_pow_left hp2 2) (Nat.pow_le_pow_right hp.pos (by omega)))
          have h24 : 2 * 4 * 3 ≤ (t + t) * p ^ h * (p + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul hk2 hpow) (by omega)
          omega
        rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
        · simp only [Nat.mul_zero, zero_add, pow_zero, mul_one, one_mul, Nat.sub_self]
            at hS_nat hcancel
          have hprod12 : (t + t) * (p + 1) = 12 := by
            have : 0 < (t + t) * (p + 1) := by nlinarith
            omega
          have ht3 : (t + t) * 3 ≤ 12 :=
            le_trans (Nat.mul_le_mul_left _ (by omega)) hprod12.le
          rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
          · obtain rfl : p = 5 := by omega
            simp
          · obtain rfl : p = 2 := by omega
            simp
        · simp only [pow_one] at hcancel
          obtain rfl : p = 2 := by
            by_contra hpne; have : 3 ≤ p := by omega
            nlinarith
          obtain rfl : t = 1 := by omega
          simp

/-! ### Explicit cusp lists and weighted cusp-order sums for `N ∈ {2, 4, 5, 8, 9, 16, 25}` -/

private def sl2zCusp (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using h⟩

private lemma etaQuotient_order_eq_of_entry_eq {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ}
    (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient N r z) {M₁ M₂ : SL(2, ℤ)} (h : M₁ 1 0 = M₂ 1 0) :
    orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N M₁) =
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N M₂) := by
  have h1 := etaQuotient_orderAtCuspTranslationOrbit f hc₀ hfeq M₁
  have h2 := etaQuotient_orderAtCuspTranslationOrbit f hc₀ hfeq M₂
  rw [h] at h1; omega

private lemma etaQuotient_list_valence_sum {p : ℕ} (hp : p.Prime) {m N : ℕ} (hm : 1 ≤ m)
    (hN : p ^ m = N) [NeZero N] {k : ℤ} (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ} (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient N r z)
    (L : List SL(2, ℤ)) (hnd : (L.map (gamma0CuspOfSL2Z N)).Nodup)
    (hlen : L.length = p ^ ((m - 1) / 2) * (p ^ (m - 1 - 2 * ((m - 1) / 2)) + 1)) :
    12 * (L.map (fun M ↦ orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N M))).sum =
      k * (((p ^ m : ℕ) : ℤ) + ((p ^ (m - 1) : ℕ) : ℤ)) := by
  classical
  subst hN
  have hf_nz : ∀ z : ℍ, f z ≠ 0 := fun z ↦ by
    rw [hfeq z]; exact mul_ne_zero hc₀ (etaQuotient_ne_zero _ _ _)
  have hval := sum_orderAtCuspTranslationOrbit_of_ne_zero_prime_pow hp m f hf_nz
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte] at hval
  have h12 : (12 : ℚ) * ∑ c : CuspTranslationOrbit ((Gamma0 (p ^ m)).map (mapGL ℝ)),
        (orderAtCuspTranslationOrbit f c : ℚ) =
      (k : ℚ) * (((p ^ m : ℕ) : ℚ) + ((p ^ (m - 1) : ℕ) : ℚ)) := by linarith
  have hZ : 12 * ∑ c : CuspTranslationOrbit ((Gamma0 (p ^ m)).map (mapGL ℝ)),
        orderAtCuspTranslationOrbit f c =
      k * (((p ^ m : ℕ) : ℤ) + ((p ^ (m - 1) : ℕ) : ℤ)) := by
    exact_mod_cast (show ((12 * ∑ c : CuspTranslationOrbit ((Gamma0 (p ^ m)).map (mapGL ℝ)),
          orderAtCuspTranslationOrbit f c : ℤ) : ℚ) =
        ((k * (((p ^ m : ℕ) : ℤ) + ((p ^ (m - 1) : ℕ) : ℤ)) : ℤ) : ℚ) by
      simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_add, Int.cast_natCast]
        using h12)
  let s : Finset (CuspTranslationOrbit ((Gamma0 (p ^ m)).map (mapGL ℝ))) :=
    (L.map (gamma0CuspOfSL2Z (p ^ m))).toFinset
  have hscard : s.card = Fintype.card (CuspTranslationOrbit ((Gamma0 (p ^ m)).map (mapGL ℝ))) := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen, ← Nat.card_eq_fintype_card,
      card_cuspTranslationOrbit_Gamma0_prime_pow hp hm]
  rw [← Finset.eq_univ_of_card s hscard, List.sum_toFinset _ hnd, List.map_map] at hZ
  exact hZ

private lemma cuspSum_etaQuotient_2 {k : ℤ} (f : ModularForm ((Gamma0 2).map (mapGL ℝ)) k)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ} (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient 2 r z) :
    12 * (orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 2 (sl2zUnitCusp 1)) +
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 2 (sl2zUnitCusp 2))) = 3 * k := by
  have h := etaQuotient_list_valence_sum Nat.prime_two (m := 1) le_rfl (by norm_num) f hc₀ hfeq
    [sl2zUnitCusp 1, sl2zUnitCusp 2] (by
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_false_eq_true, List.nodup_nil, and_true]
      intro h; rw [gamma0CuspOfSL2Z_eq_iff, TauCeti.cuspOrbitOfSL2Z_Gamma0_eq_iff] at h
      obtain ⟨j, q, hq⟩ := h; simp only [sl2zUnitCusp_10, sl2zUnitCusp_11] at hq; omega)
    (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  norm_num at h; linarith

private lemma cuspSum_etaQuotient_4 {k : ℤ} (f : ModularForm ((Gamma0 4).map (mapGL ℝ)) k)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ} (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient 4 r z) :
    12 * (orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 4 (sl2zUnitCusp 1)) +
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 4 (sl2zUnitCusp 2)) +
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 4 (sl2zUnitCusp 4))) = 6 * k := by
  have ⟨h01, h02, h12⟩ := cuspTranslationOrbit_Gamma0_four_pairwise_ne
  have h := etaQuotient_list_valence_sum Nat.prime_two (m := 2) (by omega) (by norm_num) f hc₀ hfeq
    [sl2zUnitCusp 1, sl2zUnitCusp 2, sl2zUnitCusp 4] (by simp [h01, h02, h12]) (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  norm_num at h; linarith

private lemma cuspSum_etaQuotient_5 {k : ℤ} (f : ModularForm ((Gamma0 5).map (mapGL ℝ)) k)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ} (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient 5 r z) :
    12 * (orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 5 (sl2zUnitCusp 1)) +
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 5 (sl2zUnitCusp 5))) = 6 * k := by
  have h := etaQuotient_list_valence_sum Nat.prime_five (m := 1) le_rfl (by norm_num) f hc₀ hfeq
    [sl2zUnitCusp 1, sl2zUnitCusp 5] (by
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_false_eq_true, List.nodup_nil, and_true]
      intro h; rw [gamma0CuspOfSL2Z_eq_iff, TauCeti.cuspOrbitOfSL2Z_Gamma0_eq_iff] at h
      obtain ⟨j, q, hq⟩ := h; simp only [sl2zUnitCusp_10, sl2zUnitCusp_11] at hq; omega)
    (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  norm_num at h; linarith

private lemma cuspSum_etaQuotient_8 {k : ℤ} (f : ModularForm ((Gamma0 8).map (mapGL ℝ)) k)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ} (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient 8 r z) :
    12 * (orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 8 (sl2zUnitCusp 1)) +
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 8 (sl2zUnitCusp 2)) +
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 8 (sl2zUnitCusp 4)) +
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 8 (sl2zUnitCusp 8))) = 12 * k := by
  have h := etaQuotient_list_valence_sum Nat.prime_two (m := 3) (by omega) (by norm_num) f hc₀ hfeq
    [sl2zUnitCusp 1, sl2zUnitCusp 2, sl2zUnitCusp 4, sl2zUnitCusp 8] (by
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h <;>
        rw [gamma0CuspOfSL2Z_eq_iff, TauCeti.cuspOrbitOfSL2Z_Gamma0_eq_iff] at h <;>
        obtain ⟨j, q, hq⟩ := h <;> simp only [sl2zUnitCusp_10, sl2zUnitCusp_11] at hq <;> omega)
    (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  norm_num at h; linarith

private lemma cuspSum_etaQuotient_9 {k : ℤ} (f : ModularForm ((Gamma0 9).map (mapGL ℝ)) k)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ} (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient 9 r z) :
    12 * (orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 9 (sl2zUnitCusp 1)) +
      2 * orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 9 (sl2zUnitCusp 3)) +
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 9 (sl2zUnitCusp 9))) = 12 * k := by
  let M3' : SL(2, ℤ) := sl2zCusp 2 1 3 2 (by norm_num)
  have h30 : M3' 1 0 = 3 := by simp [M3', sl2zCusp]
  have h31 : M3' 1 1 = 2 := by simp [M3', sl2zCusp]
  have h := etaQuotient_list_valence_sum Nat.prime_three (m := 2) (by omega) (by norm_num) f hc₀
    hfeq [sl2zUnitCusp 1, sl2zUnitCusp 3, M3', sl2zUnitCusp 9] (by
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h <;>
        rw [gamma0CuspOfSL2Z_eq_iff, TauCeti.cuspOrbitOfSL2Z_Gamma0_eq_iff] at h <;>
        obtain ⟨j, q, hq⟩ := h <;>
        simp only [sl2zUnitCusp_10, sl2zUnitCusp_11, h30, h31] at hq <;> omega)
    (by decide)
  have heq3 : orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 9 M3') =
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 9 (sl2zUnitCusp 3)) :=
    etaQuotient_order_eq_of_entry_eq f hc₀ hfeq (by rw [h30, sl2zUnitCusp_10])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, heq3] at h
  norm_num at h; linarith

private lemma cuspSum_etaQuotient_16 {k : ℤ} (f : ModularForm ((Gamma0 16).map (mapGL ℝ)) k)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ} (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient 16 r z) :
    12 * (orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 16 (sl2zUnitCusp 1)) +
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 16 (sl2zUnitCusp 2)) +
      2 * orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 16 (sl2zUnitCusp 4)) +
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 16 (sl2zUnitCusp 8)) +
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 16 (sl2zUnitCusp 16))) = 24 * k := by
  let M4' : SL(2, ℤ) := sl2zCusp 3 2 4 3 (by norm_num)
  have h40 : M4' 1 0 = 4 := by simp [M4', sl2zCusp]
  have h41 : M4' 1 1 = 3 := by simp [M4', sl2zCusp]
  have h := etaQuotient_list_valence_sum Nat.prime_two (m := 4) (by omega) (by norm_num) f hc₀ hfeq
    [sl2zUnitCusp 1, sl2zUnitCusp 2, sl2zUnitCusp 4, M4', sl2zUnitCusp 8, sl2zUnitCusp 16] (by
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h <;>
        rw [gamma0CuspOfSL2Z_eq_iff, TauCeti.cuspOrbitOfSL2Z_Gamma0_eq_iff] at h <;>
        obtain ⟨j, q, hq⟩ := h <;>
        simp only [sl2zUnitCusp_10, sl2zUnitCusp_11, h40, h41] at hq <;> omega)
    (by decide)
  have heq4 : orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 16 M4') =
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 16 (sl2zUnitCusp 4)) :=
    etaQuotient_order_eq_of_entry_eq f hc₀ hfeq (by rw [h40, sl2zUnitCusp_10])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, heq4] at h
  norm_num at h; linarith

private lemma cuspSum_etaQuotient_25 {k : ℤ} (f : ModularForm ((Gamma0 25).map (mapGL ℝ)) k)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ} (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient 25 r z) :
    12 * (orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 25 (sl2zUnitCusp 1)) +
      4 * orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 25 (sl2zUnitCusp 5)) +
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 25 (sl2zUnitCusp 25))) = 30 * k := by
  let M5a : SL(2, ℤ) := sl2zCusp 3 1 5 2 (by norm_num)
  let M5b : SL(2, ℤ) := sl2zCusp 2 1 5 3 (by norm_num)
  let M5c : SL(2, ℤ) := sl2zCusp 4 3 5 4 (by norm_num)
  have ha0 : M5a 1 0 = 5 := by simp [M5a, sl2zCusp]
  have ha1 : M5a 1 1 = 2 := by simp [M5a, sl2zCusp]
  have hb0 : M5b 1 0 = 5 := by simp [M5b, sl2zCusp]
  have hb1 : M5b 1 1 = 3 := by simp [M5b, sl2zCusp]
  have hc0' : M5c 1 0 = 5 := by simp [M5c, sl2zCusp]
  have hc1' : M5c 1 1 = 4 := by simp [M5c, sl2zCusp]
  have h := etaQuotient_list_valence_sum Nat.prime_five (m := 2) (by omega) (by norm_num) f hc₀
    hfeq [sl2zUnitCusp 1, sl2zUnitCusp 5, M5a, M5b, M5c, sl2zUnitCusp 25] (by
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h <;>
        rw [gamma0CuspOfSL2Z_eq_iff, TauCeti.cuspOrbitOfSL2Z_Gamma0_eq_iff] at h <;>
        obtain ⟨j, q, hq⟩ := h <;>
        simp only [sl2zUnitCusp_10, sl2zUnitCusp_11, ha0, ha1, hb0, hb1, hc0', hc1'] at hq <;>
        omega)
    (by decide)
  have heqa : orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 25 M5a) =
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 25 (sl2zUnitCusp 5)) :=
    etaQuotient_order_eq_of_entry_eq f hc₀ hfeq (by rw [ha0, sl2zUnitCusp_10])
  have heqb : orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 25 M5b) =
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 25 (sl2zUnitCusp 5)) :=
    etaQuotient_order_eq_of_entry_eq f hc₀ hfeq (by rw [hb0, sl2zUnitCusp_10])
  have heqc : orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 25 M5c) =
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 25 (sl2zUnitCusp 5)) :=
    etaQuotient_order_eq_of_entry_eq f hc₀ hfeq (by rw [hc0', sl2zUnitCusp_10])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    heqa, heqb, heqc] at h
  norm_num at h; linarith

/-! ### Level-normalized cusp-order and Ligozat helpers -/

private lemma ord_le_one {N k : ℕ} {f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k}
    (hf : f ∈ primitiveSpace k N) {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m) (hN : p ^ m = N)
    (h4 : N ≠ 4) (hk : Even k) (hk2 : 2 ≤ k) (c : ℤ) :
    orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N (sl2zUnitCusp c)) ≤ 1 := by
  subst hN
  exact orderAtCuspTranslationOrbit_le_one_of_mem_primitiveSpace hp m h4 hk hk2 hf
    (ne_zero_of_mem_primitiveSpace_prime_pow hp hm hf) _

private lemma not_vanish_01 {N k : ℕ} {f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k}
    (hf : f ∈ primitiveSpace k N) {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m) (hN : p ^ m = N)
    (hk : Even k) (hk2 : 2 ≤ k) (c₁ : ℤ) (hc₁ : c₁ = (p : ℤ)) :
    ¬ (1 ≤ orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N (sl2zUnitCusp 1)) ∧
      1 ≤ orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N (sl2zUnitCusp c₁))) := by
  subst hN
  exact primitiveSpace_not_vanish_zero_and_one hp hm hk hk2 hf (sl2zUnitCusp_10 1)
    (by rw [sl2zUnitCusp_10, hc₁])

private lemma not_vanish_top {N k : ℕ} {f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k}
    (hf : f ∈ primitiveSpace k N) {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m) (hN : p ^ m = N)
    (hk : Even k) (hk2 : 2 ≤ k) (c₁ c₂ : ℤ)
    (hc₁ : c₁ = (p ^ (m - 1) : ℤ)) (hc₂ : c₂ = (p ^ m : ℤ)) :
    ¬ (1 ≤ orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N (sl2zUnitCusp c₁)) ∧
      1 ≤ orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N (sl2zUnitCusp c₂))) := by
  subst hN
  exact primitiveSpace_not_vanish_penult_and_top hp hm hk hk2 hf
    (by rw [sl2zUnitCusp_10, hc₁]) (by rw [sl2zUnitCusp_10, hc₂])

private lemma ligozat_eq {N : ℕ} {k : ℤ} (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ} (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient N r z)
    {p : ℕ} (hp : p.Prime) {m i : ℕ} (hN : p ^ m = N) (c : ℤ) (hc : c = (p ^ i : ℤ)) :
    24 * orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N (sl2zUnitCusp c)) =
      ∑ j ∈ Finset.range (m + 1),
        (p ^ (2 * min i j + m - j - min (2 * i) m) : ℤ) * r (p ^ j) := by
  subst hN
  exact etaQuotient_orderAtCuspTranslationOrbit_prime_pow hp f hc₀ hfeq
    (by rw [sl2zUnitCusp_10, hc])

/-! ### Elimination of `(2, 5)`, `(2, 25)`, `(6, 4)` and Theorem 1.3 -/

/-- There is no eta quotient (nor nonzero scalar multiple) in `𝒫_2(5)`. -/
theorem no_etaQuotient_primitiveSpace_2_5
    {f : ModularForm ((Gamma0 5).map (mapGL ℝ)) 2}
    (hf : f ∈ primitiveSpace 2 5) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ}
    (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient 5 r z) : False := by
  have hsum := cuspSum_etaQuotient_5 f hc₀ hfeq
  have h0 := orderAtCuspTranslationOrbit_nonneg f (gamma0CuspOfSL2Z 5 (sl2zUnitCusp 1))
  have h1 := orderAtCuspTranslationOrbit_nonneg f (gamma0CuspOfSL2Z 5 (sl2zUnitCusp 5))
  obtain ⟨hf_eis, hf_not_old⟩ := mem_primitiveSpace_iff.mp hf
  obtain ⟨α, hα2, hαeq⟩ := mem_eisensteinSpace_iff.mp hf_eis
  have hlin : α 1 + α 5 / 5 = 0 := by
    have h := hα2 rfl
    rw [show (5 : ℕ).divisors = {1, 5} by decide, Finset.sum_pair (by norm_num)] at h
    simpa using h
  have hα1_zero : α 1 = 0 := by
    rcases (show 1 ≤ orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 5 (sl2zUnitCusp 1)) ∨
        1 ≤ orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 5 (sl2zUnitCusp 5)) by omega)
      with hv0 | hv1
    · have hS0 := prime_pow_constCoeff_sum_eq_zero Nat.prime_five (m := 1) even_two le_rfl
        hα2 hαeq (i := 0) (by simp) hv0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.le_zero, ite_true,
        one_mul, one_ne_zero, ite_false, Nat.sub_zero, pow_zero, pow_one] at hS0
      have hq : α 1 + α 5 / 25 = 0 := by
        exact_mod_cast (show ((α 1 + α 5 / 25 : ℚ) : ℂ) = 0 by push_cast; linear_combination hS0)
      linarith
    · have hS1 := prime_pow_constCoeff_sum_eq_zero Nat.prime_five (m := 1) even_two le_rfl
        hα2 hαeq (i := 1) (by simp) hv1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.zero_le, le_refl,
        ite_true, one_mul, pow_zero, pow_one] at hS1
      have hq : α 1 + α 5 = 0 := by
        exact_mod_cast (show ((α 1 + α 5 : ℚ) : ℂ) = 0 by push_cast; linear_combination hS1)
      linarith
  exact hf_not_old (mem_oldSpace_of_coeff_one_eq_zero Nat.prime_five (m := 1) le_rfl le_rfl
    hα2 hαeq hα1_zero)

/-- There is no eta quotient (nor nonzero scalar multiple) in `𝒫_2(25)`. -/
theorem no_etaQuotient_primitiveSpace_2_25
    {f : ModularForm ((Gamma0 25).map (mapGL ℝ)) 2}
    (hf : f ∈ primitiveSpace 2 25) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ}
    (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient 25 r z) : False := by
  have hsum := cuspSum_etaQuotient_25 f hc₀ hfeq
  have hle (c : ℤ) := ord_le_one hf Nat.prime_five (m := 2) (by omega) rfl (by norm_num)
    even_two le_rfl c
  have := hle 1; have := hle 5; have := hle 25
  have := not_vanish_01 hf Nat.prime_five (m := 2) (by omega) rfl even_two le_rfl 5 (by simp)
  have := not_vanish_top hf Nat.prime_five (m := 2) (by omega) rfl even_two le_rfl 5 25
    (by norm_num) (by norm_num)
  omega

/-- There is no eta quotient (nor nonzero scalar multiple) in `𝒫_6(4)`. -/
theorem no_etaQuotient_primitiveSpace_6_4
    {f : ModularForm ((Gamma0 4).map (mapGL ℝ)) 6}
    (hf : f ∈ primitiveSpace 6 4) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ}
    (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient 4 r z) : False := by
  have hsum := cuspSum_etaQuotient_4 f hc₀ hfeq
  have ⟨hb0, hb2, hb1⟩ := orderAtCuspTranslationOrbit_four_bounds (by decide) (by omega) hf
  have := not_vanish_01 hf Nat.prime_two (m := 2) (by omega) rfl (by decide) (by omega) 2 (by simp)
  have := not_vanish_top hf Nat.prime_two (m := 2) (by omega) rfl (by decide) (by omega) 2 4
    (by norm_num) (by norm_num)
  omega

/-- **Theorem 1.3**: For prime `p`, `m : ℕ`, and even `k ≥ 2`, if `𝒫_k(p^m)`
contains a nonzero scalar multiple of an eta quotient, then
`(k, p^m) ∈ {(2, 4), (2, 8), (2, 9), (2, 16), (4, 2), (4, 4)}`. -/
theorem theorem_1_3 {p : ℕ} (hp : p.Prime) (m : ℕ) {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k}
    (hf : f ∈ primitiveSpace k (p ^ m))
    (heta : ∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∃ r : ℕ → ℤ, ∀ z : ℍ, f z = c₀ * etaQuotient (p ^ m) r z) :
    (k, p ^ m) = (2, 4) ∨ (k, p ^ m) = (2, 8) ∨ (k, p ^ m) = (2, 9) ∨
      (k, p ^ m) = (2, 16) ∨ (k, p ^ m) = (4, 2) ∨ (k, p ^ m) = (4, 4) := by
  have hcases := valence_lt_bound_cases hp m hk hk2 hf heta
  obtain ⟨c₀, hc₀, r, hfeq⟩ := heta
  rcases hcases with h | h | h | h | h | h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd hfeq (fun h' ↦ no_etaQuotient_primitiveSpace_2_5 hf hc₀ h')
  · exact absurd hfeq (fun h' ↦ no_etaQuotient_primitiveSpace_2_25 hf hc₀ h')
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact absurd hfeq (fun h' ↦ no_etaQuotient_primitiveSpace_6_4 hf hc₀ h')

/-- Specialization of **Theorem 1.3** to unscaled eta quotients (`c₀ = 1`). -/
theorem theorem_1_3_etaQuotient {p : ℕ} (hp : p.Prime) (m : ℕ) {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k}
    (hf : f ∈ primitiveSpace k (p ^ m)) {r : ℕ → ℤ}
    (hfeq : ∀ z : ℍ, f z = etaQuotient (p ^ m) r z) :
    (k, p ^ m) = (2, 4) ∨ (k, p ^ m) = (2, 8) ∨ (k, p ^ m) = (2, 9) ∨
      (k, p ^ m) = (2, 16) ∨ (k, p ^ m) = (4, 2) ∨ (k, p ^ m) = (4, 4) :=
  theorem_1_3 hp m hk hk2 hf ⟨1, one_ne_zero, r, fun z ↦ by simpa using hfeq z⟩

/-! ### Complete Ligozat exponent classification on all 6 surviving pairs -/

/-- Exact exponent classification for eta quotients in `𝒫_2(4)` (in fact for any modular eta
quotient of weight `2` on `Γ₀(4)`): `(r 1, r 2, r 4) ∈ {(8, -4, 0), (0, -4, 8), (-8, 20, -8)}`. -/
theorem primitive_etaQuotient_2_4_exps
    {f : ModularForm ((Gamma0 4).map (mapGL ℝ)) 2}
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ}
    (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient 4 r z) :
    (r 1, r 2, r 4) = (8, -4, 0) ∨ (r 1, r 2, r 4) = (0, -4, 8) ∨
      (r 1, r 2, r 4) = (-8, 20, -8) := by
  have hsum := cuspSum_etaQuotient_4 f hc₀ hfeq
  have hnn (c : ℤ) := orderAtCuspTranslationOrbit_nonneg f (gamma0CuspOfSL2Z 4 (sl2zUnitCusp c))
  have := hnn 1; have := hnn 2; have := hnn 4
  have hl0 := ligozat_eq f hc₀ hfeq Nat.prime_two (m := 2) (i := 0) rfl 1 (by norm_num)
  have hl1 := ligozat_eq f hc₀ hfeq Nat.prime_two (m := 2) (i := 1) rfl 2 (by norm_num)
  have hl2 := ligozat_eq f hc₀ hfeq Nat.prime_two (m := 2) (i := 2) rfl 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hl0 hl1 hl2
  norm_num at hl0 hl1 hl2; simp only [Prod.mk.injEq]; omega

/-- Exact exponent classification for eta quotients in `𝒫_2(8)`:
`(r 1, r 2, r 4, r 8) ∈ {(4, -6, 10, -4), (-4, 10, -6, 4), (-4, 6, 6, -4), (4, -2, -2, 4)}`. -/
theorem primitive_etaQuotient_2_8_exps
    {f : ModularForm ((Gamma0 8).map (mapGL ℝ)) 2}
    (hf : f ∈ primitiveSpace 2 8) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ}
    (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient 8 r z) :
    (r 1, r 2, r 4, r 8) = (4, -6, 10, -4) ∨ (r 1, r 2, r 4, r 8) = (-4, 10, -6, 4) ∨
      (r 1, r 2, r 4, r 8) = (-4, 6, 6, -4) ∨ (r 1, r 2, r 4, r 8) = (4, -2, -2, 4) := by
  have hsum := cuspSum_etaQuotient_8 f hc₀ hfeq
  have hle (c : ℤ) := ord_le_one hf Nat.prime_two (m := 3) (by omega) rfl (by norm_num)
    even_two le_rfl c
  have hnn (c : ℤ) := orderAtCuspTranslationOrbit_nonneg f (gamma0CuspOfSL2Z 8 (sl2zUnitCusp c))
  have := hle 1; have := hle 2; have := hle 4; have := hle 8
  have := hnn 1; have := hnn 2; have := hnn 4; have := hnn 8
  have := not_vanish_01 hf Nat.prime_two (m := 3) (by omega) rfl even_two le_rfl 2 (by simp)
  have := not_vanish_top hf Nat.prime_two (m := 3) (by omega) rfl even_two le_rfl 4 8
    (by norm_num) (by norm_num)
  have hl0 := ligozat_eq f hc₀ hfeq Nat.prime_two (m := 3) (i := 0) rfl 1 (by norm_num)
  have hl1 := ligozat_eq f hc₀ hfeq Nat.prime_two (m := 3) (i := 1) rfl 2 (by norm_num)
  have hl2 := ligozat_eq f hc₀ hfeq Nat.prime_two (m := 3) (i := 2) rfl 4 (by norm_num)
  have hl3 := ligozat_eq f hc₀ hfeq Nat.prime_two (m := 3) (i := 3) rfl 8 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hl0 hl1 hl2 hl3
  norm_num at hl0 hl1 hl2 hl3
  set v0 := orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 8 (sl2zUnitCusp 1))
  set v1 := orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 8 (sl2zUnitCusp 2))
  set v2 := orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 8 (sl2zUnitCusp 4))
  set v3 := orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 8 (sl2zUnitCusp 8))
  have hv01 : (v0 = 1 ∧ v1 = 0) ∨ (v0 = 0 ∧ v1 = 1) := by omega
  have hv23 : (v2 = 1 ∧ v3 = 0) ∨ (v2 = 0 ∧ v3 = 1) := by omega
  rcases hv01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hv23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · left; simp only [Prod.mk.injEq]; omega
  · right; right; right; simp only [Prod.mk.injEq]; omega
  · right; right; left; simp only [Prod.mk.injEq]; omega
  · right; left; simp only [Prod.mk.injEq]; omega

/-- Exact exponent classification for eta quotients in `𝒫_2(9)`:
`(r 1, r 3, r 9) = (-3, 10, -3)`. -/
theorem primitive_etaQuotient_2_9_exps
    {f : ModularForm ((Gamma0 9).map (mapGL ℝ)) 2}
    (hf : f ∈ primitiveSpace 2 9) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ}
    (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient 9 r z) :
    (r 1, r 3, r 9) = (-3, 10, -3) := by
  have hsum := cuspSum_etaQuotient_9 f hc₀ hfeq
  have hle (c : ℤ) := ord_le_one hf Nat.prime_three (m := 2) (by omega) rfl (by norm_num)
    even_two le_rfl c
  have hnn (c : ℤ) := orderAtCuspTranslationOrbit_nonneg f (gamma0CuspOfSL2Z 9 (sl2zUnitCusp c))
  have := hle 1; have := hle 3; have := hle 9
  have := hnn 1; have := hnn 3; have := hnn 9
  have h02 : ¬ (1 ≤ orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 9 (sl2zUnitCusp 1)) ∧
      1 ≤ orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 9 (sl2zUnitCusp 9))) := by
    rintro ⟨hv0, hv2⟩
    obtain ⟨hf_eis, hf_not_old⟩ := mem_primitiveSpace_iff.mp hf
    obtain ⟨α, hα2, hαeq⟩ := mem_eisensteinSpace_iff.mp hf_eis
    have hlin : α 1 + α 3 / 3 + α 9 / 9 = 0 := by
      have h := hα2 rfl
      rw [show (9 : ℕ).divisors = {1, 3, 9} by decide] at h
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_one,
        div_one, Nat.cast_ofNat] at h
      linarith
    have hS0 := prime_pow_constCoeff_sum_eq_zero Nat.prime_three (m := 2) even_two le_rfl
      hα2 hαeq (i := 0) (by simp) hv0
    have hS2 := prime_pow_constCoeff_sum_eq_zero Nat.prime_three (m := 2) even_two le_rfl
      hα2 hαeq (i := 2) (by simp) hv2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hS0 hS2
    norm_num at hS0 hS2
    have hq0 : α 1 + α 3 / 9 + α 9 / 81 = 0 := by
      exact_mod_cast (show ((α 1 + α 3 / 9 + α 9 / 81 : ℚ) : ℂ) = 0 by
        push_cast; linear_combination hS0)
    have hq2 : α 1 + α 3 + α 9 = 0 := by
      exact_mod_cast (show ((α 1 + α 3 + α 9 : ℚ) : ℂ) = 0 by
        push_cast; linear_combination hS2)
    have hα1 : α 1 = 0 := by linarith
    exact hf_not_old (mem_oldSpace_of_coeff_one_eq_zero Nat.prime_three (m := 2) (by omega) le_rfl
      hα2 hαeq hα1)
  have hl0 := ligozat_eq f hc₀ hfeq Nat.prime_three (m := 2) (i := 0) rfl 1 (by norm_num)
  have hl1 := ligozat_eq f hc₀ hfeq Nat.prime_three (m := 2) (i := 1) rfl 3 (by norm_num)
  have hl2 := ligozat_eq f hc₀ hfeq Nat.prime_three (m := 2) (i := 2) rfl 9 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hl0 hl1 hl2
  norm_num at hl0 hl1 hl2; simp only [Prod.mk.injEq]; omega

/-- Exact exponent classification for eta quotients in `𝒫_2(16)`:
`(r 1, r 2, r 4, r 8, r 16) ∈ {(2,-5,8,1,-2), (-2,1,8,-5,2), (-2,1,6,1,-2), (2,-5,10,-5,2)}`. -/
theorem primitive_etaQuotient_2_16_exps
    {f : ModularForm ((Gamma0 16).map (mapGL ℝ)) 2}
    (hf : f ∈ primitiveSpace 2 16) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ}
    (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient 16 r z) :
    (r 1, r 2, r 4, r 8, r 16) = (2, -5, 8, 1, -2) ∨
      (r 1, r 2, r 4, r 8, r 16) = (-2, 1, 8, -5, 2) ∨
      (r 1, r 2, r 4, r 8, r 16) = (-2, 1, 6, 1, -2) ∨
      (r 1, r 2, r 4, r 8, r 16) = (2, -5, 10, -5, 2) := by
  have hsum := cuspSum_etaQuotient_16 f hc₀ hfeq
  have hle (c : ℤ) := ord_le_one hf Nat.prime_two (m := 4) (by omega) rfl (by norm_num)
    even_two le_rfl c
  have hnn (c : ℤ) := orderAtCuspTranslationOrbit_nonneg f (gamma0CuspOfSL2Z 16 (sl2zUnitCusp c))
  have := hle 1; have := hle 2; have := hle 4; have := hle 8; have := hle 16
  have := hnn 1; have := hnn 2; have := hnn 4; have := hnn 8; have := hnn 16
  have := not_vanish_01 hf Nat.prime_two (m := 4) (by omega) rfl even_two le_rfl 2 (by simp)
  have := not_vanish_top hf Nat.prime_two (m := 4) (by omega) rfl even_two le_rfl 8 16
    (by norm_num) (by norm_num)
  have hl0 := ligozat_eq f hc₀ hfeq Nat.prime_two (m := 4) (i := 0) rfl 1 (by norm_num)
  have hl1 := ligozat_eq f hc₀ hfeq Nat.prime_two (m := 4) (i := 1) rfl 2 (by norm_num)
  have hl2 := ligozat_eq f hc₀ hfeq Nat.prime_two (m := 4) (i := 2) rfl 4 (by norm_num)
  have hl3 := ligozat_eq f hc₀ hfeq Nat.prime_two (m := 4) (i := 3) rfl 8 (by norm_num)
  have hl4 := ligozat_eq f hc₀ hfeq Nat.prime_two (m := 4) (i := 4) rfl 16 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hl0 hl1 hl2 hl3 hl4
  norm_num at hl0 hl1 hl2 hl3 hl4
  set v0 := orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 16 (sl2zUnitCusp 1))
  set v1 := orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 16 (sl2zUnitCusp 2))
  set v2 := orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 16 (sl2zUnitCusp 4))
  set v3 := orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 16 (sl2zUnitCusp 8))
  set v4 := orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 16 (sl2zUnitCusp 16))
  have hv2 : v2 = 1 := by omega
  have hv01 : (v0 = 1 ∧ v1 = 0) ∨ (v0 = 0 ∧ v1 = 1) := by omega
  have hv34 : (v3 = 1 ∧ v4 = 0) ∨ (v3 = 0 ∧ v4 = 1) := by omega
  rcases hv01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hv34 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · left; simp only [Prod.mk.injEq]; omega
  · right; right; right; simp only [Prod.mk.injEq]; omega
  · right; right; left; simp only [Prod.mk.injEq]; omega
  · right; left; simp only [Prod.mk.injEq]; omega

/-- Exact exponent classification for eta quotients in `𝒫_4(2)` (in fact for any modular eta
quotient of weight `4` on `Γ₀(2)`): `(r 1, r 2) ∈ {(-8, 16), (16, -8)}`. -/
theorem primitive_etaQuotient_4_2_exps
    {f : ModularForm ((Gamma0 2).map (mapGL ℝ)) 4}
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ}
    (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient 2 r z) :
    (r 1, r 2) = (-8, 16) ∨ (r 1, r 2) = (16, -8) := by
  have hsum := cuspSum_etaQuotient_2 f hc₀ hfeq
  have hnn (c : ℤ) := orderAtCuspTranslationOrbit_nonneg f (gamma0CuspOfSL2Z 2 (sl2zUnitCusp c))
  have := hnn 1; have := hnn 2
  have hl0 := ligozat_eq f hc₀ hfeq Nat.prime_two (m := 1) (i := 0) rfl 1 (by norm_num)
  have hl1 := ligozat_eq f hc₀ hfeq Nat.prime_two (m := 1) (i := 1) rfl 2 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hl0 hl1
  norm_num at hl0 hl1; simp only [Prod.mk.injEq]; omega

/-- Exact exponent classification for eta quotients in `𝒫_4(4)`:
`(r 1, r 2, r 4) ∈ {(-16, 40, -16), (8, -8, 8)}`. -/
theorem primitive_etaQuotient_4_4_exps
    {f : ModularForm ((Gamma0 4).map (mapGL ℝ)) 4}
    (hf : f ∈ primitiveSpace 4 4) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ}
    (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient 4 r z) :
    (r 1, r 2, r 4) = (-16, 40, -16) ∨ (r 1, r 2, r 4) = (8, -8, 8) := by
  have hsum := cuspSum_etaQuotient_4 f hc₀ hfeq
  have ⟨hb0, hb2, hb1⟩ := orderAtCuspTranslationOrbit_four_bounds (by decide) (by omega) hf
  have hnn (c : ℤ) := orderAtCuspTranslationOrbit_nonneg f (gamma0CuspOfSL2Z 4 (sl2zUnitCusp c))
  have := hnn 1; have := hnn 2; have := hnn 4
  have := not_vanish_01 hf Nat.prime_two (m := 2) (by omega) rfl (by decide) (by omega) 2 (by simp)
  have := not_vanish_top hf Nat.prime_two (m := 2) (by omega) rfl (by decide) (by omega) 2 4
    (by norm_num) (by norm_num)
  have hl0 := ligozat_eq f hc₀ hfeq Nat.prime_two (m := 2) (i := 0) rfl 1 (by norm_num)
  have hl1 := ligozat_eq f hc₀ hfeq Nat.prime_two (m := 2) (i := 1) rfl 2 (by norm_num)
  have hl2 := ligozat_eq f hc₀ hfeq Nat.prime_two (m := 2) (i := 2) rfl 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hl0 hl1 hl2
  norm_num at hl0 hl1 hl2; simp only [Prod.mk.injEq]; omega

end Papers.arxiv_2306_10218
