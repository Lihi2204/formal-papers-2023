module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Jakhar, Sumandeep Kaur, Surender
   Kumar, "On power basis of a class of number fields", arXiv:2303.03138,
   https://arxiv.org/abs/2303.03138. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03138.MainTheorems
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Monogenic
import TauCeti.NumberTheory.NumberField.Quadratic.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers

/-!
# Monogenicity Corollaries for Quadrinomials and Binomials (Corollaries 1.2–1.4)

This file formalizes Corollaries 1.2, 1.3, and 1.4 of Jakhar, Kaur, and Kumar
(`arXiv:2303.03138`), characterizing when `𝓞 K = ℤ[θ]` for a root `θ` of an irreducible
quadrinomial `x^n + a x^2 + b x + c` with `b^2 = 4ac`, recovering the binomial criterion of
Jhorar–Khanduja (2016), and specializing to the case where `a, b, c` share the same prime factors.

## Main results

* `Papers.«arxiv-2303.03138».index_eq_one_iff_conditions` and
  `Papers.«arxiv-2303.03138».adjoin_eq_top_iff_conditions`: repaired Corollary 1.2.
* `Papers.«arxiv-2303.03138».binomial_adjoin_eq_top_iff`: Corollary 1.3 for `x^n - c`.
* `Papers.«arxiv-2303.03138».same_prime_factors_implies_paper_hyps` and
  `Papers.«arxiv-2303.03138».adjoin_eq_top_of_same_prime_factors_iff`: repaired Corollary 1.4.

## Source correspondence

* Corollary 1.2 (`\label{cor}`): `index_eq_one_iff_conditions`, `adjoin_eq_top_iff_conditions`.
* Corollary 1.3 (`\label{cor2}`): `binomial_adjoin_eq_top_iff`.
* Corollary 1.4 (`\label{cor3}`): `adjoin_eq_top_of_same_prime_factors_iff`.
-/

public section

open Polynomial NumberField TauCeti.NumberField

namespace Papers.arxiv_2303_03138

private theorem int_squarefree_iff_prime_sq (c : ℤ) :
    Squarefree c ↔ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 2 ∣ c := by
  constructor
  · intro hsqf p hp hsq
    rw [sq] at hsq
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hsqf p hsq)
  · intro hall d hd
    by_cases hdu : IsUnit d
    · exact hdu
    · exfalso
      have hd0 : d ≠ 0 := by
        rintro rfl
        simp only [zero_mul, zero_dvd_iff] at hd
        subst hd
        exact hall 2 Nat.prime_two (dvd_zero _)
      have hnat_nu : ¬ IsUnit d.natAbs := by
        rw [Nat.isUnit_iff]
        intro h1
        rcases Int.natAbs_eq_iff.mp h1 with rfl | rfl <;> exact hdu (by decide)
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (mt Nat.isUnit_iff.mpr hnat_nu)
      have hp_int : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hpd
      exact hall p hp (dvd_trans (pow_dvd_pow_of_dvd hp_int 2) (by simpa [sq] using hd))

/-- **Corollary 1.2 (index form, repaired)**: `[𝓞 K : ℤ[θ]] = 1` if and only if every prime `p`
dividing `D_f` satisfies `SatisfiesIndexCondition a b c n p`. -/
theorem index_eq_one_iff_conditions {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {a b c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    (hb : b ^ 2 = 4 * a * c) (hf : minpoly ℤ θ.1 = quadrinomial a b c n) :
    θ.index = 1 ↔
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (quadrinomial a b c n).discr →
        SatisfiesIndexCondition a b c n p := by
  constructor
  · intro hind p hp hpD
    have : Fact p.Prime := ⟨hp⟩
    rw [← not_dvd_index_iff_conditions θ hn hb hf hpD, hind]
    exact hp.not_dvd_one
  · intro hall
    by_contra hind_ne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hind_ne1
    have : Fact p.Prime := ⟨hp⟩
    have hpD : (p : ℤ) ∣ (quadrinomial a b c n).discr := by
      rw [← hf, θ.discr_minpoly_eq_index_sq_mul_discr]
      have hp_int : (p : ℤ) ∣ (θ.index : ℤ) := Int.natCast_dvd_natCast.mpr hpdvd
      exact dvd_mul_of_dvd_left (dvd_pow hp_int (by decide : 2 ≠ 0)) _
    exact (not_dvd_index_iff_conditions θ hn hb hf hpD).mpr (hall p hp hpD) hpdvd

/-- **Corollary 1.2 (power basis form, repaired)**: `{1, θ, ..., θ^{n-1}}` is an integral basis
of `K` (`𝓞 K = ℤ[θ]`) if and only if every prime `p` dividing `D_f` satisfies
`SatisfiesIndexCondition a b c n p`. -/
theorem adjoin_eq_top_iff_conditions {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {a b c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    (hb : b ^ 2 = 4 * a * c) (hf : minpoly ℤ θ.1 = quadrinomial a b c n) :
    θ.adjoin = ⊤ ↔
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (quadrinomial a b c n).discr →
        SatisfiesIndexCondition a b c n p := by
  rw [← θ.index_eq_one_iff]
  exact index_eq_one_iff_conditions θ hn hb hf

private theorem mem_adjoin_quadratic_iff {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {c : ℤ} (hf : minpoly ℤ θ.1 = X ^ 2 - C c)
    (x : 𝓞 K) :
    x ∈ θ.adjoin ↔ ∃ u v : ℤ, x = algebraMap ℤ (𝓞 K) u + algebraMap ℤ (𝓞 K) v * θ.1 := by
  constructor
  · intro hx
    obtain ⟨G, rfl⟩ := (θ.mem_adjoin_iff x).mp hx
    let P : ℤ[X] := X ^ 2 - C c
    have hP_monic : P.Monic := monic_X_pow_sub_C c (by decide : 2 ≠ 0)
    have hP_deg : P.natDegree = 2 := natDegree_X_pow_sub_C c
    have hP_ne1 : P ≠ 1 := fun h => by rw [h, natDegree_one] at hP_deg; omega
    let R : ℤ[X] := G %ₘ P
    have hR_deg : R.natDegree < 2 :=
      hP_deg ▸ Polynomial.natDegree_modByMonic_lt G hP_monic hP_ne1
    have hR_eq : R = C (R.coeff 0) + C (R.coeff 1) * X := by
      ext i
      rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
      match i with
      | 0 => simp
      | 1 => simp
      | i + 2 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < i + 2)]
        simp
    have hG_eval : aeval θ.1 G = aeval θ.1 R := by
      conv_lhs => rw [← Polynomial.modByMonic_add_div G P]
      simp [R, P, ← hf, minpoly.aeval]
    refine ⟨R.coeff 0, R.coeff 1, ?_⟩
    rw [hG_eval]
    conv_lhs => rw [hR_eq]
    rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
  · rintro ⟨u, v, rfl⟩
    exact add_mem (algebraMap_mem _ u)
      (mul_mem (algebraMap_mem _ v) (θ.adjoin_def ▸ Algebra.subset_adjoin (Set.mem_singleton _)))

private theorem linearIndependent_one_gen_quadratic {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {c : ℤ} (hf : minpoly ℤ θ.1 = X ^ 2 - C c) :
    LinearIndependent ℚ ![1, (θ.1 : K)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hg
  have hg' : algebraMap ℚ K (g 0) + algebraMap ℚ K (g 1) * (θ.1 : K) = 0 := by
    simpa [Algebra.smul_def] using hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    apply NumberField.gen_notMem_range hf
    refine ⟨-g 0 / g 1, ?_⟩
    have h1K : algebraMap ℚ K (g 1) ≠ 0 :=
      (map_ne_zero_iff (algebraMap ℚ K) (RingHom.injective _)).mpr h1
    rw [map_div₀, map_neg]
    exact (eq_div_of_mul_eq h1K (by linear_combination hg')).symm
  have hg0 : g 0 = 0 := by
    rw [hg1, map_zero, zero_mul, add_zero] at hg'
    exact (map_eq_zero_iff (algebraMap ℚ K) (RingHom.injective _)).mp hg'
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

private theorem div_natCast_notMem_adjoin_quadratic {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {c : ℤ} (hf : minpoly ℤ θ.1 = X ^ 2 - C c)
    {p : ℕ} (hp : p.Prime) {β : 𝓞 K} (hβ : (β : K) = (θ.1 : K) / (p : K)) :
    β ∉ θ.adjoin := by
  rw [mem_adjoin_quadratic_iff θ hf]
  rintro ⟨u, v, rfl⟩
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hK : (u : K) + (v : K) * (θ.1 : K) = (θ.1 : K) / (p : K) := by
    simpa [algebraMap_int_eq, eq_intCast] using hβ
  have hpK_mul : (p : K) * ((θ.1 : K) / (p : K)) = (θ.1 : K) := mul_div_cancel₀ _ hpK
  have hlin : ((((p : ℤ) * u : ℤ) : ℚ)) • (1 : K) +
      ((((p : ℤ) * v - 1 : ℤ) : ℚ)) • (θ.1 : K) = 0 := by
    rw [Algebra.smul_def, Algebra.smul_def, map_intCast, map_intCast]
    push_cast
    linear_combination (p : K) * hK + hpK_mul
  have hli := Fintype.linearIndependent_iff.mp (linearIndependent_one_gen_quadratic θ hf)
    ![(((p : ℤ) * u : ℤ) : ℚ), (((p : ℤ) * v - 1 : ℤ) : ℚ)]
    (by simpa [Fin.sum_univ_two] using hlin) 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_eq_zero] at hli
  have hp_dvd_one : (p : ℤ) ∣ 1 := ⟨v, by omega⟩
  exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one hp_dvd_one

private theorem halfGen_notMem_adjoin_quadratic {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {c : ℤ} (hf : minpoly ℤ θ.1 = X ^ 2 - C c)
    (hd4 : c % 4 = 1) :
    NumberField.halfGen hf hd4 ∉ θ.adjoin := by
  rw [mem_adjoin_quadratic_iff θ hf]
  rintro ⟨u, v, huv⟩
  have hK : (1 + (θ.1 : K)) / 2 = (u : K) + (v : K) * (θ.1 : K) := by
    have := congrArg (algebraMap (𝓞 K) K) huv
    simpa [NumberField.coe_halfGen, algebraMap_int_eq, eq_intCast] using this
  have hlin : (((2 * u - 1 : ℤ) : ℚ)) • (1 : K) +
      (((2 * v - 1 : ℤ) : ℚ)) • (θ.1 : K) = 0 := by
    rw [Algebra.smul_def, Algebra.smul_def, map_intCast, map_intCast]
    push_cast
    linear_combination -2 * hK
  have hli := Fintype.linearIndependent_iff.mp (linearIndependent_one_gen_quadratic θ hf)
    ![((2 * u - 1 : ℤ) : ℚ), ((2 * v - 1 : ℤ) : ℚ)]
    (by simpa [Fin.sum_univ_two] using hlin) 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_eq_zero] at hli
  omega

private theorem binomial_adjoin_eq_top_iff_two {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {c : ℤ}
    (hf : minpoly ℤ θ.1 = X ^ 2 - C c) :
    θ.adjoin = ⊤ ↔
      Squarefree c ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ c → 1 ≤ padicValNat p 2 →
          ¬ (p : ℤ) ^ 2 ∣ c ^ (p ^ padicValNat p 2) - c := by
  have hc_ne0 : c ≠ 0 := by
    rintro rfl
    have hirr : Irreducible (minpoly ℤ θ.1) := minpoly.irreducible θ.1.isIntegral
    rw [hf, map_zero, sub_zero, sq] at hirr
    rcases hirr.isUnit_or_isUnit rfl with h1 | h2 <;> exact not_isUnit_X ‹_›
  have hθ_sq : (θ.1 : K) ^ 2 = (c : K) := by
    simpa [algebraMap_int_eq, eq_intCast] using NumberField.coe_gen_sq hf
  have hv2 : padicValNat 2 2 = 1 := by
    rw [Nat.padicValNat_def]
    simp [Nat.multiplicity_self (by decide : 1 < 2)]
  constructor
  · intro hadj
    have hind : θ.index = 1 := θ.index_eq_one_iff.mpr hadj
    refine ⟨?_, ?_⟩
    · rw [int_squarefree_iff_prime_sq]
      intro p hp hsq
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨k, hk⟩ := hsq
      have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      let β : K := (θ.1 : K) / (p : K)
      have hβ_int : IsIntegral ℤ β := by
        refine ⟨X ^ 2 - C k, monic_X_pow_sub_C k (by decide : 2 ≠ 0), ?_⟩
        have hkK : (c : K) = (p : K) ^ 2 * (k : K) := by exact_mod_cast hk
        rw [eval₂_sub, eval₂_X_pow, eval₂_C]
        change β ^ 2 - (k : K) = 0
        rw [div_pow, hθ_sq, hkK, mul_div_cancel_left₀ _ (pow_ne_zero 2 hpK), sub_self]
      let β₀ : 𝓞 K := ⟨β, hβ_int⟩
      have hpβ_eq : (p : 𝓞 K) * β₀ = θ.1 := by
        apply RingOfIntegers.coe_injective
        change (p : K) * β = (θ.1 : K)
        exact mul_div_cancel₀ _ hpK
      have hpβ_mem : (p : 𝓞 K) * β₀ ∈ θ.adjoin := by
        rw [hpβ_eq, θ.adjoin_def]
        exact Algebra.subset_adjoin (Set.mem_singleton _)
      have hβ_not_mem : β₀ ∉ θ.adjoin :=
        div_natCast_notMem_adjoin_quadratic θ hf hp rfl
      have hpdvd : p ∣ θ.index := θ.dvd_index_of_natCast_mul_mem_adjoin hβ_not_mem hpβ_mem
      rw [hind] at hpdvd
      exact hp.not_dvd_one hpdvd
    · intro p hp hpc hr hsq
      have hp2 : p ∣ 2 := by
        rw [Nat.padicValNat_def] at hr
        simpa using (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by decide : (2 : ℕ) ≠ 0)).mpr hr
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
      rw [hv2, pow_one] at hsq
      have hd4 : c % 4 = 1 := by
        obtain ⟨m, hm⟩ := hsq
        have hrem : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
        rcases hrem with h0 | h1 | h2 | h3
        · exfalso; apply hpc; omega
        · exact h1
        · exfalso
          have : (c ^ 2 - c) % 4 = 2 := by
            have : c ^ 2 - c = 4 * (4 * (c / 4) ^ 2 + 4 * (c / 4) - (c / 4)) + 2 := by
              linear_combination (c + 4 * (c / 4) + 1) * (by omega : c - 4 * (c / 4) = 2)
            omega
          omega
        · exfalso
          have : (c ^ 2 - c) % 4 = 2 := by
            have : c ^ 2 - c = 4 * (4 * (c / 4) ^ 2 + 6 * (c / 4) - (c / 4) + 1) + 2 := by
              linear_combination (c + 4 * (c / 4) + 2) * (by omega : c - 4 * (c / 4) = 3)
            omega
          omega
      let ω₀ : 𝓞 K := NumberField.halfGen hf hd4
      have h2ω_eq : ((2 : ℕ) : 𝓞 K) * ω₀ = 1 + θ.1 := by
        apply RingOfIntegers.coe_injective
        change (2 : K) * (ω₀ : K) = 1 + (θ.1 : K)
        rw [NumberField.coe_halfGen]
        ring
      have h2ω_mem : ((2 : ℕ) : 𝓞 K) * ω₀ ∈ θ.adjoin := by
        rw [h2ω_eq]
        exact add_mem (one_mem _) (θ.adjoin_def ▸ Algebra.subset_adjoin (Set.mem_singleton _))
      have hω_not_mem : ω₀ ∉ θ.adjoin := halfGen_notMem_adjoin_quadratic θ hf hd4
      have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
      have h2dvd : 2 ∣ θ.index := θ.dvd_index_of_natCast_mul_mem_adjoin hω_not_mem h2ω_mem
      rw [hind] at h2dvd
      exact Nat.prime_two.not_dvd_one h2dvd
  · rintro ⟨hsqf, hram⟩
    have hd4 : c % 4 ≠ 1 := by
      intro hc1
      have h2nc : ¬ ((2 : ℕ) : ℤ) ∣ c := by omega
      apply hram 2 Nat.prime_two h2nc (by omega)
      rw [hv2, pow_one]
      refine ⟨c * ((c - 1) / 4), ?_⟩
      linear_combination -c * (by omega : 4 * ((c - 1) / 4) = c - 1)
    rw [θ.adjoin_def]
    exact NumberField.adjoin_gen_eq_top_of_mod_four_ne_one hf θ.2 hsqf hd4

private theorem binomial_adjoin_eq_top_iff_three_le {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    (hf : minpoly ℤ θ.1 = X ^ n - C c) :
    θ.adjoin = ⊤ ↔
      Squarefree c ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ c → 1 ≤ padicValNat p n →
          ¬ (p : ℤ) ^ 2 ∣ c ^ (p ^ padicValNat p n) - c := by
  have hf_quad : minpoly ℤ θ.1 = quadrinomial 0 0 (-c) n := by
    rw [hf, quadrinomial_def]
    simp [sub_eq_add_neg]
  have hb0 : (0 : ℤ) ^ 2 = 4 * 0 * (-c) := by ring
  have hc_ne0 : c ≠ 0 := by
    rintro rfl
    have hirr : Irreducible (minpoly ℤ θ.1) :=
      minpoly.irreducible θ.1.isIntegral
    rw [hf, map_zero, sub_zero] at hirr
    have hfac : (X ^ n : ℤ[X]) = X * X ^ (n - 1) := by
      have : n - 1 + 1 = n := by omega
      conv_lhs => rw [← this, pow_succ']
    rw [hfac] at hirr
    rcases hirr.isUnit_or_isUnit rfl with h1 | h2
    · exact not_isUnit_X h1
    · have := Polynomial.natDegree_eq_zero_of_isUnit h2
      rw [natDegree_X_pow] at this
      omega
  have hdiscr : (quadrinomial 0 0 (-c) n).discr =
      (-1) ^ (n * (n - 1) / 2) * ((n : ℤ) ^ n * (-c) ^ (n - 1)) := by
    rw [discr_quadrinomial 0 0 (-c) hn hb0]
    simp [zero_pow (by omega : n ≠ 0)]
  rw [adjoin_eq_top_iff_conditions θ hn hb0 hf_quad]
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · rw [int_squarefree_iff_prime_sq]
      intro p hp hsq
      have : Fact p.Prime := ⟨hp⟩
      have hp_int : (p : ℤ) ∣ c :=
        dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) hsq
      have hpD : (p : ℤ) ∣ (quadrinomial 0 0 (-c) n).discr := by
        rw [hdiscr]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
          (dvd_pow (dvd_neg.mpr hp_int) (by omega)) _) _
      have hcond := hall p hp hpD
      rw [SatisfiesIndexCondition_def] at hcond
      simp only [dvd_zero, dvd_neg, hp_int, and_self, ↓reduceIte] at hcond
      exact hcond hsq
    · intro p hp hpc hr hsq
      have : Fact p.Prime := ⟨hp⟩
      have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hpn : p ∣ n := by
        rw [Nat.padicValNat_def] at hr
        simpa using (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega : n ≠ 0)).mpr hr
      have hpD : (p : ℤ) ∣ (quadrinomial 0 0 (-c) n).discr := by
        rw [hdiscr]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
          (dvd_pow (Int.natCast_dvd_natCast.mpr hpn) (by omega)) _) _
      have hcond := hall p hp hpD
      rw [SatisfiesIndexCondition_def] at hcond
      simp only [dvd_zero, dvd_neg, hpc, not_false_eq_true, and_self, ↓reduceIte, Int.zero_ediv,
        zero_pow (by omega : n ≠ 0), mul_zero, add_zero] at hcond
      have hnum_eq : -c + (- -c) ^ (p ^ padicValNat p n) = c ^ (p ^ padicValNat p n) - c := by
        ring
      rw [hnum_eq] at hcond
      rcases hcond.2 with ⟨_, hndvd⟩ | hndvd
      · apply hndvd
        obtain ⟨k, hk⟩ := hsq
        rw [hk, show (p : ℤ) ^ 2 * k = (p : ℤ) * ((p : ℤ) * k) by ring,
          Int.mul_ediv_cancel_left _ hp0]
        exact dvd_mul_right _ _
      · exact hndvd (by simp)
  · rintro ⟨hsqf, hram⟩ p hp hpD
    have : Fact p.Prime := ⟨hp⟩
    have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rw [SatisfiesIndexCondition_def]
    by_cases hpc : (p : ℤ) ∣ c
    · simp only [dvd_zero, dvd_neg, hpc, and_self, ↓reduceIte]
      intro hsq
      rw [sq] at hsq
      exact hp_prime.not_isUnit (hsqf p hsq)
    · simp only [dvd_zero, dvd_neg, hpc, not_false_eq_true, and_self, ↓reduceIte, Int.zero_ediv,
        zero_pow (by omega : n ≠ 0), mul_zero, add_zero]
      rw [hdiscr] at hpD
      have hunit : IsUnit ((-1 : ℤ) ^ (n * (n - 1) / 2)) := isUnit_one.neg.pow _
      have hpD' := hunit.dvd_mul_left.mp hpD
      have hpn : p ∣ n := by
        rcases hp_prime.dvd_or_dvd hpD' with h1 | h2
        · exact Int.natCast_dvd_natCast.mp (hp_prime.dvd_of_dvd_pow h1)
        · exact absurd (dvd_neg.mp (hp_prime.dvd_of_dvd_pow h2)) hpc
      have hr : 1 ≤ padicValNat p n := by
        rw [Nat.padicValNat_def]
        exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega : n ≠ 0)).mp (by simpa using hpn)
      refine ⟨hr, Or.inl ⟨by simp, ?_⟩⟩
      have hnum_eq : -c + (- -c) ^ (p ^ padicValNat p n) = c ^ (p ^ padicValNat p n) - c := by
        ring
      rw [hnum_eq]
      intro hdvd_div
      apply hram p hp hpc hr
      obtain ⟨k, hk⟩ := hdvd_div
      have hflt : (p : ℤ) ∣ c ^ (p ^ padicValNat p n) - c := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow]
        have : ∀ m : ℕ, (c : ZMod p) ^ (p ^ m) = (c : ZMod p) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
        rw [this]
        ring
      have hc_eq : (p : ℤ) * ((c ^ (p ^ padicValNat p n) - c) / (p : ℤ)) =
          c ^ (p ^ padicValNat p n) - c := Int.mul_ediv_cancel' hflt
      rw [← hc_eq, hk]
      exact ⟨k, by ring⟩

/-- **Corollary 1.3** (Jhorar–Khanduja 2016): for an irreducible binomial `x^n - c ∈ ℤ[x]` with
`2 ≤ n` (excluding the degenerate `n = 1` case where `x - c` over `ℚ` gives `ℤ[θ] = ℤ` even for
non-squarefree `c`), `𝓞 K = ℤ[θ]` if and only if `c` is squarefree and for every prime `p` with
`p ∤ c` and `r = padicValNat p n ≥ 1`, `p^2 ∤ c^{p^r} - c`. -/
theorem binomial_adjoin_eq_top_iff {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {c : ℤ} {n : ℕ} (hn : 2 ≤ n)
    (hf : minpoly ℤ θ.1 = X ^ n - C c) :
    θ.adjoin = ⊤ ↔
      Squarefree c ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ c → 1 ≤ padicValNat p n →
          ¬ (p : ℤ) ^ 2 ∣ c ^ (p ^ padicValNat p n) - c := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact binomial_adjoin_eq_top_iff_two θ hf
  · exact binomial_adjoin_eq_top_iff_three_le θ (by omega) hf

/-- Under `b^2 = 4ac`, if `a, b, c` share the same prime factors, then `2 ∣ c`, `c ≠ ±1`, and
`2 ∣ c ∨ a ≡ 1 (mod 4) ∨ c ≡ 1 (mod 4)`, showing those explicit hypotheses in `main.tex:349`
are implied by `hb` and `hsame`. -/
theorem same_prime_factors_implies_paper_hyps {a b c : ℤ}
    (hb : b ^ 2 = 4 * a * c)
    (hsame : ∀ p : ℕ, p.Prime → ((p : ℤ) ∣ a ↔ (p : ℤ) ∣ b) ∧ ((p : ℤ) ∣ b ↔ (p : ℤ) ∣ c)) :
    (2 : ℤ) ∣ c ∧ c ≠ 1 ∧ c ≠ -1 ∧ ((2 : ℤ) ∣ c ∨ a % 4 = 1 ∨ c % 4 = 1) := by
  have h2b : (2 : ℤ) ∣ b :=
    (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow (n := 2)
      (by rw [hb]; exact ⟨2 * a * c, by ring⟩)
  have h2c : (2 : ℤ) ∣ c := (hsame 2 Nat.prime_two).2.mp h2b
  have hne1 : c ≠ 1 := by obtain ⟨k, rfl⟩ := h2c; omega
  have hnem1 : c ≠ -1 := by obtain ⟨k, rfl⟩ := h2c; omega
  exact ⟨h2c, hne1, hnem1, Or.inl h2c⟩

/-- **Corollary 1.4 (repaired)**: let `f(x) = x^n + a x^2 + b x + c ∈ ℤ[x]` (`n ≥ 3`,
`b^2 = 4ac`) be irreducible with `c` squarefree, such that `a, b, c` share the same prime
factors. Then `𝓞 K = ℤ[θ]` if and only if for every prime `p` dividing `D_f` and not dividing
`a`, `p^2 ∤ D_f`. Note that `c ≠ ±1` and `2 ∣ c ∨ a ≡ 1 (mod 4) ∨ c ≡ 1 (mod 4)` from
`main.tex:349` are omitted from the repaired signature because
`same_prime_factors_implies_paper_hyps` derives them directly from `b^2 = 4ac` and `hsame`. -/
theorem adjoin_eq_top_of_same_prime_factors_iff {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {a b c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    (hb : b ^ 2 = 4 * a * c) (hf : minpoly ℤ θ.1 = quadrinomial a b c n)
    (hc_sqf : Squarefree c)
    (hsame : ∀ p : ℕ, p.Prime → ((p : ℤ) ∣ a ↔ (p : ℤ) ∣ b) ∧ ((p : ℤ) ∣ b ↔ (p : ℤ) ∣ c)) :
    θ.adjoin = ⊤ ↔
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (quadrinomial a b c n).discr → ¬ (p : ℤ) ∣ a →
        ¬ (p : ℤ) ^ 2 ∣ (quadrinomial a b c n).discr := by
  rw [adjoin_eq_top_iff_conditions θ hn hb hf]
  refine ⟨fun hall p hp hpD hpa => ?_, fun hall p hp hpD => ?_⟩
  · have hcond := hall p hp hpD
    have hpb : ¬ (p : ℤ) ∣ b := fun h => hpa ((hsame p hp).1.mpr h)
    have hpc : ¬ (p : ℤ) ∣ c := fun h => hpb ((hsame p hp).2.mpr h)
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      apply hpb
      exact (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow (n := 2)
        (by rw [hb]; exact ⟨2 * a * c, by ring⟩)
    rw [SatisfiesIndexCondition_def] at hcond
    simp only [hpa, hpc, hp_ne2, false_and, ↓reduceIte] at hcond
    exact hcond
  · rw [SatisfiesIndexCondition_def]
    by_cases hpa : (p : ℤ) ∣ a
    · have hpc : (p : ℤ) ∣ c := (hsame p hp).2.mp ((hsame p hp).1.mp hpa)
      simp only [hpa, hpc, and_self, ↓reduceIte]
      intro hsq
      rw [sq] at hsq
      exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hc_sqf p hsq)
    · have hpb : ¬ (p : ℤ) ∣ b := fun h => hpa ((hsame p hp).1.mpr h)
      have hpc : ¬ (p : ℤ) ∣ c := fun h => hpb ((hsame p hp).2.mpr h)
      have hp_ne2 : p ≠ 2 := by
        rintro rfl
        apply hpb
        exact (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow (n := 2)
          (by rw [hb]; exact ⟨2 * a * c, by ring⟩)
      simp only [hpa, hpc, hp_ne2, false_and, ↓reduceIte]
      exact hall p hp hpD hpa

end Papers.arxiv_2303_03138
