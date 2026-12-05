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

public import Papers.arxiv_2306_10218.EtaIdentitiesPwr2
public import Papers.arxiv_2306_10218.SecondDerivativeCore
import Papers.arxiv_2306_10218.VanishingBound

/-!
# Classification of Level-4 Eta Quotients Whose Second Derivative Is an Eta Quotient

Second part of Section 4 of Akbary–Aygin (`arXiv:2306.10218`), completing the classification of
nonvanishing modular forms in `ℰ_4(4)`, solving the corrected quadratic system for
`secondDerivCoeffs4` on all six rays, proving all four primitive level-4 second-derivative
eta-quotient identities (together with their trivial scaling extensions), establishing the repaired
Theorem 1.6, and constructing explicit counterexamples refuting the literal
uniqueness claim in the paper.

## Main declarations

- `nonvanishing_eisensteinSpace_4_4_rays`: complete classification of all nonvanishing modular
  forms in `ℰ_4(4)` into six one-dimensional rational rays.
- `secondDerivCoeffs4_ray_solutions`: exact integer solution set of `secondDerivCoeffs4` with
  `r₁ + r₂ + r₄ = -2` on the six rays.
- `secDerivExp1`, `secDerivExp2`, `secDerivExp3`, `secDerivExp4` and their identities
  `secDerivExp1_identity`–`secDerivExp4_identity`, plus `ramanujanDeriv_two_scaleUHP` and
  `etaQuotient_four_scale_two_eq`.
- `theorem_1_6_exact`, `theorem_1_6_repaired`, `theorem_1_6_repaired_intOrder`: exact level-4
  classification, trivial-extension classification, and integer-order specialization.
- `secDerivExp2_etaQOrder24` and `secDerivExp{2,3,4}_not_trivialExt_secDerivExp1`: counterexamples
  to the literal statement of Theorem 1.6.

## Axioms

All results in this module use only standard Lean axioms.
-/

public section

open scoped ArithmeticFunction.sigma MatrixGroups ModularForm Manifold Pointwise Topology
open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti.ModularForm (CuspTranslationOrbit orderAtCuspTranslationOrbit)

namespace Papers.arxiv_2306_10218

/-! ### 1. Complete classification of nonvanishing modular forms in `ℰ_4(4)` -/

private lemma divs_four : (4 : ℕ).divisors = {1, 2, 4} := by decide

private lemma eisenstein4_sum_attach (s : ℕ → ℚ) (z : ℍ) :
    ∑ t ∈ (4 : ℕ).divisors.attach,
        (s t.1 : ℂ) * eisensteinSeries 4 (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z) =
      (s 1 : ℂ) * eisensteinSeries 4 z +
        (s 2 : ℂ) * eisensteinSeries 4 (scaleUHP 2 (by norm_num) z) +
        (s 4 : ℂ) * eisensteinSeries 4 (scaleUHP 4 (by norm_num) z) := by
  have hdiv : (4 : ℕ).divisors.attach = {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩} := by
    decide
  rw [hdiv, Finset.sum_insert (by decide), Finset.sum_pair (by decide), scaleUHP_one]
  ring

private lemma even_four_nat : Even 4 := by decide

private lemma bernoulli_four_factor_ne_zero : (-(bernoulli 4 : ℂ) / (2 * (4 : ℂ))) ≠ 0 :=
  div_ne_zero
    (neg_ne_zero.mpr (by exact_mod_cast bernoulli_ne_zero_of_even_pos even_four_nat (by omega)))
    (by norm_num)

private lemma constCoeff_eq_zero_of_ord_pos (h : ModularForm ((Gamma0 4).map (mapGL ℝ)) 4)
    (s : ℕ → ℚ)
    (hs : ∀ z : ℍ, h z = ∑ t ∈ (4 : ℕ).divisors.attach,
      (s t.1 : ℂ) * eisensteinSeries 4 (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z))
    {i : ℕ} {M : SL(2, ℤ)} (hM : M 1 0 = ((2 : ℕ) ^ i : ℤ))
    (hord : 0 < orderAtCuspTranslationOrbit h (gamma0CuspOfSL2Z 4 M)) :
    ∑ j ∈ Finset.range 3,
      (if j ≤ i then (1 : ℚ) else (((2 : ℚ) ^ (j - i)) ^ 4)⁻¹) * s (2 ^ j) = 0 := by
  have hc0 := qExpansion_coeff_eq_zero_of_lt_orderAtCuspTranslationOrbit h M (n := 0) hord
  have hce := eisensteinSpace_prime_pow_constCoeff_eq Nat.prime_two (m := 2) (k := 4)
    even_four_nat (by norm_num) h s (fun hk ↦ by omega) hs hM
  change PowerSeries.coeff 0 (UpperHalfPlane.qExpansion
      ((4 / Nat.gcd 4 ((M 1 0).natAbs ^ 2) : ℕ) : ℝ) ((h : ℍ → ℂ) ∣[(4 : ℤ)] M)) = _ at hce
  rw [hc0] at hce
  have hsumC := (mul_eq_zero.mp hce.symm).resolve_left bernoulli_four_factor_ne_zero
  have hcast : ((∑ j ∈ Finset.range 3,
      (if j ≤ i then (1 : ℚ) else (((2 : ℚ) ^ (j - i)) ^ 4)⁻¹) * s (2 ^ j) : ℚ) : ℂ) = 0 := by
    push_cast
    exact Eq.trans (Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp) hsumC
  exact_mod_cast hcast

private lemma cusp_lin_eq_i1 (h : ModularForm ((Gamma0 4).map (mapGL ℝ)) 4) (s : ℕ → ℚ)
    (hs : ∀ z : ℍ, h z = ∑ t ∈ (4 : ℕ).divisors.attach,
      (s t.1 : ℂ) * eisensteinSeries 4 (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z))
    (hord : 1 < orderAtCuspTranslationOrbit h (gamma0CuspOfSL2Z 4 (sl2zUnitCusp 2))) :
    16 * s 1 - s 4 = 0 := by
  let M : SL(2, ℤ) := sl2zUnitCusp 2
  have hM : M 1 0 = 2 := sl2zUnitCusp_10 2
  have hω4 : cuspRootOfUnity M 4 = -1 := by
    have hM' : M 1 0 = ((2 : ℕ) ^ 1 : ℤ) := by simpa using hM
    have h1 := cuspRootOfUnity_prime_pow_of_lt Nat.prime_two (i := 1) (j := 2) (by omega) hM'
    have hodd := not_dvd_mul_cuspBezoutF_prime Nat.prime_two (i := 1) (j := 2)
      (by omega) (by omega) hM'
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at h1 hodd
    set q : ℤ := (M 1 1 * cuspBezoutF M 4) / 2
    have hnq : (M 1 1 : ℂ) * (cuspBezoutF M 4 : ℂ) = 2 * (q : ℂ) + 1 := by
      exact_mod_cast (show M 1 1 * cuspBezoutF M 4 = 2 * q + 1 by omega)
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at h1
    rw [h1, show -2 * (Real.pi : ℂ) * Complex.I * (M 1 1 : ℂ) * (cuspBezoutF M 4 : ℂ) / 2 =
        ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + -(Real.pi * Complex.I) by
      rw [show -2 * (Real.pi : ℂ) * Complex.I * (M 1 1 : ℂ) * (cuspBezoutF M 4 : ℂ) / 2 =
        -((M 1 1 : ℂ) * (cuspBezoutF M 4 : ℂ)) * (Real.pi * Complex.I) by ring, hnq]
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hω1 : cuspRootOfUnity M 1 = 1 := cuspRootOfUnity_eq_one_of_dvd (t := 1) (by simp)
  have hexp1 : cuspExpMult 1 2 4 = 1 := by rw [cuspExpMult_def]; decide
  have hexp2 : cuspExpMult 2 2 4 = 2 := by rw [cuspExpMult_def]; decide
  have hexp4 : cuspExpMult 4 2 4 = 1 := by rw [cuspExpMult_def]; decide
  have ha1 : cuspEisensteinCoeff 4 2 1 1 = 1 := by
    simp [cuspEisensteinCoeff_def, ArithmeticFunction.sigma_apply]
  have ha4 : cuspEisensteinCoeff 4 2 4 1 = 1 / 16 := by
    rw [cuspEisensteinCoeff_def, eisensteinSeriesCoeff_of_ne_zero one_ne_zero]
    simp only [ArithmeticFunction.sigma_apply, Nat.divisors_one, Finset.sum_singleton, one_pow,
      Nat.cast_one, mul_one]
    norm_num [show Int.gcd 2 4 = 2 by decide]
  have hc1 := qExpansion_coeff_eq_zero_of_lt_orderAtCuspTranslationOrbit h M (n := 1) hord
  have hce := eisensteinSpace_cusp_qExpansion_coeff even_four_nat (by norm_num) h s
    (fun hk ↦ by omega) hs M 1
  change PowerSeries.coeff 1 (UpperHalfPlane.qExpansion
      ((4 / Nat.gcd 4 ((M 1 0).natAbs ^ 2) : ℕ) : ℝ) ((h : ℍ → ℂ) ∣[(4 : ℤ)] M)) = _ at hce
  rw [hc1, Finset.sum_attach (4 : ℕ).divisors (fun t ↦
      if cuspExpMult t (M 1 0) 4 ∣ 1 then
        (cuspEisensteinCoeff 4 (M 1 0) t (1 / cuspExpMult t (M 1 0) 4) : ℂ) * (s t : ℂ) *
          cuspRootOfUnity M t ^ (1 / cuspExpMult t (M 1 0) 4)
      else 0), divs_four, hM] at hce
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, hexp1, hexp2, hexp4, hω1,
    hω4, dvd_refl, show ¬ (2 : ℕ) ∣ 1 by decide, ite_true, ite_false, Nat.div_one, pow_one, ha1,
    ha4, mul_one, zero_add, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat, one_mul] at hce
  have hC : ((16 * s 1 - s 4 : ℚ) : ℂ) = 0 := by push_cast; linear_combination -16 * hce
  exact_mod_cast hC

/-- Complete classification of nonvanishing modular forms in `ℰ_4(4)`: every nonvanishing form
`h(z) = s_1 E_4(z) + s_2 E_4(2z) + s_4 E_4(4z)` lies on one of six explicit rational rays
corresponding to the six possible vanishing-order triples at the three cusps of `Γ₀(4)`. -/
theorem nonvanishing_eisensteinSpace_4_4_rays
    (h : ModularForm ((Gamma0 4).map (mapGL ℝ)) 4) (s : ℕ → ℚ)
    (hs : ∀ z : ℍ, h z =
      (s 1 : ℂ) * eisensteinSeries 4 z +
        (s 2 : ℂ) * eisensteinSeries 4 (scaleUHP 2 (by norm_num) z) +
        (s 4 : ℂ) * eisensteinSeries 4 (scaleUHP 4 (by norm_num) z))
    (hne : ∀ z : ℍ, h z ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧
      ((s 1, s 2, s 4) = (c, -c, 0) ∨
        (s 1, s 2, s 4) = (-16 * c, 256 * c, 0) ∨
        (s 1, s 2, s 4) = (0, c, -c) ∨
        (s 1, s 2, s 4) = (0, -16 * c, 256 * c) ∨
        (s 1, s 2, s 4) = (16 * c, -32 * c, 256 * c) ∨
        (s 1, s 2, s 4) = (c, -17 * c, 16 * c)) := by
  have hs_sum : ∀ z : ℍ, h z = ∑ t ∈ (4 : ℕ).divisors.attach,
      (s t.1 : ℂ) * eisensteinSeries 4 (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z) := fun z ↦ by
    rw [eisenstein4_sum_attach, hs z]
  have hh_eis : h ∈ eisensteinSpace 4 4 :=
    mem_eisensteinSpace_iff.mpr ⟨s, fun hk ↦ by omega, hs_sum⟩
  have hh_ne : h ≠ 0 := fun h0 ↦ hne UpperHalfPlane.I (by rw [h0]; rfl)
  have hs_nz : ¬ (s 1 = 0 ∧ s 2 = 0 ∧ s 4 = 0) := by
    rintro ⟨h1, h2, h4⟩; exact hne UpperHalfPlane.I (by simp [hs UpperHalfPlane.I, h1, h2, h4])
  classical
  have ⟨hne01, hne02, hne12⟩ := cuspTranslationOrbit_Gamma0_four_pairwise_ne
  have huniv : (Finset.univ : Finset (CuspTranslationOrbit ((Gamma0 4).map (mapGL ℝ)))) =
      {gamma0CuspOfSL2Z 4 (sl2zUnitCusp 1), gamma0CuspOfSL2Z 4 (sl2zUnitCusp 2),
        gamma0CuspOfSL2Z 4 (sl2zUnitCusp 4)} := by
    ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact cuspTranslationOrbit_Gamma0_four_cases c
  have hval := sum_orderAtCuspTranslationOrbit_of_ne_zero_prime_pow Nat.prime_two 2 h hne
  change ∑ c : CuspTranslationOrbit ((Gamma0 4).map (mapGL ℝ)),
      (orderAtCuspTranslationOrbit h c : ℚ) = _ at hval
  rw [huniv, Finset.sum_insert (by simp [hne01, hne02]),
    Finset.sum_insert (by simp [hne12]), Finset.sum_singleton] at hval
  norm_num at hval
  let v₀ : ℤ := orderAtCuspTranslationOrbit h (gamma0CuspOfSL2Z 4 (sl2zUnitCusp 1))
  let v₁ : ℤ := orderAtCuspTranslationOrbit h (gamma0CuspOfSL2Z 4 (sl2zUnitCusp 2))
  let v₂ : ℤ := orderAtCuspTranslationOrbit h (gamma0CuspOfSL2Z 4 (sl2zUnitCusp 4))
  have hv_sum : v₀ + v₁ + v₂ = 2 := by
    exact_mod_cast (show ((v₀ + v₁ + v₂ : ℤ) : ℚ) = 2 by push_cast; linarith)
  have hv₀ : 0 ≤ v₀ := TauCeti.ModularForm.orderAtCuspTranslationOrbit_nonneg h _
  have hv₁ : 0 ≤ v₁ := TauCeti.ModularForm.orderAtCuspTranslationOrbit_nonneg h _
  have hv₂ : 0 ≤ v₂ := TauCeti.ModularForm.orderAtCuspTranslationOrbit_nonneg h _
  obtain ⟨cz, hcz⟩ := exists_cusp_order_eq_zero_of_mem_eisensteinSpace_prime_pow
    Nat.prime_two 2 even_four_nat (by norm_num) hh_eis hh_ne
  change orderAtCuspTranslationOrbit h
    (cz : CuspTranslationOrbit ((Gamma0 4).map (mapGL ℝ))) = 0 at hcz
  have hzero : v₀ = 0 ∨ v₁ = 0 ∨ v₂ = 0 := by
    rcases cuspTranslationOrbit_Gamma0_four_cases cz with rfl | rfl | rfl
    · exact Or.inl hcz
    · exact Or.inr (Or.inl hcz)
    · exact Or.inr (Or.inr hcz)
  have heq0 : 0 < v₀ → 256 * s 1 + 16 * s 2 + s 4 = 0 := fun hv ↦ by
    have h0 := constCoeff_eq_zero_of_ord_pos h s hs_sum (i := 0) (by simp) hv
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h0
    norm_num at h0; linarith
  have heq1 : 0 < v₁ → 16 * s 1 + 16 * s 2 + s 4 = 0 := fun hv ↦ by
    have h0 := constCoeff_eq_zero_of_ord_pos h s hs_sum (i := 1) (by simp) hv
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h0
    norm_num at h0; linarith
  have heq2 : 0 < v₂ → s 1 + s 2 + s 4 = 0 := fun hv ↦ by
    have h0 := constCoeff_eq_zero_of_ord_pos h s hs_sum (i := 2) (by simp) hv
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h0
    norm_num at h0; linarith
  have hcases : (v₀ = 2 ∧ v₁ = 0 ∧ v₂ = 0) ∨ (v₀ = 0 ∧ v₁ = 0 ∧ v₂ = 2) ∨
      (v₀ = 0 ∧ v₁ = 2 ∧ v₂ = 0) ∨ (v₀ = 1 ∧ v₁ = 1 ∧ v₂ = 0) ∨
      (v₀ = 0 ∧ v₁ = 1 ∧ v₂ = 1) ∨ (v₀ = 1 ∧ v₁ = 0 ∧ v₂ = 1) := by omega
  rcases hcases with ⟨h0, _, _⟩ | ⟨_, _, h2⟩ | ⟨_, h1, _⟩ |
      ⟨h0, h1, _⟩ | ⟨_, h1, h2⟩ | ⟨h0, _, h2⟩
  · have e0 := heq0 (by omega)
    have e4 := orderAtCusp_four_gt_one_of_i_zero even_four_nat (by norm_num) h s
      (fun hk ↦ by omega) hs_sum (sl2zUnitCusp_10 1) (show 1 < v₀ by omega)
    refine ⟨-s 1 / 16, fun hc ↦ hs_nz ⟨by linarith, by linarith, e4⟩, Or.inr (Or.inl ?_)⟩
    ext <;> dsimp <;> linarith
  · have e2 := heq2 (by omega)
    have e1 := orderAtCusp_four_gt_one_of_i_two even_four_nat (by norm_num) h s
      (fun hk ↦ by omega) hs_sum (sl2zUnitCusp_10 4) (show 1 < v₂ by omega)
    refine ⟨s 2, fun hc ↦ hs_nz ⟨e1, hc, by linarith⟩, Or.inr (Or.inr (Or.inl ?_))⟩
    ext <;> dsimp <;> linarith
  · have e1 := heq1 (by omega)
    have l1 := cusp_lin_eq_i1 h s hs_sum (show 1 < v₁ by omega)
    refine ⟨s 1 / 16, fun hc ↦ hs_nz ⟨by linarith, by linarith, by linarith⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
    ext <;> dsimp <;> linarith
  · have e0 := heq0 (by omega); have e1 := heq1 (by omega)
    refine ⟨-s 2 / 16, fun hc ↦ hs_nz ⟨by linarith, by linarith, by linarith⟩,
      Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    ext <;> dsimp <;> linarith
  · have e1 := heq1 (by omega); have e2 := heq2 (by omega)
    refine ⟨s 1, fun hc ↦ hs_nz ⟨hc, by linarith, by linarith⟩, Or.inl ?_⟩
    ext <;> dsimp <;> linarith
  · have e0 := heq0 (by omega); have e2 := heq2 (by omega)
    refine ⟨s 1, fun hc ↦ hs_nz ⟨hc, by linarith, by linarith⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩
    ext <;> dsimp <;> linarith

/-! ### 2. Exact integer solutions of the corrected quadratic system on all six rays -/

/-- Exact integer solution set of `secondDerivCoeffs4 r₁ r₂ r₄` (with `r₁ + r₂ + r₄ = -2`) lying
on any of the six nonvanishing rays of `ℰ_4(4)`: the six triples `(-4, 2, 0)`, `(0, -4, 2)`,
`(4, -10, 4)`, `(2, -4, 0)`, `(0, 2, -4)`, and `(-2, 2, -2)`. -/
theorem secondDerivCoeffs4_ray_solutions (r₁ r₂ r₄ : ℤ) (hw : r₁ + r₂ + r₄ = -2)
    (hray : ∃ c : ℚ, c ≠ 0 ∧
      (secondDerivCoeffs4 r₁ r₂ r₄ = (c, -c, 0) ∨
        secondDerivCoeffs4 r₁ r₂ r₄ = (-16 * c, 256 * c, 0) ∨
        secondDerivCoeffs4 r₁ r₂ r₄ = (0, c, -c) ∨
        secondDerivCoeffs4 r₁ r₂ r₄ = (0, -16 * c, 256 * c) ∨
        secondDerivCoeffs4 r₁ r₂ r₄ = (16 * c, -32 * c, 256 * c) ∨
        secondDerivCoeffs4 r₁ r₂ r₄ = (c, -17 * c, 16 * c))) :
    (r₁, r₂, r₄) = (-4, 2, 0) ∨ (r₁, r₂, r₄) = (0, -4, 2) ∨ (r₁, r₂, r₄) = (4, -10, 4) ∨
      (r₁, r₂, r₄) = (2, -4, 0) ∨ (r₁, r₂, r₄) = (0, 2, -4) ∨ (r₁, r₂, r₄) = (-2, 2, -2) := by
  have hr₂ : r₂ = -2 - r₁ - r₄ := by omega
  have hr₂Q : (r₂ : ℚ) = -2 - (r₁ : ℚ) - (r₄ : ℚ) := by exact_mod_cast hr₂
  obtain ⟨c, _, hcase⟩ := hray
  rw [secondDerivCoeffs4_def] at hcase
  rcases hcase with h | h | h | h | h | h
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨h1, h2, h4⟩
    have hq4 : r₄ * (r₄ - 2 * r₁ - 8) = 0 := by
      exact_mod_cast (show ((r₄ * (r₄ - 2 * r₁ - 8) : ℤ) : ℚ) = 0 by
        push_cast; rw [hr₂Q] at h4; linarith)
    have hq12 : (r₁ + 2 * r₄ + 4) * (5 * r₁ + 2 * r₄ + 20) = 0 := by
      exact_mod_cast (show (((r₁ + 2 * r₄ + 4) * (5 * r₁ + 2 * r₄ + 20) : ℤ) : ℚ) = 0 by
        push_cast; rw [hr₂Q] at h1 h2; linarith)
    rcases mul_eq_zero.mp hq4 with ha | ha <;> rcases mul_eq_zero.mp hq12 with hb | hb <;>
      exact Or.inl (by ext <;> dsimp <;> omega)
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨h1, h2, h4⟩
    have hq4 : r₄ * (r₄ - 2 * r₁ - 8) = 0 := by
      exact_mod_cast (show ((r₄ * (r₄ - 2 * r₁ - 8) : ℤ) : ℚ) = 0 by
        push_cast; rw [hr₂Q] at h4; linarith)
    have hq12 : 10 * r₁ ^ 2 - 9 * r₁ * r₄ + 2 * r₄ ^ 2 - 40 * r₁ + 24 * r₄ + 40 = 0 := by
      exact_mod_cast (show ((10 * r₁ ^ 2 - 9 * r₁ * r₄ + 2 * r₄ ^ 2 - 40 * r₁ +
        24 * r₄ + 40 : ℤ) : ℚ) = 0 by push_cast; rw [hr₂Q] at h1 h2; linarith)
    rcases mul_eq_zero.mp hq4 with ha | ha
    · have : (r₁ - 2) ^ 2 = 0 := by nlinarith
      have : r₁ = 2 := by nlinarith
      exact Or.inr (Or.inr (Or.inr (Or.inl (by ext <;> dsimp <;> omega))))
    · exfalso; nlinarith
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨h1, h2, h4⟩
    have hq1 : r₁ * (r₁ - 2 * r₄ - 8) = 0 := by
      exact_mod_cast (show ((r₁ * (r₁ - 2 * r₄ - 8) : ℤ) : ℚ) = 0 by
        push_cast; rw [hr₂Q] at h1; linarith)
    have hq24 : 2 * r₁ ^ 2 - 9 * r₁ * r₄ + 10 * r₄ ^ 2 + 24 * r₁ - 40 * r₄ + 40 = 0 := by
      exact_mod_cast (show ((2 * r₁ ^ 2 - 9 * r₁ * r₄ + 10 * r₄ ^ 2 + 24 * r₁ -
        40 * r₄ + 40 : ℤ) : ℚ) = 0 by push_cast; rw [hr₂Q] at h2 h4; linarith)
    rcases mul_eq_zero.mp hq1 with ha | ha
    · have : (r₄ - 2) ^ 2 = 0 := by nlinarith
      have : r₄ = 2 := by nlinarith
      exact Or.inr (Or.inl (by ext <;> dsimp <;> omega))
    · exfalso; nlinarith
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨h1, h2, h4⟩
    have hq1 : r₁ * (r₁ - 2 * r₄ - 8) = 0 := by
      exact_mod_cast (show ((r₁ * (r₁ - 2 * r₄ - 8) : ℤ) : ℚ) = 0 by
        push_cast; rw [hr₂Q] at h1; linarith)
    have hq24 : (2 * r₁ + r₄ + 4) * (2 * r₁ + 5 * r₄ + 20) = 0 := by
      exact_mod_cast (show (((2 * r₁ + r₄ + 4) * (2 * r₁ + 5 * r₄ + 20) : ℤ) : ℚ) = 0 by
        push_cast; rw [hr₂Q] at h2 h4; linarith)
    rcases mul_eq_zero.mp hq1 with ha | ha <;> rcases mul_eq_zero.mp hq24 with hb | hb <;>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext <;> dsimp <;> omega)))))
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨h1, h2, h4⟩
    have hq14 : (r₁ - r₄) * (r₁ + r₄ - 8) = 0 := by
      exact_mod_cast (show (((r₁ - r₄) * (r₁ + r₄ - 8) : ℤ) : ℚ) = 0 by
        push_cast; rw [hr₂Q] at h1 h4; linarith)
    have hq12 : 3 * r₁ ^ 2 + 5 * r₁ * r₄ + 2 * r₄ ^ 2 + 16 * r₁ + 24 * r₄ + 40 = 0 := by
      exact_mod_cast (show ((3 * r₁ ^ 2 + 5 * r₁ * r₄ + 2 * r₄ ^ 2 + 16 * r₁ +
        24 * r₄ + 40 : ℤ) : ℚ) = 0 by push_cast; rw [hr₂Q] at h1 h2; linarith)
    rcases mul_eq_zero.mp hq14 with ha | ha
    · have : (r₁ + 2) ^ 2 = 0 := by nlinarith
      have : r₁ = -2 := by nlinarith
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext <;> dsimp <;> omega)))))
    · exfalso; nlinarith
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨h1, h2, h4⟩
    have hq14 : (r₁ - r₄) * (r₁ + r₄ - 8) = 0 := by
      exact_mod_cast (show (((r₁ - r₄) * (r₁ + r₄ - 8) : ℤ) : ℚ) = 0 by
        push_cast; rw [hr₂Q] at h1 h4; linarith)
    have hq12 : (3 * r₁ - 2 * r₄ - 4) * (7 * r₁ - 2 * r₄ - 20) = 0 := by
      exact_mod_cast (show (((3 * r₁ - 2 * r₄ - 4) * (7 * r₁ - 2 * r₄ - 20) : ℤ) : ℚ) = 0 by
        push_cast; rw [hr₂Q] at h1 h2; linarith)
    rcases mul_eq_zero.mp hq14 with ha | ha <;> rcases mul_eq_zero.mp hq12 with hb | hb <;>
      exact Or.inr (Or.inr (Or.inl (by ext <;> dsimp <;> omega)))

/-! ### 3. Primitive level-4 second-derivative identities and scaling stability -/

/-- First primitive level-4 exponent vector `(-4, 2, 0)`, representing `η(2z)^2 / η(z)^4`. -/
def secDerivExp1 : ℕ → ℤ := etaExp4 (-4) 2 0

theorem secDerivExp1_def : secDerivExp1 = etaExp4 (-4) 2 0 := by rfl

/-- Second primitive level-4 exponent vector `(4, -10, 4)`, representing
`η(z)^4 η(4z)^4 / η(2z)^10`. -/
def secDerivExp2 : ℕ → ℤ := etaExp4 4 (-10) 4

theorem secDerivExp2_def : secDerivExp2 = etaExp4 4 (-10) 4 := by rfl

/-- Third primitive level-4 exponent vector `(2, -4, 0)`, representing `η(z)^2 / η(2z)^4`. -/
def secDerivExp3 : ℕ → ℤ := etaExp4 2 (-4) 0

theorem secDerivExp3_def : secDerivExp3 = etaExp4 2 (-4) 0 := by rfl

/-- Fourth primitive level-4 exponent vector `(-2, 2, -2)`, representing
`η(2z)^2 / (η(z)^2 η(4z)^2)`. -/
def secDerivExp4 : ℕ → ℤ := etaExp4 (-2) 2 (-2)

theorem secDerivExp4_def : secDerivExp4 = etaExp4 (-2) 2 (-2) := by rfl

private lemma etaQuotient_four_congr (r : ℕ → ℤ) (z : ℍ) :
    etaQuotient 4 r z = etaQuotient 4 (etaExp4 (r 1) (r 2) (r 4)) z := by
  rw [etaQuotient_def, etaQuotient_def, divs_four]
  refine Finset.prod_congr rfl fun t ht ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> simp [etaExp4_def]

private lemma etaQuotient_four_mul_eq (a₁ a₂ a₄ b₁ b₂ b₄ : ℤ) (z : ℍ) :
    etaQuotient 4 (etaExp4 a₁ a₂ a₄) z * etaQuotient 4 (etaExp4 b₁ b₂ b₄) z =
      etaQuotient 4 (etaExp4 (a₁ + b₁) (a₂ + b₂) (a₄ + b₄)) z := by
  have h2 : ModularForm.eta (2 * (z : ℂ)) ≠ 0 := by
    simpa [coe_scaleUHP] using ModularForm.eta_ne_zero (scaleUHP 2 (by norm_num) z).im_pos
  have h4 : ModularForm.eta (4 * (z : ℂ)) ≠ 0 := by
    simpa [coe_scaleUHP] using ModularForm.eta_ne_zero (scaleUHP 4 (by norm_num) z).im_pos
  rw [etaQuotient_four_eq, etaQuotient_four_eq, etaQuotient_four_eq,
    zpow_add₀ (ModularForm.eta_ne_zero z.im_pos), zpow_add₀ h2, zpow_add₀ h4]
  ring

private lemma etaQuotient_two_eq_four (a₁ a₂ : ℤ) (z : ℍ) :
    etaQuotient 2 (etaExp2 a₁ a₂) z = etaQuotient 4 (etaExp4 a₁ a₂ 0) z := by
  rw [etaQuotient_two_eq, etaQuotient_four_eq, zpow_zero, mul_one]

/-- Second-derivative identity for `secDerivExp1`:
`D^2(η(2z)^2 / η(z)^4) = 4 η(2z)^18 / η(z)^12`. -/
theorem secDerivExp1_identity (z : ℍ) :
    ramanujanDeriv (ramanujanDeriv (etaQuotient 4 secDerivExp1)) z =
      4 * etaQuotient 4 (etaExp4 (-12) 18 0) z := by
  have hdiv := ramanujanDeriv_two_etaQuotient_four_div_of_weight_neg_one secDerivExp1
    (by simp [secDerivExp1_def, etaExp4_def]) z
  have h1 := etaW4_1MF_eq_etaQuotient z
  rw [etaW4_1MF_apply, etaQuotient_two_eq_four] at h1
  have hq : ramanujanDeriv (ramanujanDeriv (etaQuotient 4 secDerivExp1)) z /
      etaQuotient 4 secDerivExp1 z = 4 * etaQuotient 4 (etaExp4 (-8) 16 0) z := by
    rw [hdiv, ← h1]; simp only [secDerivExp1_def, etaExp4_def]; norm_num; ring
  rw [(div_eq_iff (etaQuotient_ne_zero 4 secDerivExp1 z)).mp hq, mul_assoc, secDerivExp1_def,
    etaQuotient_four_mul_eq]; norm_num

/-- Second-derivative identity for `secDerivExp2`:
`D^2(η(z)^4 η(4z)^4 / η(2z)^10) = -4 η(z)^12 η(4z)^12 / η(2z)^18`. -/
theorem secDerivExp2_identity (z : ℍ) :
    ramanujanDeriv (ramanujanDeriv (etaQuotient 4 secDerivExp2)) z =
      -4 * etaQuotient 4 (etaExp4 12 (-18) 12) z := by
  have hdiv := ramanujanDeriv_two_etaQuotient_four_div_of_weight_neg_one secDerivExp2
    (by simp [secDerivExp2_def, etaExp4_def]) z
  have h3 := etaW4_3MF_eq_etaQuotient z
  rw [etaW4_3MF_apply] at h3
  have hq : ramanujanDeriv (ramanujanDeriv (etaQuotient 4 secDerivExp2)) z /
      etaQuotient 4 secDerivExp2 z = -4 * etaQuotient 4 (etaExp4 8 (-8) 8) z := by
    rw [hdiv, ← h3]; simp only [secDerivExp2_def, etaExp4_def]; norm_num; ring
  rw [(div_eq_iff (etaQuotient_ne_zero 4 secDerivExp2 z)).mp hq, mul_assoc, secDerivExp2_def,
    etaQuotient_four_mul_eq]; norm_num

/-- Second-derivative identity for `secDerivExp3`:
`D^2(η(z)^2 / η(2z)^4) = (1 / 16) η(z)^18 / η(2z)^12`. -/
theorem secDerivExp3_identity (z : ℍ) :
    ramanujanDeriv (ramanujanDeriv (etaQuotient 4 secDerivExp3)) z =
      (1 / 16 : ℂ) * etaQuotient 4 (etaExp4 18 (-12) 0) z := by
  have hdiv := ramanujanDeriv_two_etaQuotient_four_div_of_weight_neg_one secDerivExp3
    (by simp [secDerivExp3_def, etaExp4_def]) z
  have h4 := etaW4_4MF_eq_etaQuotient z
  rw [etaW4_4MF_apply, etaQuotient_two_eq_four] at h4
  have hq : ramanujanDeriv (ramanujanDeriv (etaQuotient 4 secDerivExp3)) z /
      etaQuotient 4 secDerivExp3 z = (1 / 16 : ℂ) * etaQuotient 4 (etaExp4 16 (-8) 0) z := by
    rw [hdiv, ← h4]; simp only [secDerivExp3_def, etaExp4_def]; norm_num; ring
  rw [(div_eq_iff (etaQuotient_ne_zero 4 secDerivExp3 z)).mp hq, mul_assoc, secDerivExp3_def,
    etaQuotient_four_mul_eq]; norm_num

/-- Second-derivative identity for `secDerivExp4`:
`D^2(η(2z)^2 / (η(z)^2 η(4z)^2)) = (1 / 16) η(2z)^42 / (η(z)^18 η(4z)^18)`. -/
theorem secDerivExp4_identity (z : ℍ) :
    ramanujanDeriv (ramanujanDeriv (etaQuotient 4 secDerivExp4)) z =
      (1 / 16 : ℂ) * etaQuotient 4 (etaExp4 (-18) 42 (-18)) z := by
  have hdiv := ramanujanDeriv_two_etaQuotient_four_div_of_weight_neg_one secDerivExp4
    (by simp [secDerivExp4_def, etaExp4_def]) z
  have h2 := etaW4_2MF_eq_etaQuotient z
  rw [etaW4_2MF_apply] at h2
  have hq : ramanujanDeriv (ramanujanDeriv (etaQuotient 4 secDerivExp4)) z /
      etaQuotient 4 secDerivExp4 z = (1 / 16 : ℂ) * etaQuotient 4 (etaExp4 (-16) 40 (-16)) z := by
    rw [hdiv, ← h2]; simp only [secDerivExp4_def, etaExp4_def]; norm_num; ring
  rw [(div_eq_iff (etaQuotient_ne_zero 4 secDerivExp4 z)).mp hq, mul_assoc, secDerivExp4_def,
    etaQuotient_four_mul_eq]; norm_num

/-- Scaling rule for the second Ramanujan derivative: `D^2(z ↦ g(tz))(z) = t^2 (D^2 g)(tz)`. -/
theorem ramanujanDeriv_two_scaleUHP {g : ℍ → ℂ} (hg : MDiff g) (t : ℕ) (ht : 0 < t) (z : ℍ) :
    ramanujanDeriv (ramanujanDeriv (fun w ↦ g (scaleUHP t ht w))) z =
      (t : ℂ) ^ 2 * ramanujanDeriv (ramanujanDeriv g) (scaleUHP t ht z) := by
  have h1 : ramanujanDeriv (fun w ↦ g (scaleUHP t ht w)) =
      fun w ↦ (t : ℂ) * ramanujanDeriv g (scaleUHP t ht w) :=
    funext (ramanujanDeriv_scaleUHP hg t ht)
  rw [h1, ramanujanDeriv_const_mul (t : ℂ)
      (mdifferentiable_comp_scaleUHP (ramanujanDeriv_mdifferentiable hg) t ht) z,
    ramanujanDeriv_scaleUHP (ramanujanDeriv_mdifferentiable hg) t ht z]
  ring

/-- Doubling relation between level-4 eta quotients supported on `{2, 4}` and `{1, 2}`:
`η(2z)^{a_1} η(4z)^{a_2} = (η(w)^{a_1} η(2w)^{a_2})|_{w = 2z}`. -/
theorem etaQuotient_four_scale_two_eq (a₁ a₂ : ℤ) (z : ℍ) :
    etaQuotient 4 (etaExp4 0 a₁ a₂) z =
      etaQuotient 4 (etaExp4 a₁ a₂ 0) (scaleUHP 2 (by norm_num) z) := by
  rw [etaQuotient_four_eq, etaQuotient_four_eq, coe_scaleUHP]
  simp only [zpow_zero, one_mul, mul_one, Nat.cast_ofNat]
  rw [show (2 : ℂ) * (2 * (z : ℂ)) = 4 * (z : ℂ) by ring]

/-! ### 4. Repaired Theorem 1.6 -/

private lemma etaQuotient_div_eq_mul_level {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (r₁ r₂ : ℕ → ℤ) (z : ℍ) :
    etaQuotient N₂ r₂ z / etaQuotient N₁ r₁ z =
      etaQuotient (N₁ * N₂) (fun t ↦ (if t ∣ N₂ then r₂ t else 0) -
        (if t ∣ N₁ then r₁ t else 0)) z := by
  have hlift (M N : ℕ) (hM : 0 < M) (hN : 0 < N) (hMN : M ∣ N) (r : ℕ → ℤ) :
      etaQuotient M r z = etaQuotient N (fun t ↦ if t ∣ M then r t else 0) z := by
    rw [etaQuotient_def, etaQuotient_def]
    have hsub : M.divisors ⊆ N.divisors := fun t ht ↦
      Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors ht).trans hMN, hN.ne'⟩
    rw [← Finset.prod_subset hsub]
    · exact Finset.prod_congr rfl fun t ht ↦ by simp [Nat.dvd_of_mem_divisors ht]
    · intro t _ hnot
      have hnd : ¬ t ∣ M := fun h ↦ hnot (Nat.mem_divisors.mpr ⟨h, hM.ne'⟩)
      simp [hnd]
  have h12 : 0 < N₁ * N₂ := Nat.mul_pos hN₁ hN₂
  rw [hlift N₂ (N₁ * N₂) hN₂ h12 (Nat.dvd_mul_left N₂ N₁) r₂,
    hlift N₁ (N₁ * N₂) hN₁ h12 (Nat.dvd_mul_right N₁ N₂) r₁,
    etaQuotient_def, etaQuotient_def, etaQuotient_def, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun t ht ↦ (zpow_sub₀ ?_ _ _).symm
  rw [← coe_scaleUHP t (Nat.pos_of_mem_divisors ht) z]
  exact ModularForm.eta_ne_zero (scaleUHP t (Nat.pos_of_mem_divisors ht) z).im_pos

private lemma etaQuotient_scale_mul {M t : ℕ} (hM : 0 < M) (ht : 0 < t) (r : ℕ → ℤ) (z : ℍ) :
    etaQuotient M r (scaleUHP t ht z) =
      etaQuotient (M * t) (fun d ↦ if t ∣ d ∧ d / t ∣ M then r (d / t) else 0) z := by
  rw [etaQuotient_def, etaQuotient_def]
  have hMt : 0 < M * t := Nat.mul_pos hM ht
  have hmap : ∀ d ∈ M.divisors, t * d ∈ (M * t).divisors := fun d hd ↦
    Nat.mem_divisors.mpr
      ⟨mul_comm M t ▸ Nat.mul_dvd_mul_left t (Nat.dvd_of_mem_divisors hd), hMt.ne'⟩
  rw [← Finset.prod_subset (s₁ := M.divisors.image (t * ·)) (Finset.image_subset_iff.mpr hmap)]
  · rw [Finset.prod_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left ht h)]
    refine Finset.prod_congr rfl fun d hd ↦ ?_
    have hdt : t ∣ t * d ∧ (t * d) / t ∣ M :=
      ⟨dvd_mul_right t d, by rw [Nat.mul_div_cancel_left d ht]; exact Nat.dvd_of_mem_divisors hd⟩
    rw [coe_scaleUHP, ite_eq_left_iff.mpr (fun h ↦ absurd hdt h), Nat.mul_div_cancel_left d ht]
    push_cast; ring_nf
  · intro d _ hnot
    have hnd : ¬ (t ∣ d ∧ d / t ∣ M) := fun ⟨⟨k, hk⟩, hkd⟩ ↦ by
      rw [hk, Nat.mul_div_cancel_left k ht] at hkd
      exact hnot (Finset.mem_image.mpr ⟨k, Nat.mem_divisors.mpr ⟨hkd, hM.ne'⟩, hk.symm⟩)
    simp [hnd]

private lemma exists_secondDeriv_of_trivialExt {r s s₂ : ℕ → ℤ} {c : ℂ} (hc : c ≠ 0)
    (hid : ∀ z : ℍ, ramanujanDeriv (ramanujanDeriv (etaQuotient 4 s)) z = c * etaQuotient 4 s₂ z)
    (hext : IsTrivialSecondDerivExt (etaQuotient 4 s) (etaQuotient 4 r)) :
    ∃ (N₂ : ℕ) (_ : 0 < N₂) (r₂ : ℕ → ℤ) (c₀ : ℂ), c₀ ≠ 0 ∧
      ∀ z : ℍ, ramanujanDeriv (ramanujanDeriv (etaQuotient 4 r)) z = c₀ * etaQuotient N₂ r₂ z := by
  obtain ⟨t, ht, hfun⟩ := (isTrivialSecondDerivExt_iff _ _).mp hext
  refine ⟨4 * t, Nat.mul_pos (by norm_num) ht,
    fun d ↦ if t ∣ d ∧ d / t ∣ 4 then s₂ (d / t) else 0, (t : ℂ) ^ 2 * c,
    mul_ne_zero (pow_ne_zero 2 (by exact_mod_cast ht.ne')) hc, fun z ↦ ?_⟩
  rw [show etaQuotient 4 r = fun w ↦ etaQuotient 4 s (scaleUHP t ht w) from funext hfun,
    ramanujanDeriv_two_scaleUHP (etaQuotient_mdifferentiable 4 s) t ht z, hid (scaleUHP t ht z),
    etaQuotient_scale_mul (by norm_num) ht s₂ z]
  ring

private lemma trivialExt_of_six_tuples {r : ℕ → ℤ}
    (hcases : (r 1, r 2, r 4) = (-4, 2, 0) ∨ (r 1, r 2, r 4) = (0, -4, 2) ∨
      (r 1, r 2, r 4) = (4, -10, 4) ∨ (r 1, r 2, r 4) = (2, -4, 0) ∨
      (r 1, r 2, r 4) = (0, 2, -4) ∨ (r 1, r 2, r 4) = (-2, 2, -2)) :
    IsTrivialSecondDerivExt (etaQuotient 4 secDerivExp1) (etaQuotient 4 r) ∨
      IsTrivialSecondDerivExt (etaQuotient 4 secDerivExp2) (etaQuotient 4 r) ∨
      IsTrivialSecondDerivExt (etaQuotient 4 secDerivExp3) (etaQuotient 4 r) ∨
      IsTrivialSecondDerivExt (etaQuotient 4 secDerivExp4) (etaQuotient 4 r) := by
  have hcongr : etaQuotient 4 r = etaQuotient 4 (etaExp4 (r 1) (r 2) (r 4)) :=
    funext (etaQuotient_four_congr r)
  rcases hcases with h | h | h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;> rcases h with ⟨h1, h2, h4⟩ <;> rw [h1, h2, h4] at hcongr
  · exact Or.inl ((isTrivialSecondDerivExt_iff _ _).mpr
      ⟨1, one_pos, fun z ↦ by rw [scaleUHP_one, hcongr, secDerivExp1_def]⟩)
  · exact Or.inl ((isTrivialSecondDerivExt_iff _ _).mpr
      ⟨2, by norm_num, fun z ↦ by
        rw [hcongr, secDerivExp1_def, etaQuotient_four_scale_two_eq]⟩)
  · exact Or.inr (Or.inl ((isTrivialSecondDerivExt_iff _ _).mpr
      ⟨1, one_pos, fun z ↦ by rw [scaleUHP_one, hcongr, secDerivExp2_def]⟩))
  · exact Or.inr (Or.inr (Or.inl ((isTrivialSecondDerivExt_iff _ _).mpr
      ⟨1, one_pos, fun z ↦ by rw [scaleUHP_one, hcongr, secDerivExp3_def]⟩)))
  · exact Or.inr (Or.inr (Or.inl ((isTrivialSecondDerivExt_iff _ _).mpr
      ⟨2, by norm_num, fun z ↦ by
        rw [hcongr, secDerivExp3_def, etaQuotient_four_scale_two_eq]⟩)))
  · exact Or.inr (Or.inr (Or.inr ((isTrivialSecondDerivExt_iff _ _).mpr
      ⟨1, one_pos, fun z ↦ by rw [scaleUHP_one, hcongr, secDerivExp4_def]⟩)))

private lemma exists_secondDeriv_of_four_trivialExt {r : ℕ → ℤ}
    (h : IsTrivialSecondDerivExt (etaQuotient 4 secDerivExp1) (etaQuotient 4 r) ∨
      IsTrivialSecondDerivExt (etaQuotient 4 secDerivExp2) (etaQuotient 4 r) ∨
      IsTrivialSecondDerivExt (etaQuotient 4 secDerivExp3) (etaQuotient 4 r) ∨
      IsTrivialSecondDerivExt (etaQuotient 4 secDerivExp4) (etaQuotient 4 r)) :
    ∃ (N₂ : ℕ) (_ : 0 < N₂) (r₂ : ℕ → ℤ) (c₀ : ℂ), c₀ ≠ 0 ∧
      ∀ z : ℍ, ramanujanDeriv (ramanujanDeriv (etaQuotient 4 r)) z = c₀ * etaQuotient N₂ r₂ z := by
  rcases h with h | h | h | h
  · exact exists_secondDeriv_of_trivialExt (by norm_num) secDerivExp1_identity h
  · exact exists_secondDeriv_of_trivialExt (by norm_num) secDerivExp2_identity h
  · exact exists_secondDeriv_of_trivialExt (by norm_num) secDerivExp3_identity h
  · exact exists_secondDeriv_of_trivialExt (by norm_num) secDerivExp4_identity h

/-- Exact level-4 classification (repaired Theorem 1.6): a level-4 eta quotient `etaQuotient 4 r`
has a second Ramanujan derivative equal to a nonzero scalar multiple of an eta quotient if and only
if `(r 1, r 2, r 4)` is one of the six triples `(-4, 2, 0)`, `(0, -4, 2)`, `(4, -10, 4)`,
`(2, -4, 0)`, `(0, 2, -4)`, or `(-2, 2, -2)`. -/
theorem theorem_1_6_exact (r : ℕ → ℤ) :
    (∃ (N₂ : ℕ) (_ : 0 < N₂) (r₂ : ℕ → ℤ) (c₀ : ℂ), c₀ ≠ 0 ∧
      ∀ z : ℍ, ramanujanDeriv (ramanujanDeriv (etaQuotient 4 r)) z = c₀ * etaQuotient N₂ r₂ z) ↔
    (r 1, r 2, r 4) = (-4, 2, 0) ∨ (r 1, r 2, r 4) = (0, -4, 2) ∨ (r 1, r 2, r 4) = (4, -10, 4) ∨
      (r 1, r 2, r 4) = (2, -4, 0) ∨ (r 1, r 2, r 4) = (0, 2, -4) ∨
      (r 1, r 2, r 4) = (-2, 2, -2) := by
  constructor
  · rintro ⟨N₂, hN₂, r₂, c₀, hc₀, heq⟩
    let r₂' : ℕ → ℤ := fun t ↦ (if t ∣ N₂ then r₂ t else 0) - (if t ∣ 4 then r t else 0)
    have hdiv : ∀ z : ℍ,
        ramanujanDeriv (ramanujanDeriv (etaQuotient 4 r)) z / etaQuotient 4 r z =
          c₀ * etaQuotient (4 * N₂) r₂' z := fun z ↦ by
      rw [heq z, mul_div_assoc, etaQuotient_div_eq_mul_level (by norm_num) hN₂ r r₂ z]
    have hwt : etaWeight 4 r = -1 :=
      (proposition_4_1 (by norm_num) (Nat.mul_pos (by norm_num) hN₂) r r₂' hc₀ hdiv).1
    have hw : r 1 + r 2 + r 4 = -2 := by
      rw [etaWeight_def, divs_four, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        at hwt
      exact_mod_cast (show ((r 1 + r 2 + r 4 : ℤ) : ℚ) = -2 by push_cast; linarith)
    let coeffs := secondDerivCoeffs4 (r 1) (r 2) (r 4)
    let s : ℕ → ℚ := fun t ↦ if t = 1 then coeffs.1 else if t = 2 then coeffs.2.1 else coeffs.2.2
    have hMF_eq : ∀ z : ℍ, secondDerivEtaQuotient4MF r z =
        (s 1 : ℂ) * eisensteinSeries 4 z +
          (s 2 : ℂ) * eisensteinSeries 4 (scaleUHP 2 (by norm_num) z) +
          (s 4 : ℂ) * eisensteinSeries 4 (scaleUHP 4 (by norm_num) z) := fun z ↦ by
      simpa [s, coeffs] using secondDerivEtaQuotient4MF_apply r z
    have hMF_ne : ∀ z : ℍ, secondDerivEtaQuotient4MF r z ≠ 0 := fun z ↦ by
      have ha := secondDerivEtaQuotient4MF_apply r z
      have hb := ramanujanDeriv_two_etaQuotient_four_div_of_weight_neg_one r hw z
      dsimp only at ha hb
      rw [ha, ← hb, hdiv z]
      exact mul_ne_zero hc₀ (etaQuotient_ne_zero (4 * N₂) r₂' z)
    have hrays :=
      nonvanishing_eisensteinSpace_4_4_rays (secondDerivEtaQuotient4MF r) s hMF_eq hMF_ne
    have hs_eq : (s 1, s 2, s 4) = secondDerivCoeffs4 (r 1) (r 2) (r 4) := by simp [s, coeffs]
    rw [hs_eq] at hrays
    exact secondDerivCoeffs4_ray_solutions (r 1) (r 2) (r 4) hw hrays
  · exact fun hcases ↦ exists_secondDeriv_of_four_trivialExt (trivialExt_of_six_tuples hcases)

/-- Repaired Theorem 1.6: up to trivial scaling extensions `f(z) ↦ f(t z)`,
the level-4 eta quotients whose second Ramanujan derivative is a nonzero scalar multiple of an eta
quotient are precisely the four primitive quotients `secDerivExp1`, `secDerivExp2`, `secDerivExp3`,
and `secDerivExp4`. -/
theorem theorem_1_6_repaired (r : ℕ → ℤ) :
    (∃ (N₂ : ℕ) (_ : 0 < N₂) (r₂ : ℕ → ℤ) (c₀ : ℂ), c₀ ≠ 0 ∧
      ∀ z : ℍ, ramanujanDeriv (ramanujanDeriv (etaQuotient 4 r)) z = c₀ * etaQuotient N₂ r₂ z) ↔
    IsTrivialSecondDerivExt (etaQuotient 4 secDerivExp1) (etaQuotient 4 r) ∨
      IsTrivialSecondDerivExt (etaQuotient 4 secDerivExp2) (etaQuotient 4 r) ∨
      IsTrivialSecondDerivExt (etaQuotient 4 secDerivExp3) (etaQuotient 4 r) ∨
      IsTrivialSecondDerivExt (etaQuotient 4 secDerivExp4) (etaQuotient 4 r) :=
  ⟨fun h ↦ trivialExt_of_six_tuples ((theorem_1_6_exact r).mp h),
    exists_secondDeriv_of_four_trivialExt⟩

/-- Integer-order specialization of repaired Theorem 1.6: among level-4 eta quotients with integer
order at `∞` (i.e. `24 ∣ ∑_{t ∣ 4} t r_t`), the solutions up to trivial scaling extensions are
precisely `secDerivExp1` and `secDerivExp2` (both of order `0` at `∞`). -/
theorem theorem_1_6_repaired_intOrder (r : ℕ → ℤ) (h24 : (24 : ℤ) ∣ etaQOrder24 4 r) :
    (∃ (N₂ : ℕ) (_ : 0 < N₂) (r₂ : ℕ → ℤ) (c₀ : ℂ), c₀ ≠ 0 ∧
      ∀ z : ℍ, ramanujanDeriv (ramanujanDeriv (etaQuotient 4 r)) z = c₀ * etaQuotient N₂ r₂ z) ↔
    IsTrivialSecondDerivExt (etaQuotient 4 secDerivExp1) (etaQuotient 4 r) ∨
      IsTrivialSecondDerivExt (etaQuotient 4 secDerivExp2) (etaQuotient 4 r) := by
  constructor
  · intro h
    have hord : etaQOrder24 4 r = r 1 + 2 * r 2 + 4 * r 4 := by
      rw [etaQOrder24_def, divs_four, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      ring
    have hcongr : etaQuotient 4 r = etaQuotient 4 (etaExp4 (r 1) (r 2) (r 4)) :=
      funext (etaQuotient_four_congr r)
    rcases (theorem_1_6_exact r).mp h with h1 | h1 | h1 | h1 | h1 | h1 <;>
      simp only [Prod.mk.injEq] at h1 <;> rcases h1 with ⟨a, b, c⟩
    · rw [a, b, c] at hcongr
      exact Or.inl ((isTrivialSecondDerivExt_iff _ _).mpr
        ⟨1, one_pos, fun z ↦ by rw [scaleUHP_one, hcongr, secDerivExp1_def]⟩)
    · rw [a, b, c] at hcongr
      exact Or.inl ((isTrivialSecondDerivExt_iff _ _).mpr
        ⟨2, by norm_num, fun z ↦ by
          rw [hcongr, secDerivExp1_def, etaQuotient_four_scale_two_eq]⟩)
    · rw [a, b, c] at hcongr
      exact Or.inr ((isTrivialSecondDerivExt_iff _ _).mpr
        ⟨1, one_pos, fun z ↦ by rw [scaleUHP_one, hcongr, secDerivExp2_def]⟩)
    · exfalso; rw [hord, a, b, c] at h24; omega
    · exfalso; rw [hord, a, b, c] at h24; omega
    · exfalso; rw [hord, a, b, c] at h24; omega
  · rintro (h | h)
    · exact (theorem_1_6_repaired r).mpr (Or.inl h)
    · exact (theorem_1_6_repaired r).mpr (Or.inr (Or.inl h))

/-! ### 5. Counterexamples refuting the literal uniqueness claim in Theorem 1.6 -/

private lemma hasSum_eisensteinSeries_two_scale (d : ℕ) (hd : 0 < d) (z : ℍ) :
    HasSum (fun n : ℕ ↦
        (if d ∣ n then (eisensteinSeriesCoeff 2 (n / d) : ℂ) else 0) •
          Function.Periodic.qParam 1 (z : ℂ) ^ n)
      (eisensteinSeries 2 (scaleUHP d hd z)) := by
  refine (Function.Injective.hasSum_iff (mul_right_injective₀ hd.ne') fun n hn ↦ ?_).mp
    ((hasSum_eisensteinSeries even_two (by norm_num) (scaleUHP d hd z)).congr_fun fun m ↦ ?_)
  · have hnd : ¬ d ∣ n := fun ⟨j, hj⟩ ↦ hn ⟨j, hj.symm⟩; simp [hnd]
  · simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hd,
      smul_eq_mul, Function.Periodic.qParam, Complex.ofReal_one, div_one, coe_scaleUHP,
      ← Complex.exp_nat_mul]
    congr 2; push_cast; ring

private lemma hasSum_zero_coeff_eq_zero {a : ℕ → ℂ}
    (hsum : ∀ z : ℍ, HasSum (fun n : ℕ ↦ a n • Function.Periodic.qParam 1 (z : ℂ) ^ n) 0) (n : ℕ) :
    a n = 0 := by
  let f0 : ModularForm ((Gamma0 1).map (mapGL ℝ)) 2 := 0
  have h0 := ModularFormClass.qExpansion_coeff_unique (f := f0) one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map 1) (fun z ↦ by simpa [f0] using hsum z) n
  have hq0 : (UpperHalfPlane.qExpansion 1 f0).coeff n = 0 := by
    have htriv : ∀ z : ℍ, HasSum (fun m : ℕ ↦ (0 : ℂ) • Function.Periodic.qParam 1 (z : ℂ) ^ m)
        (f0 z) := fun _ ↦ by simp [f0]
    simpa using (ModularFormClass.qExpansion_coeff_unique (f := f0) one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 1) htriv n).symm
  exact h0.trans hq0

private lemma not_trivialExt_secDerivExp1_of_ne (r : ℕ → ℤ) (h1 : r 1 ≠ -4) (h0 : r 1 ≠ 0) :
    ¬ IsTrivialSecondDerivExt (etaQuotient 4 secDerivExp1) (etaQuotient 4 r) := by
  intro hext
  obtain ⟨t, ht, hfun⟩ := (isTrivialSecondDerivExt_iff _ _).mp hext
  have hlog : ∀ z : ℍ,
      -(r 1 : ℂ) * eisensteinSeries 2 z -
        2 * (r 2 : ℂ) * eisensteinSeries 2 (scaleUHP 2 (by norm_num) z) -
        4 * (r 4 : ℂ) * eisensteinSeries 2 (scaleUHP 4 (by norm_num) z) =
      4 * (t : ℂ) * eisensteinSeries 2 (scaleUHP t ht z) -
        4 * (t : ℂ) * eisensteinSeries 2 (scaleUHP (2 * t) (Nat.mul_pos (by norm_num) ht) z) := by
    intro z
    have hdiv : (4 : ℕ).divisors.attach = {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩} :=
      by decide
    have hlhs : ramanujanDeriv (etaQuotient 4 r) z / etaQuotient 4 r z =
        -(r 1 : ℂ) * eisensteinSeries 2 z -
          2 * (r 2 : ℂ) * eisensteinSeries 2 (scaleUHP 2 (by norm_num) z) -
          4 * (r 4 : ℂ) * eisensteinSeries 2 (scaleUHP 4 (by norm_num) z) := by
      rw [ramanujanDeriv_etaQuotient_div, hdiv, Finset.sum_insert (by decide),
        Finset.sum_pair (by decide)]
      simp only [Nat.cast_one, one_mul, scaleUHP_one, Nat.cast_ofNat]; ring
    have hrhs : ramanujanDeriv (etaQuotient 4 r) z / etaQuotient 4 r z =
        4 * (t : ℂ) * eisensteinSeries 2 (scaleUHP t ht z) -
          4 * (t : ℂ) * eisensteinSeries 2 (scaleUHP (2 * t) (Nat.mul_pos (by norm_num) ht) z) := by
      rw [show etaQuotient 4 r = fun w ↦ etaQuotient 4 secDerivExp1 (scaleUHP t ht w) from
          funext hfun,
        ramanujanDeriv_scaleUHP (etaQuotient_mdifferentiable 4 secDerivExp1) t ht z, mul_div_assoc,
        ramanujanDeriv_etaQuotient_div, hdiv, Finset.sum_insert (by decide),
        Finset.sum_pair (by decide)]
      simp only [secDerivExp1_def, etaExp4_def, scaleUHP_one, Nat.cast_one, Nat.cast_ofNat,
        ← scaleUHP_mul 2 t (by norm_num) ht z]
      norm_num; ring
    exact hlhs.symm.trans hrhs
  let c (d : ℕ) (n : ℕ) : ℂ := if d ∣ n then (eisensteinSeriesCoeff 2 (n / d) : ℂ) else 0
  have hsum0 : ∀ z : ℍ, HasSum (fun n : ℕ ↦
      (-(r 1 : ℂ) * c 1 n - 2 * (r 2 : ℂ) * c 2 n - 4 * (r 4 : ℂ) * c 4 n -
        4 * (t : ℂ) * c t n + 4 * (t : ℂ) * c (2 * t) n) •
        Function.Periodic.qParam 1 (z : ℂ) ^ n) 0 := fun z ↦ by
    have h1s := (hasSum_eisensteinSeries_two_scale 1 one_pos z).mul_left (-(r 1 : ℂ))
    have h2s := (hasSum_eisensteinSeries_two_scale 2 (by norm_num) z).mul_left (2 * (r 2 : ℂ))
    have h4s := (hasSum_eisensteinSeries_two_scale 4 (by norm_num) z).mul_left (4 * (r 4 : ℂ))
    have hts := (hasSum_eisensteinSeries_two_scale t ht z).mul_left (4 * (t : ℂ))
    have h2ts :=
      (hasSum_eisensteinSeries_two_scale (2 * t) (Nat.mul_pos (by norm_num) ht) z).mul_left
        (4 * (t : ℂ))
    have htot := (((h1s.sub h2s).sub h4s).sub hts).add h2ts
    rw [scaleUHP_one] at htot
    have hval0 : -(r 1 : ℂ) * eisensteinSeries 2 z -
        2 * (r 2 : ℂ) * eisensteinSeries 2 (scaleUHP 2 (by norm_num) z) -
        4 * (r 4 : ℂ) * eisensteinSeries 2 (scaleUHP 4 (by norm_num) z) -
        4 * (t : ℂ) * eisensteinSeries 2 (scaleUHP t ht z) +
        4 * (t : ℂ) * eisensteinSeries 2 (scaleUHP (2 * t) (Nat.mul_pos (by norm_num) ht) z) = 0 :=
      by linear_combination hlog z
    rw [hval0] at htot
    exact htot.congr_fun fun n ↦ by simp only [c, smul_eq_mul]; ring
  have hc1 := hasSum_zero_coeff_eq_zero hsum0 1
  have he21 : (eisensteinSeriesCoeff 2 1 : ℂ) = 1 := by
    simp [eisensteinSeriesCoeff_of_ne_zero, ArithmeticFunction.sigma_apply]
  have h2t1 : ¬ (2 * t ∣ 1) := fun h ↦ by have := Nat.le_of_dvd one_pos h; omega
  have h21 : ¬ (2 ∣ 1) := by decide
  have h41 : ¬ (4 ∣ 1) := by decide
  simp only [c, one_dvd, h21, h41, h2t1, ite_true, ite_false, Nat.div_one, he21, mul_one, mul_zero,
    sub_zero, add_zero] at hc1
  by_cases ht1 : t = 1
  · subst ht1; simp only [dvd_refl, ite_true, Nat.div_one, he21, Nat.cast_one, mul_one] at hc1
    have hreq : r 1 = -4 := by
      exact_mod_cast (show (r 1 : ℂ) = (-4 : ℤ) by push_cast; linear_combination -hc1)
    exact h1 hreq
  · have hnt : ¬ (t ∣ 1) := fun h ↦ ht1 (Nat.dvd_one.mp h)
    simp only [hnt, ite_false, mul_zero, sub_zero, neg_eq_zero] at hc1
    exact h0 (by exact_mod_cast hc1)

/-- `secDerivExp2` has vanishing order `0` at `∞` (in particular, integer order `24 ∣ 0`). -/
theorem secDerivExp2_etaQOrder24 : etaQOrder24 4 secDerivExp2 = 0 := by
  rw [etaQOrder24_def, divs_four, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [secDerivExp2_def, etaExp4_def]

/-- Counterexample to literal Theorem 1.6 (even under integer order at `∞`):
`η(z)^4 η(4z)^4 / η(2z)^10` is not a trivial scaling extension of `η(2z)^2 / η(z)^4`. -/
theorem secDerivExp2_not_trivialExt_secDerivExp1 :
    ¬ IsTrivialSecondDerivExt (etaQuotient 4 secDerivExp1) (etaQuotient 4 secDerivExp2) :=
  not_trivialExt_secDerivExp1_of_ne secDerivExp2
    (by simp [secDerivExp2_def, etaExp4_def]) (by simp [secDerivExp2_def, etaExp4_def])

/-- Counterexample to literal Theorem 1.6:
`η(z)^2 / η(2z)^4` is not a trivial scaling extension of `η(2z)^2 / η(z)^4`. -/
theorem secDerivExp3_not_trivialExt_secDerivExp1 :
    ¬ IsTrivialSecondDerivExt (etaQuotient 4 secDerivExp1) (etaQuotient 4 secDerivExp3) :=
  not_trivialExt_secDerivExp1_of_ne secDerivExp3
    (by simp [secDerivExp3_def, etaExp4_def]) (by simp [secDerivExp3_def, etaExp4_def])

/-- Counterexample to literal Theorem 1.6:
`η(2z)^2 / (η(z)^2 η(4z)^2)` is not a trivial scaling extension of `η(2z)^2 / η(z)^4`. -/
theorem secDerivExp4_not_trivialExt_secDerivExp1 :
    ¬ IsTrivialSecondDerivExt (etaQuotient 4 secDerivExp1) (etaQuotient 4 secDerivExp4) :=
  not_trivialExt_secDerivExp1_of_ne secDerivExp4
    (by simp [secDerivExp4_def, etaExp4_def]) (by simp [secDerivExp4_def, etaExp4_def])

end Papers.arxiv_2306_10218
