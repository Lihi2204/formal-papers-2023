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

public import Papers.arxiv_2306_10218.CuspExpansion

/-!
# Vanishing-Order Bounds for Primitive Prime-Power Eisenstein Series

Formalization of Lemma 3.1, Theorem 1.1, Remark 1.2(1),
the `m = 0` erratum witnesses, and the primitive descent lemma for `ℰ_k(p^m)` from Akbary–Aygin
(`arXiv:2306.10218`).

## Main declarations

- `sl2zUnitCusp`, `exists_SL2Z_prime_pow_rep`, `cuspTranslationOrbit_Gamma0_four_cases`,
  `cuspTranslationOrbit_Gamma0_four_pairwise_ne`: standard prime-power `SL(2, ℤ)` cusp
  representatives and explicit classification of the three cusps of `Γ₀(4)`.
- `lemma_3_1`, `orderAtCusp_four_gt_one_of_i_zero`, `orderAtCusp_four_gt_one_of_i_two`,
  `orderAtCusp_four_gt_two_of_i_one`: Lemma 3.1 and level-`4` boundary bounds.
- `mem_oldSpace_of_coeff_top_eq_zero`, `mem_oldSpace_of_coeff_one_eq_zero`,
  `zero_mem_oldSpace_prime_pow`, `ne_zero_of_mem_primitiveSpace_prime_pow`,
  `orderAtCuspTranslationOrbit_le_one_of_mem_primitiveSpace`,
  `orderAtCuspTranslationOrbit_four_bounds`: old-space criteria and Remark 1.2(1).
- `theorem_1_1`, `theorem_1_1_pos`, `oldSpace_one_eq_empty`, `zero_mem_primitiveSpace_one`,
  `primitiveSpace_two_one_eq_singleton_zero`: Theorem 1.1 and `m = 0` errata.
- `exists_primitive_of_mem_eisensteinSpace_prime_pow`: primitive descent in `ℰ_k(p^m)`.

## Axioms

All results in this module use only standard Lean axioms.
-/

public section

open scoped ArithmeticFunction.sigma MatrixGroups ModularForm Manifold Pointwise Topology
open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti.ModularForm (CuspTranslationOrbit orderAtCuspTranslationOrbit)

namespace Papers.arxiv_2306_10218

/-! ### Standard prime-power cusp representatives -/

/-- The standard `SL(2, ℤ)` cusp representative `[[1, 0], [c, 1]]` for the cusp `1/c`. -/
def sl2zUnitCusp (c : ℤ) : SL(2, ℤ) :=
  ⟨!![1, 0; c, 1], by simp [Matrix.det_fin_two]⟩

theorem sl2zUnitCusp_def (c : ℤ) :
    sl2zUnitCusp c = ⟨!![1, 0; c, 1], by simp [Matrix.det_fin_two]⟩ := by rfl

@[simp]
theorem sl2zUnitCusp_10 (c : ℤ) : (sl2zUnitCusp c) 1 0 = c := by simp [sl2zUnitCusp]

@[simp]
theorem sl2zUnitCusp_11 (c : ℤ) : (sl2zUnitCusp c) 1 1 = 1 := by simp [sl2zUnitCusp]

/-- Every cusp translation orbit of `Γ₀(p^m)` has a representative `M ∈ SL(2, ℤ)` with bottom-left
entry `M 1 0 = p^i` for some `0 ≤ i ≤ m`. -/
theorem exists_SL2Z_prime_pow_rep {p : ℕ} (hp : p.Prime) (m : ℕ)
    (c : CuspTranslationOrbit ((Gamma0 (p ^ m)).map (mapGL ℝ))) :
    ∃ i ≤ m, ∃ M : SL(2, ℤ), M 1 0 = (p ^ i : ℤ) ∧ c = gamma0CuspOfSL2Z (p ^ m) M := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  obtain ⟨M₀, rfl⟩ := gamma0CuspOfSL2Z_surjective (p ^ m) c
  obtain ⟨i, hi, hg⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right (M₀ 1 0).natAbs (p ^ m))
  refine ⟨i, hi, ?_⟩
  have hpi_dvd : ((p ^ i : ℕ) : ℤ) ∣ M₀ 1 0 := by
    rw [Int.natCast_dvd, ← hg]; exact Nat.gcd_dvd_left _ _
  set u : ℤ := M₀ 1 0 / ((p ^ i : ℕ) : ℤ)
  have hM₀_eq : M₀ 1 0 = u * ((p ^ i : ℕ) : ℤ) := (Int.ediv_mul_cancel hpi_dvd).symm
  by_cases him : i = m
  · subst him
    refine ⟨sl2zUnitCusp (p ^ i : ℤ), sl2zUnitCusp_10 _, ?_⟩
    rw [gamma0CuspOfSL2Z_eq_iff, TauCeti.cuspOrbitOfSL2Z_Gamma0_eq_iff]
    refine ⟨0, ⟨u - M₀ 1 1, ?_⟩⟩
    simp only [sl2zUnitCusp_10, sl2zUnitCusp_11, zero_mul, add_zero, hM₀_eq, Nat.cast_pow]; ring
  · have hu_abs : u.natAbs * p ^ i = (M₀ 1 0).natAbs := by
      simpa [Int.natAbs_mul] using (congrArg Int.natAbs hM₀_eq).symm
    obtain ⟨x, y, hxy⟩ : IsCoprime u ((p ^ (m - i) : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast]
      apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos i)
      rw [one_mul, ← Nat.gcd_mul_right, hu_abs, ← pow_add, Nat.sub_add_cancel hi, hg]
    set d' : ℤ := x * M₀ 1 1
    obtain ⟨s, t, hst⟩ : IsCoprime (p ^ i : ℤ) d' := by
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · rw [pow_zero]; exact isCoprime_one_left
      · have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hnx : ¬ (p : ℤ) ∣ x := fun hx ↦ hpZ.not_isUnit <| isUnit_of_dvd_one <| by
          rw [← hxy]
          exact dvd_add (dvd_mul_of_dvd_left hx u)
            (dvd_mul_of_dvd_right (by exact_mod_cast dvd_pow_self p (by omega)) y)
        have hnd : ¬ (p : ℤ) ∣ M₀ 1 1 := fun hd ↦ hpZ.not_isUnit <| isUnit_of_dvd_one <| by
          have hdet : M₀ 0 0 * M₀ 1 1 - M₀ 0 1 * M₀ 1 0 = 1 := by
            have h := M₀.prop; rw [Matrix.det_fin_two] at h; exact h
          rw [← hdet]
          exact dvd_sub (dvd_mul_of_dvd_right hd _)
            (dvd_mul_of_dvd_right
              (dvd_trans (by exact_mod_cast dvd_pow_self p hipos.ne') hpi_dvd) _)
        exact (hpZ.irreducible.coprime_iff_not_dvd.mpr fun h ↦
          (hpZ.dvd_or_dvd h).elim hnx hnd).pow_left
    let M : SL(2, ℤ) := ⟨!![t, -s; (p ^ i : ℤ), d'], by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith⟩
    refine ⟨M, rfl, ?_⟩
    rw [gamma0CuspOfSL2Z_eq_iff, TauCeti.cuspOrbitOfSL2Z_Gamma0_eq_iff]
    refine ⟨0, ⟨-(y * M₀ 1 1), ?_⟩⟩
    have hpow : ((p ^ m : ℕ) : ℤ) = ((p ^ i : ℕ) : ℤ) * ((p ^ (m - i) : ℕ) : ℤ) := by
      exact_mod_cast (show p ^ m = p ^ i * p ^ (m - i) by rw [← pow_add, Nat.add_sub_cancel' hi])
    have hM10 : M 1 0 = ((p ^ i : ℕ) : ℤ) := by simp [M]
    rw [hM10, show M 1 1 = d' from rfl, hM₀_eq, hpow]
    linear_combination ((p ^ i : ℕ) : ℤ) * M₀ 1 1 * hxy

/-- Every cusp translation orbit of `Γ₀(4)` equals one of the three orbits represented by
`[[1, 0], [1, 1]]`, `[[1, 0], [2, 1]]`, and `[[1, 0], [4, 1]]`. -/
theorem cuspTranslationOrbit_Gamma0_four_cases
    (c : CuspTranslationOrbit ((Gamma0 4).map (mapGL ℝ))) :
    c = gamma0CuspOfSL2Z 4 (sl2zUnitCusp 1) ∨
      c = gamma0CuspOfSL2Z 4 (sl2zUnitCusp 2) ∨
      c = gamma0CuspOfSL2Z 4 (sl2zUnitCusp 4) := by
  obtain ⟨i, hi, M, hM, hc⟩ := exists_SL2Z_prime_pow_rep Nat.prime_two 2 c
  change c = gamma0CuspOfSL2Z 4 M at hc
  rw [hc]
  have h1 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h1 with rfl | rfl | rfl
  · left; rw [gamma0CuspOfSL2Z_eq_iff, TauCeti.cuspOrbitOfSL2Z_Gamma0_eq_iff]
    exact ⟨M 1 1 - 1, ⟨0, by simp [hM]⟩⟩
  · right; left; rw [gamma0CuspOfSL2Z_eq_iff, TauCeti.cuspOrbitOfSL2Z_Gamma0_eq_iff]
    have hdet : M 0 0 * M 1 1 - M 0 1 * 2 = 1 := by
      have h := M.prop; rw [Matrix.det_fin_two, hM, pow_one] at h; exact h
    have hndvd : ¬ (2 : ℤ) ∣ M 1 1 := fun ⟨k, hk⟩ ↦ by
      have : 2 * (M 0 0 * k - M 0 1) = 1 := by linear_combination hdet - M 0 0 * hk
      omega
    refine ⟨0, ⟨(1 - M 1 1) / 2, ?_⟩⟩
    simp only [hM, pow_one, sl2zUnitCusp_10, sl2zUnitCusp_11, zero_mul, add_zero, Nat.cast_ofNat]
    omega
  · right; right; rw [gamma0CuspOfSL2Z_eq_iff, TauCeti.cuspOrbitOfSL2Z_Gamma0_eq_iff]
    exact ⟨0, ⟨1 - M 1 1, by simp only [hM, sl2zUnitCusp_10, sl2zUnitCusp_11]; norm_num; ring⟩⟩

/-- The three standard cusp translation orbits of `Γ₀(4)` are pairwise distinct. -/
theorem cuspTranslationOrbit_Gamma0_four_pairwise_ne :
    gamma0CuspOfSL2Z 4 (sl2zUnitCusp 1) ≠ gamma0CuspOfSL2Z 4 (sl2zUnitCusp 2) ∧
      gamma0CuspOfSL2Z 4 (sl2zUnitCusp 1) ≠ gamma0CuspOfSL2Z 4 (sl2zUnitCusp 4) ∧
      gamma0CuspOfSL2Z 4 (sl2zUnitCusp 2) ≠ gamma0CuspOfSL2Z 4 (sl2zUnitCusp 4) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    rw [gamma0CuspOfSL2Z_eq_iff, TauCeti.cuspOrbitOfSL2Z_Gamma0_eq_iff] at h <;>
    obtain ⟨j, k, hk⟩ := h <;> simp only [sl2zUnitCusp_10, sl2zUnitCusp_11] at hk <;> omega

/-! ### Lemma 3.1 and level-`4` boundary cases -/

private lemma prime_pow_coeff_one_eq_zero {p : ℕ} (hp : p.Prime) (m : ℕ)
    {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    (f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k) (r : ℕ → ℚ)
    (hr2 : k = 2 → ∑ t ∈ (p ^ m).divisors, r t / (t : ℚ) = 0)
    (hf : ∀ z : ℍ, f z = ∑ t ∈ (p ^ m).divisors.attach,
      (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z))
    {i : ℕ} {M : SL(2, ℤ)} (hM : M 1 0 = (p ^ i : ℤ))
    (hord : 1 < orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z (p ^ m) M)) :
    ∑ j ∈ Finset.range (m + 1),
      (if cuspExpMult (p ^ j) (p ^ i : ℤ) (p ^ m) = 1 then
        (cuspEisensteinCoeff k (p ^ i : ℤ) (p ^ j) 1 : ℂ) * (r (p ^ j) : ℂ) *
          cuspRootOfUnity M (p ^ j)
      else 0) = 0 := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have hc1 := qExpansion_coeff_eq_zero_of_lt_orderAtCuspTranslationOrbit f M (n := 1) (by omega)
  rw [eisensteinSpace_cusp_qExpansion_coeff hk hk2 f r hr2 hf M 1,
    Finset.sum_attach (p ^ m).divisors (fun t ↦
      if cuspExpMult t (M 1 0) (p ^ m) ∣ 1 then
        (cuspEisensteinCoeff k (M 1 0) t (1 / cuspExpMult t (M 1 0) (p ^ m)) : ℂ) *
          (r t : ℂ) * cuspRootOfUnity M t ^ (1 / cuspExpMult t (M 1 0) (p ^ m))
      else 0), Nat.divisors_prime_pow hp, Finset.sum_map] at hc1
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hc1
  simp only [Function.Embedding.coeFn_mk, hM, Nat.dvd_one]
  split_ifs with h1 <;> simp [h1]

private lemma coeff_eq_zero_of_single_term {k t : ℕ} (hk : Even k) (hk2 : 2 ≤ k) (ht : 0 < t)
    (c : ℤ) (M : SL(2, ℤ)) {q : ℚ}
    (h : (cuspEisensteinCoeff k c t 1 : ℂ) * (q : ℂ) * cuspRootOfUnity M t = 0) : q = 0 := by
  have h1 := (mul_eq_zero.mp h).resolve_right (cuspRootOfUnity_ne_zero M t)
  exact_mod_cast (mul_eq_zero.mp h1).resolve_left
    (by exact_mod_cast cuspEisensteinCoeff_ne_zero hk hk2 c ht 1)

private lemma coeff_top_eq_zero_of_two_mul_lt {p : ℕ} (hp : p.Prime) (m : ℕ)
    {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    (f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k) (r : ℕ → ℚ)
    (hr2 : k = 2 → ∑ t ∈ (p ^ m).divisors, r t / (t : ℚ) = 0)
    (hf : ∀ z : ℍ, f z = ∑ t ∈ (p ^ m).divisors.attach,
      (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z))
    {i : ℕ} (hi : 2 * i < m) {M : SL(2, ℤ)} (hM : M 1 0 = (p ^ i : ℤ))
    (hord : 1 < orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z (p ^ m) M)) :
    r (p ^ m) = 0 := by
  have hc1 := prime_pow_coeff_one_eq_zero hp m hk hk2 f r hr2 hf hM hord
  rw [Finset.sum_eq_single m] at hc1
  · have hexp : cuspExpMult (p ^ m) (p ^ i : ℤ) (p ^ m) = 1 := by
      rw [cuspExpMult_prime_pow hp le_rfl]
      simp [show ¬ m ≤ 2 * i by omega, show ¬ m ≤ i by omega]
    rw [ite_eq_left hexp] at hc1
    exact coeff_eq_zero_of_single_term hk hk2 (pow_pos hp.pos m) _ M hc1
  · intro j hj hjm
    have hjm' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine ite_eq_right ?_
    rw [cuspExpMult_prime_pow hp hjm', ite_eq_right (by omega)]
    split_ifs <;> exact (one_lt_pow₀ hp.one_lt (by omega)).ne'
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h

private lemma coeff_one_eq_zero_of_lt_two_mul {p : ℕ} (hp : p.Prime) (m : ℕ)
    {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    (f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k) (r : ℕ → ℚ)
    (hr2 : k = 2 → ∑ t ∈ (p ^ m).divisors, r t / (t : ℚ) = 0)
    (hf : ∀ z : ℍ, f z = ∑ t ∈ (p ^ m).divisors.attach,
      (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z))
    {i : ℕ} (hmi : m < 2 * i) {M : SL(2, ℤ)} (hM : M 1 0 = (p ^ i : ℤ))
    (hord : 1 < orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z (p ^ m) M)) :
    r 1 = 0 := by
  have hc1 := prime_pow_coeff_one_eq_zero hp m hk hk2 f r hr2 hf hM hord
  rw [Finset.sum_eq_single 0] at hc1
  · have hexp : cuspExpMult (p ^ 0) (p ^ i : ℤ) (p ^ m) = 1 := by
      rw [cuspExpMult_prime_pow hp (Nat.zero_le m)]; simp [show m ≤ 2 * i by omega]
    rw [ite_eq_left hexp, pow_zero] at hc1
    exact coeff_eq_zero_of_single_term hk hk2 Nat.one_pos _ M hc1
  · intro j hj hj0
    have hjm' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine ite_eq_right ?_
    rw [cuspExpMult_prime_pow hp hjm', ite_eq_left (by omega)]
    split_ifs <;> exact (one_lt_pow₀ hp.one_lt (by omega)).ne'
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h

private lemma cuspRootOfUnity_im_ne_zero_of_two_mul_eq {p : ℕ} (hp : p.Prime) {i m : ℕ}
    (hi : 1 ≤ i) (h2i : 2 * i = m) (hpm4 : p ^ m ≠ 4)
    {M : SL(2, ℤ)} (hM : M 1 0 = (p ^ i : ℤ)) :
    (cuspRootOfUnity M (p ^ m)).im ≠ 0 := by
  have hij : i < m := by omega
  rw [cuspRootOfUnity_prime_pow_of_lt hp hij hM, show m - i = i by omega]
  set n : ℤ := M 1 1 * cuspBezoutF M (p ^ m)
  set θ : ℝ := -2 * Real.pi * (n : ℝ) / ((p ^ i : ℕ) : ℝ)
  have hexp : -2 * (Real.pi : ℂ) * Complex.I * (M 1 1 : ℂ) * (cuspBezoutF M (p ^ m) : ℂ) /
      (p : ℂ) ^ i = (θ : ℂ) * Complex.I := by simp only [θ, n]; push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_im]
  intro hsin
  obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.mp hsin
  have hq : ((p ^ i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos i).ne'
  have hR : (z : ℝ) * ((p ^ i : ℕ) : ℝ) = -2 * (n : ℝ) :=
    mul_right_cancel₀ Real.pi_ne_zero <| by
      have h1 := congrArg (· * ((p ^ i : ℕ) : ℝ)) hz
      simp only [θ, div_mul_cancel₀ _ hq] at h1; linarith
  have hZ : z * ((p ^ i : ℕ) : ℤ) = -2 * n := by exact_mod_cast hR
  have hdvd2n : ((p ^ i : ℕ) : ℤ) ∣ 2 * n := ⟨-z, by linarith⟩
  have hpdvd : (p : ℤ) ∣ n := by
    by_cases hp2 : p = 2
    · subst hp2
      have hi2 : 2 ≤ i := by
        by_contra hlt; obtain rfl : i = 1 := by omega
        subst h2i; exact hpm4 rfl
      have h4 : (4 : ℤ) ∣ ((2 ^ i : ℕ) : ℤ) := by
        exact_mod_cast (show 2 ^ 2 ∣ 2 ^ i from Nat.pow_dvd_pow 2 hi2)
      obtain ⟨q, hq⟩ := dvd_trans h4 hdvd2n
      exact ⟨q, by push_cast; linarith⟩
    · have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hpi : (p : ℤ) ∣ ((p ^ i : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by omega)
      rcases hpZ.dvd_or_dvd (dvd_trans hpi hdvd2n) with h2 | hn
      · have hle : p ≤ 2 :=
          Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp (by simpa using h2))
        have hge : 2 ≤ p := hp.two_le; omega
      · exact hn
  exact not_dvd_mul_cuspBezoutF_prime hp (by omega) hij hM hpdvd

/-- **Lemma 3.1**: For prime `p`, `m : ℕ` with `p^m ≠ 4`, even `k ≥ 2`, and
`f ∈ ℰ_k(p^m)` represented by `r`, if `v_{a/p^i}(f) > 1` at a cusp with `M 1 0 = p^i`,
then `r 1 = 0` or `r (p ^ m) = 0`. -/
theorem lemma_3_1 {p : ℕ} (hp : p.Prime) (m : ℕ) (hpm4 : p ^ m ≠ 4)
    {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    (f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k) (r : ℕ → ℚ)
    (hr2 : k = 2 → ∑ t ∈ (p ^ m).divisors, r t / (t : ℚ) = 0)
    (hf : ∀ z : ℍ, f z = ∑ t ∈ (p ^ m).divisors.attach,
      (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z))
    {i : ℕ} {M : SL(2, ℤ)} (hM : M 1 0 = (p ^ i : ℤ))
    (hord : 1 < orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z (p ^ m) M)) :
    r 1 = 0 ∨ r (p ^ m) = 0 := by
  rcases lt_trichotomy (2 * i) m with hlt | heq | hgt
  · exact Or.inr (coeff_top_eq_zero_of_two_mul_lt hp m hk hk2 f r hr2 hf hlt hM hord)
  · rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · obtain rfl : i = 0 := by omega
      have hc1 := prime_pow_coeff_one_eq_zero hp 0 hk hk2 f r hr2 hf hM hord
      simp only [Nat.zero_add, Finset.sum_range_one, pow_zero] at hc1
      rw [ite_eq_left (by rw [cuspExpMult_def]; decide)] at hc1
      exact Or.inl (coeff_eq_zero_of_single_term hk hk2 Nat.one_pos _ M hc1)
    · have hc1 := prime_pow_coeff_one_eq_zero hp m hk hk2 f r hr2 hf hM hord
      have hsub : ({0, m} : Finset ℕ) ⊆ Finset.range (m + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub] at hc1
      · rw [Finset.sum_pair (show (0 : ℕ) ≠ m by omega)] at hc1
        have hexp0 : cuspExpMult (p ^ 0) (p ^ i : ℤ) (p ^ m) = 1 := by
          rw [cuspExpMult_prime_pow hp (Nat.zero_le m)]; simp [heq]
        have hexpm : cuspExpMult (p ^ m) (p ^ i : ℤ) (p ^ m) = 1 := by
          rw [cuspExpMult_prime_pow hp le_rfl]; simp [show ¬ m ≤ i by omega, heq]
        rw [ite_eq_left hexp0, ite_eq_left hexpm, pow_zero,
          cuspRootOfUnity_eq_one_of_dvd (t := 1) (by simp), mul_one] at hc1
        have hcast :
            (((cuspEisensteinCoeff k (p ^ i : ℤ) 1 1 * r 1 : ℚ) : ℝ) : ℂ) +
              (((cuspEisensteinCoeff k (p ^ i : ℤ) (p ^ m) 1 * r (p ^ m) : ℚ) : ℝ) : ℂ) *
                cuspRootOfUnity M (p ^ m) = 0 := by push_cast; exact hc1
        have him := congrArg Complex.im hcast
        simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
          Complex.ofReal_re, zero_mul, add_zero, Complex.zero_im] at him
        have hq0 : (cuspEisensteinCoeff k (p ^ i : ℤ) (p ^ m) 1 * r (p ^ m) : ℚ) = 0 := by
          exact_mod_cast (mul_eq_zero.mp him).resolve_right
            (cuspRootOfUnity_im_ne_zero_of_two_mul_eq hp (by omega) heq hpm4 hM)
        exact Or.inr ((mul_eq_zero.mp hq0).resolve_left
          (cuspEisensteinCoeff_ne_zero hk hk2 (p ^ i : ℤ) (pow_pos hp.pos m) 1))
      · intro j hj hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine ite_eq_right ?_
        rw [cuspExpMult_prime_pow hp hjm, ite_eq_left (by omega)]
        split_ifs <;> exact (one_lt_pow₀ hp.one_lt (by omega)).ne'
  · exact Or.inl (coeff_one_eq_zero_of_lt_two_mul hp m hk hk2 f r hr2 hf hgt hM hord)

/-- Level-`4` boundary case of Lemma 3.1 at `i = 0` (`1/1`): `ord > 1` forces `r 4 = 0`. -/
theorem orderAtCusp_four_gt_one_of_i_zero {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    (f : ModularForm ((Gamma0 4).map (mapGL ℝ)) k) (r : ℕ → ℚ)
    (hr2 : k = 2 → ∑ t ∈ (4 : ℕ).divisors, r t / (t : ℚ) = 0)
    (hf : ∀ z : ℍ, f z = ∑ t ∈ (4 : ℕ).divisors.attach,
      (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z))
    {M : SL(2, ℤ)} (hM : M 1 0 = 1)
    (hord : 1 < orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 4 M)) :
    r 4 = 0 :=
  coeff_top_eq_zero_of_two_mul_lt Nat.prime_two 2 hk hk2 f r hr2 hf (i := 0) (by omega)
    (by simpa using hM) hord

/-- Level-`4` boundary case of Lemma 3.1 at `i = 2` (`1/4`): `ord > 1` forces `r 1 = 0`. -/
theorem orderAtCusp_four_gt_one_of_i_two {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    (f : ModularForm ((Gamma0 4).map (mapGL ℝ)) k) (r : ℕ → ℚ)
    (hr2 : k = 2 → ∑ t ∈ (4 : ℕ).divisors, r t / (t : ℚ) = 0)
    (hf : ∀ z : ℍ, f z = ∑ t ∈ (4 : ℕ).divisors.attach,
      (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z))
    {M : SL(2, ℤ)} (hM : M 1 0 = 4)
    (hord : 1 < orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 4 M)) :
    r 1 = 0 :=
  coeff_one_eq_zero_of_lt_two_mul Nat.prime_two 2 hk hk2 f r hr2 hf (i := 2) (by omega)
    (by simpa using hM) hord

/-- Level-`4` boundary case at `i = 1` (`1/2`): `ord > 2` forces `r 1 = r 2 = r 4 = 0`. -/
theorem orderAtCusp_four_gt_two_of_i_one {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    (f : ModularForm ((Gamma0 4).map (mapGL ℝ)) k) (r : ℕ → ℚ)
    (hr2 : k = 2 → ∑ t ∈ (4 : ℕ).divisors, r t / (t : ℚ) = 0)
    (hf : ∀ z : ℍ, f z = ∑ t ∈ (4 : ℕ).divisors.attach,
      (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z))
    {M : SL(2, ℤ)} (hM : M 1 0 = 2)
    (hord : 2 < orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 4 M)) :
    r 1 = 0 ∧ r 2 = 0 ∧ r 4 = 0 := by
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
  have hω2 : cuspRootOfUnity M 2 = 1 := cuspRootOfUnity_eq_one_of_dvd (t := 2) (by rw [hM]; simp)
  have hexp1 : cuspExpMult 1 2 4 = 1 := by rw [cuspExpMult_def]; decide
  have hexp2 : cuspExpMult 2 2 4 = 2 := by rw [cuspExpMult_def]; decide
  have hexp4 : cuspExpMult 4 2 4 = 1 := by rw [cuspExpMult_def]; decide
  have ha1 : ∀ n, cuspEisensteinCoeff k 2 1 n = eisensteinSeriesCoeff k n := fun n ↦ by
    simp [cuspEisensteinCoeff_def]
  have ha2 : ∀ n, cuspEisensteinCoeff k 2 2 n = eisensteinSeriesCoeff k n := fun n ↦ by
    simp [cuspEisensteinCoeff_def]
  have ha4 : ∀ n, cuspEisensteinCoeff k 2 4 n = (1 / 2 : ℚ) ^ k * eisensteinSeriesCoeff k n :=
    fun n ↦ by rw [cuspEisensteinCoeff_def]; norm_num [show Int.gcd 2 4 = 2 by decide]
  have he1 : eisensteinSeriesCoeff k 1 = 1 := by
    simp [eisensteinSeriesCoeff_of_ne_zero, ArithmeticFunction.sigma_apply]
  have he2 : eisensteinSeriesCoeff k 2 = 1 + (2 : ℚ) ^ (k - 1) := by
    rw [eisensteinSeriesCoeff_of_ne_zero (by norm_num), ArithmeticFunction.sigma_apply,
      show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by norm_num)]
    push_cast; ring
  have hcoeff : ∀ m : ℕ, m ≤ 2 →
      ∑ t ∈ ({1, 2, 4} : Finset ℕ),
        (if cuspExpMult t 2 4 ∣ m then
          (cuspEisensteinCoeff k 2 t (m / cuspExpMult t 2 4) : ℂ) * (r t : ℂ) *
            cuspRootOfUnity M t ^ (m / cuspExpMult t 2 4)
        else 0) = 0 := fun m hm ↦ by
    have hc := qExpansion_coeff_eq_zero_of_lt_orderAtCuspTranslationOrbit f M (n := m) (by omega)
    rw [eisensteinSpace_cusp_qExpansion_coeff hk hk2 f r hr2 hf M m,
      Finset.sum_attach (4 : ℕ).divisors (fun t ↦
        if cuspExpMult t (M 1 0) 4 ∣ m then
          (cuspEisensteinCoeff k (M 1 0) t (m / cuspExpMult t (M 1 0) 4) : ℂ) * (r t : ℂ) *
            cuspRootOfUnity M t ^ (m / cuspExpMult t (M 1 0) 4)
        else 0), show (4 : ℕ).divisors = {1, 2, 4} by decide, hM] at hc
    exact hc
  have h0C := hcoeff 0 (by omega)
  have h1C := hcoeff 1 (by omega)
  have h2C := hcoeff 2 (by omega)
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, hexp1, hexp2, hexp4, hω1,
    hω2, hω4, ha1, ha2, ha4, he1, he2, dvd_zero, dvd_refl, one_dvd, show ¬ (2 : ℕ) ∣ 1 by decide,
    ite_true, ite_false, Nat.div_one, Nat.zero_div, Nat.div_self (by norm_num : 0 < 2), pow_zero,
    pow_one, one_pow, mul_one, zero_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_add, even_two, Even.neg_pow] at h0C h1C h2C
  have heq0 : r 1 + r 2 + (1 / 2 : ℚ) ^ k * r 4 = 0 := by
    have hfact : (eisensteinSeriesCoeff k 0 : ℂ) *
        ((r 1 + r 2 + (1 / 2 : ℚ) ^ k * r 4 : ℚ) : ℂ) = 0 := by
      push_cast; linear_combination h0C
    exact_mod_cast (mul_eq_zero.mp hfact).resolve_left
      (by exact_mod_cast eisensteinSeriesCoeff_ne_zero hk hk2 0)
  have heq1 : r 1 - (1 / 2 : ℚ) ^ k * r 4 = 0 := by
    exact_mod_cast (show ((r 1 - (1 / 2 : ℚ) ^ k * r 4 : ℚ) : ℂ) = 0 by
      push_cast; linear_combination h1C)
  have heq2 : (1 + (2 : ℚ) ^ (k - 1)) * r 1 + r 2 +
      (1 + (2 : ℚ) ^ (k - 1)) * ((1 / 2 : ℚ) ^ k * r 4) = 0 := by
    exact_mod_cast (show (((1 + (2 : ℚ) ^ (k - 1)) * r 1 + r 2 +
        (1 + (2 : ℚ) ^ (k - 1)) * ((1 / 2 : ℚ) ^ k * r 4) : ℚ) : ℂ) = 0 by
      push_cast; linear_combination h2C)
  have hsum : r 1 + (1 / 2 : ℚ) ^ k * r 4 = 0 :=
    (mul_eq_zero.mp (show (2 : ℚ) ^ (k - 1) * (r 1 + (1 / 2 : ℚ) ^ k * r 4) = 0 by
      linear_combination heq2 - heq0)).resolve_left (pow_ne_zero _ (by norm_num))
  have hr4 : r 4 = 0 :=
    (mul_eq_zero.mp (show (1 / 2 : ℚ) ^ k * r 4 = 0 by linarith)).resolve_left
      (pow_ne_zero _ (by norm_num))
  exact ⟨by linarith, by linarith, hr4⟩

/-! ### Old-space membership and primitive characterizations -/

private lemma modularForm_sum_apply {N : ℕ} {k : ℤ} {ι : Type*} (s : Finset ι)
    (F : ι → ModularForm ((Gamma0 N).map (mapGL ℝ)) k) (z : ℍ) :
    (∑ i ∈ s, F i) z = ∑ i ∈ s, F i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_attach_divisors_eq {N : ℕ} (k : ℕ) (r : ℕ → ℚ) (z : ℍ) :
    ∑ t ∈ N.divisors.attach,
      (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z) =
    ∑ t ∈ N.divisors,
      if ht : 0 < t then (r t : ℂ) * eisensteinSeries k (scaleUHP t ht z) else 0 := by
  rw [← Finset.sum_attach N.divisors]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [Nat.pos_of_mem_divisors t.2]

private lemma exists_modularForm_of_eisensteinCoeff {N : ℕ} (hN : 0 < N)
    {k : ℕ} (hk2 : 2 ≤ k) (r : ℕ → ℚ)
    (hr2 : k = 2 → ∑ t ∈ N.divisors, r t / (t : ℚ) = 0) :
    ∃ g : ModularForm ((Gamma0 N).map (mapGL ℝ)) k,
      g ∈ eisensteinSpace k N ∧
      ∀ z : ℍ, g z = ∑ t ∈ N.divisors.attach,
        (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z) := by
  by_cases hk_eq : k = 2
  · subst hk_eq
    have hgt1 : ∀ t : {x // x ∈ N.divisors.erase 1}, 1 < t.1 := fun t ↦ by
      have hne := (Finset.mem_erase.mp t.2).1
      have hpos := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase t.2)
      omega
    let g : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2 :=
      ∑ t ∈ (N.divisors.erase 1).attach,
        ((-(r t.1) / (t.1 : ℚ) : ℚ) : ℂ) •
          eisensteinDiffMF N t.1 (hgt1 t) (Nat.mem_divisors.mp (Finset.mem_of_mem_erase t.2)).1
    have hgeval : ∀ z : ℍ, g z = ∑ t ∈ N.divisors.attach,
        (r t.1 : ℂ) * eisensteinSeries 2 (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z) := by
      intro z
      rw [modularForm_sum_apply, sum_attach_divisors_eq]
      let F : ℕ → ℂ := fun t ↦
        if ht : 0 < t then (r t : ℂ) * eisensteinSeries 2 (scaleUHP t ht z) else 0
      have hterm : ∀ t ∈ (N.divisors.erase 1).attach,
          (((-(r t.1) / (t.1 : ℚ) : ℚ) : ℂ) •
            eisensteinDiffMF N t.1 (hgt1 t)
              (Nat.mem_divisors.mp (Finset.mem_of_mem_erase t.2)).1) z =
            (-(r t.1 : ℂ) / (t.1 : ℂ)) * eisensteinSeries 2 z + F t.1 := fun t _ ↦ by
        have hpos : 0 < t.1 := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase t.2)
        have ht0 : (t.1 : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        simp only [F, dite_eq_left hpos, smul_apply, smul_eq_mul, eisensteinDiffMF_apply,
          Rat.cast_div, Rat.cast_neg, Rat.cast_natCast]
        field_simp [ht0]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        Finset.sum_attach (N.divisors.erase 1) (fun t ↦
          (-(r t : ℂ) / (t : ℂ)) * eisensteinSeries 2 z),
        Finset.sum_attach (N.divisors.erase 1) F, ← Finset.sum_mul]
      have h1mem : 1 ∈ N.divisors := Nat.one_mem_divisors.mpr hN.ne'
      have hr1 : (∑ t ∈ N.divisors.erase 1, -(r t : ℂ) / (t : ℂ)) = (r 1 : ℂ) := by
        have hsum0 : (∑ t ∈ N.divisors, (r t : ℂ) / (t : ℂ)) = 0 := by exact_mod_cast hr2 rfl
        rw [← Finset.add_sum_erase N.divisors (fun t ↦ (r t : ℂ) / (t : ℂ)) h1mem,
          Nat.cast_one, div_one] at hsum0
        simp only [neg_div, Finset.sum_neg_distrib]; linear_combination -hsum0
      rw [hr1, show (r 1 : ℂ) * eisensteinSeries 2 z = F 1 by simp [F],
        Finset.add_sum_erase N.divisors F h1mem]
    exact ⟨g, mem_eisensteinSpace_iff.mpr ⟨r, hr2, hgeval⟩, hgeval⟩
  · have hk3 : 3 ≤ k := by omega
    let g : ModularForm ((Gamma0 N).map (mapGL ℝ)) k :=
      ∑ t ∈ N.divisors.attach,
        (r t.1 : ℂ) • eisensteinScaleMF N k hk3 t.1 (Nat.pos_of_mem_divisors t.2)
          (Nat.mem_divisors.mp t.2).1
    have hgeval : ∀ z : ℍ, g z = ∑ t ∈ N.divisors.attach,
        (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z) := fun z ↦
      by rw [modularForm_sum_apply]; exact Finset.sum_congr rfl fun t _ ↦ by simp
    exact ⟨g, mem_eisensteinSpace_iff.mpr ⟨r, hr2, hgeval⟩, hgeval⟩

private lemma prime_pow_divisors_sum_eq {p m : ℕ} (hp : p.Prime) {α : Type*} [AddCommMonoid α]
    (F : ℕ → α) :
    ∑ t ∈ (p ^ m).divisors, F t = ∑ j ∈ Finset.range (m + 1), F (p ^ j) := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]; rfl

/-- If `f ∈ ℰ_k(p^m)` (`m ≥ 1`) has vanishing top coefficient `r (p ^ m) = 0`, then `f ∈ 𝒪_k(p^m)`
(it already belongs to `ℰ_k(p^(m-1))`). -/
theorem mem_oldSpace_of_coeff_top_eq_zero {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m)
    {k : ℕ} (hk2 : 2 ≤ k)
    {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k} {r : ℕ → ℚ}
    (hr2 : k = 2 → ∑ t ∈ (p ^ m).divisors, r t / (t : ℚ) = 0)
    (hf : ∀ z : ℍ, f z = ∑ t ∈ (p ^ m).divisors.attach,
      (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z))
    (htop : r (p ^ m) = 0) :
    f ∈ oldSpace k (p ^ m) := by
  have hdiv : p ^ m / p = p ^ (m - 1) := by simpa only [pow_one] using Nat.pow_div hm hp.pos
  have hr2' : k = 2 → ∑ t ∈ (p ^ m / p).divisors, r t / (t : ℚ) = 0 := fun hk_eq ↦ by
    have h0 := hr2 hk_eq
    rw [prime_pow_divisors_sum_eq hp, Finset.sum_range_succ, htop, zero_div, add_zero] at h0
    rwa [hdiv, prime_pow_divisors_sum_eq hp, show m - 1 + 1 = m by omega]
  obtain ⟨g, hg_mem, hg_eval⟩ :=
    exists_modularForm_of_eisensteinCoeff (by rw [hdiv]; exact pow_pos hp.pos _) hk2 r hr2'
  rw [mem_oldSpace_iff]
  refine ⟨p, hp.one_lt, dvd_pow_self p (by omega), g, hg_mem, Or.inl fun z ↦ ?_⟩
  rw [hf z, hg_eval z, sum_attach_divisors_eq, sum_attach_divisors_eq, hdiv,
    prime_pow_divisors_sum_eq hp, prime_pow_divisors_sum_eq hp,
    show m - 1 + 1 = m by omega, Finset.sum_range_succ]
  simp [htop]

/-- If `f ∈ ℰ_k(p^m)` (`m ≥ 1`) has vanishing `t = 1` coefficient `r 1 = 0`, then `f ∈ 𝒪_k(p^m)`
(there exists `g ∈ ℰ_k(p^(m-1))` with `f(z) = g(p z)`). -/
theorem mem_oldSpace_of_coeff_one_eq_zero {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m)
    {k : ℕ} (hk2 : 2 ≤ k)
    {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k} {r : ℕ → ℚ}
    (hr2 : k = 2 → ∑ t ∈ (p ^ m).divisors, r t / (t : ℚ) = 0)
    (hf : ∀ z : ℍ, f z = ∑ t ∈ (p ^ m).divisors.attach,
      (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z))
    (hone : r 1 = 0) :
    f ∈ oldSpace k (p ^ m) := by
  have hdiv : p ^ m / p = p ^ (m - 1) := by simpa only [pow_one] using Nat.pow_div hm hp.pos
  let r' : ℕ → ℚ := fun t ↦ r (p * t)
  have hr2' : k = 2 → ∑ t ∈ (p ^ m / p).divisors, r' t / (t : ℚ) = 0 := fun hk_eq ↦ by
    have h0 := hr2 hk_eq
    rw [prime_pow_divisors_sum_eq hp, Finset.sum_range_succ', pow_zero, hone, zero_div,
      add_zero] at h0
    rw [hdiv, prime_pow_divisors_sum_eq hp, show m - 1 + 1 = m by omega]
    have hmul : ∑ j ∈ Finset.range m, r' (p ^ j) / ((p ^ j : ℕ) : ℚ) =
        (p : ℚ) * ∑ j ∈ Finset.range m, r (p ^ (j + 1)) / ((p ^ (j + 1) : ℕ) : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      simp only [r', show p * p ^ j = p ^ (j + 1) by rw [pow_succ']]
      push_cast; field_simp [hp0]; rw [pow_succ]; ring
    rw [hmul, h0, mul_zero]
  obtain ⟨g, hg_mem, hg_eval⟩ :=
    exists_modularForm_of_eisensteinCoeff (by rw [hdiv]; exact pow_pos hp.pos _) hk2 r' hr2'
  rw [mem_oldSpace_iff]
  refine ⟨p, hp.one_lt, dvd_pow_self p (by omega), g, hg_mem, Or.inr fun z ↦ ?_⟩
  rw [hf z, hg_eval (scaleUHP p hp.pos z), sum_attach_divisors_eq, sum_attach_divisors_eq, hdiv,
    prime_pow_divisors_sum_eq hp, prime_pow_divisors_sum_eq hp,
    show m - 1 + 1 = m by omega, Finset.sum_range_succ', pow_zero,
    show (if ht : 0 < 1 then (r 1 : ℂ) * eisensteinSeries k (scaleUHP 1 ht z) else 0) = 0 by
      simp [hone], add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : 0 < p ^ j := pow_pos hp.pos j
  have h2 : 0 < p ^ (j + 1) := pow_pos hp.pos (j + 1)
  simp only [dite_eq_left h1, dite_eq_left h2, r', show p * p ^ j = p ^ (j + 1) by rw [pow_succ']]
  congr 2
  rw [← scaleUHP_mul (p ^ j) p h1 hp.pos z]
  exact UpperHalfPlane.ext (by simp [pow_succ])

/-- For `m ≥ 1`, the zero form belongs to `𝒪_k(p^m)`. -/
theorem zero_mem_oldSpace_prime_pow {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (0 : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k) ∈ oldSpace k (p ^ m) :=
  mem_oldSpace_iff.mpr
    ⟨p, hp.one_lt, dvd_pow_self p (by omega), 0, zero_mem_eisensteinSpace k (p ^ m / p),
      Or.inl fun _ ↦ rfl⟩

/-- Every primitive form in `𝒫_k(p^m)` with `m ≥ 1` is nonzero. -/
theorem ne_zero_of_mem_primitiveSpace_prime_pow {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m)
    {k : ℕ} {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k}
    (hf : f ∈ primitiveSpace k (p ^ m)) :
    f ≠ 0 := by
  intro h0; subst h0
  exact (mem_primitiveSpace_iff.mp hf).2 (zero_mem_oldSpace_prime_pow hp hm k)

/-- **Remark 1.2(1)**: If `p^m ≠ 4`, `k ≥ 2` is even, and `f ∈ 𝒫_k(p^m)` is nonzero, then
`v_c(f) ≤ 1` at every cusp `c` of `Γ₀(p^m)`. -/
theorem orderAtCuspTranslationOrbit_le_one_of_mem_primitiveSpace {p : ℕ} (hp : p.Prime) (m : ℕ)
    (hpm4 : p ^ m ≠ 4) {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k}
    (hf : f ∈ primitiveSpace k (p ^ m)) (hf0 : f ≠ 0)
    (c : CuspTranslationOrbit ((Gamma0 (p ^ m)).map (mapGL ℝ))) :
    orderAtCuspTranslationOrbit f c ≤ 1 := by
  obtain ⟨hf_eis, hf_not_old⟩ := mem_primitiveSpace_iff.mp hf
  obtain ⟨r, hr2, hfeq⟩ := mem_eisensteinSpace_iff.mp hf_eis
  obtain ⟨i, _, M, hM, rfl⟩ := exists_SL2Z_prime_pow_rep hp m c
  by_contra hgt
  push Not at hgt
  have h01 := lemma_3_1 hp m hpm4 hk hk2 f r hr2 hfeq hM hgt
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hr1 : r 1 = 0 := by simpa only [pow_zero, or_self] using h01
    apply hf0; ext z
    rw [hfeq z, sum_attach_divisors_eq, FunLike.coe_zero, Pi.zero_apply]
    simp [Nat.divisors_one, hr1]
  · rcases h01 with hr1 | hrm
    · exact hf_not_old (mem_oldSpace_of_coeff_one_eq_zero hp hmpos hk2 hr2 hfeq hr1)
    · exact hf_not_old (mem_oldSpace_of_coeff_top_eq_zero hp hmpos hk2 hr2 hfeq hrm)

/-- Per-cusp vanishing bounds at level `4`: for `f ∈ 𝒫_k(4)` (`k ≥ 2` even),
`v_{1/1}(f) ≤ 1`, `v_{1/4}(f) ≤ 1`, and `v_{1/2}(f) ≤ 2`. -/
theorem orderAtCuspTranslationOrbit_four_bounds {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    {f : ModularForm ((Gamma0 4).map (mapGL ℝ)) k} (hf : f ∈ primitiveSpace k 4) :
    orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 4 (sl2zUnitCusp 1)) ≤ 1 ∧
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 4 (sl2zUnitCusp 4)) ≤ 1 ∧
      orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 4 (sl2zUnitCusp 2)) ≤ 2 := by
  obtain ⟨hf_eis, hf_not_old⟩ := mem_primitiveSpace_iff.mp hf
  obtain ⟨r, hr2, hfeq⟩ := mem_eisensteinSpace_iff.mp hf_eis
  refine ⟨?_, ?_, ?_⟩ <;> by_contra hgt <;> push Not at hgt
  · exact hf_not_old (mem_oldSpace_of_coeff_top_eq_zero Nat.prime_two (m := 2) (by omega) hk2 hr2
      hfeq (orderAtCusp_four_gt_one_of_i_zero hk hk2 f r hr2 hfeq (sl2zUnitCusp_10 1) hgt))
  · exact hf_not_old (mem_oldSpace_of_coeff_one_eq_zero Nat.prime_two (m := 2) (by omega) hk2 hr2
      hfeq (orderAtCusp_four_gt_one_of_i_two hk hk2 f r hr2 hfeq (sl2zUnitCusp_10 4) hgt))
  · exact hf_not_old (mem_oldSpace_of_coeff_one_eq_zero Nat.prime_two (m := 2) (by omega) hk2 hr2
      hfeq (orderAtCusp_four_gt_two_of_i_one hk hk2 f r hr2 hfeq (sl2zUnitCusp_10 2) hgt).1)

/-! ### Theorem 1.1 and `m = 0` erratum witnesses -/

/-- **Theorem 1.1**: Upper bound on the total cusp vanishing order of a
nonzero primitive Eisenstein series `f ∈ 𝒫_k(p^m)` (`p` prime, `m ≥ 0`, `k ≥ 2` even).
The hypothesis `f ≠ 0` is automatic for `m ≥ 1` (`theorem_1_1_pos`) and necessary at `m = 0`
since `0 ∈ 𝒫_k(1)` (`zero_mem_primitiveSpace_one`). -/
theorem theorem_1_1 {p : ℕ} (hp : p.Prime) (m : ℕ) [NeZero (p ^ m)]
    {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k}
    (hf : f ∈ primitiveSpace k (p ^ m)) (hf0 : f ≠ 0) :
    ∑ c : CuspTranslationOrbit ((Gamma0 (p ^ m)).map (mapGL ℝ)),
      orderAtCuspTranslationOrbit f c <
        if p ^ m = 1 then 1
        else if p ^ m = 4 then 4
        else (p ^ ((m - 1) / 2) * (p ^ (m - 1 - 2 * ((m - 1) / 2)) + 1) : ℤ) := by
  have hf_eis : f ∈ eisensteinSpace k (p ^ m) := (mem_primitiveSpace_iff.mp hf).1
  by_cases h1 : p ^ m = 1
  · rw [ite_eq_left h1]
    obtain rfl : m = 0 := by by_contra hm; exact (one_lt_pow₀ hp.one_lt hm).ne' h1
    obtain ⟨c₀, hc₀⟩ :=
      exists_cusp_order_eq_zero_of_mem_eisensteinSpace_prime_pow hp 0 hk hk2 hf_eis hf0
    have hcard : Fintype.card (CuspTranslationOrbit ((Gamma0 (p ^ 0)).map (mapGL ℝ))) = 1 := by
      simpa only [pow_zero] using card_cuspTranslationOrbit_Gamma0_one
    have : Subsingleton (CuspTranslationOrbit ((Gamma0 (p ^ 0)).map (mapGL ℝ))) :=
      Fintype.card_le_one_iff_subsingleton.mp hcard.le
    rw [Finset.sum_eq_single c₀ (fun c _ hc ↦ absurd (Subsingleton.elim c c₀) hc)
      (fun h ↦ absurd (Finset.mem_univ c₀) h), hc₀]
    omega
  · rw [ite_eq_right h1]
    have hm : 1 ≤ m := by
      by_contra hlt; obtain rfl : m = 0 := by omega
      exact h1 rfl
    by_cases h4 : p ^ m = 4
    · rw [ite_eq_left h4]
      have hdvd : p ∣ 2 ^ 2 := by
        rw [show 2 ^ 2 = 4 by norm_num, ← h4]; exact dvd_pow_self p (by omega)
      obtain rfl : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)
      obtain rfl : m = 2 := Nat.pow_right_injective (by norm_num) (show 2 ^ m = 2 ^ 2 from h4)
      classical
      have ⟨hne01, hne02, hne12⟩ := cuspTranslationOrbit_Gamma0_four_pairwise_ne
      have huniv :
          (Finset.univ : Finset (CuspTranslationOrbit ((Gamma0 4).map (mapGL ℝ)))) =
          {gamma0CuspOfSL2Z 4 (sl2zUnitCusp 1), gamma0CuspOfSL2Z 4 (sl2zUnitCusp 2),
            gamma0CuspOfSL2Z 4 (sl2zUnitCusp 4)} := by
        ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact cuspTranslationOrbit_Gamma0_four_cases c
      have hsum :
          ∑ c : CuspTranslationOrbit ((Gamma0 4).map (mapGL ℝ)),
            orderAtCuspTranslationOrbit f c =
          orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 4 (sl2zUnitCusp 1)) +
            orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 4 (sl2zUnitCusp 2)) +
            orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z 4 (sl2zUnitCusp 4)) := by
        rw [huniv, Finset.sum_insert (by simp [hne01, hne02]),
          Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]; ring
      have ⟨hb0, hb2, hb1⟩ := orderAtCuspTranslationOrbit_four_bounds hk hk2 hf
      obtain ⟨c, hc0⟩ :=
        exists_cusp_order_eq_zero_of_mem_eisensteinSpace_prime_pow
          Nat.prime_two 2 hk hk2 hf_eis hf0
      change ∑ c : CuspTranslationOrbit ((Gamma0 4).map (mapGL ℝ)),
        orderAtCuspTranslationOrbit f c < 4
      rw [hsum]
      change orderAtCuspTranslationOrbit f
        (c : CuspTranslationOrbit ((Gamma0 4).map (mapGL ℝ))) = 0 at hc0
      rcases cuspTranslationOrbit_Gamma0_four_cases c with rfl | rfl | rfl <;> omega
    · rw [ite_eq_right h4]
      obtain ⟨c₀, hc₀⟩ :=
        exists_cusp_order_eq_zero_of_mem_eisensteinSpace_prime_pow hp m hk hk2 hf_eis hf0
      have hlt :
          ∑ c : CuspTranslationOrbit ((Gamma0 (p ^ m)).map (mapGL ℝ)),
            orderAtCuspTranslationOrbit f c <
          ∑ _c : CuspTranslationOrbit ((Gamma0 (p ^ m)).map (mapGL ℝ)), (1 : ℤ) :=
        Finset.sum_lt_sum
          (fun c _ ↦
            orderAtCuspTranslationOrbit_le_one_of_mem_primitiveSpace hp m h4 hk hk2 hf hf0 c)
          ⟨c₀, Finset.mem_univ c₀, by omega⟩
      have hcard :
          (∑ _c : CuspTranslationOrbit ((Gamma0 (p ^ m)).map (mapGL ℝ)), (1 : ℤ)) =
          (p ^ ((m - 1) / 2) * (p ^ (m - 1 - 2 * ((m - 1) / 2)) + 1) : ℤ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rw [← Nat.card_eq_fintype_card, card_cuspTranslationOrbit_Gamma0_prime_pow hp hm]
        push_cast; rfl
      rwa [hcard] at hlt

/-- **Theorem 1.1** for positive exponent `m ≥ 1` (no `f ≠ 0` hypothesis required, as
`0 ∈ 𝒪_k(p^m)` forces every element of `𝒫_k(p^m)` to be nonzero). -/
theorem theorem_1_1_pos {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m) [NeZero (p ^ m)]
    {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k}
    (hf : f ∈ primitiveSpace k (p ^ m)) :
    ∑ c : CuspTranslationOrbit ((Gamma0 (p ^ m)).map (mapGL ℝ)),
      orderAtCuspTranslationOrbit f c <
        if p ^ m = 4 then 4
        else (p ^ ((m - 1) / 2) * (p ^ (m - 1 - 2 * ((m - 1) / 2)) + 1) : ℤ) := by
  have h1 : p ^ m ≠ 1 := (one_lt_pow₀ hp.one_lt (by omega)).ne'
  have h := theorem_1_1 hp m hk hk2 hf (ne_zero_of_mem_primitiveSpace_prime_pow hp hm hf)
  rwa [ite_eq_right h1] at h

/-- Erratum witness (`m = 0`): at level `1`, there is no divisor `1 < d ∣ 1`, so `𝒪_k(1) = ∅`. -/
theorem oldSpace_one_eq_empty (k : ℕ) : oldSpace k 1 = ∅ := by
  ext f; simp only [Set.mem_empty_iff_false, iff_false, mem_oldSpace_iff]
  rintro ⟨d, hd1, hdvd, -⟩; have := Nat.le_of_dvd Nat.one_pos hdvd; omega

/-- Erratum witness (`m = 0`): `0 ∈ 𝒫_k(1)` for every weight `k`. -/
theorem zero_mem_primitiveSpace_one (k : ℕ) :
    (0 : ModularForm ((Gamma0 1).map (mapGL ℝ)) k) ∈ primitiveSpace k 1 := by
  rw [mem_primitiveSpace_iff, oldSpace_one_eq_empty]
  exact ⟨zero_mem_eisensteinSpace k 1, Set.notMem_empty _⟩

/-- Erratum witness (`m = 0`, `k = 2`): `𝒫_2(1) = {0}` contains only the zero modular form. -/
theorem primitiveSpace_two_one_eq_singleton_zero : primitiveSpace 2 1 = {0} := by
  ext f; simp only [Set.mem_singleton_iff]
  refine ⟨fun hf ↦ ?_, fun h ↦ h ▸ zero_mem_primitiveSpace_one 2⟩
  obtain ⟨r, hr2, hfeq⟩ := mem_eisensteinSpace_iff.mp (mem_primitiveSpace_iff.mp hf).1
  have hr1 : r 1 = 0 := by simpa [Nat.divisors_one] using hr2 rfl
  ext z; rw [hfeq z, sum_attach_divisors_eq]; simp [Nat.divisors_one, hr1]

/-! ### Primitive descent for Corollary 1.4 -/

/-- Every nonzero element `f ∈ ℰ_k(p^m)` descends to a nonzero primitive form `g ∈ 𝒫_k(p^m')`
(`m' ≤ m`) via `f(z) = g(t z)` for some divisor `t ∣ p^(m - m')`. -/
theorem exists_primitive_of_mem_eisensteinSpace_prime_pow {p : ℕ} (hp : p.Prime) (m : ℕ) {k : ℕ}
    {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k}
    (hf : f ∈ eisensteinSpace k (p ^ m)) (hf0 : f ≠ 0) :
    ∃ (m' : ℕ), m' ≤ m ∧
      ∃ (g : ModularForm ((Gamma0 (p ^ m')).map (mapGL ℝ)) k),
        g ∈ primitiveSpace k (p ^ m') ∧ g ≠ 0 ∧
        ∃ (t : ℕ) (ht : 0 < t), t ∣ p ^ (m - m') ∧ ∀ z : ℍ, f z = g (scaleUHP t ht z) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hold : f ∈ oldSpace k (p ^ m)
    · obtain ⟨d, hd1, hdvd, g₀, hg₀, hcase⟩ := mem_oldSpace_iff.mp hold
      obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hd1
      have hdiv : p ^ m / p ^ a = p ^ (m - a) := Nat.pow_div ha hp.pos
      obtain ⟨g₁, hg₁, hg₁_eq⟩ :
          ∃ g₁ : ModularForm ((Gamma0 (p ^ (m - a))).map (mapGL ℝ)) k,
            g₁ ∈ eisensteinSpace k (p ^ (m - a)) ∧ ∀ z : ℍ, g₁ z = g₀ z := by
        rw [← hdiv]; exact ⟨g₀, hg₀, fun _ ↦ rfl⟩
      have hg₁0 : g₁ ≠ 0 := fun h0 ↦ hf0 <| by
        ext z; rcases hcase with hfg | hfg <;> rw [hfg z, ← hg₁_eq, h0] <;> rfl
      obtain ⟨m', hm', g, hg, hg0, t₀, ht₀, ht₀dvd, hfg₁⟩ := ih (m - a) (by omega) hg₁ hg₁0
      rcases hcase with hfg | hfg
      · exact ⟨m', by omega, g, hg, hg0, t₀, ht₀,
          dvd_trans ht₀dvd (Nat.pow_dvd_pow p (by omega)), fun z ↦ by rw [hfg z, ← hg₁_eq, hfg₁]⟩
      · refine ⟨m', by omega, g, hg, hg0, t₀ * p ^ a, Nat.mul_pos ht₀ (pow_pos hp.pos a), ?_,
          fun z ↦ by rw [hfg z, ← hg₁_eq, hfg₁, ← scaleUHP_mul t₀ (p ^ a) ht₀ (by omega) z]⟩
        have hmul : t₀ * p ^ a ∣ p ^ (m - a - m') * p ^ a := mul_dvd_mul_right ht₀dvd (p ^ a)
        rwa [← pow_add, show m - a - m' + a = m - m' by omega] at hmul
    · exact ⟨m, le_rfl, f, mem_primitiveSpace_iff.mpr ⟨hf, hold⟩, hf0, 1, Nat.one_pos, one_dvd _,
        fun z ↦ by simp⟩

end Papers.arxiv_2306_10218
