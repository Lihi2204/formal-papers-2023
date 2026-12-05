module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Josu Etxezarreta Martinez,
   Andrew Nemec, Antonio deMarti iOlius, Pedro Crespo Bofill, "An infinite class of quantum
   codes derived from duadic constacyclic codes", arXiv:2312.06504 (v1),
   https://arxiv.org/abs/2312.06504. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06504.ConstacyclicCodes

/-!
# Hermitian Duality and the Constacyclic BCH Bound over `𝔽₄`

This module formalizes the Hermitian dual defining-set characterization and the constacyclic
BCH minimum-distance bound from Section 2.1 of `arXiv:2312.06504v1`:

* Characterization of membership in `hermitianDual (cyclicCodeOfGenPoly n g)` via the reciprocal
  cofactor polynomial `f.reverse` (`mem_hermitianDual_cyclicCodeOfGenPoly_iff`).
* Defining set `Ω_a \ (-2 A)` of the Hermitian dual (`definingSet_hermitianDual`) and the
  Hermitian dual-containment criterion `C^{⊥_h} ≤ C ↔ A ∩ (-2 A) = ∅`
  (`isHermitianDualContaining_iff_disjoint_negTwo`, Theorem `\ref{T:Hermitian}`).
* Constacyclic BCH minimum-distance lower bound (`le_hammingMinDist_constacyclic_bch`,
  Theorem `\ref{T:BCH}`).

## Main declarations

* `Papers.arxiv_2312_06504.mem_hermitianDual_cyclicCodeOfGenPoly_iff`
* `Papers.arxiv_2312_06504.definingSet_hermitianDual`
* `Papers.arxiv_2312_06504.isHermitianDualContaining_iff_disjoint_negTwo`
* `Papers.arxiv_2312_06504.le_hammingMinDist_constacyclic_bch`

## Source correspondence

* Section 2.1: `Theorem \ref{T:Hermitian}`, `Theorem \ref{T:BCH}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-! ### Theorem `\ref{T:Hermitian}`: Hermitian dual defining set and containment -/

section HermitianDualConstacyclic

variable {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]

private lemma reflect_eq_reverse_mul_X_pow_local {N : ℕ} (p : GF4[X]) (hp : p.natDegree ≤ N) :
    Polynomial.reflect N p = p.reverse * X ^ (N - p.natDegree) := by
  ext m
  rw [Polynomial.coeff_reflect, Polynomial.coeff_mul_X_pow']
  split_ifs with hm
  · rw [Polynomial.coeff_reverse]
    by_cases hmN : m ≤ N
    · rw [revAt_le hmN, revAt_le (by omega)]; congr 1; omega
    · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hmN), revAt_eq_self_of_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · have hmN : m ≤ N := by omega
    rw [revAt_le hmN, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma coeff_mul_reflect_eq_dotProduct_local {n : ℕ} (hn : 0 < n) (x y : Fin n → GF4) :
    (codewordToPoly x * Polynomial.reflect (n - 1) (codewordToPoly y)).coeff (n - 1) =
      ∑ i : Fin n, x i * y i := by
  have : NeZero n := ⟨hn.ne'⟩
  have hsucc : (n - 1).succ = n := Nat.succ_pred_eq_of_pos hn
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (codewordToPoly x).coeff i *
      (Polynomial.reflect (n - 1) (codewordToPoly y)).coeff j),
    hsucc, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrev : revAt (n - 1) (n - 1 - (i : ℕ)) = (i : ℕ) := by
    rw [revAt_le (Nat.sub_le _ _)]; omega
  rw [coeff_codewordToPoly, Polynomial.coeff_reflect, hrev, coeff_codewordToPoly]

/-- If `f * g = X ^ n - C (a : GF4)` (`0 < n`), then `hermitianDual (cyclicCodeOfGenPoly n g)`
consists of all `y : Fin n → GF4` such that `f.reverse ∣ codewordToPoly (fun i ↦ (y i) ^ 2)`. -/
theorem mem_hermitianDual_cyclicCodeOfGenPoly_iff {n : ℕ} (hn : 0 < n) (a : GF4ˣ)
    {f g : GF4[X]} (hfg : f * g = X ^ n - C (a : GF4)) (y : Fin n → GF4) :
    y ∈ hermitianDual (cyclicCodeOfGenPoly n g) ↔
      f.reverse ∣ codewordToPoly (fun i ↦ (y i) ^ 2) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hf_dvd : f ∣ X ^ n - C (a : GF4) := ⟨g, hfg.symm⟩
  have hg_dvd : g ∣ X ^ n - C (a : GF4) := ⟨f, by rw [← hfg, mul_comm]⟩
  have hf0 : f ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hf_dvd
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hg_dvd
  have hXn_ne : (X ^ n - C (a : GF4) : GF4[X]) ≠ 0 :=
    (monic_X_pow_sub_C (a : GF4) hn.ne').ne_zero
  have hf_eval0 : f.eval 0 ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) hfg
    simp only [Polynomial.eval_mul, h0, zero_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, zero_pow hn.ne', zero_sub] at hev
    exact a.ne_zero (neg_eq_zero.mp hev.symm)
  have hf_rev_deg : f.reverse.natDegree = f.natDegree := by
    have hc0 : f.coeff 0 ≠ 0 := by
      simpa only [Polynomial.coeff_zero_eq_eval_zero] using hf_eval0
    rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0),
      Nat.sub_zero]
  have hf_rev_rev : f.reverse.reverse = f := by
    ext k
    rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse, hf_rev_deg, revAt_invol]
  have hrev_Xn : (X ^ n - C (a : GF4) : GF4[X]).reverse =
      C (-(a : GF4)) * (X ^ n - C ((a⁻¹ : GF4ˣ) : GF4)) := by
    have hsub : (X ^ n - C (a : GF4) : GF4[X]) = X ^ n + C (-(a : GF4)) := by
      rw [map_neg, sub_eq_add_neg]
    have hrev_pow : (X ^ n : GF4[X]).reverse = 1 := by
      rw [← one_mul (X ^ n : GF4[X]), Polynomial.reverse_mul_X_pow, ← C_1, Polynomial.reverse_C,
        C_1]
    rw [hsub, Polynomial.reverse_add_C, hrev_pow, Polynomial.natDegree_X_pow]
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs with hk0 hkn
    · omega
    · simp [mul_comm]
    · simp
    · simp
  have hfrev_dvd : f.reverse ∣ X ^ n - C ((a⁻¹ : GF4ˣ) : GF4) := by
    have hmul_rev : f.reverse * g.reverse =
        C (-(a : GF4)) * (X ^ n - C ((a⁻¹ : GF4ˣ) : GF4)) := by
      rw [← Polynomial.reverse_mul_of_domain, hfg, hrev_Xn]
    have hu : IsUnit (C (-(a : GF4))) :=
      Polynomial.isUnit_C.mpr (Ne.isUnit (neg_ne_zero.mpr a.ne_zero))
    exact hu.dvd_mul_left.mp ⟨g.reverse, hmul_rev.symm⟩
  let y2 : Fin n → GF4 := fun i ↦ (y i) ^ 2
  have hiff_eucl : y ∈ hermitianDual (cyclicCodeOfGenPoly n g) ↔
      y2 ∈ Submodule.euclideanDual (cyclicCodeOfGenPoly n g) := by
    rw [mem_hermitianDual_iff, Submodule.mem_euclideanDual]
    refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
    · have := h x hx
      rw [hermitianInner_def] at this
      simpa [dotProduct, y2, mul_comm] using this
    · have := h x hx
      rw [hermitianInner_def]
      simpa [dotProduct, y2, mul_comm] using this
  rw [hiff_eucl]
  let C_rev := cyclicCodeOfGenPoly n f.reverse
  have hle : C_rev ≤ Submodule.euclideanDual (cyclicCodeOfGenPoly n g) := by
    intro w hw
    rw [Submodule.mem_euclideanDual]
    intro x hx
    rw [dotProduct, ← coeff_mul_reflect_eq_dotProduct_local hn x w]
    obtain ⟨q₁, hq₁⟩ := mem_cyclicCodeOfGenPoly.mp hx
    obtain ⟨q₂, hq₂⟩ := mem_cyclicCodeOfGenPoly.mp hw
    set p₁ := codewordToPoly x
    set p₂ := codewordToPoly w
    have hp₁_deg : p₁.natDegree ≤ n - 1 := Nat.le_sub_one_of_lt (natDegree_codewordToPoly_lt x)
    have hp₂_deg : p₂.natDegree ≤ n - 1 := Nat.le_sub_one_of_lt (natDegree_codewordToPoly_lt w)
    have href := reflect_eq_reverse_mul_X_pow_local p₂ hp₂_deg
    have hp₂_rev : p₂.reverse = f * q₂.reverse := by
      rw [hq₂, Polynomial.reverse_mul_of_domain, hf_rev_rev]
    obtain ⟨r, hr⟩ : (X ^ n - C (a : GF4)) ∣ p₁ * Polynomial.reflect (n - 1) p₂ :=
      ⟨q₁ * q₂.reverse * X ^ (n - 1 - p₂.natDegree), by rw [hq₁, href, hp₂_rev, ← hfg]; ring⟩
    rw [hr]
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hp₁₂_ne : p₁ * Polynomial.reflect (n - 1) p₂ ≠ 0 := hr ▸ mul_ne_zero hXn_ne hr0
      have hp₂_ref_deg : (Polynomial.reflect (n - 1) p₂).natDegree ≤ n - 1 := by
        rw [href]
        calc
          (p₂.reverse * X ^ (n - 1 - p₂.natDegree)).natDegree
              ≤ p₂.reverse.natDegree + (X ^ (n - 1 - p₂.natDegree) : GF4[X]).natDegree :=
            Polynomial.natDegree_mul_le
          _ ≤ p₂.natDegree + (n - 1 - p₂.natDegree) :=
            Nat.add_le_add (Polynomial.reverse_natDegree_le p₂) (Polynomial.natDegree_X_pow_le _)
          _ = n - 1 := Nat.add_sub_cancel' hp₂_deg
      have hr_bound : n + r.natDegree ≤ (n - 1) + (n - 1) := by
        calc
          n + r.natDegree = ((X ^ n - C (a : GF4)) * r).natDegree := by
            rw [Polynomial.natDegree_mul hXn_ne hr0, natDegree_X_pow_sub_C]
          _ = p₁.natDegree + (Polynomial.reflect (n - 1) p₂).natDegree := by
            rw [← hr, Polynomial.natDegree_mul (left_ne_zero_of_mul hp₁₂_ne)
              (right_ne_zero_of_mul hp₁₂_ne)]
          _ ≤ (n - 1) + (n - 1) := Nat.add_le_add hp₁_deg hp₂_ref_deg
      have hr_lt : r.natDegree < n - 1 := by omega
      have hnot_le : ¬ n ≤ n - 1 := by omega
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
      simp [hnot_le, Polynomial.coeff_eq_zero_of_natDegree_lt hr_lt]
  have heq_dual : Submodule.euclideanDual (cyclicCodeOfGenPoly n g) = C_rev := by
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hsum_deg : f.natDegree + g.natDegree = n := by
      rw [← Polynomial.natDegree_mul hf0 hg0, hfg, natDegree_X_pow_sub_C]
    have hdual_dim := Submodule.finrank_add_finrank_euclideanDual (cyclicCodeOfGenPoly n g)
    rw [finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hg_dvd, Fintype.card_fin] at hdual_dim
    rw [finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hfrev_dvd, hf_rev_deg]
    omega
  rw [heq_dual]
  rfl

/-- If `A ⊆ Ω_a` is a union of `4`-cyclotomic cosets (`Odd n`), then `Ω_a \ (-2 A)` is also
a union of `4`-cyclotomic cosets. -/
theorem isCyclotomicUnion_omegaSet_sdiff_negTwo {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    {A : Finset (ZMod (orderOf a * n))} (hA_union : IsCyclotomicUnion (orderOf a * n) A) :
    IsCyclotomicUnion (orderOf a * n)
      (omegaSet n (orderOf a) \ A.image (multiplier (orderOf a * n) (-2))) := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  have hcop2 : Nat.Coprime 2 (orderOf a * n) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.coprime_pow_left_iff (by norm_num)] at hcop4
    exact hcop4
  have hu2 : IsUnit (-2 : ZMod (orderOf a * n)) :=
    IsUnit.neg ((ZMod.isUnit_iff_coprime 2 (orderOf a * n)).mpr hcop2)
  intro s hs y hy
  rw [Finset.mem_sdiff, Finset.mem_image] at hs ⊢
  refine ⟨cyclotomicCoset4_subset_omegaSet hn.pos a hs.1 hy, ?_⟩
  rintro ⟨z, hzA, hzy⟩
  apply hs.2
  obtain ⟨u2inv, hu2inv⟩ := hu2.exists_left_inv
  let w : ZMod (orderOf a * n) := u2inv * s
  have hw_eq : multiplier (orderOf a * n) (-2) w = s := by
    rw [multiplier_apply]
    push_cast
    calc
      (-2 : ZMod (orderOf a * n)) * (u2inv * s)
          = (u2inv * (-2 : ZMod (orderOf a * n))) * s := by ring
      _ = 1 * s := by rw [hu2inv]
      _ = s := one_mul s
  refine ⟨w, ?_, hw_eq⟩
  rw [multiplier_apply] at hzy
  push_cast at hzy
  rw [cyclotomicCoset4_def] at hy
  rcases ZMod.mem_cyclotomicCoset.mp hy with ⟨k, hk⟩
  have h1 : (-2 : ZMod (orderOf a * n)) * z =
      (-2 : ZMod (orderOf a * n)) * (w * ((4 : ℕ) : ZMod (orderOf a * n)) ^ k) := by
    calc
      (-2 : ZMod (orderOf a * n)) * z = y := hzy
      _ = s * ((4 : ℕ) : ZMod (orderOf a * n)) ^ k := hk
      _ = ((-2 : ZMod (orderOf a * n)) * w) * ((4 : ℕ) : ZMod (orderOf a * n)) ^ k := by
        have hw' : (-2 : ZMod (orderOf a * n)) * w = s := by
          simpa [multiplier_apply] using hw_eq
        rw [hw']
      _ = (-2 : ZMod (orderOf a * n)) * (w * ((4 : ℕ) : ZMod (orderOf a * n)) ^ k) := by ring
  have hzw : z = w * ((4 : ℕ) : ZMod (orderOf a * n)) ^ k := hu2.mul_left_cancel h1
  have hcos_eq : ZMod.cyclotomicCoset (orderOf a * n) 4 z =
      ZMod.cyclotomicCoset (orderOf a * n) 4 w :=
    ZMod.cyclotomicCoset_eq_of_mem hcop4 (ZMod.mem_cyclotomicCoset.mpr ⟨k, hzw⟩)
  have hw_in : w ∈ cyclotomicCoset4 (orderOf a * n) z := by
    rw [cyclotomicCoset4_def, hcos_eq]
    exact ZMod.self_mem_cyclotomicCoset _ _ _
  exact hA_union z hzA hw_in

/-- **Theorem `\ref{T:Hermitian}` (Defining set of the Hermitian dual)**: Let `C` be an
`a`-constacyclic code of odd length `n` over `𝔽₄` with defining set `A ⊆ Ω_a` (`A` a union of
`4`-cyclotomic cosets). Then `hermitianDual C` is the `a`-constacyclic code with defining set
`Ω_a \ (-2 A)`. -/
theorem definingSet_hermitianDual {n : ℕ} (hn : Odd n) (a : GF4ˣ) {α : K}
    (hα : IsConstacyclicRoot n a α) {A : Finset (ZMod (orderOf a * n))}
    (hA_sub : A ⊆ omegaSet n (orderOf a)) (hA_union : IsCyclotomicUnion (orderOf a * n) A) :
    hermitianDual (cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hA_union)) =
      cyclicCodeOfGenPoly n
        (genPolyOfSet hn.pos a hα
          (isCyclotomicUnion_omegaSet_sdiff_negTwo hn a hA_union)) := by
  classical
  have hn_pos : 0 < n := hn.pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn_pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  have hcop2 : Nat.Coprime 2 (orderOf a * n) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.coprime_pow_left_iff (by norm_num)] at hcop4
    exact hcop4
  have hu2 : IsUnit (-2 : ZMod (orderOf a * n)) :=
    IsUnit.neg ((ZMod.isUnit_iff_coprime 2 (orderOf a * n)).mpr hcop2)
  have hu4 : IsUnit (4 : ZMod (orderOf a * n)) :=
    (ZMod.isUnit_iff_coprime 4 (orderOf a * n)).mpr hcop4
  let g := genPolyOfSet hn_pos a hα hA_union
  have hg_dvd : g ∣ X ^ n - C (a : GF4) := genPolyOfSet_dvd_X_pow_sub_C hn_pos a hα hA_sub hA_union
  obtain ⟨f, hf⟩ := hg_dvd
  have hfg : f * g = X ^ n - C (a : GF4) := by rw [mul_comm, ← hf]
  let B : Finset (ZMod (orderOf a * n)) :=
    omegaSet n (orderOf a) \ A.image (multiplier (orderOf a * n) (-2))
  have hB_sub : B ⊆ omegaSet n (orderOf a) := Finset.sdiff_subset
  have hB_union : IsCyclotomicUnion (orderOf a * n) B :=
    isCyclotomicUnion_omegaSet_sdiff_negTwo hn a hA_union
  let gB := genPolyOfSet hn_pos a hα hB_union
  have hf_map : f.map (algebraMap GF4 K) =
      ∏ s ∈ omegaSet n (orderOf a) \ A, (X - C (α ^ s.val)) := by
    have hmul_map : (f.map (algebraMap GF4 K)) * (g.map (algebraMap GF4 K)) =
        (∏ s ∈ omegaSet n (orderOf a) \ A, (X - C (α ^ s.val))) *
          (g.map (algebraMap GF4 K)) := by
      rw [← Polynomial.map_mul, hfg, map_X_pow_sub_C_eq_prod_omegaSet hn_pos hα,
        map_genPolyOfSet, Finset.prod_sdiff hA_sub]
    have hg_mon : (g.map (algebraMap GF4 K)).Monic :=
      (monic_genPolyOfSet hn_pos a hα hA_union).map _
    exact mul_right_cancel₀ hg_mon.ne_zero hmul_map
  ext y
  rw [mem_hermitianDual_cyclicCodeOfGenPoly_iff hn_pos a hfg, mem_cyclicCodeOfGenPoly]
  rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), ← Polynomial.map_dvd_map' (algebraMap GF4 K)]
  have hroot_sq_iff : ∀ s : ZMod (orderOf a * n),
      Polynomial.aeval ((α ^ (4 * s).val)⁻¹) (codewordToPoly (fun i ↦ (y i) ^ 2)) = 0 ↔
        Polynomial.aeval (α ^ (multiplier (orderOf a * n) (-2) s).val) (codewordToPoly y) = 0 := by
    intro s
    have hα_ne : α ≠ 0 := hα.1.ne_zero (NeZero.ne (orderOf a * n))
    have hpow_rel : ((α ^ (multiplier (orderOf a * n) (-2) s).val) ^ 2) = (α ^ (4 * s).val)⁻¹ := by
      have hmod : (2 * (multiplier (orderOf a * n) (-2) s).val + (4 * s).val) %
          (orderOf a * n) = 0 := by
        have hz : ((2 * (multiplier (orderOf a * n) (-2) s).val + (4 * s).val : ℕ) :
            ZMod (orderOf a * n)) = 0 := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val, multiplier_apply]
          push_cast
          ring
        exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz)
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hprod1 : (α ^ (multiplier (orderOf a * n) (-2) s).val) ^ 2 * α ^ (4 * s).val = 1 := by
        rw [← pow_mul, mul_comm _ 2, ← pow_add, hq, pow_mul, hα.1.pow_eq_one, one_pow]
      exact mul_right_cancel₀ (pow_ne_zero (4 * s).val hα_ne)
        (hprod1.trans (inv_mul_cancel₀ (pow_ne_zero (4 * s).val hα_ne)).symm)
    have hsq_eval : (Polynomial.aeval (α ^ (multiplier (orderOf a * n) (-2) s).val)
        (codewordToPoly y)) ^ 2 =
        Polynomial.aeval ((α ^ (4 * s).val)⁻¹) (codewordToPoly (fun i ↦ (y i) ^ 2)) := by
      rw [TauCeti.aeval_codewordToPoly, TauCeti.aeval_codewordToPoly]
      have hcharK : CharP K 2 := charP_of_injective_algebraMap (algebraMap GF4 K).injective 2
      rw [sq]
      have hcross : ∀ (S : Finset (Fin n)) (u : Fin n → K),
          (∑ i ∈ S, u i) * (∑ j ∈ S, u j) = ∑ i ∈ S, u i ^ 2 := by
        intro S u
        induction S using Finset.induction_on with
        | empty => simp
        | insert i S hi ih =>
          rw [Finset.sum_insert hi, add_mul, mul_add, mul_add, ih, Finset.sum_insert hi, ← sq]
          have h2 : ∀ z : K, z + z = 0 := CharTwo.add_self_eq_zero
          calc
            u i ^ 2 + u i * ∑ j ∈ S, u j + ((∑ j ∈ S, u j) * u i + ∑ j ∈ S, u j ^ 2)
                = u i ^ 2 + (u i * ∑ j ∈ S, u j + u i * ∑ j ∈ S, u j) +
                    ∑ j ∈ S, u j ^ 2 := by ring
            _ = u i ^ 2 + ∑ j ∈ S, u j ^ 2 := by rw [h2, add_zero]
      rw [hcross]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_pow, mul_pow, ← pow_mul, mul_comm (i : ℕ) 2, pow_mul, hpow_rel]
    rw [← hsq_eval, sq_eq_zero_iff]
  have hf_rev_map : f.reverse.map (algebraMap GF4 K) =
      (f.map (algebraMap GF4 K)).reverse := by
    have hdeg : (f.map (algebraMap GF4 K)).natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap GF4 K).injective f
    ext k
    simp only [Polynomial.coeff_map, Polynomial.coeff_reverse, hdeg]
  have hf_rev_prod : ∃ u : Kˣ, f.reverse.map (algebraMap GF4 K) =
      C (u : K) * ∏ s ∈ omegaSet n (orderOf a) \ A, (X - C ((α ^ s.val)⁻¹)) := by
    have hα_ne : α ≠ 0 := hα.1.ne_zero (NeZero.ne (orderOf a * n))
    rw [hf_rev_map, hf_map]
    set S := omegaSet n (orderOf a) \ A
    have hrev_prod : (∏ s ∈ S, (X - C (α ^ s.val))).reverse =
        ∏ s ∈ S, (X - C (α ^ s.val)).reverse := by
      induction S using Finset.induction_on with
      | empty => simp [Polynomial.reverse]
      | insert s S hs ih =>
        rw [Finset.prod_insert hs, Polynomial.reverse_mul_of_domain, ih,
          Finset.prod_insert hs]
    have hlin_rev : ∀ β : K, β ≠ 0 →
        (X - C β).reverse = C (-β) * (X - C β⁻¹) := by
      intro β hβ
      have hsub : (X - C β : K[X]) = X ^ 1 + C (-β) := by
        rw [pow_one, map_neg, sub_eq_add_neg]
      have hrevX : (X ^ 1 : K[X]).reverse = 1 := by
        rw [← one_mul (X ^ 1 : K[X]), Polynomial.reverse_mul_X_pow, ← C_1,
          Polynomial.reverse_C, C_1]
      rw [hsub, Polynomial.reverse_add_C, hrevX, Polynomial.natDegree_X_pow]
      ext k
      rcases k with _ | _ | k
      · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_sub, Polynomial.coeff_C, ↓reduceIte]
        rw [pow_one, Polynomial.coeff_X_zero]
        ring_nf
        rw [mul_inv_cancel₀ hβ]
      · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_sub, Polynomial.coeff_C]
        simp
      · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_sub, Polynomial.coeff_C, Nat.succ_ne_zero, ↓reduceIte]
        rw [pow_one, Polynomial.coeff_X_of_ne_one (by omega)]
        ring
    rw [hrev_prod]
    have hprod_unit : ∀ T : Finset (ZMod (orderOf a * n)),
        ∃ u : Kˣ, ∏ s ∈ T, (X - C (α ^ s.val)).reverse =
          C (u : K) * ∏ s ∈ T, (X - C ((α ^ s.val)⁻¹)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact ⟨1, by simp⟩
      | insert s T hs ih =>
        obtain ⟨u₁, hu₁⟩ := ih
        have hne : α ^ s.val ≠ 0 := pow_ne_zero _ hα_ne
        let u₂ : Kˣ := Units.mk0 (-α ^ s.val) (neg_ne_zero.mpr hne)
        refine ⟨u₂ * u₁, ?_⟩
        rw [Finset.prod_insert hs, Finset.prod_insert hs,
          hlin_rev _ hne, hu₁, Units.val_mul, map_mul]
        change C (-(α ^ s.val)) * (X - C ((α ^ s.val)⁻¹)) *
            (C (u₁ : K) * ∏ t ∈ T, (X - C ((α ^ t.val)⁻¹))) =
          C (-(α ^ s.val)) * C (u₁ : K) *
            ((X - C ((α ^ s.val)⁻¹)) * ∏ t ∈ T, (X - C ((α ^ t.val)⁻¹)))
        ring
    exact hprod_unit S
  have hgB_dvd_iff : gB.map (algebraMap GF4 K) ∣
      (codewordToPoly y).map (algebraMap GF4 K) ↔
      ∀ r ∈ B, Polynomial.aeval (α ^ r.val) (codewordToPoly y) = 0 := by
    rw [map_genPolyOfSet]
    have hprod_eq : (∏ r ∈ B, (X - C (α ^ r.val))) =
        (Multiset.map (fun b : K ↦ X - C b)
          (B.val.map (fun r : ZMod (orderOf a * n) ↦ α ^ r.val))).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    have hnodup : (Multiset.map (fun r : ZMod (orderOf a * n) ↦ α ^ r.val) B.val).Nodup := by
      refine Multiset.Nodup.map_on ?_ B.nodup
      intro r₁ _ r₂ _ hr
      exact ZMod.pow_val_injective hα.1 hr
    by_cases hy0 : (codewordToPoly y).map (algebraMap GF4 K) = 0
    · simp only [hy0, dvd_zero, true_iff]
      intro r _
      rw [aeval_def, ← Polynomial.eval_map, hy0, Polynomial.eval_zero]
    · rw [hprod_eq, Multiset.prod_X_sub_C_dvd_iff_le_roots hy0, Multiset.le_iff_subset hnodup]
      constructor
      · intro hsub r hrB
        have hmem := hsub (Multiset.mem_map.mpr ⟨r, hrB, rfl⟩)
        rw [Polynomial.mem_roots hy0, Polynomial.IsRoot.def, Polynomial.eval_map, ← aeval_def]
          at hmem
        exact hmem
      · intro hall β hβ
        obtain ⟨r, hrB, rfl⟩ := Multiset.mem_map.mp hβ
        rw [Polynomial.mem_roots hy0, Polynomial.IsRoot.def, Polynomial.eval_map, ← aeval_def]
        exact hall r hrB
  have hfrev_dvd_iff : f.reverse.map (algebraMap GF4 K) ∣
      (codewordToPoly (fun i ↦ (y i) ^ 2)).map (algebraMap GF4 K) ↔
      ∀ s ∈ omegaSet n (orderOf a) \ A,
        Polynomial.aeval ((α ^ s.val)⁻¹) (codewordToPoly (fun i ↦ (y i) ^ 2)) = 0 := by
    let y2poly := (codewordToPoly (fun i ↦ (y i) ^ 2)).map (algebraMap GF4 K)
    by_cases hy20 : y2poly = 0
    · simp only [y2poly] at hy20
      simp only [hy20, dvd_zero, true_iff]
      intro s _
      rw [aeval_def, ← Polynomial.eval_map, hy20, Polynomial.eval_zero]
    · obtain ⟨u, hu⟩ := hf_rev_prod
      constructor
      · intro hdvd s hs
        obtain ⟨q, hq⟩ := hdvd
        have h1 : (f.reverse.map (algebraMap GF4 K)).eval ((α ^ s.val)⁻¹) = 0 := by
          rw [hu, Polynomial.eval_mul, Polynomial.eval_prod]
          have h0 : ∏ t ∈ omegaSet n (orderOf a) \ A,
              (X - C ((α ^ t.val)⁻¹)).eval ((α ^ s.val)⁻¹) = 0 :=
            Finset.prod_eq_zero hs (by simp)
          rw [h0, mul_zero]
        rw [aeval_def, ← Polynomial.eval_map]
        have hev := congrArg (Polynomial.eval ((α ^ s.val)⁻¹)) hq
        rw [Polynomial.eval_mul, h1, zero_mul] at hev
        exact hev
      · intro hall
        rw [hu]
        refine (Polynomial.isUnit_C.mpr u.isUnit).mul_left_dvd.mpr ?_
        have hprod_eq : (∏ s ∈ omegaSet n (orderOf a) \ A, (X - C ((α ^ s.val)⁻¹))) =
            (Multiset.map (fun b : K ↦ X - C b)
              ((omegaSet n (orderOf a) \ A).val.map
                (fun s : ZMod (orderOf a * n) ↦ (α ^ s.val)⁻¹))).prod := by
          rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
        have hnodup : (Multiset.map (fun s : ZMod (orderOf a * n) ↦ (α ^ s.val)⁻¹)
            (omegaSet n (orderOf a) \ A).val).Nodup := by
          refine Multiset.Nodup.map_on ?_ (omegaSet n (orderOf a) \ A).nodup
          intro s₁ _ s₂ _ hs
          exact ZMod.pow_val_injective hα.1 (inv_injective hs)
        rw [hprod_eq, Multiset.prod_X_sub_C_dvd_iff_le_roots hy20, Multiset.le_iff_subset hnodup]
        intro β hβ
        obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hβ
        rw [Polynomial.mem_roots hy20, Polynomial.IsRoot.def, Polynomial.eval_map, ← aeval_def]
        exact hall s hs
  rw [hfrev_dvd_iff, hgB_dvd_iff]
  constructor
  · intro hall r hrB
    rw [Finset.mem_sdiff, Finset.mem_image] at hrB
    obtain ⟨s, hs_eq⟩ : ∃ s : ZMod (orderOf a * n),
        multiplier (orderOf a * n) (-2) s = r := by
      obtain ⟨v, hv⟩ := hu2.exists_right_inv
      refine ⟨v * r, ?_⟩
      rw [multiplier_apply]
      push_cast
      calc
        (-2 : ZMod (orderOf a * n)) * (v * r) = ((-2 : ZMod (orderOf a * n)) * v) * r := by ring
        _ = 1 * r := by rw [hv]
        _ = r := one_mul r
    have hs_omega : s ∈ omegaSet n (orderOf a) := by
      rw [mem_omegaSet_iff hn_pos a] at hrB ⊢
      rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
      · exact (congrArg (fun t ↦ s.val % t) ht).trans (by rw [Nat.mod_one, ht, Nat.mod_one])
      · have h3 : (3 : ℕ) ∣ orderOf a * n := ⟨n, by rw [ht]⟩
        have hr3 : r.val % 3 = 1 :=
          (congrArg (fun t ↦ r.val % t) ht).symm.trans (hrB.1.trans (by rw [ht]))
        have hcast_r : ZMod.castHom h3 (ZMod 3) r = 1 := by
          rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← ZMod.natCast_mod, hr3, Nat.cast_one]
        rw [← hs_eq, multiplier_apply] at hcast_r
        push_cast at hcast_r
        rw [map_mul, map_neg, map_ofNat] at hcast_r
        have hs3_mod : ZMod.castHom h3 (ZMod 3) s = 1 := by
          have : (-2 : ZMod 3) = 1 := by decide
          rw [this, one_mul] at hcast_r
          exact hcast_r
        have hcast_s : ((s.val : ℕ) : ZMod 3) = 1 := by
          calc
            ((s.val : ℕ) : ZMod 3) = (s.cast : ZMod 3) := by rw [ZMod.cast_eq_val]
            _ = ZMod.castHom h3 (ZMod 3) s := (ZMod.castHom_apply _).symm
            _ = 1 := hs3_mod
        have hm := congrArg ZMod.val hcast_s
        rw [ZMod.val_natCast, ZMod.val_one] at hm
        exact (congrArg (fun t ↦ s.val % t) ht).trans (hm.trans (by rw [ht]))
    have hs_notA : s ∉ A := fun hsA ↦ hrB.2 ⟨s, hsA, hs_eq⟩
    rw [← hs_eq, ← hroot_sq_iff]
    refine hall (4 * s) (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
    · have h4s : (4 * s : ZMod (orderOf a * n)) ∈ cyclotomicCoset4 (orderOf a * n) s := by
        rw [cyclotomicCoset4_def]
        exact ZMod.mem_cyclotomicCoset.mpr ⟨1, by push_cast; ring⟩
      exact cyclotomicCoset4_subset_omegaSet hn_pos a hs_omega h4s
    · intro h4A
      apply hs_notA
      have h4s : (4 * s : ZMod (orderOf a * n)) ∈ cyclotomicCoset4 (orderOf a * n) s := by
        rw [cyclotomicCoset4_def]
        exact ZMod.mem_cyclotomicCoset.mpr ⟨1, by push_cast; ring⟩
      have hcos_eq := ZMod.cyclotomicCoset_eq_of_mem hcop4 h4s
      have hs_in : s ∈ cyclotomicCoset4 (orderOf a * n) (4 * s) := by
        rw [cyclotomicCoset4_def, hcos_eq]
        exact ZMod.self_mem_cyclotomicCoset _ _ _
      exact hA_union (4 * s) h4A hs_in
  · intro hall s hs
    rw [Finset.mem_sdiff] at hs
    obtain ⟨u4inv, hu4inv⟩ := hu4.exists_left_inv
    let r : ZMod (orderOf a * n) := u4inv * s
    have h4r : 4 * r = s := by
      calc
        4 * r = (u4inv * 4) * s := by dsimp [r]; ring
        _ = 1 * s := by rw [hu4inv]
        _ = s := one_mul s
    have hs_in_r : s ∈ cyclotomicCoset4 (orderOf a * n) r := by
      rw [cyclotomicCoset4_def]
      refine ZMod.mem_cyclotomicCoset.mpr ⟨1, ?_⟩
      rw [pow_one, Nat.cast_ofNat]
      calc
        s = 4 * r := h4r.symm
        _ = r * 4 := mul_comm 4 r
    have hr_omega : r ∈ omegaSet n (orderOf a) := by
      have hcos_eq := ZMod.cyclotomicCoset_eq_of_mem hcop4 hs_in_r
      have hr_in : r ∈ cyclotomicCoset4 (orderOf a * n) s := by
        rw [cyclotomicCoset4_def, hcos_eq]
        exact ZMod.self_mem_cyclotomicCoset _ _ _
      exact cyclotomicCoset4_subset_omegaSet hn_pos a hs.1 hr_in
    have hr_notA : r ∉ A := fun hrA ↦ hs.2 (hA_union r hrA hs_in_r)
    rw [← h4r, hroot_sq_iff]
    refine hall _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
    · rw [multiplier_apply]; push_cast; exact neg_two_mul_mem_omegaSet hn_pos a hr_omega
    · rw [Finset.mem_image]
      rintro ⟨z, hzA, hz_eq⟩
      apply hr_notA
      rw [multiplier_apply, multiplier_apply] at hz_eq
      push_cast at hz_eq
      exact (hu2.mul_left_cancel hz_eq) ▸ hzA

/-- **Theorem `\ref{T:Hermitian}` (Hermitian dual-containment criterion)**: For an `a`-constacyclic
code `C` of odd length `n` over `𝔽₄` with defining set `A ⊆ Ω_a`, `C^{⊥_h} ≤ C` if and only if
`A ∩ (-2 A) = ∅`. -/
theorem isHermitianDualContaining_iff_disjoint_negTwo {n : ℕ} (hn : Odd n) (a : GF4ˣ) {α : K}
    (hα : IsConstacyclicRoot n a α) {A : Finset (ZMod (orderOf a * n))}
    (hA_sub : A ⊆ omegaSet n (orderOf a)) (hA_union : IsCyclotomicUnion (orderOf a * n) A) :
    IsHermitianDualContaining (cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hA_union)) ↔
      Disjoint A (A.image (multiplier (orderOf a * n) (-2))) := by
  have hn_pos : 0 < n := hn.pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  rw [isHermitianDualContaining_def, definingSet_hermitianDual hn a hα hA_sub hA_union]
  set B := omegaSet n (orderOf a) \ A.image (multiplier (orderOf a * n) (-2))
  have hB_sub : B ⊆ omegaSet n (orderOf a) := Finset.sdiff_subset
  constructor
  · intro hle
    rw [Finset.disjoint_left]
    intro s hsA hs_neg
    have hs_notB : s ∉ B := fun hsB ↦ (Finset.mem_sdiff.mp hsB).2 hs_neg
    have hB_ssub : B ⊂ omegaSet n (orderOf a) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hB_sub, fun heq ↦ hs_notB (heq ▸ hA_sub hsA)⟩
    have hdeg : (genPolyOfSet hn_pos a hα
        (isCyclotomicUnion_omegaSet_sdiff_negTwo hn a hA_union)).degree < (n : WithBot ℕ) := by
      have hlt : (genPolyOfSet hn_pos a hα
          (isCyclotomicUnion_omegaSet_sdiff_negTwo hn a hA_union)).natDegree < n := by
        rw [natDegree_genPolyOfSet]
        calc
          B.card < (omegaSet n (orderOf a)).card := Finset.card_lt_card hB_ssub
          _ = n := card_omegaSet hn_pos a
      rw [Polynomial.degree_eq_natDegree
        (monic_genPolyOfSet hn_pos a hα
          (isCyclotomicUnion_omegaSet_sdiff_negTwo hn a hA_union)).ne_zero]
      exact Nat.cast_lt.mpr hlt
    have hmem : polyToCodeword n (genPolyOfSet hn_pos a hα
        (isCyclotomicUnion_omegaSet_sdiff_negTwo hn a hA_union)) ∈
        cyclicCodeOfGenPoly n (genPolyOfSet hn_pos a hα
          (isCyclotomicUnion_omegaSet_sdiff_negTwo hn a hA_union)) :=
      polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg dvd_rfl
    have hmem' := hle hmem
    rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_degree_lt hdeg] at hmem'
    have hroot_s : Polynomial.aeval (α ^ s.val) (genPolyOfSet hn_pos a hα hA_union) = 0 := by
      have hs_def : s ∈ definingSet n a α (genPolyOfSet hn_pos a hα hA_union) := by
        rwa [definingSet_genPolyOfSet hn_pos a hα hA_sub hA_union]
      exact (mem_definingSet_iff.mp hs_def).2
    obtain ⟨q, hq⟩ := hmem'
    have hroot_B : Polynomial.aeval (α ^ s.val) (genPolyOfSet hn_pos a hα
        (isCyclotomicUnion_omegaSet_sdiff_negTwo hn a hA_union)) = 0 := by
      have hev := congrArg (Polynomial.aeval (α ^ s.val)) hq
      rw [map_mul, hroot_s, zero_mul] at hev
      exact hev
    have hs_in_B : s ∈ B := by
      rw [← definingSet_genPolyOfSet hn_pos a hα hB_sub
        (isCyclotomicUnion_omegaSet_sdiff_negTwo hn a hA_union)]
      exact mem_definingSet_iff.mpr ⟨hA_sub hsA, hroot_B⟩
    exact hs_notB hs_in_B
  · intro hdisj
    have hA_sub_B : A ⊆ B := Finset.subset_sdiff.mpr ⟨hA_sub, hdisj⟩
    apply cyclicCodeOfGenPoly_antitone
    rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet, map_genPolyOfSet,
      ← Finset.prod_sdiff hA_sub_B]
    exact dvd_mul_left _ _

end HermitianDualConstacyclic

/-! ### Theorem `\ref{T:BCH}`: Constacyclic BCH bound over `𝔽₄` -/

section ConstacyclicBCH

variable {K : Type*} [Field K] [Algebra GF4 K]

/-- **Theorem `\ref{T:BCH}` (BCH bound for quaternary constacyclic codes)**: Let `n` be a positive
odd integer, `a ∈ 𝔽₄ˣ` with `t = orderOf a`, `α` a constacyclic root (`IsConstacyclicRoot n a α`),
and `C = cyclicCodeOfGenPoly n g` a nonzero `a`-constacyclic code (`2 ≤ δ`). If the defining set
`definingSet n a α g` contains `δ - 1` consecutive elements `{ℓ + j * t : 0 ≤ j ≤ δ - 2}` modulo
`t * n` for some `ℓ : ℤ`, then `d(C) ≥ δ`. -/
theorem le_hammingMinDist_constacyclic_bch {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    {α : K} (hα : IsConstacyclicRoot n a α) {g : GF4[X]} (hne : cyclicCodeOfGenPoly n g ≠ ⊥)
    {δ : ℕ} (hδ : 2 ≤ δ)
    (hconsec : ∃ l : ℤ, ∀ j ∈ Finset.range (δ - 1),
      ((l + (j : ℤ) * (orderOf a : ℤ) : ℤ) : ZMod (orderOf a * n)) ∈ definingSet n a α g) :
    let _ := Classical.decEq GF4
    δ ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → GF4)).hammingMinDist := by
  classical
  dsimp only
  have hn_pos : 0 < n := hn.pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hmul_ne : NeZero (orderOf a * n) := neZero_orderOf_mul hn_pos a
  have ht0 : orderOf a ≠ 0 := left_ne_zero_of_mul hmul_ne.ne
  obtain ⟨l, hl⟩ := hconsec
  have hβ_prim : IsPrimitiveRoot (α ^ orderOf a) n := by
    have h := hα.1.pow_of_dvd ht0 (dvd_mul_right (orderOf a) n)
    simpa [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ht0)] using h
  have hα_ne : α ≠ 0 := hα.1.ne_zero (NeZero.ne (orderOf a * n))
  let b : ℕ := (l : ZMod (orderOf a * n)).val
  have hne' : (cyclicCodeOfGenPoly n g).toAddSubgroup ≠ ⊥ := fun hbot ↦
    hne (Submodule.ext fun v ↦
      by simpa [Submodule.mem_toAddSubgroup] using SetLike.ext_iff.mp hbot v)
  refine (Set.le_hammingMinDist_iff_hammingNorm hne').mpr fun v hv hv0 ↦ ?_
  have hv' : v ∈ cyclicCodeOfGenPoly n g := hv
  rw [mem_cyclicCodeOfGenPoly] at hv'
  obtain ⟨q, hq⟩ := hv'
  let w : Fin n → K := fun i ↦ algebraMap GF4 K (v i) * (α ^ b) ^ (i : ℕ)
  have hw0 : w ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    refine Function.ne_iff.mpr ⟨i, ?_⟩
    dsimp [w]
    exact mul_ne_zero ((map_ne_zero (algebraMap GF4 K)).mpr hi)
      (pow_ne_zero _ (pow_ne_zero _ hα_ne))
  have hw_norm : hammingNorm w = hammingNorm v := by
    change Finset.card (Finset.univ.filter fun i ↦ w i ≠ 0) =
      Finset.card (Finset.univ.filter fun i ↦ v i ≠ 0)
    congr 1
    ext i
    simp [w, hα_ne]
  have hroots_w : ∀ j ∈ Finset.range (δ - 1),
      Polynomial.aeval ((α ^ orderOf a) ^ (0 + j)) (codewordToPoly w) = 0 := by
    intro j hj
    have hmem := (mem_definingSet_iff.mp (hl j hj)).2
    have hpow_eq : α ^ (b + j * orderOf a) =
        α ^ ((l + (j : ℤ) * (orderOf a : ℤ) : ℤ) : ZMod (orderOf a * n)).val := by
      have hmod : (b + j * orderOf a) % (orderOf a * n) =
          ((l + (j : ℤ) * (orderOf a : ℤ) : ℤ) : ZMod (orderOf a * n)).val := by
        have hcast : ((b + j * orderOf a : ℕ) : ZMod (orderOf a * n)) =
            ((l + (j : ℤ) * (orderOf a : ℤ) : ℤ) : ZMod (orderOf a * n)) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
        have hv_eq := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast] at hv_eq
      conv_lhs => rw [← Nat.mod_add_div (b + j * orderOf a) (orderOf a * n)]
      rw [pow_add, pow_mul, hα.1.pow_eq_one, one_pow, mul_one, hmod]
    have hv_root : Polynomial.aeval (α ^ (b + j * orderOf a)) (codewordToPoly v) = 0 := by
      rw [hpow_eq, hq, map_mul, hmem, zero_mul]
    rw [TauCeti.aeval_codewordToPoly] at hv_root ⊢
    rw [← hv_root]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [w]
    rw [zero_add, mul_assoc]
    congr 1
    calc
      (α ^ b) ^ (i : ℕ) * ((α ^ orderOf a) ^ j) ^ (i : ℕ)
          = (α ^ b * (α ^ orderOf a) ^ j) ^ (i : ℕ) := (mul_pow _ _ _).symm
      _ = (α ^ (b + j * orderOf a)) ^ (i : ℕ) := by
        rw [← pow_mul, ← pow_add]
        congr 2
        ring
  have hbound := TauCeti.add_one_le_hammingNorm_of_aeval_primitiveRoot_pow_eq_zero
    hβ_prim hw0 hroots_w
  rw [hw_norm] at hbound
  omega

end ConstacyclicBCH

end Papers.arxiv_2312_06504
