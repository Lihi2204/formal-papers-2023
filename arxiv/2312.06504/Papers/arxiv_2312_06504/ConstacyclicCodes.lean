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

public import Papers.arxiv_2312_06504.ConstacyclicBackground

import Mathlib.RingTheory.Polynomial.Basic

/-!
# Generator Polynomials and Monomial Equivalence for Quaternary Constacyclic Codes

This module formalizes the generator-polynomial representation and monomial equivalence theory
of quaternary constacyclic codes from Section 2.1 of `arXiv:2312.06504v1`:

* Canonical monic generator polynomial `genPolyOfSet n a α A` over `𝔽₄` associated to a
  `4`-cyclotomic union `A ⊆ Ω_a` (`map_genPolyOfSet`, `monic_genPolyOfSet`,
  `natDegree_genPolyOfSet`, `genPolyOfSet_dvd_X_pow_sub_C`, `definingSet_genPolyOfSet`,
  `finrank_cyclicCodeOfGenPoly_genPolyOfSet`).
* Existence and uniqueness of the monic generator polynomial `g ∣ X ^ n - C (a : GF4)` for every
  `a`-constacyclic code `D : LinearCode GF4 (Fin n)`
  (`exists_unique_monic_genPoly_of_isConstacyclicCode`).
* Monomial equivalence between `ω`-constacyclic and cyclic codes over `𝔽₄` when `gcd(3, n) = 1`
  (`monomialEquivalent_omega_cyclic_of_coprime`, Theorem `\ref{cyclic-consta}`).

## Main declarations

* `Papers.arxiv_2312_06504.genPolyOfSet`, `map_genPolyOfSet`, `monic_genPolyOfSet`,
  `natDegree_genPolyOfSet`, `genPolyOfSet_dvd_X_pow_sub_C`, `definingSet_genPolyOfSet`,
  `finrank_cyclicCodeOfGenPoly_genPolyOfSet`
* `Papers.arxiv_2312_06504.exists_unique_monic_genPoly_of_isConstacyclicCode`
* `Papers.arxiv_2312_06504.monomialEquivalent_omega_cyclic_of_coprime`

## Source correspondence

* Section 2.1: Generator polynomials, defining sets, dimension formula `dim(C) = n - |A|`,
  and `Theorem \ref{cyclic-consta}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-! ### Canonical generator polynomial of a cyclotomic union `A ⊆ Ω_a` -/

section GeneratorPolynomial

variable {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]

private lemma lifts_prod_cyclotomicCoset {n : ℕ} (hn : 0 < n) (a : GF4ˣ) {α : K}
    (hα : IsConstacyclicRoot n a α) (s : ZMod (orderOf a * n)) :
    ∃ g : GF4[X], g.map (algebraMap GF4 K) =
      ∏ i ∈ cyclotomicCoset4 (orderOf a * n) s, (X - C (α ^ i.val)) := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn a
  let := Fintype.ofFinite GF4
  have hcard : Fintype.card GF4 = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  have hmin := ZMod.map_minpoly_pow_val_eq_prod_cyclotomicCoset GF4 hα.1 s
  rw [hcard] at hmin
  rw [cyclotomicCoset4_def, ← hmin]
  exact ⟨minpoly GF4 (α ^ s.val), rfl⟩

private lemma exists_genPolyOfSet {n : ℕ} (hn : 0 < n) (a : GF4ˣ) {α : K}
    (hα : IsConstacyclicRoot n a α) {A : Finset (ZMod (orderOf a * n))}
    (hA_union : IsCyclotomicUnion (orderOf a * n) A) :
    ∃ g : GF4[X], g.map (algebraMap GF4 K) = ∏ s ∈ A, (X - C (α ^ s.val)) := by
  classical
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn a
  have hfin : ∀ m : ℕ, ∀ B : Finset (ZMod (orderOf a * n)), B.card = m →
      IsCyclotomicUnion (orderOf a * n) B →
      ∃ g : GF4[X], g.map (algebraMap GF4 K) = ∏ s ∈ B, (X - C (α ^ s.val)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro B hcard hB
      rcases B.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
      · exact ⟨1, by simp⟩
      · let C₀ := cyclotomicCoset4 (orderOf a * n) s
        have hC_sub : C₀ ⊆ B := hB s hs
        have hC_ne : C₀.Nonempty := ZMod.cyclotomicCoset_nonempty _ _ _
        let B' := B \ C₀
        have hB'_card : B'.card < m := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.sdiff_ssubset hC_sub hC_ne)
        have hB'_union : IsCyclotomicUnion (orderOf a * n) B' := by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          intro y hy
          rw [Finset.mem_sdiff]
          refine ⟨hB x hx.1 hy, fun hyC ↦ hx.2 ?_⟩
          have hcop : Nat.Coprime 4 (orderOf a * n) := by
            have hchar : CharP GF4 2 := inferInstance
            have hcharK : CharP K 2 := charP_of_injective_algebraMap (algebraMap GF4 K).injective 2
            have hne0 : ((orderOf a * n : ℕ) : K) ≠ 0 := by
              intro h0
              have hd2 : 2 ∣ orderOf a * n :=
                (CharP.cast_eq_zero_iff K 2 (orderOf a * n)).mp h0
              obtain ⟨k, hk⟩ := hd2
              have hk_pos : 0 < k := by
                have hpos := NeZero.pos (orderOf a * n)
                omega
              have hαk : (α ^ k) ^ 2 = 1 := by
                rw [← pow_mul, mul_comm k 2, ← hk, hα.1.pow_eq_one]
              have hsq : (α ^ k - 1) * (α ^ k - 1) = 0 := by
                have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
                calc
                  (α ^ k - 1) * (α ^ k - 1) = (α ^ k) ^ 2 - 2 * α ^ k * 1 + 1 := by ring
                  _ = 1 - 0 * α ^ k * 1 + 1 := by rw [hαk, h2]
                  _ = (1 : K) + 1 := by ring
                  _ = 0 := CharTwo.add_self_eq_zero 1
              have heq1 : α ^ k = 1 := sub_eq_zero.mp (mul_self_eq_zero.mp hsq)
              have hdvd_k := hα.1.dvd_of_pow_eq_one k heq1
              rw [hk] at hdvd_k
              have hle := Nat.le_of_dvd hk_pos hdvd_k
              omega
            have hnot2 : ¬ 2 ∣ orderOf a * n := fun hd2 ↦
              hne0 ((CharP.cast_eq_zero_iff K 2 (orderOf a * n)).mpr hd2)
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.coprime_pow_left_iff (by norm_num)]
            exact Nat.prime_two.coprime_iff_not_dvd.mpr hnot2
          have heq : ZMod.cyclotomicCoset (orderOf a * n) 4 y =
              ZMod.cyclotomicCoset (orderOf a * n) 4 x :=
            ZMod.cyclotomicCoset_eq_of_mem hcop hy
          have heq2 : ZMod.cyclotomicCoset (orderOf a * n) 4 y =
              ZMod.cyclotomicCoset (orderOf a * n) 4 s :=
            ZMod.cyclotomicCoset_eq_of_mem hcop hyC
          have hx_in : x ∈ ZMod.cyclotomicCoset (orderOf a * n) 4 s :=
            heq2 ▸ (heq.symm ▸ ZMod.self_mem_cyclotomicCoset _ _ _)
          exact hx_in
        obtain ⟨g₁, hg₁⟩ := ih B'.card hB'_card B' rfl hB'_union
        obtain ⟨g₂, hg₂⟩ := lifts_prod_cyclotomicCoset hn a hα s
        refine ⟨g₁ * g₂, ?_⟩
        rw [Polynomial.map_mul, hg₁, hg₂, ← Finset.prod_union disjoint_sdiff_self_left,
          Finset.sdiff_union_of_subset hC_sub]
  exact hfin A.card A rfl hA_union

/-- The canonical monic generator polynomial `g_A(X) ∈ GF4[X]` of a `4`-cyclotomic union
`A ⊆ Ω_a` with respect to a constacyclic root `α`, characterized by
`g_A(X) = ∏_{s ∈ A} (X - α^s)` over `K`. -/
noncomputable def genPolyOfSet {n : ℕ} (hn : 0 < n) (a : GF4ˣ) {α : K}
    (hα : IsConstacyclicRoot n a α) {A : Finset (ZMod (orderOf a * n))}
    (hA_union : IsCyclotomicUnion (orderOf a * n) A) : GF4[X] :=
  Classical.choose (exists_genPolyOfSet hn a hα hA_union)

/-- Over `K`, `genPolyOfSet` factors as `∏_{s ∈ A} (X - α^s)`. -/
theorem map_genPolyOfSet {n : ℕ} (hn : 0 < n) (a : GF4ˣ) {α : K}
    (hα : IsConstacyclicRoot n a α) {A : Finset (ZMod (orderOf a * n))}
    (hA_union : IsCyclotomicUnion (orderOf a * n) A) :
    (genPolyOfSet hn a hα hA_union).map (algebraMap GF4 K) =
      ∏ s ∈ A, (X - C (α ^ s.val)) :=
  Classical.choose_spec (exists_genPolyOfSet hn a hα hA_union)

/-- `genPolyOfSet` is monic. -/
theorem monic_genPolyOfSet {n : ℕ} (hn : 0 < n) (a : GF4ˣ) {α : K}
    (hα : IsConstacyclicRoot n a α) {A : Finset (ZMod (orderOf a * n))}
    (hA_union : IsCyclotomicUnion (orderOf a * n) A) :
    (genPolyOfSet hn a hα hA_union).Monic := by
  refine (Polynomial.monic_map_iff (f := algebraMap GF4 K)).mp ?_
  rw [map_genPolyOfSet]
  exact monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

/-- The degree of `genPolyOfSet` equals `A.card`. -/
theorem natDegree_genPolyOfSet {n : ℕ} (hn : 0 < n) (a : GF4ˣ) {α : K}
    (hα : IsConstacyclicRoot n a α) {A : Finset (ZMod (orderOf a * n))}
    (hA_union : IsCyclotomicUnion (orderOf a * n) A) :
    (genPolyOfSet hn a hα hA_union).natDegree = A.card := by
  rw [← Polynomial.natDegree_map (algebraMap GF4 K), map_genPolyOfSet,
    natDegree_prod _ _ fun _ _ ↦ X_sub_C_ne_zero _]
  have hsum : ∑ s ∈ A, (X - C (α ^ s.val)).natDegree = ∑ _ ∈ A, 1 :=
    Finset.sum_congr rfl fun _ _ ↦ natDegree_X_sub_C _
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]

/-- When `A ⊆ Ω_a`, `genPolyOfSet` divides `X ^ n - C (a : GF4)` in `GF4[X]`. -/
theorem genPolyOfSet_dvd_X_pow_sub_C {n : ℕ} (hn : 0 < n) (a : GF4ˣ) {α : K}
    (hα : IsConstacyclicRoot n a α) {A : Finset (ZMod (orderOf a * n))}
    (hA_sub : A ⊆ omegaSet n (orderOf a)) (hA_union : IsCyclotomicUnion (orderOf a * n) A) :
    genPolyOfSet hn a hα hA_union ∣ X ^ n - C (a : GF4) := by
  classical
  rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet,
    map_X_pow_sub_C_eq_prod_omegaSet hn hα, ← Finset.prod_sdiff hA_sub]
  exact dvd_mul_left _ _

/-- The defining set of `genPolyOfSet hn a hα hA_union` is `A` whenever `A ⊆ Ω_a`. -/
theorem definingSet_genPolyOfSet {n : ℕ} (hn : 0 < n) (a : GF4ˣ) {α : K}
    (hα : IsConstacyclicRoot n a α) {A : Finset (ZMod (orderOf a * n))}
    (hA_sub : A ⊆ omegaSet n (orderOf a)) (hA_union : IsCyclotomicUnion (orderOf a * n) A) :
    definingSet n a α (genPolyOfSet hn a hα hA_union) = A := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn a
  ext s
  rw [mem_definingSet_iff, aeval_def, ← Polynomial.eval_map, map_genPolyOfSet,
    Polynomial.eval_prod]
  simp only [eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro ⟨_, t, htA, hst⟩
    exact (ZMod.pow_val_injective hα.1 hst) ▸ htA
  · intro hsA
    exact ⟨hA_sub hsA, s, hsA, rfl⟩

/-- Dimension of `cyclicCodeOfGenPoly n (genPolyOfSet hn a hα hA_union)` is `n - A.card`. -/
theorem finrank_cyclicCodeOfGenPoly_genPolyOfSet {n : ℕ} (hn : 0 < n) (a : GF4ˣ) {α : K}
    (hα : IsConstacyclicRoot n a α) {A : Finset (ZMod (orderOf a * n))}
    (hA_sub : A ⊆ omegaSet n (orderOf a)) (hA_union : IsCyclotomicUnion (orderOf a * n) A) :
    Module.finrank GF4 (cyclicCodeOfGenPoly n (genPolyOfSet hn a hα hA_union)) = n - A.card := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C
    (genPolyOfSet_dvd_X_pow_sub_C hn a hα hA_sub hA_union),
    natDegree_genPolyOfSet]

/-- Every `a`-constacyclic code `D : LinearCode GF4 (Fin n)` (`0 < n`) is generated by a unique
monic divisor `g ∣ X ^ n - C (a : GF4)`. -/
theorem exists_unique_monic_genPoly_of_isConstacyclicCode {n : ℕ} (hn : 0 < n) (a : GF4ˣ)
    {D : LinearCode GF4 (Fin n)} (hD : IsConstacyclicCode a D) :
    ∃! g : GF4[X], g.Monic ∧ g ∣ X ^ n - C (a : GF4) ∧ D = cyclicCodeOfGenPoly n g := by
  have : NeZero n := ⟨hn.ne'⟩
  have hmul_X : ∀ v ∈ D, ∃ (r : GF4[X]) (w : Fin n → GF4),
      w ∈ D ∧ X * codewordToPoly v = (X ^ n - C (a : GF4)) * r + codewordToPoly w := by
    intro v hv
    refine ⟨C (v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩),
      constacyclicShift GF4 n a v, hD v hv, ?_⟩
    rw [codewordToPoly_constacyclicShift a v]
    ring
  have hmul_monom : ∀ (k : ℕ) (v : Fin n → GF4), v ∈ D →
      ∃ (r : GF4[X]) (w : Fin n → GF4),
        w ∈ D ∧ X ^ k * codewordToPoly v = (X ^ n - C (a : GF4)) * r + codewordToPoly w := by
    intro k
    induction k with
    | zero =>
      intro v hv
      exact ⟨0, v, hv, by simp⟩
    | succ k ih =>
      intro v hv
      obtain ⟨r₁, w₁, hw₁, h1⟩ := ih v hv
      obtain ⟨r₂, w₂, hw₂, h2⟩ := hmul_X w₁ hw₁
      refine ⟨X * r₁ + r₂, w₂, hw₂, ?_⟩
      calc
        X ^ (k + 1) * codewordToPoly v = X * (X ^ k * codewordToPoly v) := by ring
        _ = X * ((X ^ n - C (a : GF4)) * r₁ + codewordToPoly w₁) := by rw [h1]
        _ = (X ^ n - C (a : GF4)) * (X * r₁) + X * codewordToPoly w₁ := by ring
        _ = (X ^ n - C (a : GF4)) * (X * r₁ + r₂) + codewordToPoly w₂ := by rw [h2]; ring
  have hmul_poly : ∀ (q : GF4[X]) (v : Fin n → GF4), v ∈ D →
      ∃ (r : GF4[X]) (w : Fin n → GF4),
        w ∈ D ∧ q * codewordToPoly v = (X ^ n - C (a : GF4)) * r + codewordToPoly w := by
    intro q v hv
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨r₁, w₁, hw₁, h1⟩ := ih₁
      obtain ⟨r₂, w₂, hw₂, h2⟩ := ih₂
      refine ⟨r₁ + r₂, w₁ + w₂, D.add_mem hw₁ hw₂, ?_⟩
      rw [add_mul, h1, h2, map_add]
      ring
    | monomial k c =>
      obtain ⟨r₁, w₁, hw₁, h1⟩ := hmul_monom k v hv
      refine ⟨C c * r₁, c • w₁, D.smul_mem c hw₁, ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, h1, map_smul, Polynomial.smul_eq_C_mul]
      ring
  by_cases hDbot : D = ⊥
  · refine ⟨X ^ n - C (a : GF4), ⟨monic_X_pow_sub_C _ hn.ne', dvd_rfl, ?_⟩, ?_⟩
    · rw [hDbot]
      ext v
      rw [Submodule.mem_bot, mem_cyclicCodeOfGenPoly]
      refine ⟨fun hv ↦ by simp [hv], fun ⟨q, hq⟩ ↦ ?_⟩
      apply codewordToPoly_injective
      rw [map_zero]
      by_contra hv0
      have hq0 : q ≠ 0 := fun h ↦ hv0 (by simpa [h] using hq)
      have hmon : (X ^ n - C (a : GF4)).Monic := monic_X_pow_sub_C _ hn.ne'
      have hle : (n : WithBot ℕ) ≤ (codewordToPoly v).degree := by
        rw [hq, mul_comm, hmon.degree_mul, degree_X_pow_sub_C hn (a : GF4)]
        have hq0' : (0 : WithBot ℕ) ≤ q.degree := by
          rw [Polynomial.degree_eq_natDegree hq0]
          exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
        simpa only [zero_add] using add_le_add_left hq0' (n : WithBot ℕ)
      exact not_lt_of_ge hle (degree_codewordToPoly_lt v)
    · rintro g' ⟨hg'_mon, hg'_dvd, hg'_eq⟩
      rw [hDbot] at hg'_eq
      have hfr := finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hg'_dvd
      rw [← hg'_eq, finrank_bot] at hfr
      have hdeg_le := natDegree_le_of_dvd_X_pow_sub_C hg'_dvd
      have hdeg_eq : g'.natDegree = n := by omega
      obtain ⟨r, hr⟩ := hg'_dvd
      have hr0 : r ≠ 0 := fun h ↦
        (monic_X_pow_sub_C (a : GF4) hn.ne').ne_zero (by rw [hr, h, mul_zero])
      have hr_deg : r.natDegree = 0 := by
        have hsum := natDegree_mul hg'_mon.ne_zero hr0
        rw [← hr, natDegree_X_pow_sub_C, hdeg_eq] at hsum
        omega
      rw [eq_C_of_natDegree_eq_zero hr_deg] at hr
      have hlead := congrArg Polynomial.leadingCoeff hr
      rw [(monic_X_pow_sub_C (a : GF4) hn.ne').leadingCoeff, leadingCoeff_mul,
        hg'_mon.leadingCoeff, one_mul, leadingCoeff_C] at hlead
      rw [hr, ← hlead, map_one, mul_one]
  · have hex_ne : ∃ v ∈ D, v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hDbot ((Submodule.eq_bot_iff D).mpr hall)
    let P : ℕ → Prop := fun d ↦ ∃ v ∈ D, v ≠ 0 ∧ (codewordToPoly v).natDegree = d
    have hexP : ∃ d, P d := by
      obtain ⟨v, hvD, hv0⟩ := hex_ne
      exact ⟨(codewordToPoly v).natDegree, v, hvD, hv0, rfl⟩
    classical
    let d₀ := Nat.find hexP
    obtain ⟨v₀, hv₀D, hv₀_ne, hv₀_deg⟩ := Nat.find_spec hexP
    set f₀ : GF4[X] := codewordToPoly v₀
    have hf₀_ne : f₀ ≠ 0 := fun h ↦ hv₀_ne (codewordToPoly_injective (by simpa [f₀] using h))
    set g : GF4[X] := C (f₀.leadingCoeff⁻¹) * f₀
    have hlc_inv_ne : f₀.leadingCoeff⁻¹ ≠ 0 :=
      inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf₀_ne)
    have hg_mon : g.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf₀_ne)]
    have hg_deg : g.natDegree = d₀ := by
      dsimp [g]
      rw [Polynomial.natDegree_C_mul hlc_inv_ne, hv₀_deg]
    have hg_lt_n : g.natDegree < n := by
      rw [hg_deg]
      dsimp [d₀]
      rw [← hv₀_deg]
      exact natDegree_codewordToPoly_lt v₀
    have hg_deg_lt_n : g.degree < (n : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hg_mon.ne_zero, Nat.cast_lt]
      exact hg_lt_n
    have hg_dvd_of_lt : ∀ p : GF4[X], p.degree < (n : WithBot ℕ) →
        polyToCodeword n p ∈ D → g ∣ p := by
      intro p hp_deg hp_mem
      have hrem_deg : (p % g).degree < g.degree := Polynomial.degree_mod_lt _ hg_mon.ne_zero
      have hrem_lt_n : (p % g).degree < (n : WithBot ℕ) := hrem_deg.trans hg_deg_lt_n
      obtain ⟨r, w, hwD, hmul_eq⟩ :=
        hmul_poly (C (f₀.leadingCoeff⁻¹) * (p / g)) v₀ hv₀D
      have hdiv_mod := EuclideanDomain.div_add_mod p g
      have hgp_eq : g * (p / g) = (X ^ n - C (a : GF4)) * r + codewordToPoly w := by
        calc
          g * (p / g) = (C (f₀.leadingCoeff⁻¹) * (p / g)) * f₀ := by dsimp [g]; ring
          _ = (X ^ n - C (a : GF4)) * r + codewordToPoly w := hmul_eq
      have hr0 : r = 0 := by
        by_contra hr_ne0
        have hXn_mon : (X ^ n - C (a : GF4)).Monic := monic_X_pow_sub_C _ hn.ne'
        have hXn_deg : (X ^ n - C (a : GF4)).degree = (n : WithBot ℕ) :=
          degree_X_pow_sub_C hn (a : GF4)
        have h_lhs_lt : (g * (p / g)).degree < (n : WithBot ℕ) := by
          have hsub : g * (p / g) = p - p % g := by
            calc
              g * (p / g) = g * (p / g) + p % g - p % g := by ring
              _ = p - p % g := by rw [hdiv_mod]
          rw [hsub, sub_eq_add_neg]
          exact (Polynomial.degree_add_le _ _).trans_lt (by simpa using max_lt hp_deg hrem_lt_n)
        have h_rhs_ge :
            (n : WithBot ℕ) ≤ ((X ^ n - C (a : GF4)) * r + codewordToPoly w).degree := by
          have hr_nonneg : (0 : WithBot ℕ) ≤ r.degree := by
            rw [Polynomial.degree_eq_natDegree hr_ne0]
            exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
          have hmul_ge : (n : WithBot ℕ) ≤ ((X ^ n - C (a : GF4)) * r).degree := by
            rw [mul_comm, hXn_mon.degree_mul, hXn_deg]
            simpa only [zero_add] using add_le_add_left hr_nonneg (n : WithBot ℕ)
          have hw_lt : (codewordToPoly w).degree < ((X ^ n - C (a : GF4)) * r).degree :=
            (degree_codewordToPoly_lt w).trans_le hmul_ge
          rw [Polynomial.degree_add_eq_left_of_degree_lt hw_lt]
          exact hmul_ge
        rw [hgp_eq] at h_lhs_lt
        exact not_lt_of_ge h_rhs_ge h_lhs_lt
      have hrem_eq : p % g = p - codewordToPoly w := by
        rw [hr0, mul_zero, zero_add] at hgp_eq
        calc
          p % g = g * (p / g) + p % g - g * (p / g) := by ring
          _ = p - codewordToPoly w := by rw [hdiv_mod, hgp_eq]
      have hrem_mem : polyToCodeword n (p % g) ∈ D := by
        rw [hrem_eq, map_sub, polyToCodeword_codewordToPoly]
        exact D.sub_mem hp_mem hwD
      by_contra hndvd
      have hrem_ne0 : p % g ≠ 0 := fun h0 ↦ hndvd (EuclideanDomain.mod_eq_zero.mp h0)
      have hw_ne0 : polyToCodeword n (p % g) ≠ 0 := by
        intro hw0
        have := congrArg codewordToPoly hw0
        rw [codewordToPoly_polyToCodeword_of_degree_lt hrem_lt_n, map_zero] at this
        exact hrem_ne0 this
      have hw_deg : (codewordToPoly (polyToCodeword n (p % g))).natDegree < d₀ := by
        rw [codewordToPoly_polyToCodeword_of_degree_lt hrem_lt_n, ← hg_deg]
        exact Polynomial.natDegree_lt_natDegree hrem_ne0 hrem_deg
      exact Nat.find_min hexP hw_deg ⟨_, hrem_mem, hw_ne0, rfl⟩
    have hg_dvd_mem : ∀ v ∈ D, g ∣ codewordToPoly v := fun v hvD ↦ by
      have hv_mem : polyToCodeword n (codewordToPoly v) ∈ D := by
        rwa [polyToCodeword_codewordToPoly]
      exact hg_dvd_of_lt (codewordToPoly v) (degree_codewordToPoly_lt v) hv_mem
    have hg_dvd_Xn : g ∣ X ^ n - C (a : GF4) := by
      have hrem_deg : ((X ^ n - C (a : GF4)) % g).degree < g.degree :=
        Polynomial.degree_mod_lt _ hg_mon.ne_zero
      have hrem_lt_n : ((X ^ n - C (a : GF4)) % g).degree < (n : WithBot ℕ) :=
        hrem_deg.trans hg_deg_lt_n
      obtain ⟨r, w, hwD, hmul_eq⟩ :=
        hmul_poly (C (f₀.leadingCoeff⁻¹) * ((X ^ n - C (a : GF4)) / g)) v₀ hv₀D
      have hdiv_mod := EuclideanDomain.div_add_mod (X ^ n - C (a : GF4)) g
      have hgp_eq : g * ((X ^ n - C (a : GF4)) / g) =
          (X ^ n - C (a : GF4)) * r + codewordToPoly w := by
        calc
          g * ((X ^ n - C (a : GF4)) / g) =
              (C (f₀.leadingCoeff⁻¹) * ((X ^ n - C (a : GF4)) / g)) * f₀ := by dsimp [g]; ring
          _ = (X ^ n - C (a : GF4)) * r + codewordToPoly w := hmul_eq
      have hrem_eq : (X ^ n - C (a : GF4)) % g =
          (X ^ n - C (a : GF4)) * (1 - r) - codewordToPoly w := by
        calc
          (X ^ n - C (a : GF4)) % g =
              g * ((X ^ n - C (a : GF4)) / g) + (X ^ n - C (a : GF4)) % g -
                g * ((X ^ n - C (a : GF4)) / g) := by ring
          _ = (X ^ n - C (a : GF4)) - ((X ^ n - C (a : GF4)) * r + codewordToPoly w) := by
              rw [hdiv_mod, hgp_eq]
          _ = (X ^ n - C (a : GF4)) * (1 - r) - codewordToPoly w := by ring
      have h1r : 1 - r = 0 := by
        by_contra h1r_ne0
        have hXn_mon : (X ^ n - C (a : GF4)).Monic := monic_X_pow_sub_C _ hn.ne'
        have hXn_deg : (X ^ n - C (a : GF4)).degree = (n : WithBot ℕ) :=
          degree_X_pow_sub_C hn (a : GF4)
        have h1r_nonneg : (0 : WithBot ℕ) ≤ (1 - r).degree := by
          rw [Polynomial.degree_eq_natDegree h1r_ne0]
          exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
        have hmul_ge : (n : WithBot ℕ) ≤ ((X ^ n - C (a : GF4)) * (1 - r)).degree := by
          rw [mul_comm, hXn_mon.degree_mul, hXn_deg]
          simpa only [zero_add] using add_le_add_left h1r_nonneg (n : WithBot ℕ)
        have hw_lt : (codewordToPoly w).degree < ((X ^ n - C (a : GF4)) * (1 - r)).degree :=
          (degree_codewordToPoly_lt w).trans_le hmul_ge
        have hdeg_rhs : ((X ^ n - C (a : GF4)) * (1 - r) - codewordToPoly w).degree =
            ((X ^ n - C (a : GF4)) * (1 - r)).degree := by
          rw [sub_eq_add_neg, Polynomial.degree_add_eq_left_of_degree_lt (by simpa using hw_lt)]
        rw [hrem_eq, hdeg_rhs] at hrem_lt_n
        exact not_lt_of_ge hmul_ge hrem_lt_n
      have hrem_w : (X ^ n - C (a : GF4)) % g = -codewordToPoly w := by
        rw [hrem_eq, h1r, mul_zero, zero_sub]
      have hrem_mem : polyToCodeword n ((X ^ n - C (a : GF4)) % g) ∈ D := by
        rw [hrem_w, map_neg, polyToCodeword_codewordToPoly]
        exact D.neg_mem hwD
      have hg_dvd_rem := hg_dvd_of_lt _ hrem_lt_n hrem_mem
      have hrem_zero : (X ^ n - C (a : GF4)) % g = 0 := by
        by_contra hrem_ne0
        have hle := Polynomial.natDegree_le_of_dvd hg_dvd_rem hrem_ne0
        have hlt := Polynomial.natDegree_lt_natDegree hrem_ne0 hrem_deg
        omega
      exact EuclideanDomain.mod_eq_zero.mp hrem_zero
    have hD_eq : D = cyclicCodeOfGenPoly n g := by
      refine le_antisymm (fun v hv ↦ hg_dvd_mem v hv) fun v hv ↦ ?_
      obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hv
      obtain ⟨r, w, hwD, hmul_eq⟩ := hmul_poly (C (f₀.leadingCoeff⁻¹) * q) v₀ hv₀D
      have hcv_eq : codewordToPoly v = (X ^ n - C (a : GF4)) * r + codewordToPoly w := by
        calc
          codewordToPoly v = (C (f₀.leadingCoeff⁻¹) * q) * f₀ := by rw [hq]; dsimp [g]; ring
          _ = (X ^ n - C (a : GF4)) * r + codewordToPoly w := hmul_eq
      have hr0 : r = 0 := by
        by_contra hr_ne0
        have hXn_mon : (X ^ n - C (a : GF4)).Monic := monic_X_pow_sub_C _ hn.ne'
        have hXn_deg : (X ^ n - C (a : GF4)).degree = (n : WithBot ℕ) :=
          degree_X_pow_sub_C hn (a : GF4)
        have hr_nonneg : (0 : WithBot ℕ) ≤ r.degree := by
          rw [Polynomial.degree_eq_natDegree hr_ne0]
          exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
        have hmul_ge : (n : WithBot ℕ) ≤ ((X ^ n - C (a : GF4)) * r).degree := by
          rw [mul_comm, hXn_mon.degree_mul, hXn_deg]
          simpa only [zero_add] using add_le_add_left hr_nonneg (n : WithBot ℕ)
        have hw_lt : (codewordToPoly w).degree < ((X ^ n - C (a : GF4)) * r).degree :=
          (degree_codewordToPoly_lt w).trans_le hmul_ge
        have hdeg_rhs : ((X ^ n - C (a : GF4)) * r + codewordToPoly w).degree =
            ((X ^ n - C (a : GF4)) * r).degree :=
          Polynomial.degree_add_eq_left_of_degree_lt hw_lt
        have hv_lt := degree_codewordToPoly_lt v
        rw [hcv_eq, hdeg_rhs] at hv_lt
        exact not_lt_of_ge hmul_ge hv_lt
      rw [hr0, mul_zero, zero_add] at hcv_eq
      exact (codewordToPoly_injective hcv_eq) ▸ hwD
    refine ⟨g, ⟨hg_mon, hg_dvd_Xn, hD_eq⟩, ?_⟩
    rintro g' ⟨hg'_mon, hg'_dvd, hg'_eq⟩
    rw [hD_eq] at hg'_eq
    have hdvd1 : g ∣ g' := by
      have hdeg' : g'.degree < (n : WithBot ℕ) := by
        have hlt_n : g'.natDegree < n := by
          have hfr := finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hg'_dvd
          rw [← hg'_eq, finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hg_dvd_Xn] at hfr
          have hle := natDegree_le_of_dvd_X_pow_sub_C hg_dvd_Xn
          omega
        rw [Polynomial.degree_eq_natDegree hg'_mon.ne_zero, Nat.cast_lt]
        exact hlt_n
      have hw_mem : polyToCodeword n g' ∈ cyclicCodeOfGenPoly n g' :=
        polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg' dvd_rfl
      rw [← hg'_eq, mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_degree_lt hdeg']
        at hw_mem
      exact hw_mem
    have hdvd2 : g' ∣ g := by
      have hw_mem : polyToCodeword n g ∈ cyclicCodeOfGenPoly n g :=
        polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hg_deg_lt_n dvd_rfl
      rw [hg'_eq, mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_degree_lt hg_deg_lt_n]
        at hw_mem
      exact hw_mem
    exact Polynomial.eq_of_monic_of_associated hg'_mon hg_mon (associated_of_dvd_dvd hdvd2 hdvd1)

end GeneratorPolynomial

/-! ### Theorem `\ref{cyclic-consta}`: Monomial equivalence when `gcd(3, n) = 1` -/

/-- **Theorem `\ref{cyclic-consta}`**: Let `n` be a positive odd integer with `gcd(3, n) = 1`.
Every cyclic linear code `C` of length `n` over `𝔽₄` is monomially equivalent to an
`ω`-constacyclic linear code `C'`, and conversely every `ω`-constacyclic linear code is
monomially equivalent to a cyclic linear code. -/
theorem monomialEquivalent_omega_cyclic_of_coprime {n : ℕ} (hn : Odd n) (hcop : Nat.Coprime 3 n) :
    (∀ D : LinearCode GF4 (Fin n), IsCyclicCode D →
      ∃ D' : LinearCode GF4 (Fin n), IsConstacyclicCode omegaUnit D' ∧
        TauCeti.IsMonomialEquivalent D D') ∧
    (∀ D' : LinearCode GF4 (Fin n), IsConstacyclicCode omegaUnit D' →
      ∃ D : LinearCode GF4 (Fin n), IsCyclicCode D ∧
        TauCeti.IsMonomialEquivalent D' D) := by
  have hn_pos : 0 < n := hn.pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hnot3 : ¬ 3 ∣ n := (Nat.prime_three.coprime_iff_not_dvd).mp hcop
  let m : ℕ := if n % 3 = 1 then 2 else 1
  have hm_congr : (n * m + 1) % 3 = 0 := by
    dsimp [m]; split_ifs with h1 <;> omega
  let u : Fin n → GF4ˣ := fun j ↦ omegaUnit ^ (j.val * m)
  let Φ : (Fin n → GF4) ≃ₗ[GF4] (Fin n → GF4) := TauCeti.monomialEquiv u (Equiv.refl (Fin n))
  have homega_pow : ∀ k : ℕ, omega ^ (3 * k) = 1 := fun k ↦ by
    rw [pow_mul, omega_pow_three, one_pow]
  have hshift_comm : ∀ v : Fin n → GF4,
      constacyclicShift GF4 n omegaUnit (Φ v) =
        ((omegaUnit ^ (3 - m) : GF4ˣ) : GF4) • Φ (cyclicShift GF4 n v) := by
    intro v
    ext i
    simp only [Φ, monomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply,
      constacyclicShift_apply, cyclicShift_apply, Pi.smul_apply, smul_eq_mul, u]
    split_ifs with hi0
    · have hsymm : ((cyclicShiftPerm n).symm i : ℕ) = n - 1 := by
        rw [cyclicShiftPerm_symm_apply_val, hi0, zero_add,
          Nat.mod_eq_of_lt (Nat.sub_lt hn_pos Nat.one_pos)]
      rw [hsymm, hi0, zero_mul, pow_zero, Units.val_one, one_mul,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, coe_omegaUnit]
      have hexp : (n - 1) * m + 1 + m = 3 * ((n * m + 1) / 3) := by
        have h1 : (n - 1) * m + 1 + m = n * m + 1 := by
          calc
            (n - 1) * m + 1 + m = ((n - 1) + 1) * m + 1 := by ring
            _ = n * m + 1 := by rw [Nat.sub_add_cancel hn_pos]
        omega
      have h3m : m + (3 - m) = 3 := by dsimp [m]; split_ifs <;> omega
      calc
        omega ^ ((n - 1) * m) * v ((cyclicShiftPerm n).symm i) * omega
            = omega ^ ((n - 1) * m + 1) * v ((cyclicShiftPerm n).symm i) := by
              rw [pow_succ]; ring
        _ = omega ^ ((n - 1) * m + 1) * (omega ^ m * omega ^ (3 - m)) *
              v ((cyclicShiftPerm n).symm i) := by
              rw [← pow_add, h3m, omega_pow_three, mul_one]
        _ = omega ^ ((n - 1) * m + 1 + m) * omega ^ (3 - m) *
              v ((cyclicShiftPerm n).symm i) := by
              rw [pow_add]; ring
        _ = omega ^ (3 - m) * v ((cyclicShiftPerm n).symm i) := by
              rw [hexp, homega_pow, one_mul]
    · have hsymm : ((cyclicShiftPerm n).symm i : ℕ) = (i : ℕ) - 1 := by
        rw [cyclicShiftPerm_symm_apply_val]
        have hi_lt : (i : ℕ) < n := i.2
        have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
        rw [show (i : ℕ) + (n - 1) = ((i : ℕ) - 1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hsymm, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        coe_omegaUnit]
      have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
      have hexp : (3 - m) + (i : ℕ) * m = 3 + ((i : ℕ) - 1) * m := by
        have h1 : (i : ℕ) = ((i : ℕ) - 1) + 1 := by omega
        have h3m : (3 - m) + m = 3 := by dsimp [m]; split_ifs <;> omega
        calc
          (3 - m) + (i : ℕ) * m = (3 - m) + (((i : ℕ) - 1) + 1) * m := by nth_rw 1 [h1]
          _ = ((3 - m) + m) + ((i : ℕ) - 1) * m := by ring
          _ = 3 + ((i : ℕ) - 1) * m := by rw [h3m]
      calc
        omega ^ (((i : ℕ) - 1) * m) * v ((cyclicShiftPerm n).symm i)
            = (omega ^ 3 * omega ^ (((i : ℕ) - 1) * m)) * v ((cyclicShiftPerm n).symm i) := by
              rw [omega_pow_three, one_mul]
        _ = omega ^ (3 + ((i : ℕ) - 1) * m) * v ((cyclicShiftPerm n).symm i) := by
              rw [pow_add]
        _ = omega ^ (3 - m) * (omega ^ ((i : ℕ) * m) * v ((cyclicShiftPerm n).symm i)) := by
              rw [← hexp, pow_add, mul_assoc]
  refine ⟨fun D hD ↦ ?_, fun D' hD' ↦ ?_⟩
  · refine ⟨D.map (Φ : (Fin n → GF4) →ₗ[GF4] (Fin n → GF4)), ?_,
      isMonomialEquivalent_iff.mpr ⟨u, Equiv.refl _, rfl⟩⟩
    rintro _ ⟨v, hv, rfl⟩
    change constacyclicShift GF4 n omegaUnit (Φ v) ∈ _
    rw [hshift_comm]
    exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (hD v hv))
  · let D : LinearCode GF4 (Fin n) := D'.map (Φ.symm : (Fin n → GF4) →ₗ[GF4] (Fin n → GF4))
    have hmapD : D.map (Φ : (Fin n → GF4) →ₗ[GF4] (Fin n → GF4)) = D' := by
      ext w
      simp only [D, Submodule.mem_map, LinearEquiv.coe_coe]
      exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [Φ.apply_symm_apply],
        fun hw ↦ ⟨Φ.symm w, ⟨w, hw, rfl⟩, Φ.apply_symm_apply w⟩⟩
    refine ⟨D, ?_, (isMonomialEquivalent_iff.mpr ⟨u, Equiv.refl _, hmapD⟩).symm⟩
    intro v hv
    have hΦv : Φ v ∈ D' := hmapD ▸ Submodule.mem_map_of_mem hv
    have hshift_mem : constacyclicShift GF4 n omegaUnit (Φ v) ∈ D' := hD' _ hΦv
    rw [hshift_comm] at hshift_mem
    have hunit_ne : ((omegaUnit ^ (3 - m) : GF4ˣ) : GF4) ≠ 0 := Units.ne_zero _
    have hΦshift : Φ (cyclicShift GF4 n v) ∈ D' := by
      have hsm := D'.smul_mem ((omegaUnit ^ (3 - m) : GF4ˣ) : GF4)⁻¹ hshift_mem
      rwa [smul_smul, inv_mul_cancel₀ hunit_ne, one_smul] at hsm
    rw [← hmapD, Submodule.mem_map] at hΦshift
    obtain ⟨w, hw, hw_eq⟩ := hΦshift
    exact Φ.injective hw_eq ▸ hw

end Papers.arxiv_2312_06504
