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

public import Papers.arxiv_2312_06504.Splittings

import Mathlib.Tactic.Ring

/-!
# Properties of Quaternary Duadic Constacyclic Codes (Theorem `\ref{T:2}`)

This module formalizes the defining-set algebra, multiplier monomial equivalences, and Theorem
`\ref{T:2}` from Section 4 (intro) of `arXiv:2312.06504v1`:

* **Algebraic operations on constacyclic codes** (`mem_cyclicCodeOfGenPoly_genPolyOfSet_iff`,
  `hermitianDual_sup`, `inf_cyclicCodeOfGenPoly_genPolyOfSet`,
  `sup_cyclicCodeOfGenPoly_genPolyOfSet`): membership via evaluation at roots of `X ^ n - a`,
  Hermitian duality of sums, and defining sets of intersections and sums.
* **Multiplier monomial equivalence** (`monomialEquiv_of_multiplier`, `duadicCode_monomialEquiv`):
  any multiplier `μ_b` with `gcd(b, orderOf a * n) = 1` lifts to a monomial equivalence sending
  `C₂` to `C₁` and `D₂` to `D₁` (specializing to a permutation equivalence when `a = 1`),
  implying `d_o(C₁) = d_o(C₂)`.
* **Theorem `\ref{T:2}`** (`duadicCode_properties`): monomial/permutation equivalence, exact
  dimension formulas `(n ± |X|) / 2`, `C₁ + C₂ = 𝔽₄ⁿ`, `D₁ ∩ D₂ = 0`, Hermitian duality under
  `b = -2`, and the square-root bound `d_o(C_i)^2 ≥ d(C₁ ∩ C₂)`.

## Source correspondence

* Section 4 (intro): `Theorem \ref{T:2}`.

## Formalization Notes

* `Theorem \ref{T:2}` Part (1) states permutation equivalence for general `a ∈ 𝔽₄ˣ`; for `a = ω`
  (`n = 5`), permutation equivalence fails (`not_isPermutationEquivalent_duadic_omega_five` in
  `BCHQuantumFamily.lean`), whereas monomial equivalence holds for all `a ∈ 𝔽₄ˣ`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-! ### Constacyclic defining-set algebra and monomial action of multipliers -/

section ConstacyclicCodeAlgebra

variable {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]

/-- Membership in `cyclicCodeOfGenPoly n (genPolyOfSet ... A)` is characterized by vanishing
of `codewordToPoly` at `α ^ s.val` for all `s ∈ A`. -/
theorem mem_cyclicCodeOfGenPoly_genPolyOfSet_iff {n : ℕ} (hn : Odd n) (a : GF4ˣ) {α : K}
    (hα : IsConstacyclicRoot n a α) {A : Finset (ZMod (orderOf a * n))}
    (hA_union : IsCyclotomicUnion (orderOf a * n) A) (y : Fin n → GF4) :
    y ∈ cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hA_union) ↔
      ∀ s ∈ A, Polynomial.aeval (α ^ s.val) (codewordToPoly y) = 0 := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  rw [mem_cyclicCodeOfGenPoly, ← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet]
  have hprod_eq : (∏ r ∈ A, (X - C (α ^ r.val))) =
      (Multiset.map (fun b : K ↦ X - C b)
        (A.val.map (fun r : ZMod (orderOf a * n) ↦ α ^ r.val))).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  have hnodup : (Multiset.map (fun r : ZMod (orderOf a * n) ↦ α ^ r.val) A.val).Nodup := by
    refine Multiset.Nodup.map_on ?_ A.nodup
    intro r₁ _ r₂ _ hr
    exact ZMod.pow_val_injective hα.1 hr
  by_cases hy0 : (codewordToPoly y).map (algebraMap GF4 K) = 0
  · simp only [hy0, dvd_zero, true_iff]
    intro r _
    rw [aeval_def, ← Polynomial.eval_map, hy0, Polynomial.eval_zero]
  · rw [hprod_eq, Multiset.prod_X_sub_C_dvd_iff_le_roots hy0, Multiset.le_iff_subset hnodup]
    constructor
    · intro hsub r hrA
      have hmem := hsub (Multiset.mem_map.mpr ⟨r, hrA, rfl⟩)
      rw [Polynomial.mem_roots hy0, Polynomial.IsRoot.def, Polynomial.eval_map, ← aeval_def]
        at hmem
      exact hmem
    · intro hall β hβ
      obtain ⟨r, hrA, rfl⟩ := Multiset.mem_map.mp hβ
      rw [Polynomial.mem_roots hy0, Polynomial.IsRoot.def, Polynomial.eval_map, ← aeval_def]
      exact hall r hrA

/-- Hermitian dual of a supremum equals the infimum of the Hermitian duals. -/
theorem hermitianDual_sup {n : ℕ} (A B : LinearCode GF4 (Fin n)) :
    hermitianDual (A ⊔ B) = hermitianDual A ⊓ hermitianDual B := by
  ext y
  simp only [Submodule.mem_inf, mem_hermitianDual_iff]
  constructor
  · intro h
    exact ⟨fun x hx ↦ h x (Submodule.mem_sup_left hx),
      fun x hx ↦ h x (Submodule.mem_sup_right hx)⟩
  · rintro ⟨hA, hB⟩ x hx
    rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    have hadd : hermitianInner (x₁ + x₂) y = hermitianInner x₁ y + hermitianInner x₂ y := by
      simp only [hermitianInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hadd, hA x₁ hx₁, hB x₂ hx₂, add_zero]

/-- Set difference of two `4`-cyclotomic unions modulo `orderOf a * n` is a `4`-cyclotomic
union. -/
theorem isCyclotomicUnion_sdiff {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    {A B : Finset (ZMod (orderOf a * n))}
    (hA : IsCyclotomicUnion (orderOf a * n) A) (hB : IsCyclotomicUnion (orderOf a * n) B) :
    IsCyclotomicUnion (orderOf a * n) (A \ B) := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  intro s hs x hx
  rw [Finset.mem_sdiff] at hs ⊢
  refine ⟨hA s hs.1 hx, fun hxB ↦ hs.2 ?_⟩
  have heq := ZMod.cyclotomicCoset_eq_of_mem hcop4 hx
  have hs_in : s ∈ cyclotomicCoset4 (orderOf a * n) x := by
    rw [cyclotomicCoset4_def, heq]
    exact ZMod.self_mem_cyclotomicCoset _ _ _
  exact hB x hxB hs_in

/-- Intersection of two `4`-cyclotomic unions modulo `orderOf a * n` is a `4`-cyclotomic union. -/
theorem isCyclotomicUnion_inter {m : ℕ} {A B : Finset (ZMod m)}
    (hA : IsCyclotomicUnion m A) (hB : IsCyclotomicUnion m B) :
    IsCyclotomicUnion m (A ∩ B) := by
  intro s hs x hx
  rw [Finset.mem_inter] at hs ⊢
  exact ⟨hA s hs.1 hx, hB s hs.2 hx⟩

/-- Union of two `4`-cyclotomic unions modulo `m` is a `4`-cyclotomic union. -/
theorem isCyclotomicUnion_union {m : ℕ} {A B : Finset (ZMod m)}
    (hA : IsCyclotomicUnion m A) (hB : IsCyclotomicUnion m B) :
    IsCyclotomicUnion m (A ∪ B) := by
  intro s hs
  rcases Finset.mem_union.mp hs with hsA | hsB
  · exact (hA s hsA).trans Finset.subset_union_left
  · exact (hB s hsB).trans Finset.subset_union_right

/-- Intersection of two `a`-constacyclic codes with defining sets `A, B` has defining set
`A ∪ B`. -/
theorem inf_cyclicCodeOfGenPoly_genPolyOfSet {n : ℕ} (hn : Odd n) (a : GF4ˣ) {α : K}
    (hα : IsConstacyclicRoot n a α) {A B : Finset (ZMod (orderOf a * n))}
    (hA : IsCyclotomicUnion (orderOf a * n) A) (hB : IsCyclotomicUnion (orderOf a * n) B)
    (hAB : IsCyclotomicUnion (orderOf a * n) (A ∪ B)) :
    cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hA) ⊓
        cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hB) =
      cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hAB) := by
  ext y
  simp only [Submodule.mem_inf, mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn a hα, Finset.mem_union]
  exact ⟨fun ⟨h1, h2⟩ s hs ↦ hs.elim (h1 s) (h2 s),
    fun h ↦ ⟨fun s hs ↦ h s (Or.inl hs), fun s hs ↦ h s (Or.inr hs)⟩⟩

private lemma dvd_mod_of_dvd {p q m : GF4[X]} (hpq : p ∣ q) (hpm : p ∣ m) : p ∣ q % m := by
  have hdiv := EuclideanDomain.div_add_mod q m
  have hsub : q - m * (q / m) = q % m := (eq_sub_of_add_eq' hdiv).symm
  rw [← hsub]
  exact dvd_sub hpq (dvd_mul_of_dvd_left hpm _)

/-- Sum of two `a`-constacyclic codes with defining sets `A, B ⊆ Ω_a` has defining set `A ∩ B`. -/
theorem sup_cyclicCodeOfGenPoly_genPolyOfSet {n : ℕ} (hn : Odd n) (a : GF4ˣ) {α : K}
    (hα : IsConstacyclicRoot n a α) {A B : Finset (ZMod (orderOf a * n))}
    (hA_sub : A ⊆ omegaSet n (orderOf a)) (hB_sub : B ⊆ omegaSet n (orderOf a))
    (hA : IsCyclotomicUnion (orderOf a * n) A) (hB : IsCyclotomicUnion (orderOf a * n) B)
    (hAB : IsCyclotomicUnion (orderOf a * n) (A ∩ B)) :
    cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hA) ⊔
        cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hB) =
      cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hAB) := by
  classical
  have : NeZero n := ⟨hn.pos.ne'⟩
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  let hA' := isCyclotomicUnion_sdiff hn a hA hB
  let hB' := isCyclotomicUnion_sdiff hn a hB hA
  let gA := genPolyOfSet hn.pos a hα hA
  let gB := genPolyOfSet hn.pos a hα hB
  let gAB := genPolyOfSet hn.pos a hα hAB
  let p := genPolyOfSet hn.pos a hα hA'
  let q := genPolyOfSet hn.pos a hα hB'
  have hdisj_AB_A : Disjoint (A ∩ B) (A \ B) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hdisj_AB_B : Disjoint (A ∩ B) (B \ A) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hgA_eq : gA = gAB * p := by
    apply Polynomial.map_injective (algebraMap GF4 K) (algebraMap GF4 K).injective
    rw [Polynomial.map_mul, map_genPolyOfSet, map_genPolyOfSet, map_genPolyOfSet,
      ← Finset.prod_union hdisj_AB_A]
    congr 1; ext s; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hgB_eq : gB = gAB * q := by
    apply Polynomial.map_injective (algebraMap GF4 K) (algebraMap GF4 K).injective
    rw [Polynomial.map_mul, map_genPolyOfSet, map_genPolyOfSet, map_genPolyOfSet,
      ← Finset.prod_union hdisj_AB_B]
    congr 1; ext s; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hcop : IsCoprime p q := by
    let d := EuclideanDomain.gcd p q
    have hd_dvd_p : d ∣ p := EuclideanDomain.gcd_dvd_left p q
    have hd_dvd_q : d ∣ q := EuclideanDomain.gcd_dvd_right p q
    have hp_ne : p ≠ 0 := (monic_genPolyOfSet hn.pos a hα hA').ne_zero
    have hd_ne : d ≠ 0 := fun h0 ↦ hp_ne (zero_dvd_iff.mp (h0 ▸ hd_dvd_p))
    have hd_deg : d.natDegree = 0 := by
      by_contra hd_pos
      have hdK_deg : (d.map (algebraMap GF4 K)).natDegree ≠ 0 := by
        rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap GF4 K).injective]
      have hdK_ne : d.map (algebraMap GF4 K) ≠ 0 := fun h0 ↦ hdK_deg (by simp [h0])
      have hdK_deg0 : (d.map (algebraMap GF4 K)).degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hdK_ne]
        intro h0
        exact hdK_deg (WithBot.coe_inj.mp h0)
      have hdK_dvd_p : d.map (algebraMap GF4 K) ∣ ∏ s ∈ A \ B, (X - C (α ^ s.val)) := by
        rw [← map_genPolyOfSet hn.pos a hα hA']
        exact (Polynomial.map_dvd_map' (algebraMap GF4 K)).mpr hd_dvd_p
      have hsplits : (d.map (algebraMap GF4 K)).Splits :=
        Polynomial.Splits.of_dvd (Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _)
          (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).ne_zero hdK_dvd_p
      obtain ⟨β, hβ⟩ := hsplits.exists_eval_eq_zero hdK_deg0
      have hroot_p : (∏ s ∈ A \ B, (X - C (α ^ s.val))).eval β = 0 :=
        Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdK_dvd_p hβ
      have hdK_dvd_q : d.map (algebraMap GF4 K) ∣ ∏ s ∈ B \ A, (X - C (α ^ s.val)) := by
        rw [← map_genPolyOfSet hn.pos a hα hB']
        exact (Polynomial.map_dvd_map' (algebraMap GF4 K)).mpr hd_dvd_q
      have hroot_q : (∏ s ∈ B \ A, (X - C (α ^ s.val))).eval β = 0 :=
        Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdK_dvd_q hβ
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Finset.prod_eq_zero_iff, sub_eq_zero] at hroot_p hroot_q
      obtain ⟨s₁, hs₁, hβ₁⟩ := hroot_p
      obtain ⟨s₂, hs₂, hβ₂⟩ := hroot_q
      have hs_eq : s₁ = s₂ := ZMod.pow_val_injective hα.1 (hβ₁.symm.trans hβ₂)
      rw [Finset.mem_sdiff] at hs₁ hs₂
      exact hs₁.2 (hs_eq ▸ hs₂.1)
    have hc0 : d.coeff 0 ≠ 0 := by
      intro h0
      exact hd_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd_deg, h0, map_zero])
    have hd_unit : IsUnit d := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd_deg]
      exact Polynomial.isUnit_C.mpr (Ne.isUnit hc0)
    have hbez := EuclideanDomain.gcd_eq_gcd_ab p q
    obtain ⟨u_d, hu_d⟩ := hd_unit
    refine ⟨(u_d⁻¹ : GF4[X]ˣ) * EuclideanDomain.gcdA p q,
      (u_d⁻¹ : GF4[X]ˣ) * EuclideanDomain.gcdB p q, ?_⟩
    calc
      ((u_d⁻¹ : GF4[X]ˣ) : GF4[X]) * EuclideanDomain.gcdA p q * p +
          ((u_d⁻¹ : GF4[X]ˣ) : GF4[X]) * EuclideanDomain.gcdB p q * q
          = ((u_d⁻¹ : GF4[X]ˣ) : GF4[X]) * (p * EuclideanDomain.gcdA p q +
              q * EuclideanDomain.gcdB p q) := by ring
      _ = ((u_d⁻¹ : GF4[X]ˣ) : GF4[X]) * d := by rw [← hbez]
      _ = ((u_d⁻¹ : GF4[X]ˣ) : GF4[X]) * (u_d : GF4[X]) := by rw [hu_d]
      _ = 1 := Units.inv_mul u_d
  refine le_antisymm (sup_le ?_ ?_) ?_
  · apply cyclicCodeOfGenPoly_antitone; exact ⟨p, hgA_eq⟩
  · apply cyclicCodeOfGenPoly_antitone; exact ⟨q, hgB_eq⟩
  · intro w hw
    rw [mem_cyclicCodeOfGenPoly] at hw
    obtain ⟨r, hr⟩ := hw
    obtain ⟨u, v, huv⟩ := hcop
    let mXn : GF4[X] := X ^ n - C (a : GF4)
    have hmXn_mon : mXn.Monic := monic_X_pow_sub_C (a : GF4) hn.pos.ne'
    have hmXn_deg : mXn.degree = (n : WithBot ℕ) := degree_X_pow_sub_C hn.pos (a : GF4)
    have hgA_dvd : gA ∣ mXn := genPolyOfSet_dvd_X_pow_sub_C hn.pos a hα hA_sub hA
    have hgB_dvd : gB ∣ mXn := genPolyOfSet_dvd_X_pow_sub_C hn.pos a hα hB_sub hB
    let p₁ := (r * u * gA) % mXn
    let p₂ := (r * v * gB) % mXn
    let w₁ := polyToCodeword n p₁
    let w₂ := polyToCodeword n p₂
    have hp₁_deg : p₁.degree < (n : WithBot ℕ) := by
      rw [← hmXn_deg]; exact Polynomial.degree_mod_lt _ hmXn_mon.ne_zero
    have hp₂_deg : p₂.degree < (n : WithBot ℕ) := by
      rw [← hmXn_deg]; exact Polynomial.degree_mod_lt _ hmXn_mon.ne_zero
    have hw₁_mem : w₁ ∈ cyclicCodeOfGenPoly n gA := by
      rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_degree_lt hp₁_deg]
      exact dvd_mod_of_dvd (dvd_mul_left gA _) hgA_dvd
    have hw₂_mem : w₂ ∈ cyclicCodeOfGenPoly n gB := by
      rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_degree_lt hp₂_deg]
      exact dvd_mod_of_dvd (dvd_mul_left gB _) hgB_dvd
    have hsum_poly : codewordToPoly w = codewordToPoly w₁ + codewordToPoly w₂ := by
      rw [codewordToPoly_polyToCodeword_of_degree_lt hp₁_deg,
        codewordToPoly_polyToCodeword_of_degree_lt hp₂_deg]
      have hcw_eq : codewordToPoly w = r * u * gA + r * v * gB := by
        calc
          codewordToPoly w = r * gAB := by rw [hr]; ring
          _ = r * gAB * (u * p + v * q) := by rw [huv, mul_one]
          _ = r * u * (gAB * p) + r * v * (gAB * q) := by ring
          _ = r * u * gA + r * v * gB := by rw [← hgA_eq, ← hgB_eq]
      have hmod_sum : codewordToPoly w - (p₁ + p₂) =
          mXn * ((r * u * gA) / mXn + (r * v * gB) / mXn) := by
        have h1 := EuclideanDomain.div_add_mod (r * u * gA) mXn
        have h2 := EuclideanDomain.div_add_mod (r * v * gB) mXn
        rw [hcw_eq]
        dsimp only [p₁, p₂]
        calc
          r * u * gA + r * v * gB - (r * u * gA % mXn + r * v * gB % mXn)
              = (r * u * gA - r * u * gA % mXn) + (r * v * gB - r * v * gB % mXn) := by ring
          _ = mXn * (r * u * gA / mXn) + mXn * (r * v * gB / mXn) := by
              rw [← eq_sub_of_add_eq h1, ← eq_sub_of_add_eq h2]
          _ = mXn * (r * u * gA / mXn + r * v * gB / mXn) := by ring
      have hdiff_deg : (codewordToPoly w - (p₁ + p₂)).degree < (n : WithBot ℕ) :=
        lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
          (max_lt (degree_codewordToPoly_lt w)
            (lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hp₁_deg hp₂_deg)))
      have hq0 : (r * u * gA) / mXn + (r * v * gB) / mXn = 0 := by
        by_contra hq_ne
        have hle : (n : WithBot ℕ) ≤ (codewordToPoly w - (p₁ + p₂)).degree := by
          rw [hmod_sum, mul_comm, hmXn_mon.degree_mul, hmXn_deg]
          have hq_nonneg :
              (0 : WithBot ℕ) ≤ ((r * u * gA) / mXn + (r * v * gB) / mXn).degree := by
            rw [Polynomial.degree_eq_natDegree hq_ne]
            exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
          simpa only [zero_add] using add_le_add_left hq_nonneg (n : WithBot ℕ)
        exact not_lt_of_ge hle hdiff_deg
      rw [hq0, mul_zero, sub_eq_zero] at hmod_sum
      exact hmod_sum
    have hw_eq : w = w₁ + w₂ := by
      apply codewordToPoly_injective
      rw [hsum_poly, map_add]
    rw [hw_eq]
    exact Submodule.add_mem_sup hw₁_mem hw₂_mem

omit [Algebra.IsAlgebraic GF4 K] in
/-- Frobenius fourth-power map commutes with polynomial evaluation for polynomials over `𝔽₄`. -/
theorem aeval_pow_four {β : K} (p : GF4[X]) :
    (Polynomial.aeval β p) ^ 4 = Polynomial.aeval (β ^ 4) p := by
  have hchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap GF4 K).injective 2
  have hadd4 : ∀ u v : K, (u + v) ^ 4 = u ^ 4 + v ^ 4 := fun u v ↦ by
    calc (u + v) ^ 4 = ((u + v) ^ 2) ^ 2 := by ring
      _ = (u ^ 2 + v ^ 2) ^ 2 := by rw [add_pow_char]
      _ = u ^ 4 + v ^ 4 := by rw [add_pow_char]; ring
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, hadd4, ih₁, ih₂, map_add]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X,
      mul_pow, ← map_pow, ← pow_mul, mul_comm k 4, pow_mul]
    have hc4 : c ^ 4 = c := by
      rcases gf4_eq_cases c with rfl | rfl | rfl | rfl
      · simp
      · simp
      · calc omega ^ 4 = omega ^ 3 * omega := by ring
          _ = omega := by rw [omega_pow_three, one_mul]
      · calc (omega ^ 2) ^ 4 = (omega ^ 3) ^ 2 * omega ^ 2 := by ring
          _ = omega ^ 2 := by rw [omega_pow_three, one_pow, one_mul]
    rw [hc4, map_mul, aeval_C, map_pow, aeval_X]

omit [Algebra.IsAlgebraic GF4 K] in
/-- Iterated Frobenius `(4 ^ k)`-power commutes with polynomial evaluation for `GF4[X]`. -/
theorem aeval_pow_four_pow {β : K} (p : GF4[X]) (k : ℕ) :
    (Polynomial.aeval β p) ^ (4 ^ k) = Polynomial.aeval (β ^ (4 ^ k)) p := by
  induction k generalizing β with
  | zero => simp
  | succ k ih =>
    calc
      (Polynomial.aeval β p) ^ (4 ^ (k + 1))
          = ((Polynomial.aeval β p) ^ (4 ^ k)) ^ 4 := by rw [pow_succ, pow_mul]
      _ = (Polynomial.aeval (β ^ (4 ^ k)) p) ^ 4 := by rw [ih]
      _ = Polynomial.aeval ((β ^ (4 ^ k)) ^ 4) p := aeval_pow_four p
      _ = Polynomial.aeval (β ^ (4 ^ (k + 1))) p := by rw [← pow_mul, ← pow_succ]

/-- An integer `b` coprime to `m` casts to a unit in `ZMod m`. -/
theorem isUnit_intCast_zmod_of_gcd {m : ℕ} {b : ℤ} (hb : Int.gcd b m = 1) :
    IsUnit (b : ZMod m) := by
  have hcop_abs : Nat.Coprime b.natAbs m := by simpa [Int.gcd] using hb
  have hu_nat : IsUnit (b.natAbs : ZMod m) := (ZMod.isUnit_iff_coprime b.natAbs m).mpr hcop_abs
  rcases Int.natAbs_eq b with hb_eq | hb_eq
  · have hcast : (b : ZMod m) = (b.natAbs : ZMod m) := by
      calc (b : ZMod m) = ((b.natAbs : ℤ) : ZMod m) := congrArg Int.cast hb_eq
        _ = (b.natAbs : ZMod m) := Int.cast_natCast b.natAbs
    rwa [hcast]
  · have hcast : (b : ZMod m) = -(b.natAbs : ZMod m) := by
      calc (b : ZMod m) = ((-(b.natAbs : ℤ) : ℤ) : ZMod m) := congrArg Int.cast hb_eq
        _ = -(b.natAbs : ZMod m) := by rw [Int.cast_neg, Int.cast_natCast]
    rw [hcast]
    exact hu_nat.neg

/-- Any multiplier `μ_b` with `Int.gcd b m = 1` is injective on `ZMod m`. -/
theorem multiplier_injective_of_gcd {m : ℕ} {b : ℤ} (hb : Int.gcd b m = 1) :
    Function.Injective (multiplier m b) := by
  have hu := isUnit_intCast_zmod_of_gcd (m := m) hb
  intro x y hxy
  rw [multiplier_apply, multiplier_apply] at hxy
  exact hu.mul_left_cancel hxy

/-- Explicit monomial equivalence `(Fin n → GF4) ≃ₗ[GF4] (Fin n → GF4)` induced by the
multiplier `μ_b` (`Int.gcd b (orderOf a * n) = 1`), specializing to a pure coordinate
permutation (`u = 1`) when `a = 1`. -/
theorem monomialEquiv_of_multiplier {n : ℕ} (hn : Odd n) (a : GF4ˣ) {b : ℤ}
    (hb : Int.gcd b (orderOf a * n) = 1) :
    ∃ (u : Fin n → GF4ˣ) (e : Fin n ≃ Fin n),
      (a = 1 → u = 1) ∧
      (∀ {L : Type*} [Field L] [Algebra GF4 L] {α : L},
        IsConstacyclicRoot n a α →
        ∀ s ∈ omegaSet n (orderOf a), ∀ x : Fin n → GF4,
          Polynomial.aeval (α ^ s.val)
              (codewordToPoly (TauCeti.monomialEquiv u e x)) =
            Polynomial.aeval (α ^ (multiplier (orderOf a * n) b s).val)
              (codewordToPoly x)) := by
  have hn_pos : 0 < n := hn.pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hgcd_n : Int.gcd b n = 1 := by
    have hcop_tn : Nat.Coprime b.natAbs (orderOf a * n) := by
      change Nat.gcd b.natAbs (orderOf a * n) = 1
      rw [← Int.natAbs_natCast (orderOf a * n)]
      exact hb
    have hcop_n : Nat.Coprime b.natAbs n := hcop_tn.coprime_dvd_right (dvd_mul_left n (orderOf a))
    simpa [Int.gcd] using hcop_n
  have hb_unit : IsUnit (b : ZMod n) := isUnit_intCast_zmod_of_gcd hgcd_n
  obtain ⟨ub, hub⟩ := hb_unit
  let zEquiv : ZMod n ≃ Fin n :=
    { toFun := fun z ↦ ⟨z.val, z.val_lt⟩
      invFun := fun i ↦ (i.1 : ZMod n)
      left_inv := fun z ↦ ZMod.natCast_zmod_val z
      right_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
  let mulUb : ZMod n ≃ ZMod n :=
    { toFun := fun z ↦ (ub : ZMod n) * z
      invFun := fun z ↦ (ub⁻¹ : (ZMod n)ˣ) * z
      left_inv := fun z ↦ by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun z ↦ by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
  let e : Fin n ≃ Fin n := zEquiv.symm.trans (mulUb.trans zEquiv)
  let q : Fin n → ℤ := fun i ↦ (b * (i.1 : ℤ)) / (n : ℤ)
  let u : Fin n → GF4ˣ := fun i ↦ a ^ (q i)
  refine ⟨u, e, ?_, ?_⟩
  · rintro rfl; ext i; simp [u]
  · intro L _ _ α hα s hs x
    have : NeZero (orderOf a * n) := neZero_orderOf_mul hn_pos a
    have hα_ne : α ≠ 0 := hα.1.ne_zero (NeZero.ne (orderOf a * n))
    let αU : Lˣ := Units.mk0 α hα_ne
    have he_val : ∀ i : Fin n, ((e i).1 : ℤ) = (b * (i.1 : ℤ)) % (n : ℤ) := by
      intro i
      have hcast : (((e i).1 : ℕ) : ZMod n) = ((b * (i.1 : ℤ)) % (n : ℤ) : ZMod n) := by
        have h1 : (e i : Fin n).1 = ((ub : ZMod n) * (i.1 : ZMod n)).val := rfl
        have h2 : ((((ub : ZMod n) * (i.1 : ZMod n)).val : ℕ) : ZMod n) =
            (ub : ZMod n) * (i.1 : ZMod n) :=
          ZMod.natCast_zmod_val _
        have h3 : ((ub : ZMod n) * (i.1 : ZMod n)) = (b : ZMod n) * (i.1 : ZMod n) := by rw [hub]
        have h4 : ((b * (i.1 : ℤ)) % (n : ℤ) : ZMod n) = (b : ZMod n) * (i.1 : ZMod n) := by
          have hdiv := Int.mul_ediv_add_emod (b * (i.1 : ℤ)) (n : ℤ)
          have hsub : (b * (i.1 : ℤ)) % (n : ℤ) =
              b * (i.1 : ℤ) - (n : ℤ) * ((b * (i.1 : ℤ)) / (n : ℤ)) :=
            eq_sub_of_add_eq' hdiv
          rw [hsub]
          push_cast
          rw [ZMod.natCast_self, zero_mul, sub_zero]
        rw [h1, h2, h3, h4]
      have hmod_nonneg : 0 ≤ (b * (i.1 : ℤ)) % (n : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hn_pos.ne')
      have hmod_lt : (b * (i.1 : ℤ)) % (n : ℤ) < n :=
        Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hn_pos)
      let m : ℕ := ((b * (i.1 : ℤ)) % (n : ℤ)).toNat
      have hm_lt : m < n := by omega
      have hm_eq : (m : ℤ) = (b * (i.1 : ℤ)) % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
      have hcast_nat : ((e i).1 : ZMod n) = (m : ZMod n) := by
        rw [hcast, ← hm_eq]; simp
      have hval := congrArg ZMod.val hcast_nat
      rw [ZMod.val_natCast_of_lt (e i).isLt, ZMod.val_natCast_of_lt hm_lt] at hval
      omega
    have hdiv_mod : ∀ i : Fin n, b * (i.1 : ℤ) = (n : ℤ) * q i + ((e i).1 : ℤ) := by
      intro i
      rw [he_val i]
      exact (Int.mul_ediv_add_emod (b * (i.1 : ℤ)) (n : ℤ)).symm
    have hpow_z : αU ^ ((multiplier (orderOf a * n) b s).val : ℤ) =
        (αU ^ (s.val : ℤ)) ^ b := by
      have hmod_tn : ((multiplier (orderOf a * n) b s).val : ℤ) ≡ b * (s.val : ℤ)
          [ZMOD ((orderOf a * n : ℕ) : ℤ)] := by
        rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, multiplier_apply]
        ring
      obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod_tn
      have hα_tn : (αU ^ ((orderOf a * n : ℕ) : ℤ) : Lˣ) = 1 := by
        rw [zpow_natCast]
        exact Units.ext hα.1.pow_eq_one
      have hsub : b * (s.val : ℤ) =
          ((multiplier (orderOf a * n) b s).val : ℤ) + ((orderOf a * n : ℕ) : ℤ) * m := by
        omega
      rw [← zpow_mul, mul_comm (s.val : ℤ) b, hsub, zpow_add, zpow_mul, hα_tn, one_zpow, mul_one]
    have hαs_n : (αU ^ (s.val : ℤ)) ^ (n : ℤ) =
        Units.map (algebraMap GF4 L).toMonoidHom a := by
      have h0 := aeval_pow_X_pow_sub_C_eq_zero hn_pos hα hs
      simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h0
      apply Units.ext
      change ((αU ^ (s.val : ℤ)) ^ (n : ℤ) : Lˣ).val = algebraMap GF4 L (a : GF4)
      rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, zpow_natCast, zpow_natCast]
      exact h0
    rw [TauCeti.aeval_codewordToPoly, TauCeti.aeval_codewordToPoly]
    refine (Fintype.sum_equiv e _ _ fun j ↦ ?_).symm
    rw [TauCeti.monomialEquiv_apply, e.symm_apply_apply, map_mul,
      mul_comm (algebraMap GF4 L (u j : GF4)), mul_assoc]
    congr 1
    have hlhs : ((Units.map (algebraMap GF4 L).toMonoidHom (u j) *
          (αU ^ (s.val : ℤ)) ^ ((e j).1 : ℤ) : Lˣ) : L) =
        algebraMap GF4 L (u j : GF4) * (α ^ s.val) ^ (e j).1 := by
      rw [Units.val_mul, Units.coe_map, Units.val_zpow_eq_zpow_val,
        Units.val_zpow_eq_zpow_val, zpow_natCast, zpow_natCast]
      rfl
    have hrhs : (((αU ^ ((multiplier (orderOf a * n) b s).val : ℤ)) ^ (j.1 : ℤ) : Lˣ) : L) =
        (α ^ (multiplier (orderOf a * n) b s).val) ^ j.1 := by
      rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, zpow_natCast, zpow_natCast]
      rfl
    have hterm : ((Units.map (algebraMap GF4 L).toMonoidHom (u j) *
          (αU ^ (s.val : ℤ)) ^ ((e j).1 : ℤ) : Lˣ) : L) =
        (((αU ^ ((multiplier (orderOf a * n) b s).val : ℤ)) ^ (j.1 : ℤ) : Lˣ) : L) := by
      congr 1
      dsimp only [u]
      rw [map_zpow, ← hαs_n, ← zpow_mul (αU ^ (s.val : ℤ)) (n : ℤ) (q j),
        ← zpow_add, ← hdiv_mod j, zpow_mul, ← hpow_z]
    rw [← hlhs, ← hrhs, hterm.symm]

end ConstacyclicCodeAlgebra

/-! ### Theorem `\ref{T:2}`: Properties of quaternary duadic constacyclic codes -/

section DuadicProperties

variable {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]

/-- For a splitting `(X, S₁, S₂)` of `Ω_a`, `S₁ ∪ S₂ = Ω_a \ X`. -/
theorem union_sdiff_eq_sdiff_of_splitting {n : ℕ} {a : GF4ˣ}
    {X S₁ S₂ : Finset (ZMod (orderOf a * n))} {b : ℤ}
    (hsp : IsSplitting n a X S₁ S₂ b) :
    S₁ ∪ S₂ = omegaSet n (orderOf a) \ X := by
  ext s
  simp only [Finset.mem_union, Finset.mem_sdiff]
  rw [← hsp.union_eq, Finset.mem_union, Finset.mem_union]
  have h1 := Finset.disjoint_left.mp hsp.disjoint_XS₁
  have h2 := Finset.disjoint_left.mp hsp.disjoint_XS₂
  tauto

/-- For a splitting `(X, S₁, S₂)` of `Ω_a` given by `μ_b`, `|S₁| = |S₂|` and
`|X| + |S₁| + |S₂| = n`. -/
theorem card_splitting_eq {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    {X S₁ S₂ : Finset (ZMod (orderOf a * n))} {b : ℤ}
    (hsp : IsSplitting n a X S₁ S₂ b) :
    S₁.card = S₂.card ∧ X.card + S₁.card + S₂.card = n := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  refine ⟨?_, ?_⟩
  · rw [← hsp.map_S₁,
      Finset.card_image_of_injective S₁ (multiplier_injective_of_gcd hsp.coprime_mul)]
  · rw [← Finset.card_union_of_disjoint hsp.disjoint_XS₁,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hsp.disjoint_XS₂, hsp.disjoint_S₁S₂⟩),
      hsp.union_eq, card_omegaSet hn.pos a]

private lemma image_X_eq_self_of_splitting {n : ℕ} (hn : Odd n) {a : GF4ˣ}
    {X S₁ S₂ : Finset (ZMod (orderOf a * n))} {b : ℤ}
    (hsp : IsSplitting n a X S₁ S₂ b) :
    X.image (multiplier (orderOf a * n) b) = X := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  have hinj := multiplier_injective_of_gcd hsp.coprime_mul
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injective X hinj])
  intro y hy
  obtain ⟨s, hsX, rfl⟩ := Finset.mem_image.mp hy
  have hmem : multiplier (orderOf a * n) b s ∈
      (cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) b) :=
    Finset.mem_image_of_mem _ (ZMod.self_mem_cyclotomicCoset _ _ _)
  rw [hsp.fix_coset s hsX] at hmem
  exact hsp.isUnion_X s hsX hmem

/-- **Theorem `\ref{T:2}` (Monomial equivalence & odd-like distance equality)**: For a splitting
`(X, S₁, S₂)` of `Ω_a` given by `μ_b`, there exists an explicit monomial equivalence sending `C₁`
to `C₂` and `D₁` to `D₂` (reducing to a permutation equivalence when `a = 1`), and consequently
`d_o(C₁) = d_o(C₂)`. -/
theorem duadicCode_monomialEquiv {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    {X S₁ S₂ : Finset (ZMod (orderOf a * n))} {b : ℤ}
    (hsp : IsSplitting n a X S₁ S₂ b) {α : K} (hα : IsConstacyclicRoot n a α) :
    let hS₁X := isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_X
    let hS₂X := isCyclotomicUnion_union hsp.isUnion_S₂ hsp.isUnion_X
    let C₁ := cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hsp.isUnion_S₁)
    let C₂ := cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hsp.isUnion_S₂)
    let D₁ := cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hS₁X)
    let D₂ := cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hS₂X)
    ∃ (u : Fin n → GF4ˣ) (e : Fin n ≃ Fin n),
      (a = 1 → u = 1) ∧
      C₂.map (TauCeti.monomialEquiv u e : (Fin n → GF4) →ₗ[GF4] (Fin n → GF4)) = C₁ ∧
      D₂.map (TauCeti.monomialEquiv u e : (Fin n → GF4) →ₗ[GF4] (Fin n → GF4)) = D₁ ∧
      (∀ s ∈ X, ∀ x : Fin n → GF4,
        Polynomial.aeval (α ^ s.val)
            (codewordToPoly (TauCeti.monomialEquiv u e x)) =
          Polynomial.aeval (α ^ (multiplier (orderOf a * n) b s).val)
            (codewordToPoly x)) ∧
      oddLikeMinWeight C₁ D₁ = oddLikeMinWeight C₂ D₂ := by
  classical
  intro hS₁X hS₂X C₁ C₂ D₁ D₂
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  obtain ⟨u, e, hu1, haeval⟩ := monomialEquiv_of_multiplier hn a hsp.coprime_mul
  have hX_sub : X ⊆ omegaSet n (orderOf a) := by
    rw [← hsp.union_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hS₁_sub : S₁ ⊆ omegaSet n (orderOf a) := by
    rw [← hsp.union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hS₂_sub : S₂ ⊆ omegaSet n (orderOf a) := by
    rw [← hsp.union_eq]; exact Finset.subset_union_right
  have hmap_iff : ∀ {A₁ A₂ : Finset (ZMod (orderOf a * n))}
      (hA₁ : IsCyclotomicUnion (orderOf a * n) A₁)
      (hA₂ : IsCyclotomicUnion (orderOf a * n) A₂),
      A₁ ⊆ omegaSet n (orderOf a) →
      A₁.image (multiplier (orderOf a * n) b) = A₂ →
      (cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hA₂)).map
          (TauCeti.monomialEquiv u e : (Fin n → GF4) →ₗ[GF4] (Fin n → GF4)) =
        cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hA₁) := by
    intro A₁ A₂ hA₁ hA₂ hA₁_sub himg
    ext y
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn a hα] at hx ⊢
      intro s hsA₁
      rw [haeval hα s (hA₁_sub hsA₁) x]
      exact hx _ (himg ▸ Finset.mem_image_of_mem _ hsA₁)
    · intro hy
      refine ⟨(TauCeti.monomialEquiv u e).symm y, ?_,
        (TauCeti.monomialEquiv u e).apply_symm_apply y⟩
      rw [mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn a hα] at hy ⊢
      intro r hrA₂
      rw [← himg, Finset.mem_image] at hrA₂
      obtain ⟨s, hsA₁, rfl⟩ := hrA₂
      rw [← haeval hα s (hA₁_sub hsA₁)]
      rw [(TauCeti.monomialEquiv u e).apply_symm_apply y]
      exact hy s hsA₁
  have hC_map : C₂.map (TauCeti.monomialEquiv u e : (Fin n → GF4) →ₗ[GF4] (Fin n → GF4)) = C₁ :=
    hmap_iff hsp.isUnion_S₁ hsp.isUnion_S₂ hS₁_sub hsp.map_S₁
  have hS₁X_img : (S₁ ∪ X).image (multiplier (orderOf a * n) b) = S₂ ∪ X := by
    rw [Finset.image_union, hsp.map_S₁, image_X_eq_self_of_splitting hn hsp]
  have hD_map : D₂.map (TauCeti.monomialEquiv u e : (Fin n → GF4) →ₗ[GF4] (Fin n → GF4)) = D₁ :=
    hmap_iff hS₁X hS₂X (Finset.union_subset hS₁_sub hX_sub) hS₁X_img
  refine ⟨u, e, hu1, hC_map, hD_map, fun s hsX x ↦ haeval hα s (hX_sub hsX) x, ?_⟩
  rw [oddLikeMinWeight_def, oddLikeMinWeight_def]
  dsimp only
  apply congrArg sInf
  ext d
  constructor
  · rintro ⟨y, hyC₁, hyD₁, rfl⟩
    let x := (TauCeti.monomialEquiv u e).symm y
    have hxy : TauCeti.monomialEquiv u e x = y := (TauCeti.monomialEquiv u e).apply_symm_apply y
    have hxC₂ : x ∈ C₂ := by
      rw [← hC_map, Submodule.mem_map] at hyC₁
      obtain ⟨x', hx', hx'y⟩ := hyC₁
      exact (TauCeti.monomialEquiv u e).injective (hx'y.trans hxy.symm) ▸ hx'
    have hxD₂ : x ∉ D₂ := fun hxD₂ ↦
      hyD₁ (hD_map ▸ Submodule.mem_map.mpr ⟨x, hxD₂, hxy⟩)
    refine ⟨x, hxC₂, hxD₂, ?_⟩
    rw [← hxy, TauCeti.hammingNorm_monomialEquiv]
  · rintro ⟨x, hxC₂, hxD₂, rfl⟩
    let y := TauCeti.monomialEquiv u e x
    have hyC₁ : y ∈ C₁ := hC_map ▸ Submodule.mem_map.mpr ⟨x, hxC₂, rfl⟩
    have hyD₁ : y ∉ D₁ := by
      intro hyD₁
      rw [← hD_map, Submodule.mem_map] at hyD₁
      obtain ⟨x', hx', hx'y⟩ := hyD₁
      exact hxD₂ ((TauCeti.monomialEquiv u e).injective hx'y ▸ hx')
    exact ⟨y, hyC₁, hyD₁, TauCeti.hammingNorm_monomialEquiv u e x⟩

/-- **Theorem `\ref{T:2}` (Parts 1–5)**: Let `n` be odd, `a ∈ 𝔽₄ˣ`, and `(X, S₁, S₂)` a
splitting of `Ω_a` given by `μ_b`. Let `C₁, C₂` and `D₁, D₂` be the corresponding odd-like
and even-like duadic `a`-constacyclic codes. Then:
1. `C₁` and `C₂` (respectively `D₁` and `D₂`) are monomially equivalent (and permutation
   equivalent when `a = 1`).
2. `dim C_i = (n + |X|) / 2` and `dim D_i = (n - |X|) / 2`.
3. `C₁ + C₂ = 𝔽₄ⁿ` and `D₁ ∩ D₂ = 0`.
4. If `b = -2`, then `D_i^{⊥_h} = C_i` and `(D₁ + D₂)^{⊥_h} = C₁ ∩ C₂`, which has defining
   set `Ω_a \ X`.
5. `d_o(C_i)^2 ≥ d(C₁ ∩ C₂)`. -/
theorem duadicCode_properties {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    {X S₁ S₂ : Finset (ZMod (orderOf a * n))} {b : ℤ}
    (hsp : IsSplitting n a X S₁ S₂ b) {α : K} (hα : IsConstacyclicRoot n a α) :
    let hS₁X := isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_X
    let hS₂X := isCyclotomicUnion_union hsp.isUnion_S₂ hsp.isUnion_X
    let hS₁₂ := isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_S₂
    let C₁ := cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hsp.isUnion_S₁)
    let C₂ := cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hsp.isUnion_S₂)
    let D₁ := cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hS₁X)
    let D₂ := cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hS₂X)
    ((TauCeti.IsMonomialEquivalent C₁ C₂ ∧ TauCeti.IsMonomialEquivalent D₁ D₂) ∧
      (a = 1 → TauCeti.IsPermutationEquivalent C₁ C₂ ∧
        TauCeti.IsPermutationEquivalent D₁ D₂)) ∧
    (Module.finrank GF4 C₁ = (n + X.card) / 2 ∧
      Module.finrank GF4 C₂ = (n + X.card) / 2 ∧
      Module.finrank GF4 D₁ = (n - X.card) / 2 ∧
      Module.finrank GF4 D₂ = (n - X.card) / 2) ∧
    (C₁ ⊔ C₂ = ⊤ ∧ D₁ ⊓ D₂ = ⊥) ∧
    ((b = -2 → hermitianDual D₁ = C₁ ∧ hermitianDual D₂ = C₂ ∧
      hermitianDual (D₁ ⊔ D₂) = C₁ ⊓ C₂) ∧
      C₁ ⊓ C₂ = cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hS₁₂) ∧
      S₁ ∪ S₂ = omegaSet n (orderOf a) \ X) ∧
    ((let _ := Classical.decEq GF4; (C₁ ⊓ C₂ : Set (Fin n → GF4)).hammingMinDist) ≤
        oddLikeMinWeight C₁ D₁ ^ 2 ∧
      (let _ := Classical.decEq GF4; (C₁ ⊓ C₂ : Set (Fin n → GF4)).hammingMinDist) ≤
        oddLikeMinWeight C₂ D₂ ^ 2) := by
  classical
  intro hS₁X hS₂X hS₁₂ C₁ C₂ D₁ D₂
  have : NeZero n := ⟨hn.pos.ne'⟩
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  have hX_sub : X ⊆ omegaSet n (orderOf a) := by
    rw [← hsp.union_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hS₁_sub : S₁ ⊆ omegaSet n (orderOf a) := by
    rw [← hsp.union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hS₂_sub : S₂ ⊆ omegaSet n (orderOf a) := by
    rw [← hsp.union_eq]; exact Finset.subset_union_right
  have hS₁X_sub : S₁ ∪ X ⊆ omegaSet n (orderOf a) := Finset.union_subset hS₁_sub hX_sub
  have hS₂X_sub : S₂ ∪ X ⊆ omegaSet n (orderOf a) := Finset.union_subset hS₂_sub hX_sub
  obtain ⟨u, e, hu1, hC_map, hD_map, haevalX, hdo_eq⟩ :=
    duadicCode_monomialEquiv hn a hsp hα
  have hpart1 :
      (TauCeti.IsMonomialEquivalent C₁ C₂ ∧ TauCeti.IsMonomialEquivalent D₁ D₂) ∧
      (a = 1 → TauCeti.IsPermutationEquivalent C₁ C₂ ∧
        TauCeti.IsPermutationEquivalent D₁ D₂) := by
    refine ⟨⟨(TauCeti.isMonomialEquivalent_iff.mpr ⟨u, e, hC_map⟩).symm,
        (TauCeti.isMonomialEquivalent_iff.mpr ⟨u, e, hD_map⟩).symm⟩, ?_⟩
    intro ha1
    have hu_eq := hu1 ha1
    rw [hu_eq, TauCeti.monomialEquiv_one] at hC_map hD_map
    exact ⟨(TauCeti.isPermutationEquivalent_iff.mpr ⟨e, hC_map⟩).symm,
      (TauCeti.isPermutationEquivalent_iff.mpr ⟨e, hD_map⟩).symm⟩
  obtain ⟨hS₁₂_card, hcard_sum⟩ := card_splitting_eq hn a hsp
  have hpart2 :
      Module.finrank GF4 C₁ = (n + X.card) / 2 ∧
      Module.finrank GF4 C₂ = (n + X.card) / 2 ∧
      Module.finrank GF4 D₁ = (n - X.card) / 2 ∧
      Module.finrank GF4 D₂ = (n - X.card) / 2 := by
    have hC1_dim := finrank_cyclicCodeOfGenPoly_genPolyOfSet hn.pos a hα hS₁_sub hsp.isUnion_S₁
    have hC2_dim := finrank_cyclicCodeOfGenPoly_genPolyOfSet hn.pos a hα hS₂_sub hsp.isUnion_S₂
    have hD1_dim := finrank_cyclicCodeOfGenPoly_genPolyOfSet hn.pos a hα hS₁X_sub hS₁X
    have hD2_dim := finrank_cyclicCodeOfGenPoly_genPolyOfSet hn.pos a hα hS₂X_sub hS₂X
    rw [Finset.card_union_of_disjoint hsp.disjoint_XS₁.symm] at hD1_dim
    rw [Finset.card_union_of_disjoint hsp.disjoint_XS₂.symm] at hD2_dim
    have h2S : X.card + 2 * S₁.card = n := by omega
    have hmul2 : ∀ k : ℕ, 2 * k / 2 = k := fun k ↦ Nat.mul_div_right k (by decide)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hC1_dim, show n + X.card = 2 * (S₁.card + X.card) by omega, hmul2]; omega
    · rw [hC2_dim, show n + X.card = 2 * (S₁.card + X.card) by omega, hmul2]; omega
    · rw [hD1_dim, show n - X.card = 2 * S₁.card by omega, hmul2]; omega
    · rw [hD2_dim, show n - X.card = 2 * S₁.card by omega, hmul2]; omega
  have hpart3 : C₁ ⊔ C₂ = ⊤ ∧ D₁ ⊓ D₂ = ⊥ := by
    refine ⟨?_, ?_⟩
    · have hdisj_inter : IsCyclotomicUnion (orderOf a * n) (S₁ ∩ S₂) :=
        isCyclotomicUnion_inter hsp.isUnion_S₁ hsp.isUnion_S₂
      rw [sup_cyclicCodeOfGenPoly_genPolyOfSet hn a hα hS₁_sub hS₂_sub
        hsp.isUnion_S₁ hsp.isUnion_S₂ hdisj_inter]
      have h_emp : S₁ ∩ S₂ = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hsp.disjoint_S₁S₂
      have hg_one : genPolyOfSet hn.pos a hα hdisj_inter = 1 := by
        apply Polynomial.map_injective (algebraMap GF4 K) (algebraMap GF4 K).injective
        rw [map_genPolyOfSet, h_emp, Finset.prod_empty, Polynomial.map_one]
      rw [hg_one]
      exact Submodule.eq_top_of_finrank_eq (by
        rw [finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C (a := (a : GF4)) (one_dvd _),
          natDegree_one, Nat.sub_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    · have h_union : IsCyclotomicUnion (orderOf a * n) ((S₁ ∪ X) ∪ (S₂ ∪ X)) :=
        isCyclotomicUnion_union hS₁X hS₂X
      rw [inf_cyclicCodeOfGenPoly_genPolyOfSet hn a hα hS₁X hS₂X h_union]
      have h_eq_omega : (S₁ ∪ X) ∪ (S₂ ∪ X) = omegaSet n (orderOf a) := by
        rw [← hsp.union_eq]; ext s; simp only [Finset.mem_union]; tauto
      have hg_all : genPolyOfSet hn.pos a hα h_union = Polynomial.X ^ n - C (a : GF4) := by
        apply Polynomial.map_injective (algebraMap GF4 K) (algebraMap GF4 K).injective
        rw [map_genPolyOfSet, h_eq_omega, map_X_pow_sub_C_eq_prod_omegaSet hn.pos hα]
      rw [hg_all]
      exact Submodule.finrank_eq_zero.mp (by
        rw [finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C (a := (a : GF4)) dvd_rfl,
          natDegree_X_pow_sub_C, Nat.sub_self])
  have hC_inf : C₁ ⊓ C₂ = cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hS₁₂) :=
    inf_cyclicCodeOfGenPoly_genPolyOfSet hn a hα hsp.isUnion_S₁ hsp.isUnion_S₂ hS₁₂
  have hpart4 :
      (b = -2 → hermitianDual D₁ = C₁ ∧ hermitianDual D₂ = C₂ ∧
        hermitianDual (D₁ ⊔ D₂) = C₁ ⊓ C₂) ∧
      C₁ ⊓ C₂ = cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hS₁₂) ∧
      S₁ ∪ S₂ = omegaSet n (orderOf a) \ X := by
    refine ⟨fun hb ↦ ?_, hC_inf, union_sdiff_eq_sdiff_of_splitting hsp⟩
    subst hb
    have hdual_set : ∀ (A B : Finset (ZMod (orderOf a * n))),
        X ∪ A ∪ B = omegaSet n (orderOf a) →
        Disjoint X A → Disjoint X B → Disjoint A B →
        A.image (multiplier (orderOf a * n) (-2)) = B →
        omegaSet n (orderOf a) \ (A ∪ X).image (multiplier (orderOf a * n) (-2)) = A := by
      intro A B hU hXA _ hAB hmap
      rw [Finset.image_union, hmap, image_X_eq_self_of_splitting hn hsp]
      ext s
      simp only [Finset.mem_sdiff, Finset.mem_union, ← hU]
      have h1 := Finset.disjoint_left.mp hXA
      have h2 := Finset.disjoint_left.mp hAB
      tauto
    have hD1_dual : hermitianDual D₁ = C₁ := by
      rw [definingSet_hermitianDual hn a hα hS₁X_sub hS₁X]
      congr 1
      have heq := hdual_set S₁ S₂ hsp.union_eq hsp.disjoint_XS₁ hsp.disjoint_XS₂
        hsp.disjoint_S₁S₂ hsp.map_S₁
      apply Polynomial.map_injective (algebraMap GF4 K) (algebraMap GF4 K).injective
      rw [map_genPolyOfSet, map_genPolyOfSet, heq]
    have hD2_dual : hermitianDual D₂ = C₂ := by
      rw [definingSet_hermitianDual hn a hα hS₂X_sub hS₂X]
      congr 1
      have hU2 : X ∪ S₂ ∪ S₁ = omegaSet n (orderOf a) := by
        rw [← hsp.union_eq]; ext s; simp only [Finset.mem_union]; tauto
      have heq := hdual_set S₂ S₁ hU2 hsp.disjoint_XS₂ hsp.disjoint_XS₁
        hsp.disjoint_S₁S₂.symm hsp.map_S₂
      apply Polynomial.map_injective (algebraMap GF4 K) (algebraMap GF4 K).injective
      rw [map_genPolyOfSet, map_genPolyOfSet, heq]
    refine ⟨hD1_dual, hD2_dual, ?_⟩
    rw [hermitianDual_sup, hD1_dual, hD2_dual]
  have hpart5 :
      (C₁ ⊓ C₂ : Set (Fin n → GF4)).hammingMinDist ≤ oddLikeMinWeight C₁ D₁ ^ 2 ∧
      (C₁ ⊓ C₂ : Set (Fin n → GF4)).hammingMinDist ≤ oddLikeMinWeight C₂ D₂ ^ 2 := by
    have hD1_lt_C1 : D₁ < C₁ := by
      rw [lt_iff_le_and_ne]
      refine ⟨?_, fun heq ↦ ?_⟩
      · apply cyclicCodeOfGenPoly_antitone
        rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet, map_genPolyOfSet,
          ← Finset.prod_sdiff (Finset.subset_union_left : S₁ ⊆ S₁ ∪ X)]
        exact dvd_mul_left _ _
      · have hdim := congrArg (fun M : LinearCode GF4 (Fin n) ↦ Module.finrank GF4 M) heq
        rw [hpart2.2.2.1, hpart2.1] at hdim
        have hX_pos : 0 < X.card := hsp.nonempty_X.card_pos
        omega
    have hnonempty : {d : ℕ | ∃ c ∈ C₁, c ∉ D₁ ∧ hammingNorm c = d}.Nonempty := by
      have hnot_le : ¬ C₁ ≤ D₁ := fun hle ↦ hD1_lt_C1.ne (le_antisymm hD1_lt_C1.le hle)
      obtain ⟨c, hcC, hcD⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
      exact ⟨hammingNorm c, c, hcC, hcD, rfl⟩
    have hu_spec := Nat.sInf_mem hnonempty
    obtain ⟨u_vec, hu_C₁, hu_not_D₁, hu_norm⟩ := hu_spec
    let u' := (TauCeti.monomialEquiv u e).symm u_vec
    have hu'_C₂ : u' ∈ C₂ := by
      change u_vec ∈ cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hsp.isUnion_S₁) at hu_C₁
      rw [← hC_map, Submodule.mem_map] at hu_C₁
      obtain ⟨x, hx, hxu⟩ := hu_C₁
      have heq := (TauCeti.monomialEquiv u e).injective
        (hxu.trans ((TauCeti.monomialEquiv u e).apply_symm_apply u_vec).symm)
      dsimp only [u']; rw [← heq]; exact hx
    have hu'_norm : hammingNorm u' = hammingNorm u_vec := by
      have h := TauCeti.hammingNorm_monomialEquiv u e u'
      rw [(TauCeti.monomialEquiv u e).apply_symm_apply u_vec] at h
      exact h.symm
    have hu_odd : ∃ s₀ ∈ X, Polynomial.aeval (α ^ s₀.val) (codewordToPoly u_vec) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hu_not_D₁
      rw [mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn a hα] at hu_C₁ ⊢
      intro s hs
      rcases Finset.mem_union.mp hs with hs₁ | hsX
      · exact hu_C₁ s hs₁
      · exact hall s hsX
    obtain ⟨s₀, hs₀X, hs₀_ne⟩ := hu_odd
    have hu'_at_s₀ : Polynomial.aeval (α ^ s₀.val) (codewordToPoly u') ≠ 0 := by
      have hs_b_mem :
          multiplier (orderOf a * n) b s₀ ∈ cyclotomicCoset4 (orderOf a * n) s₀ := by
        rw [← hsp.fix_coset s₀ hs₀X]
        exact Finset.mem_image_of_mem _ (ZMod.self_mem_cyclotomicCoset _ _ _)
      rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset] at hs_b_mem
      obtain ⟨k, hk⟩ := hs_b_mem
      have hpow_alpha :
          α ^ (multiplier (orderOf a * n) b s₀).val = (α ^ s₀.val) ^ (4 ^ k) := by
        have hmod : (s₀.val * 4 ^ k) % (orderOf a * n) =
            (multiplier (orderOf a * n) b s₀).val := by
          have hcast : ((s₀.val * 4 ^ k : ℕ) : ZMod (orderOf a * n)) =
              multiplier (orderOf a * n) b s₀ := by
            rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_ofNat]
            exact hk.symm
          have hv := congrArg ZMod.val hcast
          rwa [ZMod.val_natCast] at hv
        have hpow_eq : α ^ ((s₀.val * 4 ^ k) % (orderOf a * n)) = α ^ (s₀.val * 4 ^ k) := by
          conv_rhs => rw [← Nat.mod_add_div (s₀.val * 4 ^ k) (orderOf a * n)]
          rw [pow_add, pow_mul, hα.1.pow_eq_one, one_pow, mul_one]
        rw [← hmod, hpow_eq, pow_mul]
      have hev_u : Polynomial.aeval (α ^ (multiplier (orderOf a * n) b s₀).val)
          (codewordToPoly u') =
          Polynomial.aeval (α ^ s₀.val) (codewordToPoly u_vec) := by
        have h := haevalX s₀ hs₀X u'
        rw [(TauCeti.monomialEquiv u e).apply_symm_apply u_vec] at h
        exact h.symm
      rw [hpow_alpha, ← aeval_pow_four_pow] at hev_u
      intro h0
      rw [h0, zero_pow (pow_ne_zero _ (by decide))] at hev_u
      exact hs₀_ne hev_u.symm
    let mXn : GF4[X] := Polynomial.X ^ n - C (a : GF4)
    have hmXn_mon : mXn.Monic := monic_X_pow_sub_C (a : GF4) hn.pos.ne'
    have hmXn_deg : mXn.degree = (n : WithBot ℕ) := degree_X_pow_sub_C hn.pos (a : GF4)
    let wPoly : GF4[X] := (codewordToPoly u_vec * codewordToPoly u') % mXn
    have hwPoly_deg : wPoly.degree < (n : WithBot ℕ) := by
      rw [← hmXn_deg]; exact Polynomial.degree_mod_lt _ hmXn_mon.ne_zero
    let w := polyToCodeword n wPoly
    have hw_mem : w ∈ C₁ ⊓ C₂ := by
      have hg1_dvd : genPolyOfSet hn.pos a hα hsp.isUnion_S₁ ∣ codewordToPoly u_vec :=
        (mem_cyclicCodeOfGenPoly.mp hu_C₁)
      have hg2_dvd : genPolyOfSet hn.pos a hα hsp.isUnion_S₂ ∣ codewordToPoly u' :=
        (mem_cyclicCodeOfGenPoly.mp hu'_C₂)
      have hg1_mXn : genPolyOfSet hn.pos a hα hsp.isUnion_S₁ ∣ mXn :=
        genPolyOfSet_dvd_X_pow_sub_C hn.pos a hα hS₁_sub hsp.isUnion_S₁
      have hg2_mXn : genPolyOfSet hn.pos a hα hsp.isUnion_S₂ ∣ mXn :=
        genPolyOfSet_dvd_X_pow_sub_C hn.pos a hα hS₂_sub hsp.isUnion_S₂
      refine ⟨?_, ?_⟩
      · change w ∈ cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hsp.isUnion_S₁)
        rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_degree_lt hwPoly_deg]
        exact dvd_mod_of_dvd (dvd_mul_of_dvd_left hg1_dvd _) hg1_mXn
      · change w ∈ cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hsp.isUnion_S₂)
        rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_degree_lt hwPoly_deg]
        exact dvd_mod_of_dvd (dvd_mul_of_dvd_right hg2_dvd _) hg2_mXn
    have hw_ne0 : w ≠ 0 := by
      intro hw0
      have hwPoly0 : wPoly = 0 := by
        have hc := congrArg codewordToPoly hw0
        rwa [codewordToPoly_polyToCodeword_of_degree_lt hwPoly_deg, map_zero] at hc
      have hdiv := EuclideanDomain.div_add_mod (codewordToPoly u_vec * codewordToPoly u') mXn
      change mXn * ((codewordToPoly u_vec * codewordToPoly u') / mXn) + wPoly =
        codewordToPoly u_vec * codewordToPoly u' at hdiv
      have hev_m : Polynomial.aeval (α ^ s₀.val) mXn = 0 := by
        dsimp only [mXn]
        exact aeval_pow_X_pow_sub_C_eq_zero hn.pos hα (hX_sub hs₀X)
      have hev := congrArg (Polynomial.aeval (α ^ s₀.val)) hdiv
      rw [map_add, map_mul, map_mul, hev_m, zero_mul, hwPoly0, map_zero, zero_add] at hev
      exact mul_ne_zero hs₀_ne hu'_at_s₀ hev.symm
    have hw_wt_le : hammingNorm w ≤ oddLikeMinWeight C₁ D₁ ^ 2 := by
      let suppU := Finset.univ.filter fun i : Fin n ↦ u_vec i ≠ 0
      let suppU' := Finset.univ.filter fun j : Fin n ↦ u' j ≠ 0
      let remMonom : Fin n → Fin n → GF4[X] := fun i j ↦
        if i.1 + j.1 < n then C (u_vec i * u' j) * Polynomial.X ^ (i.1 + j.1)
        else C (u_vec i * u' j * (a : GF4)) * Polynomial.X ^ (i.1 + j.1 - n)
      let R : GF4[X] := ∑ p ∈ suppU ×ˢ suppU', remMonom p.1 p.2
      have hrem_deg : ∀ i j : Fin n, (remMonom i j).degree < (n : WithBot ℕ) := by
        intro i j
        dsimp only [remMonom]
        split_ifs with hij
        · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (Nat.cast_lt.mpr hij)
        · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _)
            (Nat.cast_lt.mpr (by have := i.isLt; have := j.isLt; omega))
      have hR_deg : R.degree < (n : WithBot ℕ) := by
        dsimp only [R]
        induction (suppU ×ˢ suppU') using Finset.induction_on with
        | empty => simp
        | insert p s hp ih =>
          rw [Finset.sum_insert hp]
          exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt (hrem_deg p.1 p.2) ih)
      have hcw_eq_sum : ∀ (v : Fin n → GF4) (S : Finset (Fin n)),
          S = Finset.univ.filter (fun i ↦ v i ≠ 0) →
          codewordToPoly v = ∑ i ∈ S, C (v i) * Polynomial.X ^ i.1 := by
        intro v S hS
        rw [TauCeti.codewordToPoly_def]
        change (∑ i : Fin n, Polynomial.monomial i.1 (v i)) = _
        have hzero : ∀ i : Fin n, i ∈ Finset.univ → i ∉ S →
            Polynomial.monomial i.1 (v i) = 0 := by
          intro i _ hiS
          have hv0 : v i = 0 := by
            by_contra hvne; exact hiS (hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvne⟩)
          simp [hv0]
        rw [← Finset.sum_subset (Finset.filter_subset (fun i ↦ v i ≠ 0) Finset.univ)
          (fun i hi hni ↦ hzero i hi (hS ▸ hni)), hS]
        refine Finset.sum_congr rfl fun i _ ↦ (Polynomial.C_mul_X_pow_eq_monomial).symm
      have hprod_sum : codewordToPoly u_vec * codewordToPoly u' =
          ∑ p ∈ suppU ×ˢ suppU',
            C (u_vec p.1 * u' p.2) * Polynomial.X ^ (p.1.1 + p.2.1) := by
        rw [hcw_eq_sum u_vec suppU rfl, hcw_eq_sum u' suppU' rfl, Finset.sum_mul_sum,
          ← Finset.sum_product']
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_mul, pow_add]; ring
      have hdiff_dvd : mXn ∣ codewordToPoly u_vec * codewordToPoly u' - R := by
        rw [hprod_sum, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun p _ ↦ ?_
        dsimp only [remMonom]
        split_ifs with hij
        · simp
        · have hle : n ≤ p.1.1 + p.2.1 := Nat.le_of_not_lt hij
          refine ⟨C (u_vec p.1 * u' p.2) * Polynomial.X ^ (p.1.1 + p.2.1 - n), ?_⟩
          have hpow : (Polynomial.X : GF4[X]) ^ (p.1.1 + p.2.1) =
              (Polynomial.X : GF4[X]) ^ (p.1.1 + p.2.1 - n) * (Polynomial.X : GF4[X]) ^ n := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          dsimp only [mXn]
          simp only [map_mul, hpow]
          ring
      have hwPoly_eq_R : wPoly = R := by
        have hsub_dvd : mXn ∣ wPoly - R := by
          have h1 : codewordToPoly u_vec * codewordToPoly u' - wPoly =
              mXn * ((codewordToPoly u_vec * codewordToPoly u') / mXn) := by
            have hdiv := EuclideanDomain.div_add_mod (codewordToPoly u_vec * codewordToPoly u') mXn
            dsimp only [wPoly]
            exact (eq_sub_of_add_eq hdiv).symm
          have h2 : wPoly - R = (codewordToPoly u_vec * codewordToPoly u' - R) -
              (codewordToPoly u_vec * codewordToPoly u' - wPoly) := by ring
          rw [h2]
          exact dvd_sub hdiff_dvd ⟨_, h1⟩
        obtain ⟨t, ht⟩ := hsub_dvd
        have ht0 : t = 0 := by
          by_contra ht_ne
          have hdeg_le : (n : WithBot ℕ) ≤ (wPoly - R).degree := by
            rw [ht, mul_comm, hmXn_mon.degree_mul, hmXn_deg]
            have ht_nonneg : (0 : WithBot ℕ) ≤ t.degree := by
              rw [Polynomial.degree_eq_natDegree ht_ne]
              exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
            simpa only [zero_add] using add_le_add_left ht_nonneg (n : WithBot ℕ)
          have hdeg_lt : (wPoly - R).degree < (n : WithBot ℕ) :=
            lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hwPoly_deg hR_deg)
          exact not_lt_of_ge hdeg_le hdeg_lt
        rw [ht0, mul_zero] at ht
        exact sub_eq_zero.mp ht
      have hsupp_sub : Finset.univ.filter (fun k : Fin n ↦ w k ≠ 0) ⊆
          (suppU ×ˢ suppU').image (fun p : Fin n × Fin n ↦
            ⟨(p.1.1 + p.2.1) % n, Nat.mod_lt _ hn.pos⟩) := by
        intro k hk
        rw [Finset.mem_filter] at hk
        have hwk : w k = R.coeff k.1 := by
          rw [← hwPoly_eq_R]; rfl
        have hcoeff_sum : R.coeff k.1 = ∑ p ∈ suppU ×ˢ suppU', (remMonom p.1 p.2).coeff k.1 := by
          dsimp only [R]
          simpa only [Polynomial.lcoeff_apply] using
            map_sum (Polynomial.lcoeff GF4 k.1) (fun p ↦ remMonom p.1 p.2) (suppU ×ˢ suppU')
        rw [hwk, hcoeff_sum] at hk
        obtain ⟨p, hp, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk.2
        rw [Finset.mem_image]
        refine ⟨p, hp, Fin.ext ?_⟩
        dsimp only [remMonom] at hp_ne
        split_ifs at hp_ne with hij
        · rw [Polynomial.coeff_C_mul_X_pow] at hp_ne
          split_ifs at hp_ne with hkeq
          · exact (hkeq.trans (Nat.mod_eq_of_lt hij).symm).symm
          · exact False.elim (hp_ne rfl)
        · rw [Polynomial.coeff_C_mul_X_pow] at hp_ne
          split_ifs at hp_ne with hkeq
          · have hlt_n : p.1.1 + p.2.1 - n < n := by
              have := p.1.isLt; have := p.2.isLt; omega
            have hmod : (p.1.1 + p.2.1) % n = p.1.1 + p.2.1 - n := by
              have hle : n ≤ p.1.1 + p.2.1 := Nat.le_of_not_lt hij
              conv_lhs => rw [← Nat.sub_add_cancel hle]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt_n]
            exact (hkeq.trans hmod.symm).symm
          · exact False.elim (hp_ne rfl)
      calc
        hammingNorm w = (Finset.univ.filter fun k : Fin n ↦ w k ≠ 0).card := rfl
        _ ≤ ((suppU ×ˢ suppU').image (fun p : Fin n × Fin n ↦
              ⟨(p.1.1 + p.2.1) % n, Nat.mod_lt _ hn.pos⟩)).card :=
            Finset.card_le_card hsupp_sub
        _ ≤ (suppU ×ˢ suppU').card := Finset.card_image_le
        _ = hammingNorm u_vec * hammingNorm u' := Finset.card_product _ _
        _ = oddLikeMinWeight C₁ D₁ ^ 2 := by
            rw [hu'_norm, hu_norm, ← oddLikeMinWeight_def, sq]
    have hd_le := Set.hammingMinDist_le_hammingNorm (C₁ ⊓ C₂).zero_mem hw_mem hw_ne0
    have hbound1 : (C₁ ⊓ C₂ : Set (Fin n → GF4)).hammingMinDist ≤ oddLikeMinWeight C₁ D₁ ^ 2 :=
      le_trans hd_le hw_wt_le
    exact ⟨hbound1, hdo_eq ▸ hbound1⟩
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩

end DuadicProperties

end Papers.arxiv_2312_06504
