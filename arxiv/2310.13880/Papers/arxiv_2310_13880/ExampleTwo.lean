module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M Krithika, P Vanchinathan, "An Elementary
   Problem in Galois Theory about the Roots of Irreducible Polynomials", arXiv:2310.13880v2,
   https://arxiv.org/abs/2310.13880v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2310_13880.Basic
public import TauCeti.FieldTheory.GaloisGroups.Label

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.Tactic.ComputeDegree
import Papers.arxiv_2310_13880.GroupNormalizers
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.FieldTheory.GaloisGroups.Discriminant.Field
import TauCeti.FieldTheory.GaloisGroups.Quartic.Basic
import TauCeti.FieldTheory.GaloisGroups.Resolvent.Quartic.Basic
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Dihedral
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Example 2: Quartic `D₄` Polynomials over `ℚ`

This module formalizes Example 2 (`lines 102–108`) and the quartic `D₄` cluster argument
(`lines 451–465`) from M. Krithika and P. Vanchinathan, *An Elementary Problem in Galois Theory
about the Roots of Irreducible Polynomials* (`arXiv:2310.13880`): for any integer `t ≥ 4`, the
quartic polynomial `quarticD4Poly t = X ^ 4 - t * X ^ 3 - X ^ 2 + t * X + 1 : ℚ[X]` is
irreducible of degree `4`, satisfies the root symmetry `-α⁻¹ ∈ rootCluster ℚ _ α`, has Galois
group `D₄` (`HasGaloisLabel _ ⟨2, _⟩` and `Gal ≃* DihedralGroup 4`), and has two root clusters
of size `2` (`{α, -α⁻¹}`).

## Main declarations

- `Papers.«arxiv-2310.13880».quarticD4Poly`, `Papers.«arxiv-2310.13880».quarticD4Poly_def`,
  `Papers.«arxiv-2310.13880».monic_quarticD4Poly`,
  `Papers.«arxiv-2310.13880».natDegree_quarticD4Poly`: basic properties of `quarticD4Poly`.
- `Papers.«arxiv-2310.13880».irreducible_quarticD4Poly`: irreducibility over `ℚ` for `t ≥ 4`.
- `Papers.«arxiv-2310.13880».neg_inv_mem_rootCluster_quarticD4Poly`: root symmetry
  `-α⁻¹ ∈ rootCluster ℚ (quarticD4Poly t) α`.
- `Papers.«arxiv-2310.13880».hasGaloisLabel_quarticD4Poly`,
  `Papers.«arxiv-2310.13880».nonempty_mulEquiv_dihedralGroup_quarticD4Poly`: Galois group `4T3` /
  `DihedralGroup 4`.
- `Papers.«arxiv-2310.13880».polyClusterSize_quarticD4Poly`,
  `Papers.«arxiv-2310.13880».polyNumDistinctRootFields_quarticD4Poly`,
  `Papers.«arxiv-2310.13880».rootCluster_quarticD4Poly_eq`: two root clusters of size `2`,
  explicitly `{α, -α⁻¹}`.

## Source correspondence

- `main.tex`:
  - Example 2 (`lines 102–108`) and quartic `D₄` argument (`lines 451–465`).
-/

public section

open Module Polynomial IntermediateField

namespace Papers.arxiv_2310_13880

noncomputable section

section ExampleTwo

/-- The parametrized quartic polynomial `X ^ 4 - t * X ^ 3 - X ^ 2 + t * X + 1 : ℚ[X]`. -/
@[nolint defsWithUnderscore]
def quarticD4Poly (t : ℤ) : ℚ[X] :=
  X ^ 4 - C (t : ℚ) * X ^ 3 - X ^ 2 + C (t : ℚ) * X + 1

/-- Definitional characterization of `quarticD4Poly`. -/
theorem quarticD4Poly_def (t : ℤ) :
    quarticD4Poly t = X ^ 4 - C (t : ℚ) * X ^ 3 - X ^ 2 + C (t : ℚ) * X + 1 := by
  rw [quarticD4Poly]

private def quarticD4PolyInt (t : ℤ) : ℤ[X] :=
  X ^ 4 - C t * X ^ 3 - X ^ 2 + C t * X + 1

private lemma map_quarticD4PolyInt (t : ℤ) :
    (quarticD4PolyInt t).map (Int.castRingHom ℚ) = quarticD4Poly t := by
  simp [quarticD4PolyInt, quarticD4Poly_def]

private lemma quarticD4PolyInt_eq_add (t : ℤ) :
    quarticD4PolyInt t = X ^ 4 + (-C t * X ^ 3 - X ^ 2 + C t * X + 1) := by
  dsimp only [quarticD4PolyInt]
  ring

private lemma monic_quarticD4PolyInt (t : ℤ) : (quarticD4PolyInt t).Monic := by
  rw [quarticD4PolyInt_eq_add]
  refine (monic_X_pow 4).add_of_left ?_
  have hdeg : (-C t * X ^ 3 - X ^ 2 + C t * X + 1 : ℤ[X]).degree ≤ 3 := by compute_degree
  have h4 : (X ^ 4 : ℤ[X]).degree = 4 := degree_X_pow 4
  exact lt_of_le_of_lt hdeg (by rw [h4]; decide)

private lemma natDegree_quarticD4PolyInt (t : ℤ) : (quarticD4PolyInt t).natDegree = 4 := by
  rw [quarticD4PolyInt_eq_add, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow 4
  · have hdeg : (-C t * X ^ 3 - X ^ 2 + C t * X + 1 : ℤ[X]).natDegree ≤ 3 := by compute_degree
    have h4 : (X ^ 4 : ℤ[X]).natDegree = 4 := natDegree_X_pow 4
    omega

/-- `quarticD4Poly t` is monic for every integer `t`. -/
theorem monic_quarticD4Poly (t : ℤ) : (quarticD4Poly t).Monic := by
  rw [← map_quarticD4PolyInt]
  exact (monic_quarticD4PolyInt t).map _

/-- `quarticD4Poly t` has degree `4` for every integer `t`. -/
theorem natDegree_quarticD4Poly (t : ℤ) : (quarticD4Poly t).natDegree = 4 := by
  rw [← map_quarticD4PolyInt, (monic_quarticD4PolyInt t).natDegree_map,
    natDegree_quarticD4PolyInt]

private lemma coeff_quarticD4PolyInt (t : ℤ) :
    (quarticD4PolyInt t).coeff 0 = 1 ∧ (quarticD4PolyInt t).coeff 1 = t ∧
      (quarticD4PolyInt t).coeff 2 = -1 ∧ (quarticD4PolyInt t).coeff 3 = -t := by
  dsimp only [quarticD4PolyInt]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C_mul, coeff_one]
     norm_num)

private lemma irreducible_quarticD4PolyInt {t : ℤ} (ht : 4 ≤ t) :
    Irreducible (quarticD4PolyInt t) := by
  refine Polynomial.Monic.irreducible_of_degree_le_five_of_not_isRoot_of_not_quadratic_dvd
    (monic_quarticD4PolyInt t) (by rw [natDegree_quarticD4PolyInt]; decide) ?_ ?_
  · intro x hx
    rw [IsRoot.def] at hx
    have hev : (quarticD4PolyInt t).eval x = x ^ 4 - t * x ^ 3 - x ^ 2 + t * x + 1 := by
      dsimp only [quarticD4PolyInt]
      simp [eval_sub, eval_add, eval_mul, eval_pow, eval_X]
    rw [hev] at hx
    have hmul : x * (t * x ^ 2 - x ^ 3 + x - t) = 1 := by linear_combination -hx
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by simpa [mul_comm] using hmul) with h1 | h1
    · rw [h1] at hmul
      ring_nf at hmul
      omega
    · rw [h1] at hmul
      ring_nf at hmul
      omega
  · rintro a b ⟨q, hq⟩
    have hm_fac : (X ^ 2 + C a * X + C b : ℤ[X]).Monic := by
      rw [add_assoc]
      refine (monic_X_pow 2).add_of_left ?_
      have h1 : (C a * X + C b : ℤ[X]).degree ≤ 1 := by compute_degree
      exact lt_of_le_of_lt h1 (by rw [degree_X_pow]; decide)
    have hdeg_fac : (X ^ 2 + C a * X + C b : ℤ[X]).natDegree = 2 := by
      rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow 2
      · have h1 : (C a * X + C b : ℤ[X]).natDegree ≤ 1 := by compute_degree
        rw [natDegree_X_pow]
        omega
    have hq_monic : q.Monic := hm_fac.of_mul_monic_left (hq ▸ monic_quarticD4PolyInt t)
    have hdeg_sum : (X ^ 2 + C a * X + C b : ℤ[X]).natDegree + q.natDegree = 4 := by
      have hmul0 : (X ^ 2 + C a * X + C b : ℤ[X]).leadingCoeff * q.leadingCoeff ≠ 0 := by
        rw [hm_fac.leadingCoeff, hq_monic.leadingCoeff, mul_one]
        exact one_ne_zero
      rw [← natDegree_mul' hmul0, ← hq, natDegree_quarticD4PolyInt]
    have hq_deg : q.natDegree = 2 := by omega
    let p : ℤ := q.coeff 1
    let r : ℤ := q.coeff 0
    have hq_eq : q = X ^ 2 + C p * X + C r := by
      have hle := eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le hq_deg.le)
      have hc2 : q.coeff 2 = 1 := by simpa [hq_deg] using hq_monic.coeff_natDegree
      rwa [hc2, C_1, one_mul] at hle
    have hprod : (X ^ 2 + C a * X + C b : ℤ[X]) * (X ^ 2 + C p * X + C r) =
        X ^ 4 + C (a + p) * X ^ 3 + C (b + a * p + r) * X ^ 2 +
          C (a * r + b * p) * X + C (b * r) := by
      simp only [map_add, map_mul]
      ring
    rw [hq_eq, hprod] at hq
    obtain ⟨hc0, hc1, hc2, hc3⟩ := coeff_quarticD4PolyInt t
    have e0 : b * r = 1 := by
      have h := congrArg (fun g : ℤ[X] ↦ g.coeff 0) hq
      rw [hc0] at h
      simp only [coeff_add, coeff_X_pow, coeff_X, coeff_C_mul, coeff_C] at h
      norm_num at h
      exact h.symm
    have e1 : a * r + b * p = t := by
      have h := congrArg (fun g : ℤ[X] ↦ g.coeff 1) hq
      rw [hc1] at h
      simp only [coeff_add, coeff_X_pow, coeff_X, coeff_C_mul, coeff_C] at h
      norm_num at h
      exact h.symm
    have e2 : b + a * p + r = -1 := by
      have h := congrArg (fun g : ℤ[X] ↦ g.coeff 2) hq
      rw [hc2] at h
      simp only [coeff_add, coeff_X_pow, coeff_X, coeff_C_mul, coeff_C] at h
      norm_num at h
      exact h.symm
    have e3 : a + p = -t := by
      have h := congrArg (fun g : ℤ[X] ↦ g.coeff 3) hq
      rw [hc3] at h
      simp only [coeff_add, coeff_X_pow, coeff_X, coeff_C_mul, coeff_C] at h
      norm_num at h
      exact h.symm
    rcases Int.eq_one_or_neg_one_of_mul_eq_one e0 with hb1 | hb1
    · have hr1 : r = 1 := by nlinarith
      rw [hb1, hr1] at e1
      omega
    · have hr1 : r = -1 := by nlinarith
      rw [hb1, hr1] at e2
      have hap : a * p = 1 := by omega
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hap with ha1 | ha1
      · have hp1 : p = 1 := by nlinarith
        omega
      · have hp1 : p = -1 := by nlinarith
        omega

/-- For any integer `t ≥ 4`, `quarticD4Poly t` is irreducible over `ℚ`. -/
theorem irreducible_quarticD4Poly {t : ℤ} (ht : 4 ≤ t) : Irreducible (quarticD4Poly t) := by
  rw [← map_quarticD4PolyInt]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (monic_quarticD4PolyInt t).isPrimitive).mp (irreducible_quarticD4PolyInt ht)

/-- For any root `α` of `quarticD4Poly t` in a field extension `E / ℚ`, we have `α ≠ 0`,
`-α⁻¹ ≠ α`, and `-α⁻¹ ∈ rootCluster ℚ (quarticD4Poly t) α`. -/
theorem neg_inv_mem_rootCluster_quarticD4Poly (t : ℤ) {E : Type*} [Field E] [Algebra ℚ E]
    {α : E} (hα : aeval α (quarticD4Poly t) = 0) :
    α ≠ 0 ∧ -α⁻¹ ≠ α ∧ -α⁻¹ ∈ rootCluster ℚ (quarticD4Poly t) α := by
  have haev : α ^ 4 - (t : E) * α ^ 3 - α ^ 2 + (t : E) * α + 1 = 0 := by
    rw [quarticD4Poly_def] at hα
    simpa [map_add, map_sub, map_mul, map_pow, map_intCast, aeval_X] using hα
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0] at haev
    simp at haev
  have hne : -α⁻¹ ≠ α := by
    intro hneg
    have hsq : α ^ 2 = -1 := by
      have h1 := congrArg (· * α) hneg
      rw [neg_mul, inv_mul_cancel₀ hα0, ← sq] at h1
      exact h1.symm
    have hcub : α ^ 3 = -α := by rw [pow_succ, hsq, neg_one_mul]
    have hfour : α ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]; norm_num
    have hlin : 2 * (t : E) * α + 3 = 0 := by
      rw [hfour, hcub, hsq] at haev
      linear_combination haev
    have hquad : 4 * (t : E) ^ 2 + 9 = 0 := by
      have h2 := congrArg (fun z ↦ z * (2 * (t : E) * α - 3)) hlin
      rw [zero_mul] at h2
      linear_combination -h2 + 4 * (t : E) ^ 2 * hsq
    have hrat : algebraMap ℚ E (4 * (t : ℚ) ^ 2 + 9) = 0 := by
      simpa [map_add, map_mul, map_pow, map_intCast] using hquad
    have hq0 : (4 * (t : ℚ) ^ 2 + 9 : ℚ) = 0 := (algebraMap ℚ E).injective (by simpa using hrat)
    linarith [sq_nonneg (t : ℚ)]
  have hroot_neg : aeval (-α⁻¹) (quarticD4Poly t) = 0 := by
    rw [quarticD4Poly_def]
    simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_one, aeval_X]
    field_simp [hα0]
    linear_combination haev
  have hmem_root : -α⁻¹ ∈ (quarticD4Poly t).rootSet E :=
    (mem_rootSet_of_ne (monic_quarticD4Poly t).ne_zero).mpr hroot_neg
  have hmem_adj : -α⁻¹ ∈ ℚ⟮α⟯ := neg_mem (inv_mem (mem_adjoin_simple_self ℚ α))
  exact ⟨hα0, hne, (mem_rootCluster_iff ℚ).mpr ⟨hmem_root, hmem_adj⟩⟩

private lemma not_isSquare_four_mul_sq_add_nine {t : ℤ} (ht : 3 ≤ t.natAbs) :
    ¬ IsSquare (4 * t ^ 2 + 9 : ℤ) := by
  rintro ⟨k, hk⟩
  have hnat : 4 * t.natAbs ^ 2 + 9 = k.natAbs ^ 2 := by
    have h := congrArg Int.natAbs hk
    have h1 : (4 * t ^ 2 + 9 : ℤ).natAbs = 4 * t.natAbs ^ 2 + 9 := by
      have hnn : (0 : ℤ) ≤ 4 * t ^ 2 + 9 := by positivity
      zify
      rw [abs_of_nonneg hnn]
      simp [sq_abs]
    rw [h1, Int.natAbs_mul, ← sq] at h
    exact h
  have hlt1 : (2 * t.natAbs) ^ 2 < k.natAbs ^ 2 := by nlinarith
  have hlt2 : k.natAbs ^ 2 < (2 * t.natAbs + 1) ^ 2 := by nlinarith
  have hk1 : 2 * t.natAbs < k.natAbs := (Nat.pow_lt_pow_iff_left (by decide)).mp hlt1
  have hk2 : k.natAbs < 2 * t.natAbs + 1 := (Nat.pow_lt_pow_iff_left (by decide)).mp hlt2
  omega

private lemma discr_quarticD4PolyInt (t : ℤ) :
    (quarticD4PolyInt t).discr = (t ^ 2 - 4) ^ 2 * (4 * t ^ 2 + 9) := by
  rw [(monic_quarticD4PolyInt t).discr_of_natDegree_eq_four (natDegree_quarticD4PolyInt t)]
  obtain ⟨c0, c1, c2, c3⟩ := coeff_quarticD4PolyInt t
  rw [c0, c1, c2, c3]
  ring

private lemma not_isSquare_discr_quarticD4Poly {t : ℤ} (ht : 4 ≤ t) :
    ¬ IsSquare (quarticD4Poly t).discr := by
  rw [← map_quarticD4PolyInt, Polynomial.isSquare_discr_map_rat_iff, discr_quarticD4PolyInt]
  rintro ⟨m, hm⟩
  have hrat : (4 * (t : ℚ) ^ 2 + 9 : ℚ) = ((m : ℚ) / ((t : ℚ) ^ 2 - 4)) ^ 2 := by
    have hc : (t : ℚ) ^ 2 - 4 ≠ 0 := by
      have htq : (4 : ℚ) ≤ t := by exact_mod_cast ht
      nlinarith
    have hqm : ((t : ℚ) ^ 2 - 4) ^ 2 * (4 * (t : ℚ) ^ 2 + 9) = (m : ℚ) ^ 2 := by
      exact_mod_cast (hm.trans (sq m).symm)
    field_simp [hc]
    linarith
  have hsq_rat : IsSquare (((4 * t ^ 2 + 9 : ℤ) : ℚ)) := by
    refine ⟨(m : ℚ) / ((t : ℚ) ^ 2 - 4), ?_⟩
    push_cast
    rw [hrat, sq]
  exact not_isSquare_four_mul_sq_add_nine (by omega : 3 ≤ t.natAbs)
    (Rat.isSquare_intCast_iff.mp hsq_rat)

private lemma nat_isSquare_of_even_factorization {n : ℕ} (hn : n ≠ 0)
    (heven : ∀ p : ℕ, p.Prime → Even (n.factorization p)) : IsSquare n := by
  refine ⟨∏ p ∈ n.factorization.support, p ^ (n.factorization p / 2), ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn, Finsupp.prod]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  obtain ⟨k, hk⟩ := heven p hp_prime
  rw [← two_mul] at hk
  rw [hk, Nat.mul_div_right _ two_pos, two_mul, pow_add]

private lemma nat_isSquare_of_isSquare_mul_coprime {a b : ℕ} (hcop : a.Coprime b)
    (hs : IsSquare (a * b)) : IsSquare a ∧ IsSquare b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [Nat.coprime_zero_left] at hcop
    subst hcop
    exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  rcases eq_or_ne b 0 with rfl | hb
  · rw [Nat.coprime_zero_right] at hcop
    subst hcop
    exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩
  obtain ⟨c, hc⟩ := hs
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0] at hc
    simp [ha, hb] at hc
  have hfac : ∀ p : ℕ, p.Prime → Even (a.factorization p) ∧ Even (b.factorization p) := by
    intro p hp
    have hmul : (a * b).factorization p = (c * c).factorization p := by rw [hc]
    rw [Nat.factorization_mul ha hb, Nat.factorization_mul hc0 hc0, Finsupp.add_apply,
      Finsupp.add_apply, ← two_mul] at hmul
    by_cases hpa : p ∣ a
    · have hpb : ¬ p ∣ b := fun hpb ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)
      have hb0 : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpb
      rw [hb0, add_zero] at hmul
      exact ⟨⟨c.factorization p, by omega⟩, ⟨0, by omega⟩⟩
    · have ha0 : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpa
      rw [ha0, zero_add] at hmul
      exact ⟨⟨0, by omega⟩, ⟨c.factorization p, by omega⟩⟩
  exact ⟨nat_isSquare_of_even_factorization ha fun p hp ↦ (hfac p hp).1,
    nat_isSquare_of_even_factorization hb fun p hp ↦ (hfac p hp).2⟩

private lemma not_isSquare_mul_quarticD4Poly_discr_factor {t : ℤ} (ht : 4 ≤ t) :
    ¬ IsSquare ((t ^ 2 - 4) * (4 * t ^ 2 + 9) : ℤ) := by
  rintro ⟨m, hm⟩
  let A : ℕ := (t ^ 2 - 4).natAbs
  let B : ℕ := (4 * t ^ 2 + 9).natAbs
  have hA_eq : (A : ℤ) = t ^ 2 - 4 :=
    Int.natAbs_of_nonneg (by nlinarith)
  have hB_eq : (B : ℤ) = 4 * t ^ 2 + 9 :=
    Int.natAbs_of_nonneg (by positivity)
  have hB_rel : B = 4 * A + 25 := by zify; linarith
  have hAB_sq : IsSquare (A * B) := by
    refine ⟨m.natAbs, ?_⟩
    have h := congrArg Int.natAbs hm
    rw [Int.natAbs_mul, Int.natAbs_mul] at h
    exact h
  let g : ℕ := Nat.gcd A B
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right A (by omega)
  have hB_pos : 0 < B := by omega
  have hg_dvd25 : g ∣ 25 := by
    have h1 : g ∣ 4 * A + 25 := hB_rel ▸ Nat.gcd_dvd_right A B
    have h2 : g ∣ 4 * A := dvd_mul_of_dvd_right (Nat.gcd_dvd_left A B) 4
    exact (Nat.dvd_add_right h2).mp h1
  let A' : ℕ := A / g
  let B' : ℕ := B / g
  have hA_fac : A = g * A' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)).symm
  have hB_fac : B = g * B' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)).symm
  have hcop : A'.Coprime B' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hA'B'_sq : IsSquare (A' * B') := by
    obtain ⟨k, hk⟩ := hAB_sq
    have hdiv : g * g ∣ k * k := ⟨A' * B', by
      calc k * k = A * B := hk.symm
        _ = (g * A') * (g * B') := by rw [← hA_fac, ← hB_fac]
        _ = g * g * (A' * B') := by ring⟩
    have hgk : g ∣ k := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (by simpa [sq] using hdiv)
    obtain ⟨q, rfl⟩ := hgk
    refine ⟨q, ?_⟩
    have hmul : g * g * (A' * B') = g * g * (q * q) := by
      calc g * g * (A' * B') = A * B := by rw [hA_fac, hB_fac]; ring
        _ = (g * q) * (g * q) := hk
        _ = g * g * (q * q) := by ring
    exact Nat.mul_left_cancel (Nat.mul_pos hg_pos hg_pos) hmul
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := nat_isSquare_of_isSquare_mul_coprime hcop hA'B'_sq
  have hdiv25 : g = 1 ∨ g = 5 ∨ g = 25 := by
    have hle : g ≤ 25 := Nat.le_of_dvd (by decide) hg_dvd25
    interval_cases g <;> simp_all
  rcases hdiv25 with hg1 | hg5 | hg25
  · have hB_sq : IsSquare (4 * t ^ 2 + 9 : ℤ) := by
      rw [← hB_eq, hB_fac, hg1, one_mul, hv]
      exact ⟨v, by push_cast; ring⟩
    exact not_isSquare_four_mul_sq_add_nine (by omega) hB_sq
  · have hrel5 : v ^ 2 = 4 * u ^ 2 + 5 := by
      have h1 : g * (v * v) = 4 * (g * (u * u)) + 25 := by
        rw [← hv, ← hu, ← hB_fac, ← hA_fac, hB_rel]
      rw [hg5] at h1
      nlinarith
    have huv : 2 * u ≤ v := by nlinarith
    have hfac5 : (v - 2 * u) * (v + 2 * u) = 5 := by zify [huv]; nlinarith
    have hdvd5 : v + 2 * u ∣ 5 := ⟨v - 2 * u, by linarith⟩
    have hle5 : v + 2 * u ≤ 5 := Nat.le_of_dvd (by decide) hdvd5
    have hge1 : 1 ≤ v - 2 * u := by
      by_contra h0
      have : v - 2 * u = 0 := by omega
      rw [this, zero_mul] at hfac5
      omega
    have hv_le : v ≤ 5 := by omega
    have hu_le : u ≤ 2 := by omega
    have hBt : (4 * t ^ 2 + 9 : ℤ) = 5 * (v : ℤ) ^ 2 := by
      rw [← hB_eq, hB_fac, hg5, hv]
      push_cast
      ring
    interval_cases u <;> interval_cases v <;> simp_all
    nlinarith
  · have hB_sq : IsSquare (4 * t ^ 2 + 9 : ℤ) := by
      rw [← hB_eq, hB_fac, hg25, hv]
      exact ⟨5 * v, by push_cast; ring⟩
    exact not_isSquare_four_mul_sq_add_nine (by omega) hB_sq

private lemma isRoot_neg_two_quarticD4Spec (t : ℤ) :
    (TauCeti.quarticD4Spec.specialize ℚ (quarticD4Poly t)).IsRoot (-2) := by
  rw [TauCeti.quarticD4Spec_specialize, IsRoot.def, quarticD4Poly_def]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]
  norm_num [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

private lemma irreducible_map_discrField_quarticD4Poly {t : ℤ} (ht : 4 ≤ t) :
    Irreducible ((quarticD4Poly t).map
      (algebraMap ℚ (TauCeti.discrField (quarticD4Poly t) (AlgebraicClosure ℚ)))) := by
  classical
  let E := AlgebraicClosure ℚ
  let f : ℚ[X] := quarticD4Poly t
  let K := TauCeti.discrField f E
  have hf_irr : Irreducible f := irreducible_quarticD4Poly ht
  have hf_monic : f.Monic := monic_quarticD4Poly t
  have hf_deg : f.natDegree = 4 := natDegree_quarticD4Poly t
  have hf_notsq : ¬ IsSquare f.discr := not_isSquare_discr_quarticD4Poly ht
  have hf_discr0 : f.discr ≠ 0 :=
    hf_monic.discr_ne_zero_iff.mpr (PerfectField.separable_of_irreducible hf_irr)
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ E f.discr) two_pos
  change Irreducible (f.map (algebraMap ℚ K))
  have : IsSplittingField ℚ K (X ^ 2 - C f.discr) := TauCeti.isSplittingField_discrField hδ
  have : FiniteDimensional ℚ K :=
    Polynomial.IsSplittingField.finiteDimensional K (X ^ 2 - C f.discr)
  have : IsGalois ℚ K := TauCeti.isGalois_discrField (by simp)
  have hK_fin : Module.finrank ℚ K = 2 := TauCeti.finrank_discrField_eq_two hδ hf_notsq
  let c : ℚ := (t : ℚ) ^ 2 - 4
  let D₀ : ℚ := 4 * (t : ℚ) ^ 2 + 9
  have hc0 : c ≠ 0 := by
    have htq : (4 : ℚ) ≤ t := by exact_mod_cast ht
    dsimp [c]
    nlinarith
  have hD₀_pos : 0 < D₀ := by dsimp [D₀]; positivity
  have hD₀_notsq : ¬ IsSquare D₀ := by
    intro hsq
    have hsqZ : IsSquare (4 * t ^ 2 + 9 : ℤ) := Rat.isSquare_intCast_iff.mp (by
      simpa [D₀] using hsq)
    exact not_isSquare_four_mul_sq_add_nine (t := t) (by omega) hsqZ
  have hf_discr_eq : f.discr = c ^ 2 * D₀ := by
    dsimp only [f, c, D₀]
    rw [← map_quarticD4PolyInt, Polynomial.discr_map_of_natDegree_eq _ (by
      rw [natDegree_map_eq_of_injective (RingHom.injective_int _)]), discr_quarticD4PolyInt]
    simp
  have hK_eq_δ : K = ℚ⟮δ⟯ := TauCeti.discrField_eq_adjoin_simple hδ
  let θ₀ : E := algebraMap ℚ E c⁻¹ * δ
  have hθ₀_sq : θ₀ ^ 2 = algebraMap ℚ E D₀ := by
    dsimp only [θ₀]
    rw [mul_pow, hδ, hf_discr_eq, map_mul, map_pow, ← mul_assoc, ← mul_pow, ← map_mul,
      inv_mul_cancel₀ hc0, map_one, one_pow, one_mul]
  have hθ₀_mem : θ₀ ∈ K := by
    rw [hK_eq_δ]
    exact ℚ⟮δ⟯.mul_mem (ℚ⟮δ⟯.algebraMap_mem c⁻¹) (mem_adjoin_simple_self ℚ δ)
  have hδ_mem_θ₀ : δ ∈ ℚ⟮θ₀⟯ := by
    have hδ_eq : δ = algebraMap ℚ E c * θ₀ := by
      dsimp only [θ₀]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
    rw [hδ_eq]
    exact ℚ⟮θ₀⟯.mul_mem (ℚ⟮θ₀⟯.algebraMap_mem c) (mem_adjoin_simple_self ℚ θ₀)
  have hK_eq_θ₀ : K = ℚ⟮θ₀⟯ :=
    le_antisymm (hK_eq_δ ▸ adjoin_simple_le_iff.mpr hδ_mem_θ₀) (adjoin_simple_le_iff.mpr hθ₀_mem)
  let θ : K := ⟨θ₀, hθ₀_mem⟩
  have hθ_sq : θ ^ 2 = algebraMap ℚ K D₀ := by
    apply K.val.injective
    simpa [K.val.map_pow, AlgHom.commutes] using hθ₀_sq
  have hθ_not_rat : ∀ q : ℚ, θ ≠ algebraMap ℚ K q := by
    intro q hq
    have h1 : algebraMap ℚ K (q ^ 2) = algebraMap ℚ K D₀ := by
      rw [map_pow, ← hq, hθ_sq]
    have h2 : q ^ 2 = D₀ := (algebraMap ℚ K).injective h1
    exact hD₀_notsq ⟨q, by rw [← h2, sq]⟩
  have hθ_top : ℚ⟮θ⟯ = ⊤ := by
    apply eq_of_le_of_finrank_le le_top
    rw [IntermediateField.finrank_top', hK_fin]
    have hθ_int : IsIntegral ℚ θ := IsAlgebraic.isIntegral (IsAlgebraic.of_finite ℚ θ)
    rw [IntermediateField.adjoin.finrank hθ_int]
    have hne1 : (minpoly ℚ θ).natDegree ≠ 1 := by
      intro h1
      have hbot : ℚ⟮θ⟯ = ⊥ :=
        IntermediateField.finrank_eq_one_iff.mp
          (by rw [IntermediateField.adjoin.finrank hθ_int, h1])
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp (hbot ▸ mem_adjoin_simple_self ℚ θ)
      exact hθ_not_rat q hq.symm
    have hle2 : (minpoly ℚ θ).natDegree ≤ 2 := by
      have haev : aeval θ (X ^ 2 - C D₀) = 0 := by simp [hθ_sq]
      have hdvd := minpoly.dvd ℚ θ haev
      have hdeg2 := Polynomial.natDegree_le_of_dvd hdvd
        (monic_X_pow_sub_C D₀ two_ne_zero).ne_zero
      simpa [natDegree_X_pow_sub_C] using hdeg2
    have hpos := minpoly.natDegree_pos hθ_int
    omega
  have hK_basis : ∀ x : K, ∃ a b : ℚ, x = algebraMap ℚ K a + algebraMap ℚ K b * θ := by
    let S : Subalgebra ℚ K :=
      { carrier := {x : K | ∃ a b : ℚ, x = algebraMap ℚ K a + algebraMap ℚ K b * θ}
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          refine ⟨a₁ * a₂ + b₁ * b₂ * D₀, a₁ * b₂ + b₁ * a₂, ?_⟩
          simp only [map_add, map_mul]
          calc (algebraMap ℚ K a₁ + algebraMap ℚ K b₁ * θ) *
                (algebraMap ℚ K a₂ + algebraMap ℚ K b₂ * θ)
              = algebraMap ℚ K a₁ * algebraMap ℚ K a₂ +
                  algebraMap ℚ K b₁ * algebraMap ℚ K b₂ * θ ^ 2 +
                  (algebraMap ℚ K a₁ * algebraMap ℚ K b₂ +
                    algebraMap ℚ K b₁ * algebraMap ℚ K a₂) * θ := by ring
            _ = _ := by rw [hθ_sq]
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
          simp only [map_add]
          ring
        algebraMap_mem' := fun r ↦ ⟨r, 0, by simp⟩ }
    have h_adj_top : Algebra.adjoin ℚ ({θ} : Set K) = ⊤ :=
      (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
        (fun x _ ↦ IsAlgebraic.of_finite ℚ x)).mp hθ_top
    have h_le : Algebra.adjoin ℚ ({θ} : Set K) ≤ S :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨0, 1, by simp⟩)
    intro x
    exact h_le (h_adj_top ▸ Algebra.mem_top)
  have hK_unique : ∀ a b : ℚ, algebraMap ℚ K a + algebraMap ℚ K b * θ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb : b = 0
    · subst hb
      simp only [map_zero, zero_mul, add_zero] at hab
      exact ⟨(algebraMap ℚ K).injective (hab.trans (map_zero (algebraMap ℚ K)).symm), rfl⟩
    · exfalso
      apply hθ_not_rat (-a / b)
      have hbK : algebraMap ℚ K b ≠ 0 :=
        (map_zero (algebraMap ℚ K)) ▸ (algebraMap ℚ K).injective.ne hb
      rw [map_div₀, map_neg, eq_div_iff hbK]
      linear_combination hab
  have : Finite (K ≃ₐ[ℚ] K) := Nat.finite_of_card_ne_zero (by
    rw [IsGalois.card_aut_eq_finrank, hK_fin]; decide)
  have hcard_gal : Nat.card (K ≃ₐ[ℚ] K) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hK_fin]
  have hnt_gal : Nontrivial (K ≃ₐ[ℚ] K) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard_gal]; decide)
  obtain ⟨σ, hσ_ne⟩ := exists_ne (1 : K ≃ₐ[ℚ] K)
  have hσ_θ : σ θ = -θ := by
    have hsq_eq : (σ θ) ^ 2 = θ ^ 2 := by
      rw [← map_pow, hθ_sq, σ.commutes]
    have hfac : (σ θ - θ) * (σ θ + θ) = 0 := by linear_combination hsq_eq
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exfalso
      apply hσ_ne
      have hfix : σ θ = θ := sub_eq_zero.mp h0
      apply AlgEquiv.ext
      intro x
      obtain ⟨a, b, rfl⟩ := hK_basis x
      simp [map_add, map_mul, hfix]
    · exact eq_neg_of_add_eq_zero_left h0
  have hσ_fixed : ∀ x : K, σ x = x → ∃ q : ℚ, x = algebraMap ℚ K q := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := hK_basis x
    have h1 : σ (algebraMap ℚ K a + algebraMap ℚ K b * θ) =
        algebraMap ℚ K a - algebraMap ℚ K b * θ := by
      simp [map_add, map_mul, hσ_θ, sub_eq_add_neg]
    rw [h1] at hx
    have h2 : algebraMap ℚ K 0 + algebraMap ℚ K (2 * b) * θ = 0 := by
      simp only [map_zero, zero_add, map_mul, map_ofNat]
      linear_combination -hx
    have hb0 : 2 * b = 0 := (hK_unique 0 (2 * b) h2).2
    have hb : b = 0 := by linarith
    exact ⟨a, by simp [hb]⟩
  by_contra hred
  have hfK_monic : (f.map (algebraMap ℚ K)).Monic := hf_monic.map _
  have hfK_deg : (f.map (algebraMap ℚ K)).natDegree = 4 := by
    rw [hf_monic.natDegree_map, hf_deg]
  have hno_root : ∀ r : K, ¬ (f.map (algebraMap ℚ K)).IsRoot r := by
    intro r hr
    rw [IsRoot.def, eval_map, ← aeval_def] at hr
    have hr_int : IsIntegral ℚ r := ⟨f, hf_monic, hr⟩
    have hmp : minpoly ℚ r = f := (minpoly.eq_of_irreducible_of_monic hf_irr hr hf_monic).symm
    have hle : (minpoly ℚ r).natDegree ≤ Module.finrank ℚ K := by
      rw [← IntermediateField.adjoin.finrank hr_int]
      exact Submodule.finrank_le (ℚ⟮r⟯.toSubmodule)
    rw [hmp, hf_deg, hK_fin] at hle
    omega
  have hex_quad : ∃ p q : K, X ^ 2 + C p * X + C q ∣ f.map (algebraMap ℚ K) := by
    by_contra hnq
    push Not at hnq
    exact hred (Polynomial.Monic.irreducible_of_degree_le_five_of_not_isRoot_of_not_quadratic_dvd
      hfK_monic (by rw [hfK_deg]; decide) hno_root hnq)
  obtain ⟨p, q, hpq_dvd⟩ := hex_quad
  let g₁ : K[X] := X ^ 2 + C p * X + C q
  have hg₁_monic : g₁.Monic := by
    dsimp only [g₁]
    rw [add_assoc]
    refine (monic_X_pow 2).add_of_left ?_
    have h1 : (C p * X + C q : K[X]).degree ≤ 1 := by compute_degree
    exact lt_of_le_of_lt h1 (by rw [degree_X_pow]; decide)
  have hg₁_deg : g₁.natDegree = 2 := by
    dsimp only [g₁]
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 2
    · have h1 : (C p * X + C q : K[X]).natDegree ≤ 1 := by compute_degree
      rw [natDegree_X_pow]
      omega
  have hg₁_irr : Irreducible g₁ := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hg₁_deg]; decide)
      fun r hr ↦ ?_
    exact hno_root r (dvd_iff_isRoot.mp (dvd_trans (dvd_iff_isRoot.mpr hr) hpq_dvd))
  let g₂ : K[X] := g₁.map σ.toRingHom
  have hg₂_monic : g₂.Monic := hg₁_monic.map _
  have hg₂_irr : Irreducible g₂ :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv σ.toRingEquiv).toMulEquiv).mpr hg₁_irr
  have hf_fix : (f.map (algebraMap ℚ K)).map σ.toRingHom = f.map (algebraMap ℚ K) := by
    rw [Polynomial.map_map]
    congr 1
    ext r
    simp
  have hg₂_dvd : g₂ ∣ f.map (algebraMap ℚ K) := by
    rw [← hf_fix]
    exact Polynomial.map_dvd σ.toRingHom hpq_dvd
  have hne_g : g₁ ≠ g₂ := by
    intro heq
    have hp_fix : σ p = p := by
      have h1 := congrArg (fun g : K[X] ↦ g.coeff 1) heq
      simpa [g₁, g₂, coeff_X_pow, coeff_C_mul_X, coeff_C_mul] using h1.symm
    have hq_fix : σ q = q := by
      have h0 := congrArg (fun g : K[X] ↦ g.coeff 0) heq
      simpa [g₁, g₂, coeff_X_pow, coeff_C_mul_X, coeff_C_mul] using h0.symm
    obtain ⟨p₀, hp₀⟩ := hσ_fixed p hp_fix
    obtain ⟨q₀, hq₀⟩ := hσ_fixed q hq_fix
    let g₀ : ℚ[X] := X ^ 2 + C p₀ * X + C q₀
    have hg₀_map : g₀.map (algebraMap ℚ K) = g₁ := by
      simp [g₀, g₁, hp₀, hq₀]
    have hg₀_dvd : g₀ ∣ f := by
      rw [← Polynomial.map_dvd_map' (algebraMap ℚ K), hg₀_map]
      exact hpq_dvd
    have hg₀_deg : g₀.natDegree = 2 := by
      rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective g₀,
        hg₀_map, hg₁_deg]
    obtain ⟨v, hv⟩ := hg₀_dvd
    have hv_deg : v.natDegree = 2 := by
      have hlc : g₀.leadingCoeff * v.leadingCoeff ≠ 0 := by
        intro h0
        rw [← leadingCoeff_mul, ← hv] at h0
        exact hf_monic.ne_zero (leadingCoeff_eq_zero.mp h0)
      have := natDegree_mul' hlc
      rw [← hv, hf_deg, hg₀_deg] at this
      omega
    rcases hf_irr.isUnit_or_isUnit hv with hu | hu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
  have hnot_assoc : ¬ Associated g₁ g₂ := by
    intro hassoc
    exact hne_g (Polynomial.eq_of_monic_of_associated hg₁_monic hg₂_monic hassoc)
  have hcop_g : IsCoprime g₁ g₂ := by
    refine EuclideanDomain.isCoprime_of_dvd (fun h ↦ hg₁_monic.ne_zero h.1)
      fun z hzn _ hzg1 hzg2 ↦ ?_
    rw [mem_nonunits_iff] at hzn
    obtain ⟨u, hu⟩ := hzg1
    obtain ⟨v, hv⟩ := hzg2
    have hu_unit : IsUnit u := (hg₁_irr.isUnit_or_isUnit hu).resolve_left hzn
    have hv_unit : IsUnit v := (hg₂_irr.isUnit_or_isUnit hv).resolve_left hzn
    have ha1 : Associated z g₁ := ⟨hu_unit.unit, hu.symm⟩
    have ha2 : Associated z g₂ := ⟨hv_unit.unit, hv.symm⟩
    exact hnot_assoc (ha1.symm.trans ha2)
  have hmul_dvd : g₁ * g₂ ∣ f.map (algebraMap ℚ K) :=
    hcop_g.mul_dvd hpq_dvd hg₂_dvd
  have hmul_monic : (g₁ * g₂).Monic := hg₁_monic.mul hg₂_monic
  have hmul_deg : (g₁ * g₂).natDegree = 4 := by
    rw [natDegree_mul (hg₁_monic.ne_zero) (hg₂_monic.ne_zero), hg₁_deg,
      hg₁_monic.natDegree_map, hg₁_deg]
  have hfK_eq : f.map (algebraMap ℚ K) = g₁ * g₂ := by
    obtain ⟨w, hw⟩ := hmul_dvd
    have hw_monic : w.Monic := hmul_monic.of_mul_monic_left (hw ▸ hfK_monic)
    have hw_deg : w.natDegree = 0 := by
      have hlc : (g₁ * g₂).leadingCoeff * w.leadingCoeff ≠ 0 := by
        rw [hmul_monic.leadingCoeff, hw_monic.leadingCoeff, mul_one]
        exact one_ne_zero
      have hsum := natDegree_mul' hlc
      rw [← hw, hfK_deg, hmul_deg] at hsum
      omega
    rw [hw, Polynomial.eq_one_of_monic_natDegree_zero hw_monic hw_deg, mul_one]
  obtain ⟨a, b, rfl⟩ := hK_basis p
  obtain ⟨u, v, rfl⟩ := hK_basis q
  have hg₂_eq : g₂ = X ^ 2 + C (algebraMap ℚ K a - algebraMap ℚ K b * θ) * X +
      C (algebraMap ℚ K u - algebraMap ℚ K v * θ) := by
    simp [g₂, g₁, hσ_θ, sub_eq_add_neg]
  have hmul_expand : g₁ * g₂ =
      X ^ 4 + C (algebraMap ℚ K (2 * a)) * X ^ 3 +
        C (algebraMap ℚ K (a ^ 2 + 2 * u - b ^ 2 * D₀)) * X ^ 2 +
        C (algebraMap ℚ K (2 * a * u - 2 * b * v * D₀)) * X +
        C (algebraMap ℚ K (u ^ 2 - v ^ 2 * D₀)) := by
    rw [hg₂_eq]
    dsimp only [g₁]
    have hθ2 : C θ ^ 2 = C (algebraMap ℚ K D₀) := by rw [← C_pow, hθ_sq]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination -(C (algebraMap ℚ K b) * X + C (algebraMap ℚ K v)) ^ 2 * hθ2
  have hfK_expand : f.map (algebraMap ℚ K) =
      X ^ 4 - C (algebraMap ℚ K (t : ℚ)) * X ^ 3 - X ^ 2 +
        C (algebraMap ℚ K (t : ℚ)) * X + 1 := by
    dsimp only [f]
    rw [quarticD4Poly_def]
    simp
  rw [hmul_expand, hfK_expand] at hfK_eq
  have eq3 : 2 * a = -(t : ℚ) := (algebraMap ℚ K).injective <| by
    have h := congrArg (fun g : K[X] ↦ g.coeff 3) hfK_eq
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C_mul, coeff_C, coeff_one] at h
    norm_num at h ⊢
    linear_combination -h
  have eq2 : a ^ 2 + 2 * u - b ^ 2 * D₀ = -1 := (algebraMap ℚ K).injective <| by
    have h := congrArg (fun g : K[X] ↦ g.coeff 2) hfK_eq
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C_mul, coeff_C, coeff_one] at h
    norm_num at h ⊢
    linear_combination -h
  have eq1 : 2 * a * u - 2 * b * v * D₀ = (t : ℚ) := (algebraMap ℚ K).injective <| by
    have h := congrArg (fun g : K[X] ↦ g.coeff 1) hfK_eq
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C_mul, coeff_C, coeff_one] at h
    norm_num at h ⊢
    linear_combination -h
  have eq0 : u ^ 2 - v ^ 2 * D₀ = 1 := (algebraMap ℚ K).injective <| by
    have h := congrArg (fun g : K[X] ↦ g.coeff 0) hfK_eq
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C_mul, coeff_C, coeff_one] at h
    norm_num at h ⊢
    linear_combination -h
  by_cases hv : v = 0
  · rw [hv] at eq0 eq1
    have hu1 : u = 1 ∨ u = -1 := by
      have : (u - 1) * (u + 1) = 0 := by linear_combination eq0
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    rcases hu1 with rfl | rfl
    · have : (t : ℚ) = 0 := by linarith
      have ht0 : t = 0 := by exact_mod_cast this
      omega
    · have hb_sq : (2 * b * D₀) ^ 2 = c * D₀ := by
        have h1 : 4 * b ^ 2 * D₀ = c := by
          dsimp [c]
          linear_combination -4 * eq2 + (2 * a - (t : ℚ)) * eq3
        linear_combination D₀ * h1
      have hsq_rat : IsSquare (((t ^ 2 - 4) * (4 * t ^ 2 + 9) : ℤ) : ℚ) := by
        refine ⟨2 * b * D₀, ?_⟩
        push_cast
        change c * D₀ = (2 * b * D₀) * (2 * b * D₀)
        rw [← sq, hb_sq]
      exact not_isSquare_mul_quarticD4Poly_discr_factor ht (Rat.isSquare_intCast_iff.mp hsq_rat)
  · have hup1 : u + 1 ≠ 0 := by
      intro h0
      have hu1 : u = -1 := eq_neg_of_add_eq_zero_left h0
      rw [hu1] at eq0
      have hv2 : v ^ 2 * D₀ = 0 := by linear_combination -eq0
      rcases mul_eq_zero.mp hv2 with h | h
      · exact hv (sq_eq_zero_iff.mp h)
      · exact hD₀_pos.ne' h
    have hid : (u + 1) * ((4 * u - 1) ^ 2 - D₀) = 0 := by
      have h4b : 4 * b ^ 2 * D₀ = (t : ℚ) ^ 2 + 8 * u + 4 := by
        linear_combination -4 * eq2 + (2 * a - (t : ℚ)) * eq3
      have h2bv : 2 * b * v * D₀ = -(t : ℚ) * (u + 1) := by
        linear_combination -eq1 + u * eq3
      have hv2 : v ^ 2 * D₀ = u ^ 2 - 1 := by linear_combination -eq0
      have hcomb : (4 * b ^ 2 * D₀) * (v ^ 2 * D₀) - (2 * b * v * D₀) ^ 2 = 0 := by ring
      rw [h4b, hv2, h2bv] at hcomb
      dsimp only [D₀]
      linear_combination 2 * hcomb
    rcases mul_eq_zero.mp hid with h | h
    · exact hup1 h
    · have hsq_rat : IsSquare (((4 * t ^ 2 + 9 : ℤ) : ℚ)) := by
        refine ⟨4 * u - 1, ?_⟩
        push_cast
        change D₀ = (4 * u - 1) * (4 * u - 1)
        rw [← sq]
        linarith
      exact not_isSquare_four_mul_sq_add_nine (t := t) (by omega)
        (Rat.isSquare_intCast_iff.mp hsq_rat)

/-- For `t ≥ 4`, `quarticD4Poly t` has Galois label `4T3` (dihedral group of order `8`). -/
theorem hasGaloisLabel_quarticD4Poly {t : ℤ} (ht : 4 ≤ t) :
    TauCeti.HasGaloisLabel (quarticD4Poly t) (⟨2, by simp⟩ : TauCeti.TransitiveGroupIndex 4) := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap ℚ (AlgebraicClosure ℚ) (quarticD4Poly t).discr) two_pos
  exact (TauCeti.hasGaloisLabel_four_two_iff (by simp) (monic_quarticD4Poly t) hδ).mpr
    ⟨irreducible_quarticD4Poly ht, natDegree_quarticD4Poly t,
      not_isSquare_discr_quarticD4Poly ht, ⟨-2, isRoot_neg_two_quarticD4Spec t⟩,
      irreducible_map_discrField_quarticD4Poly ht⟩

/-- For `t ≥ 4`, `(quarticD4Poly t).Gal` is isomorphic to `DihedralGroup 4`. -/
theorem nonempty_mulEquiv_dihedralGroup_quarticD4Poly {t : ℤ} (ht : 4 ≤ t) :
    Nonempty ((quarticD4Poly t).Gal ≃* DihedralGroup 4) := by
  have hlbl := hasGaloisLabel_quarticD4Poly ht
  obtain ⟨e⟩ := Polynomial.nonempty_rootSet_equiv_fin hlbl.separable
    (SplittingField.splits (quarticD4Poly t))
  let e4 : (quarticD4Poly t).rootSet (quarticD4Poly t).SplittingField ≃ Fin 4 :=
    e.trans (finCongr (natDegree_quarticD4Poly t))
  have htgl := hlbl.transitiveGroupLabel e4
  obtain ⟨φ⟩ := htgl.nonempty_mulEquiv_dihedralGroup_four_two
  have : Fact ((quarticD4Poly t).map (algebraMap ℚ (quarticD4Poly t).SplittingField)).Splits :=
    ⟨SplittingField.splits _⟩
  let ψ₀ : (quarticD4Poly t).Gal ≃*
      (Polynomial.Gal.galActionHom (quarticD4Poly t) (quarticD4Poly t).SplittingField).range :=
    MulEquiv.ofBijective
      ((Polynomial.Gal.galActionHom (quarticD4Poly t)
        (quarticD4Poly t).SplittingField).rangeRestrict)
      ⟨fun a b hab ↦ Polynomial.Gal.galActionHom_injective _ _ (congrArg Subtype.val hab),
        fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let ψ₁ := MulEquiv.subgroupMap e4.permCongrHom
    (Polynomial.Gal.galActionHom (quarticD4Poly t) (quarticD4Poly t).SplittingField).range
  exact ⟨(ψ₀.trans ψ₁).trans φ⟩

/-- For `t ≥ 4`, `polyClusterSize ℚ (quarticD4Poly t) = 2`. -/
theorem polyClusterSize_quarticD4Poly {t : ℤ} (ht : 4 ≤ t) :
    polyClusterSize ℚ (quarticD4Poly t) = 2 :=
  polyClusterSize_eq_two_of_mulEquiv_dihedralGroup_four (irreducible_quarticD4Poly ht)
    (PerfectField.separable_of_irreducible (irreducible_quarticD4Poly ht))
    (natDegree_quarticD4Poly t) (nonempty_mulEquiv_dihedralGroup_quarticD4Poly ht)

/-- For `t ≥ 4`, `polyNumDistinctRootFields ℚ (quarticD4Poly t) = 2`. -/
theorem polyNumDistinctRootFields_quarticD4Poly {t : ℤ} (ht : 4 ≤ t) :
    polyNumDistinctRootFields ℚ (quarticD4Poly t) = 2 := by
  have hm := polyClusterSize_mul_polyNumDistinctRootFields (irreducible_quarticD4Poly ht)
  rw [polyClusterSize_quarticD4Poly ht, natDegree_quarticD4Poly t] at hm
  omega

/-- For `t ≥ 4` and any root `α` of `quarticD4Poly t` in a splitting field `E / ℚ`,
`rootCluster ℚ (quarticD4Poly t) α = {α, -α⁻¹}`. -/
theorem rootCluster_quarticD4Poly_eq {t : ℤ} (ht : 4 ≤ t) {E : Type*} [Field E] [Algebra ℚ E]
    (hspl : ((quarticD4Poly t).map (algebraMap ℚ E)).Splits) {α : E}
    (hα : aeval α (quarticD4Poly t) = 0) :
    rootCluster ℚ (quarticD4Poly t) α = {α, -α⁻¹} := by
  obtain ⟨_, hne, hmem⟩ := neg_inv_mem_rootCluster_quarticD4Poly t hα
  have hself : α ∈ rootCluster ℚ (quarticD4Poly t) α :=
    self_mem_rootCluster ℚ (monic_quarticD4Poly t).ne_zero hα
  have hsub : {α, -α⁻¹} ⊆ rootCluster ℚ (quarticD4Poly t) α := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hself
    · rw [Set.mem_singleton_iff.mp hx]
      exact hmem
  have hcard_cl : (rootCluster ℚ (quarticD4Poly t) α).ncard = 2 := by
    rw [← rootClusterSize_def, rootClusterSize_eq_polyClusterSize_of_splits
        (irreducible_quarticD4Poly ht) hspl
        ((mem_rootSet_of_ne (monic_quarticD4Poly t).ne_zero).mpr hα),
      polyClusterSize_quarticD4Poly ht]
  have hcard_pair : ({α, -α⁻¹} : Set E).ncard = 2 := Set.ncard_pair hne.symm
  exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hcard_cl, hcard_pair])
    (rootCluster_finite ℚ (quarticD4Poly t) α)).symm

end ExampleTwo

end

end Papers.arxiv_2310_13880
