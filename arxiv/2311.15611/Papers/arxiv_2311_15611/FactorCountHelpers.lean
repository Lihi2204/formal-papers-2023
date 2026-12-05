module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, Rishu Garg, "Some
   factorization results on polynomials having integer coefficients", arXiv:2311.15611,
   https://arxiv.org/abs/2311.15611, DOI: https://doi.org/10.1080/00927872.2023.2301530.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.RootLocation
public import PaperLib.Dynamics.Polynomial.EventualStability

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Factor Count Helpers, Weintraub's Criterion, and Non-Monic Perron

Shared polynomial factorization infrastructure over $\mathbb{Z}[X]$ and $\mathbb{Q}[X]$,
complex root-norm product bounds, Weintraub's generalized Eisenstein factorization criterion, and
the non-monic extension of Perron's irreducibility criterion. All declarations are isolated inside
`Papers.arxiv_2311_15611`.

## Main declarations

- `isUnit_int_poly_iff`, `one_le_natDegree_of_isPrimitive_of_not_isUnit`,
  `one_le_natDegree_of_isPrimitive_of_irreducible_dvd`,
  `irreducible_of_isPrimitive_of_irredFactorCount_le_one`,
  `irredFactorCount_eq_map_rat_of_isPrimitive`,
  `irreducible_of_isPrimitive_of_min_natDegree_eq_zero`,
  `irreducible_of_isPrimitive_of_min_natDegree_le_one`,
  `factors_prod_eq_or_neg`, `abs_coeff_zero_factors`,
  `abs_leadingCoeff_factors`, `natDegree_factors`:
  unit, degree, and `Polynomial.irredFactorCount` helpers for primitive integer polynomials.
- `rescaledDiv`, `rescaledDiv_def`, `coeff_rescaledDiv_of_lt`, `coeff_rescaledDiv_self`,
  `coeff_rescaledDiv_of_gt`, `natDegree_rescaledDiv_le`, `rescaledDiv_ne_zero`,
  `map_rat_rescaledDiv`, `irredFactorCount_primPart_rescaledDiv_eq_of_isPrimitive`,
  `abs_primPart_coeff_le`, `abs_primPart_leadingCoeff_le`:
  integral rescaling $g(X) = b^{m - 1} f(X / b)$ when $b \mid a_m$, rational identification,
  factor-count preservation via `Polynomial.primPart`, and coefficient magnitude bounds.
- `abs_coeff_zero_eq_leadingCoeff_mul_prod_roots`,
  `abs_leadingCoeff_mul_pow_lt_abs_coeff_zero`, `abs_coeff_zero_lt_abs_leadingCoeff_mul_pow`:
  complex root-norm product identities and strict annulus bounds for nonzero
  $g \in \mathbb{Z}[X]$.
- `weintraub_factor_natDegree_le`, `weintraub_witness_irreducible_k_one`:
  Weintraub's factorization degree bound and irreducibility criteria with concrete $k_0 = 1$
  witness.
- `irreducible_of_nonmonic_perron`, `nonmonic_perron_witness_irreducible`:
  non-monic Perron irreducibility criterion via `rescaledDiv` and concrete witness.

## Source correspondence

Read against `arXiv:2311.15611v1` (`JSRG-2023v1.tex`):
- Section 1, `\label{th:A}` (lines 91–93): `weintraub_factor_natDegree_le` and
  `weintraub_witness_irreducible_k_one`.
- Section 1, `\label{th:B}` (lines 100–117): `irreducible_of_nonmonic_perron` and
  `nonmonic_perron_witness_irreducible`.
- Shared factorization, rescaling, and root-product lemmas used in Sections 2–3:
  `one_le_natDegree_of_isPrimitive_of_irreducible_dvd`,
  `irreducible_of_isPrimitive_of_irredFactorCount_le_one`,
  `irredFactorCount_eq_map_rat_of_isPrimitive`, `rescaledDiv`,
  `irredFactorCount_primPart_rescaledDiv_eq_of_isPrimitive`,
  `abs_primPart_coeff_le`, and the complex root-norm product bounds.
-/

@[expose] public section

namespace Papers.arxiv_2311_15611

open Polynomial

section PrimitiveFactorHelpers

/-- A polynomial in $\mathbb{Z}[X]$ is a unit if and only if it equals $1$ or $-1$. -/
theorem isUnit_int_poly_iff {u : ℤ[X]} : IsUnit u ↔ u = 1 ∨ u = -1 := by
  rw [Polynomial.isUnit_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases Int.isUnit_iff.mp hr with rfl | rfl
    · exact Or.inl (map_one C)
    · exact Or.inr (by simp)
  · rintro (rfl | rfl)
    · exact ⟨1, isUnit_one, map_one C⟩
    · exact ⟨-1, isUnit_neg_one, by simp⟩

/-- A primitive non-unit integer polynomial has degree at least $1$. -/
theorem one_le_natDegree_of_isPrimitive_of_not_isUnit {f : ℤ[X]} (hf : f.IsPrimitive)
    (hnu : ¬ IsUnit f) : 1 ≤ f.natDegree := by
  by_contra! hlt
  have hdeg0 : f.natDegree = 0 := Nat.lt_one_iff.mp hlt
  have hfC : C (f.coeff 0) = f := (eq_C_of_natDegree_eq_zero hdeg0).symm
  have hu : IsUnit (f.coeff 0) :=
    isPrimitive_iff_isUnit_of_C_dvd.mp hf (f.coeff 0) (by rw [hfC])
  exact hnu (hfC ▸ isUnit_C.mpr hu)

/-- Any irreducible divisor in $\mathbb{Z}[X]$ of a primitive integer polynomial has degree at
least $1$. -/
theorem one_le_natDegree_of_isPrimitive_of_irreducible_dvd {f g : ℤ[X]} (hf : f.IsPrimitive)
    (hg : Irreducible g) (hdvd : g ∣ f) : 1 ≤ g.natDegree :=
  one_le_natDegree_of_isPrimitive_of_not_isUnit (isPrimitive_of_dvd hf hdvd) hg.not_isUnit

/-- A primitive non-unit integer polynomial with at most one irreducible factor in $\mathbb{Z}[X]$
is irreducible. -/
theorem irreducible_of_isPrimitive_of_irredFactorCount_le_one {f : ℤ[X]} (hf : f.IsPrimitive)
    (hnu : ¬ IsUnit f) (hle : f.irredFactorCount ≤ 1) : Irreducible f := by
  classical
  set s := UniqueFactorizationMonoid.factors f
  have hprod : Associated s.prod f := UniqueFactorizationMonoid.factors_prod hf.ne_zero
  have hs0 : s ≠ 0 := by
    intro hs_empty
    rw [hs_empty, Multiset.prod_zero] at hprod
    exact hnu (hprod.isUnit_iff.mp isUnit_one)
  have hcard_pos : 0 < s.card := Multiset.card_pos.mpr hs0
  rw [irredFactorCount_def] at hle
  have hcard_one : s.card = 1 := le_antisymm hle hcard_pos
  obtain ⟨g, hg⟩ := Multiset.card_eq_one.mp hcard_one
  have hmem : g ∈ s := hg ▸ Multiset.mem_singleton_self g
  have hgirr : Irreducible g := UniqueFactorizationMonoid.irreducible_of_factor g hmem
  have hgf : Associated g f := by simpa [s, hg] using hprod
  exact hgf.irreducible hgirr

/-- A primitive integer polynomial has the same number of irreducible factors (with multiplicity)
in $\mathbb{Z}[X]$ and in $\mathbb{Q}[X]$. -/
theorem irredFactorCount_eq_map_rat_of_isPrimitive {f : ℤ[X]} (hf : f.IsPrimitive) :
    f.irredFactorCount = (f.map (Int.castRingHom ℚ)).irredFactorCount := by
  classical
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  set s := UniqueFactorizationMonoid.factors f
  have hprod : Associated s.prod f := UniqueFactorizationMonoid.factors_prod hf.ne_zero
  have hirr_map : ∀ q ∈ s.map (Polynomial.map φ), Irreducible q := by
    intro q hq
    rcases Multiset.mem_map.mp hq with ⟨g, hg, rfl⟩
    have hgirr : Irreducible g := UniqueFactorizationMonoid.irreducible_of_factor g hg
    have hg_prim : g.IsPrimitive :=
      isPrimitive_of_dvd hf ((Multiset.dvd_prod hg).trans hprod.dvd)
    exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hg_prim).mp hgirr
  have hprod_map : Associated (s.map (Polynomial.map φ)).prod (f.map φ) := by
    rw [← Polynomial.map_multiset_prod]
    exact hprod.map (mapRingHom φ).toMonoidHom
  have hrel : Multiset.Rel Associated
      (UniqueFactorizationMonoid.factors (f.map φ)) (s.map (Polynomial.map φ)) :=
    UniqueFactorizationMonoid.factors_unique
      UniqueFactorizationMonoid.irreducible_of_factor hirr_map
      ((UniqueFactorizationMonoid.factors_prod
        ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hf.ne_zero)).trans hprod_map.symm)
  rw [irredFactorCount_def, irredFactorCount_def]
  simpa using (Multiset.card_eq_card_of_rel hrel).symm

/-- If every factorization $f = g h$ of a primitive non-unit $f \in \mathbb{Z}[X]$ satisfies
$\min(\deg g, \deg h) = 0$, then $f$ is irreducible in $\mathbb{Z}[X]$. -/
theorem irreducible_of_isPrimitive_of_min_natDegree_eq_zero {f : ℤ[X]} (hf : f.IsPrimitive)
    (hnu : ¬ IsUnit f) (hmin : ∀ g h : ℤ[X], f = g * h → min g.natDegree h.natDegree = 0) :
    Irreducible f := by
  refine irreducible_iff.mpr ⟨hnu, fun g h hmul ↦ ?_⟩
  have h0 := hmin g h hmul
  rcases min_eq_iff.mp h0 with ⟨hg0, _⟩ | ⟨hh0, _⟩
  · left
    have hgp : g.IsPrimitive := isPrimitive_of_dvd hf ⟨h, hmul⟩
    by_contra hg_nu
    have hge := one_le_natDegree_of_isPrimitive_of_not_isUnit hgp hg_nu
    omega
  · right
    have hhp : h.IsPrimitive := isPrimitive_of_dvd hf ⟨g, by rw [hmul, mul_comm]⟩
    by_contra hh_nu
    have hge := one_le_natDegree_of_isPrimitive_of_not_isUnit hhp hh_nu
    omega

/-- If a primitive non-unit $f \in \mathbb{Z}[X]$ has no rational root and every factorization
$f = g h$ satisfies $\min(\deg g, \deg h) \le 1$, then $f$ is irreducible in $\mathbb{Z}[X]$. -/
theorem irreducible_of_isPrimitive_of_min_natDegree_le_one {f : ℤ[X]} (hf : f.IsPrimitive)
    (hnu : ¬ IsUnit f) (hnoroot : ¬ ∃ q : ℚ, aeval q f = 0)
    (hmin : ∀ g h : ℤ[X], f = g * h → min g.natDegree h.natDegree ≤ 1) : Irreducible f := by
  refine irreducible_iff.mpr ⟨hnu, fun g h hmul ↦ ?_⟩
  have h1 := hmin g h hmul
  have no_deg_one : ∀ u : ℤ[X], u ∣ f → u.natDegree ≠ 1 := by
    intro u hu hdeg1
    have hu_eq := eq_X_add_C_of_natDegree_le_one hdeg1.le
    have hu1 : (u.coeff 1 : ℚ) ≠ 0 := by
      have hpos : 0 < u.natDegree := hdeg1 ▸ Nat.one_pos
      have hlc : u.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hpos)
      rw [leadingCoeff, hdeg1] at hlc
      exact Int.cast_ne_zero.mpr hlc
    let q : ℚ := -(u.coeff 0 : ℚ) / (u.coeff 1 : ℚ)
    have hqu : aeval q u = 0 := by
      conv_lhs => rw [hu_eq]
      rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, eq_intCast, eq_intCast]
      simp only [q]
      field_simp [hu1]
      ring
    obtain ⟨v, hv⟩ := hu
    exact hnoroot ⟨q, by rw [hv, aeval_mul, hqu, zero_mul]⟩
  rcases min_le_iff.mp h1 with hg1 | hh1
  · left
    have hg_ne1 : g.natDegree ≠ 1 := no_deg_one g ⟨h, hmul⟩
    have hgp : g.IsPrimitive := isPrimitive_of_dvd hf ⟨h, hmul⟩
    by_contra hg_nu
    have hge := one_le_natDegree_of_isPrimitive_of_not_isUnit hgp hg_nu
    omega
  · right
    have hh_ne1 : h.natDegree ≠ 1 := no_deg_one h ⟨g, by rw [hmul, mul_comm]⟩
    have hhp : h.IsPrimitive := isPrimitive_of_dvd hf ⟨g, by rw [hmul, mul_comm]⟩
    by_contra hh_nu
    have hge := one_le_natDegree_of_isPrimitive_of_not_isUnit hhp hh_nu
    omega

/-- In $\mathbb{Z}[X]$, the product of `UniqueFactorizationMonoid.factors f` equals `f` or `-f`
whenever `f ≠ 0`. -/
theorem factors_prod_eq_or_neg {f : ℤ[X]} (hf : f ≠ 0) :
    (UniqueFactorizationMonoid.factors f).prod = f ∨
      (UniqueFactorizationMonoid.factors f).prod = -f := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hf
  rcases isUnit_int_poly_iff.mp u.isUnit with hu1 | hu1
  · left; simpa [hu1] using hu
  · right
    conv_rhs => rw [← hu, hu1]
    ring

/-- For nonzero $f \in \mathbb{Z}[X]$, $|f(0)|$ is the product of $|g(0)|$ over the irreducible
factors $g$ of $f$. -/
theorem abs_coeff_zero_factors {f : ℤ[X]} (hf : f ≠ 0) :
    |f.coeff 0| = ((UniqueFactorizationMonoid.factors f).map fun g ↦ |g.coeff 0|).prod := by
  have heval : ∀ s : Multiset (ℤ[X]), |s.prod.coeff 0| = (s.map fun g ↦ |g.coeff 0|).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      rw [Multiset.prod_cons, mul_coeff_zero, abs_mul, Multiset.map_cons, Multiset.prod_cons, ih]
  rcases factors_prod_eq_or_neg hf with h | h <;> rw [← heval]
  · rw [h]
  · rw [h, coeff_neg, abs_neg]

/-- For nonzero $f \in \mathbb{Z}[X]$, $|\mathrm{lc}(f)|$ is the product of $|\mathrm{lc}(g)|$
over the irreducible factors $g$ of $f$. -/
theorem abs_leadingCoeff_factors {f : ℤ[X]} (hf : f ≠ 0) :
    |f.leadingCoeff| =
      ((UniqueFactorizationMonoid.factors f).map fun g ↦ |g.leadingCoeff|).prod := by
  have hlead : ∀ s : Multiset (ℤ[X]),
      |s.prod.leadingCoeff| = (s.map fun g ↦ |g.leadingCoeff|).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      rw [Multiset.prod_cons, leadingCoeff_mul, abs_mul, Multiset.map_cons, Multiset.prod_cons, ih]
  rcases factors_prod_eq_or_neg hf with h | h <;> rw [← hlead]
  · rw [h]
  · rw [h, leadingCoeff_neg, abs_neg]

/-- For nonzero $f \in \mathbb{Z}[X]$, $\deg f$ is the sum of $\deg g$ over the irreducible
factors $g$ of $f$. -/
theorem natDegree_factors {f : ℤ[X]} (hf : f ≠ 0) :
    f.natDegree = ((UniqueFactorizationMonoid.factors f).map natDegree).sum := by
  have hzero : (0 : ℤ[X]) ∉ UniqueFactorizationMonoid.factors f := fun h0 ↦
    (UniqueFactorizationMonoid.irreducible_of_factor 0 h0).ne_zero rfl
  rw [← natDegree_multiset_prod _ hzero]
  rcases factors_prod_eq_or_neg hf with h | h
  · rw [h]
  · rw [h, natDegree_neg]

end PrimitiveFactorHelpers

section RescaledDiv

/-- Integral rescaled polynomial $b^{m - 1} f(X / b)$ truncated/divided at index $m$: for $i < m$,
the $i$-th coefficient is $f_i b^{m - 1 - i}$, and the $m$-th coefficient is $f_m / b$. -/
noncomputable def rescaledDiv (f : ℤ[X]) (m : ℕ) (b : ℤ) : ℤ[X] :=
  (∑ i ∈ Finset.range m, C (f.coeff i * b ^ (m - 1 - i)) * X ^ i) + C (f.coeff m / b) * X ^ m

/-- Definitional unfolding of `rescaledDiv`. -/
theorem rescaledDiv_def (f : ℤ[X]) (m : ℕ) (b : ℤ) :
    rescaledDiv f m b =
      (∑ i ∈ Finset.range m, C (f.coeff i * b ^ (m - 1 - i)) * X ^ i) +
        C (f.coeff m / b) * X ^ m := rfl

/-- For $k < m$, the $k$-th coefficient of `rescaledDiv f m b` is
$f_k b^{m - 1 - k}$. -/
@[simp] theorem coeff_rescaledDiv_of_lt (f : ℤ[X]) {m k : ℕ} (hk : k < m) (b : ℤ) :
    (rescaledDiv f m b).coeff k = f.coeff k * b ^ (m - 1 - k) := by
  rw [rescaledDiv_def, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow,
    ite_eq_right hk.ne, add_zero]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, hk, ↓reduceIte]

/-- The $m$-th coefficient of `rescaledDiv f m b` is $f_m / b$. -/
@[simp] theorem coeff_rescaledDiv_self (f : ℤ[X]) (m : ℕ) (b : ℤ) :
    (rescaledDiv f m b).coeff m = f.coeff m / b := by
  rw [rescaledDiv_def, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow, ite_eq_left rfl]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, lt_irrefl, ↓reduceIte,
    zero_add]

/-- For $m < k$, the $k$-th coefficient of `rescaledDiv f m b` vanishes. -/
theorem coeff_rescaledDiv_of_gt (f : ℤ[X]) {m k : ℕ} (hk : m < k) (b : ℤ) :
    (rescaledDiv f m b).coeff k = 0 := by
  rw [rescaledDiv_def, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow,
    ite_eq_right hk.ne', add_zero]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [coeff_C_mul_X_pow, ite_eq_right]
  have him := Finset.mem_range.mp hi
  omega

/-- The degree of `rescaledDiv f m b` is at most $m$. -/
theorem natDegree_rescaledDiv_le (f : ℤ[X]) (m : ℕ) (b : ℤ) :
    (rescaledDiv f m b).natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_rescaledDiv_of_gt f hk b

private lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (p : R[X]) (c : R) (k : ℕ) :
    (p.comp (C c * X)).coeff k = p.coeff k * c ^ k := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp, coeff_add, coeff_add, hf, hg, add_mul]
  | monomial n a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    rcases eq_or_ne n k with rfl | hnk
    · simp
    · simp [hnk.symm]

/-- Over $\mathbb{Q}$, when $\deg f \le m$, $1 \le m$, $b \neq 0$, and $b \mid f_m$, the
rational cast of `rescaledDiv f m b` equals $b^{m - 1} f(X / b)$. -/
theorem map_rat_rescaledDiv (f : ℤ[X]) {m : ℕ} {b : ℤ} (hdeg : f.natDegree ≤ m) (hm : 1 ≤ m)
    (hb : b ≠ 0) (hdvd : b ∣ f.coeff m) :
    (rescaledDiv f m b).map (Int.castRingHom ℚ) =
      C ((b : ℚ) ^ (m - 1)) * (f.map (Int.castRingHom ℚ)).comp (C ((b : ℚ)⁻¹) * X) := by
  have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  ext k
  rw [coeff_map, coeff_C_mul, coeff_comp_C_mul_X, coeff_map, eq_intCast]
  rcases lt_trichotomy k m with hk | hkm | hk
  · rw [coeff_rescaledDiv_of_lt f hk b]
    push_cast
    have hexp : m - 1 = (m - 1 - k) + k := by omega
    conv_rhs => rw [hexp, pow_add]
    have hcancel : (b : ℚ) ^ k * ((b : ℚ)⁻¹) ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hbq, one_pow]
    calc (f.coeff k : ℚ) * (b : ℚ) ^ (m - 1 - k)
        = (b : ℚ) ^ (m - 1 - k) * ((b : ℚ) ^ k * ((b : ℚ)⁻¹) ^ k) * (f.coeff k : ℚ) := by
          rw [hcancel, mul_one, mul_comm]
      _ = (b : ℚ) ^ (m - 1 - k) * (b : ℚ) ^ k * ((f.coeff k : ℚ) * ((b : ℚ)⁻¹) ^ k) := by ring
  · rw [hkm, coeff_rescaledDiv_self, Int.cast_div hdvd hbq]
    have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
    have hpow : (b : ℚ) ^ (m - 1) * ((b : ℚ)⁻¹) ^ m = (b : ℚ)⁻¹ := by
      conv_lhs => rhs; rw [← hm1, pow_succ]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hbq, one_pow, one_mul]
    calc (f.coeff m : ℚ) / (b : ℚ)
        = (f.coeff m : ℚ) * (b : ℚ)⁻¹ := div_eq_mul_inv _ _
      _ = (b : ℚ) ^ (m - 1) * ((f.coeff m : ℚ) * ((b : ℚ)⁻¹) ^ m) := by
          conv_lhs => rw [← hpow]
          ring
  · rw [coeff_rescaledDiv_of_gt f hk b, Int.cast_zero,
      coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk), map_zero, zero_mul, mul_zero]

/-- If $f \neq 0$, $\deg f \le m$, $b \neq 0$, and $b \mid f_m$, then
`rescaledDiv f m b` is nonzero. -/
theorem rescaledDiv_ne_zero {f : ℤ[X]} (hf : f ≠ 0) {m : ℕ} (hdeg : f.natDegree ≤ m)
    {b : ℤ} (hb : b ≠ 0) (hdvd : b ∣ f.coeff m) : rescaledDiv f m b ≠ 0 := by
  intro h0
  rcases lt_or_eq_of_le hdeg with hlt | heq
  · have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff f.natDegree) h0
    rw [coeff_rescaledDiv_of_lt f hlt b, coeff_zero] at hcoeff
    exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hf) (pow_ne_zero _ hb)) hcoeff
  · have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff m) h0
    rw [coeff_rescaledDiv_self, coeff_zero] at hcoeff
    have hfm : f.coeff m = 0 := by rw [← Int.mul_ediv_cancel' hdvd, hcoeff, mul_zero]
    rw [← heq] at hfm
    exact leadingCoeff_ne_zero.mpr hf hfm

/-- Every coefficient of `p.primPart` has absolute value at most the corresponding coefficient of
nonzero `p : ℤ[X]`. -/
theorem abs_primPart_coeff_le {p : ℤ[X]} (hp : p ≠ 0) (i : ℕ) :
    |(p.primPart).coeff i| ≤ |p.coeff i| := by
  have hc0 : p.content ≠ 0 := content_eq_zero_iff.not.mpr hp
  have h1 : 1 ≤ |p.content| := Int.one_le_abs hc0
  conv_rhs => rw [p.eq_C_content_mul_primPart, coeff_C_mul, abs_mul]
  simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg ((p.primPart).coeff i))

/-- The leading coefficient of `p.primPart` has absolute value at most $|\mathrm{lc}(p)|$ for
nonzero $p \in \mathbb{Z}[X]$. -/
theorem abs_primPart_leadingCoeff_le {p : ℤ[X]} (hp : p ≠ 0) :
    |(p.primPart).leadingCoeff| ≤ |p.leadingCoeff| := by
  rw [leadingCoeff, leadingCoeff, natDegree_primPart]
  exact abs_primPart_coeff_le hp p.natDegree

/-- Taking the primitive part of `rescaledDiv f m b` preserves the irreducible factor
count of a primitive polynomial $f \in \mathbb{Z}[X]$. -/
theorem irredFactorCount_primPart_rescaledDiv_eq_of_isPrimitive {f : ℤ[X]} (hf : f.IsPrimitive)
    {m : ℕ} {b : ℤ} (hdeg : f.natDegree ≤ m) (hm : 1 ≤ m) (hb : b ≠ 0) (hdvd : b ∣ f.coeff m) :
    ((rescaledDiv f m b).primPart).irredFactorCount = f.irredFactorCount := by
  set g := rescaledDiv f m b
  have hg0 : g ≠ 0 := rescaledDiv_ne_zero hf.ne_zero hdeg hb hdvd
  have hmap := map_rat_rescaledDiv f hdeg hm hb hdvd
  have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hcontent0 : (g.content : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (content_eq_zero_iff.not.mpr hg0)
  have hprim_map : (g.map (Int.castRingHom ℚ)).irredFactorCount =
      ((g.primPart).map (Int.castRingHom ℚ)).irredFactorCount := by
    conv_lhs => rw [g.eq_C_content_mul_primPart, Polynomial.map_mul, map_C, eq_intCast]
    exact irredFactorCount_C_mul hcontent0 _
  rw [irredFactorCount_eq_map_rat_of_isPrimitive (isPrimitive_primPart g), ← hprim_map, hmap,
    irredFactorCount_C_mul (pow_ne_zero _ hbq)]
  have hcomp_eq : (f.map (Int.castRingHom ℚ)).comp (C ((b : ℚ)⁻¹) * X) =
      (f.map (Int.castRingHom ℚ)).comp (C ((b : ℚ)⁻¹) * X + C 0) := by
    simp
  rw [hcomp_eq, irredFactorCount_comp_C_mul_X_add_C (inv_ne_zero hbq) 0,
    ← irredFactorCount_eq_map_rat_of_isPrimitive hf]

end RescaledDiv

section RootNormProduct

/-- For any nonzero $g \in \mathbb{Z}[X]$, $|g(0)|$ equals $|\mathrm{lc}(g)|$ times the product
of $\|z\|$ over all complex roots $z$ of $g$ (counted with multiplicity). -/
theorem abs_coeff_zero_eq_leadingCoeff_mul_prod_roots (g : ℤ[X]) (hg : g ≠ 0) :
    |(g.coeff 0 : ℝ)| =
      |(g.leadingCoeff : ℝ)| * ((g.map (Int.castRingHom ℂ)).roots.map fun z ↦ ‖z‖).prod := by
  let G : ℂ[X] := g.map (Int.castRingHom ℂ)
  have hG_splits : G.Splits := IsAlgClosed.splits G
  have hcoeff0 := hG_splits.coeff_zero_eq_leadingCoeff_mul_prod_roots
  have hG0 : G ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hg
  have hlc : G.leadingCoeff = (g.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective Int.cast_injective g
  have hnorm : ‖G.coeff 0‖ =
      ‖(-1 : ℂ) ^ G.natDegree * G.leadingCoeff * G.roots.prod‖ := congrArg norm hcoeff0
  have hlhs : ‖G.coeff 0‖ = |(g.coeff 0 : ℝ)| := by
    rw [coeff_map, eq_intCast, Complex.norm_intCast]
  have hnorm_lc : ‖G.leadingCoeff‖ = |(g.leadingCoeff : ℝ)| := by
    rw [hlc, Complex.norm_intCast]
  rw [hlhs, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hnorm_lc,
    Multiset.norm_prod] at hnorm
  simpa [G, hG0] using hnorm

/-- If $g \in \mathbb{Z}[X]$ has $\deg g \ge 1$ and all complex roots of $g$ satisfy $r < \|z\|$
for some $r \ge 0$, then $|\mathrm{lc}(g)| r^{\deg g} < |g(0)|$. -/
theorem abs_leadingCoeff_mul_pow_lt_abs_coeff_zero {g : ℤ[X]} (hg : 1 ≤ g.natDegree)
    {r : ℝ} (hr : 0 ≤ r) (hroots : ∀ z : ℂ, aeval z g = 0 → r < ‖z‖) :
    |(g.leadingCoeff : ℝ)| * r ^ g.natDegree < |(g.coeff 0 : ℝ)| := by
  have hg0 : g ≠ 0 := ne_zero_of_natDegree_gt hg
  have hlc_pos : 0 < |(g.leadingCoeff : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hg0))
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hg_zero : g.coeff 0 ≠ 0 := by
      intro h0
      have hroot0 : aeval (0 : ℂ) g = 0 := by
        rw [aeval_def, eval₂_at_zero, h0, map_zero]
      exact lt_irrefl 0 (by simpa using hroots 0 hroot0)
    have hdeg_ne : g.natDegree ≠ 0 := Nat.ne_of_gt hg
    rw [zero_pow hdeg_ne, mul_zero]
    exact abs_pos.mpr (Int.cast_ne_zero.mpr hg_zero)
  · let G : ℂ[X] := g.map (Int.castRingHom ℂ)
    have hG0 : G ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hg0
    have hcard : G.roots.card = g.natDegree := by
      rw [← (IsAlgClosed.splits G).natDegree_eq_card_roots,
        natDegree_map_eq_of_injective Int.cast_injective]
    have hroots_ne : G.roots ≠ 0 := by
      intro hempty
      rw [hempty, Multiset.card_zero] at hcard
      omega
    have hlt_roots : ∀ z ∈ G.roots, r < ‖z‖ := by
      intro z hz
      have hrz : G.IsRoot z := (mem_roots hG0).mp hz
      have hae : aeval z g = 0 := by
        rwa [aeval_def, eval₂_eq_eval_map, ← IsRoot.def]
      exact hroots z hae
    have hprod_lt : (G.roots.map fun _ ↦ r).prod < (G.roots.map fun z ↦ ‖z‖).prod :=
      Multiset.prod_map_lt_prod_map hroots_ne (fun _ ↦ r) (fun z ↦ ‖z‖)
        (fun _ _ ↦ hr_pos) hlt_roots
    have hconst : (G.roots.map fun _ ↦ r).prod = r ^ g.natDegree := by
      rw [Multiset.map_const', Multiset.prod_replicate, hcard]
    rw [abs_coeff_zero_eq_leadingCoeff_mul_prod_roots g hg0]
    rw [hconst] at hprod_lt
    exact mul_lt_mul_of_pos_left hprod_lt hlc_pos

/-- If $g \in \mathbb{Z}[X]$ has $\deg g \ge 1$ and all complex roots of $g$ satisfy $\|z\| < r$
for some $r > 0$, then $|g(0)| < |\mathrm{lc}(g)| r^{\deg g}$. -/
theorem abs_coeff_zero_lt_abs_leadingCoeff_mul_pow {g : ℤ[X]} (hg : 1 ≤ g.natDegree)
    {r : ℝ} (hr : 0 < r) (hroots : ∀ z : ℂ, aeval z g = 0 → ‖z‖ < r) :
    |(g.coeff 0 : ℝ)| < |(g.leadingCoeff : ℝ)| * r ^ g.natDegree := by
  have hg0 : g ≠ 0 := ne_zero_of_natDegree_gt hg
  have hlc_pos : 0 < |(g.leadingCoeff : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hg0))
  by_cases hc0 : g.coeff 0 = 0
  · rw [hc0, Int.cast_zero, abs_zero]
    exact mul_pos hlc_pos (pow_pos hr g.natDegree)
  · let G : ℂ[X] := g.map (Int.castRingHom ℂ)
    have hG0 : G ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hg0
    have hcard : G.roots.card = g.natDegree := by
      rw [← (IsAlgClosed.splits G).natDegree_eq_card_roots,
        natDegree_map_eq_of_injective Int.cast_injective]
    have hroots_ne : G.roots ≠ 0 := by
      intro hempty
      rw [hempty, Multiset.card_zero] at hcard
      omega
    have hmem_pos : ∀ z ∈ G.roots, 0 < ‖z‖ := by
      intro z hz
      apply norm_pos_iff.mpr
      intro hz0
      subst hz0
      have hrz : G.IsRoot (0 : ℂ) := (mem_roots hG0).mp hz
      rw [IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_map, eq_intCast, Int.cast_eq_zero] at hrz
      exact hc0 hrz
    have hlt_roots : ∀ z ∈ G.roots, ‖z‖ < r := by
      intro z hz
      have hrz : G.IsRoot z := (mem_roots hG0).mp hz
      have hae : aeval z g = 0 := by
        rwa [aeval_def, eval₂_eq_eval_map, ← IsRoot.def]
      exact hroots z hae
    have hprod_lt : (G.roots.map fun z ↦ ‖z‖).prod < (G.roots.map fun _ ↦ r).prod :=
      Multiset.prod_map_lt_prod_map hroots_ne (fun z ↦ ‖z‖) (fun _ ↦ r) hmem_pos hlt_roots
    have hconst : (G.roots.map fun _ ↦ r).prod = r ^ g.natDegree := by
      rw [Multiset.map_const', Multiset.prod_replicate, hcard]
    rw [abs_coeff_zero_eq_leadingCoeff_mul_prod_roots g hg0]
    rw [hconst] at hprod_lt
    exact mul_lt_mul_of_pos_left hprod_lt hlc_pos

end RootNormProduct

section Weintraub

/-- **Weintraub's generalized Eisenstein factorization criterion**: if $f \in \mathbb{Z}[X]$ has
$\deg f \le m$, $p \nmid f_m$, $p \mid f_i$ for all $i < m$, and $p^2 \nmid f_k$ for some $k < m$
with minimal such index $k_0$, then every factorization $f = g h$ in $\mathbb{Z}[X]$ satisfies
$\min(\deg g, \deg h) \le k_0$. Moreover, if $f$ is primitive, then $f$ is irreducible when
$k_0 = 0$, or when $k_0 = 1$ and $f$ has no rational root. -/
theorem weintraub_factor_natDegree_le (f : ℤ[X]) {m p : ℕ} (hp : p.Prime)
    (hdeg : f.natDegree ≤ m) (hpm : ¬ (p : ℤ) ∣ f.coeff m)
    (hpi : ∀ i < m, (p : ℤ) ∣ f.coeff i)
    (hk_ex : ∃ k < m, ¬ (p : ℤ) ^ 2 ∣ f.coeff k) :
    let k₀ := Nat.find hk_ex
    (∀ g h : ℤ[X], f = g * h → min g.natDegree h.natDegree ≤ k₀) ∧
      (f.IsPrimitive → k₀ = 0 → Irreducible f) ∧
      (f.IsPrimitive → k₀ = 1 → (¬ ∃ q : ℚ, aeval q f = 0) → Irreducible f) := by
  classical
  intro k₀
  have hspec : k₀ < m ∧ ¬ (p : ℤ) ^ 2 ∣ f.coeff k₀ := Nat.find_spec hk_ex
  have hfm : f.coeff m ≠ 0 := fun h0 ↦ hpm (h0 ▸ dvd_zero _)
  have hf_deg : f.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hdeg hfm
  have hf0 : f ≠ 0 := fun h0 ↦ hfm (by simp [h0])
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le k₀) hspec.1
  have hf_nu : ¬ IsUnit f := fun hu ↦ by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  have hpart1 : ∀ g h : ℤ[X], f = g * h → min g.natDegree h.natDegree ≤ k₀ := by
    intro g h hmul
    by_contra! hgt
    have hk₀_g : k₀ < g.natDegree := (lt_min_iff.mp hgt).1
    have hk₀_h : k₀ < h.natDegree := (lt_min_iff.mp hgt).2
    have : Fact p.Prime := ⟨hp⟩
    let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
    have hfc : φ (f.coeff m) ≠ 0 := by
      simpa [φ, ZMod.intCast_zmod_eq_zero_iff_dvd] using hpm
    have hf_map : f.map φ = C (φ (f.coeff m)) * X ^ m := by
      ext i
      rw [coeff_map, coeff_C_mul_X_pow]
      rcases lt_trichotomy i m with hi | rfl | hi
      · rw [ite_eq_right hi.ne]
        simpa [φ, ZMod.intCast_zmod_eq_zero_iff_dvd] using hpi i hi
      · rw [ite_eq_left rfl]
      · rw [ite_eq_right hi.ne', coeff_eq_zero_of_natDegree_lt (hf_deg.symm ▸ hi), map_zero]
    have hg0 : g ≠ 0 := fun h0 ↦ hf0 (by simp [hmul, h0])
    have hh0 : h ≠ 0 := fun h0 ↦ hf0 (by simp [hmul, h0])
    have hgh_deg : g.natDegree + h.natDegree = m := by
      rw [← natDegree_mul hg0 hh0, ← hmul, hf_deg]
    have hmap_mul : f.map φ = g.map φ * h.map φ := by rw [hmul, Polynomial.map_mul]
    have hfm_ne : f.map φ ≠ 0 := by
      intro h0
      have hcm := congrArg (fun q : (ZMod p)[X] ↦ q.coeff m) h0
      rw [hf_map, coeff_C_mul_X_pow, ite_eq_left rfl, coeff_zero] at hcm
      exact hfc hcm
    have hg_map0 : g.map φ ≠ 0 := fun h0 ↦ hfm_ne (by rw [hmap_mul, h0, zero_mul])
    have hh_map0 : h.map φ ≠ 0 := fun h0 ↦ hfm_ne (by rw [hmap_mul, h0, mul_zero])
    have htrail_sum : (g.map φ).natTrailingDegree + (h.map φ).natTrailingDegree = m := by
      rw [← natTrailingDegree_mul hg_map0 hh_map0, ← hmap_mul, hf_map, C_mul_X_pow_eq_monomial,
        natTrailingDegree_monomial hfc]
    have htg_le : (g.map φ).natTrailingDegree ≤ g.natDegree :=
      (g.map φ).natTrailingDegree_le_natDegree.trans natDegree_map_le
    have hth_le : (h.map φ).natTrailingDegree ≤ h.natDegree :=
      (h.map φ).natTrailingDegree_le_natDegree.trans natDegree_map_le
    have htg_eq : (g.map φ).natTrailingDegree = g.natDegree := by omega
    have hth_eq : (h.map φ).natTrailingDegree = h.natDegree := by omega
    have hg_dvd : ∀ i ≤ k₀, (p : ℤ) ∣ g.coeff i := by
      intro i hi
      have hi_lt : i < (g.map φ).natTrailingDegree := by omega
      have hcz := coeff_eq_zero_of_lt_natTrailingDegree hi_lt
      rw [coeff_map] at hcz
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (g.coeff i) p).mp hcz
    have hh_dvd : ∀ j ≤ k₀, (p : ℤ) ∣ h.coeff j := by
      intro j hj
      have hj_lt : j < (h.map φ).natTrailingDegree := by omega
      have hcz := coeff_eq_zero_of_lt_natTrailingDegree hj_lt
      rw [coeff_map] at hcz
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (h.coeff j) p).mp hcz
    have hk₀_dvd : (p : ℤ) ^ 2 ∣ f.coeff k₀ := by
      rw [hmul, coeff_mul]
      refine Finset.dvd_sum fun x hx ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hx
      have hx1 : x.1 ≤ k₀ := by omega
      have hx2 : x.2 ≤ k₀ := by omega
      rw [sq]
      exact mul_dvd_mul (hg_dvd x.1 hx1) (hh_dvd x.2 hx2)
    exact hspec.2 hk₀_dvd
  refine ⟨hpart1, ?_, ?_⟩
  · intro hf_prim hk0
    exact irreducible_of_isPrimitive_of_min_natDegree_eq_zero hf_prim hf_nu
      fun g h hmul ↦ Nat.le_zero.mp (hk0 ▸ hpart1 g h hmul)
  · intro hf_prim hk1 hnoroot
    exact irreducible_of_isPrimitive_of_min_natDegree_le_one hf_prim hf_nu hnoroot
      fun g h hmul ↦ hk1 ▸ hpart1 g h hmul

/-- Concrete joint non-vacuity witness for `weintraub_factor_natDegree_le` in the
$k_0 = 1$ branch: $4 + 2 X + X^2 \in \mathbb{Z}[X]$ is irreducible. -/
theorem weintraub_witness_irreducible_k_one : Irreducible (4 + 2 * X + X ^ 2 : ℤ[X]) := by
  let f : ℤ[X] := C 4 * X ^ 0 + C 2 * X ^ 1 + C 1 * X ^ 2
  have hf_def : f = 4 + 2 * X + X ^ 2 := by simp [f]
  rw [← hf_def]
  have hf_c0 : f.coeff 0 = 4 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c1 : f.coeff 1 = 2 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c2 : f.coeff 2 = 1 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_above : ∀ k > 2, f.coeff k = 0 := fun k hk ↦ by
    simp only [f, coeff_add, coeff_C_mul_X_pow, ite_eq_right (show k ≠ 0 by omega),
      ite_eq_right (show k ≠ 1 by omega), ite_eq_right (show k ≠ 2 by omega), add_zero]
  have hf_deg : f.natDegree ≤ 2 := natDegree_le_iff_coeff_eq_zero.mpr hf_above
  have hf_monic : f.Monic := by
    have hdeg2 : f.natDegree = 2 := natDegree_eq_of_le_of_coeff_ne_zero hf_deg (by omega)
    rw [Monic, leadingCoeff, hdeg2, hf_c2]
  have hk_ex : ∃ k < 2, ¬ ((2 : ℕ) : ℤ) ^ 2 ∣ f.coeff k := ⟨1, by decide, by simp [hf_c1]⟩
  have hk₀ : Nat.find hk_ex = 1 := by
    rw [Nat.find_eq_iff]
    refine ⟨⟨by decide, by simp [hf_c1]⟩, fun n hn ↦ ?_⟩
    have hn0 : n = 0 := by omega
    subst hn0
    simp [hf_c0]
  have hpi : ∀ i < 2, ((2 : ℕ) : ℤ) ∣ f.coeff i := fun i hi ↦ by
    interval_cases i
    · rw [hf_c0]; norm_num
    · rw [hf_c1]; norm_num
  have hnoroot : ¬ ∃ q : ℚ, aeval q f = 0 := by
    rintro ⟨q, hq⟩
    have hev : aeval q f = 4 + 2 * q + q ^ 2 := by
      rw [hf_def, map_add, map_add, map_mul, map_pow, map_ofNat, map_ofNat, aeval_X]
    rw [hev] at hq
    nlinarith [sq_nonneg (q + 1)]
  exact (weintraub_factor_natDegree_le f Nat.prime_two hf_deg (by simp [hf_c2]) hpi hk_ex).2.2
    hf_monic.isPrimitive hk₀ hnoroot

end Weintraub

section NonMonicPerron

/-- **Non-monic Perron irreducibility criterion**: if a primitive polynomial $f \in \mathbb{Z}[X]$
with $\deg f \le m$, $m \ge 2$, $f_0 \neq 0$, and $f_m \neq 0$ satisfies
$1 + \sum_{i=0}^{m-2} |f_i| |f_m|^{m - 1 - i} < |f_{m-1}|$, then $f$ is irreducible in
$\mathbb{Z}[X]$. -/
theorem irreducible_of_nonmonic_perron (f : ℤ[X]) {m : ℕ} (hf_prim : f.IsPrimitive)
    (hm : 2 ≤ m) (hdeg : f.natDegree ≤ m) (hf0 : f.coeff 0 ≠ 0) (hfm : f.coeff m ≠ 0)
    (hperron : 1 + ∑ i ∈ Finset.range (m - 1), |f.coeff i| * |f.coeff m| ^ (m - 1 - i) <
      |f.coeff (m - 1)|) :
    Irreducible f := by
  have hm1 : 1 ≤ m := Nat.le_of_succ_le hm
  have hf_deg : f.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hdeg hfm
  have hf_nu : ¬ IsUnit f := fun hu ↦ by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  set b := f.coeff m
  set g := rescaledDiv f m b
  have hg_self : g.coeff m = 1 := by
    simp only [g, coeff_rescaledDiv_self, b, Int.ediv_self hfm]
  have hg_deg : g.natDegree = m :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_rescaledDiv_le f m b)
      (by rw [hg_self]; exact one_ne_zero)
  have hg_monic : g.Monic := by rw [Monic, leadingCoeff, hg_deg, hg_self]
  have hg0 : g.coeff 0 ≠ 0 := by
    rw [coeff_rescaledDiv_of_lt f hm1 b]
    exact mul_ne_zero hf0 (pow_ne_zero _ hfm)
  have hg_perron : (1 : ℤ) + ∑ j ∈ Finset.range (g.natDegree - 1), |g.coeff j| <
      |g.coeff (g.natDegree - 1)| := by
    rw [hg_deg]
    have hm_sub : m - 1 < m := Nat.sub_lt hm1 Nat.one_pos
    have hlast : g.coeff (m - 1) = f.coeff (m - 1) := by
      rw [coeff_rescaledDiv_of_lt f hm_sub b, Nat.sub_self, pow_zero, mul_one]
    have hsum : ∑ j ∈ Finset.range (m - 1), |g.coeff j| =
        ∑ i ∈ Finset.range (m - 1), |f.coeff i| * |b| ^ (m - 1 - i) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m := lt_trans (Finset.mem_range.mp hj) hm_sub
      rw [coeff_rescaledDiv_of_lt f hj_lt b, abs_mul, abs_pow]
    rw [hlast, hsum]
    exact hperron
  have hg_irr : Irreducible g := hg_monic.irreducible_of_perron hg0 hg_perron
  have hg_prim : g.IsPrimitive := hg_monic.isPrimitive
  have hcount : f.irredFactorCount = 1 := by
    have hfc := irredFactorCount_primPart_rescaledDiv_eq_of_isPrimitive hf_prim hdeg hm1 hfm dvd_rfl
    rw [← hfc, hg_prim.primPart_eq, irredFactorCount_of_irreducible hg_irr]
  exact irreducible_of_isPrimitive_of_irredFactorCount_le_one hf_prim hf_nu hcount.le

/-- Concrete joint non-vacuity witness for `irreducible_of_nonmonic_perron`:
$1 + 4 X + 2 X^2 \in \mathbb{Z}[X]$ is irreducible. -/
theorem nonmonic_perron_witness_irreducible : Irreducible (1 + 4 * X + 2 * X ^ 2 : ℤ[X]) := by
  let f : ℤ[X] := C 1 * X ^ 0 + C 4 * X ^ 1 + C 2 * X ^ 2
  have hf_def : f = 1 + 4 * X + 2 * X ^ 2 := by simp [f]
  rw [← hf_def]
  have hf_c0 : f.coeff 0 = 1 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c1 : f.coeff 1 = 4 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_c2 : f.coeff 2 = 2 := by simp only [f, coeff_add, coeff_C_mul_X_pow]; decide
  have hf_above : ∀ k > 2, f.coeff k = 0 := fun k hk ↦ by
    simp only [f, coeff_add, coeff_C_mul_X_pow, ite_eq_right (show k ≠ 0 by omega),
      ite_eq_right (show k ≠ 1 by omega), ite_eq_right (show k ≠ 2 by omega), add_zero]
  have hf_deg : f.natDegree ≤ 2 := natDegree_le_iff_coeff_eq_zero.mpr hf_above
  have hf_prim : f.IsPrimitive :=
    isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr ↦
      isUnit_of_dvd_one (by simpa [hf_c0] using (C_dvd_iff_dvd_coeff r f).mp hr 0)
  have hperron : (1 : ℤ) + ∑ i ∈ Finset.range (2 - 1), |f.coeff i| * |f.coeff 2| ^ (2 - 1 - i) <
      |f.coeff (2 - 1)| := by
    simp [hf_c0, hf_c1, hf_c2]
  exact irreducible_of_nonmonic_perron f hf_prim (le_refl 2) hf_deg (by simp [hf_c0])
    (by simp [hf_c2]) hperron

end NonMonicPerron

end Papers.arxiv_2311_15611
