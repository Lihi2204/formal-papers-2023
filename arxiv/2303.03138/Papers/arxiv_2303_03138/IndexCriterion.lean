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

public import Mathlib.Data.ZMod.Basic
public import TauCeti.NumberTheory.NumberField.Index.Basic
public import Papers.arxiv_2303_03138.Quadrinomial
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Monogenic
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import Papers.arxiv_2303_03138.Preliminaries

/-!
# Index Criterion Predicate and Theorem 1.1 Cases (1)–(2)

This file defines `SatisfiesIndexCondition`, the repaired conditions (1)–(5) of Theorem 1.1 from
Jakhar, Kaur, and Kumar (`arXiv:2303.03138`), together with polynomial lifting/factorization
helpers over `ZMod p` and the proofs of Cases (1) and (2) (`p ∣ a, p ∣ c` and `p ∣ a, p ∤ c`).

## Main definitions

* `Papers.«arxiv-2303.03138».SatisfiesIndexCondition`: the repaired conditions (1)–(5) of
  Theorem 1.1 for a prime `p` and quadrinomial coefficients `(a, b, c, n)`.

## Main results

* `Papers.«arxiv-2303.03138».SatisfiesIndexCondition_def`: unfolding lemma for
  `SatisfiesIndexCondition`.
* `Papers.«arxiv-2303.03138».not_dvd_index_case1`: Theorem 1.1, Case (1) (`p ∣ a` and `p ∣ c`).
* `Papers.«arxiv-2303.03138».not_dvd_index_case2`: Theorem 1.1, Case (2) (`p ∣ a` and `p ∤ c`).
* `Papers.«arxiv-2303.03138».exists_lift_zmod`, `dvd_of_map_zmod_eq_zero`,
  `exists_C_mul_eq_sub_prod`, `separable_X_pow_add_C_zmod`,
  `exists_monic_irr_factorization_of_squarefree`: modulo-`p` lifting and factorization helpers.

## Source correspondence

* Theorem 1.1 (`\label{1.1}`), Cases (1)–(2): `SatisfiesIndexCondition`,
  `SatisfiesIndexCondition_def`, `not_dvd_index_case1`, `not_dvd_index_case2`.
-/

public section

open scoped NumberField
open Polynomial TauCeti.NumberField UniqueFactorizationMonoid

namespace Papers.arxiv_2303_03138

/-! ### Repaired Theorem 1.1 condition predicate -/

/-- The repaired conditions (1)–(5) of Theorem 1.1 for a prime `p` and a quadrinomial
`x^n + a x^2 + b x + c` with `b^2 = 4ac`:
* (1) if `p ∣ a` and `p ∣ c`, then `p^2 ∤ c`;
* (2) if `p ∣ a` and `p ∤ c` with `r = padicValNat p n ≥ 1`, then either `p ∣ b₁` and `p ∤ c₁` or
  `p ∤ b₁ * ((-c₁)^n + c * b₁^n)`, where `c₁ = (c + (-c)^(p^r)) / p` and `b₁ = b / p`;
* (3) if `p ∤ a` and `p ∣ c`, then `False` (since `b^2 = 4ac` forces `p^2 ∣ c`, so `p` always
  divides the index);
* (4) if `p = 2` and `p ∤ a * c`, then `a ≡ 1 (mod 4)` or `c ≡ 1 (mod 4)`;
* (5) if `p ∤ b`, then `p^2 ∤ D_f`. -/
@[expose] def SatisfiesIndexCondition (a b c : ℤ) (n p : ℕ) : Prop :=
  if (p : ℤ) ∣ a ∧ (p : ℤ) ∣ c then
    ¬ (p : ℤ) ^ 2 ∣ c
  else if (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ c then
    let r := padicValNat p n
    let c₁ := (c + (-c) ^ (p ^ r)) / (p : ℤ)
    let b₁ := b / (p : ℤ)
    1 ≤ r ∧ (((p : ℤ) ∣ b₁ ∧ ¬ (p : ℤ) ∣ c₁) ∨
      ¬ (p : ℤ) ∣ b₁ * ((-c₁) ^ n + c * b₁ ^ n))
  else if ¬ (p : ℤ) ∣ a ∧ (p : ℤ) ∣ c then
    False
  else if p = 2 ∧ ¬ (2 : ℤ) ∣ a * c then
    a % 4 = 1 ∨ c % 4 = 1
  else
    ¬ (p : ℤ) ^ 2 ∣ (quadrinomial a b c n).discr

/-- Unfolding lemma for `SatisfiesIndexCondition`. -/
theorem SatisfiesIndexCondition_def (a b c : ℤ) (n p : ℕ) :
    SatisfiesIndexCondition a b c n p =
      (if (p : ℤ) ∣ a ∧ (p : ℤ) ∣ c then
        ¬ (p : ℤ) ^ 2 ∣ c
      else if (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ c then
        let r := padicValNat p n
        let c₁ := (c + (-c) ^ (p ^ r)) / (p : ℤ)
        let b₁ := b / (p : ℤ)
        1 ≤ r ∧ (((p : ℤ) ∣ b₁ ∧ ¬ (p : ℤ) ∣ c₁) ∨
          ¬ (p : ℤ) ∣ b₁ * ((-c₁) ^ n + c * b₁ ^ n))
      else if ¬ (p : ℤ) ∣ a ∧ (p : ℤ) ∣ c then
        False
      else if p = 2 ∧ ¬ (2 : ℤ) ∣ a * c then
        a % 4 = 1 ∨ c % 4 = 1
      else
        ¬ (p : ℤ) ^ 2 ∣ (quadrinomial a b c n).discr) :=
  rfl

/-! ### Auxiliary lemmas for Dedekind's criterion and factorizations over `ZMod p` -/

/-- Lift a polynomial over `ZMod p` to `ℤ[X]`. -/
theorem exists_lift_zmod (p : ℕ) (φ : (ZMod p)[X]) :
    ∃ Φ : ℤ[X], Φ.map (Int.castRingHom (ZMod p)) = φ :=
  Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective φ

/-- Factor out `C p` from an integer polynomial vanishing modulo `p`. -/
theorem dvd_of_map_zmod_eq_zero {p : ℕ} {P : ℤ[X]}
    (hP : P.map (Int.castRingHom (ZMod p)) = 0) :
    ∃ Q : ℤ[X], P = C (p : ℤ) * Q := by
  refine ⟨∑ i ∈ P.support, monomial i (P.coeff i / (p : ℤ)), ?_⟩
  ext k
  have hsum : (∑ i ∈ P.support, monomial i (P.coeff i / (p : ℤ))).coeff k =
      ∑ i ∈ P.support, (monomial i (P.coeff i / (p : ℤ))).coeff k := by
    induction P.support using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha]
  rw [coeff_C_mul, hsum]
  simp only [coeff_monomial, Finsupp.single_apply]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k (fun b _ hne => by simp [hne]) (fun h => absurd hk h)]
    simp only [↓reduceIte]
    have hcoeff0 : (P.coeff k : ZMod p) = 0 := by
      have := congrArg (fun f => f.coeff k) hP
      simpa using this
    exact (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcoeff0)).symm
  · rw [notMem_support_iff.mp hk, Finset.sum_eq_zero]
    · ring
    · intro b hb
      split_ifs with hbk
      · subst hbk
        exact absurd hb hk
      · rfl

/-- Express `f - ∏ i, Φ i ^ e i` as `C p * H` given a factorization modulo `p`. -/
theorem exists_C_mul_eq_sub_prod {p : ℕ} {ι : Type*} [Fintype ι]
    {f : ℤ[X]} {φ : ι → (ZMod p)[X]} {e : ι → ℕ} {Φ : ι → ℤ[X]}
    (hfact : f.map (Int.castRingHom (ZMod p)) = ∏ i, φ i ^ e i)
    (hΦ : ∀ i, (Φ i).map (Int.castRingHom (ZMod p)) = φ i) :
    ∃ H : ℤ[X], C (p : ℤ) * H = f - ∏ i, Φ i ^ e i := by
  obtain ⟨H, hH⟩ := dvd_of_map_zmod_eq_zero (p := p) (P := f - ∏ i, Φ i ^ e i) (by
    rw [Polynomial.map_sub, hfact, Polynomial.map_prod]
    simp only [Polynomial.map_pow, hΦ, sub_self])
  exact ⟨H, hH.symm⟩

/-- Separability of `X^m + C c` over `ZMod p` when `p ∤ m` and `c ≠ 0`. -/
theorem separable_X_pow_add_C_zmod {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : ¬ p ∣ m)
    {c : ZMod p} (hc : c ≠ 0) :
    Separable (X ^ m + C c : (ZMod p)[X]) := by
  rw [separable_def]
  have hm0 : (m : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hm h0
  refine ⟨C (c⁻¹), -C (c⁻¹ * (m : ZMod p)⁻¹) * X, ?_⟩
  have hder : (X ^ m + C c : (ZMod p)[X]).derivative = C (m : ZMod p) * X ^ (m - 1) := by
    simp [derivative_X_pow]
  rw [hder]
  have hm_pos : 1 ≤ m := by
    by_contra! h0
    interval_cases m
    exact hm (dvd_zero p)
  have hXm : (X : (ZMod p)[X]) * X ^ (m - 1) = X ^ m := by
    have : m - 1 + 1 = m := by omega
    conv_rhs => rw [← this, pow_succ']
  calc C c⁻¹ * (X ^ m + C c) + (-C (c⁻¹ * (m : ZMod p)⁻¹) * X) * (C (m : ZMod p) * X ^ (m - 1))
      = C (c⁻¹ * c) + C c⁻¹ * X ^ m -
          C (c⁻¹ * ((m : ZMod p)⁻¹ * (m : ZMod p))) * (X * X ^ (m - 1)) := by
        simp only [C_mul]
        ring
    _ = 1 := by
        rw [hXm, inv_mul_cancel₀ hc, inv_mul_cancel₀ hm0, mul_one, C_1]
        ring

/-! ### Case-by-case proofs of Theorem 1.1 -/

/-- **Theorem 1.1, Case (1)**: when `p ∣ a` and `p ∣ c`, `p ∤ [𝓞 K : ℤ[θ]] ↔ p^2 ∤ c`. -/
theorem not_dvd_index_case1 {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {a b c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    (hb : b ^ 2 = 4 * a * c) (hf : minpoly ℤ θ.1 = quadrinomial a b c n)
    {p : ℕ} [Fact p.Prime] (hpa : (p : ℤ) ∣ a) (hpc : (p : ℤ) ∣ c) :
    ¬ p ∣ θ.index ↔ ¬ (p : ℤ) ^ 2 ∣ c := by
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hpb : (p : ℤ) ∣ b :=
    hp_prime.dvd_of_dvd_pow (n := 2) (by rw [hb]; exact dvd_mul_of_dvd_right hpc _)
  have ha_mod : (a : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr hpa
  have hb_mod : (b : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr hpb
  have hc_mod : (c : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mpr hpc
  have hf_mod :
      (minpoly ℤ θ.1).map (Int.castRingHom (ZMod p)) = ∏ _ : Unit, (X : (ZMod p)[X]) ^ n := by
    simp [hf, ha_mod, hb_mod, hc_mod]
  let H : ℤ[X] := C (a / (p : ℤ)) * X ^ 2 + C (b / (p : ℤ)) * X + C (c / (p : ℤ))
  have hH : C (p : ℤ) * H = minpoly ℤ θ.1 - ∏ _ : Unit, (X : ℤ[X]) ^ n := by
    have ha_eq : (p : ℤ) * (a / (p : ℤ)) = a := Int.mul_ediv_cancel' hpa
    have hb_eq : (p : ℤ) * (b / (p : ℤ)) = b := Int.mul_ediv_cancel' hpb
    have hc_eq : (p : ℤ) * (c / (p : ℤ)) = c := Int.mul_ediv_cancel' hpc
    simp only [H, hf, quadrinomial_def, Fintype.univ_punit, Finset.prod_singleton, mul_add,
      ← mul_assoc, ← C_mul, ha_eq, hb_eq, hc_eq]
    ring
  rw [not_dvd_index_dedekind_iff θ (fun _ => irreducible_X) (fun _ => monic_X)
    (fun _ _ _ => rfl) (fun _ => by omega) (fun _ => by simp) hH]
  simp only [forall_const, show n ≠ 1 by omega, false_or]
  have hX_dvd : (X : (ZMod p)[X]) ∣ H.map (Int.castRingHom (ZMod p)) ↔
      ((c / (p : ℤ) : ℤ) : ZMod p) = 0 := by
    simp only [H, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, eq_intCast, X_dvd_iff, coeff_add]
    simp
  rw [hX_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hndvd hsq
    apply hndvd
    obtain ⟨k, hk⟩ := hsq
    have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have : c = (p : ℤ) * ((p : ℤ) * k) := by
      rw [hk]
      ring
    rw [this, Int.mul_ediv_cancel_left _ hp0]
    exact dvd_mul_right _ _
  · intro hndvd hdvd
    apply hndvd
    obtain ⟨k, hk⟩ := hdvd
    have hc_eq : (p : ℤ) * (c / (p : ℤ)) = c := Int.mul_ediv_cancel' hpc
    rw [← hc_eq, hk]
    exact ⟨k, by ring⟩

/-- Any monic squarefree polynomial `P` over `ZMod p` factors as the product of a finite indexed
family of pairwise distinct monic irreducible polynomials. -/
theorem exists_monic_irr_factorization_of_squarefree {p : ℕ} [Fact p.Prime] {P : (ZMod p)[X]}
    (hmon : P.Monic) (hsqf : Squarefree P) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (g : ι → (ZMod p)[X]),
      (∀ i, (g i).Monic) ∧
      (∀ i, Irreducible (g i)) ∧
      Function.Injective g ∧
      ∏ i, g i = P := by
  let M : Multiset ((ZMod p)[X]) := UniqueFactorizationMonoid.normalizedFactors P
  have hnodup : M.Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hmon.ne_zero).mp hsqf
  let S : Finset ((ZMod p)[X]) := ⟨M, hnodup⟩
  let monicize : (ZMod p)[X] → (ZMod p)[X] := fun g => C g.leadingCoeff⁻¹ * g
  have hS_irr : ∀ g ∈ S, Irreducible (monicize g) := by
    intro g hg
    have hirr : Irreducible g := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg
    have hc_ne : g.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hirr.ne_zero)
    refine ⟨fun hu => hirr.1 ?_, fun u v huv => ?_⟩
    · have : g = C g.leadingCoeff * (C g.leadingCoeff⁻¹ * g) := by
        rw [← mul_assoc, ← C_mul,
          mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hirr.ne_zero), C_1, one_mul]
      rw [this]
      exact (isUnit_C.mpr (Ne.isUnit (leadingCoeff_ne_zero.mpr hirr.ne_zero))).mul hu
    · have hg_eq : g = (C g.leadingCoeff * u) * v := by
        calc g = C g.leadingCoeff * (C g.leadingCoeff⁻¹ * g) := by
                rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hirr.ne_zero),
                  C_1, one_mul]
          _ = C g.leadingCoeff * (u * v) := by rw [← huv]
          _ = (C g.leadingCoeff * u) * v := by ring
      rcases hirr.isUnit_or_isUnit hg_eq with h1 | h2
      · left
        have hu' : u = C g.leadingCoeff⁻¹ * (C g.leadingCoeff * u) := by
          rw [← mul_assoc, ← C_mul,
            inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hirr.ne_zero), C_1, one_mul]
        rw [hu']
        exact (isUnit_C.mpr (Ne.isUnit hc_ne)).mul h1
      · exact Or.inr h2
  have hS_mon : ∀ g ∈ S, (monicize g).Monic := by
    intro g hg
    have hirr : Irreducible g := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg
    change (C g.leadingCoeff⁻¹ * g).Monic
    rw [Monic, leadingCoeff_mul, leadingCoeff_C]
    exact inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hirr.ne_zero)
  have hM_assoc : Associated M.prod P :=
    UniqueFactorizationMonoid.prod_normalizedFactors hmon.ne_zero
  have hS_inj : Function.Injective (fun g : {g // g ∈ S} => monicize g.1) := by
    rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ hmon_eq
    dsimp only at hmon_eq
    by_contra hne
    have hne' : g₁ ≠ g₂ := fun h => hne (Subtype.ext h)
    obtain ⟨M', hM'⟩ := Multiset.exists_cons_of_mem hg₁
    have hg₂_M' : g₂ ∈ M' := (Multiset.mem_cons.mp (hM' ▸ hg₂)).resolve_left hne'.symm
    obtain ⟨M'', hM''⟩ := Multiset.exists_cons_of_mem hg₂_M'
    have hdvd_prod : g₁ * g₂ ∣ P := by
      have hdvd_M : g₁ * g₂ ∣ M.prod := by
        change g₁ * g₂ ∣ S.val.prod
        rw [hM', hM'', Multiset.prod_cons, Multiset.prod_cons, ← mul_assoc]
        exact dvd_mul_right _ _
      exact dvd_trans hdvd_M hM_assoc.dvd
    have hg₂_ne : g₂ ≠ 0 :=
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor g₂ hg₂).ne_zero
    have hg₂_eq : g₂ = C (g₂.leadingCoeff * g₁.leadingCoeff⁻¹) * g₁ := by
      have h1 : C g₂.leadingCoeff * monicize g₂ = C g₂.leadingCoeff * monicize g₁ :=
        congrArg (C g₂.leadingCoeff * ·) hmon_eq.symm
      simp only [monicize, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hg₂_ne), C_1, one_mul] at h1
      exact h1
    have hsq_dvd : g₁ * g₁ ∣ P := by
      refine dvd_trans ?_ hdvd_prod
      rw [hg₂_eq]
      exact ⟨C (g₂.leadingCoeff * g₁.leadingCoeff⁻¹), by ring⟩
    exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor g₁ hg₁).not_isUnit
      (hsqf g₁ hsq_dvd)
  have hS_prod : ∏ g ∈ S, monicize g = P := by
    have hC_prod : ∏ g ∈ S, C g.leadingCoeff⁻¹ = C (∏ g ∈ S, g.leadingCoeff⁻¹) := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.prod_insert ha, C_mul, ih]
    have hunit_prod : IsUnit (C (∏ g ∈ S, g.leadingCoeff⁻¹)) := by
      refine isUnit_C.mpr (Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun g hg => ?_))
      exact inv_ne_zero (leadingCoeff_ne_zero.mpr
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg).ne_zero)
    have hprod_eq : ∏ g ∈ S, monicize g = C (∏ g ∈ S, g.leadingCoeff⁻¹) * M.prod := by
      simp only [monicize, Finset.prod_mul_distrib, hC_prod]
      congr 1
      exact (Finset.prod_val S).symm
    have hdvd1 : ∏ g ∈ S, monicize g ∣ P := by
      rw [hprod_eq]
      exact hunit_prod.mul_left_dvd.mpr hM_assoc.dvd
    have hdvd2 : P ∣ ∏ g ∈ S, monicize g := by
      rw [hprod_eq]
      exact dvd_mul_of_dvd_right hM_assoc.symm.dvd _
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      hmon (Polynomial.monic_prod_of_monic S monicize hS_mon) hdvd2
      (Polynomial.natDegree_le_of_dvd hdvd1 hmon.ne_zero)
  exact ⟨{g // g ∈ S}, inferInstance, inferInstance, fun g => monicize g.1,
    fun g => hS_mon g.1 g.2, fun g => hS_irr g.1 g.2, hS_inj,
    (Finset.prod_coe_sort S monicize).trans hS_prod⟩

/-- **Theorem 1.1, Case (2)**: when `p ∣ a`, `p ∤ c`, and `p ∣ D_f`, `p ∤ [𝓞 K : ℤ[θ]]` iff
`p ∣ b₁ ∧ p ∤ c₁` or `p ∤ b₁ * ((-c₁)^n + c * b₁^n)`. -/
theorem not_dvd_index_case2 {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {a b c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    (hb : b ^ 2 = 4 * a * c) (hf : minpoly ℤ θ.1 = quadrinomial a b c n)
    {p : ℕ} [Fact p.Prime] (hpD : (p : ℤ) ∣ (quadrinomial a b c n).discr)
    (hpa : (p : ℤ) ∣ a) (hpc : ¬ (p : ℤ) ∣ c) :
    ¬ p ∣ θ.index ↔
      let r := padicValNat p n
      let c₁ := (c + (-c) ^ (p ^ r)) / (p : ℤ)
      let b₁ := b / (p : ℤ)
      1 ≤ r ∧ (((p : ℤ) ∣ b₁ ∧ ¬ (p : ℤ) ∣ c₁) ∨
        ¬ (p : ℤ) ∣ b₁ * ((-c₁) ^ n + c * b₁ ^ n)) := by
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpb : (p : ℤ) ∣ b :=
    hp_prime.dvd_of_dvd_pow (n := 2)
      (by rw [hb]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpa 4) c)
  -- Show `p ^ 2 ∣ a` and `p ∣ (b / 2)`.
  have hpa2 : (p : ℤ) ^ 2 ∣ a := by
    rcases eq_or_ne p 2 with rfl | hp2
    · obtain ⟨a', rfl⟩ := hpa
      have hb4 : (4 : ℤ) ∣ b := by
        have hb2 : (2 : ℤ) * (b / 2) = b := Int.mul_ediv_cancel' hpb
        have hsq : 4 * (b / 2) ^ 2 = 8 * (a' * c) := by
          calc 4 * (b / 2) ^ 2 = (2 * (b / 2)) ^ 2 := by ring
            _ = b ^ 2 := by rw [hb2]
            _ = 8 * (a' * c) := by rw [hb]; ring
        have h2b : (2 : ℤ) ∣ (b / 2) ^ 2 := ⟨a' * c, by linarith⟩
        have h2b' : (2 : ℤ) ∣ b / 2 := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2b
        obtain ⟨k, hk⟩ := h2b'
        exact ⟨k, by linarith⟩
      obtain ⟨b', rfl⟩ := hb4
      ring_nf at hb
      have h2a : (2 : ℤ) ∣ a' * c := ⟨b' ^ 2, by linarith⟩
      rcases (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_or_dvd h2a with h | h
      · obtain ⟨k, rfl⟩ := h
        exact ⟨k, by ring⟩
      · exact absurd h hpc
    · have hp_odd : ¬ (p : ℤ) ∣ 4 := by
        intro h4
        have : (p : ℤ) ∣ (2 : ℤ) ^ 2 := h4
        have hp_dvd2 := hp_prime.dvd_of_dvd_pow this
        have : p ≤ 2 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) hp_dvd2)
        have : 2 ≤ p := (Fact.out : p.Prime).two_le
        omega
      have hpsq : (p : ℤ) ^ 2 ∣ 4 * c * a := by
        have : 4 * c * a = b ^ 2 := by linarith
        rw [this]
        exact pow_dvd_pow_of_dvd hpb 2
      have hcop : IsCoprime ((p : ℤ) ^ 2) (4 * c) :=
        ((hp_prime.coprime_iff_not_dvd.mpr hp_odd).mul_right
          (hp_prime.coprime_iff_not_dvd.mpr hpc)).pow_left
      exact hcop.dvd_of_dvd_mul_left hpsq
  have hpb_half : (p : ℤ) ∣ b / 2 := by
    rcases eq_or_ne p 2 with rfl | hp2
    · obtain ⟨a₂, ha₂⟩ := hpa2
      have hb2 : (2 : ℤ) * (b / 2) = b := Int.mul_ediv_cancel' hpb
      have hsq : 4 * (b / 2) ^ 2 = 16 * a₂ * c := by
        calc 4 * (b / 2) ^ 2 = (2 * (b / 2)) ^ 2 := by ring
          _ = b ^ 2 := by rw [hb2]
          _ = 4 * ((2 : ℤ) ^ 2 * a₂) * c := by rw [hb, ha₂]; norm_num
          _ = 16 * a₂ * c := by ring
      have h2b : (2 : ℤ) ∣ (b / 2) ^ 2 := ⟨2 * a₂ * c, by linarith⟩
      exact (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2b
    · have h2b : (2 : ℤ) ∣ b := by
        have hp2_int : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
        exact hp2_int.dvd_of_dvd_pow (n := 2) (by rw [hb]; exact ⟨2 * a * c, by ring⟩)
      have hb2 : (2 : ℤ) * (b / 2) = b := Int.mul_ediv_cancel' h2b
      have hcop : IsCoprime (p : ℤ) 2 := hp_prime.coprime_iff_not_dvd.mpr (by
        intro h2
        have : p ≤ 2 := Int.ofNat_le.mp (Int.le_of_dvd (by decide) h2)
        have : 2 ≤ p := (Fact.out : p.Prime).two_le
        omega)
      have hpb' : (p : ℤ) ∣ 2 * (b / 2) := by rwa [hb2]
      exact hcop.dvd_of_dvd_mul_left hpb'
  -- Deduce `p ∣ n`, so `r = padicValNat p n ≥ 1`.
  have hpn : p ∣ n := by
    rw [discr_quadrinomial a b c hn hb] at hpD
    have hunit : IsUnit ((-1 : ℤ) ^ (n * (n - 1) / 2)) := isUnit_one.neg.pow _
    have hpD' := hunit.dvd_mul_left.mp hpD
    have hterm2 : (p : ℤ) ∣ (-1) ^ n * 4 * ((n - 2 : ℤ) ^ (n - 2)) * (b / 2) ^ n :=
      dvd_mul_of_dvd_right (dvd_pow hpb_half (by omega)) _
    have hterm1 : (p : ℤ) ∣ (n : ℤ) ^ n * c ^ (n - 1) := (dvd_add_left hterm2).mp hpD'
    rcases hp_prime.dvd_or_dvd hterm1 with h1 | h2
    · exact Int.natCast_dvd_natCast.mp (hp_prime.dvd_of_dvd_pow h1)
    · exact absurd (hp_prime.dvd_of_dvd_pow h2) hpc
  set r : ℕ := padicValNat p n
  have hr_def : r = multiplicity p n := by
    simp [r, Nat.padicValNat_def]
  have hpr_dvd_n : p ^ r ∣ n := by
    rw [hr_def]
    exact pow_multiplicity_dvd p n
  have hn_eq : p ^ r * (n / p ^ r) = n := Nat.mul_div_cancel' hpr_dvd_n
  set m : ℕ := n / p ^ r
  have hm_ndvd : ¬ p ∣ m := by
    intro hm
    have hdvd1 : p ^ (multiplicity p n + 1) ∣ n := by
      rw [← hr_def, pow_succ, ← hn_eq]
      exact Nat.mul_dvd_mul_left (p ^ r) hm
    exact pow_succ_multiplicity_not_dvd (by omega) hdvd1
  have hr_pos : 1 ≤ r := by
    by_contra! h0
    interval_cases r
    simp only [pow_zero, one_mul] at hn_eq
    exact hm_ndvd (hn_eq ▸ hpn)
  have hm_pos : 0 < m := by
    by_contra! h0
    interval_cases m
    simp only [mul_zero] at hn_eq
    omega
  -- Factor `X^m + C (c : ZMod p)` into distinct monic irreducibles over `ZMod p`.
  have hc_mod_ne : (c : ZMod p) ≠ 0 := by
    rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hsep : Separable (X ^ m + C (c : ZMod p) : (ZMod p)[X]) :=
    separable_X_pow_add_C_zmod hm_ndvd hc_mod_ne
  have hsqf : Squarefree (X ^ m + C (c : ZMod p) : (ZMod p)[X]) := hsep.squarefree
  have hmon_m : (X ^ m + C (c : ZMod p) : (ZMod p)[X]).Monic := by
    have hlt : (C (c : ZMod p)).degree < (X ^ m : (ZMod p)[X]).degree := by
      rw [degree_X_pow]
      exact (degree_C_le).trans_lt (WithBot.coe_lt_coe.mpr hm_pos)
    exact (monic_X_pow m).add_of_left hlt
  obtain ⟨ι, _, _, g, hg_mon, hg_irr, hg_inj, hg_prod⟩ :=
    exists_monic_irr_factorization_of_squarefree hmon_m hsqf
  -- Lift each `g i` to `G i : ℤ[X]`.
  choose G hG using fun i : ι => exists_lift_zmod p (g i)
  have hG_prod_mod : (∏ i : ι, G i).map (Int.castRingHom (ZMod p)) =
      X ^ m + C (c : ZMod p) := by
    rw [Polynomial.map_prod]
    simp only [hG, hg_prod]
  -- Write `X^m + C c = ∏ i, G i + C p * A₁`.
  obtain ⟨A₁, hA₁⟩ := dvd_of_map_zmod_eq_zero (p := p)
    (P := (X ^ m + C c) - ∏ i : ι, G i) (by
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, Int.coe_castRingHom, hG_prod_mod, sub_self])
  have hXm_eq : X ^ m + C c = ∏ i : ι, G i + C (p : ℤ) * A₁ := by
    linear_combination hA₁
  -- Expand `(∏ G i + C p * A₁)^(p^r) = ∏ G i ^ (p^r) + C p * (∏ G i * Q₁ + p * Q₂)`.
  have hpr_ge2 : 2 ≤ p ^ r := by
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp_pos hr_pos
  have hpow_lift :
      ∃ Q₁ Q₂ : ℤ[X],
        (∏ i : ι, G i + C (p : ℤ) * A₁) ^ (p ^ r) =
          ∏ i : ι, G i ^ (p ^ r) +
            C (p : ℤ) * ((∏ i : ι, G i) * Q₁ + C (p : ℤ) * Q₂) := by
    set P₀ := ∏ i : ι, G i
    obtain ⟨k, hk⟩ : ∃ k, p ^ r = k + 1 := ⟨p ^ r - 1, by omega⟩
    rw [hk, add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero,
      Nat.choose_zero_right, Nat.sub_zero, one_mul]
    have h0 : (C (p : ℤ) * A₁) ^ (k + 1) =
        C (p : ℤ) * (C (p : ℤ) * (C ((p : ℤ) ^ (k - 1)) * A₁ ^ (k + 1))) := by
      have hk1 : k - 1 + 2 = k + 1 := by omega
      calc (C (p : ℤ) * A₁) ^ (k + 1)
          = C ((p : ℤ) ^ (k + 1)) * A₁ ^ (k + 1) := by rw [mul_pow, C_pow]
        _ = C ((p : ℤ) ^ (k - 1) * (p : ℤ) ^ 2) * A₁ ^ (k + 1) := by rw [← pow_add, hk1]
        _ = C (p : ℤ) * (C (p : ℤ) * (C ((p : ℤ) ^ (k - 1)) * A₁ ^ (k + 1))) := by
            simp only [C_mul, sq]
            ring
    have hmid :
        ∃ Q₁ : ℤ[X],
          ∑ j ∈ Finset.range k,
              P₀ ^ (j + 1) * (C (p : ℤ) * A₁) ^ (k + 1 - (j + 1)) * ((k + 1).choose (j + 1)) =
            C (p : ℤ) * (P₀ * Q₁) := by
      refine ⟨∑ j ∈ Finset.range k,
        P₀ ^ j * (C (p : ℤ) * A₁) ^ (k + 1 - (j + 1)) *
          C (((k + 1).choose (j + 1) / p : ℕ) : ℤ), ?_⟩
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hdvd : p ∣ (p ^ r).choose (j + 1) :=
        Nat.Prime.dvd_choose_pow Fact.out (by omega) (by omega)
      rw [hk] at hdvd
      have hchoose : ((k + 1).choose (j + 1) : ℤ) =
          (p : ℤ) * (((k + 1).choose (j + 1) / p : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      rw [← Int.cast_natCast ((k + 1).choose (j + 1)), hchoose, Int.cast_mul]
      simp only [Int.cast_natCast, ← C_eq_natCast, pow_succ']
      ring
    obtain ⟨Q₁, hQ₁⟩ := hmid
    refine ⟨Q₁, C ((p : ℤ) ^ (k - 1)) * A₁ ^ (k + 1), ?_⟩
    rw [h0, hQ₁, ← Finset.prod_pow, ← hk]
    ring
  obtain ⟨Q₁, Q₂, hpow_lift⟩ := hpow_lift
  -- Apply Lemma 2.5 to `X^m + C c`.
  obtain ⟨T, hT⟩ := trinomial_comp_X_pow_prime_pow 0 c m 0 p r
  simp only [C_0, zero_mul, add_zero, pow_zero, mul_one] at hT
  have hT' : X ^ n + C c =
      (X ^ m + C c) ^ (p ^ r) + C (p : ℤ) * (X ^ m + C c) * T + C (c + (-c) ^ (p ^ r)) := by
    rw [← hn_eq, mul_comm (p ^ r) m, hT, C_add, C_pow, C_neg]
    ring
  -- Check `p ∣ c + (-c)^(p^r)`.
  have hpc_sum : (p : ℤ) ∣ c + (-c) ^ (p ^ r) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_pow, Int.cast_neg]
    have hflt : ∀ k : ℕ, ((-c : ZMod p)) ^ (p ^ k) = (-c : ZMod p) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
    rw [hflt r]
    ring
  set c₁ : ℤ := (c + (-c) ^ (p ^ r)) / (p : ℤ)
  set b₁ : ℤ := b / (p : ℤ)
  have hc₁_eq : (p : ℤ) * c₁ = c + (-c) ^ (p ^ r) := Int.mul_ediv_cancel' hpc_sum
  have hb₁_eq : (p : ℤ) * b₁ = b := Int.mul_ediv_cancel' hpb
  obtain ⟨a₂, ha₂⟩ := hpa2
  let H : ℤ[X] :=
    (∏ i : ι, G i) * Q₁ + C (p : ℤ) * Q₂ +
      (∏ i : ι, G i) * T + C (p : ℤ) * A₁ * T +
      C ((p : ℤ) * a₂) * X ^ 2 + C b₁ * X + C c₁
  have hH : C (p : ℤ) * H = minpoly ℤ θ.1 - ∏ i : ι, G i ^ (p ^ r) := by
    calc C (p : ℤ) * H
        = (∏ i : ι, G i) * (C (p : ℤ) * Q₁) + C (p : ℤ) * (C (p : ℤ) * Q₂) +
            (∏ i : ι, G i + C (p : ℤ) * A₁) * C (p : ℤ) * T +
            C ((p : ℤ) ^ 2 * a₂) * X ^ 2 + C ((p : ℤ) * b₁) * X + C ((p : ℤ) * c₁) := by
          simp only [H, C_mul, C_pow]
          ring
      _ = ((∏ i : ι, G i + C (p : ℤ) * A₁) ^ (p ^ r) - ∏ i : ι, G i ^ (p ^ r)) +
            (∏ i : ι, G i + C (p : ℤ) * A₁) * C (p : ℤ) * T +
            C ((p : ℤ) ^ 2 * a₂) * X ^ 2 + C ((p : ℤ) * b₁) * X + C ((p : ℤ) * c₁) := by
          rw [hpow_lift]
          ring
      _ = ((X ^ m + C c) ^ (p ^ r) - ∏ i : ι, G i ^ (p ^ r)) +
            (X ^ m + C c) * C (p : ℤ) * T + C a * X ^ 2 + C b * X + C (c + (-c) ^ (p ^ r)) := by
          rw [← hXm_eq, ← ha₂, hb₁_eq, hc₁_eq]
      _ = ((X ^ m + C c) ^ (p ^ r) + C (p : ℤ) * (X ^ m + C c) * T + C (c + (-c) ^ (p ^ r))) +
            C a * X ^ 2 + C b * X - ∏ i : ι, G i ^ (p ^ r) := by
          ring
      _ = (X ^ n + C c) + C a * X ^ 2 + C b * X - ∏ i : ι, G i ^ (p ^ r) := by
          rw [← hT']
      _ = minpoly ℤ θ.1 - ∏ i : ι, G i ^ (p ^ r) := by
          rw [hf, quadrinomial_def]
          ring
  have hf_mod : (minpoly ℤ θ.1).map (Int.castRingHom (ZMod p)) =
      ∏ i : ι, (g i) ^ (p ^ r) := by
    have : (minpoly ℤ θ.1).map (Int.castRingHom (ZMod p)) =
        (∏ i : ι, G i ^ (p ^ r) + C (p : ℤ) * H).map (Int.castRingHom (ZMod p)) := by
      rw [hH, add_sub_cancel]
    rw [this, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom]
    dsimp only
    rw [Int.cast_natCast, ZMod.natCast_self, C_0, zero_mul, add_zero, Polynomial.map_prod]
    simp only [Polynomial.map_pow, hG]
  rw [not_dvd_index_dedekind_iff θ hg_irr hg_mon hg_inj (fun _ => by omega) hG hH]
  have hH_mod : H.map (Int.castRingHom (ZMod p)) =
      (X ^ m + C (c : ZMod p)) *
        (Q₁.map (Int.castRingHom (ZMod p)) + T.map (Int.castRingHom (ZMod p))) +
        (C (b₁ : ZMod p) * X + C (c₁ : ZMod p)) := by
    simp only [H, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, C_0, add_zero, hG_prod_mod]
    ring
  have h_all_iff :
      (∀ i : ι, p ^ r = 1 ∨ ¬ g i ∣ H.map (Int.castRingHom (ZMod p))) ↔
        IsCoprime (C (b₁ : ZMod p) * X + C (c₁ : ZMod p)) (X ^ m + C (c : ZMod p)) := by
    have hpr_ne1 : p ^ r ≠ 1 := by omega
    simp only [hpr_ne1, false_or, hH_mod]
    constructor
    · intro hall
      rw [← hg_prod]
      refine IsCoprime.prod_right fun i _ => ?_
      rw [isCoprime_comm, (hg_irr i).coprime_iff_not_dvd]
      intro hdvd
      apply hall i
      refine dvd_add (dvd_mul_of_dvd_left ?_ _) hdvd
      rw [← hg_prod]
      exact Finset.dvd_prod_of_mem g (Finset.mem_univ i)
    · intro hcop i hdvd
      have hg_dvd_prod : g i ∣ X ^ m + C (c : ZMod p) := by
        rw [← hg_prod]
        exact Finset.dvd_prod_of_mem g (Finset.mem_univ i)
      have hg_dvd_lin : g i ∣ C (b₁ : ZMod p) * X + C (c₁ : ZMod p) :=
        (dvd_add_right (dvd_mul_of_dvd_left hg_dvd_prod _)).mp hdvd
      exact (hg_irr i).not_isUnit (hcop.isUnit_of_dvd' hg_dvd_lin hg_dvd_prod)
  rw [h_all_iff]
  refine ⟨fun hcop => ⟨hr_pos, ?_⟩, fun ⟨_, hcond⟩ => ?_⟩
  · by_cases hpb1 : (p : ℤ) ∣ b₁
    · left
      refine ⟨hpb1, ?_⟩
      have hb1_mod : (b₁ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b₁ p).mpr hpb1
      rw [hb1_mod, C_0, zero_mul, zero_add] at hcop
      intro hpc1
      have hc1_mod : (c₁ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c₁ p).mpr hpc1
      rw [hc1_mod, C_0, isCoprime_zero_left] at hcop
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hcop
      have hdegm : (X ^ m + C (c : ZMod p) : (ZMod p)[X]).natDegree = m := by
        have hlt : (C (c : ZMod p)).natDegree < (X ^ m : (ZMod p)[X]).natDegree := by
          rw [natDegree_X_pow]
          exact (natDegree_C _).le.trans_lt hm_pos
        rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
      omega
    · right
      have hb1_mod : (b₁ : ZMod p) ≠ 0 := by
        rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hlin_eq : C (b₁ : ZMod p) * X + C (c₁ : ZMod p) =
          C (b₁ : ZMod p) * (X - C (-(c₁ : ZMod p) / (b₁ : ZMod p))) := by
        rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hb1_mod, C_neg, sub_neg_eq_add]
      rw [hlin_eq, IsCoprime.mul_left_iff] at hcop
      have heval_ne : (X ^ m + C (c : ZMod p) : (ZMod p)[X]).eval
          (-(c₁ : ZMod p) / (b₁ : ZMod p)) ≠ 0 := by
        intro hev
        have hdvd := Polynomial.dvd_iff_isRoot.mpr hev
        exact (irreducible_X_sub_C _).not_isUnit (hcop.2.isUnit_of_dvd' dvd_rfl hdvd)
      intro hdvd_big
      have hmod0 : ((b₁ * ((-c₁) ^ n + c * b₁ ^ n) : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_big
      push_cast at hmod0
      rcases mul_eq_zero.mp hmod0 with h1 | h2
      · exact hb1_mod h1
      · apply heval_ne
        simp only [eval_add, eval_pow, eval_X, eval_C]
        have hpow_n : (-(c₁ : ZMod p) / (b₁ : ZMod p)) ^ n =
            ((-(c₁ : ZMod p) / (b₁ : ZMod p)) ^ m) ^ (p ^ r) := by
          rw [← pow_mul, mul_comm m (p ^ r), hn_eq]
        have hfro : ∀ y : ZMod p, (y + (c : ZMod p)) ^ (p ^ r) = y ^ (p ^ r) + (c : ZMod p) := by
          intro y
          have h1 : ∀ k : ℕ,
              (y + (c : ZMod p)) ^ (p ^ k) = y ^ (p ^ k) + (c : ZMod p) ^ (p ^ k) := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
                rw [pow_succ, pow_mul, ih, add_pow_char,
                  ← pow_mul, ← pow_succ, ← pow_mul, ← pow_succ]
          have h2 : ∀ k : ℕ, (c : ZMod p) ^ (p ^ k) = (c : ZMod p) := by
            intro k
            induction k with
            | zero => simp
            | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
          rw [h1 r, h2 r]
        have hpow_zero : (((-(c₁ : ZMod p) / (b₁ : ZMod p)) ^ m + (c : ZMod p))) ^ (p ^ r) = 0 := by
          rw [hfro, ← hpow_n, div_pow]
          have : (-(c₁ : ZMod p)) ^ n / (b₁ : ZMod p) ^ n + (c : ZMod p) =
              ((-(c₁ : ZMod p)) ^ n + (c : ZMod p) * (b₁ : ZMod p) ^ n) / (b₁ : ZMod p) ^ n := by
            field_simp
          rw [this, h2, zero_div]
        by_contra h0
        exact pow_ne_zero _ h0 hpow_zero
  · rcases hcond with ⟨hpb1, hnpc1⟩ | hndvd_big
    · have hb1_mod : (b₁ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b₁ p).mpr hpb1
      have hc1_mod : (c₁ : ZMod p) ≠ 0 := by
        rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [hb1_mod, C_0, zero_mul, zero_add]
      refine ⟨C (c₁ : ZMod p)⁻¹, 0, ?_⟩
      rw [← C_mul, inv_mul_cancel₀ hc1_mod, C_1, zero_mul, add_zero]
    · have hb1_mod : (b₁ : ZMod p) ≠ 0 := by
        intro h0
        apply hndvd_big
        exact dvd_mul_of_dvd_left ((ZMod.intCast_zmod_eq_zero_iff_dvd b₁ p).mp h0) _
      have hlin_eq : C (b₁ : ZMod p) * X + C (c₁ : ZMod p) =
          C (b₁ : ZMod p) * (X - C (-(c₁ : ZMod p) / (b₁ : ZMod p))) := by
        rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hb1_mod, C_neg, sub_neg_eq_add]
      rw [hlin_eq]
      have hcop_b1 : IsCoprime (C (b₁ : ZMod p)) (X ^ m + C (c : ZMod p)) :=
        ⟨C (b₁ : ZMod p)⁻¹, 0, by rw [← C_mul, inv_mul_cancel₀ hb1_mod, C_1, zero_mul, add_zero]⟩
      refine IsCoprime.mul_left hcop_b1 ?_
      refine Polynomial.isCoprime_X_sub_C_of_isUnit_eval (Ne.isUnit ?_)
      intro hev
      apply hndvd_big
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hpow_n : (-(c₁ : ZMod p) / (b₁ : ZMod p)) ^ n =
          ((-(c₁ : ZMod p) / (b₁ : ZMod p)) ^ m) ^ (p ^ r) := by
        rw [← pow_mul, mul_comm m (p ^ r), hn_eq]
      have hfro : ∀ y : ZMod p, (y + (c : ZMod p)) ^ (p ^ r) = y ^ (p ^ r) + (c : ZMod p) := by
        intro y
        have h1 : ∀ k : ℕ, (y + (c : ZMod p)) ^ (p ^ k) = y ^ (p ^ k) + (c : ZMod p) ^ (p ^ k) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
              rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_succ, ← pow_mul, ← pow_succ]
        have h2 : ∀ k : ℕ, (c : ZMod p) ^ (p ^ k) = (c : ZMod p) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
        rw [h1 r, h2 r]
      have h0 : ((X ^ m + C (c : ZMod p) : (ZMod p)[X]).eval
          (-(c₁ : ZMod p) / (b₁ : ZMod p))) ^ (p ^ r) = 0 := by
        rw [hev, zero_pow (pow_ne_zero r (Fact.out : p.Prime).ne_zero)]
      simp only [eval_add, eval_pow, eval_X, eval_C] at h0
      rw [hfro, ← hpow_n, div_pow] at h0
      have hnum0 : (-(c₁ : ZMod p)) ^ n + (c : ZMod p) * (b₁ : ZMod p) ^ n = 0 := by
        have := congrArg (· * (b₁ : ZMod p) ^ n) h0
        simp only [zero_mul] at this
        rwa [add_mul, div_mul_cancel₀ _ (pow_ne_zero n hb1_mod)] at this
      rw [hnum0, mul_zero]

end Papers.arxiv_2303_03138
