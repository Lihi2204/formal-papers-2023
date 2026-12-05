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

public import Papers.arxiv_2303_03138.ErrataCounterexamples
public import Papers.arxiv_2303_03138.WorkedExamples
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Wild
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Factorization
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.Ideal.PrimesOver

/-!
# Worked Examples Re-export and Joint-Hypothesis Non-Vacuity Witnesses

This file publicly re-exports `Papers.«arxiv-2303.03138».WorkedExamples` and
`Papers.«arxiv-2303.03138».ErrataCounterexamples`, and provides unconditional, non-degenerate
joint-hypothesis witness theorems (`nonvacuity_*`) for every main theorem and corollary in the
formalization of Jakhar, Kaur, and Kumar (`arXiv:2303.03138`).

All declarations live in `namespace Papers.«arxiv-2303.03138»` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Main results

* `Papers.«arxiv-2303.03138».nonvacuity_isCoprime_mod_two_aux`: witness for Lemma 2.3.
* `Papers.«arxiv-2303.03138».nonvacuity_not_dvd_index_dedekind_iff`: witness for Theorem 2.4.
* `Papers.«arxiv-2303.03138».nonvacuity_padicValNat_discr_eq_sum_tame`: witness for Theorem 2.6.
* `Papers.«arxiv-2303.03138».nonvacuity_dvd_sq_discr_quadrinomial_iff`: witness for Lemma 2.2(2).
* `Papers.«arxiv-2303.03138».nonvacuity_quadrinomial_mod_prime_double_root_factor`: witness for
  modulo-`p` double-root factorization.
* `Papers.«arxiv-2303.03138».nonvacuity_theorem1_1_all_cases`: witnesses for all 5 cases of
  Theorem 1.1 (`not_dvd_index_iff_conditions`).
* `Papers.«arxiv-2303.03138».nonvacuity_corollaries`: witnesses for Corollaries 1.2, 1.3 (`n = 2`
  and `n = 3`), and 1.4.
* `Papers.«arxiv-2303.03138».nonvacuity_discriminant_power`: witnesses for Proposition 1.5 and
  Corollary 1.6.
* `Papers.«arxiv-2303.03138».nonvacuity_local_ramification`: witnesses for the local ramification
  and inertia bounds (`sum_ramification_mul_inertia_le_two` and
  `ramificationIdx_eq_one_of_residue_ne`).
-/

public section

open Polynomial IsDedekindDomain TauCeti.NumberField
open scoped AdicCompletionExtension ValuativeRel IsLocalRing NumberField

namespace Papers.arxiv_2303_03138

/-! ### Public irreducibility/field witnesses and private local-degree helpers -/

theorem irreducible_quadrinomial_4_4_1_4 :
    Irreducible ((quadrinomial 4 4 1 4).map (algebraMap ℤ ℚ)) := by
  set f : ℤ[X] := quadrinomial 4 4 1 4
  have hf_mon : f.Monic := monic_quadrinomial 4 4 1 (by omega)
  set g : ℤ[X] := f.comp (X - 1)
  have hg_eq : g = X ^ 4 - C 4 * X ^ 3 + C 10 * X ^ 2 - C 8 * X + C 2 := by
    simp only [g, f, quadrinomial_def, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.X_pow_comp, Polynomial.C_comp, Polynomial.X_comp]
    simp only [map_ofNat, C_1]
    ring
  have hg_mon : g.Monic :=
    hf_mon.comp (monic_X_sub_C 1) (by
      rw [show (X - 1 : ℤ[X]) = X - C 1 by simp, natDegree_X_sub_C]; decide)
  have hg_deg : g.natDegree = 4 := by
    rw [Polynomial.natDegree_comp, natDegree_quadrinomial 4 4 1 (by omega),
      show (X - 1 : ℤ[X]) = X - C 1 by simp, natDegree_X_sub_C, mul_one]
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_two)
  have heis : g.IsEisensteinAt P := by
    refine hg_mon.isEisensteinAt_of_mem_of_notMem hP_prime.ne_top ?_ ?_
    · intro k hk
      rw [hg_deg] at hk
      rw [Ideal.mem_span_singleton, hg_eq]
      interval_cases k <;>
        simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] <;> decide
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hg_eq]
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      decide
  have hg_irr : Irreducible g := heis.irreducible hP_prime hg_mon.isPrimitive (by omega)
  have hf_irr : Irreducible f := by
    refine ⟨fun hu => hg_irr.1 (hu.map (Polynomial.compRingHom (X - 1))), fun u v huv => ?_⟩
    have hg_uv : g = u.comp (X - 1) * v.comp (X - 1) := by
      simp only [g, huv, Polynomial.mul_comp]
    have hcomp_id : ∀ w : ℤ[X], (w.comp (X - 1)).comp (X + 1) = w := fun w => by
      rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
        add_sub_cancel_right, Polynomial.comp_X]
    rcases hg_irr.isUnit_or_isUnit hg_uv with hu | hv
    · exact Or.inl (hcomp_id u ▸ hu.map (Polynomial.compRingHom (X + 1)))
    · exact Or.inr (hcomp_id v ▸ hv.map (Polynomial.compRingHom (X + 1)))
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_mon.isPrimitive).mp
    hf_irr

theorem irreducible_X_sq_sub_two :
    Irreducible ((X ^ 2 - C (2 : ℤ)).map (algebraMap ℤ ℚ)) := by
  set f : ℤ[X] := X ^ 2 - C 2
  have hf_mon : f.Monic := monic_X_pow_sub_C 2 (by decide : 2 ≠ 0)
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_two)
  have heis : f.IsEisensteinAt P := by
    refine hf_mon.isEisensteinAt_of_mem_of_notMem hP_prime.ne_top ?_ ?_
    · intro k hk
      rw [natDegree_X_pow_sub_C] at hk
      rw [Ideal.mem_span_singleton]
      interval_cases k <;> simp [f]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp [f]
  have hf_irr : Irreducible f :=
    heis.irreducible hP_prime hf_mon.isPrimitive (by rw [natDegree_X_pow_sub_C]; decide)
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_mon.isPrimitive).mp
    hf_irr

/-- The quadratic polynomial `X^2 - 2 ∈ ℤ[X]` used as a base witness for Corollary 1.3. -/
@[expose] noncomputable def quadTwoPoly : ℤ[X] := X ^ 2 - C 2

/-- The quadratic number field `ℚ[X]/(X^2 - 2)`. -/
abbrev quadTwoRootField : Type :=
  AdjoinRoot (quadTwoPoly.map (algebraMap ℤ ℚ))

/-- `quadTwoRootField` is a `NumberField`. -/
theorem numberFieldOfXSqSubTwo
    (h : Fact (Irreducible (quadTwoPoly.map (algebraMap ℤ ℚ)))) :
    NumberField quadTwoRootField := by
  have hirr : Irreducible (quadTwoPoly.map (algebraMap ℤ ℚ)) := h.out
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  have : Module.Finite ℚ quadTwoRootField := Module.Finite.of_basis pb.basis
  exact {
    to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
    to_finiteDimensional := inferInstance
  }

private theorem finrank_quadrinomialRootField {a b c : ℤ} {n : ℕ} (hn : 3 ≤ n)
    [Fact (Irreducible ((quadrinomial a b c n).map (algebraMap ℤ ℚ)))] :
    let _ := numberFieldOfQuadrinomial (a := a) (b := b) (c := c) (n := n)
    Module.finrank ℚ (quadrinomialRootField a b c n) = n := by
  let _ := numberFieldOfQuadrinomial (a := a) (b := b) (c := c) (n := n)
  let K := quadrinomialRootField a b c n
  let θ := quadrinomialPrimitiveElement (a := a) (b := b) (c := c) hn
  have hf : minpoly ℤ θ.1 = quadrinomial a b c n :=
    minpoly_quadrinomialPrimitiveElement hn
  have hdeg_θ : (minpoly ℚ (θ.1 : K)).natDegree = n := by
    have hintK : IsIntegral ℤ (θ.1 : K) :=
      (IsIntegral.of_finite ℤ θ.1).map (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
    have hm1 : minpoly ℚ (θ.1 : K) = (minpoly ℤ (θ.1 : K)).map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) hintK
    have hm2 : minpoly ℤ (θ.1 : K) = minpoly ℤ θ.1 :=
      minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective (𝓞 K) K) θ.1
    rw [hm1, hm2, hf, (monic_quadrinomial a b c hn).natDegree_map,
      natDegree_quadrinomial a b c hn]
  have hadj_ℚ : IntermediateField.adjoin ℚ {(θ.1 : K)} = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsIntegral.of_finite ℚ _).isAlgebraic]
    exact θ.2
  have h1 := IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ (θ.1 : K))
  rw [hadj_ℚ, IntermediateField.topEquiv.toLinearEquiv.finrank_eq] at h1
  exact h1.trans hdeg_θ

attribute [local instance] Fintype.ofFinite in
private theorem sum_ramification_mul_inertia_over_spec {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    ∑ w : {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal},
      w.1.asIdeal.ramificationIdx ℤ * w.1.asIdeal.inertiaDeg ℤ = Module.finrank ℚ K := by
  have hfin : ∀ w : {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal},
      w.1.asIdeal.ramificationIdx ℤ * w.1.asIdeal.inertiaDeg ℤ =
        Module.finrank (v.adicCompletion ℚ) (w.1.adicCompletion K) := fun w => by
    rw [HeightOneSpectrum.finrank_adicCompletion v w.1,
      Ideal.ramificationIdx_ringOfIntegers_rat_eq_int w.1.asIdeal,
      Ideal.inertiaDeg_ringOfIntegers_rat_eq_int w.1.asIdeal]
  simp_rw [hfin]
  exact v.sum_finrank_adicCompletion_of_finite (K := ℚ) (B := 𝓞 K) (L := K)

/-! ### Joint-hypothesis non-vacuity witnesses -/

/-- Non-vacuity witness for `isCoprime_mod_two_aux` (`a = 5, b = 10, c = 5, n = 4`). -/
theorem nonvacuity_isCoprime_mod_two_aux :
    ¬ (2 : ℤ) ∣ 5 * 5 ∧
      (2 : ℤ) ∣ 10 ∧
      ¬ (4 : ℤ) ∣ 10 ∧
      Even (4 : ℕ) ∧
      2 < (4 : ℕ) ∧
      ((5 : ℤ) % 4 = 1 ∨ (5 : ℤ) % 4 = 1) ∧
      IsCoprime ((modTwoAuxPoly 5 10 5).map (Int.castRingHom (ZMod 2)))
        ((X ^ (4 / 2) + C (5 : ℤ) * X + C (5 : ℤ)).map (Int.castRingHom (ZMod 2))) := by
  have hac : ¬ (2 : ℤ) ∣ 5 * 5 := by decide
  have hb2 : (2 : ℤ) ∣ 10 := by decide
  have hb4 : ¬ (4 : ℤ) ∣ 10 := by decide
  have heven : Even (4 : ℕ) := by decide
  have hn2 : 2 < (4 : ℕ) := by omega
  have hmod : (5 : ℤ) % 4 = 1 ∨ (5 : ℤ) % 4 = 1 := Or.inl (by decide)
  exact ⟨hac, hb2, hb4, heven, hn2, hmod,
    (isCoprime_mod_two_aux hac hb2 hb4 heven hn2).mpr hmod⟩

/-- Non-vacuity witness for `not_dvd_index_dedekind_iff`
(`K = quadrinomialRootField 5 10 5 7`, `p = 5`). -/
theorem nonvacuity_not_dvd_index_dedekind_iff :
    have : Fact (Irreducible ((quadrinomial 5 10 5 7).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 5)
        (by decide) (by decide) (by decide) (by decide)⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ := numberFieldOfQuadrinomial (a := 5) (b := 10) (c := 5) (n := 7)
    let θ := quadrinomialPrimitiveElement (a := 5) (b := 10) (c := 5) (by omega : 3 ≤ 7)
    let φ : Unit → (ZMod 5)[X] := fun _ => X
    let e : Unit → ℕ := fun _ => 7
    let Φ : Unit → ℤ[X] := fun _ => X
    let H : ℤ[X] := X ^ 2 + C 2 * X + 1
    (∀ i, Irreducible (φ i)) ∧
      (∀ i, (φ i).Monic) ∧
      Function.Injective φ ∧
      (∀ i, 0 < e i) ∧
      (∀ i, (Φ i).map (Int.castRingHom (ZMod 5)) = φ i) ∧
      C (5 : ℤ) * H = minpoly ℤ θ.1 - ∏ i, Φ i ^ e i ∧
      (∀ i, e i = 1 ∨ ¬ φ i ∣ H.map (Int.castRingHom (ZMod 5))) ∧
      ¬ 5 ∣ θ.index := by
  have : Fact (Irreducible ((quadrinomial 5 10 5 7).map (algebraMap ℤ ℚ))) :=
    ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 5)
      (by decide) (by decide) (by decide) (by decide)⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ := numberFieldOfQuadrinomial (a := 5) (b := 10) (c := 5) (n := 7)
  let θ := quadrinomialPrimitiveElement (a := 5) (b := 10) (c := 5) (by omega : 3 ≤ 7)
  let φ : Unit → (ZMod 5)[X] := fun _ => X
  let e : Unit → ℕ := fun _ => 7
  let Φ : Unit → ℤ[X] := fun _ => X
  let H : ℤ[X] := X ^ 2 + C 2 * X + 1
  have hφ : ∀ i, Irreducible (φ i) := fun _ => irreducible_X
  have hφm : ∀ i, (φ i).Monic := fun _ => monic_X
  have hinj : Function.Injective φ := fun _ _ _ => rfl
  have he : ∀ i, 0 < e i := fun _ => by decide
  have hΦ : ∀ i, (Φ i).map (Int.castRingHom (ZMod 5)) = φ i := fun _ => by simp [Φ, φ]
  have hf : minpoly ℤ θ.1 = quadrinomial 5 10 5 7 :=
    minpoly_quadrinomialPrimitiveElement (by omega)
  have hH : C (5 : ℤ) * H = minpoly ℤ θ.1 - ∏ i, Φ i ^ e i := by
    rw [hf, quadrinomial_def]
    simp only [H, Φ, e, Fintype.univ_punit, Finset.prod_singleton, map_ofNat]
    ring
  have hrhs : ∀ i, e i = 1 ∨ ¬ φ i ∣ H.map (Int.castRingHom (ZMod 5)) := by
    intro _
    right
    rw [Polynomial.X_dvd_iff]
    simp [H]
  exact ⟨hφ, hφm, hinj, he, hΦ, hH, hrhs,
    (not_dvd_index_dedekind_iff θ hφ hφm hinj he hΦ hH).mpr hrhs⟩

attribute [local instance] Fintype.ofFinite in
private theorem nonvacuity_padicValNat_discr_eq_sum_tame_of_nf {K : Type*} [Field K]
    [NumberField K] (hfin7 : Module.finrank ℚ K = 7)
    (hd_abs : (NumberField.discr K).natAbs = 7 ^ 7 * 11 * 79)
    (hmax11 : (Ideal.span {(11 : ℤ)}).IsMaximal) :
    (∀ P ∈ (Ideal.span {(11 : ℤ)}).primesOver (𝓞 K), ¬ 11 ∣ P.ramificationIdx ℤ) ∧
      padicValNat 11 (NumberField.discr K).natAbs = 1 ∧
      ∑ P ∈ ((Ideal.span {(11 : ℤ)}).primesOver (𝓞 K)).toFinset,
        P.inertiaDeg ℤ * (P.ramificationIdx ℤ - 1) = 1 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨v, hv_norm⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq (by decide : Nat.Prime 11)
  have : Finite (𝓞 ℚ ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have hp_mem_v : ((11 : ℕ) : 𝓞 ℚ) ∈ v.asIdeal :=
    (Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd v).mpr hv_norm.dvd
  have hv_over : Ideal.span {(11 : ℤ)} = v.asIdeal.under ℤ :=
    hmax11.eq_of_le (Ideal.IsPrime.under ℤ v.asIdeal).ne_top
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem_v))
  have : v.asIdeal.LiesOver (Ideal.span {(11 : ℤ)}) := ⟨hv_over⟩
  have hprimes_eq : (Ideal.span {(11 : ℤ)}).primesOver (𝓞 K) = v.asIdeal.primesOver (𝓞 K) :=
    (Ideal.primesOver_under_ringOfIntegers_rat_eq (p := Ideal.span {(11 : ℤ)}) (S := 𝓞 K)
      v.asIdeal).symm
  have hsum7 := (sum_ramification_mul_inertia_over_spec (K := K) v).trans hfin7
  have htame : ∀ P ∈ (Ideal.span {(11 : ℤ)}).primesOver (𝓞 K), ¬ 11 ∣ P.ramificationIdx ℤ := by
    intro P hP hdiv
    rw [hprimes_eq] at hP
    let w : {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal} :=
      (HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 K) v).symm ⟨P, hP⟩
    have hw_as : w.1.asIdeal = P := by simp [w]
    have hle7 : w.1.asIdeal.ramificationIdx ℤ * w.1.asIdeal.inertiaDeg ℤ ≤ 7 :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)).trans hsum7.le
    have hf_pos : 1 ≤ w.1.asIdeal.inertiaDeg ℤ := by
      rw [← Ideal.inertiaDeg_ringOfIntegers_rat_eq_int,
        ← HeightOneSpectrum.finrank_residueField_adicCompletion (K := ℚ) (L := K) v w.1]
      exact Module.finrank_pos
    have he_pos : 1 ≤ w.1.asIdeal.ramificationIdx ℤ := by
      have h0 : w.1.asIdeal.ramificationIdx ℤ ≠ 0 := by
        rw [← Ideal.ramificationIdx_ringOfIntegers_rat_eq_int,
          ← HeightOneSpectrum.ramificationIndex_adicCompletion (K := ℚ) (L := K) v w.1]
        exact TauCeti.ramificationIndex_pos.ne'
      omega
    have he_le7 : w.1.asIdeal.ramificationIdx ℤ ≤ 7 := by nlinarith
    rw [hw_as] at he_pos he_le7
    have h11_le : 11 ≤ P.ramificationIdx ℤ := Nat.le_of_dvd he_pos hdiv
    omega
  have hv11 : padicValNat 11 (NumberField.discr K).natAbs = 1 := by
    rw [hd_abs, Nat.padicValNat_def, Nat.multiplicity_mul (by decide) (by decide),
      Nat.multiplicity_mul (by decide) (by decide),
      multiplicity_eq_zero_of_not_dvd (by decide),
      Nat.multiplicity_self (by decide),
      multiplicity_eq_zero_of_not_dvd (by decide), zero_add, add_zero]
  exact ⟨htame, hv11, (padicValNat_discr_eq_sum_tame K 11 htame).symm.trans hv11⟩

local instance instIsMaximalSpan11 : (Ideal.span {(11 : ℤ)}).IsMaximal :=
  @Int.ideal_span_isMaximal_of_prime 11 ⟨by decide⟩ in
/-- Non-vacuity witness for `padicValNat_discr_eq_sum_tame`
(`K = quadrinomialRootField 7 14 7 7`, `p = 11`). -/
theorem nonvacuity_padicValNat_discr_eq_sum_tame :
    have : Fact (Irreducible ((quadrinomial 7 14 7 7).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 7)
        (by decide) (by decide) (by decide) (by decide)⟩
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    let _ := numberFieldOfQuadrinomial (a := 7) (b := 14) (c := 7) (n := 7)
    (∀ P ∈ (Ideal.span {(11 : ℤ)}).primesOver (𝓞 (quadrinomialRootField 7 14 7 7)),
      ¬ 11 ∣ P.ramificationIdx ℤ) ∧
      padicValNat 11 (NumberField.discr (quadrinomialRootField 7 14 7 7)).natAbs = 1 ∧
      ∑ P ∈ ((Ideal.span {(11 : ℤ)}).primesOver
          (𝓞 (quadrinomialRootField 7 14 7 7))).toFinset,
        P.inertiaDeg ℤ * (P.ramificationIdx ℤ - 1) = 1 := by
  have : Fact (Irreducible ((quadrinomial 7 14 7 7).map (algebraMap ℤ ℚ))) :=
    ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 7)
      (by decide) (by decide) (by decide) (by decide)⟩
  let _ := numberFieldOfQuadrinomial (a := 7) (b := 14) (c := 7) (n := 7)
  exact nonvacuity_padicValNat_discr_eq_sum_tame_of_nf
    (finrank_quadrinomialRootField (by omega : 3 ≤ 7)) example1_c7.2.2 inferInstance

/-- Non-vacuity witness for `dvd_sq_discr_quadrinomial_iff` and
`dvd_sq_discr_quadrinomial_iff_eval_zmod` (`a = 2, b = 4, c = 2, n = 7, p = 3`). -/
theorem nonvacuity_dvd_sq_discr_quadrinomial_iff :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    3 ≤ (7 : ℕ) ∧
      (4 : ℤ) ^ 2 = 4 * 2 * 2 ∧
      ¬ (3 : ℤ) ∣ 4 * ((7 : ℕ) - 2) ∧
      (3 : ℤ) ^ 2 ∣ (quadrinomial 2 4 2 7).discr ∧
      (3 : ℤ) ^ 2 ∣ quadrinomialEvalNum 2 4 2 7 ∧
      ((quadrinomial 2 4 2 7).map (Int.castRingHom (ZMod (3 ^ 2)))).eval
        (-(7 : ZMod (3 ^ 2)) * (4 : ZMod (3 ^ 2)) *
          (2 * (2 : ZMod (3 ^ 2)) * ((7 : ZMod (3 ^ 2)) - 2))⁻¹) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3D : (3 : ℤ) ^ 2 ∣ (quadrinomial 2 4 2 7).discr := by
    have hdiscr := example1_discr 2
    norm_num at hdiscr
    rw [hdiscr]
    norm_num
  exact ⟨by omega, by norm_num, by decide, h3D,
    (dvd_sq_discr_quadrinomial_iff (p := 3) (by omega) (by norm_num) (by decide)).mp h3D,
    (dvd_sq_discr_quadrinomial_iff_eval_zmod (p := 3) (by omega) (by norm_num)
      (by decide)).mp h3D⟩

/-- Non-vacuity witness for `quadrinomial_mod_prime_double_root_factor`
(`a = 2, b = 4, c = 2, n = 7, p = 3`). -/
theorem nonvacuity_quadrinomial_mod_prime_double_root_factor :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    3 ≤ (7 : ℕ) ∧
      (4 : ℤ) ^ 2 = 4 * 2 * 2 ∧
      (3 : ℤ) ∣ (quadrinomial 2 4 2 7).discr ∧
      ¬ (3 : ℤ) ∣ 4 ∧
      (3 ≠ 2 ∧ ¬ 3 ∣ 7 ∧ ¬ (3 : ℤ) ∣ (7 - 2 : ℤ) ∧
        ∃ (u : ZMod 3) (hbar : (ZMod 3)[X]),
          u = -((7 : ZMod 3) * (4 : ZMod 3)) / (2 * ((7 : ZMod 3) - 2) * (2 : ZMod 3)) ∧
          hbar.Monic ∧ Separable hbar ∧ hbar.eval u ≠ 0 ∧
          (quadrinomial 2 4 2 7).map (Int.castRingHom (ZMod 3)) = (X - C u) ^ 2 * hbar) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3D : (3 : ℤ) ∣ (quadrinomial 2 4 2 7).discr := by
    have hdiscr := example1_discr 2
    norm_num at hdiscr
    rw [hdiscr]
    norm_num
  exact ⟨by omega, by norm_num, h3D, by decide,
    quadrinomial_mod_prime_double_root_factor (by omega) (by norm_num) h3D (by decide)⟩

/-- Non-vacuity witness covering all 5 cases of `not_dvd_index_iff_conditions` (Theorem 1.1) on
irreducible quadrinomial number fields:
* Case (1): `(5, 10, 5, 7)` at `p = 5`;
* Case (2): `(4, 4, 1, 4)` at `p = 2`;
* Case (3): `(1, 6, 9, 5)` at `p = 3`;
* Case (4): `(5, 10, 5, 4)` at `p = 2`;
* Case (5): `(2, 4, 2, 7)` at `p = 3`. -/
theorem nonvacuity_theorem1_1_all_cases :
    (have : Fact (Irreducible ((quadrinomial 5 10 5 7).map (algebraMap ℤ ℚ))) :=
       ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 5)
         (by decide) (by decide) (by decide) (by decide)⟩
     have : Fact (Nat.Prime 5) := ⟨by decide⟩
     let _ := numberFieldOfQuadrinomial (a := 5) (b := 10) (c := 5) (n := 7)
     let θ := quadrinomialPrimitiveElement (a := 5) (b := 10) (c := 5) (by omega : 3 ≤ 7)
     (10 : ℤ) ^ 2 = 4 * 5 * 5 ∧ minpoly ℤ θ.1 = quadrinomial 5 10 5 7 ∧
       (5 : ℤ) ∣ 5 ∧ (5 : ℤ) ∣ 5 ∧ (5 : ℤ) ∣ (quadrinomial 5 10 5 7).discr ∧
       SatisfiesIndexCondition 5 10 5 7 5 ∧ ¬ 5 ∣ θ.index) ∧
    (have : Fact (Irreducible ((quadrinomial 4 4 1 4).map (algebraMap ℤ ℚ))) :=
       ⟨irreducible_quadrinomial_4_4_1_4⟩
     have : Fact (Nat.Prime 2) := ⟨by decide⟩
     let _ := numberFieldOfQuadrinomial (a := 4) (b := 4) (c := 1) (n := 4)
     let θ := quadrinomialPrimitiveElement (a := 4) (b := 4) (c := 1) (by omega : 3 ≤ 4)
     (4 : ℤ) ^ 2 = 4 * 4 * 1 ∧ minpoly ℤ θ.1 = quadrinomial 4 4 1 4 ∧
       (2 : ℤ) ∣ 4 ∧ ¬ (2 : ℤ) ∣ 1 ∧ (2 : ℤ) ∣ (quadrinomial 4 4 1 4).discr ∧
       SatisfiesIndexCondition 4 4 1 4 2 ∧ ¬ 2 ∣ θ.index) ∧
    (have : Fact (Irreducible ((quadrinomial 1 6 9 5).map (algebraMap ℤ ℚ))) :=
       ⟨irreducible_quadrinomial_1_6_9_5⟩
     have : Fact (Nat.Prime 3) := ⟨by decide⟩
     let _ := numberFieldOfQuadrinomial (a := 1) (b := 6) (c := 9) (n := 5)
     let θ := quadrinomialPrimitiveElement (a := 1) (b := 6) (c := 9) (by omega : 3 ≤ 5)
     (6 : ℤ) ^ 2 = 4 * 1 * 9 ∧ minpoly ℤ θ.1 = quadrinomial 1 6 9 5 ∧
       ¬ (3 : ℤ) ∣ 1 ∧ (3 : ℤ) ∣ 9 ∧ (3 : ℤ) ∣ (quadrinomial 1 6 9 5).discr ∧
       ¬ SatisfiesIndexCondition 1 6 9 5 3 ∧ 3 ∣ θ.index) ∧
    (have : Fact (Irreducible ((quadrinomial 5 10 5 4).map (algebraMap ℤ ℚ))) :=
       ⟨irreducible_quadrinomial_5_10_5_4⟩
     have : Fact (Nat.Prime 2) := ⟨by decide⟩
     let _ := numberFieldOfQuadrinomial (a := 5) (b := 10) (c := 5) (n := 4)
     let θ := quadrinomialPrimitiveElement (a := 5) (b := 10) (c := 5) (by omega : 3 ≤ 4)
     (10 : ℤ) ^ 2 = 4 * 5 * 5 ∧ minpoly ℤ θ.1 = quadrinomial 5 10 5 4 ∧
       ¬ (2 : ℤ) ∣ 5 * 5 ∧ (2 : ℤ) ∣ (quadrinomial 5 10 5 4).discr ∧
       SatisfiesIndexCondition 5 10 5 4 2 ∧ ¬ 2 ∣ θ.index) ∧
    (have : Fact (Irreducible ((quadrinomial 2 4 2 7).map (algebraMap ℤ ℚ))) :=
       ⟨irreducible_quadrinomial_of_eisenstein (by omega) Nat.prime_two
         (by decide) (by decide) (by decide) (by decide)⟩
     have : Fact (Nat.Prime 3) := ⟨by decide⟩
     let _ := numberFieldOfQuadrinomial (a := 2) (b := 4) (c := 2) (n := 7)
     let θ := quadrinomialPrimitiveElement (a := 2) (b := 4) (c := 2) (by omega : 3 ≤ 7)
     (4 : ℤ) ^ 2 = 4 * 2 * 2 ∧ minpoly ℤ θ.1 = quadrinomial 2 4 2 7 ∧
       ¬ (3 : ℤ) ∣ 4 ∧ (3 : ℤ) ∣ (quadrinomial 2 4 2 7).discr ∧
       ¬ SatisfiesIndexCondition 2 4 2 7 3 ∧ 3 ∣ θ.index) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : Fact (Irreducible ((quadrinomial 5 10 5 7).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 5)
        (by decide) (by decide) (by decide) (by decide)⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ := numberFieldOfQuadrinomial (a := 5) (b := 10) (c := 5) (n := 7)
    let θ := quadrinomialPrimitiveElement (a := 5) (b := 10) (c := 5) (by omega : 3 ≤ 7)
    have hf : minpoly ℤ θ.1 = quadrinomial 5 10 5 7 :=
      minpoly_quadrinomialPrimitiveElement (by omega)
    have hD : (5 : ℤ) ∣ (quadrinomial 5 10 5 7).discr := by
      have hdiscr := example1_discr 5
      norm_num at hdiscr
      rw [hdiscr]
      norm_num
    have hcond : SatisfiesIndexCondition 5 10 5 7 5 := by
      rw [SatisfiesIndexCondition_def]; norm_num
    exact ⟨by norm_num, hf, by decide, by decide, hD, hcond,
      (not_dvd_index_iff_conditions θ (by omega) (by norm_num) hf hD).mpr hcond⟩
  · have : Fact (Irreducible ((quadrinomial 4 4 1 4).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_4_4_1_4⟩
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    let _ := numberFieldOfQuadrinomial (a := 4) (b := 4) (c := 1) (n := 4)
    let θ := quadrinomialPrimitiveElement (a := 4) (b := 4) (c := 1) (by omega : 3 ≤ 4)
    have hf : minpoly ℤ θ.1 = quadrinomial 4 4 1 4 :=
      minpoly_quadrinomialPrimitiveElement (by omega)
    have hD : (2 : ℤ) ∣ (quadrinomial 4 4 1 4).discr := by
      rw [discr_quadrinomial 4 4 1 (by omega) (by norm_num)]; norm_num
    have hr24 : padicValNat 2 4 = 2 := by
      rw [Nat.padicValNat_def, show (4 : ℕ) = 2 ^ 2 by rfl, Nat.multiplicity_pow,
        Nat.multiplicity_self (by decide : 1 < 2), mul_one]
    have hcond : SatisfiesIndexCondition 4 4 1 4 2 := by
      rw [SatisfiesIndexCondition_def, hr24]; norm_num
    exact ⟨by norm_num, hf, by decide, by decide, hD, hcond,
      (not_dvd_index_iff_conditions θ (by omega) (by norm_num) hf hD).mpr hcond⟩
  · have : Fact (Irreducible ((quadrinomial 1 6 9 5).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_1_6_9_5⟩
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ := numberFieldOfQuadrinomial (a := 1) (b := 6) (c := 9) (n := 5)
    let θ := quadrinomialPrimitiveElement (a := 1) (b := 6) (c := 9) (by omega : 3 ≤ 5)
    have hf : minpoly ℤ θ.1 = quadrinomial 1 6 9 5 :=
      minpoly_quadrinomialPrimitiveElement (by omega)
    obtain ⟨_, h3D, _, _, _, _, _, h3ind⟩ := erratum1_counterexample
    have hncond : ¬ SatisfiesIndexCondition 1 6 9 5 3 := by
      rw [SatisfiesIndexCondition_def]; norm_num
    exact ⟨by norm_num, hf, by decide, by decide, h3D, hncond, h3ind⟩
  · have : Fact (Irreducible ((quadrinomial 5 10 5 4).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_5_10_5_4⟩
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    let _ := numberFieldOfQuadrinomial (a := 5) (b := 10) (c := 5) (n := 4)
    let θ := quadrinomialPrimitiveElement (a := 5) (b := 10) (c := 5) (by omega : 3 ≤ 4)
    have hf : minpoly ℤ θ.1 = quadrinomial 5 10 5 4 :=
      minpoly_quadrinomialPrimitiveElement (by omega)
    have hD : (2 : ℤ) ∣ (quadrinomial 5 10 5 4).discr := by
      rw [discr_quadrinomial 5 10 5 (by omega) (by norm_num)]; norm_num
    have hcond : SatisfiesIndexCondition 5 10 5 4 2 := by
      rw [SatisfiesIndexCondition_def]; norm_num
    exact ⟨by norm_num, hf, by decide, hD, hcond,
      (not_dvd_index_iff_conditions θ (by omega) (by norm_num) hf hD).mpr hcond⟩
  · have : Fact (Irreducible ((quadrinomial 2 4 2 7).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_of_eisenstein (by omega) Nat.prime_two
        (by decide) (by decide) (by decide) (by decide)⟩
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ := numberFieldOfQuadrinomial (a := 2) (b := 4) (c := 2) (n := 7)
    let θ := quadrinomialPrimitiveElement (a := 2) (b := 4) (c := 2) (by omega : 3 ≤ 7)
    have hf : minpoly ℤ θ.1 = quadrinomial 2 4 2 7 :=
      minpoly_quadrinomialPrimitiveElement (by omega)
    have hdiscr := example1_discr 2
    norm_num at hdiscr
    have hD : (3 : ℤ) ∣ (quadrinomial 2 4 2 7).discr := by rw [hdiscr]; norm_num
    have hncond : ¬ SatisfiesIndexCondition 2 4 2 7 3 := by
      rw [SatisfiesIndexCondition_def, hdiscr]; norm_num
    exact ⟨by norm_num, hf, by decide, hD, hncond, dvd_of_eq example1_c2.2.1.symm⟩

private theorem nonvacuity_corollaries_quad_two :
    (have : Fact (Irreducible (quadTwoPoly.map (algebraMap ℤ ℚ))) :=
       ⟨irreducible_X_sq_sub_two⟩
     have : NumberField quadTwoRootField := numberFieldOfXSqSubTwo ⟨irreducible_X_sq_sub_two⟩
     ∃ θ₂ : IntegralPrimitiveElement quadTwoRootField,
       minpoly ℤ θ₂.1 = X ^ 2 - C 2 ∧ θ₂.adjoin = ⊤ ∧
       Squarefree (2 : ℤ) ∧
       (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ 2 → 1 ≤ padicValNat p 2 →
         ¬ (p : ℤ) ^ 2 ∣ (2 : ℤ) ^ (p ^ padicValNat p 2) - 2)) := by
  have hf₂_mon : quadTwoPoly.Monic := monic_X_pow_sub_C 2 (by decide : 2 ≠ 0)
  have : Fact (Irreducible (quadTwoPoly.map (algebraMap ℤ ℚ))) :=
    ⟨irreducible_X_sq_sub_two⟩
  have : NumberField quadTwoRootField := numberFieldOfXSqSubTwo ⟨irreducible_X_sq_sub_two⟩
  have hroot₂ : aeval (AdjoinRoot.root (quadTwoPoly.map (algebraMap ℤ ℚ))) quadTwoPoly = 0 := by
    rw [← aeval_map_algebraMap ℚ]
    exact (AdjoinRoot.aeval_eq (quadTwoPoly.map (algebraMap ℤ ℚ))).trans AdjoinRoot.mk_self
  let θ₂₀ : 𝓞 quadTwoRootField := ⟨_, ⟨quadTwoPoly, hf₂_mon, hroot₂⟩⟩
  have hgen₂ : Algebra.adjoin ℚ {(θ₂₀ : quadTwoRootField)} = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine AdjoinRoot.induction_on (quadTwoPoly.map (algebraMap ℤ ℚ))
      (C := fun y : quadTwoRootField => y ∈ Algebra.adjoin ℚ {(θ₂₀ : quadTwoRootField)}) y ?_
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp₁ hp₂
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) n)
  let θ₂ : IntegralPrimitiveElement quadTwoRootField := ⟨θ₂₀, hgen₂⟩
  have hmin₂ : minpoly ℤ θ₂.1 = X ^ 2 - C 2 := by
    have hminQ : minpoly ℚ (θ₂.1 : quadTwoRootField) = quadTwoPoly.map (algebraMap ℤ ℚ) := by
      have h1 := AdjoinRoot.minpoly_root (f := quadTwoPoly.map (algebraMap ℤ ℚ))
        (hf₂_mon.map (algebraMap ℤ ℚ)).ne_zero
      rw [(hf₂_mon.map (algebraMap ℤ ℚ)).leadingCoeff, inv_one, map_one, mul_one] at h1
      exact h1
    have hgauss := minpoly.isIntegrallyClosed_eq_field_fractions ℚ quadTwoRootField θ₂.1.isIntegral
    exact map_injective (algebraMap ℤ ℚ) Int.cast_injective (hgauss.symm.trans hminQ)
  have hsq2 : Squarefree (2 : ℤ) :=
    (Nat.prime_iff_prime_int.mp Nat.prime_two).squarefree
  have hram2 : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ 2 → 1 ≤ padicValNat p 2 →
      ¬ (p : ℤ) ^ 2 ∣ (2 : ℤ) ^ (p ^ padicValNat p 2) - 2 := by
    intro p hp hp2 hr
    have hp_dvd2 : p ∣ 2 := by
      rw [Nat.padicValNat_def] at hr
      simpa using (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by decide : 2 ≠ 0)).mpr hr
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd2
    exact absurd (by decide : (2 : ℤ) ∣ 2) hp2
  exact ⟨θ₂, hmin₂, (binomial_adjoin_eq_top_iff θ₂ (by omega) hmin₂).mpr ⟨hsq2, hram2⟩,
    hsq2, hram2⟩

/-- Non-vacuity witness for `index_eq_one_iff_conditions`, `adjoin_eq_top_iff_conditions`,
`binomial_adjoin_eq_top_iff` (`n = 2` on `X^2 - 2` and `n = 3` on `X^3 - 2`), and
`adjoin_eq_top_of_same_prime_factors_iff` (`(2, 4, 2, 3)`). -/
theorem nonvacuity_corollaries :
    (have : Fact (Irreducible ((quadrinomial 5 10 5 7).map (algebraMap ℤ ℚ))) :=
       ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 5)
         (by decide) (by decide) (by decide) (by decide)⟩
     let _ := numberFieldOfQuadrinomial (a := 5) (b := 10) (c := 5) (n := 7)
     let θ := quadrinomialPrimitiveElement (a := 5) (b := 10) (c := 5) (by omega : 3 ≤ 7)
     θ.index = 1 ∧ θ.adjoin = ⊤ ∧
       (∀ p : ℕ, p.Prime → (p : ℤ) ∣ (quadrinomial 5 10 5 7).discr →
         SatisfiesIndexCondition 5 10 5 7 p)) ∧
    (have : Fact (Irreducible (quadTwoPoly.map (algebraMap ℤ ℚ))) :=
       ⟨irreducible_X_sq_sub_two⟩
     have : NumberField quadTwoRootField := numberFieldOfXSqSubTwo ⟨irreducible_X_sq_sub_two⟩
     ∃ θ₂ : IntegralPrimitiveElement quadTwoRootField,
       minpoly ℤ θ₂.1 = X ^ 2 - C 2 ∧ θ₂.adjoin = ⊤ ∧
       Squarefree (2 : ℤ) ∧
       (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ 2 → 1 ≤ padicValNat p 2 →
         ¬ (p : ℤ) ^ 2 ∣ (2 : ℤ) ^ (p ^ padicValNat p 2) - 2)) ∧
    (have : Fact (Irreducible ((quadrinomial 0 0 (-2) 3).map (algebraMap ℤ ℚ))) :=
       ⟨irreducible_quadrinomial_of_eisenstein (by omega) Nat.prime_two
         (by decide) (by decide) (by decide) (by decide)⟩
     let _ := numberFieldOfQuadrinomial (a := 0) (b := 0) (c := -2) (n := 3)
     let θ₃ := quadrinomialPrimitiveElement (a := 0) (b := 0) (c := -2) (by omega : 3 ≤ 3)
     minpoly ℤ θ₃.1 = X ^ 3 - C 2 ∧ θ₃.adjoin = ⊤ ∧
       Squarefree (2 : ℤ) ∧
       (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ 2 → 1 ≤ padicValNat p 3 →
         ¬ (p : ℤ) ^ 2 ∣ (2 : ℤ) ^ (p ^ padicValNat p 3) - 2)) ∧
    (have : Fact (Irreducible ((quadrinomial 2 4 2 3).map (algebraMap ℤ ℚ))) :=
       ⟨irreducible_quadrinomial_of_eisenstein (by omega) Nat.prime_two
         (by decide) (by decide) (by decide) (by decide)⟩
     let _ := numberFieldOfQuadrinomial (a := 2) (b := 4) (c := 2) (n := 3)
     let θ₄ := quadrinomialPrimitiveElement (a := 2) (b := 4) (c := 2) (by omega : 3 ≤ 3)
     ((2 : ℤ) ≠ 1 ∧ (2 : ℤ) ≠ -1) ∧ Squarefree (2 : ℤ) ∧
       (∀ p : ℕ, p.Prime → ((p : ℤ) ∣ 2 ↔ (p : ℤ) ∣ 4) ∧ ((p : ℤ) ∣ 4 ↔ (p : ℤ) ∣ 2)) ∧
       ((2 : ℤ) ∣ 2 ∨ (2 : ℤ) % 4 = 1 ∨ (2 : ℤ) % 4 = 1) ∧
       θ₄.adjoin = ⊤ ∧
       (∀ p : ℕ, p.Prime → (p : ℤ) ∣ (quadrinomial 2 4 2 3).discr → ¬ (p : ℤ) ∣ 2 →
         ¬ (p : ℤ) ^ 2 ∣ (quadrinomial 2 4 2 3).discr)) := by
  refine ⟨?_, nonvacuity_corollaries_quad_two, ?_, ?_⟩
  · have : Fact (Irreducible ((quadrinomial 5 10 5 7).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 5)
        (by decide) (by decide) (by decide) (by decide)⟩
    let _ := numberFieldOfQuadrinomial (a := 5) (b := 10) (c := 5) (n := 7)
    let θ := quadrinomialPrimitiveElement (a := 5) (b := 10) (c := 5) (by omega : 3 ≤ 7)
    have hf : minpoly ℤ θ.1 = quadrinomial 5 10 5 7 :=
      minpoly_quadrinomialPrimitiveElement (by omega)
    obtain ⟨_, hind1, hadj1⟩ := example1_c5
    exact ⟨hind1, hadj1,
      (index_eq_one_iff_conditions θ (by omega) (by norm_num) hf).mp hind1⟩
  · have : Fact (Irreducible ((quadrinomial 0 0 (-2) 3).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_of_eisenstein (by omega) Nat.prime_two
        (by decide) (by decide) (by decide) (by decide)⟩
    let _ := numberFieldOfQuadrinomial (a := 0) (b := 0) (c := -2) (n := 3)
    let θ₃ := quadrinomialPrimitiveElement (a := 0) (b := 0) (c := -2) (by omega : 3 ≤ 3)
    have hmin₃ : minpoly ℤ θ₃.1 = X ^ 3 - C 2 := by
      rw [minpoly_quadrinomialPrimitiveElement (by omega), quadrinomial_def]
      simp [sub_eq_add_neg]
    have hsq2 : Squarefree (2 : ℤ) :=
      (Nat.prime_iff_prime_int.mp Nat.prime_two).squarefree
    have hram3 : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ 2 → 1 ≤ padicValNat p 3 →
        ¬ (p : ℤ) ^ 2 ∣ (2 : ℤ) ^ (p ^ padicValNat p 3) - 2 := by
      intro p hp hp2 hr
      have hp_dvd3 : p ∣ 3 := by
        rw [Nat.padicValNat_def] at hr
        simpa using (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by decide : 3 ≠ 0)).mpr hr
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hp_dvd3
      have hv33 : padicValNat 3 3 = 1 := by
        rw [Nat.padicValNat_def, Nat.multiplicity_self (by decide : 1 < 3)]
      rw [hv33]
      decide
    exact ⟨hmin₃, (binomial_adjoin_eq_top_iff θ₃ (by omega) hmin₃).mpr ⟨hsq2, hram3⟩,
      hsq2, hram3⟩
  · have : Fact (Irreducible ((quadrinomial 2 4 2 3).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_of_eisenstein (by omega) Nat.prime_two
        (by decide) (by decide) (by decide) (by decide)⟩
    let _ := numberFieldOfQuadrinomial (a := 2) (b := 4) (c := 2) (n := 3)
    let θ₄ := quadrinomialPrimitiveElement (a := 2) (b := 4) (c := 2) (by omega : 3 ≤ 3)
    have hf₄ : minpoly ℤ θ₄.1 = quadrinomial 2 4 2 3 :=
      minpoly_quadrinomialPrimitiveElement (by omega)
    have hsq2 : Squarefree (2 : ℤ) :=
      (Nat.prime_iff_prime_int.mp Nat.prime_two).squarefree
    have hsame : ∀ p : ℕ, p.Prime →
        ((p : ℤ) ∣ 2 ↔ (p : ℤ) ∣ 4) ∧ ((p : ℤ) ∣ 4 ↔ (p : ℤ) ∣ 2) := by
      intro p hp
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hiff : (p : ℤ) ∣ 2 ↔ (p : ℤ) ∣ 4 :=
        ⟨fun h => dvd_trans h (by decide),
         fun h => hp_int.dvd_of_dvd_pow (n := 2) (by simpa using h)⟩
      exact ⟨hiff, hiff.symm⟩
    obtain ⟨_, hne1, hnem1, hmod4⟩ :=
      same_prime_factors_implies_paper_hyps (by norm_num : (4 : ℤ) ^ 2 = 4 * 2 * 2) hsame
    have hD₄ : (quadrinomial 2 4 2 3).discr = -76 := by
      rw [discr_quadrinomial 2 4 2 (by omega) (by norm_num)]
      norm_num
    have hgood : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (quadrinomial 2 4 2 3).discr → ¬ (p : ℤ) ∣ 2 →
        ¬ (p : ℤ) ^ 2 ∣ (quadrinomial 2 4 2 3).discr := by
      intro p hp hpD hp2
      rw [hD₄] at hpD ⊢
      have hp_nat : p ∣ 2 ^ 2 * 19 := by
        have := Int.ofNat_dvd_left.mp hpD
        norm_num at this
        exact this
      rcases hp.dvd_mul.mp hp_nat with h4 | h19
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4)
        exact absurd (by decide : (2 : ℤ) ∣ 2) hp2
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19)).mp h19
        decide
    exact ⟨⟨hne1, hnem1⟩, hsq2, hsame, hmod4,
      (adjoin_eq_top_of_same_prime_factors_iff θ₄ (by omega) (by norm_num) hf₄
        hsq2 hsame).mpr hgood, hgood⟩

/-- Non-vacuity witness for `padicValNat_discr_eq_one_of_not_dvd` (Proposition 1.5) and
`natAbs_discr_eq_prod` (Corollary 1.6) on `K = quadrinomialRootField 7 14 7 7`. -/
theorem nonvacuity_discriminant_power :
    have : Fact (Irreducible ((quadrinomial 7 14 7 7).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 7)
        (by decide) (by decide) (by decide) (by decide)⟩
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    let _ := numberFieldOfQuadrinomial (a := 7) (b := 14) (c := 7) (n := 7)
    let θ := quadrinomialPrimitiveElement (a := 7) (b := 14) (c := 7) (by omega : 3 ≤ 7)
    minpoly ℤ θ.1 = quadrinomial 7 14 7 7 ∧
      ¬ (11 : ℤ) ∣ 14 ∧
      (11 : ℤ) ∣ NumberField.discr (quadrinomialRootField 7 14 7 7) ∧
      padicValNat 11 (NumberField.discr (quadrinomialRootField 7 14 7 7)).natAbs = 1 ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ 14 → (p : ℤ) ∣ (quadrinomial 7 14 7 7).discr →
        SatisfiesIndexCondition 7 14 7 7 p) ∧
      (NumberField.discr (quadrinomialRootField 7 14 7 7)).natAbs =
        (∏ p ∈ (quadrinomial 7 14 7 7).discr.natAbs.primeFactors.filter
            (fun p : ℕ => (p : ℤ) ∣ 14),
          p ^ padicValNat p (quadrinomial 7 14 7 7).discr.natAbs) *
        (∏ p ∈ (quadrinomial 7 14 7 7).discr.natAbs.primeFactors.filter
            (fun p : ℕ => ¬ (p : ℤ) ∣ 14),
          p ^ (padicValNat p (quadrinomial 7 14 7 7).discr.natAbs % 2)) := by
  have : Fact (Irreducible ((quadrinomial 7 14 7 7).map (algebraMap ℤ ℚ))) :=
    ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 7)
      (by decide) (by decide) (by decide) (by decide)⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ := numberFieldOfQuadrinomial (a := 7) (b := 14) (c := 7) (n := 7)
  let θ := quadrinomialPrimitiveElement (a := 7) (b := 14) (c := 7) (by omega : 3 ≤ 7)
  have hf : minpoly ℤ θ.1 = quadrinomial 7 14 7 7 :=
    minpoly_quadrinomialPrimitiveElement (by omega)
  have hd_abs : (NumberField.discr (quadrinomialRootField 7 14 7 7)).natAbs =
      7 ^ 7 * 11 * 79 := example1_c7.2.2
  have h11d : (11 : ℤ) ∣ NumberField.discr (quadrinomialRootField 7 14 7 7) := by
    exact Int.natCast_dvd.mpr (by rw [hd_abs]; norm_num)
  have hcond : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 14 →
      (p : ℤ) ∣ (quadrinomial 7 14 7 7).discr → SatisfiesIndexCondition 7 14 7 7 p := by
    intro p hp hp14 hpD
    have hp_nat : p ∣ 2 * 7 := Int.ofNat_dvd.mp hp14
    rcases hp.dvd_mul.mp hp_nat with h2 | h7
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      have hdiscr := example1_discr 7
      norm_num at hdiscr
      rw [hdiscr] at hpD
      norm_num at hpD
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h7
      rw [SatisfiesIndexCondition_def]
      norm_num
  have hval : padicValNat 11 (NumberField.discr (quadrinomialRootField 7 14 7 7)).natAbs = 1 :=
    padicValNat_discr_eq_one_of_not_dvd θ (by omega) (by norm_num) hf (by decide) h11d
  have hprod : (NumberField.discr (quadrinomialRootField 7 14 7 7)).natAbs =
      (∏ p ∈ (quadrinomial 7 14 7 7).discr.natAbs.primeFactors.filter
          (fun p : ℕ => (p : ℤ) ∣ 14),
        p ^ padicValNat p (quadrinomial 7 14 7 7).discr.natAbs) *
      (∏ p ∈ (quadrinomial 7 14 7 7).discr.natAbs.primeFactors.filter
          (fun p : ℕ => ¬ (p : ℤ) ∣ 14),
        p ^ (padicValNat p (quadrinomial 7 14 7 7).discr.natAbs % 2)) :=
    natAbs_discr_eq_prod θ (by omega) (by norm_num) hf hcond
  exact ⟨hf, by decide, h11d, hval, hcond, hprod⟩

private theorem nonvacuity_local_ramification_of_nf {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) (hf : minpoly ℤ θ.1 = quadrinomial 7 14 7 7)
    (hfin7 : Module.finrank ℚ K = 7)
    (hd11 : padicValNat 11 (NumberField.discr K).natAbs = 1) :
    ∃ (u : ZMod 11) (hbar : (ZMod 11)[X])
      (v : HeightOneSpectrum (𝓞 ℚ)) (_ : Finite (𝓞 ℚ ⧸ v.asIdeal))
      (φ_v : ZMod 11 →+* 𝓀[v.adicCompletion ℚ])
      (b_w : ∀ w : {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal},
        𝒪[w.1.adicCompletion K])
      (W_ram : Finset {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal}),
      hbar.Separable ∧
      hbar.eval u ≠ 0 ∧
      ((quadrinomial 7 14 7 7).map (Int.castRingHom 𝒪[v.adicCompletion ℚ])).map
          (IsLocalRing.residue 𝒪[v.adicCompletion ℚ]) =
        (X - C (φ_v u)) ^ 2 * (hbar.map φ_v) ∧
      (∀ w, (b_w w : w.1.adicCompletion K) = algebraMap K (w.1.adicCompletion K) (θ.1 : _)) ∧
      (∀ w, aeval (b_w w)
        (((quadrinomial 7 14 7 7).map (Int.castRingHom 𝒪[v.adicCompletion ℚ])).map
          (algebraMap 𝒪[v.adicCompletion ℚ] 𝒪[w.1.adicCompletion K])) = 0) ∧
      (∀ w ∈ W_ram,
        IsLocalRing.residue 𝒪[w.1.adicCompletion K] (b_w w) =
          algebraMap 𝓀[v.adicCompletion ℚ] 𝓀[w.1.adicCompletion K] (φ_v u)) ∧
      (∀ w,
        IsLocalRing.residue 𝒪[w.1.adicCompletion K] (b_w w) =
          algebraMap 𝓀[v.adicCompletion ℚ] 𝓀[w.1.adicCompletion K] (φ_v u) →
        w ∈ W_ram) ∧
      W_ram.Nonempty ∧
      (∑ w ∈ W_ram, w.1.asIdeal.ramificationIdx ℤ * w.1.asIdeal.inertiaDeg ℤ ≤ 2) ∧
      (∃ w : {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal},
        IsLocalRing.residue 𝒪[w.1.adicCompletion K] (b_w w) ≠
          algebraMap 𝓀[v.adicCompletion ℚ] 𝓀[w.1.adicCompletion K] (φ_v u) ∧
        w.1.asIdeal.ramificationIdx ℤ = 1) := by
  classical
  have hp11 : Nat.Prime 11 := by decide
  have : Fact (Nat.Prime 11) := ⟨hp11⟩
  have h11D : (11 : ℤ) ∣ (quadrinomial 7 14 7 7).discr := by
    have hdiscr := example1_discr 7
    norm_num at hdiscr
    rw [hdiscr]
    norm_num
  obtain ⟨_, _, _, u, hbar, _, _, hsep_hbar, hhbar_u, hfbar_fac⟩ :=
    quadrinomial_mod_prime_double_root_factor (by omega : 3 ≤ 7) (by norm_num) h11D (by decide)
  obtain ⟨v, hv_norm⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp11
  have hfin_q : Finite (𝓞 ℚ ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let K_v : Type := v.adicCompletion ℚ
  have : SMulCommClass ℚ K_v K_v := SMulCommClass.symm _ _ _
  let W := {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v.asIdeal}
  let : Fintype W := Fintype.ofFinite W
  let f_int : 𝒪[K_v][X] := (quadrinomial 7 14 7 7).map (Int.castRingHom 𝒪[K_v])
  have hp_mem_v : ((11 : ℕ) : 𝓞 ℚ) ∈ v.asIdeal :=
    (Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd v).mpr hv_norm.dvd
  have hnot_unit_p : ¬ IsUnit ((11 : ℕ) : 𝒪[K_v]) :=
    (v.isUnit_natCast_integer_adicCompletion_iff (K := ℚ) 11).not.mpr (not_not.mpr hp_mem_v)
  have hrc_p : ringChar 𝓀[K_v] = 11 :=
    ((Nat.dvd_prime hp11).mp
      (not_not.mp
        ((IsLocalRing.isUnit_natCast_iff_not_dvd (R := 𝒪[K_v])).not.mp
          hnot_unit_p))).resolve_left CharP.ringChar_ne_one
  have : CharP 𝓀[K_v] 11 := hrc_p ▸ ringChar.charP 𝓀[K_v]
  let φ_v : ZMod 11 →+* 𝓀[K_v] := ZMod.castHom (dvd_refl 11) 𝓀[K_v]
  have hf_res_v : f_int.map (IsLocalRing.residue 𝒪[K_v]) =
      (X - C (φ_v u)) ^ 2 * (hbar.map φ_v) := by
    have hmap : f_int.map (IsLocalRing.residue 𝒪[K_v]) =
        ((quadrinomial 7 14 7 7).map (Int.castRingHom (ZMod 11))).map φ_v := by
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1
      ext m
      simp [φ_v]
    rw [hmap, hfbar_fac, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
  have hθ_root : aeval (θ.1 : K) ((quadrinomial 7 14 7 7).map (Int.castRingHom K)) = 0 := by
    have h0 := congrArg (algebraMap (𝓞 K) K) (minpoly.aeval ℤ θ.1)
    rw [map_zero, hf, aeval_def, Polynomial.hom_eval₂] at h0
    have hcomp : (algebraMap (𝓞 K) K).comp (algebraMap ℤ (𝓞 K)) = Int.castRingHom K :=
      RingHom.ext fun _ => by simp
    rw [hcomp, Polynomial.eval₂_eq_eval_map] at h0
    simpa [aeval_def] using h0
  have haeval_Lw : ∀ w : W,
      aeval (algebraMap K (w.1.adicCompletion K) (θ.1 : K))
        (f_int.map (algebraMap 𝒪[K_v] (w.1.adicCompletion K))) = 0 := by
    intro w
    have hmap_eq : f_int.map (algebraMap 𝒪[K_v] (w.1.adicCompletion K)) =
        ((quadrinomial 7 14 7 7).map (Int.castRingHom K)).map
          (algebraMap K (w.1.adicCompletion K)) := by
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1
      ext m
      simp
    rw [hmap_eq]
    have hq_eval : ((quadrinomial 7 14 7 7).map (Int.castRingHom K)).eval (θ.1 : K) = 0 := by
      simpa [aeval_def] using hθ_root
    have hid_w : algebraMap (w.1.adicCompletion K) (w.1.adicCompletion K) =
        RingHom.id (w.1.adicCompletion K) :=
      RingHom.ext fun x => by simp
    rw [aeval_def, hid_w, Polynomial.eval₂_map, RingHom.id_comp, Polynomial.eval₂_map,
      ← Polynomial.hom_eval₂, ← Polynomial.eval_map, hq_eval, map_zero]
  have hb_w_mem : ∀ w : W, algebraMap K (w.1.adicCompletion K) (θ.1 : K) ∈
      𝒪[w.1.adicCompletion K] := by
    intro w
    rw [TauCeti.integerRing_eq_integralClosure K_v (w.1.adicCompletion K)]
    refine ⟨f_int, (monic_quadrinomial 7 14 7 (by omega)).map _, ?_⟩
    have h0 := haeval_Lw w
    simpa [aeval_def, Polynomial.eval₂_map] using h0
  let b_w : ∀ w : W, 𝒪[w.1.adicCompletion K] := fun w => ⟨_, hb_w_mem w⟩
  have hb_coe : ∀ w : W, (b_w w : w.1.adicCompletion K) =
      algebraMap K (w.1.adicCompletion K) (θ.1 : K) := fun _ => rfl
  have haeval_bw : ∀ w : W,
      aeval (b_w w) (f_int.map (algebraMap 𝒪[K_v] 𝒪[w.1.adicCompletion K])) = 0 := by
    intro w
    apply FaithfulSMul.algebraMap_injective 𝒪[w.1.adicCompletion K] (w.1.adicCompletion K)
    rw [map_zero, aeval_def, Polynomial.hom_eval₂]
    have hcomp :
        ((algebraMap 𝒪[w.1.adicCompletion K] (w.1.adicCompletion K)).comp
            (algebraMap 𝒪[w.1.adicCompletion K] 𝒪[w.1.adicCompletion K])).comp
          (algebraMap 𝒪[K_v] 𝒪[w.1.adicCompletion K]) =
        algebraMap 𝒪[K_v] (w.1.adicCompletion K) :=
      RingHom.ext fun x => by
        simp only [RingHom.comp_apply]
        exact RingHom.congr_fun TauCeti.algebraMap_comp_algebraMap_integerRing x
    rw [Polynomial.eval₂_map, hcomp, Polynomial.eval₂_eq_eval_map]
    exact haeval_Lw w
  let W_ram : Finset W := Finset.univ.filter fun w =>
    IsLocalRing.residue 𝒪[w.1.adicCompletion K] (b_w w) =
      algebraMap 𝓀[K_v] 𝓀[w.1.adicCompletion K] (φ_v u)
  have hW_ram : ∀ w ∈ W_ram,
      IsLocalRing.residue 𝒪[w.1.adicCompletion K] (b_w w) =
        algebraMap 𝓀[K_v] 𝓀[w.1.adicCompletion K] (φ_v u) :=
    fun w hw => (Finset.mem_filter.mp hw).2
  have hW_ram_mem : ∀ w : W,
      IsLocalRing.residue 𝒪[w.1.adicCompletion K] (b_w w) =
        algebraMap 𝓀[K_v] 𝓀[w.1.adicCompletion K] (φ_v u) →
      w ∈ W_ram :=
    fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
  have hW_ram_nonempty : W_ram.Nonempty := by
    by_contra hne_empty
    have hram1_all : ∀ w : W, w.1.asIdeal.ramificationIdx ℤ = 1 := by
      intro w
      have hne_w : IsLocalRing.residue 𝒪[w.1.adicCompletion K] (b_w w) ≠
          algebraMap 𝓀[K_v] 𝓀[w.1.adicCompletion K] (φ_v u) :=
        fun heq => hne_empty ⟨w, hW_ram_mem w heq⟩
      exact ramificationIdx_eq_one_of_residue_ne θ 7 hsep_hbar v φ_v hf_res_v w (b_w w)
        rfl (haeval_bw w) hne_w
    have hmax11 : (Ideal.span {(11 : ℤ)}).IsMaximal :=
      @Int.ideal_span_isMaximal_of_prime 11 ⟨hp11⟩
    have hv_over : Ideal.span {(11 : ℤ)} = v.asIdeal.under ℤ :=
      hmax11.eq_of_le (Ideal.IsPrime.under ℤ v.asIdeal).ne_top
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem_v))
    have : v.asIdeal.LiesOver (Ideal.span {(11 : ℤ)}) := ⟨hv_over⟩
    have hprimes_eq : (Ideal.span {(11 : ℤ)}).primesOver (𝓞 K) = v.asIdeal.primesOver (𝓞 K) :=
      (Ideal.primesOver_under_ringOfIntegers_rat_eq (p := Ideal.span {(11 : ℤ)}) (S := 𝓞 K)
        v.asIdeal).symm
    have hP_ram1 : ∀ P ∈ (Ideal.span {(11 : ℤ)}).primesOver (𝓞 K),
        P.ramificationIdx ℤ = 1 := by
      intro P hP
      rw [hprimes_eq] at hP
      let w : W := (HeightOneSpectrum.liesOverEquivPrimesOver (𝓞 K) v).symm ⟨P, hP⟩
      have hw_as : w.1.asIdeal = P := by simp [w]
      rw [← hw_as]
      exact hram1_all w
    have htame : ∀ P ∈ (Ideal.span {(11 : ℤ)}).primesOver (𝓞 K),
        ¬ 11 ∣ P.ramificationIdx ℤ := by
      intro P hP hdiv
      rw [hP_ram1 P hP] at hdiv
      exact absurd hdiv (by decide)
    have hdiscr_sum : padicValNat 11 (NumberField.discr K).natAbs = 0 :=
      (padicValNat_discr_eq_sum_tame K 11 htame).trans
        (Finset.sum_eq_zero fun P hP => by
          rw [hP_ram1 P (Set.mem_toFinset.mp hP), Nat.sub_self, mul_zero])
    exact one_ne_zero (hd11.symm.trans hdiscr_sum)
  have hsum_le2 := sum_ramification_mul_inertia_le_two θ (by omega) hf hhbar_u v φ_v hf_res_v
    b_w hb_coe haeval_bw W_ram hW_ram
  have hsum_eq7 : ∑ w : W, w.1.asIdeal.ramificationIdx ℤ * w.1.asIdeal.inertiaDeg ℤ = 7 :=
    (sum_ramification_mul_inertia_over_spec (K := K) v).trans hfin7
  have hex_ne : ∃ w : W,
      IsLocalRing.residue 𝒪[w.1.adicCompletion K] (b_w w) ≠
        algebraMap 𝓀[K_v] 𝓀[w.1.adicCompletion K] (φ_v u) := by
    by_contra! hall
    have huniv : W_ram = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun w => Finset.mem_filter.mpr ⟨Finset.mem_univ w, hall w⟩
    have hle : ∑ w : W, w.1.asIdeal.ramificationIdx ℤ * w.1.asIdeal.inertiaDeg ℤ ≤ 2 := by
      calc ∑ w : W, w.1.asIdeal.ramificationIdx ℤ * w.1.asIdeal.inertiaDeg ℤ
          = ∑ w ∈ (Finset.univ : Finset W),
              w.1.asIdeal.ramificationIdx ℤ * w.1.asIdeal.inertiaDeg ℤ := by
            congr 1
        _ = ∑ w ∈ W_ram, w.1.asIdeal.ramificationIdx ℤ * w.1.asIdeal.inertiaDeg ℤ := by
            rw [huniv]
        _ ≤ 2 := hsum_le2
    omega
  obtain ⟨w, hne⟩ := hex_ne
  exact ⟨u, hbar, v, hfin_q, φ_v, b_w, W_ram, hsep_hbar, hhbar_u, hf_res_v, hb_coe,
    haeval_bw, hW_ram, hW_ram_mem, hW_ram_nonempty, hsum_le2,
    ⟨w, hne, ramificationIdx_eq_one_of_residue_ne θ 7 hsep_hbar v φ_v hf_res_v w (b_w w)
      rfl (haeval_bw w) hne⟩⟩

/-- Non-vacuity witness for `sum_ramification_mul_inertia_le_two` and
`ramificationIdx_eq_one_of_residue_ne` on `K = quadrinomialRootField 7 14 7 7` at `p = 11`. -/
theorem nonvacuity_local_ramification :
    have : Fact (Irreducible ((quadrinomial 7 14 7 7).map (algebraMap ℤ ℚ))) :=
      ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 7)
        (by decide) (by decide) (by decide) (by decide)⟩
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    let _ := numberFieldOfQuadrinomial (a := 7) (b := 14) (c := 7) (n := 7)
    let θ := quadrinomialPrimitiveElement (a := 7) (b := 14) (c := 7) (by omega : 3 ≤ 7)
    ∃ (u : ZMod 11) (hbar : (ZMod 11)[X])
      (v : HeightOneSpectrum (𝓞 ℚ)) (_ : Finite (𝓞 ℚ ⧸ v.asIdeal))
      (φ_v : ZMod 11 →+* 𝓀[v.adicCompletion ℚ])
      (b_w : ∀ w : {w : HeightOneSpectrum (𝓞 (quadrinomialRootField 7 14 7 7)) //
        w.asIdeal.LiesOver v.asIdeal}, 𝒪[w.1.adicCompletion (quadrinomialRootField 7 14 7 7)])
      (W_ram : Finset {w : HeightOneSpectrum (𝓞 (quadrinomialRootField 7 14 7 7)) //
        w.asIdeal.LiesOver v.asIdeal}),
      hbar.Separable ∧
      hbar.eval u ≠ 0 ∧
      ((quadrinomial 7 14 7 7).map (Int.castRingHom 𝒪[v.adicCompletion ℚ])).map
          (IsLocalRing.residue 𝒪[v.adicCompletion ℚ]) =
        ((X : (𝓀[v.adicCompletion ℚ])[X]) - C (φ_v u)) ^ 2 * (hbar.map φ_v) ∧
      (∀ w, (b_w w : w.1.adicCompletion (quadrinomialRootField 7 14 7 7)) =
        algebraMap (quadrinomialRootField 7 14 7 7)
          (w.1.adicCompletion (quadrinomialRootField 7 14 7 7)) (θ.1 : _)) ∧
      (∀ w, aeval (b_w w)
        (((quadrinomial 7 14 7 7).map (Int.castRingHom 𝒪[v.adicCompletion ℚ])).map
          (algebraMap 𝒪[v.adicCompletion ℚ]
            𝒪[w.1.adicCompletion (quadrinomialRootField 7 14 7 7)])) = 0) ∧
      (∀ w ∈ W_ram,
        IsLocalRing.residue 𝒪[w.1.adicCompletion (quadrinomialRootField 7 14 7 7)] (b_w w) =
          algebraMap 𝓀[v.adicCompletion ℚ]
            𝓀[w.1.adicCompletion (quadrinomialRootField 7 14 7 7)] (φ_v u)) ∧
      (∀ w,
        IsLocalRing.residue 𝒪[w.1.adicCompletion (quadrinomialRootField 7 14 7 7)] (b_w w) =
          algebraMap 𝓀[v.adicCompletion ℚ]
            𝓀[w.1.adicCompletion (quadrinomialRootField 7 14 7 7)] (φ_v u) →
        w ∈ W_ram) ∧
      W_ram.Nonempty ∧
      (∑ w ∈ W_ram, w.1.asIdeal.ramificationIdx ℤ * w.1.asIdeal.inertiaDeg ℤ ≤ 2) ∧
      (∃ w : {w : HeightOneSpectrum (𝓞 (quadrinomialRootField 7 14 7 7)) //
          w.asIdeal.LiesOver v.asIdeal},
        IsLocalRing.residue 𝒪[w.1.adicCompletion (quadrinomialRootField 7 14 7 7)] (b_w w) ≠
          algebraMap 𝓀[v.adicCompletion ℚ]
            𝓀[w.1.adicCompletion (quadrinomialRootField 7 14 7 7)] (φ_v u) ∧
        w.1.asIdeal.ramificationIdx ℤ = 1) := by
  have : Fact (Irreducible ((quadrinomial 7 14 7 7).map (algebraMap ℤ ℚ))) :=
    ⟨irreducible_quadrinomial_of_eisenstein (by omega) (by decide : Nat.Prime 7)
      (by decide) (by decide) (by decide) (by decide)⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ := numberFieldOfQuadrinomial (a := 7) (b := 14) (c := 7) (n := 7)
  let θ := quadrinomialPrimitiveElement (a := 7) (b := 14) (c := 7) (by omega : 3 ≤ 7)
  have hd_abs : (NumberField.discr (quadrinomialRootField 7 14 7 7)).natAbs =
      7 ^ 7 * 11 * 79 := example1_c7.2.2
  have hd11 :
      padicValNat 11 (NumberField.discr (quadrinomialRootField 7 14 7 7)).natAbs = 1 := by
    rw [hd_abs, Nat.padicValNat_def, Nat.multiplicity_mul (by decide) (by decide),
      Nat.multiplicity_mul (by decide) (by decide),
      multiplicity_eq_zero_of_not_dvd (by decide),
      Nat.multiplicity_self (by decide),
      multiplicity_eq_zero_of_not_dvd (by decide), zero_add, add_zero]
  exact nonvacuity_local_ramification_of_nf θ
    (minpoly_quadrinomialPrimitiveElement (by omega))
    (finrank_quadrinomialRootField (by omega : 3 ≤ 7)) hd11

end Papers.arxiv_2303_03138
