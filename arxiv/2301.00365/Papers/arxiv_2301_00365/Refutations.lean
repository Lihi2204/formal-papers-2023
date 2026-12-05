module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Jakhar, Sumandeep Kaur, Surender
   Kumar, "On common index divisor of the number fields defined by $x^7+ax+b$",
   arXiv:2301.00365, https://arxiv.org/abs/2301.00365. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Basic
public import Papers.arxiv_2301_00365.Defs
public import TauCeti.NumberTheory.NumberField.Index.Basic
public import TauCeti.NumberTheory.NumberField.Index.CommonIndexDivisor
public import TauCeti.NumberTheory.NumberField.Monogenic

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Refutations and Monogenic / Common-Index-Divisor Witnesses for $x^7 + ax + b$

This module establishes three main groups of results under standard Lean axioms:

1. **General $2$-index non-divisibility**: whenever $a \equiv 1 \pmod{4}$ and
   $b \equiv 0 \pmod{4}$, Dedekind's criterion shows $2 \nmid \mathrm{ind}(\theta)$, so $2$ is
   never a common index divisor of $K = \mathbb{Q}(\theta)$.
2. **Monogenic witness $x^7 + 9x + 8$**: we prove that $x^7 + 9x + 8$ is irreducible over
   $\mathbb{Z}$, satisfies `SatisfiesAssumption1`, and defines a monogenic septic number field
   ($\mathrm{ind}(\theta) = 1$). This yields explicit disproofs of the literal biconditional for
   $2 \mid i(K)$ and the literal non-monogenicity claim when $8 \mid a \pm 1$ and $8 \mid b$, as
   well as a non-vacuity witness for the standing hypotheses.
3. **Common index divisor $3$ witness $x^7 + 27x + 729$**: we prove that $x^7 + 27x + 729$ is
   irreducible over $\mathbb{Z}$, satisfies `SatisfiesAssumption1`, and defines a septic number
   field with $3 \mid i(K)$ via four distinct primes of inertia degree $1$ lying over $3$. This
   disproves the literal biconditional criterion for $3 \mid i(K)$.
-/

public section

namespace Papers.arxiv_2301_00365

open Polynomial
open scoped NumberField

/-! ### Part 1: General Refutation for $a \equiv 1 \pmod{4}$, $b \equiv 0 \pmod{4}$ -/

section ModFourRefutation

private theorem primeVal_neg {K : Type*} [Field K] [NumberField K]
    (Q : Ideal (𝓞 K)) (x : 𝓞 K) : primeVal Q (-x) = primeVal Q x := by
  rw [primeVal_def, primeVal_def, Ideal.span_singleton_neg]

private theorem coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] (N : ℕ) (c : ℕ → R) (n : ℕ) :
    (∑ i ∈ Finset.range N, C (c i) * X ^ i).coeff n = if n < N then c n else 0 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Polynomial.coeff_add, ih, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    by_cases hnk : n < k
    · have hne : n ≠ k := Nat.ne_of_lt hnk
      have hlt : n < k + 1 := Nat.lt_succ_of_lt hnk
      simp [hnk, hne, hlt]
    · by_cases heq : n = k
      · subst heq
        simp
      · have hnot : ¬ n < k + 1 := by omega
        simp [hnk, heq, hnot]

private theorem exists_prime_over_factor_mod_two {K : Type*} [Field K] [NumberField K]
    {a b : ℤ} {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b)
    {π : (ZMod 2)[X]} (hπ_irr : Irreducible π)
    (hπ_dvd : π ∣ (trinomial a b).map (Int.castRingHom (ZMod 2))) :
    ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q ≠ ⊥ ∧
      ∀ P : ℤ[X], Polynomial.aeval θ.1 P ∈ Q ↔ π ∣ P.map (Int.castRingHom (ZMod 2)) := by
  have : Fact (Irreducible π) := ⟨hπ_irr⟩
  let φ : ℤ[X] →+* AdjoinRoot π :=
    (AdjoinRoot.mk π).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod 2)))
  have hθ_mem : θ.1 ∈ θ.adjoin := by
    rw [θ.adjoin_def]
    exact Algebra.subset_adjoin rfl
  let θ_sub : θ.adjoin := ⟨θ.1, hθ_mem⟩
  let ev : ℤ[X] →+* θ.adjoin := (Polynomial.aeval θ_sub).toRingHom
  have hev_val : ∀ P : ℤ[X], ((ev P : θ.adjoin) : 𝓞 K) = Polynomial.aeval θ.1 P := by
    intro P
    exact (Polynomial.aeval_algHom_apply θ.adjoin.val θ_sub P).symm
  have hev_surj : Function.Surjective ev := by
    rintro ⟨x, hx⟩
    obtain ⟨P, hP⟩ := (θ.mem_adjoin_iff x).mp hx
    exact ⟨P, Subtype.ext ((hev_val P).trans hP)⟩
  have hker_le : RingHom.ker ev ≤ RingHom.ker φ := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    have hP0 : Polynomial.aeval θ.1 P = 0 := by
      have := congrArg Subtype.val hP
      rwa [hev_val] at this
    have hdvd_tr : trinomial a b ∣ P := by
      let R := P %ₘ trinomial a b
      have hdiv : R + trinomial a b * (P /ₘ trinomial a b) = P :=
        Polynomial.modByMonic_add_div P (trinomial a b)
      have htr_aeval : Polynomial.aeval θ.1 (trinomial a b) = 0 := by
        rw [← hmin]; exact minpoly.aeval ℤ θ.1
      have hR0 : Polynomial.aeval θ.1 R = 0 := by
        have h1 := congrArg (Polynomial.aeval θ.1) hdiv
        simp only [map_add, map_mul, htr_aeval, zero_mul, add_zero] at h1
        exact h1.trans hP0
      have hR_zero : R = 0 := by
        by_contra hRne
        have hRdeg : R.natDegree < 7 := by
          have hlt := Polynomial.degree_modByMonic_lt P (trinomial_monic a b)
          rw [Polynomial.degree_eq_natDegree hRne,
            Polynomial.degree_eq_natDegree (trinomial_ne_zero a b),
            trinomial_natDegree] at hlt
          exact WithBot.coe_lt_coe.mp hlt
        have hRQ0 : Polynomial.aeval (θ.1 : K) (R.map (algebraMap ℤ ℚ)) = 0 := by
          rw [Polynomial.aeval_map_algebraMap]
          have := congrArg (algebraMap (𝓞 K) K) hR0
          simpa [Polynomial.aeval_algebraMap_apply] using this
        have hmdvd : minpoly ℚ (θ.1 : K) ∣ R.map (algebraMap ℤ ℚ) :=
          minpoly.dvd ℚ (θ.1 : K) hRQ0
        have hRQ_ne : R.map (algebraMap ℤ ℚ) ≠ 0 := by
          intro h0
          exact hRne (Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
            (by simpa using h0))
        have hle := Polynomial.natDegree_le_of_dvd hmdvd hRQ_ne
        have hmdeg : (minpoly ℚ (θ.1 : K)).natDegree = 7 := by
          rw [NumberField.RingOfIntegers.minpoly_rat_coe, hmin,
            (trinomial_monic a b).natDegree_map, trinomial_natDegree]
        have hRmap_le : (R.map (algebraMap ℤ ℚ)).natDegree ≤ R.natDegree :=
          Polynomial.natDegree_map_le
        omega
      rw [hR_zero, zero_add] at hdiv
      exact ⟨P /ₘ trinomial a b, hdiv.symm⟩
    obtain ⟨Qpoly, rfl⟩ := hdvd_tr
    rw [map_mul]
    have htr0 : φ (trinomial a b) = 0 := by
      change AdjoinRoot.mk π ((trinomial a b).map (Int.castRingHom (ZMod 2))) = 0
      exact AdjoinRoot.mk_eq_zero.mpr hπ_dvd
    rw [htr0, zero_mul]
  let e := RingHom.quotientKerEquivOfSurjective hev_surj
  have hker_zero : ∀ a ∈ RingHom.ker ev, φ a = 0 := fun x hx ↦ hker_le hx
  let ψ : θ.adjoin →+* AdjoinRoot π :=
    (Ideal.Quotient.lift (RingHom.ker ev) φ hker_zero).comp e.symm.toRingHom
  have hψ_ev : ∀ P : ℤ[X], ψ (ev P) = φ P := by
    intro P
    have he : e (Ideal.Quotient.mk (RingHom.ker ev) P) = ev P := rfl
    have hsym : e.symm (ev P) = Ideal.Quotient.mk (RingHom.ker ev) P := by
      rw [← he, e.symm_apply_apply]
    change Ideal.Quotient.lift (RingHom.ker ev) φ hker_zero (e.symm (ev P)) = φ P
    rw [hsym, Ideal.Quotient.lift_mk]
  let P₀ : Ideal θ.adjoin := RingHom.ker ψ
  have hP₀_prime : P₀.IsPrime := RingHom.ker_isPrime ψ
  have hker_alg : RingHom.ker (algebraMap θ.adjoin (𝓞 K)) ≤ P₀ := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have hx0 : x = 0 := Subtype.ext hx
    rw [hx0]
    exact P₀.zero_mem
  have : Algebra.IsIntegral θ.adjoin (𝓞 K) :=
    Algebra.IsIntegral.tower_top (R := ℤ)
  obtain ⟨Q, hQprime, hQunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P₀ hker_alg
  have hmem_iff :
      ∀ P : ℤ[X], Polynomial.aeval θ.1 P ∈ Q ↔ π ∣ P.map (Int.castRingHom (ZMod 2)) := by
    intro P
    have h1 : Polynomial.aeval θ.1 P ∈ Q ↔ ev P ∈ Q.under θ.adjoin := by
      rw [Ideal.mem_comap, ← hev_val P]
      rfl
    rw [h1, hQunder]
    change ψ (ev P) = 0 ↔ _
    rw [hψ_ev P]
    exact AdjoinRoot.mk_eq_zero
  have hQne : Q ≠ ⊥ := by
    intro hbot
    have h2mem : (2 : 𝓞 K) ∈ Q := by
      have h := (hmem_iff (C 2)).mpr
      have hmap : (C (2 : ℤ)).map (Int.castRingHom (ZMod 2)) = 0 := by
        rw [Polynomial.map_C]
        change C (2 : ZMod 2) = 0
        simp [show (2 : ZMod 2) = 0 from rfl]
      rw [hmap] at h
      have hC2 := h (dvd_zero π)
      rwa [aeval_C, eq_intCast, Int.cast_ofNat] at hC2
    rw [hbot, Ideal.mem_bot] at h2mem
    exact (by norm_num : (2 : 𝓞 K) ≠ 0) h2mem
  exact ⟨Q, hQprime, hQne, hmem_iff⟩

private theorem irreducible_X_add_one_zmod2 : Irreducible (X + 1 : (ZMod 2)[X]) := by
  apply Polynomial.irreducible_of_degree_eq_one
  compute_degree!

private theorem irreducible_X_sq_add_X_add_one_zmod2 :
    Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [hdeg]; decide
  · intro x hx
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hx
    fin_cases x <;> (revert hx; decide)

private theorem exists_two_torsion_of_two_dvd_index {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) (h2 : 2 ∣ θ.index) :
    ∃ β : 𝓞 K, β ∉ θ.adjoin ∧ (2 : 𝓞 K) * β ∈ θ.adjoin := by
  have : Fintype θ.Quotient := Fintype.ofFinite θ.Quotient
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd : 2 ∣ Fintype.card θ.Quotient := by
    rw [← Nat.card_eq_fintype_card, ← θ.index_def]
    exact h2
  obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card 2 hdvd
  obtain ⟨β, rfl⟩ := Submodule.mkQ_surjective θ.adjoin.toSubmodule q
  refine ⟨β, ?_, ?_⟩
  · intro hmem
    have h0 : θ.adjoin.toSubmodule.mkQ β = 0 := (θ.mkQ_eq_zero_iff β).mpr hmem
    rw [h0, addOrderOf_zero] at hq
    omega
  · have h2c : ((2 : ℕ) : 𝓞 K) = 2 := by norm_num
    rw [← h2c, ← θ.nsmul_mkQ_eq_zero_iff 2 β, ← hq]
    exact addOrderOf_nsmul_eq_zero _

/-- General refutation of $2$-divisibility of the index when $a \equiv 1 \pmod{4}$ and
$b \equiv 0 \pmod{4}$: for every integral primitive element $\theta$ with minimal polynomial
$x^7 + ax + b$, we have $2 \nmid \mathrm{ind}(\theta)$. -/
theorem not_two_dvd_index_of_mod_four {K : Type*} [Field K] [NumberField K]
    {a b : ℤ} (θ : TauCeti.NumberField.IntegralPrimitiveElement K)
    (hmin : minpoly ℤ θ.1 = trinomial a b)
    (ha : a ≡ 1 [ZMOD 4]) (hb : b ≡ 0 [ZMOD 4]) :
    ¬ 2 ∣ θ.index := by
  intro h2
  obtain ⟨u, hu⟩ : (4 : ℤ) ∣ a - 1 := Int.modEq_iff_dvd.mp ha.symm
  obtain ⟨v, hv⟩ : (4 : ℤ) ∣ b := by simpa using Int.modEq_iff_dvd.mp hb.symm
  have ha_eq : a = 1 + 4 * u := by omega
  have hb_eq : b = 4 * v := by omega
  let φ2 := Int.castRingHom (ZMod 2)
  have h2z_val : (2 : ZMod 2) = 0 := rfl
  have h2z : (2 : (ZMod 2)[X]) = 0 := by
    rw [← Polynomial.C_ofNat]
    simp [h2z_val]
  let g : ℤ[X] := X ^ 4 + X
  let h : ℤ[X] := X ^ 3 + 1
  let M : ℤ[X] := -X ^ 4 + C (2 * u) * X + C (2 * v)
  have htr_id : trinomial a b = g * h + C 2 * M := by
    rw [trinomial_def, ha_eq, hb_eq]
    simp only [g, h, M, map_add, map_mul, map_ofNat, map_one]
    ring
  have hg_eq : g = X * h := by
    dsimp [g, h]; ring
  have hM_map : M.map φ2 = X ^ 4 := by
    have h2u : φ2 (2 * u) = 0 := by simp [φ2, h2z_val]
    have h2v : φ2 (2 * v) = 0 := by simp [φ2, h2z_val]
    have hneg1 : (-1 : (ZMod 2)[X]) = 1 := by
      linear_combination -h2z
    simp only [M, Polynomial.map_add, Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, h2u, h2v, map_zero, zero_mul, add_zero]
    rw [← neg_one_mul, hneg1, one_mul]
  have htr_map : (trinomial a b).map φ2 = X ^ 7 + X := by
    have h4z : (4 : ZMod 2) = 0 := rfl
    have ha2 : φ2 a = 1 := by
      rw [ha_eq]; simp [φ2, h4z]
    have hb2 : φ2 b = 0 := by
      rw [hb_eq]; simp [φ2, h4z]
    rw [trinomial_def, Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X, ha2, hb2]
    simp
  have hX7_fac :
      (X ^ 7 + X : (ZMod 2)[X]) = X * (X + 1) ^ 2 * (X ^ 2 + X + 1) ^ 2 := by
    linear_combination (-2 * X ^ 2 - 4 * X ^ 3 - 5 * X ^ 4 - 4 * X ^ 5 - 2 * X ^ 6) * h2z
  have htr_aeval : Polynomial.aeval θ.1 (trinomial a b) = 0 := by
    rw [← hmin]; exact minpoly.aeval ℤ θ.1
  have hgh_aeval :
      Polynomial.aeval θ.1 g * Polynomial.aeval θ.1 h = -(2 : 𝓞 K) * Polynomial.aeval θ.1 M := by
    have h0 := htr_aeval
    rw [htr_id, map_add, map_mul, map_mul, aeval_C, eq_intCast, Int.cast_ofNat] at h0
    linear_combination h0
  obtain ⟨β, hβ_not, h2β⟩ := exists_two_torsion_of_two_dvd_index θ h2
  obtain ⟨G₀, hG₀⟩ := (θ.mem_adjoin_iff ((2 : 𝓞 K) * β)).mp h2β
  let G : ℤ[X] := G₀ %ₘ trinomial a b
  have hG_aeval : Polynomial.aeval θ.1 G = (2 : 𝓞 K) * β := by
    have hdiv : G + trinomial a b * (G₀ /ₘ trinomial a b) = G₀ :=
      Polynomial.modByMonic_add_div G₀ (trinomial a b)
    have h1 := congrArg (Polynomial.aeval θ.1) hdiv
    simp only [map_add, map_mul, htr_aeval, zero_mul, add_zero] at h1
    exact h1.trans hG₀
  have hG_deg : G.natDegree < 7 := by
    by_cases hG0 : G = 0
    · rw [hG0]; simp
    · have hlt := Polynomial.degree_modByMonic_lt G₀ (trinomial_monic a b)
      rw [Polynomial.degree_eq_natDegree hG0,
        Polynomial.degree_eq_natDegree (trinomial_ne_zero a b), trinomial_natDegree] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  let Gbar : (ZMod 2)[X] := G.map φ2
  have hGbar_ne : Gbar ≠ 0 := by
    intro h0
    let G₁ : ℤ[X] := ∑ i ∈ Finset.range (G.natDegree + 1), C (G.coeff i / 2) * X ^ i
    have hG_eq : G = C 2 * G₁ := by
      ext n
      rw [Polynomial.coeff_C_mul, coeff_sum_C_mul_X_pow]
      by_cases hn : n < G.natDegree + 1
      · have h2dvd : (2 : ℤ) ∣ G.coeff n := by
          have hc : φ2 (G.coeff n) = 0 := by
            have := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff n) h0
            simpa [Gbar, Polynomial.coeff_map] using this
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (G.coeff n) 2).mp hc
        simp only [hn, ↓reduceIte]
        exact (Int.mul_ediv_cancel' h2dvd).symm
      · have hG0n : G.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hn, hG0n]
    have h2eq : (2 : 𝓞 K) * β = (2 : 𝓞 K) * Polynomial.aeval θ.1 G₁ := by
      rw [← hG_aeval, hG_eq, map_mul, aeval_C, eq_intCast, Int.cast_ofNat]
    have hβeq : β = Polynomial.aeval θ.1 G₁ :=
      mul_left_cancel₀ (by norm_num : (2 : 𝓞 K) ≠ 0) h2eq
    exact hβ_not (hβeq ▸ θ.aeval_mem_adjoin G₁)
  -- Show each of X, X + 1, X^2 + X + 1 divides Gbar
  have hπ_dvd_Gbar : ∀ π : (ZMod 2)[X], Irreducible π →
      π ∣ (trinomial a b).map φ2 → π ∣ Gbar := by
    intro π hπ_irr hπ_dvd
    obtain ⟨Q, _, _, hmem⟩ := exists_prime_over_factor_mod_two hmin hπ_irr hπ_dvd
    have h2Q : (2 : 𝓞 K) ∈ Q := by
      have h := (hmem (C 2)).mpr
      have hmap : (C (2 : ℤ)).map φ2 = 0 := by
        rw [Polynomial.map_C]
        change C (2 : ZMod 2) = 0
        simp [h2z_val]
      rw [hmap] at h
      have hC2 := h (dvd_zero π)
      rwa [aeval_C, eq_intCast, Int.cast_ofNat] at hC2
    have hGQ : Polynomial.aeval θ.1 G ∈ Q := by
      rw [hG_aeval]
      exact Q.mul_mem_right β h2Q
    exact (hmem G).mp hGQ
  have hX_dvd : (X : (ZMod 2)[X]) ∣ Gbar :=
    hπ_dvd_Gbar X Polynomial.irreducible_X
      (by rw [htr_map, hX7_fac]; exact ⟨(X + 1) ^ 2 * (X ^ 2 + X + 1) ^ 2, by ring⟩)
  have hX1_dvd : (X + 1 : (ZMod 2)[X]) ∣ Gbar :=
    hπ_dvd_Gbar (X + 1) irreducible_X_add_one_zmod2
      (by rw [htr_map, hX7_fac]; exact ⟨X * (X + 1) * (X ^ 2 + X + 1) ^ 2, by ring⟩)
  have hQ2_dvd : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ Gbar :=
    hπ_dvd_Gbar (X ^ 2 + X + 1) irreducible_X_sq_add_X_add_one_zmod2
      (by rw [htr_map, hX7_fac]; exact ⟨X * (X + 1) ^ 2 * (X ^ 2 + X + 1), by ring⟩)
  have hcop1 : IsCoprime (X : (ZMod 2)[X]) (X + 1) :=
    ⟨1, 1, by linear_combination X * h2z⟩
  have hcop2 : IsCoprime (X : (ZMod 2)[X]) (X ^ 2 + X + 1) :=
    ⟨X + 1, 1, by linear_combination (X + X ^ 2) * h2z⟩
  have hcop3 : IsCoprime (X + 1 : (ZMod 2)[X]) (X ^ 2 + X + 1) :=
    ⟨X, 1, by linear_combination (X + X ^ 2) * h2z⟩
  have hg_map : g.map φ2 = X * (X + 1) * (X ^ 2 + X + 1) := by
    simp only [g, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]
    linear_combination (-X ^ 2 - X ^ 3) * h2z
  have hg_dvd_Gbar : g.map φ2 ∣ Gbar := by
    rw [hg_map]
    exact (hcop2.mul_left hcop3).mul_dvd (hcop1.mul_dvd hX_dvd hX1_dvd) hQ2_dvd
  obtain ⟨Qbar, hQbar⟩ := hg_dvd_Gbar
  -- Lift Qbar to Qpoly : ℤ[X]
  let Qpoly : ℤ[X] := ∑ i ∈ Finset.range (Qbar.natDegree + 1),
    C ((Qbar.coeff i).val : ℤ) * X ^ i
  have hQpoly_map : Qpoly.map φ2 = Qbar := by
    ext n
    rw [Polynomial.coeff_map, coeff_sum_C_mul_X_pow]
    by_cases hn : n < Qbar.natDegree + 1
    · simp [hn, φ2]
    · have h0 : Qbar.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hn, h0]
  -- Write G - g * Qpoly = 2 * R
  let D := G - g * Qpoly
  have hD_map : D.map φ2 = 0 := by
    simp only [D, Polynomial.map_sub, Polynomial.map_mul, hQpoly_map]
    change Gbar - g.map φ2 * Qbar = 0
    rw [hQbar, sub_self]
  let R : ℤ[X] := ∑ i ∈ Finset.range (D.natDegree + 1), C (D.coeff i / 2) * X ^ i
  have hG_decomp : G = g * Qpoly + C 2 * R := by
    have hD_eq : D = C 2 * R := by
      ext n
      rw [Polynomial.coeff_C_mul, coeff_sum_C_mul_X_pow]
      by_cases hn : n < D.natDegree + 1
      · have h2dvd : (2 : ℤ) ∣ D.coeff n := by
          have hc : φ2 (D.coeff n) = 0 := by
            have := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff n) hD_map
            simpa [Polynomial.coeff_map] using this
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (D.coeff n) 2).mp hc
        simp only [hn, ↓reduceIte]
        exact (Int.mul_ediv_cancel' h2dvd).symm
      · have hD0 : D.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hn, hD0]
    dsimp [D] at hD_eq
    linear_combination hD_eq
  let β' : 𝓞 K := β - Polynomial.aeval θ.1 R
  have h2β' : (2 : 𝓞 K) * β' = Polynomial.aeval θ.1 g * Polynomial.aeval θ.1 Qpoly := by
    have h1 := congrArg (Polynomial.aeval θ.1) hG_decomp
    rw [hG_aeval, map_add, map_mul, map_mul, aeval_C, eq_intCast, Int.cast_ofNat] at h1
    dsimp [β']
    linear_combination h1
  -- Show both X + 1 and X^2 + X + 1 divide Qbar via prime valuations
  have hh_ne : Polynomial.aeval θ.1 h ≠ 0 := by
    intro h0
    have hQ0 : Polynomial.aeval (θ.1 : K) (h.map (algebraMap ℤ ℚ)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap]
      have := congrArg (algebraMap (𝓞 K) K) h0
      simpa [Polynomial.aeval_algebraMap_apply] using this
    have hdvd := minpoly.dvd ℚ (θ.1 : K) hQ0
    have hmon : (h.map (algebraMap ℤ ℚ)).Monic := by
      have : h.Monic := by
        dsimp [h]
        exact monic_X_pow_add (lt_of_le_of_lt degree_one_le (by decide))
      exact this.map _
    have hle := Polynomial.natDegree_le_of_dvd hdvd hmon.ne_zero
    have hmdeg : (minpoly ℚ (θ.1 : K)).natDegree = 7 := by
      rw [NumberField.RingOfIntegers.minpoly_rat_coe, hmin,
        (trinomial_monic a b).natDegree_map, trinomial_natDegree]
    have hhdeg : (h.map (algebraMap ℤ ℚ)).natDegree ≤ 3 := by
      have : h.natDegree = 3 := by dsimp [h]; compute_degree!
      exact Polynomial.natDegree_map_le.trans this.le
    omega
  have hπ_dvd_Qbar : ∀ π : (ZMod 2)[X], Irreducible π →
      π ∣ (X ^ 3 + 1 : (ZMod 2)[X]) → ¬ π ∣ X → π ∣ Qbar := by
    intro π hπ_irr hπ_h hπ_notX
    have hπ_tr : π ∣ (trinomial a b).map φ2 := by
      rw [htr_map]
      have hfac : (X ^ 7 + X : (ZMod 2)[X]) = X * (X ^ 3 + 1) ^ 2 := by
        linear_combination (-X ^ 4) * h2z
      rw [hfac]
      exact dvd_mul_of_dvd_right (dvd_pow hπ_h (by decide)) X
    obtain ⟨Q, _, hQne, hmem⟩ := exists_prime_over_factor_mod_two hmin hπ_irr hπ_tr
    have hθ_notQ : θ.1 ∉ Q := by
      intro hθQ
      exact hπ_notX (by simpa using (hmem X).mp (by simpa using hθQ))
    have hθ_ne : θ.1 ≠ 0 := fun h0 ↦ hθ_notQ (h0 ▸ Q.zero_mem)
    have hM_notQ : Polynomial.aeval θ.1 M ∉ Q := by
      intro hMQ
      have hdvd4 : π ∣ X ^ 4 := by
        have := (hmem M).mp hMQ
        rwa [hM_map] at this
      exact hπ_notX (hπ_irr.prime.dvd_of_dvd_pow hdvd4)
    have hM_ne : Polynomial.aeval θ.1 M ≠ 0 := fun h0 ↦ hM_notQ (h0 ▸ Q.zero_mem)
    have hh_memQ : Polynomial.aeval θ.1 h ∈ Q := by
      apply (hmem h).mpr
      simpa [h] using hπ_h
    have hg_ne : Polynomial.aeval θ.1 g ≠ 0 := by
      rw [hg_eq, map_mul, aeval_X]
      exact mul_ne_zero hθ_ne hh_ne
    have hval_θ : primeVal Q θ.1 = 0 := by
      by_contra hpos
      exact hθ_notQ ((primeVal_pos_iff hQne hθ_ne).mp (Nat.pos_of_ne_zero hpos))
    have hval_M : primeVal Q (Polynomial.aeval θ.1 M) = 0 := by
      by_contra hpos
      exact hM_notQ ((primeVal_pos_iff hQne hM_ne).mp (Nat.pos_of_ne_zero hpos))
    have hval_h_pos : 1 ≤ primeVal Q (Polynomial.aeval θ.1 h) :=
      (primeVal_pos_iff hQne hh_ne).mpr hh_memQ
    have hval_g_eq_h :
        primeVal Q (Polynomial.aeval θ.1 g) = primeVal Q (Polynomial.aeval θ.1 h) := by
      rw [hg_eq, map_mul, aeval_X, primeVal_mul hθ_ne hh_ne, hval_θ, zero_add]
    have hval_two : primeVal Q (2 : 𝓞 K) = 2 * primeVal Q (Polynomial.aeval θ.1 g) := by
      have h1 : primeVal Q (Polynomial.aeval θ.1 g * Polynomial.aeval θ.1 h) =
          primeVal Q (-(2 : 𝓞 K) * Polynomial.aeval θ.1 M) := congrArg (primeVal Q) hgh_aeval
      rw [primeVal_mul hg_ne hh_ne, ← hval_g_eq_h, neg_mul, primeVal_neg,
        primeVal_mul (by norm_num : (2 : 𝓞 K) ≠ 0) hM_ne, hval_M, add_zero] at h1
      omega
    have hQpoly_memQ : Polynomial.aeval θ.1 Qpoly ∈ Q := by
      by_cases hQ0 : Polynomial.aeval θ.1 Qpoly = 0
      · rw [hQ0]; exact Q.zero_mem
      · have hβ'_ne : β' ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at h2β'
          exact mul_ne_zero hg_ne hQ0 h2β'.symm
        have h1 : primeVal Q ((2 : 𝓞 K) * β') =
            primeVal Q (Polynomial.aeval θ.1 g * Polynomial.aeval θ.1 Qpoly) :=
          congrArg (primeVal Q) h2β'
        rw [primeVal_mul (by norm_num : (2 : 𝓞 K) ≠ 0) hβ'_ne,
          primeVal_mul hg_ne hQ0, hval_two] at h1
        have hval_pos : 0 < primeVal Q (Polynomial.aeval θ.1 Qpoly) := by omega
        exact (primeVal_pos_iff hQne hQ0).mp hval_pos
    have := (hmem Qpoly).mp hQpoly_memQ
    rwa [hQpoly_map] at this
  have hX3_fac : (X ^ 3 + 1 : (ZMod 2)[X]) = (X + 1) * (X ^ 2 + X + 1) := by
    linear_combination (-X - X ^ 2) * h2z
  have hX1_notX : ¬ (X + 1 : (ZMod 2)[X]) ∣ X := by
    intro hdvd
    have h1 : (X + 1 : (ZMod 2)[X]) ∣ 1 := by
      have := dvd_sub (dvd_refl (X + 1 : (ZMod 2)[X])) hdvd
      simpa using this
    exact irreducible_X_add_one_zmod2.not_isUnit (isUnit_of_dvd_one h1)
  have hQ2_notX : ¬ (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ X := by
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd X_ne_zero
    have hd2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
    rw [hd2, Polynomial.natDegree_X] at hle
    omega
  have hX1_Qbar : (X + 1 : (ZMod 2)[X]) ∣ Qbar :=
    hπ_dvd_Qbar (X + 1) irreducible_X_add_one_zmod2 ⟨X ^ 2 + X + 1, hX3_fac⟩ hX1_notX
  have hQ2_Qbar : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ Qbar :=
    hπ_dvd_Qbar (X ^ 2 + X + 1) irreducible_X_sq_add_X_add_one_zmod2
      ⟨X + 1, by rw [hX3_fac, mul_comm]⟩ hQ2_notX
  have hh_dvd_Qbar : (X ^ 3 + 1 : (ZMod 2)[X]) ∣ Qbar := by
    rw [hX3_fac]
    exact hcop3.mul_dvd hX1_Qbar hQ2_Qbar
  have h7_dvd_Gbar : (X ^ 7 + X : (ZMod 2)[X]) ∣ Gbar := by
    rw [hQbar]
    have hprod : (X ^ 7 + X : (ZMod 2)[X]) = g.map φ2 * (X ^ 3 + 1) := by
      rw [hg_map, hX3_fac, hX7_fac]; ring
    rw [hprod]
    exact mul_dvd_mul_left (g.map φ2) hh_dvd_Qbar
  have h7_le := Polynomial.natDegree_le_of_dvd h7_dvd_Gbar hGbar_ne
  have h7_deg : (X ^ 7 + X : (ZMod 2)[X]).natDegree = 7 := by compute_degree!
  have hGbar_le : Gbar.natDegree ≤ G.natDegree := Polynomial.natDegree_map_le
  omega

/-- Whenever $a \equiv 1 \pmod{4}$ and $b \equiv 0 \pmod{4}$, the prime $2$ is not a common index
divisor of the septic number field defined by $x^7 + ax + b$. -/
theorem not_isCommonIndexDivisor_two_of_mod_four {K : Type*} [Field K] [NumberField K]
    {a b : ℤ} (θ : TauCeti.NumberField.IntegralPrimitiveElement K)
    (hmin : minpoly ℤ θ.1 = trinomial a b)
    (ha : a ≡ 1 [ZMOD 4]) (hb : b ≡ 0 [ZMOD 4]) :
    ¬ TauCeti.NumberField.IsCommonIndexDivisor 2 K := fun hcid ↦
  not_two_dvd_index_of_mod_four θ hmin ha hb (hcid.dvd_index θ)

end ModFourRefutation

/-! ### Part 2: Monogenic Witness $x^7 + 9x + 8$ and Disproofs for $p = 2$ -/

section MonogenicWitness

private theorem irreducible_degree_seven_zmod {p : ℕ} [Fact p.Prime]
    {f : (ZMod p)[X]} (hf_mon : f.Monic) (hf_deg : f.natDegree = 7)
    {r1 r2 r3 : (ZMod p)[X]}
    (hd1 : f ∣ X ^ p - r1) (hc1 : IsCoprime (r1 - X) f)
    (hd2 : f ∣ X ^ (p ^ 2) - r2) (hc2 : IsCoprime (r2 - X) f)
    (hd3 : f ∣ X ^ (p ^ 3) - r3) (hc3 : IsCoprime (r3 - X) f) :
    Irreducible f := by
  by_contra hnot
  have hf_ne : f ≠ 0 := hf_mon.ne_zero
  have hf_not_unit : ¬ IsUnit f := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff] at hnot
  push Not at hnot
  obtain ⟨u, v, huv, hu_nu, hv_nu⟩ := hnot hf_not_unit
  have hu_ne : u ≠ 0 := fun h0 ↦ hf_ne (by rw [huv, h0, zero_mul])
  have hv_ne : v ≠ 0 := fun h0 ↦ hf_ne (by rw [huv, h0, mul_zero])
  have hsum_deg : u.natDegree + v.natDegree = 7 := by
    rw [← Polynomial.natDegree_mul hu_ne hv_ne, ← huv, hf_deg]
  have hu_pos : 1 ≤ u.natDegree := by
    by_contra h0
    have hdeg0 : u.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hu_nu hu_ne
    exact hu_nu (isUnit_C.mpr (Ne.isUnit (by simpa using hu_ne)))
  have hv_pos : 1 ≤ v.natDegree := by
    by_contra h0
    have hdeg0 : v.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hv_nu hv_ne
    exact hv_nu (isUnit_C.mpr (Ne.isUnit (by simpa using hv_ne)))
  have hex_small : ∃ w : (ZMod p)[X], w ∣ f ∧ ¬ IsUnit w ∧ w.natDegree ≤ 3 := by
    by_cases hle : u.natDegree ≤ 3
    · exact ⟨u, ⟨v, huv⟩, hu_nu, hle⟩
    · exact ⟨v, ⟨u, by rw [huv, mul_comm]⟩, hv_nu, by omega⟩
  obtain ⟨w, hw_dvd, hw_nu, hw_le⟩ := hex_small
  have hw_ne : w ≠ 0 := fun h0 ↦ hf_ne (zero_dvd_iff.mp (h0 ▸ hw_dvd))
  obtain ⟨q, hq_irr, hq_dvd_w⟩ := WfDvdMonoid.exists_irreducible_factor hw_nu hw_ne
  have hq_dvd_f : q ∣ f := dvd_trans hq_dvd_w hw_dvd
  have hq_le : q.natDegree ≤ 3 := (Polynomial.natDegree_le_of_dvd hq_dvd_w hw_ne).trans hw_le
  have hq_pos : 1 ≤ q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    have hq_ne : q ≠ 0 := hq_irr.ne_zero
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hq_irr hq_ne
    exact hq_irr.not_isUnit (isUnit_C.mpr (Ne.isUnit (by simpa using hq_ne)))
  have : Fact (Irreducible q) := ⟨hq_irr⟩
  let pb := AdjoinRoot.powerBasis hq_irr.ne_zero
  have : FiniteDimensional (ZMod p) (AdjoinRoot q) := pb.finite
  have : Finite (AdjoinRoot q) := Module.finite_of_finite (ZMod p)
  have : Fintype (AdjoinRoot q) := Fintype.ofFinite (AdjoinRoot q)
  have hcard : Fintype.card (AdjoinRoot q) = p ^ q.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := AdjoinRoot q), ZMod.card p, pb.finrank]
    rfl
  have hpow : (AdjoinRoot.root q) ^ (p ^ q.natDegree) = AdjoinRoot.root q := by
    rw [← hcard]
    exact FiniteField.pow_card (AdjoinRoot.root q)
  have hq_dvd_pow : q ∣ X ^ (p ^ q.natDegree) - X := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, hpow, sub_self]
  have hkill : ∀ r : (ZMod p)[X], f ∣ X ^ (p ^ q.natDegree) - r →
      IsCoprime (r - X) f → False := by
    intro r hdr hcr
    have h1 : q ∣ X ^ (p ^ q.natDegree) - r := dvd_trans hq_dvd_f hdr
    have h2 : q ∣ r - X := by
      have hsub := dvd_sub hq_dvd_pow h1
      have heq : (X ^ (p ^ q.natDegree) - X) - (X ^ (p ^ q.natDegree) - r) = r - X := by ring
      rwa [heq] at hsub
    exact hq_irr.not_isUnit (hcr.isUnit_of_dvd' h2 hq_dvd_f)
  interval_cases hqd : q.natDegree
  · exact hkill r1 (by simpa [hqd] using hd1) hc1
  · exact hkill r2 (by simpa [hqd] using hd2) hc2
  · exact hkill r3 (by simpa [hqd] using hd3) hc3

/-- The trinomial $x^7 + 9x + 8$ is irreducible in $\mathbb{Z}[x]$. -/
theorem irreducible_trinomial_9_8 : Irreducible (trinomial 9 8) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply (trinomial_monic 9 8).irreducible_of_irreducible_map (Int.castRingHom (ZMod 5))
  let f : (ZMod 5)[X] := X ^ 7 + 4 * X + 3
  have h5_val : (5 : ZMod 5) = 0 := rfl
  have h5 : (5 : (ZMod 5)[X]) = 0 := by
    rw [← Polynomial.C_ofNat]
    simp [h5_val]
  have hf_eq : (trinomial 9 8).map (Int.castRingHom (ZMod 5)) = f := by
    rw [trinomial_def, Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X]
    dsimp [f]
    have h9 : (9 : ZMod 5) = 4 := rfl
    have h8 : (8 : ZMod 5) = 3 := rfl
    simp [h9, h8, map_ofNat]
  rw [hf_eq]
  have hf_mon : f.Monic := by
    dsimp [f]
    rw [add_assoc]
    have hle : (4 * X + 3 : (ZMod 5)[X]).natDegree ≤ 1 := by compute_degree!
    have hlt : (4 * X + 3 : (ZMod 5)[X]).degree < ((7 : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by omega))
    exact monic_X_pow_add hlt
  have hf_deg : f.natDegree = 7 := by dsimp [f]; compute_degree!
  let I := Ideal.span {f}
  let mk : (ZMod 5)[X] →+* (ZMod 5)[X] ⧸ I := Ideal.Quotient.mk I
  have hdvd_of_mk : ∀ a b : (ZMod 5)[X], mk a = mk b → f ∣ a - b := by
    intro a b hab
    have h0 : mk (a - b) = 0 := by rw [map_sub, hab, sub_self]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hmk_eq : ∀ a b q : (ZMod 5)[X], a - b = f * q → mk a = mk b := by
    intro a b q hab
    rw [← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨q, hab⟩)
  -- Compute X^25 and X^125 modulo f in (ZMod 5)[X]
  let r10 : (ZMod 5)[X] := 2 * X ^ 3 + X ^ 4
  let r20 : (ZMod 5)[X] := 3 + X + X ^ 2 + 4 * X ^ 6
  let r25 : (ZMod 5)[X] := 2 + X + 3 * X ^ 4 + 2 * X ^ 5 + X ^ 6
  let r50 : (ZMod 5)[X] := 3 + 4 * X + 4 * X ^ 2 + 2 * X ^ 3 + 4 * X ^ 6
  let r100 : (ZMod 5)[X] := 3 + 4 * X ^ 2 + 2 * X ^ 4 + 3 * X ^ 5 + 4 * X ^ 6
  let r125 : (ZMod 5)[X] := 4 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 5
  have h10 : mk (X ^ 10) = mk r10 :=
    hmk_eq (X ^ 10) r10 (X ^ 3) (by
      dsimp [f, r10]
      linear_combination (-X ^ 3 - X ^ 4) * h5)
  have h20 : mk (X ^ 20) = mk r20 := by
    have hsq : mk (X ^ 20) = mk (r10 ^ 2) := by
      have : (X ^ 20 : (ZMod 5)[X]) = (X ^ 10) ^ 2 := by ring
      rw [this, map_pow, h10, ← map_pow]
    rw [hsq]
    exact hmk_eq (r10 ^ 2) r20 (4 + X) (by
      dsimp [f, r10, r20]
      linear_combination (-3 - 4 * X - X ^ 2) * h5)
  have h25 : mk (X ^ 25) = mk r25 := by
    have hmul : mk (X ^ 25) = mk (r20 * X ^ 5) := by
      have : (X ^ 25 : (ZMod 5)[X]) = X ^ 20 * X ^ 5 := by ring
      rw [this, map_mul, h20, ← map_mul]
    rw [hmul]
    exact hmk_eq (r20 * X ^ 5) r25 (1 + 4 * X ^ 4) (by
      dsimp [f, r20, r25]
      linear_combination (-1 - X - 3 * X ^ 4 - 3 * X ^ 5) * h5)
  have h50 : mk (X ^ 50) = mk r50 := by
    have hsq : mk (X ^ 50) = mk (r25 ^ 2) := by
      have : (X ^ 50 : (ZMod 5)[X]) = (X ^ 25) ^ 2 := by ring
      rw [this, map_pow, h25, ← map_pow]
    rw [hsq]
    exact hmk_eq (r25 ^ 2) r50 (2 + 4 * X + 2 * X ^ 2 + 4 * X ^ 4 + X ^ 5) (by
      dsimp [f, r25, r50]
      linear_combination (-1 - 4 * X - 5 * X ^ 2 - 2 * X ^ 3 - X ^ 5 + X ^ 8 +
        2 * X ^ 9 + 2 * X ^ 10) * h5)
  have h100 : mk (X ^ 100) = mk r100 := by
    have hsq : mk (X ^ 100) = mk (r50 ^ 2) := by
      have : (X ^ 100 : (ZMod 5)[X]) = (X ^ 50) ^ 2 := by ring
      rw [this, map_pow, h50, ← map_pow]
    rw [hsq]
    exact hmk_eq (r50 ^ 2) r100 (2 + 2 * X + X ^ 2 + X ^ 5) (by
      dsimp [f, r50, r100]
      linear_combination (2 * X + 5 * X ^ 2 + 8 * X ^ 3 + 6 * X ^ 4 + 2 * X ^ 5 +
        4 * X ^ 6 + 6 * X ^ 7 + 6 * X ^ 8 + 3 * X ^ 9 + 3 * X ^ 12) * h5)
  have h125 : mk (X ^ 125) = mk r125 := by
    have hmul : mk (X ^ 125) = mk (r100 * r25) := by
      have : (X ^ 125 : (ZMod 5)[X]) = X ^ 100 * X ^ 25 := by ring
      rw [this, map_mul, h100, h25, ← map_mul]
    rw [hmul]
    exact hmk_eq (r100 * r25) r125 (2 + 3 * X ^ 2 + X ^ 4 + 4 * X ^ 5) (by
      dsimp [f, r100, r25, r125]
      linear_combination (-X - X ^ 2 - 2 * X ^ 3 + 2 * X ^ 4 - X ^ 5 + 2 * X ^ 6 +
        2 * X ^ 7 + 2 * X ^ 8 + 2 * X ^ 9 + 4 * X ^ 10 + 2 * X ^ 11) * h5)
  -- Bézout witnesses for d = 1, 2, 3
  have hc1 : IsCoprime (X ^ 5 - X) f := by
    refine ⟨4 + 2 * X + X ^ 2 + 3 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 3 * X ^ 6,
      2 + 2 * X + 3 * X ^ 2 + 3 * X ^ 3 + 2 * X ^ 4, ?_⟩
    dsimp [f]
    linear_combination (1 + 2 * X + 3 * X ^ 2 + 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 +
      X ^ 8 + X ^ 9 + X ^ 10 + X ^ 11) * h5
  have hc2 : IsCoprime (r25 - X) f := by
    refine ⟨3 + 2 * X + 3 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 + 2 * X ^ 5 + 3 * X ^ 6,
      2 * X + 2 * X ^ 2 + 3 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5, ?_⟩
    dsimp [f, r25]
    linear_combination (1 + 2 * X + 4 * X ^ 2 + 5 * X ^ 3 + 7 * X ^ 4 + 6 * X ^ 5 +
      6 * X ^ 6 + 4 * X ^ 7 + 5 * X ^ 8 + 4 * X ^ 9 + 4 * X ^ 10 + 2 * X ^ 11 + X ^ 12) * h5
  have hc3 : IsCoprime (r125 - X) f := by
    refine ⟨1 + 2 * X + 2 * X ^ 2 + X ^ 3 + 3 * X ^ 4 + 4 * X ^ 6,
      2 + X + 3 * X ^ 2 + 3 * X ^ 4, ?_⟩
    dsimp [f, r125]
    linear_combination (1 + 2 * X + 3 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 +
      4 * X ^ 6 + 2 * X ^ 7 + 4 * X ^ 8 + 4 * X ^ 9 + 3 * X ^ 11) * h5
  exact irreducible_degree_seven_zmod hf_mon hf_deg
    (by simp) hc1 (hdvd_of_mk _ _ h25) hc2 (hdvd_of_mk _ _ h125) hc3

/-- The pair $(a, b) = (9, 8)$ satisfies `SatisfiesAssumption1`. -/
theorem satisfiesAssumption1_9_8 : SatisfiesAssumption1 9 8 := by
  rw [satisfiesAssumption1_iff]
  intro p hp ⟨h6, h7⟩
  have h1 : (p : ℤ) ∣ 9 := dvd_trans (dvd_pow_self _ (by decide)) h6
  have h2 : (p : ℤ) ∣ 8 := dvd_trans (dvd_pow_self _ (by decide)) h7
  have hd : (p : ℤ) ∣ 1 := by
    simpa using dvd_sub h1 h2
  have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp hd
  exact hp.not_dvd_one hp1

private theorem prime_78569 : Nat.Prime 78569 := by
  refine lucas_primality 78569 3 (by decide) ?_
  intro q hq hdvd
  have hfac : (78569 - 1 : ℕ) = 2 ^ 3 * 7 * 23 * 61 := by norm_num
  rw [hfac] at hdvd
  have hcases : q = 2 ∨ q = 7 ∨ q = 23 ∨ q = 61 := by
    rcases hq.dvd_mul.mp hdvd with h1 | h61
    · rcases hq.dvd_mul.mp h1 with h2 | h23
      · rcases hq.dvd_mul.mp h2 with h2p | h7
        · left
          exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h2p)
        · right; left
          exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h7
      · right; right; left
        exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h23
    · right; right; right
      exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h61
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

/-- The integer $6860016529$ is prime. -/
theorem prime_6860016529 : Nat.Prime 6860016529 := by
  refine lucas_primality 6860016529 23 (by decide) ?_
  intro q hq hdvd
  have hfac : (6860016529 - 1 : ℕ) = 2 ^ 4 * 3 * 17 * 107 * 78569 := by norm_num
  rw [hfac] at hdvd
  have hcases : q = 2 ∨ q = 3 ∨ q = 17 ∨ q = 107 ∨ q = 78569 := by
    rcases hq.dvd_mul.mp hdvd with h1 | h78569
    · rcases hq.dvd_mul.mp h1 with h2 | h107
      · rcases hq.dvd_mul.mp h2 with h3 | h17
        · rcases hq.dvd_mul.mp h3 with h2p | h3p
          · left
            exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h2p)
          · right; left
            exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3p
        · right; right; left
          exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h17
      · right; right; right; left
        exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h107
    · right; right; right; right
      exact (Nat.prime_dvd_prime_iff_eq hq prime_78569).mp h78569
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Any integral primitive element with minimal polynomial $x^7 + 9x + 8$ has index $1$. -/
theorem index_eq_one_of_trinomial_9_8 {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K)
    (hmin : minpoly ℤ θ.1 = trinomial 9 8) :
    θ.index = 1 := by
  by_contra hne
  have hpos : 0 < θ.index := θ.index_pos
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : θ.index ≠ 1)
  have hdiscr := discr_trinomial_eq_index_sq_mul_discr θ hmin
  have hval : (-7 ^ 7 * (8 : ℤ) ^ 6 - 6 ^ 6 * (9 : ℤ) ^ 7 : ℤ) = -(2 ^ 6 * 6860016529) := by
    norm_num
  rw [hval] at hdiscr
  have hp2_dvd : (p : ℤ) ^ 2 ∣ -(2 ^ 6 * 6860016529 : ℤ) := by
    rw [hdiscr]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hp_dvd) 2) _
  have hp2_nat : p ^ 2 ∣ 2 ^ 6 * 6860016529 := by
    have := dvd_neg.mp hp2_dvd
    exact Int.natCast_dvd_natCast.mp (by exact_mod_cast this)
  have hp_eq2 : p = 2 := by
    by_cases hp2 : p = 2
    · exact hp2
    · have hcop : Nat.Coprime (p ^ 2) (2 ^ 6) :=
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow 2 6
      have hdvd_big : p ^ 2 ∣ 6860016529 := hcop.dvd_of_dvd_mul_left hp2_nat
      have hp_eq_big : p = 6860016529 :=
        (Nat.prime_dvd_prime_iff_eq hp prime_6860016529).mp
          (dvd_trans (dvd_pow_self p (by decide)) hdvd_big)
      rw [hp_eq_big] at hdvd_big
      norm_num at hdvd_big
  rw [hp_eq2] at hp_dvd
  exact not_two_dvd_index_of_mod_four θ hmin (by decide) (by decide) hp_dvd

/-- Every septic number field defined by $x^7 + 9x + 8$ is monogenic. -/
theorem isMonogenic_of_trinomial_9_8 {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K)
    (hmin : minpoly ℤ θ.1 = trinomial 9 8) :
    TauCeti.NumberField.IsMonogenic K :=
  TauCeti.NumberField.isMonogenic_iff_exists_index_eq_one.mpr
    ⟨θ, index_eq_one_of_trinomial_9_8 θ hmin⟩

/-- Non-vacuity witness: there exist integers $a, b$, a septic number field $K$, and an integral
primitive element $\theta$ satisfying irreducibility of $x^7 + ax + b$, `SatisfiesAssumption1`,
and $\mathrm{minpoly}_{\mathbb{Z}}(\theta) = x^7 + ax + b$. -/
theorem standing_hypotheses_inhabited :
    ∃ (a b : ℤ) (K : Type) (_ : Field K) (_ : NumberField K)
      (θ : TauCeti.NumberField.IntegralPrimitiveElement K),
      Irreducible (trinomial a b) ∧ SatisfiesAssumption1 a b ∧
        minpoly ℤ θ.1 = trinomial a b := by
  obtain ⟨K, _, _, θ, hmin⟩ := exists_numberField_of_irreducible_trinomial irreducible_trinomial_9_8
  exact ⟨9, 8, K, inferInstance, inferInstance, θ,
    irreducible_trinomial_9_8, satisfiesAssumption1_9_8, hmin⟩

/-- Disproof of the literal biconditional criterion for $2$ being a common index divisor of the
field defined by $x^7 + ax + b$, witnessed by the monogenic field $x^7 + 9x + 8$. -/
theorem disproof_theorem_1_1 :
    ¬ (∀ (a b : ℤ), Irreducible (trinomial a b) → SatisfiesAssumption1 a b →
      ∀ (K : Type) [Field K] [NumberField K]
        (θ : TauCeti.NumberField.IntegralPrimitiveElement K),
        minpoly ℤ θ.1 = trinomial a b →
        (TauCeti.NumberField.IsCommonIndexDivisor 2 K ↔ Thm1_1_Condition a b)) := by
  intro hall
  obtain ⟨K, _, _, θ, hmin⟩ := exists_numberField_of_irreducible_trinomial irreducible_trinomial_9_8
  have hiff := hall 9 8 irreducible_trinomial_9_8 satisfiesAssumption1_9_8 K θ hmin
  have hcond : Thm1_1_Condition 9 8 := by
    rw [thm1_1_Condition_iff]
    right; right; left
    exact ⟨by decide, by decide⟩
  exact not_isCommonIndexDivisor_two_of_mod_four θ hmin (by decide) (by decide) (hiff.mpr hcond)

/-- Disproof of the literal non-monogenicity criterion when $8 \mid a \pm 1$ and $8 \mid b$,
witnessed by the monogenic field $x^7 + 9x + 8$. -/
theorem disproof_corollary_1 :
    ¬ (∀ (a b : ℤ), Irreducible (trinomial a b) → SatisfiesAssumption1 a b →
      ((8 : ℤ) ∣ a + 1 ∨ (8 : ℤ) ∣ a - 1) → (8 : ℤ) ∣ b →
      ∀ (K : Type) [Field K] [NumberField K]
        (θ : TauCeti.NumberField.IntegralPrimitiveElement K),
        minpoly ℤ θ.1 = trinomial a b →
        ¬ TauCeti.NumberField.IsMonogenic K) := by
  intro hall
  obtain ⟨K, _, _, θ, hmin⟩ := exists_numberField_of_irreducible_trinomial irreducible_trinomial_9_8
  have hnot := hall 9 8 irreducible_trinomial_9_8 satisfiesAssumption1_9_8
    (Or.inr (by decide)) (by decide) K θ hmin
  exact hnot (isMonogenic_of_trinomial_9_8 θ hmin)

end MonogenicWitness

/-! ### Part 3: Witness $x^7 + 27x + 729$ and Disproof for $p = 3$ -/

section PrimeThreeWitness

/-- The trinomial $x^7 + 27x + 729$ is irreducible in $\mathbb{Z}[x]$. -/
theorem irreducible_trinomial_27_729 : Irreducible (trinomial 27 729) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply (trinomial_monic 27 729).irreducible_of_irreducible_map (Int.castRingHom (ZMod 2))
  let f : (ZMod 2)[X] := X ^ 7 + X + 1
  have h2_val : (2 : ZMod 2) = 0 := rfl
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← Polynomial.C_ofNat]
    simp [h2_val]
  have hf_eq : (trinomial 27 729).map (Int.castRingHom (ZMod 2)) = f := by
    rw [trinomial_def, Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X]
    dsimp [f]
    have h27 : (27 : ZMod 2) = 1 := rfl
    have h729 : (729 : ZMod 2) = 1 := rfl
    simp [h27, h729]
  rw [hf_eq]
  have hf_mon : f.Monic := by
    dsimp [f]
    rw [add_assoc]
    have hle : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 := by compute_degree!
    have hlt : (X + 1 : (ZMod 2)[X]).degree < ((7 : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by omega))
    exact monic_X_pow_add hlt
  have hf_deg : f.natDegree = 7 := by dsimp [f]; compute_degree!
  have hd3 : f ∣ X ^ (2 ^ 3) - (X + X ^ 2) := by
    refine ⟨X, ?_⟩
    dsimp [f]
    linear_combination (-X - X ^ 2) * h2
  have hc1 : IsCoprime (X ^ 2 - X) f := by
    refine ⟨1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5, 1, ?_⟩
    dsimp [f]
    linear_combination (X ^ 7) * h2
  have hc2 : IsCoprime (X ^ 4 - X) f := by
    refine ⟨1 + X ^ 3, 1, ?_⟩
    dsimp [f]
    linear_combination (X ^ 7) * h2
  have hc3 : IsCoprime ((X + X ^ 2) - X) f := by
    refine ⟨1 + X ^ 5 + X ^ 6, 1 + X, ?_⟩
    dsimp [f]
    linear_combination (X + X ^ 2 + X ^ 7 + X ^ 8) * h2
  exact irreducible_degree_seven_zmod hf_mon hf_deg
    (by simp) hc1 (by simp) hc2 hd3 hc3

/-- The pair $(a, b) = (27, 729)$ satisfies `SatisfiesAssumption1`. -/
theorem satisfiesAssumption1_27_729 : SatisfiesAssumption1 27 729 := by
  rw [satisfiesAssumption1_iff]
  intro p hp ⟨h6, _⟩
  have h6_nat : p ^ 6 ∣ 27 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h6)
  have hle : p ^ 6 ≤ 27 := Nat.le_of_dvd (by decide) h6_nat
  have hp2 : 2 ≤ p := hp.two_le
  have h64 : 64 ≤ p ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ p ^ 6 := Nat.pow_le_pow_left hp2 6
  omega

private theorem prime_ne_bot_of_liesOver_three {K : Type*} [Field K] [NumberField K]
    {Q : Ideal (𝓞 K)} (hQ : Q ∈ (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K)) : Q ≠ ⊥ := by
  intro hbot
  have hover := hQ.2.over
  rw [hbot] at hover
  have h3 : ((3 : ℕ) : ℤ) ∈ Ideal.span {((3 : ℕ) : ℤ)} := Ideal.subset_span rfl
  rw [hover] at h3
  have h0 : algebraMap ℤ (𝓞 K) ((3 : ℕ) : ℤ) = 0 := Ideal.mem_bot.mp h3
  simp at h0

private theorem ramificationIdx_pos_of_over_three {K : Type*} [Field K] [NumberField K]
    {Q : Ideal (𝓞 K)} (hQ : Q ∈ (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K)) :
    1 ≤ Q.ramificationIdx ℤ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Q.IsPrime := hQ.1
  have : Q.LiesOver (Ideal.span {((3 : ℕ) : ℤ)}) := hQ.2
  have hQne : Q ≠ ⊥ := prime_ne_bot_of_liesOver_three hQ
  have h3Q : ((3 : ℕ) : 𝓞 K) ∈ Q := by
    have hmem : ((3 : ℕ) : ℤ) ∈ Q.under ℤ := by
      rw [← hQ.2.over]
      exact Ideal.subset_span rfl
    simpa [Ideal.mem_comap] using hmem
  have hpos := (primeVal_pos_iff hQne (by norm_num : ((3 : ℕ) : 𝓞 K) ≠ 0)).mpr h3Q
  rwa [primeVal_prime_eq_ramificationIdx (p := 3)] at hpos

private theorem padicValInt_three_pow (k : ℕ) : padicValInt 3 ((3 : ℤ) ^ k) = k := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [padicValInt, Int.natAbs_pow]
  change multiplicity 3 (3 ^ k) = k
  exact multiplicity_pow_self (by decide) Nat.prime_three.prime.not_isUnit k

private theorem padicValInt_neg_three_pow (k : ℕ) : padicValInt 3 (-((3 : ℤ) ^ k)) = k := by
  rw [padicValInt, Int.natAbs_neg]
  exact padicValInt_three_pow k

private theorem valuation_dichotomy_27_729 {K : Type*} [Field K] [NumberField K]
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial 27 729)
    {Q : Ideal (𝓞 K)} (hQ : Q ∈ (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K)) :
    2 * primeVal Q θ.1 = Q.ramificationIdx ℤ ∨ primeVal Q θ.1 = 3 * Q.ramificationIdx ℤ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Q.IsPrime := hQ.1
  have : Q.LiesOver (Ideal.span {((3 : ℕ) : ℤ)}) := hQ.2
  have hQne : Q ≠ ⊥ := prime_ne_bot_of_liesOver_three hQ
  have he_pos : 1 ≤ Q.ramificationIdx ℤ := ramificationIdx_pos_of_over_three hQ
  have hθ_ne : θ.1 ≠ 0 := by
    intro h0
    have hn := norm_theta hmin
    have hnz : Algebra.norm ℤ θ.1 = 0 := (Algebra.norm_eq_zero_iff (R := ℤ) (S := 𝓞 K)).mpr h0
    omega
  set v := primeVal Q θ.1
  set e := Q.ramificationIdx ℤ
  have ht1_ne : θ.1 ^ 7 ≠ 0 := pow_ne_zero 7 hθ_ne
  have ht2_ne : (27 : 𝓞 K) * θ.1 ≠ 0 := mul_ne_zero (by norm_num) hθ_ne
  have ht3_ne : (729 : 𝓞 K) ≠ 0 := by norm_num
  have hv1 : primeVal Q (θ.1 ^ 7) = 7 * v := primeVal_pow hθ_ne 7
  have hv2 : primeVal Q ((27 : 𝓞 K) * θ.1) = 3 * e + v := by
    rw [primeVal_mul (by norm_num) hθ_ne]
    have h27 : primeVal Q ((27 : ℤ) : 𝓞 K) = padicValInt 3 27 * e :=
      primeVal_intCast (p := 3) (by norm_num : (27 : ℤ) ≠ 0)
    have hp27 : padicValInt 3 27 = 3 := by
      have : (27 : ℤ) = (3 : ℤ) ^ 3 := by norm_num
      rw [this, padicValInt_three_pow]
    rw [hp27] at h27
    simpa [v] using congrArg (· + v) h27
  have hv3 : primeVal Q (729 : 𝓞 K) = 6 * e := by
    have h729 : primeVal Q ((729 : ℤ) : 𝓞 K) = padicValInt 3 729 * e :=
      primeVal_intCast (p := 3) (by norm_num : (729 : ℤ) ≠ 0)
    have hp729 : padicValInt 3 729 = 6 := by
      have : (729 : ℤ) = (3 : ℤ) ^ 6 := by norm_num
      rw [this, padicValInt_three_pow]
    rw [hp729] at h729
    simpa using h729
  have hsum : θ.1 ^ 7 + (27 : 𝓞 K) * θ.1 + (729 : 𝓞 K) = 0 := by
    simpa using theta_eq_zero hmin
  have hstrict : ∀ x y z : 𝓞 K, x ≠ 0 → y ≠ 0 → z ≠ 0 → x + y + z = 0 →
      primeVal Q x < primeVal Q y → primeVal Q x < primeVal Q z → False := by
    intro x y z hx hy hz hxyz hxy hxz
    obtain ⟨hxy_ne, hval_xy⟩ := primeVal_add_eq_left hQne hx hy hxy
    have hlt : primeVal Q (x + y) < primeVal Q z := hval_xy ▸ hxz
    exact (primeVal_add_eq_left hQne hxy_ne hz hlt).1 hxyz
  by_contra hneither
  push Not at hneither
  obtain ⟨h1, h2⟩ := hneither
  have hlt1 : ¬ (7 * v < 3 * e + v ∧ 7 * v < 6 * e) := fun ⟨a, b⟩ ↦
    hstrict _ _ _ ht1_ne ht2_ne ht3_ne hsum (by omega) (by omega)
  have hlt2 : ¬ (3 * e + v < 7 * v ∧ 3 * e + v < 6 * e) := fun ⟨a, b⟩ ↦
    hstrict _ _ _ ht2_ne ht1_ne ht3_ne (by linear_combination hsum) (by omega) (by omega)
  have hlt3 : ¬ (6 * e < 7 * v ∧ 6 * e < 3 * e + v) := fun ⟨a, b⟩ ↦
    hstrict _ _ _ ht3_ne ht1_ne ht2_ne (by linear_combination hsum) (by omega) (by omega)
  omega

private theorem exists_unique_typeII_prime_27_729 {K : Type*} [Field K] [NumberField K]
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial 27 729) :
    ∃ Q₀ ∈ (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K),
      Q₀.ramificationIdx ℤ = 1 ∧ Q₀.inertiaDeg ℤ = 1 ∧ primeVal Q₀ θ.1 = 3 ∧
      ∀ Q ∈ (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K),
        Q ≠ Q₀ → 2 ≤ Q.ramificationIdx ℤ := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hθ_ne : θ.1 ≠ 0 := by
    intro h0
    have hn := norm_theta hmin
    have hnz : Algebra.norm ℤ θ.1 = 0 := (Algebra.norm_eq_zero_iff (R := ℤ) (S := 𝓞 K)).mpr h0
    omega
  set S := ((Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K)).toFinset
  let S₁ := S.filter (fun Q ↦ 2 * primeVal Q θ.1 = Q.ramificationIdx ℤ)
  let S₂ := S.filter (fun Q ↦ primeVal Q θ.1 = 3 * Q.ramificationIdx ℤ)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_filter]
    intro Q hQ h1 h2
    have he := ramificationIdx_pos_of_over_three (Set.mem_toFinset.mp hQ)
    omega
  have hunion : S₁ ∪ S₂ = S := by
    ext Q
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hQ, _⟩ | ⟨hQ, _⟩) <;> exact hQ
    · intro hQ
      rcases valuation_dichotomy_27_729 hmin (Set.mem_toFinset.mp hQ) with h1 | h2
      · exact Or.inl ⟨hQ, h1⟩
      · exact Or.inr ⟨hQ, h2⟩
  set A := ∑ Q ∈ S₁, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ
  set B := ∑ Q ∈ S₂, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ
  have hAB : A + B = 7 := by
    rw [← Finset.sum_union hdisj, hunion]
    have h7 := sum_ramification_inertia_eq_seven 3 hmin
    convert h7
  have hnorm_θ : padicValInt 3 (Algebra.norm ℤ θ.1) = 6 := by
    rw [norm_theta hmin]
    have : (-729 : ℤ) = -((3 : ℤ) ^ 6) := by norm_num
    rw [this, padicValInt_neg_three_pow]
  have hA6B : A + 6 * B = 12 := by
    have hsum := padicValInt_norm_eq_sum (p := 3) hθ_ne
    rw [hnorm_θ] at hsum
    have hsumS : 6 = ∑ Q ∈ S, Q.inertiaDeg ℤ * primeVal Q θ.1 := by convert hsum
    have h12 : 12 = ∑ Q ∈ S, 2 * (Q.inertiaDeg ℤ * primeVal Q θ.1) := by
      rw [← Finset.mul_sum, ← hsumS]
      norm_num
    rw [← hunion, Finset.sum_union hdisj] at h12
    have hS1 : ∑ Q ∈ S₁, 2 * (Q.inertiaDeg ℤ * primeVal Q θ.1) = A := by
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      have h2v := (Finset.mem_filter.mp hQ).2
      calc 2 * (Q.inertiaDeg ℤ * primeVal Q θ.1)
          = (2 * primeVal Q θ.1) * Q.inertiaDeg ℤ := by ring
        _ = Q.ramificationIdx ℤ * Q.inertiaDeg ℤ := by rw [h2v]
    have hS2 : ∑ Q ∈ S₂, 2 * (Q.inertiaDeg ℤ * primeVal Q θ.1) = 6 * B := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      have hv3 := (Finset.mem_filter.mp hQ).2
      rw [hv3]
      ring
    rw [hS1, hS2] at h12
    exact h12.symm
  have hB1 : B = 1 := by omega
  have hS2_ne : S₂.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : B = 0 := by simp [B, hempty]
    omega
  obtain ⟨Q₀, hQ₀_S2⟩ := hS2_ne
  have hQ₀_S : Q₀ ∈ S := (Finset.mem_filter.mp hQ₀_S2).1
  have hQ₀_over : Q₀ ∈ (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K) := Set.mem_toFinset.mp hQ₀_S
  have hQ₀_val_eq : primeVal Q₀ θ.1 = 3 * Q₀.ramificationIdx ℤ := (Finset.mem_filter.mp hQ₀_S2).2
  have hterm_pos : ∀ Q ∈ S, 1 ≤ Q.ramificationIdx ℤ * Q.inertiaDeg ℤ := by
    intro Q hQ
    have hQo := Set.mem_toFinset.mp hQ
    have : Q.IsPrime := hQo.1
    exact Nat.mul_pos (ramificationIdx_pos_of_over_three hQo) (Ideal.inertiaDeg_pos Q ℤ)
  have hS2_eq : S₂ = {Q₀} := by
    by_contra hne
    have hsub : {Q₀} ⊂ S₂ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hQ₀_S2, Ne.symm hne⟩
    obtain ⟨Q', hQ'_S2, hQ'_ne⟩ := Finset.exists_of_ssubset hsub
    have hQ'_ne0 : Q' ≠ Q₀ := by simpa using hQ'_ne
    have hle :
        Q₀.ramificationIdx ℤ * Q₀.inertiaDeg ℤ + Q'.ramificationIdx ℤ * Q'.inertiaDeg ℤ ≤ B := by
      have hpair : ({Q₀, Q'} : Finset _) ⊆ S₂ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum_le := Finset.sum_le_sum_of_subset
        (f := fun Q ↦ Q.ramificationIdx ℤ * Q.inertiaDeg ℤ) hpair
      rw [Finset.sum_pair hQ'_ne0.symm] at hsum_le
      exact hsum_le
    have h1 := hterm_pos Q₀ hQ₀_S
    have h2 := hterm_pos Q' (Finset.mem_filter.mp hQ'_S2).1
    omega
  have hQ₀_ef : Q₀.ramificationIdx ℤ * Q₀.inertiaDeg ℤ = 1 := by
    have : B = Q₀.ramificationIdx ℤ * Q₀.inertiaDeg ℤ := by simp [B, hS2_eq]
    omega
  have hQ₀_e : Q₀.ramificationIdx ℤ = 1 := (mul_eq_one.mp hQ₀_ef).1
  have hQ₀_f : Q₀.inertiaDeg ℤ = 1 := (mul_eq_one.mp hQ₀_ef).2
  refine ⟨Q₀, hQ₀_over, hQ₀_e, hQ₀_f, by omega, ?_⟩
  intro Q hQo hne
  have hQ_S : Q ∈ S := Set.mem_toFinset.mpr hQo
  have hQ_S1 : Q ∈ S₁ := by
    have hU : Q ∈ S₁ ∪ S₂ := hunion.symm ▸ hQ_S
    rcases Finset.mem_union.mp hU with h1 | h2
    · exact h1
    · rw [hS2_eq, Finset.mem_singleton] at h2
      exact absurd h2 hne
  have h2v := (Finset.mem_filter.mp hQ_S1).2
  have he := ramificationIdx_pos_of_over_three hQo
  omega

private theorem exists_beta_27_729 {K : Type*} [Field K] [NumberField K]
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial 27 729) :
    ∃ β : 𝓞 K, (9 : 𝓞 K) * β = θ.1 * (θ.1 ^ 2 + 3) ∧
      Algebra.norm ℤ β = -81 ∧ Algebra.norm ℤ (β - 1) = -183 ∧
      Algebra.norm ℤ (β + 1) = -51 := by
  have hK : Module.finrank ℚ K = 7 := finrank_eq_seven hmin
  let βK : K := (θ.1 : K) * ((θ.1 : K) ^ 2 + 3) / 9
  let Pβ : ℤ[X] :=
    X ^ 7 + X ^ 5 + C 21 * X ^ 4 + X ^ 3 + C 15 * X ^ 2 + C 63 * X + C 81
  have hPβ_mon : Pβ.Monic := by
    have hdeg_lt :
        (X ^ 5 + C 21 * X ^ 4 + X ^ 3 + C 15 * X ^ 2 + C 63 * X + C 81 : ℤ[X]).degree <
          ((7 : ℕ) : WithBot ℕ) := by
      have h5 :
          (X ^ 5 + C 21 * X ^ 4 + X ^ 3 + C 15 * X ^ 2 + C 63 * X + C 81 : ℤ[X]).natDegree ≤
            5 := by compute_degree!
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by omega))
    have hrew : Pβ = X ^ 7 + (X ^ 5 + C 21 * X ^ 4 + X ^ 3 + C 15 * X ^ 2 + C 63 * X + C 81) := by
      dsimp [Pβ]; ring
    rw [hrew]
    exact monic_X_pow_add hdeg_lt
  have hPβ_deg : Pβ.natDegree = 7 := by dsimp [Pβ]; compute_degree!
  have hθK_root : (θ.1 : K) ^ 7 + 27 * (θ.1 : K) + 729 = 0 := by
    have h0 := congrArg (algebraMap (𝓞 K) K) (theta_eq_zero hmin)
    simp only [map_add, map_mul, map_pow, Int.cast_ofNat, map_zero] at h0
    exact h0
  have hβK_root : Polynomial.aeval βK Pβ = 0 := by
    have hmul : (9 : K) ^ 7 * Polynomial.aeval βK Pβ = 0 := by
      simp only [Pβ, βK, map_add, map_mul, map_pow, aeval_X, map_ofNat]
      field_simp
      set t : K := (θ.1 : K)
      have h0 : t ^ 7 + 27 * t + 729 = 0 := hθK_root
      linear_combination
        (531441 + 118098 * t + 6561 * t ^ 2 + 45927 * t ^ 3 + 7290 * t ^ 4 + 3483 * t ^ 6 -
          729 * t ^ 7 + 999 * t ^ 8 + 189 * t ^ 10 + 21 * t ^ 12 + t ^ 14) * h0
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hβK_int : IsIntegral ℤ βK := ⟨Pβ, hPβ_mon, by rwa [← Polynomial.aeval_def]⟩
  let β : 𝓞 K := ⟨βK, hβK_int⟩
  have h9β : (9 : 𝓞 K) * β = θ.1 * (θ.1 ^ 2 + 3) := by
    apply Subtype.ext
    change (9 : K) * βK = (θ.1 : K) * ((θ.1 : K) ^ 2 + 3)
    dsimp [βK]
    ring
  have hβ_aeval : Polynomial.aeval β Pβ = 0 := by
    apply Subtype.ext
    change (algebraMap (𝓞 K) K) (Polynomial.aeval β Pβ) = 0
    rw [← Polynomial.aeval_algebraMap_apply]
    exact hβK_root
  have hβ_not_int : β ∉ Set.range (algebraMap ℤ (𝓞 K)) := by
    rintro ⟨m, hm⟩
    have h3eq : θ.1 ^ 3 + 3 * θ.1 - (9 * m : 𝓞 K) = 0 := by
      have h1 := h9β
      rw [← hm] at h1
      change (9 : 𝓞 K) * (m : 𝓞 K) = θ.1 * (θ.1 ^ 2 + 3) at h1
      linear_combination -h1
    let Q3 : ℚ[X] := X ^ 3 + C 3 * X - C (9 * m : ℚ)
    have hQ3_root : Polynomial.aeval (θ.1 : K) Q3 = 0 := by
      have h0 := congrArg (algebraMap (𝓞 K) K) h3eq
      simp only [Q3, map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat,
        map_intCast, map_zero] at h0 ⊢
      simpa using h0
    have hQ3_mon : Q3.Monic := by
      dsimp [Q3]
      rw [sub_eq_add_neg, add_assoc]
      have hle : (C 3 * X + -C (9 * m : ℚ) : ℚ[X]).natDegree ≤ 1 := by compute_degree!
      have hlt : (C 3 * X + -C (9 * m : ℚ) : ℚ[X]).degree < ((3 : ℕ) : WithBot ℕ) :=
        lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr (by omega))
      exact monic_X_pow_add hlt
    have hdvd := minpoly.dvd ℚ (θ.1 : K) hQ3_root
    have hle := Polynomial.natDegree_le_of_dvd hdvd hQ3_mon.ne_zero
    have hmdeg : (minpoly ℚ (θ.1 : K)).natDegree = 7 := by
      rw [NumberField.RingOfIntegers.minpoly_rat_coe, hmin,
        (trinomial_monic 27 729).natDegree_map, trinomial_natDegree]
    have hQ3_deg : Q3.natDegree ≤ 3 := by dsimp [Q3]; compute_degree!
    omega
  have hnorm_β : Algebra.norm ℤ β = -81 := by
    have h := norm_eq_neg_coeff_zero_of_aeval_eq_zero hK hPβ_mon hPβ_deg hβ_aeval hβ_not_int
    have hc0 : Pβ.coeff 0 = 81 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [Pβ]
    rw [hc0] at h
    exact h
  have hnorm_shift : ∀ c : ℤ, Algebra.norm ℤ (β - (c : 𝓞 K)) = -(Pβ.eval c) := by
    intro c
    let Pc : ℤ[X] := Pβ.comp (X + C c)
    have hPc_mon : Pc.Monic :=
      hPβ_mon.comp (monic_X_add_C c) (by rw [natDegree_X_add_C]; decide)
    have hPc_deg : Pc.natDegree = 7 := by
      dsimp [Pc]
      rw [Polynomial.natDegree_comp, hPβ_deg, natDegree_X_add_C, mul_one]
    have hPc_root : Polynomial.aeval (β - (c : 𝓞 K)) Pc = 0 := by
      dsimp [Pc]
      rw [Polynomial.aeval_comp]
      have hsub : Polynomial.aeval (β - (c : 𝓞 K)) (X + C c) = β := by simp
      rw [hsub]
      exact hβ_aeval
    have hnot_int : β - (c : 𝓞 K) ∉ Set.range (algebraMap ℤ (𝓞 K)) := by
      rintro ⟨k, hk⟩
      apply hβ_not_int
      refine ⟨k + c, ?_⟩
      rw [map_add, hk]
      simp
    have h := norm_eq_neg_coeff_zero_of_aeval_eq_zero hK hPc_mon hPc_deg hPc_root hnot_int
    have hc0 : Pc.coeff 0 = Pβ.eval c := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [Pc, Polynomial.eval_comp]
    rw [hc0] at h
    exact h
  have hnorm_sub1 : Algebra.norm ℤ (β - 1) = -183 := by
    have h := hnorm_shift 1
    have hev : Pβ.eval 1 = 183 := by simp [Pβ]
    simpa [hev] using h
  have hnorm_add1 : Algebra.norm ℤ (β + 1) = -51 := by
    have h := hnorm_shift (-1)
    have hev : Pβ.eval (-1) = 51 := by simp [Pβ]
    simpa [sub_neg_eq_add, hev] using h
  exact ⟨β, h9β, hnorm_β, hnorm_sub1, hnorm_add1⟩

/-- The prime $3$ is a common index divisor of every septic number field defined by
$x^7 + 27x + 729$. -/
theorem isCommonIndexDivisor_three_of_trinomial_27_729 {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K)
    (hmin : minpoly ℤ θ.1 = trinomial 27 729) :
    TauCeti.NumberField.IsCommonIndexDivisor 3 K := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hθ_ne : θ.1 ≠ 0 := by
    intro h0
    have hn := norm_theta hmin
    have hnz : Algebra.norm ℤ θ.1 = 0 := (Algebra.norm_eq_zero_iff (R := ℤ) (S := 𝓞 K)).mpr h0
    omega
  obtain ⟨Q₀, hQ₀_over, hQ₀_e, hQ₀_f, hQ₀_vθ, hother_e⟩ :=
    exists_unique_typeII_prime_27_729 hmin
  obtain ⟨β, h9β, hnorm_β, hnorm_sub1, hnorm_add1⟩ := exists_beta_27_729 hmin
  have hβ_ne : β ≠ 0 := by
    intro h0
    have hnz := (Algebra.norm_eq_zero_iff (R := ℤ) (S := 𝓞 K)).mpr h0
    omega
  have hβ_sub1_ne : β - 1 ≠ 0 := by
    intro h0
    have hnz := (Algebra.norm_eq_zero_iff (R := ℤ) (S := 𝓞 K)).mpr h0
    omega
  have hβ_add1_ne : β + 1 ≠ 0 := by
    intro h0
    have hnz := (Algebra.norm_eq_zero_iff (R := ℤ) (S := 𝓞 K)).mpr h0
    omega
  have hQ₀_vβ : primeVal Q₀ β = 2 := by
    have : Q₀.IsPrime := hQ₀_over.1
    have : Q₀.LiesOver (Ideal.span {(3 : ℤ)}) := hQ₀_over.2
    have hQ₀_ne : Q₀ ≠ ⊥ := prime_ne_bot_of_liesOver_three hQ₀_over
    have hv_sq : primeVal Q₀ (θ.1 ^ 2) = 6 := by
      rw [primeVal_pow hθ_ne 2, hQ₀_vθ]
    have hv_3 : primeVal Q₀ (3 : 𝓞 K) = 1 := by
      have h3c : ((3 : ℕ) : 𝓞 K) = 3 := by norm_num
      rw [← h3c, primeVal_prime_eq_ramificationIdx (p := 3), hQ₀_e]
    obtain ⟨h3sq_ne, hv_3sq⟩ :=
      primeVal_add_eq_left hQ₀_ne (by norm_num : (3 : 𝓞 K) ≠ 0) (pow_ne_zero 2 hθ_ne) (by omega)
    have hsq3_ne : θ.1 ^ 2 + 3 ≠ 0 := by rwa [add_comm]
    have hv_sq3 : primeVal Q₀ (θ.1 ^ 2 + 3) = 1 := by rw [add_comm, hv_3sq, hv_3]
    have h1 := congrArg (primeVal Q₀) h9β
    rw [primeVal_mul (by norm_num : (9 : 𝓞 K) ≠ 0) hβ_ne, primeVal_mul hθ_ne hsq3_ne,
      hQ₀_vθ, hv_sq3] at h1
    have hv_9 : primeVal Q₀ (9 : 𝓞 K) = 2 := by
      have h := primeVal_intCast (p := 3) (Q := Q₀) (by norm_num : (9 : ℤ) ≠ 0)
      have hp9 : padicValInt 3 9 = 2 := by
        have : (9 : ℤ) = (3 : ℤ) ^ 2 := by norm_num
        rw [this, padicValInt_three_pow]
      rw [hp9, hQ₀_e] at h
      simpa using h
    omega
  have hQ₀_mem_β : β ∈ Q₀ := by
    have : Q₀.IsPrime := hQ₀_over.1
    exact (primeVal_pos_iff (prime_ne_bot_of_liesOver_three hQ₀_over) hβ_ne).mp (by omega)
  obtain ⟨Qp, hQp_over, hQp_mem⟩ :=
    exists_primeOver_mem_of_dvd_norm (p := 3) hβ_sub1_ne (by rw [hnorm_sub1]; decide)
  obtain ⟨Qm, hQm_over, hQm_mem⟩ :=
    exists_primeOver_mem_of_dvd_norm (p := 3) hβ_add1_ne (by rw [hnorm_add1]; decide)
  set S := ((Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K)).toFinset
  have hQ₀_S : Q₀ ∈ S := Set.mem_toFinset.mpr hQ₀_over
  have hval_norm_β : padicValInt 3 (Algebra.norm ℤ β) = 4 := by
    rw [hnorm_β]
    have : (-81 : ℤ) = -((3 : ℤ) ^ 4) := by norm_num
    rw [this, padicValInt_neg_three_pow]
  have hsum_erase : ∑ Q ∈ S.erase Q₀, Q.inertiaDeg ℤ * primeVal Q β = 2 := by
    have hsum := padicValInt_norm_eq_sum (p := 3) hβ_ne
    rw [hval_norm_β] at hsum
    have hsumS : 4 = ∑ Q ∈ S, Q.inertiaDeg ℤ * primeVal Q β := by convert hsum
    have hsplit := Finset.add_sum_erase S (fun Q ↦ Q.inertiaDeg ℤ * primeVal Q β) hQ₀_S
    rw [hQ₀_f, hQ₀_vβ] at hsplit
    omega
  obtain ⟨Qs, hQs_erase, hQs_nz⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by omega :
      ∑ Q ∈ S.erase Q₀, Q.inertiaDeg ℤ * primeVal Q β ≠ 0)
  have hQs_ne0 : Qs ≠ Q₀ := (Finset.mem_erase.mp hQs_erase).1
  have hQs_S : Qs ∈ S := (Finset.mem_erase.mp hQs_erase).2
  have hQs_over : Qs ∈ (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K) := Set.mem_toFinset.mp hQs_S
  have hQs_mem : β ∈ Qs := by
    have : Qs.IsPrime := hQs_over.1
    have hv_pos : 0 < primeVal Qs β := Nat.pos_of_ne_zero (right_ne_zero_of_mul hQs_nz)
    exact (primeVal_pos_iff (prime_ne_bot_of_liesOver_three hQs_over) hβ_ne).mp hv_pos
  -- Show Q₀, Qp, Qm, Qs are pairwise distinct
  have h1_not_mem : ∀ Q ∈ (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K), (1 : 𝓞 K) ∉ Q :=
    fun Q hQ h1 ↦ hQ.1.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one)
  have h2_not_mem : ∀ Q ∈ (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K), (2 : 𝓞 K) ∉ Q := by
    intro Q hQ h2
    have h3 : (3 : 𝓞 K) ∈ Q := by
      have hmem : ((3 : ℕ) : ℤ) ∈ Q.under ℤ := by rw [← hQ.2.over]; exact Ideal.subset_span rfl
      simpa [Ideal.mem_comap] using hmem
    exact h1_not_mem Q hQ ((by norm_num : (3 : 𝓞 K) - 2 = 1) ▸ Q.sub_mem h3 h2)
  have hne_0p : Q₀ ≠ Qp := fun h ↦ h1_not_mem Q₀ hQ₀_over
    ((by ring : β - (β - 1) = 1) ▸ Q₀.sub_mem hQ₀_mem_β (h ▸ hQp_mem))
  have hne_0m : Q₀ ≠ Qm := fun h ↦ h1_not_mem Q₀ hQ₀_over
    ((by ring : (β + 1) - β = 1) ▸ Q₀.sub_mem (h ▸ hQm_mem) hQ₀_mem_β)
  have hne_pm : Qp ≠ Qm := fun h ↦ h2_not_mem Qp hQp_over
    ((by ring : (β + 1) - (β - 1) = 2) ▸ Qp.sub_mem (h ▸ hQm_mem) hQp_mem)
  have hne_ps : Qp ≠ Qs := fun h ↦ h1_not_mem Qs hQs_over
    ((by ring : β - (β - 1) = 1) ▸ Qs.sub_mem hQs_mem (h ▸ hQp_mem))
  have hne_ms : Qm ≠ Qs := fun h ↦ h1_not_mem Qs hQs_over
    ((by ring : (β + 1) - β = 1) ▸ Qs.sub_mem (h ▸ hQm_mem) hQs_mem)
  -- Force all four inertia degrees to equal 1
  have he_p : 2 ≤ Qp.ramificationIdx ℤ := hother_e Qp hQp_over hne_0p.symm
  have he_m : 2 ≤ Qm.ramificationIdx ℤ := hother_e Qm hQm_over hne_0m.symm
  have he_s : 2 ≤ Qs.ramificationIdx ℤ := hother_e Qs hQs_over hQs_ne0
  have hf_p : 1 ≤ Qp.inertiaDeg ℤ := have : Qp.IsPrime := hQp_over.1; Ideal.inertiaDeg_pos Qp ℤ
  have hf_m : 1 ≤ Qm.inertiaDeg ℤ := have : Qm.IsPrime := hQm_over.1; Ideal.inertiaDeg_pos Qm ℤ
  have hf_s : 1 ≤ Qs.inertiaDeg ℤ := have : Qs.IsPrime := hQs_over.1; Ideal.inertiaDeg_pos Qs ℤ
  let T : Finset (Ideal (𝓞 K)) := {Q₀, Qp, Qm, Qs}
  have hT_sub : T ⊆ S := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hQ₀_S
    · exact Set.mem_toFinset.mpr hQp_over
    · exact Set.mem_toFinset.mpr hQm_over
    · exact hQs_S
  have hT_le : ∑ Q ∈ T, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ ≤ 7 := by
    have hsum7 : ∑ Q ∈ S, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ = 7 := by
      convert sum_ramification_inertia_eq_seven 3 hmin
    exact (Finset.sum_le_sum_of_subset hT_sub).trans hsum7.le
  have hT_sum :
      ∑ Q ∈ T, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ =
        Q₀.ramificationIdx ℤ * Q₀.inertiaDeg ℤ +
        Qp.ramificationIdx ℤ * Qp.inertiaDeg ℤ +
        Qm.ramificationIdx ℤ * Qm.inertiaDeg ℤ +
        Qs.ramificationIdx ℤ * Qs.inertiaDeg ℤ := by
    have hnot0 : Q₀ ∉ ({Qp, Qm, Qs} : Finset _) := by simp [hne_0p, hne_0m, hQs_ne0.symm]
    have hnotp : Qp ∉ ({Qm, Qs} : Finset _) := by simp [hne_pm, hne_ps]
    have hnotm : Qm ∉ ({Qs} : Finset _) := by simp [hne_ms]
    simp only [T, Finset.sum_insert hnot0, Finset.sum_insert hnotp, Finset.sum_insert hnotm,
      Finset.sum_singleton]
    ring
  rw [hT_sum, hQ₀_e, hQ₀_f, one_mul] at hT_le
  have hf_p1 : Qp.inertiaDeg ℤ = 1 := by nlinarith
  have hf_m1 : Qm.inertiaDeg ℤ = 1 := by nlinarith
  have hf_s1 : Qs.inertiaDeg ℤ = 1 := by nlinarith
  -- Apply the inertia-degree counting criterion for common index divisors
  let p0 : (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K) := ⟨Q₀, hQ₀_over⟩
  let pp : (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K) := ⟨Qp, hQp_over⟩
  let pm : (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K) := ⟨Qm, hQm_over⟩
  let ps : (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K) := ⟨Qs, hQs_over⟩
  let U : Finset ((Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K)) := {p0, pp, pm, ps}
  have hU_sub : (U : Set _) ⊆ TauCeti.NumberField.primesOverOfInertiaDeg K 3 1 := by
    intro x hx
    simp only [U, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rw [TauCeti.NumberField.mem_primesOverOfInertiaDeg_iff]
    rcases hx with rfl | rfl | rfl | rfl
    · exact hQ₀_f
    · exact hf_p1
    · exact hf_m1
    · exact hf_s1
  have hU_card : U.card = 4 := by
    have h0 : p0 ∉ ({pp, pm, ps} : Finset _) := by
      simp [p0, pp, pm, ps, Subtype.ext_iff, hne_0p, hne_0m, hQs_ne0.symm]
    have hp : pp ∉ ({pm, ps} : Finset _) := by
      simp [pp, pm, ps, Subtype.ext_iff, hne_pm, hne_ps]
    have hm : pm ∉ ({ps} : Finset _) := by
      simp [pm, ps, Subtype.ext_iff, hne_ms]
    simp [U, Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem hp,
      Finset.card_insert_of_notMem hm]
  have hfour_le : 4 ≤ (TauCeti.NumberField.primesOverOfInertiaDeg K 3 1).ncard := by
    have hle := Set.ncard_le_ncard hU_sub (Set.toFinite _)
    rwa [Set.ncard_coe_finset, hU_card] at hle
  have hlt :
      (Polynomial.monicIrreduciblesOfDegree (ZMod 3) 1).ncard <
        (TauCeti.NumberField.primesOverOfInertiaDeg K 3 1).ncard := by
    rw [Polynomial.ncard_monicIrreduciblesOfDegree_one, Nat.card_zmod]
    omega
  exact TauCeti.NumberField.isCommonIndexDivisor_of_ncard_lt_ncard 3 hlt

/-- Disproof of the literal biconditional criterion for $3$ being a common index divisor of the
field defined by $x^7 + ax + b$, witnessed by the field $x^7 + 27x + 729$. -/
theorem disproof_theorem_1_2 :
    ¬ (∀ (a b : ℤ), Irreducible (trinomial a b) → SatisfiesAssumption1 a b →
      ∀ (K : Type) [Field K] [NumberField K]
        (θ : TauCeti.NumberField.IntegralPrimitiveElement K),
        minpoly ℤ θ.1 = trinomial a b →
        (TauCeti.NumberField.IsCommonIndexDivisor 3 K ↔ Thm1_2_Condition a b)) := by
  intro hall
  obtain ⟨K, _, _, θ, hmin⟩ :=
    exists_numberField_of_irreducible_trinomial irreducible_trinomial_27_729
  have hiff := hall 27 729 irreducible_trinomial_27_729 satisfiesAssumption1_27_729 K θ hmin
  have hcond : Thm1_2_Condition 27 729 :=
    hiff.mp (isCommonIndexDivisor_three_of_trinomial_27_729 θ hmin)
  rw [thm1_2_Condition_iff] at hcond
  have hmod2 : ¬ ((27 : ℤ) ≡ 2 [ZMOD 9]) := by decide
  have hmod5 : ¬ ((27 : ℤ) ≡ 5 [ZMOD 9]) := by decide
  have hv28 : padicValInt 3 (27 + 1) = 0 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact padicValInt.eq_zero_of_not_dvd (by decide)
  rcases hcond with
    ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact hmod2 h
  · exact hmod2 h
  · exact hmod2 h
  · exact hmod2 h
  · exact hmod2 h
  · exact hmod2 h
  · exact hmod5 h
  · omega
  · omega

end PrimeThreeWitness

end Papers.arxiv_2301_00365
