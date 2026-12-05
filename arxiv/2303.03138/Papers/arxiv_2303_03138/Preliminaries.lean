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
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.Ideal.Over
public import TauCeti.NumberTheory.NumberField.Index.DedekindCriterion
public import PaperLib.Algebra.Polynomial.ResultantDivision
public import PaperLib.NumberTheory.NumberField.TameDiscriminant

/-!
# Preliminary Number-Theoretic and Polynomial Results

This file formalizes Lemma 2.3 (coprimality modulo `2` for the auxiliary quadratic polynomial),
Theorem 2.4 (Dedekind's criterion), Lemma 2.5 (the Frobenius binomial decomposition for
trinomials), and Theorem 2.6 (the tame prime-power valuation of a number-field discriminant)
from Section 2 of Jakhar, Kaur, and Kumar (`arXiv:2303.03138`).

## Main definitions

* `Papers.«arxiv-2303.03138».modTwoAuxPoly`: the auxiliary quadratic integer polynomial
  `((a + a^2) / 2) X^2 + (a * c + b / 2) X + ((c + c^2) / 2)`.
* `Papers.«arxiv-2303.03138».integralPowerBasis`: the `ℤ`-power basis `{1, θ, ..., θ^{n-1}}` of
  `𝓞 K` when `ℤ[θ] = ⊤`.

## Main results

* `Papers.«arxiv-2303.03138».isCoprime_mod_two_aux`: `modTwoAuxPoly a b c` is coprime to
  `X^{n/2} + a X + c` modulo `2` if and only if `a ≡ 1 (mod 4)` or `c ≡ 1 (mod 4)`.
* `Papers.«arxiv-2303.03138».not_dvd_index_dedekind_iff`: Dedekind's criterion for
  `p ∤ [𝓞 K : ℤ[θ]]`.
* `Papers.«arxiv-2303.03138».trinomial_comp_X_pow_prime_pow`: Frobenius binomial expansion of
  `h(X^{p^k})` for `h(X) = X^m + a X^s + b`.
* `Papers.«arxiv-2303.03138».padicValNat_discr_eq_sum_tame`: exact `p`-adic valuation of `|d_K|`
  when `p` is tamely ramified in `K`.

## Source correspondence

* Lemma 2.3 (`\label{lemmanew}`): `isCoprime_mod_two_aux`.
* Theorem 2.4 (`\label{dd}`): `not_dvd_index_dedekind_iff`.
* Lemma 2.5 (`\label{lala}`): `trinomial_comp_X_pow_prime_pow`.
* Theorem 2.6 (`\label{nana}`): `padicValNat_discr_eq_sum_tame`.
-/

public section

open scoped NumberField
open Polynomial TauCeti.NumberField

namespace Papers.arxiv_2303_03138

/-! ### Lemma 2.3: Binary coprimality modulo `2` -/

/-- The auxiliary quadratic integer polynomial
`((a + a^2) / 2) X^2 + (a * c + b / 2) X + ((c + c^2) / 2)` appearing in the `p = 2` case. -/
@[expose] noncomputable def modTwoAuxPoly (a b c : ℤ) : ℤ[X] :=
  C ((a + a ^ 2) / 2) * X ^ 2 + C (a * c + b / 2) * X + C ((c + c ^ 2) / 2)

/-- Unfolding lemma for `modTwoAuxPoly`. -/
theorem modTwoAuxPoly_def (a b c : ℤ) :
    modTwoAuxPoly a b c =
      C ((a + a ^ 2) / 2) * X ^ 2 + C (a * c + b / 2) * X + C ((c + c ^ 2) / 2) :=
  rfl

/-- **Lemma 2.3**: if `2 ∤ a * c`, `2 ∣ b`, `4 ∤ b`, and `n > 2` is even, then
`modTwoAuxPoly a b c` is coprime to `X^{n/2} + a X + c` modulo `2` if and only if
`a ≡ 1 (mod 4)` or `c ≡ 1 (mod 4)`. -/
theorem isCoprime_mod_two_aux {a b c : ℤ} {n : ℕ}
    (hac : ¬ (2 : ℤ) ∣ a * c) (hb2 : (2 : ℤ) ∣ b) (hb4 : ¬ (4 : ℤ) ∣ b)
    (heven : Even n) (hn2 : 2 < n) :
    IsCoprime ((modTwoAuxPoly a b c).map (Int.castRingHom (ZMod 2)))
      ((X ^ (n / 2) + C a * X + C c).map (Int.castRingHom (ZMod 2))) ↔
      a % 4 = 1 ∨ c % 4 = 1 := by
  rcases heven with ⟨k, rfl⟩
  have hk_gt : 1 < k := by omega
  have hdiv2 : (k + k) / 2 = k := by omega
  rw [hdiv2]
  have ha_odd : a % 2 = 1 := by
    have : ¬ (2 : ℤ) ∣ a := fun h => hac (dvd_mul_of_dvd_left h c)
    omega
  have hc_odd : c % 2 = 1 := by
    have : ¬ (2 : ℤ) ∣ c := fun h => hac (dvd_mul_of_dvd_right h a)
    omega
  set A : ℤ := a / 2
  set B : ℤ := b / 2
  set C₀ : ℤ := c / 2
  have ha_eq : a = 2 * A + 1 := by omega
  have hb_eq : b = 2 * B := by omega
  have hc_eq : c = 2 * C₀ + 1 := by omega
  have hB_odd : B % 2 = 1 := by omega
  have hF_map : (modTwoAuxPoly a b c).map (Int.castRingHom (ZMod 2)) =
      C (((A + 1 : ℤ) : ZMod 2)) * X ^ 2 + C (((C₀ + 1 : ℤ) : ZMod 2)) := by
    have hc2 : (a + a ^ 2) / 2 = 2 * A ^ 2 + 3 * A + 1 := by
      have : a + a ^ 2 = 2 * (2 * A ^ 2 + 3 * A + 1) := by
        rw [ha_eq]
        ring
      omega
    have hc1 : a * c + b / 2 = 4 * A * C₀ + 2 * A + 2 * C₀ + 1 + B := by
      rw [ha_eq, hb_eq, hc_eq]
      have : (2 * B) / 2 = B := by omega
      rw [this]
      ring
    have hc0 : (c + c ^ 2) / 2 = 2 * C₀ ^ 2 + 3 * C₀ + 1 := by
      have : c + c ^ 2 = 2 * (2 * C₀ ^ 2 + 3 * C₀ + 1) := by
        rw [hc_eq]
        ring
      omega
    have hmod2 : ((2 * A ^ 2 + 3 * A + 1 : ℤ) : ZMod 2) = ((A + 1 : ℤ) : ZMod 2) := by
      rw [ZMod.intCast_eq_intCast_iff']
      omega
    have hmod1 : ((4 * A * C₀ + 2 * A + 2 * C₀ + 1 + B : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      omega
    have hmod0 : ((2 * C₀ ^ 2 + 3 * C₀ + 1 : ℤ) : ZMod 2) = ((C₀ + 1 : ℤ) : ZMod 2) := by
      rw [ZMod.intCast_eq_intCast_iff']
      omega
    simp only [modTwoAuxPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, hc2, hc1, hc0, hmod2, hmod1, hmod0,
      C_0, zero_mul, add_zero]
  have hh_map : (X ^ k + C a * X + C c).map (Int.castRingHom (ZMod 2)) =
      X ^ k + X + 1 := by
    have ha_mod : (a : ZMod 2) = 1 := by
      rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff']
      omega
    have hc_mod : (c : ZMod 2) = 1 := by
      rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff']
      omega
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Int.coe_castRingHom, ha_mod, hc_mod, C_1, one_mul]
  rw [hF_map, hh_map]
  set α : ℤ := A % 2
  set γ : ℤ := C₀ % 2
  have hα_cases : α = 0 ∨ α = 1 := by omega
  have hγ_cases : γ = 0 ∨ γ = 1 := by omega
  have hA_mod : ((A + 1 : ℤ) : ZMod 2) = ((α + 1 : ℤ) : ZMod 2) := by
    rw [ZMod.intCast_eq_intCast_iff']
    omega
  have hC_mod : ((C₀ + 1 : ℤ) : ZMod 2) = ((γ + 1 : ℤ) : ZMod 2) := by
    rw [ZMod.intCast_eq_intCast_iff']
    omega
  rw [hA_mod, hC_mod]
  have htwo0 : ((2 : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd 2 2).mpr dvd_rfl
  have h11 : ((1 + 1 : ℤ) : ZMod 2) = 0 := htwo0
  have hcop_eval_one : ∀ u : ZMod 2,
      (X ^ k + X + 1 : (ZMod 2)[X]).eval u = 1 →
      IsCoprime (X - C u) (X ^ k + X + 1 : (ZMod 2)[X]) := by
    intro u hu
    have hroot : ((X ^ k + X + 1 : (ZMod 2)[X]) - 1).IsRoot u := by
      rw [IsRoot, eval_sub, eval_one, hu, sub_self]
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
    refine ⟨-q, 1, ?_⟩
    calc (-q) * (X - C u) + 1 * (X ^ k + X + 1)
        = (X ^ k + X + 1) - (X - C u) * q := by ring
      _ = 1 := by rw [← hq]; ring
  rcases hα_cases with hα | hα <;> rcases hγ_cases with hγ | hγ
  · -- Case 1: `α = 0`, `γ = 0`, so `a % 4 = 1` and `c % 4 = 1`.
    have hF : C (((α + 1 : ℤ) : ZMod 2)) * X ^ 2 + C (((γ + 1 : ℤ) : ZMod 2)) =
        (X - C (1 : ZMod 2)) ^ 2 := by
      rw [hα, hγ]
      simp only [zero_add, Int.cast_one, C_1, one_mul]
      have h2z : (2 : (ZMod 2)[X]) = 0 := by
        rw [← C_ofNat, show (2 : ZMod 2) = 0 by decide, C_0]
      calc X ^ 2 + 1 = X ^ 2 - (2 : (ZMod 2)[X]) * X + 1 := by rw [h2z, zero_mul, sub_zero]
        _ = (X - 1) ^ 2 := by ring
    rw [hF]
    refine iff_of_true ?_ (Or.inl (by omega))
    refine IsCoprime.pow_left (hcop_eval_one 1 ?_)
    simp only [eval_add, eval_pow, eval_X, eval_one, one_pow]
    decide
  · -- Case 2: `α = 0`, `γ = 1`, so `a % 4 = 1` and `c % 4 = 3`.
    have hF : C (((α + 1 : ℤ) : ZMod 2)) * X ^ 2 + C (((γ + 1 : ℤ) : ZMod 2)) =
        (X - C (0 : ZMod 2)) ^ 2 := by
      rw [hα, hγ, zero_add, Int.cast_one, C_1, one_mul, h11, C_0, add_zero, sub_zero]
    rw [hF]
    refine iff_of_true ?_ (Or.inl (by omega))
    refine IsCoprime.pow_left (hcop_eval_one 0 ?_)
    simp [zero_pow (by omega : k ≠ 0)]
  · -- Case 3: `α = 1`, `γ = 0`, so `a % 4 = 3` and `c % 4 = 1`.
    have hF : C (((α + 1 : ℤ) : ZMod 2)) * X ^ 2 + C (((γ + 1 : ℤ) : ZMod 2)) = 1 := by
      rw [hα, hγ, zero_add, Int.cast_one, C_1, h11, C_0, zero_mul, zero_add]
    rw [hF]
    exact iff_of_true isCoprime_one_left (Or.inr (by omega))
  · -- Case 4: `α = 1`, `γ = 1`, so `a % 4 = 3` and `c % 4 = 3`.
    have hF : C (((α + 1 : ℤ) : ZMod 2)) * X ^ 2 + C (((γ + 1 : ℤ) : ZMod 2)) = 0 := by
      rw [hα, hγ, h11, C_0, zero_mul, add_zero]
    rw [hF, isCoprime_zero_left]
    refine iff_of_false ?_ (by omega)
    intro hunit
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    have hdeg_pos : (X ^ k + X + 1 : (ZMod 2)[X]).natDegree = k := by
      have hlt : (X + 1 : (ZMod 2)[X]).natDegree < (X ^ k : (ZMod 2)[X]).natDegree := by
        rw [natDegree_X_pow]
        have h1 : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 :=
          (natDegree_add_le _ _).trans
            (max_le natDegree_X_le ((natDegree_one).le.trans (by decide)))
        omega
      simpa [add_assoc] using natDegree_add_eq_left_of_natDegree_lt hlt
    omega

/-! ### Theorem 2.4: Dedekind's criterion -/

/-- **Theorem 2.4 (Dedekind's criterion)**: for an integral primitive element `θ` of `K` and a
factorization `minpoly ℤ θ mod p = ∏ i, φ i ^ e i` into distinct monic irreducibles over `ZMod p`
with lifts `Φ i : ℤ[X]` and `p * H = minpoly ℤ θ - ∏ i, Φ i ^ e i`, `p ∤ [𝓞 K : ℤ[θ]]` if and
only if for every `i`, `e i = 1` or `φ i ∤ (H mod p)`. -/
theorem not_dvd_index_dedekind_iff {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {φ : ι → (ZMod p)[X]} {e : ι → ℕ} {Φ : ι → ℤ[X]} {H : ℤ[X]}
    (hφ : ∀ i, Irreducible (φ i)) (hφm : ∀ i, (φ i).Monic) (hinj : Function.Injective φ)
    (he : ∀ i, 0 < e i) (hΦ : ∀ i, (Φ i).map (Int.castRingHom (ZMod p)) = φ i)
    (hH : C (p : ℤ) * H = minpoly ℤ θ.1 - ∏ i, Φ i ^ e i) :
    ¬ p ∣ θ.index ↔ ∀ i, e i = 1 ∨ ¬ φ i ∣ H.map (Int.castRingHom (ZMod p)) :=
  θ.not_dvd_index_iff hφ hφm hinj he hΦ hH

/-! ### Integral power basis -/

/-- The `ℤ`-power basis `{1, θ, ..., θ^{n - 1}}` of `𝓞 K` when `ℤ[θ] = ⊤`. -/
noncomputable abbrev integralPowerBasis {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (h : Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) = ⊤) : PowerBasis ℤ (𝓞 K) :=
  PowerBasis.ofAdjoinEqTop' θ.isIntegral h

/-- The generator of `integralPowerBasis θ h` is `θ`. -/
theorem integralPowerBasis_gen {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (h : Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) = ⊤) :
    (integralPowerBasis θ h).gen = θ :=
  PowerBasis.ofAdjoinEqTop'_gen θ.isIntegral h

/-- The dimension of `integralPowerBasis θ h` equals `(minpoly ℤ θ).natDegree`. -/
theorem integralPowerBasis_dim {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (h : Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) = ⊤) :
    (integralPowerBasis θ h).dim = (minpoly ℤ θ).natDegree :=
  PowerBasis.ofAdjoinEqTop'_dim θ.isIntegral h

/-! ### Lemma 2.5: Frobenius binomial expansion for trinomials -/

/-- **Lemma 2.5**: for `h(x) = x^m + a x^s + b ∈ ℤ[x]`, a prime `p`, and `k ∈ ℕ`, there exists
`T(x) ∈ ℤ[x]` such that
`h(x^{p^k}) = h(x)^{p^k} + p h(x) T(x) + (a x^{s p^k} + b) + (-a x^s - b)^{p^k}`. -/
theorem trinomial_comp_X_pow_prime_pow (a b : ℤ) (m s : ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ T : ℤ[X],
      (X ^ (m * p ^ k) + C a * X ^ (s * p ^ k) + C b) =
        (X ^ m + C a * X ^ s + C b) ^ (p ^ k) +
          C (p : ℤ) * (X ^ m + C a * X ^ s + C b) * T +
          (C a * X ^ (s * p ^ k) + C b) + (-C a * X ^ s - C b) ^ (p ^ k) :=
  Polynomial.trinomial_comp_X_pow_prime_pow a b m s p k

/-! ### Theorem 2.6: Tame prime-power valuation of the discriminant -/

/-- **Theorem 2.6**: if `p` is a prime such that `p ∤ e(P / p)` for every prime ideal `P` of
`𝓞 K` lying over `p`, then `padicValNat p |d_K| = ∑_{P ∣ p} f(P / p) * (e(P / p) - 1)`. -/
theorem padicValNat_discr_eq_sum_tame (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (htame : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), ¬ p ∣ P.ramificationIdx ℤ) :
    padicValNat p (NumberField.discr K).natAbs =
      ∑ P ∈ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset,
        P.inertiaDeg ℤ * (P.ramificationIdx ℤ - 1) :=
  NumberField.padicValNat_discr_eq_sum_tame K p htame

end Papers.arxiv_2303_03138
