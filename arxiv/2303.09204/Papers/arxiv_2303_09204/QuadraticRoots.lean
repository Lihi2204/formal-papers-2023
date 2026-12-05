module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Kenison, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "The Membership Problem for Hypergeometric Sequences with
   Quadratic Parameters", arXiv:2303.09204, https://arxiv.org/abs/2303.09204. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09204.Defs
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Rings of Integers, Root Coordinates, and Linear Order `≺`

This module formalizes Theorem 12 (`thm:quadratic`, `main.tex:755-763`) and the root-coordinate
infrastructure of Section 5 and Appendix B of Kenison–Nosan–Shirmohammadi–Worrell
(`arXiv:2303.09204`):

- **Theorem 12 (`thm_quadratic`)**: characterization of the ring of integers of `ℚ(√β)` for
  square-free `β ∈ ℤ` as `ℤ[θ]` with `θ = √β` (`β ≢ 1 (mod 4)`) or `θ = (√β - 1) / 2`
  (`β ≡ 1 (mod 4)`), together with the isomorphism of any degree-2 subfield of
  `AlgebraicClosure ℚ` with `QuadraticAlgebra ℚ β 0`.
- Extraction of integral root coordinates in `ℤ[θ]` for monic polynomials `f ∈ ℤ[X]` splitting
  over a quadratic field, Galois conjugation invariance (`roots_star_invariant`), the norm-trace
  quadratic factorization (`sq_eq_prod_quadMinPoly`), and the linear order `≺` (`quadOrderLt`).

## Main definitions and results

* `quadRingParam`, `quadTheta`, `thm_quadratic`: Theorem 12 (`thm:quadratic`).
* `exists_quadraticAlgebra_equiv_of_finrank_two`: every quadratic subfield is isomorphic to `ℚ(√β)`.
* `extract_quad_roots`, `quadMinPoly`, `roots_star_invariant`, `sq_eq_prod_quadMinPoly`.
* `quadOrderLt`, `quadOrderLe`, `IsClassBalanced`: linear order `≺` and class balance.
-/

public section

namespace Papers.arxiv_2303_09204

open Polynomial NumberField QuadraticAlgebra

/-! ### Theorem 12: Ring of Integers of `ℚ(√β)` (`thm:quadratic`) -/

/-- Parameters `(d_q, b_q)` of the integral quadratic algebra `QuadraticAlgebra ℤ d_q b_q`
representing `ℤ[θ]`, where `θ² = d_q + b_q θ`:
- for `β ≡ 1 (mod 4)`, `θ = (√β - 1) / 2` satisfies `θ² + θ + (1 - β) / 4 = 0`, so
  `(d_q, b_q) = ((β - 1) / 4, -1)`;
- for `β ≢ 1 (mod 4)`, `θ = √β` satisfies `θ² - β = 0`, so `(d_q, b_q) = (β, 0)`. -/
def quadRingParam (β : ℤ) : ℤ × ℤ :=
  if β % 4 = 1 then ((β - 1) / 4, -1) else (β, 0)

theorem quadRingParam_of_mod_four_eq_one {β : ℤ} (h4 : β % 4 = 1) :
    quadRingParam β = ((β - 1) / 4, -1) := by
  simp [quadRingParam, h4]

theorem quadRingParam_of_mod_four_ne_one {β : ℤ} (h4 : β % 4 ≠ 1) :
    quadRingParam β = (β, 0) := by
  simp [quadRingParam, h4]

/-- The paper's generator `θ = (√β - 1) / 2 = halfGen - 1` of `𝓞 ℚ(√β)` when `β ≡ 1 (mod 4)`. -/
noncomputable def quadTheta (β : ℤ) [Fact (¬ IsSquare β)] (h4 : β % 4 = 1) :
    𝓞 (QuadraticAlgebra ℚ (β : ℚ) 0) :=
  halfGen (QuadraticAlgebra.minpoly_integralSqrt_omega (d := β)) h4 - 1

theorem coe_quadTheta (β : ℤ) [Fact (¬ IsSquare β)] (h4 : β % 4 = 1) :
    ((quadTheta β h4 : 𝓞 (QuadraticAlgebra ℚ (β : ℚ) 0)) : QuadraticAlgebra ℚ (β : ℚ) 0) =
      (ω - 1) / 2 := by
  have h1 : ((halfGen (QuadraticAlgebra.minpoly_integralSqrt_omega (d := β)) h4 :
      𝓞 (QuadraticAlgebra ℚ (β : ℚ) 0)) : QuadraticAlgebra ℚ (β : ℚ) 0) =
      (1 + ω) / 2 := by
    rw [coe_halfGen, RingOfIntegers.coe_eq_algebraMap, algebraMap_integralSqrt]
  have hsub : ((quadTheta β h4 : 𝓞 (QuadraticAlgebra ℚ (β : ℚ) 0)) :
      QuadraticAlgebra ℚ (β : ℚ) 0) =
      ((halfGen (QuadraticAlgebra.minpoly_integralSqrt_omega (d := β)) h4 :
        𝓞 (QuadraticAlgebra ℚ (β : ℚ) 0)) : QuadraticAlgebra ℚ (β : ℚ) 0) - 1 := rfl
  rw [hsub, h1]
  ring

theorem minpoly_quadTheta (β : ℤ) [Fact (¬ IsSquare β)] (h4 : β % 4 = 1) :
    minpoly ℤ (quadTheta β h4) = X ^ 2 + X + C ((1 - β) / 4) := by
  set θ := quadTheta β h4
  have hθ_mk : ((θ : 𝓞 (QuadraticAlgebra ℚ (β : ℚ) 0)) : QuadraticAlgebra ℚ (β : ℚ) 0) =
      ⟨-1 / 2, 1 / 2⟩ := by
    rw [coe_quadTheta]
    symm
    rw [eq_div_iff (by norm_num)]
    ext <;> simp
  have hmon : (X ^ 2 + X + C ((1 - β) / 4) : ℤ[X]).Monic := by
    have hdeg1 : (X + C ((1 - β) / 4) : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
      have h1 : (X : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
        rw [degree_X, degree_X_pow]; decide
      have h2 : (C ((1 - β) / 4) : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree :=
        lt_of_le_of_lt degree_C_le (by rw [degree_X_pow]; decide)
      exact lt_of_le_of_lt (degree_add_le _ _) (max_lt h1 h2)
    rw [add_assoc]
    exact (monic_X_pow 2).add_of_left hdeg1
  have hae : aeval θ (X ^ 2 + X + C ((1 - β) / 4) : ℤ[X]) = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 (QuadraticAlgebra ℚ (β : ℚ) 0))
      (QuadraticAlgebra ℚ (β : ℚ) 0)
    simp only [map_zero, map_add, map_pow, aeval_X, aeval_C, hθ_mk,
      ← IsScalarTower.algebraMap_apply ℤ (𝓞 (QuadraticAlgebra ℚ (β : ℚ) 0))]
    have h4div : (4 : ℚ) * (((1 - β) / 4 : ℤ) : ℚ) = (1 - β : ℚ) := by
      have hZ : 4 * ((1 - β) / 4) = 1 - β := by omega
      exact_mod_cast hZ
    ext
    · simp only [re_add, sq, re_mul, re_zero, eq_intCast, re_intCast]
      linarith
    · simp only [im_add, sq, im_mul, im_zero, eq_intCast, im_intCast]
      ring
  have hdvd : minpoly ℤ θ ∣ X ^ 2 + X + C ((1 - β) / 4) :=
    minpoly.isIntegrallyClosed_dvd
      (IsIntegralClosure.isIntegral ℤ (QuadraticAlgebra ℚ (β : ℚ) 0) θ) hae
  have hdeg2 : (X ^ 2 + X + C ((1 - β) / 4) : ℤ[X]).natDegree = 2 := by
    have hdeg1 : (X + C ((1 - β) / 4) : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
      have h1 : (X : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
        rw [degree_X, degree_X_pow]; decide
      have h2 : (C ((1 - β) / 4) : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree :=
        lt_of_le_of_lt degree_C_le (by rw [degree_X_pow]; decide)
      exact lt_of_le_of_lt (degree_add_le _ _) (max_lt h1 h2)
    rw [add_assoc, natDegree_add_eq_left_of_degree_lt hdeg1, natDegree_X_pow]
  have hdeg_min : 2 ≤ (minpoly ℤ θ).natDegree := by
    have hhint : IsIntegral ℤ θ := IsIntegralClosure.isIntegral ℤ (QuadraticAlgebra ℚ (β : ℚ) 0) θ
    have hpos : 0 < (minpoly ℤ θ).natDegree := minpoly.natDegree_pos hhint
    by_contra hlt
    have h1 : (minpoly ℤ θ).natDegree = 1 := by omega
    have hmon_m : (minpoly ℤ θ).Monic := minpoly.monic hhint
    have hform : minpoly ℤ θ = X + C ((minpoly ℤ θ).coeff 0) := by
      ext n
      match n with
      | 0 => simp
      | 1 =>
        rw [coeff_add, coeff_X_one, coeff_C_succ, add_zero, ← h1]
        exact hmon_m.coeff_natDegree
      | n + 2 =>
        rw [coeff_add, coeff_X, coeff_C, ite_eq_right (fun _ ↦ by omega),
          ite_eq_right (fun _ ↦ by omega), add_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
    have h0 := minpoly.aeval ℤ θ
    rw [hform, map_add, aeval_X, aeval_C] at h0
    have hcoe := congrArg (algebraMap (𝓞 (QuadraticAlgebra ℚ (β : ℚ) 0))
      (QuadraticAlgebra ℚ (β : ℚ) 0)) h0
    simp only [map_zero, map_add, hθ_mk,
      ← IsScalarTower.algebraMap_apply ℤ (𝓞 (QuadraticAlgebra ℚ (β : ℚ) 0))] at hcoe
    have him := congrArg QuadraticAlgebra.im hcoe
    simp only [im_add, im_zero, eq_intCast, im_intCast, add_zero] at him
    norm_num at him
  exact (eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (IsIntegralClosure.isIntegral ℤ (QuadraticAlgebra ℚ (β : ℚ) 0) θ))
    hmon hdvd (by omega)).symm

/-- **Theorem 12 (`thm:quadratic`, `main.tex:755-763`)**: for a square-free non-square integer `β`,
the ring of algebraic integers in `ℚ(√β)` equals `ℤ[θ]`, where `θ = √β` if `β ≢ 1 (mod 4)` and
`θ = (√β - 1) / 2` if `β ≡ 1 (mod 4)`, with minimal polynomial `X² - β` or `X² + X + (1 - β)/4`. -/
theorem thm_quadratic {β : ℤ} [Fact (¬ IsSquare β)] (hsf : Squarefree β) :
    (∀ (_h4 : β % 4 ≠ 1),
      let θ := NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := β))
      Algebra.adjoin ℤ {θ} = ⊤ ∧
        (θ : QuadraticAlgebra ℚ (β : ℚ) 0) = ω ∧
        minpoly ℤ θ = X ^ 2 - C β) ∧
    (∀ (h4 : β % 4 = 1),
      let θ := quadTheta β h4
      Algebra.adjoin ℤ {θ} = ⊤ ∧
        (θ : QuadraticAlgebra ℚ (β : ℚ) 0) = (ω - 1) / 2 ∧
        minpoly ℤ θ = X ^ 2 + X + C ((1 - β) / 4)) := by
  constructor
  · intro h4
    refine ⟨?_, ?_, QuadraticAlgebra.minpoly_integralSqrt_omega⟩
    · exact adjoin_gen_eq_top_of_mod_four_ne_one QuadraticAlgebra.minpoly_integralSqrt_omega
        QuadraticAlgebra.adjoin_integralSqrt_omega hsf h4
    · rw [RingOfIntegers.coe_eq_algebraMap, algebraMap_integralSqrt]
  · intro h4
    refine ⟨?_, coe_quadTheta β h4, minpoly_quadTheta β h4⟩
    have htop := adjoin_halfGen_eq_top_of_mod_four_eq_one
      QuadraticAlgebra.minpoly_integralSqrt_omega QuadraticAlgebra.adjoin_integralSqrt_omega hsf h4
    rw [eq_top_iff, ← htop, Algebra.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have hmem : quadTheta β h4 + 1 ∈ Algebra.adjoin ℤ {quadTheta β h4} :=
      add_mem (Algebra.self_mem_adjoin_singleton ℤ _) (one_mem _)
    simpa [quadTheta] using hmem

/-! ### Canonical embedding `ℤ[θ] ↪ ℚ(√β)` and `𝓞 ℚ(√β) ≃ₐ[ℤ] QuadraticAlgebra ℤ d_q b_q` -/

/-- The canonical ring embedding `QuadraticAlgebra ℤ d_q b_q →+* QuadraticAlgebra ℚ β 0` sending
`ω` to `(√β - 1)/2` when `β ≡ 1 (mod 4)` and to `√β` when `β ≢ 1 (mod 4)`. -/
noncomputable def quadIntToRat (β : ℤ) :
    QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2 →+*
      QuadraticAlgebra ℚ (β : ℚ) 0 :=
  if h4 : β % 4 = 1 then
    (QuadraticAlgebra.lift ⟨⟨-1 / 2, 1 / 2⟩, by
      have hdiv : (4 : ℚ) * (((β - 1) / 4 : ℤ) : ℚ) = (β : ℚ) - 1 := by
        have hZ : 4 * ((β - 1) / 4) = β - 1 := by omega
        exact_mod_cast hZ
      simp only [quadRingParam, h4, ↓reduceIte, zsmul_eq_mul, Int.cast_neg, Int.cast_one]
      ext <;> simp <;> linarith⟩).toRingHom
  else
    (QuadraticAlgebra.lift ⟨ω, by
      simp only [quadRingParam, h4, ↓reduceIte, zsmul_eq_mul, Int.cast_zero, zero_mul, add_zero]
      ext <;> simp⟩).toRingHom

theorem quadIntToRat_apply_of_mod_four_eq_one {β : ℤ} (h4 : β % 4 = 1)
    (z : QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2) :
    quadIntToRat β z = ⟨(z.re : ℚ) - (z.im : ℚ) / 2, (z.im : ℚ) / 2⟩ := by
  simp only [quadIntToRat, h4, ↓reduceDIte, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    QuadraticAlgebra.lift_apply_apply, zsmul_eq_mul]
  ext <;> simp <;> ring

theorem quadIntToRat_apply_of_mod_four_ne_one {β : ℤ} (h4 : β % 4 ≠ 1)
    (z : QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2) :
    quadIntToRat β z = ⟨(z.re : ℚ), (z.im : ℚ)⟩ := by
  simp only [quadIntToRat, h4, ↓reduceDIte, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    QuadraticAlgebra.lift_apply_apply, zsmul_eq_mul]
  ext <;> simp

theorem quadIntToRat_injective (β : ℤ) : Function.Injective (quadIntToRat β) := by
  intro z w h
  by_cases h4 : β % 4 = 1
  · rw [quadIntToRat_apply_of_mod_four_eq_one h4, quadIntToRat_apply_of_mod_four_eq_one h4] at h
    have hre := congrArg QuadraticAlgebra.re h
    have him := congrArg QuadraticAlgebra.im h
    dsimp only at hre him
    have him' : (z.im : ℚ) = (w.im : ℚ) := by linarith
    have hre' : (z.re : ℚ) = (w.re : ℚ) := by linarith
    exact QuadraticAlgebra.ext (by exact_mod_cast hre') (by exact_mod_cast him')
  · rw [quadIntToRat_apply_of_mod_four_ne_one h4, quadIntToRat_apply_of_mod_four_ne_one h4] at h
    have hre := congrArg QuadraticAlgebra.re h
    have him := congrArg QuadraticAlgebra.im h
    dsimp only at hre him
    exact QuadraticAlgebra.ext (by exact_mod_cast hre) (by exact_mod_cast him)

theorem quadIntToRat_star (β : ℤ)
    (z : QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2) :
    quadIntToRat β (star z) = star (quadIntToRat β z) := by
  by_cases h4 : β % 4 = 1
  · rw [quadIntToRat_apply_of_mod_four_eq_one h4, quadIntToRat_apply_of_mod_four_eq_one h4]
    have hb : (quadRingParam β).2 = -1 := by simp [quadRingParam, h4]
    ext <;> simp [hb] <;> ring
  · rw [quadIntToRat_apply_of_mod_four_ne_one h4, quadIntToRat_apply_of_mod_four_ne_one h4]
    have hb : (quadRingParam β).2 = 0 := by simp [quadRingParam, h4]
    ext <;> simp [hb]

/-- Every quadratic subfield `K` of `AlgebraicClosure ℚ` is isomorphic over `ℚ` to
`QuadraticAlgebra ℚ β 0` for a square-free non-square integer `β`. -/
theorem exists_quadraticAlgebra_equiv_of_finrank_two
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (hK : Module.finrank ℚ K = 2) :
    ∃ (β : ℤ) (_ : Squarefree β) (_ : ¬ IsSquare β),
      Nonempty (K ≃ₐ[ℚ] QuadraticAlgebra ℚ (β : ℚ) 0) := by
  have : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega)
  have : NumberField K := NumberField.of_module_finite ℚ K
  obtain ⟨θ, β, hmin, hgen, hsf⟩ := NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  have hnsq : ¬ IsSquare β := by
    rintro ⟨r, hr⟩
    exact NumberField.not_isSquare_radicand hmin ⟨(r : ℚ), by exact_mod_cast hr⟩
  have : Fact (¬ IsSquare β) := ⟨hnsq⟩
  have hsq : (θ : K) * (θ : K) = (β : ℚ) • (1 : K) + (0 : ℚ) • (θ : K) := by
    rw [← sq, NumberField.coe_gen_sq_ratCast hmin, zero_smul, add_zero,
      Algebra.algebraMap_eq_smul_one]
  let φ : QuadraticAlgebra ℚ (β : ℚ) 0 →ₐ[ℚ] K := QuadraticAlgebra.lift ⟨(θ : K), hsq⟩
  have hbij : Function.Bijective φ := by
    refine ⟨φ.injective, ?_⟩
    exact (QuadraticAlgebra.lift_surjective_iff hsq).mpr hgen
  exact ⟨β, hsf, hnsq, ⟨(AlgEquiv.ofBijective φ hbij).symm⟩⟩

/-- For square-free non-square `β`, every algebraic integer of `ℚ(√β)` lies in the image of
`quadIntToRat β`. -/
theorem exists_quadIntToRat_eq_of_isIntegral {β : ℤ} [Fact (¬ IsSquare β)] (hsf : Squarefree β)
    {r : QuadraticAlgebra ℚ (β : ℚ) 0} (hr : IsIntegral ℤ r) :
    ∃ z : QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2,
      quadIntToRat β z = r := by
  by_cases h4 : β % 4 = 1
  · obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := (QuadraticAlgebra.isIntegral_iff_of_mod_four_eq_one hsf h4 r).mp hr
    refine ⟨⟨m + n, n⟩, ?_⟩
    rw [quadIntToRat_apply_of_mod_four_eq_one h4]
    ext
    · simp only [Int.cast_add]; linarith
    · simp only; linarith
  · obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := (QuadraticAlgebra.isIntegral_iff_of_mod_four_ne_one hsf h4 r).mp hr
    refine ⟨⟨m, n⟩, ?_⟩
    rw [quadIntToRat_apply_of_mod_four_ne_one h4]
    ext
    · simp only; exact hm.symm
    · simp only; exact hn.symm

/-! ### Integral Root Coordinates, Conjugation, and Linear Order `≺` -/

/-- Convert a pair `(a, b) : ℤ × ℤ` representing `a θ + b` into an element of
`QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2`. -/
def quadToAlg (β : ℤ) (ab : ℤ × ℤ) :
    QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2 :=
  ⟨ab.2, ab.1⟩

/-- Real coordinate of `quadToAlg β ab` is `ab.2`. -/
theorem quadToAlg_re (β : ℤ) (ab : ℤ × ℤ) : (quadToAlg β ab).re = ab.2 := by
  rw [quadToAlg]

/-- Imaginary (`θ`) coordinate of `quadToAlg β ab` is `ab.1`. -/
theorem quadToAlg_im (β : ℤ) (ab : ℤ × ℤ) : (quadToAlg β ab).im = ab.1 := by
  rw [quadToAlg]

/-- Galois conjugation on coordinate pairs `(a, b)` representing `a θ + b`:
- for `β ≡ 1 (mod 4)`, `σ(a θ + b) = (-a) θ + (b - a)`;
- for `β ≢ 1 (mod 4)`, `σ(a θ + b) = (-a) θ + b`. -/
def quadConj (β : ℤ) (ab : ℤ × ℤ) : ℤ × ℤ :=
  if β % 4 = 1 then (-ab.1, ab.2 - ab.1) else (-ab.1, ab.2)

/-- Galois conjugation fixes rational integer roots (`ab.1 = 0`). -/
theorem quadConj_of_fst_eq_zero {β : ℤ} {ab : ℤ × ℤ} (h : ab.1 = 0) :
    quadConj β ab = ab := by
  by_cases h4 : β % 4 = 1 <;> ext <;> simp [quadConj, h4, h]

theorem quadToAlg_quadConj (β : ℤ) (ab : ℤ × ℤ) :
    quadToAlg β (quadConj β ab) = star (quadToAlg β ab) := by
  rw [quadToAlg, quadToAlg, QuadraticAlgebra.star_mk]
  by_cases h4 : β % 4 = 1
  · ext <;> simp [quadConj, quadRingParam, h4, sub_eq_add_neg]
  · ext <;> simp [quadConj, quadRingParam, h4]

theorem quadConj_involutive (β : ℤ) (ab : ℤ × ℤ) :
    quadConj β (quadConj β ab) = ab := by
  by_cases h4 : β % 4 = 1
  · ext <;> simp [quadConj, h4]
  · ext <;> simp [quadConj, h4]

theorem quadConj_fst (β : ℤ) (ab : ℤ × ℤ) : (quadConj β ab).1 = -ab.1 := by
  by_cases h4 : β % 4 = 1 <;> simp [quadConj, h4]

/-- Extract a finite list of integral coordinate pairs `(a, b)` representing `a θ + b ∈ ℤ[θ]` such
that `f(X) = ∏ (X - (a θ + b))` in `ℤ[θ][X]` for any monic `f ∈ ℤ[X]` splitting over `ℚ(√β)`. -/
theorem extract_quad_roots {β : ℤ} [Fact (¬ IsSquare β)] (hsf : Squarefree β)
    {f : ℤ[X]} (hf : f.Monic)
      (hsp : (f.map (Int.castRingHom (QuadraticAlgebra ℚ (β : ℚ) 0))).Splits) :
    ∃ roots : List (ℤ × ℤ),
      f.map (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
        (roots.map fun ab ↦ X - C (quadToAlg β ab)).prod := by
  set K := QuadraticAlgebra ℚ (β : ℚ) 0
  set A := QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2
  set fK : K[X] := f.map (Int.castRingHom K)
  have hfK_monic : fK.Monic := hf.map (Int.castRingHom K)
  have hprod_K : fK = (fK.roots.map fun r ↦ X - C r).prod := by
    have h := hsp.eq_prod_roots
    rw [hfK_monic.leadingCoeff, map_one, one_mul] at h
    exact h
  have hroot_int : ∀ r ∈ fK.roots, ∃ ab : ℤ × ℤ, quadIntToRat β (quadToAlg β ab) = r := by
    intro r hr
    have hne : fK ≠ 0 := hfK_monic.ne_zero
    have hev : fK.eval r = 0 := (mem_roots hne).mp hr
    have hae : aeval r f = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      simpa [fK] using hev
    have hint : IsIntegral ℤ r := ⟨f, hf, hae⟩
    obtain ⟨z, hz⟩ := exists_quadIntToRat_eq_of_isIntegral hsf hint
    exact ⟨(z.im, z.re), hz⟩
  have hex : ∀ m : Multiset K, (∀ r ∈ m, ∃ ab : ℤ × ℤ, quadIntToRat β (quadToAlg β ab) = r) →
      ∃ L : List (ℤ × ℤ), (L.map fun ab ↦ quadIntToRat β (quadToAlg β ab)) = m := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; exact ⟨[], rfl⟩
    | cons a s ih =>
      intro h
      obtain ⟨ab, hab⟩ := h a (Multiset.mem_cons_self a s)
      obtain ⟨L, hL⟩ := ih fun r hr ↦ h r (Multiset.mem_cons_of_mem hr)
      refine ⟨ab :: L, ?_⟩
      rw [List.map_cons, hab]
      exact congrArg (a ::ₘ ·) hL
  obtain ⟨roots, hroots⟩ := hex fK.roots hroot_int
  refine ⟨roots, ?_⟩
  apply Polynomial.map_injective (quadIntToRat β) (quadIntToRat_injective β)
  rw [Polynomial.map_map]
  have hcomp : (quadIntToRat β).comp (algebraMap ℤ A) = Int.castRingHom K :=
    RingHom.ext_int _ _
  rw [hcomp]
  change fK = _
  rw [hprod_K, Polynomial.map_list_prod]
  have hmap_list : ((roots.map fun ab ↦ X - C (quadToAlg β ab)).map
      (Polynomial.map (quadIntToRat β))).prod =
      ((roots.map fun ab ↦ quadIntToRat β (quadToAlg β ab)).map fun r ↦ X - C r).prod := by
    rw [List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun ab _ ↦ ?_
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [hmap_list, ← Multiset.prod_coe, ← Multiset.map_coe, hroots]

/-- The quadratic norm-trace polynomial `(X - z)(X - star z) = X² - Tr(z) X + Nm(z) ∈ ℤ[X]`. -/
noncomputable def quadMinPoly (β : ℤ)
    (z : QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2) : ℤ[X] :=
  X ^ 2 - C z.trace * X + C z.norm

theorem quadMinPoly_map (β : ℤ)
    (z : QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2) :
    (quadMinPoly β z).map
        (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
      (X - C z) * (X - C (star z)) := by
  have hadd : algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2) z.trace =
      z + star z := by
    ext
    · simp [QuadraticAlgebra.trace_def]; ring
    · simp [QuadraticAlgebra.trace_def]
  have hmul : algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2) z.norm =
      z * star z := QuadraticAlgebra.algebraMap_norm_eq_mul_star z
  simp only [quadMinPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hadd, hmul, map_add, map_mul]
  ring

theorem quadMinPoly_eval (β : ℤ)
    (z : QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2) (k : ℤ) :
    (quadMinPoly β z).eval k = k ^ 2 - z.trace * k + z.norm := by
  simp [quadMinPoly]

theorem quadMinPoly_eval_ne_zero_of_im_ne_zero {β : ℤ} (hβ : ¬ IsSquare β)
    {z : QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2}
    (him : z.im ≠ 0) (k : ℤ) : (quadMinPoly β z).eval k ≠ 0 := by
  have : Fact (¬ IsSquare β) := ⟨hβ⟩
  intro h0
  have hmap : ((quadMinPoly β z).map (algebraMap ℤ
      (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2))).eval
      (algebraMap ℤ _ k) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]
  rw [quadMinPoly_map, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at hmap
  have hK := congrArg (quadIntToRat β) hmap
  rw [map_zero, map_mul, map_sub, map_sub] at hK
  rcases mul_eq_zero.mp hK with h1 | h2
  · have heq : quadIntToRat β (algebraMap ℤ _ k) = quadIntToRat β z := sub_eq_zero.mp h1
    have hAz : algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2) k = z :=
      quadIntToRat_injective β heq
    have hz0 : z.im = 0 := by rw [← hAz, eq_intCast, QuadraticAlgebra.im_intCast]
    exact him hz0
  · have heq : quadIntToRat β (algebraMap ℤ _ k) = quadIntToRat β (star z) := sub_eq_zero.mp h2
    have hAz : algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2) k =
        star z := quadIntToRat_injective β heq
    have hz0 : (star z).im = 0 := by rw [← hAz, eq_intCast, QuadraticAlgebra.im_intCast]
    simp only [QuadraticAlgebra.im_star, neg_eq_zero] at hz0
    exact him hz0

/-- If `f ∈ ℤ[X]` splits as `∏ (X - (a θ + b))` over `ℤ[θ]` with `¬ IsSquare β`, then the multiset
of root coordinates is invariant under Galois conjugation `quadConj β`. -/
theorem roots_star_invariant {β : ℤ} (hβ : ¬ IsSquare β) {f : ℤ[X]} {roots : List (ℤ × ℤ)}
    (hfac : f.map (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
      (roots.map fun ab ↦ X - C (quadToAlg β ab)).prod) :
    (Multiset.ofList (roots.map (quadConj β))) = Multiset.ofList roots := by
  have : Fact (¬ IsSquare β) := ⟨hβ⟩
  set K := QuadraticAlgebra ℚ (β : ℚ) 0
  set A := QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2
  have hfac_star : f.map (algebraMap ℤ A) =
      ((roots.map (quadConj β)).map fun ab ↦ X - C (quadToAlg β ab)).prod := by
    have h := congrArg (Polynomial.map QuadraticAlgebra.starAlgEquiv.toRingHom) hfac
    rw [Polynomial.map_map] at h
    have hcomp : QuadraticAlgebra.starAlgEquiv.toRingHom.comp (algebraMap ℤ A) =
        algebraMap ℤ A := RingHom.ext_int _ _
    rw [hcomp, Polynomial.map_list_prod] at h
    rw [h, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun ab _ ↦ ?_
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, quadToAlg_quadConj]
  have hK_prod : ∀ L : List (ℤ × ℤ),
      ((L.map fun ab ↦ X - C (quadToAlg β ab)).prod).map (quadIntToRat β) =
        ((Multiset.ofList (L.map fun ab ↦ quadIntToRat β (quadToAlg β ab))).map
          fun r ↦ X - C r).prod := by
    intro L
    rw [Polynomial.map_list_prod, List.map_map, ← Multiset.prod_coe, ← Multiset.map_coe,
      ← Multiset.map_coe, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun ab _ ↦ by
      simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hK1 := (congrArg (Polynomial.map (quadIntToRat β)) hfac).trans (hK_prod roots)
  have hK2 := (congrArg (Polynomial.map (quadIntToRat β)) hfac_star).trans
    (hK_prod (roots.map (quadConj β)))
  have heq_roots : Multiset.ofList ((roots.map (quadConj β)).map fun ab ↦
      quadIntToRat β (quadToAlg β ab)) =
      Multiset.ofList (roots.map fun ab ↦ quadIntToRat β (quadToAlg β ab)) := by
    have hr := congrArg Polynomial.roots (hK2.symm.trans hK1)
    rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hr
  have hinj : Function.Injective (fun ab : ℤ × ℤ ↦ quadIntToRat β (quadToAlg β ab)) := by
    intro x y hxy
    have hA := quadIntToRat_injective β hxy
    have hre := congrArg QuadraticAlgebra.re hA
    have him := congrArg QuadraticAlgebra.im hA
    exact Prod.ext him hre
  exact Multiset.map_injective hinj (by simpa only [← Multiset.map_coe] using heq_roots)

/-- For `f ∈ ℤ[X]` factoring over `ℤ[θ]` as `∏ (X - α)`, `f² = ∏ quadMinPoly β α` in `ℤ[X]`. -/
theorem sq_eq_prod_quadMinPoly {β : ℤ} (hβ : ¬ IsSquare β) {f : ℤ[X]} {roots : List (ℤ × ℤ)}
    (hfac : f.map (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
      (roots.map fun ab ↦ X - C (quadToAlg β ab)).prod) :
    f ^ 2 = (roots.map fun ab ↦ quadMinPoly β (quadToAlg β ab)).prod := by
  set A := QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2
  have hinj : Function.Injective (algebraMap ℤ A) := by
    intro x y h
    have hre := congrArg QuadraticAlgebra.re h
    simpa only [A, eq_intCast, QuadraticAlgebra.re_intCast, Int.cast_id] using hre
  apply Polynomial.map_injective (algebraMap ℤ A) hinj
  rw [Polynomial.map_pow, Polynomial.map_list_prod, List.map_map, sq, hfac]
  have hstar_prod : (roots.map fun ab ↦ X - C (quadToAlg β ab)).prod =
      (roots.map fun ab ↦ X - C (star (quadToAlg β ab))).prod := by
    have hinv := roots_star_invariant hβ hfac
    calc (roots.map fun ab ↦ X - C (quadToAlg β ab)).prod
        = ((Multiset.ofList roots).map fun ab ↦ X - C (quadToAlg β ab)).prod := by
          rw [← Multiset.prod_coe]; rfl
      _ = ((Multiset.ofList (roots.map (quadConj β))).map fun ab ↦ X - C (quadToAlg β ab)).prod :=
          by rw [hinv]
      _ = ((roots.map (quadConj β)).map fun ab ↦ X - C (quadToAlg β ab)).prod := by
          rw [← Multiset.prod_coe]; rfl
      _ = (roots.map fun ab ↦ X - C (star (quadToAlg β ab))).prod := by
          rw [List.map_map]
          congr 1
          exact List.map_congr_left fun ab _ ↦ by simp [quadToAlg_quadConj]
  conv_lhs => rhs; rw [hstar_prod]
  clear hfac hstar_prod
  induction roots with
  | nil => simp
  | cons ab rest ih =>
    simp only [List.map_cons, List.prod_cons, Function.comp_apply]
    have hmp : (quadMinPoly β (quadToAlg β ab)).map (algebraMap ℤ A) =
        (X - C (quadToAlg β ab)) * (X - C (star (quadToAlg β ab))) :=
      quadMinPoly_map β (quadToAlg β ab)
    rw [hmp, ← ih]
    ring

/-- The strict linear order `≺` on `ℤ × ℤ` (representing `a θ + b`) from Section 5.1
(`main.tex:838-846`): `(a, b) ≺ (a', b')` iff
(1) `a' ≤ 0 < a`, or (2) `0 < a < a'`, or (3) `a < a' ≤ 0`, or (4) `a = a' ∧ b < b'`. -/
def quadOrderLt (x y : ℤ × ℤ) : Bool :=
  decide ((y.1 ≤ 0 ∧ 0 < x.1) ∨ (0 < x.1 ∧ x.1 < y.1) ∨
    (x.1 < y.1 ∧ y.1 ≤ 0) ∨ (x.1 = y.1 ∧ x.2 < y.2))

/-- The non-strict linear order `≼` associated to `quadOrderLt`. -/
def quadOrderLe (x y : ℤ × ℤ) : Bool :=
  quadOrderLt x y || decide (x = y)

theorem quadOrderLt_iff (x y : ℤ × ℤ) :
    quadOrderLt x y = true ↔
      (y.1 ≤ 0 ∧ 0 < x.1) ∨ (0 < x.1 ∧ x.1 < y.1) ∨
        (x.1 < y.1 ∧ y.1 ≤ 0) ∨ (x.1 = y.1 ∧ x.2 < y.2) := by
  simp [quadOrderLt]

theorem quadOrderLe_iff (x y : ℤ × ℤ) :
    quadOrderLe x y = true ↔
      (y.1 ≤ 0 ∧ 0 < x.1) ∨ (0 < x.1 ∧ x.1 < y.1) ∨
        (x.1 < y.1 ∧ y.1 ≤ 0) ∨ (x.1 = y.1 ∧ x.2 ≤ y.2) := by
  simp only [quadOrderLe, Bool.or_eq_true, quadOrderLt_iff, decide_eq_true_eq, Prod.ext_iff]
  constructor
  · rintro ((h | h | h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2.le⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2.le⟩))
  · rintro (h | h | h | ⟨h1, h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · rcases eq_or_lt_of_le h2 with heq | hlt
      · exact Or.inr ⟨h1, heq⟩
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨h1, hlt⟩)))

/-- A `ℤ`-shift equivalence class (determined by the `θ`-coefficient `a : ℤ`) is balanced if `f`
and `g` have the same number of roots with `θ`-coefficient `a`, counting multiplicity. -/
def IsClassBalanced (rootsF rootsG : List (ℤ × ℤ)) (a : ℤ) : Prop :=
  (rootsF.filter (fun p ↦ decide (p.1 = a))).length =
    (rootsG.filter (fun p ↦ decide (p.1 = a))).length

/-- Characterization of `IsClassBalanced`. -/
theorem isClassBalanced_iff (rootsF rootsG : List (ℤ × ℤ)) (a : ℤ) :
    IsClassBalanced rootsF rootsG a ↔
      (rootsF.filter (fun p ↦ decide (p.1 = a))).length =
        (rootsG.filter (fun p ↦ decide (p.1 = a))).length := Iff.rfl

end Papers.arxiv_2303_09204
