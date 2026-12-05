module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Khalil Shivji, "Polynomial
   representation of additive cyclic codes and new quantum codes", arXiv:2301.00753 (v1),
   https://arxiv.org/abs/2301.00753. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00753.CanonicalDecomposition

import Mathlib.RingTheory.Polynomial.Basic

/-!
# Symplectic Dual and Classification of Additive Cyclic Codes (Section 4)

Formalization of Section 4 of Dastbasteh and Shivji
(`arXiv:2301.00753v1`):

1. **Polynomial symplectic inner product & reciprocal involution (`polySympForm`,
   `polyInvQuot`, Remark 4.1 `\label{inner product of polynomials}`)**:
   Transport of the symplectic form `symplecticForm p F ω n` to `PolyQuot F n` via
   `TauCeti.cyclicQuotLinearEquiv F n`, the ring involution `polyInvQuot` on `PolyQuot R n`
   sending `X ↦ X⁻¹ = X^{n-1}`, and the exact coefficient identity
   `c(X) * (X^i c'(X)) = coeff_{X^i}(g₁(X) g₂'(X⁻¹) - g₂(X) g₁'(X⁻¹) mod X^n - 1)`.
2. **Self-orthogonality criterion (Theorem 4.2 `\label{criterion}`)**:
   `C = ⟨g₁(X) + ω g₂(X), h(X)⟩_{(ZMod p)[X]}` is symplectic self-orthogonal iff
   `g₂(X) h(X⁻¹) ≡ 0 (mod X^n - 1)` and `g₁(X) g₂(X⁻¹) ≡ g₂(X) g₁(X⁻¹) (mod X^n - 1)`.
3. **Reciprocal irreducible factor & component duals (`recipIrredFactor`, Lemmas 4.3 & 4.4,
   Theorem 4.5 `\label{dual form}`)**:
   Involution `f ↦ f*` on `irredFactors p n` corresponding to `Z_i ↦ -Z_i`, computation of
   `N_f^{⊥_s}` (Lemma 4.3) and `C_f^{⊥_s}` for irreducible subcodes (Lemma 4.4), and generator
   polynomials of `C^{⊥_s}` for an arbitrary additive cyclic code `C` (Theorem 4.5).
4. **Classification of self-orthogonal, self-dual, and nearly self-orthogonal codes
   (Theorem 4.6, Corollary 4.7, Theorem 4.8, Lemma 4.9, Theorem 4.10)**:
   Componentwise classification of symplectic self-orthogonal and self-dual codes, exact
   formula for `e(C) = dim_{𝔽_p}(C) - dim_{𝔽_p}(C ∩ C^{⊥_s})` (proving `e(C)` is always even),
   cyclotomic coset counting for sizes 1 and 2, and classification of codes with `e(C) = 2`.

## Formalization Notes

* **Theorem 4.10 (lines 650–658 of `AdditiveCyclicCodes_Dastbasteh-Shivji.tex`)**: States that
  `e(C) = 2` iff all components satisfy Theorem 4.6 except one corresponding to (1) a singleton
  coset in `B₁` or (2) a size-two coset in `B₂`. When `gcd(n, p - 1) > 2` (which requires `p ≥ 5`),
  non-self-negating pairs of singleton cosets `(Z'_j, -Z'_j)` (`|Z'_j| = 1`, `f_{j1} ≠ f_{j2}`) also
  yield `e(C) = 2 |Z'_j| = 2` via conditions (3) and (5) (`B₃` or `B₅`) of Theorem 4.8.
-/

@[expose] public section

open Finset Polynomial Submodule

namespace Papers.arxiv_2301_00753

attribute [local instance] zmodPolyModulePolyQuot

section PolySymplecticForm

private theorem mem_fpSpan_iff'' {p n : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {x y : PolyQuot F n} :
    y ∈ fpSpan (p := p) x ↔ ∃ Q : (ZMod p)[X], Q • x = y :=
  Submodule.mem_span_singleton

/-- Symplectic inner product `c(X) * c'(X)` on `PolyQuot F n` transported from
`symplecticForm p F ω n` along `(TauCeti.cyclicQuotLinearEquiv F n).symm`. -/
noncomputable def polySympForm (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (ω : F) [QuadraticBasis p F ω] (n : ℕ) [NeZero n] :
    LinearMap.BilinForm (ZMod p) (PolyQuot F n) :=
  (symplecticForm p F ω n).compl₁₂
    ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod p)).toLinearMap
    ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod p)).toLinearMap

theorem polySympForm_apply {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] {n : ℕ} [NeZero n]
    (c c' : PolyQuot F n) :
    polySympForm p F ω n c c' =
      symplecticForm p F ω n
        ((TauCeti.cyclicQuotLinearEquiv F n).symm c)
        ((TauCeti.cyclicQuotLinearEquiv F n).symm c') :=
  rfl

/-- Symplectic dual of a `(ZMod p)[X]`-submodule `C ≤ PolyQuot F n`, defined as the transport of
`symplecticDual p F ω n` along `TauCeti.cyclicQuotLinearEquiv F n`. -/
noncomputable def polySympDual {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] {n : ℕ} [NeZero n]
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) : Submodule (ZMod p)[X] (PolyQuot F n) where
  carrier := {c' : PolyQuot F n | ∀ c ∈ C, polySympForm p F ω n c c' = 0}
  zero_mem' c _ := by simp [polySympForm_apply]
  add_mem' ha hb c hc := by
    rw [map_add, ha c hc, hb c hc, add_zero]
  smul_mem' Q {c'} hc' c hc := by
    induction Q using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      rw [add_smul, map_add, ih₁, ih₂, add_zero]
    | monomial m a =>
      have hm : (Polynomial.monomial m a : (ZMod p)[X]) • c' =
          a • (mkPolyQuot n (X ^ m) * c') := by
        obtain ⟨Q', rfl⟩ := Ideal.Quotient.mk_surjective c'
        rw [← Polynomial.C_mul_X_pow_eq_monomial, zmodPoly_smul_def, mkPolyQuot_apply,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          ← map_mul, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply (ZMod p) F F[X], ← Algebra.smul_def, smul_mul_assoc]
        exact map_smul
          (Ideal.Quotient.mkₐ (ZMod p) (Ideal.span ({X ^ n - 1} : Set F[X]))) a (X ^ m * Q')
      rw [hm, map_smul]
      suffices hX : ∀ k : ℕ, ∀ x ∈ C, polySympForm p F ω n x (mkPolyQuot n (X ^ k) * c') = 0 by
        rw [hX m c hc, smul_zero]
      intro k
      induction k with
      | zero =>
        intro x hx
        simpa [mkPolyQuot_apply] using hc' x hx
      | succ k ih =>
        intro x hx
        have hstep : mkPolyQuot n (X ^ (k + 1)) * c' =
            mkPolyQuot n X * (mkPolyQuot n (X ^ k) * c') := by
          simp only [mkPolyQuot_apply, pow_succ', map_mul, mul_assoc]
        rw [hstep]
        have hshift : ∀ z : PolyQuot F n,
            (TauCeti.cyclicQuotLinearEquiv F n).symm (mkPolyQuot n X * z) =
              TauCeti.cyclicShift F n ((TauCeti.cyclicQuotLinearEquiv F n).symm z) := by
          intro z
          apply (TauCeti.cyclicQuotLinearEquiv F n).injective
          rw [LinearEquiv.apply_symm_apply, TauCeti.cyclicQuotLinearEquiv_cyclicShift,
            LinearEquiv.apply_symm_apply]
          rfl
        have hshift_inv : ∀ w : Fin n → F,
            ∃ u : Fin n → F, TauCeti.cyclicShift F n u = w := by
          intro w
          let e := TauCeti.cyclicQuotLinearEquiv F n
          refine ⟨e.symm (mkPolyQuot n (X ^ (n - 1)) * e w), ?_⟩
          apply e.injective
          rw [TauCeti.cyclicQuotLinearEquiv_cyclicShift, LinearEquiv.apply_symm_apply]
          change mkPolyQuot n X * (mkPolyQuot n (X ^ (n - 1)) * e w) = e w
          rw [← mul_assoc]
          have hxn1 : mkPolyQuot n (X : F[X]) * mkPolyQuot n (X ^ (n - 1)) = 1 := by
            rw [← map_mul, ← pow_succ',
              Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))]
            exact ((mkPolyQuot_eq_iff (R := F) n (X ^ n) 1).mpr ⟨1, by ring⟩).trans (map_one _)
          rw [hxn1, one_mul]
        obtain ⟨u, hu⟩ := hshift_inv ((TauCeti.cyclicQuotLinearEquiv F n).symm x)
        have hu_eq : (TauCeti.cyclicQuotLinearEquiv F n).symm (mkPolyQuot n X *
            TauCeti.cyclicQuotLinearEquiv F n u) =
            (TauCeti.cyclicQuotLinearEquiv F n).symm x := by
          rw [hshift, LinearEquiv.symm_apply_apply, hu]
        have hx_shift : x = mkPolyQuot n X * TauCeti.cyclicQuotLinearEquiv F n u :=
          (TauCeti.cyclicQuotLinearEquiv F n).symm.injective hu_eq.symm
        have huC : TauCeti.cyclicQuotLinearEquiv F n u ∈ C := by
          have hmem : (X : (ZMod p)[X]) • TauCeti.cyclicQuotLinearEquiv F n u = x := by
            rw [hx_shift]
            simp [zmodPoly_smul_def, mkPolyQuot_apply]
          have hmul_back : (X ^ (n - 1) : (ZMod p)[X]) • x =
              TauCeti.cyclicQuotLinearEquiv F n u := by
            rw [← hmem, ← mul_smul]
            have h1 : mkPolyQuot n (X ^ (n - 1) * X : F[X]) = 1 := by
              rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))]
              exact ((mkPolyQuot_eq_iff (R := F) n (X ^ n) 1).mpr ⟨1, by ring⟩).trans (map_one _)
            simp only [zmodPoly_smul_def, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
              h1, one_mul]
          rw [← hmul_back]
          exact C.smul_mem _ hx
        rw [polySympForm_apply, hshift, ← hu,
          symplecticForm_cyclicShift p F ω n u
            ((TauCeti.cyclicQuotLinearEquiv F n).symm (mkPolyQuot n (X ^ k) * c'))]
        have hih := ih (TauCeti.cyclicQuotLinearEquiv F n u) huC
        rw [polySympForm_apply, LinearEquiv.symm_apply_apply] at hih
        exact hih

theorem mem_polySympDual_iff {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] {n : ℕ} [NeZero n]
    {C : Submodule (ZMod p)[X] (PolyQuot F n)} {c' : PolyQuot F n} :
    c' ∈ polySympDual (ω := ω) C ↔ ∀ c ∈ C, polySympForm p F ω n c c' = 0 :=
  Iff.rfl

theorem polySympDual_eq_map_symplecticDual {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] {n : ℕ} [NeZero n]
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    submoduleToZModSubmodule (polySympDual (ω := ω) C) =
      (symplecticDual p F ω n ((submoduleToZModSubmodule C).map
        ((TauCeti.cyclicQuotLinearEquiv F n).symm.restrictScalars (ZMod p)).toLinearMap)).map
          ((TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)).toLinearMap := by
  ext c'
  simp only [mem_submoduleToZModSubmodule, Submodule.mem_map,
    LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply, mem_symplecticDual]
  constructor
  · intro hc'
    refine ⟨(TauCeti.cyclicQuotLinearEquiv F n).symm c', fun v ⟨c, hc, hcv⟩ ↦ ?_,
      (TauCeti.cyclicQuotLinearEquiv F n).apply_symm_apply c'⟩
    rw [← hcv]
    exact hc' c hc
  · rintro ⟨w, hw, rfl⟩ c hc
    rw [polySympForm_apply, LinearEquiv.symm_apply_apply]
    exact hw _ ⟨c, hc, rfl⟩

theorem finrank_add_finrank_polySympDual {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] {n : ℕ} [NeZero n]
    (C : Submodule (ZMod p)[X] (PolyQuot F n)) :
    Module.finrank (ZMod p) (submoduleToZModSubmodule C) +
      Module.finrank (ZMod p) (submoduleToZModSubmodule (polySympDual (ω := ω) C)) = 2 * n := by
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  let e := (TauCeti.cyclicQuotLinearEquiv F n).restrictScalars (ZMod p)
  let V := (submoduleToZModSubmodule C).map e.symm.toLinearMap
  have h1 : Module.finrank (ZMod p) V = Module.finrank (ZMod p) (submoduleToZModSubmodule C) :=
    (Submodule.equivMapOfInjective e.symm.toLinearMap e.symm.injective _).finrank_eq.symm
  have h2 : Module.finrank (ZMod p) (submoduleToZModSubmodule (polySympDual (ω := ω) C)) =
      Module.finrank (ZMod p) (symplecticDual p F ω n V) := by
    rw [polySympDual_eq_map_symplecticDual]
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm
  rw [← h1, h2]
  exact finrank_add_finrank_symplecticDual p F ω n V

private theorem mkPolyQuot_X_pow_self {R : Type*} [CommRing R] (n : ℕ) :
    mkPolyQuot (R := R) n (X ^ n) = 1 :=
  ((mkPolyQuot_eq_iff (R := R) n (X ^ n) 1).mpr ⟨1, by ring⟩).trans (map_one _)

/-- Ring homomorphism `PolyQuot R n →+* PolyQuot R n` induced by `X ↦ X ^ (n - 1)` (the inverse
of `X` modulo `X ^ n - 1` for `n ≥ 1`). -/
noncomputable def polyInvQuot {R : Type*} [CommRing R] (n : ℕ) :
    PolyQuot R n →+* PolyQuot R n :=
  Ideal.Quotient.lift (Ideal.span {X ^ n - 1})
    (Polynomial.eval₂RingHom ((mkPolyQuot (R := R) n).comp Polynomial.C)
      (mkPolyQuot (R := R) n (X ^ (n - 1)))) (by
      intro P hP
      rw [Ideal.mem_span_singleton] at hP
      rcases hP with ⟨Q, rfl⟩
      rw [map_mul]
      suffices h0 : (Polynomial.eval₂RingHom ((mkPolyQuot (R := R) n).comp Polynomial.C)
          (mkPolyQuot (R := R) n (X ^ (n - 1)))) (X ^ n - 1) = 0 by
        rw [h0, zero_mul]
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_one]
      have hxn : (mkPolyQuot (R := R) n (X ^ (n - 1))) ^ n = 1 := by
        rw [← map_pow, ← pow_mul, mul_comm (n - 1) n, pow_mul, map_pow,
          mkPolyQuot_X_pow_self, one_pow]
      rw [hxn, sub_self])

theorem polyInvQuot_mk_apply {R : Type*} [CommRing R] (n : ℕ) (P : R[X]) :
    polyInvQuot n (mkPolyQuot (R := R) n P) =
      Polynomial.eval₂ ((mkPolyQuot (R := R) n).comp Polynomial.C)
        (mkPolyQuot (R := R) n (X ^ (n - 1))) P := rfl

theorem polyInvQuot_mk_X {R : Type*} [CommRing R] (n : ℕ) :
    polyInvQuot n (mkPolyQuot (R := R) n X) = mkPolyQuot (R := R) n (X ^ (n - 1)) := by
  rw [polyInvQuot_mk_apply]
  simp

theorem polyInvQuot_involutive {R : Type*} [CommRing R] (n : ℕ) [NeZero n] (x : PolyQuot R n) :
    polyInvQuot n (polyInvQuot n x) = x := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [map_add, map_add, map_add, ihP, ihQ]
  | monomial m a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hC : polyInvQuot n (Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (Polynomial.C a)) =
        Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (Polynomial.C a) := by
      change polyInvQuot n (mkPolyQuot (R := R) n (Polynomial.C a)) =
        mkPolyQuot (R := R) n (Polynomial.C a)
      rw [polyInvQuot_mk_apply]
      simp
    rw [hC, hC]
    congr 2
    change polyInvQuot n (polyInvQuot n (mkPolyQuot (R := R) n X)) = mkPolyQuot (R := R) n X
    rw [polyInvQuot_mk_X]
    simp only [map_pow]
    rw [polyInvQuot_mk_X]
    cases n with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m =>
      cases m with
      | zero =>
        simp only [Nat.sub_self, pow_zero]
        exact (map_one (mkPolyQuot (R := R) (0 + 1))).symm.trans
          ((mkPolyQuot_eq_iff (R := R) (0 + 1) 1 X).mpr ⟨-1, by ring⟩)
      | succ m =>
        simp only [← map_pow, ← pow_mul]
        have hpow : (m + 1 + 1 - 1) * (m + 1 + 1 - 1) = (m + 1 + 1) * (m + 1 + 1 - 2) + 1 := by
          have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
          have hsub2 : m + 1 + 1 - 2 = m := by omega
          rw [hsub1, hsub2]
          ring
        have hexp :
            mkPolyQuot (R := R) (m + 1 + 1) (X ^ ((m + 1 + 1 - 1) * (m + 1 + 1 - 1))) =
              mkPolyQuot (R := R) (m + 1 + 1) (X ^ ((m + 1 + 1) * (m + 1 + 1 - 2) + 1)) :=
          congrArg (mkPolyQuot (R := R) (m + 1 + 1)) (congrArg (X ^ ·) hpow)
        have hX_pow : mkPolyQuot (R := R) (m + 1 + 1) (X ^ (m + 1 + 1)) = 1 :=
          mkPolyQuot_X_pow_self (R := R) (m + 1 + 1)
        refine hexp.trans ?_
        have hsplit :
            mkPolyQuot (R := R) (m + 1 + 1) (X ^ ((m + 1 + 1) * (m + 1 + 1 - 2) + 1)) =
              mkPolyQuot (R := R) (m + 1 + 1) ((X ^ (m + 1 + 1)) ^ (m + 1 + 1 - 2) * X) :=
          congrArg (mkPolyQuot (R := R) (m + 1 + 1)) (by rw [pow_add, pow_mul, pow_one])
        rw [hsplit, map_mul, map_pow, hX_pow, one_pow, one_mul]

private theorem codewordToPoly_coeff' {R : Type*} [Semiring R] {n : ℕ}
    (v : Fin n → R) (m : ℕ) :
    (TauCeti.codewordToPoly v).coeff m = if hm : m < n then v ⟨m, hm⟩ else 0 := by
  by_cases hm : m < n
  · simp [hm, TauCeti.coeff_codewordToPoly v ⟨m, hm⟩]
  · simp [hm, TauCeti.coeff_codewordToPoly_of_ge v (Nat.not_lt.mp hm)]

/-- **Remark 4.1**:
For `c(X) = g₁(X) + ω g₂(X)` and `c'(X) = g₁'(X) + ω g₂'(X)` in `PolyQuot F n`
(`g₁, g₂, g₁', g₂' : PolyQuot (ZMod p) n`), `c(X) * (X^i c'(X))` equals the coefficient of `X^i`
in `g₂(X) g₁'(X⁻¹) - g₁(X) g₂'(X⁻¹) (mod X^n - 1)`. -/
theorem polySympForm_mul_X_pow_eq_coeff {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] {n : ℕ} [NeZero n]
    (g₁ g₂ g₁' g₂' : PolyQuot (ZMod p) n) (i : Fin n) :
    let lift : PolyQuot (ZMod p) n →+* PolyQuot F n :=
      Ideal.Quotient.lift (Ideal.span {X ^ n - 1})
        ((Ideal.Quotient.mk (Ideal.span {X ^ n - 1})).comp
          (Polynomial.mapRingHom (algebraMap (ZMod p) F))) (by
          intro P hP
          rw [Ideal.mem_span_singleton] at hP
          rcases hP with ⟨Q, rfl⟩
          simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_mul,
            Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
    let c := lift g₁ + mkPolyQuot n (Polynomial.C ω) * lift g₂
    let c' := lift g₁' + mkPolyQuot n (Polynomial.C ω) * lift g₂'
    polySympForm p F ω n c (mkPolyQuot n (X ^ (i : ℕ)) * c') =
      ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
        (g₂ * polyInvQuot n g₁' - g₁ * polyInvQuot n g₂')) i := by
  intro lift c c'
  obtain ⟨P₁, rfl⟩ := Ideal.Quotient.mk_surjective g₁
  obtain ⟨P₂, rfl⟩ := Ideal.Quotient.mk_surjective g₂
  obtain ⟨Q₁, rfl⟩ := Ideal.Quotient.mk_surjective g₁'
  obtain ⟨Q₂, rfl⟩ := Ideal.Quotient.mk_surjective g₂'
  have hlin_c : ∀ A B : (ZMod p)[X],
      (TauCeti.cyclicQuotLinearEquiv F n).symm
        (lift (Ideal.Quotient.mk _ A) + mkPolyQuot n (Polynomial.C ω) *
          lift (Ideal.Quotient.mk _ B)) =
      fun j : Fin n ↦
        algebraMap (ZMod p) F ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
          (Ideal.Quotient.mk _ A) j) +
        algebraMap (ZMod p) F ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
          (Ideal.Quotient.mk _ B) j) * ω := by
    intro A B
    apply (TauCeti.cyclicQuotLinearEquiv F n).injective
    rw [LinearEquiv.apply_symm_apply]
    have hcw : TauCeti.codewordToPoly (fun j : Fin n ↦
        algebraMap (ZMod p) F ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
          (Ideal.Quotient.mk _ A) j) +
        algebraMap (ZMod p) F ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
          (Ideal.Quotient.mk _ B) j) * ω) =
        (TauCeti.codewordToPoly ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
          (Ideal.Quotient.mk _ A))).map (algebraMap (ZMod p) F) +
        Polynomial.C ω * (TauCeti.codewordToPoly ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
          (Ideal.Quotient.mk _ B))).map (algebraMap (ZMod p) F) := by
      ext m
      simp only [Polynomial.coeff_add, Polynomial.coeff_map, Polynomial.coeff_C_mul,
        codewordToPoly_coeff']
      split_ifs with hm
      · ring
      · simp
    rw [TauCeti.cyclicQuotLinearEquiv_apply, hcw, map_add, map_mul]
    have hA_eq : Ideal.Quotient.mk (Ideal.span {X ^ n - 1})
        ((TauCeti.codewordToPoly ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
          (Ideal.Quotient.mk _ A))).map (algebraMap (ZMod p) F)) =
        lift (Ideal.Quotient.mk _ A) := by
      have h1 : TauCeti.cyclicQuotLinearEquiv (ZMod p) n
          ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm (Ideal.Quotient.mk _ A)) =
          Ideal.Quotient.mk _ A := LinearEquiv.apply_symm_apply _ _
      rw [TauCeti.cyclicQuotLinearEquiv_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h1
      rcases h1 with ⟨U, hU⟩
      dsimp only [lift]
      rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨U.map (algebraMap (ZMod p) F), ?_⟩
      have hU' : (TauCeti.codewordToPoly ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
          (Ideal.Quotient.mk _ A))).map (algebraMap (ZMod p) F) -
          A.map (algebraMap (ZMod p) F) =
          ((X ^ n - 1 : (ZMod p)[X]) * U).map (algebraMap (ZMod p) F) := by
        rw [← Polynomial.map_sub, hU]
      simpa using hU'
    have hB_eq : Ideal.Quotient.mk (Ideal.span {X ^ n - 1})
        ((TauCeti.codewordToPoly ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
          (Ideal.Quotient.mk _ B))).map (algebraMap (ZMod p) F)) =
        lift (Ideal.Quotient.mk _ B) := by
      have h1 : TauCeti.cyclicQuotLinearEquiv (ZMod p) n
          ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm (Ideal.Quotient.mk _ B)) =
          Ideal.Quotient.mk _ B := LinearEquiv.apply_symm_apply _ _
      rw [TauCeti.cyclicQuotLinearEquiv_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h1
      rcases h1 with ⟨U, hU⟩
      dsimp only [lift]
      rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨U.map (algebraMap (ZMod p) F), ?_⟩
      have hU' : (TauCeti.codewordToPoly ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
          (Ideal.Quotient.mk _ B))).map (algebraMap (ZMod p) F) -
          B.map (algebraMap (ZMod p) F) =
          ((X ^ n - 1 : (ZMod p)[X]) * U).map (algebraMap (ZMod p) F) := by
        rw [← Polynomial.map_sub, hU]
      simpa using hU'
    rw [hA_eq, hB_eq]
    rfl
  have hc'_mul : mkPolyQuot n (X ^ (i : ℕ)) * c' =
      lift (Ideal.Quotient.mk _ (X ^ (i : ℕ) * Q₁)) +
        mkPolyQuot n (Polynomial.C ω) * lift (Ideal.Quotient.mk _ (X ^ (i : ℕ) * Q₂)) := by
    dsimp only [c', lift]
    simp only [mkPolyQuot_apply, Ideal.Quotient.lift_mk, RingHom.comp_apply,
      Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_X, map_mul, mul_add]
    ring
  rw [polySympForm_apply, hc'_mul, hlin_c P₁ P₂, hlin_c (X ^ (i : ℕ) * Q₁) (X ^ (i : ℕ) * Q₂)]
  simp only [symplecticForm_apply, map_add, coordZero_algebraMap,
    coordOne_algebraMap, coordZero_algebraMap_mul_omega, coordOne_algebraMap_mul_omega,
    add_zero, zero_add]
  have hsingle_term : ∀ (A B : (ZMod p)[X]),
      (∑ j : Fin n,
        ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
          (Ideal.Quotient.mk _ A) j) *
        ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
          (Ideal.Quotient.mk _ (X ^ (i : ℕ) * B)) j)) =
      ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
        (Ideal.Quotient.mk _ A * polyInvQuot n (Ideal.Quotient.mk _ B))) i := by
    intro A B
    induction B using Polynomial.induction_on' with
    | add B₁ B₂ ih₁ ih₂ =>
      simp only [mul_add, map_add, Pi.add_apply, Finset.sum_add_distrib, ih₁, ih₂]
    | monomial m b =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul,
        mul_smul_comm]
      have hperm_pow : ∀ (t : ℕ) (x : Fin n),
          (((TauCeti.cyclicShiftPerm n ^ t) x : Fin n) : ℕ) = ((x : ℕ) + t) % n := by
        intro t
        induction t with
        | zero => intro x; simp [Nat.mod_eq_of_lt x.2]
        | succ t ih =>
          intro x
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne n) with ⟨s, rfl⟩
          cases s with
          | zero => simp [Nat.mod_one]
          | succ s =>
            have ih' : (((TauCeti.cyclicShiftPerm (s + 2) ^ t) x : Fin (s + 2)) : ℕ) =
                ((x : ℕ) + t) % (s + 2) := ih x
            change ((((TauCeti.cyclicShiftPerm (s + 2) ^ t) x : Fin (s + 2)) : ℕ) + 1) % (s + 2) =
              ((x : ℕ) + (t + 1)) % (s + 2)
            rw [ih']
            have h1mod : 1 % (s + 2) = 1 := Nat.mod_eq_of_lt (Nat.one_lt_succ_succ s)
            calc
              (((x : ℕ) + t) % (s + 2) + 1) % (s + 2)
                  = (((x : ℕ) + t) % (s + 2) + 1 % (s + 2)) % (s + 2) := by rw [h1mod]
              _ = ((x : ℕ) + t + 1) % (s + 2) := (Nat.add_mod ((x : ℕ) + t) 1 (s + 2)).symm
              _ = ((x : ℕ) + (t + 1)) % (s + 2) := by rw [add_assoc]
      have hX_shift : ∀ (k : ℕ) (U : PolyQuot (ZMod p) n) (r : Fin n),
          ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
            (Ideal.Quotient.mk _ (X ^ k) * U)) r =
          ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm U)
            (((TauCeti.cyclicShiftPerm n) ^ k).symm r) := by
        intro k
        induction k with
        | zero =>
          intro U r
          rw [pow_zero]
          change (TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm (1 * U) r =
            (TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm U r
          rw [one_mul]
        | succ k ih =>
          intro U r
          have h1 : Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (X ^ (k + 1) : (ZMod p)[X]) * U =
              Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) X *
                (Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (X ^ k) * U) := by
            rw [pow_succ', map_mul, mul_assoc]
          have hsh : (TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
              (Ideal.Quotient.mk _ X *
                (Ideal.Quotient.mk _ (X ^ k) * U)) =
              TauCeti.cyclicShift (ZMod p) n ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
                (Ideal.Quotient.mk _ (X ^ k) * U)) := by
            apply (TauCeti.cyclicQuotLinearEquiv (ZMod p) n).injective
            rw [LinearEquiv.apply_symm_apply, TauCeti.cyclicQuotLinearEquiv_cyclicShift,
              LinearEquiv.apply_symm_apply]
          rw [h1, hsh, TauCeti.cyclicShift_apply, ih]
          congr 1
      have hpow_mk_X : ∀ t : ℕ,
          Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (X ^ t : (ZMod p)[X]) =
            Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (X ^ (t % n)) := by
        intro t
        change mkPolyQuot n (X ^ t : (ZMod p)[X]) = mkPolyQuot n (X ^ (t % n))
        conv_lhs => rw [← Nat.div_add_mod t n, pow_add, pow_mul, map_mul, map_pow,
          mkPolyQuot_X_pow_self, one_pow, one_mul]
      have hinv_m : polyInvQuot n
          (Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (X ^ m : (ZMod p)[X])) =
          Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (X ^ ((n - m % n) % n) : (ZMod p)[X]) := by
        simp only [map_pow]
        change (polyInvQuot n (mkPolyQuot (R := ZMod p) n X)) ^ m = _
        rw [polyInvQuot_mk_X]
        simp only [mkPolyQuot_apply, ← map_pow, ← pow_mul]
        rw [hpow_mk_X]
        congr 2
        have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
        have hm_lt : m % n < n := Nat.mod_lt m (NeZero.pos n)
        have hsum : (n - 1) * m + m = n * m := by
          calc
            (n - 1) * m + m = (n - 1 + 1) * m := by ring
            _ = n * m := by rw [Nat.sub_add_cancel hn1]
        have hmod0 : ((n - 1) * m + m) % n = 0 := by rw [hsum, Nat.mul_mod_right]
        have hmod_split : ((n - 1) * m + m) % n = (((n - 1) * m) % n + m % n) % n :=
          Nat.add_mod _ _ _
        rw [hmod0] at hmod_split
        have hsum2 : ((n - m % n) % n + m % n) % n = 0 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel hm_lt.le, Nat.mod_self]
        have hlt_n : ((n - 1) * m) % n < n := Nat.mod_lt _ (NeZero.pos n)
        have hmod_le : (n - m % n) % n < n := Nat.mod_lt _ (NeZero.pos n)
        have h1 := Nat.div_add_mod (((n - 1) * m) % n + m % n) n
        have h2 := Nat.div_add_mod ((n - m % n) % n + m % n) n
        rw [← hmod_split, add_zero] at h1
        rw [hsum2, add_zero] at h2
        have hq1 : (((n - 1) * m) % n + m % n) / n < 2 :=
          (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr (by omega)
        have hq2 : ((n - m % n) % n + m % n) / n < 2 :=
          (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr (by omega)
        interval_cases hq1_val : (((n - 1) * m) % n + m % n) / n <;>
          interval_cases hq2_val : ((n - m % n) % n + m % n) / n <;>
          omega
      have h_one : ∀ r : Fin n,
          ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm (1 : PolyQuot (ZMod p) n)) r =
            if (r : ℕ) = 0 then 1 else 0 := by
        intro r
        have h1 : TauCeti.cyclicQuotLinearEquiv (ZMod p) n
            (fun s : Fin n ↦ if (s : ℕ) = 0 then (1 : ZMod p) else 0) = 1 := by
          rw [TauCeti.cyclicQuotLinearEquiv_apply]
          have hcw1 : TauCeti.codewordToPoly
              (fun s : Fin n ↦ if (s : ℕ) = 0 then (1 : ZMod p) else 0) = 1 := by
            ext d
            simp only [codewordToPoly_coeff', Polynomial.coeff_one]
            by_cases hd0 : d = 0
            · subst hd0
              simp [NeZero.pos n]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd0]
              split_ifs with hdn
              · simp
              · rfl
          rw [hcw1, map_one]
        rw [← h1]
        exact congrFun
          (LinearEquiv.symm_apply_apply (TauCeti.cyclicQuotLinearEquiv (ZMod p) n) _) r
      have hC_inv : polyInvQuot n
          (Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (Polynomial.C b : (ZMod p)[X])) =
          Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (Polynomial.C b : (ZMod p)[X]) := by
        change polyInvQuot n (mkPolyQuot (R := ZMod p) n (Polynomial.C b)) =
          mkPolyQuot (R := ZMod p) n (Polynomial.C b)
        rw [polyInvQuot_mk_apply]
        simp
      have hb_lhs :
          Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (b • (X ^ (i : ℕ) * X ^ m) : (ZMod p)[X]) =
            Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (Polynomial.C b) *
              Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (X ^ (i : ℕ) * X ^ m) := by
        rw [Polynomial.smul_eq_C_mul, map_mul]
      have hb_rhs :
          Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (b • X ^ m : (ZMod p)[X]) =
            Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (Polynomial.C b) *
              Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (X ^ m) := by
        rw [Polynomial.smul_eq_C_mul, map_mul]
      simp_rw [hb_lhs]
      rw [hb_rhs, map_mul (polyInvQuot n), hC_inv, hinv_m]
      have hC_smul : ∀ (U : PolyQuot (ZMod p) n) (r : Fin n),
          ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
            (Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (Polynomial.C b) * U)) r =
          b * ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm U r) := by
        intro U r
        have h1 : Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (Polynomial.C b : (ZMod p)[X]) * U =
            b • U := by
          obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective U
          rw [← map_mul, Polynomial.C_mul']
          rfl
        rw [h1, map_smul, Pi.smul_apply, smul_eq_mul]
      simp_rw [hC_smul, mul_left_comm _ b]
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm _ (Ideal.Quotient.mk _ (Polynomial.C b)),
        mul_assoc, hC_smul]
      congr 1
      have hmul_comm : Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) A *
          Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (X ^ ((n - m % n) % n)) =
          Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (X ^ ((n - m % n) % n)) *
            Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) A := mul_comm _ _
      rw [hmul_comm, hX_shift]
      have hlhs_1 :
          Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (X ^ (i : ℕ) * X ^ m : (ZMod p)[X]) =
            Ideal.Quotient.mk (Ideal.span {X ^ n - 1}) (X ^ ((i : ℕ) + m) : (ZMod p)[X]) * 1 := by
        rw [← pow_add, mul_one]
      simp_rw [hlhs_1, hX_shift, h_one]
      let zeroFin : Fin n := ⟨0, NeZero.pos n⟩
      let target : Fin n := ((TauCeti.cyclicShiftPerm n) ^ ((i : ℕ) + m)) zeroFin
      rw [Finset.sum_eq_single target]
      · have ht0 :
            (((((TauCeti.cyclicShiftPerm n) ^ ((i : ℕ) + m)).symm target) : Fin n) : ℕ) = 0 := by
          dsimp only [target]
          rw [Equiv.symm_apply_apply]
        simp only [ht0, ↓reduceIte, mul_one]
        refine congrArg _ ?_
        rw [eq_comm, Equiv.symm_apply_eq]
        ext
        rw [hperm_pow, hperm_pow]
        dsimp only [zeroFin]
        rw [zero_add, ← Nat.add_mod, add_assoc]
        have hm_div := Nat.div_add_mod m n
        have hm_lt : m % n < n := Nat.mod_lt m (NeZero.pos n)
        have hsum_n : m + (n - m % n) = n * (m / n + 1) := by
          calc
            m + (n - m % n) = (n * (m / n) + m % n) + (n - m % n) := by rw [hm_div]
            _ = n * (m / n) + (m % n + (n - m % n)) := by ring
            _ = n * (m / n) + n := by rw [Nat.add_sub_cancel' hm_lt.le]
            _ = n * (m / n + 1) := by ring
        rw [hsum_n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
      · intro j _ hj
        have hne0 : (((((TauCeti.cyclicShiftPerm n) ^ ((i : ℕ) + m)).symm j) : Fin n) : ℕ) ≠ 0 := by
          intro h0
          apply hj
          have heq0 : ((TauCeti.cyclicShiftPerm n) ^ ((i : ℕ) + m)).symm j = zeroFin :=
            Fin.ext h0
          exact (Equiv.symm_apply_eq _).mp heq0
        simp [hne0]
      · intro h; exact absurd (Finset.mem_univ target) h
  have hterm1 :
      (∑ x : Fin n,
        ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
          (Ideal.Quotient.mk _ (X ^ (i : ℕ) * Q₁)) x) *
        ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
          (Ideal.Quotient.mk _ P₂) x)) =
      ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
        (Ideal.Quotient.mk _ P₂ * polyInvQuot n (Ideal.Quotient.mk _ Q₁))) i := by
    calc
      _ = ∑ j : Fin n,
            ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
              (Ideal.Quotient.mk _ P₂) j) *
            ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
              (Ideal.Quotient.mk _ (X ^ (i : ℕ) * Q₁)) j) :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = _ := hsingle_term P₂ Q₁
  rw [Finset.sum_sub_distrib, hterm1, hsingle_term P₁ Q₂]
  simp only [map_sub, Pi.sub_apply]

/-- **Theorem 4.2**: Let
`C = ⟨g₁(X) + ω g₂(X), h(X)⟩_{(ZMod p)[X]}` (`g₁, g₂, h : PolyQuot (ZMod p) n`).
Then `C` is symplectic self-orthogonal (`C ≤ polySympDual C`) if and only if
1. `g₂ * polyInvQuot n h = 0`, and
2. `g₁ * polyInvQuot n g₂ = g₂ * polyInvQuot n g₁`. -/
theorem selfOrthogonal_iff_polyInv {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] {n : ℕ} [NeZero n]
    (g₁ g₂ h : PolyQuot (ZMod p) n) :
    let lift : PolyQuot (ZMod p) n →+* PolyQuot F n :=
      Ideal.Quotient.lift (Ideal.span {X ^ n - 1})
        ((Ideal.Quotient.mk (Ideal.span {X ^ n - 1})).comp
          (Polynomial.mapRingHom (algebraMap (ZMod p) F))) (by
          intro P hP
          rw [Ideal.mem_span_singleton] at hP
          rcases hP with ⟨Q, rfl⟩
          simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_mul,
            Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
    let c₁ := lift g₁ + mkPolyQuot n (Polynomial.C ω) * lift g₂
    let c₂ := lift h
    let C : Submodule (ZMod p)[X] (PolyQuot F n) := fpSpan (p := p) c₁ ⊔ fpSpan (p := p) c₂
    C ≤ polySympDual (p := p) (F := F) (ω := ω) C ↔
      g₂ * polyInvQuot n h = 0 ∧ g₁ * polyInvQuot n g₂ = g₂ * polyInvQuot n g₁ := by
  intro lift c₁ c₂ C
  have halt : ∀ x : PolyQuot F n, polySympForm p F ω n x x = 0 :=
    fun x ↦ isAlt_symplecticForm p F ω n _
  have hskew : ∀ x y : PolyQuot F n,
      polySympForm p F ω n x y = -polySympForm p F ω n y x :=
    fun x y ↦ symplecticForm_neg_symm p F ω n _ _
  have h_eq_zero_iff : ∀ u : PolyQuot (ZMod p) n,
      (∀ i : Fin n, ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm u) i = 0) ↔ u = 0 := by
    intro u
    constructor
    · intro h
      have hvec : (TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm u = 0 := funext h
      exact (TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm.injective
        (hvec.trans (map_zero _).symm)
    · rintro rfl i; simp
  have hc₂_repr : c₂ = lift h + mkPolyQuot n (Polynomial.C ω) * lift 0 := by
    simp [c₂]
  have h11 : (∀ i : Fin n, polySympForm p F ω n c₁ (mkPolyQuot n (X ^ (i : ℕ)) * c₁) = 0) ↔
      g₁ * polyInvQuot n g₂ = g₂ * polyInvQuot n g₁ := by
    have hc : ∀ i : Fin n,
        polySympForm p F ω n c₁ (mkPolyQuot n (X ^ (i : ℕ)) * c₁) =
          ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
            (g₂ * polyInvQuot n g₁ - g₁ * polyInvQuot n g₂)) i :=
      fun i ↦ polySympForm_mul_X_pow_eq_coeff (p := p) (F := F) (ω := ω) g₁ g₂ g₁ g₂ i
    simp_rw [hc, h_eq_zero_iff, sub_eq_zero, eq_comm]
  have h12 : (∀ i : Fin n, polySympForm p F ω n c₁ (mkPolyQuot n (X ^ (i : ℕ)) * c₂) = 0) ↔
      g₂ * polyInvQuot n h = 0 := by
    have hc : ∀ i : Fin n,
        polySympForm p F ω n c₁ (mkPolyQuot n (X ^ (i : ℕ)) * c₂) =
          ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
            (g₂ * polyInvQuot n h)) i := by
      intro i
      rw [hc₂_repr]
      have h0 := polySympForm_mul_X_pow_eq_coeff (p := p) (F := F) (ω := ω) g₁ g₂ h 0 i
      change polySympForm p F ω n c₁
          (mkPolyQuot n (X ^ (i : ℕ)) * (lift h + mkPolyQuot n (Polynomial.C ω) * lift 0)) =
        ((TauCeti.cyclicQuotLinearEquiv (ZMod p) n).symm
          (g₂ * polyInvQuot n h - g₁ * polyInvQuot n 0)) i at h0
      simpa using h0
    simp_rw [hc, h_eq_zero_iff]
  have h22 : ∀ i : Fin n, polySympForm p F ω n c₂ (mkPolyQuot n (X ^ (i : ℕ)) * c₂) = 0 := by
    intro i
    rw [hc₂_repr, polySympForm_mul_X_pow_eq_coeff (p := p) (F := F) (ω := ω) h 0 h 0 i]
    simp
  have hshift_mem : ∀ (x : PolyQuot F n) (i : Fin n),
      mkPolyQuot n (X ^ (i : ℕ)) * x ∈ fpSpan (p := p) x := by
    intro x i
    refine mem_fpSpan_iff''.mpr ⟨(X ^ (i : ℕ) : (ZMod p)[X]), ?_⟩
    simp [zmodPoly_smul_def, mkPolyQuot_apply]
  have hmk_X_mod : ∀ m : ℕ, mkPolyQuot n (X ^ m : F[X]) = mkPolyQuot n (X ^ (m % n)) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, map_mul, map_pow,
      mkPolyQuot_X_pow_self, one_pow, one_mul]
  constructor
  · intro hso
    refine ⟨h12.mp fun i ↦ ?_, h11.mp fun i ↦ ?_⟩
    · exact hso (Submodule.mem_sup_right (hshift_mem c₂ i)) c₁
        (Submodule.mem_sup_left (mem_fpSpan_iff''.mpr ⟨1, one_smul _ _⟩))
    · exact hso (Submodule.mem_sup_left (hshift_mem c₁ i)) c₁
        (Submodule.mem_sup_left (mem_fpSpan_iff''.mpr ⟨1, one_smul _ _⟩))
  · rintro ⟨h_gh, h_gg⟩
    have hmon_smul : ∀ (m : ℕ) (a : ZMod p) (x : PolyQuot F n),
        (Polynomial.monomial m a : (ZMod p)[X]) • x = a • (mkPolyQuot n (X ^ m) * x) := by
      intro m a x
      obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [← Polynomial.C_mul_X_pow_eq_monomial, zmodPoly_smul_def, mkPolyQuot_apply,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        ← map_mul, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply (ZMod p) F F[X], ← Algebra.smul_def, smul_mul_assoc]
      exact map_smul
        (Ideal.Quotient.mkₐ (ZMod p) (Ideal.span ({X ^ n - 1} : Set F[X]))) a (X ^ m * Q)
    have hc₁_dual : c₁ ∈ polySympDual (ω := ω) C := by
      rw [mem_polySympDual_iff]
      intro y hy
      rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      rw [map_add (polySympForm p F ω n) y₁ y₂, LinearMap.add_apply]
      have hy₁_0 : polySympForm p F ω n y₁ c₁ = 0 := by
        rcases mem_fpSpan_iff''.mp hy₁ with ⟨Q, rfl⟩
        have hmem_Q : Q • c₁ ∈ polySympDual (ω := ω) (fpSpan (p := p) c₁) := by
          refine (polySympDual (ω := ω) (fpSpan (p := p) c₁)).smul_mem Q ?_
          rw [mem_polySympDual_iff]
          intro z hz
          rcases mem_fpSpan_iff''.mp hz with ⟨R, rfl⟩
          clear hz
          induction R using Polynomial.induction_on' with
          | add P₁ P₂ ih₁ ih₂ =>
            rw [add_smul, map_add (polySympForm p F ω n) _ _, LinearMap.add_apply, ih₁, ih₂,
              add_zero]
          | monomial m a =>
            rw [hmon_smul, map_smul, LinearMap.smul_apply, hmk_X_mod m, hskew,
              h11.mpr h_gg ⟨m % n, Nat.mod_lt m (NeZero.pos n)⟩, neg_zero, smul_zero]
        rw [hskew]
        exact neg_eq_zero.mpr (hmem_Q c₁ (mem_fpSpan_iff''.mpr ⟨1, one_smul _ _⟩))
      have hy₂_0 : polySympForm p F ω n y₂ c₁ = 0 := by
        rcases mem_fpSpan_iff''.mp hy₂ with ⟨Q, rfl⟩
        have hmem_Q : Q • c₂ ∈ polySympDual (ω := ω) (fpSpan (p := p) c₁) := by
          refine (polySympDual (ω := ω) (fpSpan (p := p) c₁)).smul_mem Q ?_
          rw [mem_polySympDual_iff]
          intro z hz
          rcases mem_fpSpan_iff''.mp hz with ⟨R, rfl⟩
          clear hz
          induction R using Polynomial.induction_on' with
          | add P₁ P₂ ih₁ ih₂ =>
            rw [add_smul, map_add (polySympForm p F ω n) _ _, LinearMap.add_apply, ih₁, ih₂,
              add_zero]
          | monomial m a =>
            rw [hmon_smul, map_smul, LinearMap.smul_apply, hmk_X_mod m]
            have hinv_shift : polySympForm p F ω n
                (mkPolyQuot n (X ^ (m % n)) * c₁) c₂ =
                polySympForm p F ω n c₁
                  (mkPolyQuot n (X ^ ((n - m % n) % n)) * c₂) := by
              have h1 : mkPolyQuot n (X ^ ((n - m % n) % n)) *
                  (mkPolyQuot n (X ^ (m % n)) * c₁) = c₁ := by
                rw [← mul_assoc, ← map_mul, ← pow_add]
                have hexp : ((n - m % n) % n + m % n) % n = 0 := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  have hn_pos : 0 < n := NeZero.pos n
                  have hm_lt : m % n < n := Nat.mod_lt m hn_pos
                  have hsum : n - m % n + m % n = n := by omega
                  rw [hsum, Nat.mod_self]
                conv_lhs => rw [← Nat.div_add_mod ((n - m % n) % n + m % n) n, pow_add,
                  pow_mul, map_mul, map_pow, mkPolyQuot_X_pow_self, one_pow, one_mul, hexp,
                  pow_zero, map_one, one_mul]
              have hshift_eq : ∀ (k : ℕ) (x y : PolyQuot F n),
                  polySympForm p F ω n (mkPolyQuot n (X ^ k) * x) (mkPolyQuot n (X ^ k) * y) =
                    polySympForm p F ω n x y := by
                intro k
                induction k with
                | zero => intro x y; simp [mkPolyQuot_apply]
                | succ k ih =>
                  intro x y
                  have hstep : ∀ z : PolyQuot F n,
                      mkPolyQuot n (X ^ (k + 1)) * z =
                        mkPolyQuot n X * (mkPolyQuot n (X ^ k) * z) := by
                    intro z; simp [mkPolyQuot_apply, pow_succ', map_mul, mul_assoc]
                  have hsh : ∀ z : PolyQuot F n,
                      (TauCeti.cyclicQuotLinearEquiv F n).symm (mkPolyQuot n X * z) =
                        TauCeti.cyclicShift F n ((TauCeti.cyclicQuotLinearEquiv F n).symm z) := by
                    intro z
                    apply (TauCeti.cyclicQuotLinearEquiv F n).injective
                    rw [LinearEquiv.apply_symm_apply, TauCeti.cyclicQuotLinearEquiv_cyclicShift,
                      LinearEquiv.apply_symm_apply]
                    rfl
                  rw [hstep, hstep, polySympForm_apply, hsh, hsh,
                    symplecticForm_cyclicShift p F ω n _ _, ← polySympForm_apply, ih]
              rw [← hshift_eq ((n - m % n) % n) (mkPolyQuot n (X ^ (m % n)) * c₁) c₂, h1]
            rw [hinv_shift,
              h12.mpr h_gh ⟨(n - m % n) % n, Nat.mod_lt _ (NeZero.pos n)⟩, smul_zero]
        rw [hskew]
        exact neg_eq_zero.mpr (hmem_Q c₁ (mem_fpSpan_iff''.mpr ⟨1, one_smul _ _⟩))
      rw [hy₁_0, hy₂_0, add_zero]
    have hc₂_dual : c₂ ∈ polySympDual (ω := ω) C := by
      rw [mem_polySympDual_iff]
      intro y hy
      rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      rw [map_add (polySympForm p F ω n) y₁ y₂, LinearMap.add_apply]
      have hy₁_0 : polySympForm p F ω n y₁ c₂ = 0 := by
        rcases mem_fpSpan_iff''.mp hy₁ with ⟨Q, rfl⟩
        have hmem_Q : Q • c₁ ∈ polySympDual (ω := ω) (fpSpan (p := p) c₂) := by
          refine (polySympDual (ω := ω) (fpSpan (p := p) c₂)).smul_mem Q ?_
          rw [mem_polySympDual_iff]
          intro z hz
          rcases mem_fpSpan_iff''.mp hz with ⟨R, rfl⟩
          clear hz
          induction R using Polynomial.induction_on' with
          | add P₁ P₂ ih₁ ih₂ =>
            rw [add_smul, map_add (polySympForm p F ω n) _ _, LinearMap.add_apply, ih₁, ih₂,
              add_zero]
          | monomial m a =>
            rw [hmon_smul, map_smul, LinearMap.smul_apply, hmk_X_mod m, hskew,
              h12.mpr h_gh ⟨m % n, Nat.mod_lt m (NeZero.pos n)⟩, neg_zero, smul_zero]
        rw [hskew]
        exact neg_eq_zero.mpr (hmem_Q c₂ (mem_fpSpan_iff''.mpr ⟨1, one_smul _ _⟩))
      have hy₂_0 : polySympForm p F ω n y₂ c₂ = 0 := by
        rcases mem_fpSpan_iff''.mp hy₂ with ⟨Q, rfl⟩
        have hmem_Q : Q • c₂ ∈ polySympDual (ω := ω) (fpSpan (p := p) c₂) := by
          refine (polySympDual (ω := ω) (fpSpan (p := p) c₂)).smul_mem Q ?_
          rw [mem_polySympDual_iff]
          intro z hz
          rcases mem_fpSpan_iff''.mp hz with ⟨R, rfl⟩
          clear hz
          induction R using Polynomial.induction_on' with
          | add P₁ P₂ ih₁ ih₂ =>
            rw [add_smul, map_add (polySympForm p F ω n) _ _, LinearMap.add_apply, ih₁, ih₂,
              add_zero]
          | monomial m a =>
            rw [hmon_smul, map_smul, LinearMap.smul_apply, hmk_X_mod m, hskew,
              h22 ⟨m % n, Nat.mod_lt m (NeZero.pos n)⟩, neg_zero, smul_zero]
        rw [hskew]
        exact neg_eq_zero.mpr (hmem_Q c₂ (mem_fpSpan_iff''.mpr ⟨1, one_smul _ _⟩))
      rw [hy₁_0, hy₂_0, add_zero]
    refine sup_le ?_ ?_
    · intro y hy; rcases mem_fpSpan_iff''.mp hy with ⟨Q, rfl⟩
      exact (polySympDual (ω := ω) C).smul_mem Q hc₁_dual
    · intro y hy; rcases mem_fpSpan_iff''.mp hy with ⟨Q, rfl⟩
      exact (polySympDual (ω := ω) C).smul_mem Q hc₂_dual

end PolySymplecticForm

end Papers.arxiv_2301_00753
