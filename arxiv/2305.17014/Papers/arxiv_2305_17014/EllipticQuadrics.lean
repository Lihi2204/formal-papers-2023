module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Porupsánszki, "On edge-girth-regular
   graphs: lower bounds and new families", arXiv:2305.17014, https://arxiv.org/abs/2305.17014.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.Norm.Defs

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pencils of Elliptic Quadrics in $\mathrm{PG}(3, q)$

This module formalizes relative-norm elliptic quadrics over degree-$2$ finite field towers and
constructs a pencil of $q + 1$ pairwise disjoint elliptic quadrics covering $\mathrm{PG}(3, F)$,
together with their ovoid properties ($q^2 + 1$ points, no three collinear points, and unique
tangent planes), under standard Lean axioms.

## Main declarations

- Relative-norm quadrics: `relNormQuadMap`, `polar_relNormQuadMap_nondegenerate`,
  `eq_point_of_quad_and_polar_zero`, `ncard_quadricZero_of_relNorm`,
  `finrank_span_pair_of_linearIndependent`.
- Elliptic pencil: `pencilQuad₀`, `pencilQuad₁`, `linearIndependent_pencilQuad`, `pencilQuadForm`,
  `ellipticPencilQuadric`, `pencilIndex`, `pairwise_disjoint_ellipticPencilQuadric`,
  `iUnion_ellipticPencilQuadric`, `ncard_ellipticPencilQuadric`,
  `no_three_collinear_ellipticPencilQuadric`, `tangentSubspace`,
  `inter_tangentSubspace_eq_singleton`, `eq_tangentSubspace_of_inter_eq_singleton`.

## Source correspondence

Corresponds to `main.tex`:
- Theorem 2.10 (lines 133–136): `linearIndependent_pencilQuad`, `ellipticPencilQuadric`,
  `card_pencilParam`, `pairwise_disjoint_ellipticPencilQuadric`, `iUnion_ellipticPencilQuadric`,
  `ncard_ellipticPencilQuadric`, `no_three_collinear_ellipticPencilQuadric`, `tangentSubspace`,
  `inter_tangentSubspace_eq_singleton`, `eq_tangentSubspace_of_inter_eq_singleton`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset LinearAlgebra.Projectivization
open Function

namespace Papers.arxiv_2305_17014

/-! ### 1. Linear-Functional, Projective-Subspace, and Relative-Norm Quadric Foundations -/

section RelNormQuadrics

/-- Any nonzero linear functional into a field is surjective. -/
lemma surjective_linearFunctional_of_ne_zero {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {f : V →ₗ[F] F} {v₀ : V} (hv₀ : f v₀ ≠ 0) : Function.Surjective f := fun c ↦
  ⟨(c * (f v₀)⁻¹) • v₀, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀, mul_one]⟩

/-- The kernel of any nonzero linear functional on a finite-dimensional vector space has
codimension $1$. -/
lemma finrank_ker_linearFunctional {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {f : V →ₗ[F] F} {v₀ : V} (hv₀ : f v₀ ≠ 0) :
    Module.finrank F (LinearMap.ker f) + 1 = Module.finrank F V := by
  have hr := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr (surjective_linearFunctional_of_ne_zero hv₀), finrank_top,
    Module.finrank_self, add_comm] at hr; exact hr

/-- If `ker f ≤ ker g` for linear functionals with `f v₀ ≠ 0`, then `g` is a scalar multiple of
`f`. -/
lemma eq_smul_of_ker_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {f g : V →ₗ[F] F} {v₀ : V} (hv₀ : f v₀ ≠ 0) (hle : LinearMap.ker f ≤ LinearMap.ker g) :
    g = (g v₀ * (f v₀)⁻¹) • f := by
  ext x
  have hgker := hle (by rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc,
    inv_mul_cancel₀ hv₀, mul_one, sub_self] : x - (f x * (f v₀)⁻¹) • v₀ ∈ LinearMap.ker f)
  rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hgker
  rw [LinearMap.smul_apply, smul_eq_mul, hgker]; ring

/-- Equivalence between projective points of $V$ lying in a submodule $W$ and $\mathbb{P}_F W$. -/
noncomputable def pointsInSubmoduleEquiv {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (W : Submodule F V) : {p : ℙ F V // p.submodule ≤ W} ≃ ℙ F W where
  toFun p := Projectivization.mk F ⟨p.1.rep,
    (p.1.submodule_eq ▸ Submodule.span_singleton_le_iff_mem _ _).mp p.2⟩
    (fun h ↦ p.1.rep_ne_zero (congrArg Subtype.val h))
  invFun q := ⟨Projectivization.map W.subtype W.injective_subtype q, by
    induction q using Projectivization.ind with | h w hw =>
    rw [Projectivization.map_mk, Projectivization.submodule_mk,
      Submodule.span_singleton_le_iff_mem]; exact w.2⟩
  left_inv p := by ext1; exact p.1.mk_rep
  right_inv q := by
    induction q using Projectivization.ind with | h w hw =>
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (w : V) (W.injective_subtype.ne hw)
    rw [Projectivization.mk_eq_mk_iff]; exact ⟨a, Subtype.ext ha⟩

/-- Bijection between projective spaces induced by a linear equivalence. -/
noncomputable def projectivizationEquivOfLinearEquiv {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] (Φ : V ≃ₗ[F] W) :
    ℙ F V ≃ ℙ F W where
  toFun := Projectivization.map Φ.toLinearMap Φ.injective
  invFun := Projectivization.map Φ.symm.toLinearMap Φ.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with | h v hv =>
    rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by simp⟩
  right_inv q := by
    induction q using Projectivization.ind with | h w hw =>
    rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by simp⟩

/-- Evaluation of `projectivizationEquivOfLinearEquiv`. -/
@[simp]
lemma projectivizationEquivOfLinearEquiv_apply {F V W : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] (Φ : V ≃ₗ[F] W) (p : ℙ F V) :
    projectivizationEquivOfLinearEquiv Φ p = Projectivization.map Φ.toLinearMap Φ.injective p := by
  unfold projectivizationEquivOfLinearEquiv; rfl

private lemma algebraMap_norm_deg2 {K E : Type*} [Field K] [Field E] [Finite E] [Algebra K E]
    (hdim : Module.finrank K E = 2) (x : E) :
    algebraMap K E (Algebra.norm K x) = x * x ^ Nat.card K := by
  rw [FiniteField.algebraMap_norm_eq_prod_pow K E x, hdim, Finset.prod_range_succ,
    Finset.prod_range_one, pow_zero, pow_one, pow_one]

private lemma algebraMap_polar_norm_deg2 {K E : Type*} [Field K] [Field E] [Finite E]
    [Algebra K E] (hdim : Module.finrank K E = 2) (x y : E) :
    algebraMap K E (QuadraticMap.polar (Algebra.norm K) x y) =
      x * y ^ Nat.card K + x ^ Nat.card K * y := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K E).injective
  let σ : E ≃ₐ[K] E := have _ := Fintype.ofFinite K; FiniteField.frobeniusAlgEquivOfAlgebraic K E
  have hσ : ∀ z : E, σ z = z ^ Nat.card K := fun z ↦ by simp [σ, ← Nat.card_eq_fintype_card]
  rw [QuadraticMap.polar, map_sub, map_sub, algebraMap_norm_deg2 hdim, algebraMap_norm_deg2 hdim,
    algebraMap_norm_deg2 hdim, ← hσ (x + y), map_add σ, hσ, hσ]; ring

private lemma algebraNorm_base_smul {F K E : Type*} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    (hKE : Module.finrank K E = 2) (a : F) (x : E) :
    Algebra.norm K (a • x) = (a * a) • Algebra.norm K x := by
  rw [← IsScalarTower.algebraMap_smul K a x, Algebra.smul_def, map_mul,
    Algebra.norm_algebraMap, hKE, sq, ← map_mul, Algebra.smul_def]

/-- Relative field norm `Algebra.norm K : E → K` packaged as a `K`-quadratic map for a degree-$2$
extension of finite fields `E / K`. -/
noncomputable def relNormQuadMap (K E : Type*) [Field K] [Field E] [Finite E]
    [Algebra K E] (hdim : Module.finrank K E = 2) : QuadraticMap K E K :=
  have _ : Finite K := Finite.of_injective _ (algebraMap K E).injective
  QuadraticMap.ofPolar (Algebra.norm K)
    (fun a x ↦ by rw [Algebra.smul_def, smul_eq_mul, map_mul, Algebra.norm_algebraMap, hdim, sq])
    (fun x x' y ↦ (algebraMap K E).injective <| by
      let σ : E ≃ₐ[K] E :=
        have _ := Fintype.ofFinite K; FiniteField.frobeniusAlgEquivOfAlgebraic K E
      have hσ : ∀ z : E, σ z = z ^ Nat.card K := fun z ↦ by simp [σ, ← Nat.card_eq_fintype_card]
      rw [map_add, algebraMap_polar_norm_deg2 hdim, algebraMap_polar_norm_deg2 hdim,
        algebraMap_polar_norm_deg2 hdim, ← hσ (x + x'), map_add σ, hσ, hσ]; ring)
    (fun a x y ↦ (algebraMap K E).injective <| by
      have ha_pow : (algebraMap K E a) ^ Nat.card K = algebraMap K E a := by
        let _ := Fintype.ofFinite K
        rw [← map_pow, ← Fintype.card_eq_nat_card, FiniteField.pow_card]
      rw [Algebra.smul_def a x, smul_eq_mul, map_mul, algebraMap_polar_norm_deg2 hdim,
        algebraMap_polar_norm_deg2 hdim, mul_pow, ha_pow]; ring)

/-- Unapplied characterization of `relNormQuadMap` as a function. -/
lemma relNormQuadMap_coe {K E : Type*} [Field K] [Field E] [Finite E] [Algebra K E]
    (hdim : Module.finrank K E = 2) : (relNormQuadMap K E hdim : E → K) = Algebra.norm K := by
  unfold relNormQuadMap; rfl

/-- Evaluation of `relNormQuadMap` at an element of `E`. -/
@[simp, grind =]
lemma relNormQuadMap_apply {K E : Type*} [Field K] [Field E] [Finite E] [Algebra K E]
    (hdim : Module.finrank K E = 2) (x : E) : relNormQuadMap K E hdim x = Algebra.norm K x := by
  unfold relNormQuadMap; rfl

/-- Explicit Frobenius formula for the polar form of `relNormQuadMap`. -/
lemma algebraMap_polar_relNormQuadMap {K E : Type*} [Field K] [Field E] [Finite E]
    [Algebra K E] (hdim : Module.finrank K E = 2) (x y : E) :
    algebraMap K E (QuadraticMap.polar (relNormQuadMap K E hdim) x y) =
      x * y ^ Nat.card K + x ^ Nat.card K * y := algebraMap_polar_norm_deg2 hdim x y

/-- Nondegeneracy of the polar bilinear form of `relNormQuadMap` in arbitrary characteristic. -/
lemma polar_relNormQuadMap_nondegenerate {K E : Type*} [Field K] [Field E] [Finite E]
    [Algebra K E] (hdim : Module.finrank K E = 2) {x : E} (hx : x ≠ 0) :
    ∃ y : E, QuadraticMap.polar (relNormQuadMap K E hdim) x y ≠ 0 := by
  by_contra hall; push Not at hall
  have _ : Finite K := Finite.of_injective _ (algebraMap K E).injective
  have halg : ∀ y : E, x * y ^ Nat.card K + x ^ Nat.card K * y = 0 := fun y ↦ by
    rw [← algebraMap_polar_relNormQuadMap hdim x y, hall y, map_zero]
  have hx_pow : x ^ Nat.card K = -x := eq_neg_of_add_eq_zero_right (by simpa using halg 1)
  have hfix : ∀ y : E, y ^ Nat.card K = y := fun y ↦ sub_eq_zero.mp <| (mul_eq_zero.mp
    (by have := halg y; rw [hx_pow] at this; linear_combination this :
      x * (y ^ Nat.card K - y) = 0)).resolve_left hx
  let _ := Fintype.ofFinite K
  have hσ_one : FiniteField.frobeniusAlgEquivOfAlgebraic K E = 1 := by
    ext y; simpa [← Nat.card_eq_fintype_card] using hfix y
  have hcard_gal : Nat.card (E ≃ₐ[K] E) = 2 := (IsGalois.card_aut_eq_finrank K E).trans hdim
  have _ : Subsingleton (E ≃ₐ[K] E) := ⟨fun g₁ g₂ ↦ by
    obtain ⟨_, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).2 g₁
    obtain ⟨_, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K E).2 g₂
    simp [hσ_one]⟩
  have hcard_one : Nat.card (E ≃ₐ[K] E) = 1 := Nat.card_unique; omega

private lemma mem_base_of_pow_card_eq {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] {w : E} (hw : w ^ Fintype.card F = w) : w ∈ Set.range (algebraMap F E) := by
  classical
  let _ := Fintype.ofFinite E; let P : Polynomial E := Polynomial.X ^ Fintype.card F - .X
  have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card
  have heq : (Finset.univ.image (algebraMap F E)).val = P.roots := Multiset.eq_of_le_of_card_le
    ((Multiset.le_iff_subset (Finset.nodup _)).mpr fun z hz ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
      simp [P, hP_ne, ← map_pow, FiniteField.pow_card])
    (by rw [Finset.card_val, (Finset.card_image_of_injective _
          (algebraMap F E).injective).trans Finset.card_univ]
        exact (Polynomial.card_roots' P).trans
          (Polynomial.natDegree_X_pow_sub_X Fintype.one_lt_card).le)
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (heq ▸ (by simp [P, hP_ne, hw] : w ∈ P.roots))
  exact ⟨a, ha⟩

private lemma mem_base_of_trace_and_norm_mem {F K E : Type*} [Field F] [Field K]
    [Field E] [Finite E] [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    (hFK : Module.finrank F K = 2) (hKE : Module.finrank K E = 2) {w : E}
    (htr : QuadraticMap.polar (relNormQuadMap K E hKE) 1 w ∈ Set.range (algebraMap F K))
    (hnm : Algebra.norm K w ∈ Set.range (algebraMap F K)) : w ∈ Set.range (algebraMap F E) := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K E).injective
  have _ : Finite F := Finite.of_injective _ (algebraMap F K).injective
  let _ := Fintype.ofFinite F; let _ := Fintype.ofFinite E; set q := Fintype.card F
  have hcardK : Nat.card K = q ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := K), hFK, Nat.card_eq_fintype_card]
  obtain ⟨t, ht⟩ := htr; obtain ⟨n, hn⟩ := hnm
  have hsum : w + w ^ (q ^ 2) = algebraMap F E t := by
    have hp := algebraMap_polar_relNormQuadMap hKE 1 w
    rw [← ht, ← IsScalarTower.algebraMap_apply F K E, hcardK, one_mul, one_pow] at hp
    simpa [add_comm] using hp.symm
  have hprod : w * w ^ (q ^ 2) = algebraMap F E n := by
    have hp := algebraMap_norm_deg2 hKE w
    rw [← hn, ← IsScalarTower.algebraMap_apply F K E, hcardK] at hp; exact hp.symm
  let τ : E ≃ₐ[F] E := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  by_cases hwK : w ^ (q ^ 2) = w
  · obtain ⟨w₀, rfl⟩ : w ∈ Set.range (algebraMap K E) :=
      let _ := Fintype.ofFinite K
      mem_base_of_pow_card_eq (by rwa [← Nat.card_eq_fintype_card, hcardK])
    have htr_K : w₀ + w₀ = algebraMap F K t := (algebraMap K E).injective
      (by rw [← IsScalarTower.algebraMap_apply F K E t, ← hsum, map_add, hwK])
    have hnm_K : w₀ ^ 2 = algebraMap F K n := (algebraMap K E).injective
      (by rw [← IsScalarTower.algebraMap_apply F K E n, ← hprod, sq, map_mul, hwK])
    by_cases htwo : (2 : F) = 0
    · have h2K : (2 : K) = 0 := by rw [← map_ofNat (algebraMap F K) 2, htwo, map_zero]
      have hsq_fix : (w₀ ^ 2) ^ q = w₀ ^ 2 := by rw [hnm_K, ← map_pow, FiniteField.pow_card]
      obtain ⟨a, ha⟩ := mem_base_of_pow_card_eq (sub_eq_zero.mp (sq_eq_zero_iff.mp (by
        calc (w₀ ^ q - w₀) ^ 2 = (w₀ ^ 2) ^ q - 2 * w₀ ^ q * w₀ + w₀ ^ 2 := by
              rw [← pow_mul, mul_comm 2 q, pow_mul]; ring
          _ = 2 * w₀ ^ 2 - 2 * w₀ ^ q * w₀ := by rw [hsq_fix]; ring
          _ = 0 := by rw [h2K]; ring)))
      exact ⟨a, by rw [IsScalarTower.algebraMap_apply F K E a, ha]⟩
    · have htwoK : (2 : K) ≠ 0 := fun h ↦
        htwo ((algebraMap F K).injective (by rw [map_ofNat, map_zero]; exact h))
      exact ⟨t * 2⁻¹, by rw [show w₀ = algebraMap F K (t * 2⁻¹) from mul_left_cancel₀ htwoK <| by
        rw [two_mul, htr_K, map_mul, map_inv₀, map_ofNat, ← mul_assoc,
          mul_comm (2 : K) (algebraMap F K t), mul_assoc, mul_inv_cancel₀ htwoK, mul_one],
        IsScalarTower.algebraMap_apply F K E]⟩
  · have hquad : (w ^ q - w) * (w ^ q - w ^ (q ^ 2)) = 0 := by
      have hτ := congrArg τ (by rw [← hsum, ← hprod]; ring :
        w ^ 2 - algebraMap F E t * w + algebraMap F E n = 0)
      rw [map_zero, map_add, map_sub, map_pow, map_mul,
        AlgEquiv.commutes, AlgEquiv.commutes] at hτ
      change (w ^ q) ^ 2 - algebraMap F E t * w ^ q + algebraMap F E n = 0 at hτ
      calc (w ^ q - w) * (w ^ q - w ^ (q ^ 2))
          = (w ^ q) ^ 2 - (w + w ^ (q ^ 2)) * w ^ q + w * w ^ (q ^ 2) := by ring
        _ = (w ^ q) ^ 2 - algebraMap F E t * w ^ q + algebraMap F E n := by rw [hsum, hprod]
        _ = 0 := hτ
    rcases mul_eq_zero.mp hquad with h1 | h2
    · exact mem_base_of_pow_card_eq (sub_eq_zero.mp h1)
    · have h1 : w ^ q = w := (τ.injective (by
        change w ^ q = (w ^ q) ^ q; rw [← pow_mul, ← sq]; exact (sub_eq_zero.mp h2))).symm
      exact absurd (by rw [sq, pow_mul, h1, h1]) hwK

/-- Key elliptic anisotropy property: if two nonzero vectors `u, v : E` lie on the quadric
`ℓ (Algebra.norm K ·) = 0` and are orthogonal with respect to its polar form, then they define the
same projective point in `ℙ F E`. -/
lemma eq_point_of_quad_and_polar_zero {F K E : Type*} [Field F] [Field K]
    [Field E] [Finite E] [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    (hFK : Module.finrank F K = 2) (hKE : Module.finrank K E = 2)
    {ℓ : K →ₗ[F] F} (hℓ : ℓ ≠ 0) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (hQu : ℓ (Algebra.norm K u) = 0) (hQv : ℓ (Algebra.norm K v) = 0)
    (hpol : ℓ (QuadraticMap.polar (relNormQuadMap K E hKE) u v) = 0) :
    Projectivization.mk F u hu = Projectivization.mk F v hv := by
  have _ : FiniteDimensional F K := Module.finite_of_finrank_pos (by omega)
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : K, ℓ z₁ ≠ 0 := by
    by_contra h; push Not at h; exact hℓ (LinearMap.ext h)
  have hker_dim : Module.finrank F (LinearMap.ker ℓ) = 1 := by
    have hk := finrank_ker_linearFunctional hz₁; rw [hFK] at hk; omega
  set z₀ : K := Algebra.norm K u; have hz₀_ne : z₀ ≠ 0 := mt Algebra.norm_eq_zero_iff.mp hu
  have hspan_eq : (F ∙ z₀) = LinearMap.ker ℓ := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hQu)
    ((finrank_span_singleton hz₀_ne).trans hker_dim.symm)
  have hmem_F : ∀ y : K, ℓ (z₀ * y) = 0 → y ∈ Set.range (algebraMap F K) := fun y hy ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      ((hspan_eq.symm ▸ (hy : z₀ * y ∈ LinearMap.ker ℓ) : z₀ * y ∈ F ∙ z₀))
    rw [Algebra.smul_def, mul_comm] at hc; exact ⟨c, mul_left_cancel₀ hz₀_ne hc⟩
  have hv_eq : u * (v * u⁻¹) = v := by
    rw [mul_comm v u⁻¹, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  have hpol_uw : QuadraticMap.polar (relNormQuadMap K E hKE) u (u * (v * u⁻¹)) =
      z₀ * QuadraticMap.polar (relNormQuadMap K E hKE) 1 (v * u⁻¹) :=
    (algebraMap K E).injective <| by
      rw [map_mul, algebraMap_polar_relNormQuadMap, algebraMap_polar_relNormQuadMap,
        algebraMap_norm_deg2 hKE u, mul_pow]; ring
  obtain ⟨c, hc⟩ := mem_base_of_trace_and_norm_mem hFK hKE
    (hmem_F _ (by rw [← hpol_uw, hv_eq]; exact hpol))
    (hmem_F _ (by rw [← map_mul, hv_eq]; exact hQv))
  symm; rw [Projectivization.mk_eq_mk_iff' F v u hv hu]
  exact ⟨c, by rw [Algebra.smul_def, hc, mul_comm, hv_eq]⟩

/-- For any nonzero $F$-linear functional $\ell : K \to F$ on a degree-$2$ tower $E / K / F$ over
a finite field $F$ of cardinality $q$, the projective quadric
$\{p \in \mathbb{P}_F E \mid \ell(\mathrm{N}_{E/K}(p.\mathrm{rep})) = 0\}$ has cardinality
$q^2 + 1$. -/
lemma ncard_quadricZero_of_relNorm {F K E : Type*} [Field F] [Fintype F] [Field K]
    [Field E] [Finite E] [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    (hFK : Module.finrank F K = 2) (hKE : Module.finrank K E = 2)
    {ℓ : K →ₗ[F] F} (hℓ : ℓ ≠ 0) :
    {p : ℙ F E | ℓ (Algebra.norm K p.rep) = 0}.ncard = Fintype.card F ^ 2 + 1 := by
  classical
  have _ : Finite K := Finite.of_injective _ (algebraMap K E).injective
  have _ : FiniteDimensional F K := Module.finite_of_finrank_pos (by omega)
  let _ := Fintype.ofFinite K; let _ := Fintype.ofFinite E; set q := Fintype.card F
  have hq_gt : 1 < q := Fintype.one_lt_card
  set Z : Set (ℙ F E) := {p : ℙ F E | ℓ (Algebra.norm K p.rep) = 0}
  let Z_vec := {x : E // x ≠ 0 ∧ ℓ (Algebra.norm K x) = 0}
  let e_proj : (Z × Fˣ) ≃ Z_vec :=
    ⟨fun ⟨p, c⟩ ↦ ⟨(c : F) • p.1.rep, smul_ne_zero c.ne_zero p.1.rep_ne_zero,
        by rw [algebraNorm_base_smul hKE, map_smul, p.2, smul_zero]⟩,
      fun ⟨x, hx, hℓx⟩ ↦ ⟨⟨Projectivization.mk F x hx, by
          change ℓ (Algebra.norm K (Projectivization.mk F x hx).rep) = 0
          rw [← (Projectivization.exists_smul_eq_mk_rep F x hx).choose_spec,
            Units.smul_def, algebraNorm_base_smul hKE, map_smul, hℓx, smul_zero]⟩,
          (Projectivization.exists_smul_eq_mk_rep F x hx).choose⁻¹⟩,
      fun ⟨p, c⟩ ↦ by
        have hc_ne : (c : F) • p.1.rep ≠ 0 := smul_ne_zero c.ne_zero p.1.rep_ne_zero
        have hp_eq : Projectivization.mk F ((c : F) • p.1.rep) hc_ne = p.1 := by
          conv_rhs => rw [← p.1.mk_rep]
          exact (Projectivization.mk_eq_mk_iff' F _ _ hc_ne p.1.rep_ne_zero).mpr ⟨c, rfl⟩
        refine Prod.ext (Subtype.ext hp_eq) (inv_eq_of_mul_eq_one_right <| Units.ext <|
          smul_left_injective F p.1.rep_ne_zero ?_)
        set u₀ := (Projectivization.exists_smul_eq_mk_rep F ((c : F) • p.1.rep) hc_ne).choose
        have hu₀ : u₀ • ((c : F) • p.1.rep) =
            (Projectivization.mk F ((c : F) • p.1.rep) hc_ne).rep :=
          (Projectivization.exists_smul_eq_mk_rep F ((c : F) • p.1.rep) hc_ne).choose_spec
        rw [hp_eq] at hu₀
        have hu₀F : (u₀ : F) • ((c : F) • p.1.rep) = p.1.rep := by rwa [← Units.smul_def]
        dsimp only; rw [Units.val_mul, mul_smul, hu₀F, Units.val_one, one_smul],
      fun ⟨x, hx, _⟩ ↦ Subtype.ext <| by
        set u₀ := (Projectivization.exists_smul_eq_mk_rep F x hx).choose
        have hu₀ : u₀ • x = (Projectivization.mk F x hx).rep :=
          (Projectivization.exists_smul_eq_mk_rep F x hx).choose_spec
        dsimp only; change u₀⁻¹ • (Projectivization.mk F x hx).rep = x
        rw [← hu₀, inv_smul_smul]⟩
  have hZ_lhs : Nat.card Z_vec = Z.ncard * (q - 1) := by
    rw [← Nat.card_congr e_proj, Nat.card_prod, Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units]
  let φ : Eˣ →* Kˣ := Units.map (Algebra.norm K)
  have hfib_card : ∀ u : Kˣ, Nat.card {x : Eˣ // φ x = u} = Nat.card φ.ker := fun u ↦ by
    obtain ⟨x₀, rfl⟩ := FiniteField.unitsMap_norm_surjective K E u
    exact Nat.card_congr ⟨fun ⟨x, hx⟩ ↦ ⟨x₀⁻¹ * x, by simp [MonoidHom.mem_ker, φ, hx]⟩,
      fun ⟨k, hk⟩ ↦ ⟨x₀ * k, by simp [φ, MonoidHom.mem_ker.mp hk]⟩,
      fun _ ↦ Subtype.ext (mul_inv_cancel_left x₀ _),
      fun _ ↦ Subtype.ext (inv_mul_cancel_left x₀ _)⟩
  have hcardK : Fintype.card K = q ^ 2 := by rw [Module.card_eq_pow_finrank (K := F), hFK]
  have hcardE : Fintype.card E = q ^ 4 := by
    rw [Module.card_eq_pow_finrank (K := K) (V := E), hKE, hcardK]; ring
  have hker_φ : Nat.card φ.ker = q ^ 2 + 1 := by
    have hall := Nat.card_congr (Equiv.sigmaFiberEquiv φ).symm
    let _ : ∀ u : Kˣ, Fintype {x : Eˣ // φ x = u} := fun _ ↦ Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_sigma] at hall
    simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_units, hcardE, hcardK] at hall
    have hq2_gt : 1 < q ^ 2 := by nlinarith
    rw [show q ^ 4 - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) from by
      zify [hq2_gt.le, show 1 ≤ q ^ 4 by nlinarith]; ring] at hall
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q ^ 2 - 1) hall.symm
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : K, ℓ z₁ ≠ 0 := by
    by_contra h; push Not at h; exact hℓ (LinearMap.ext h)
  have hker_ℓ_units : Nat.card {u : Kˣ // ℓ (u : K) = 0} = q - 1 := by
    have hker_ℓ_dim : Module.finrank F (LinearMap.ker ℓ) = 1 := by
      have hk := finrank_ker_linearFunctional hz₁; rw [hFK] at hk; omega
    let _ := Fintype.ofFinite (LinearMap.ker ℓ)
    rw [Nat.card_congr
        (⟨fun ⟨u, hu⟩ ↦ ⟨⟨(u : K), hu⟩, fun h ↦ u.ne_zero (congrArg Subtype.val h)⟩,
          fun ⟨y, hy⟩ ↦ ⟨Units.mk0 y.1 (fun h ↦ hy (Subtype.ext h)), y.2⟩,
          fun _ ↦ Subtype.ext (Units.ext rfl), fun _ ↦ rfl⟩ :
          {u : Kˣ // ℓ (u : K) = 0} ≃ {y : LinearMap.ker ℓ // y ≠ 0}),
      Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (Finset.univ.erase (0 : LinearMap.ker ℓ)) (by simp),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker ℓ), hker_ℓ_dim, pow_one]
  have hZ_rhs : Nat.card Z_vec = (q - 1) * (q ^ 2 + 1) := by
    let fZ : Z_vec → {u : Kˣ // ℓ (u : K) = 0} := fun ⟨x, hx, hℓx⟩ ↦
      ⟨Units.mk0 (Algebra.norm K x) (mt Algebra.norm_eq_zero_iff.mp hx), hℓx⟩
    have hfibZ : ∀ u : {u : Kˣ // ℓ (u : K) = 0},
        Nat.card {x : Z_vec // fZ x = u} = Nat.card {x : Eˣ // φ x = u.1} := fun u ↦
      Nat.card_congr ⟨fun ⟨⟨x, hx, _⟩, hfx⟩ ↦ ⟨Units.mk0 x hx,
          Units.ext (congrArg (fun z : {v : Kˣ // ℓ (v : K) = 0} ↦ (z.1 : K)) hfx)⟩,
        fun ⟨x, hx⟩ ↦ ⟨⟨x, x.ne_zero, by
            change ℓ ((φ x : Kˣ) : K) = 0; rw [congrArg Units.val hx]; exact u.2⟩,
          Subtype.ext (Units.ext (by
            change Algebra.norm K (x : E) = (u.1 : K)
            exact congrArg Units.val (hx : φ x = u.1)))⟩,
        fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext (Units.ext rfl)⟩
    let _ := Fintype.ofFinite {u : Kˣ // ℓ (u : K) = 0}; let _ := Fintype.ofFinite Z_vec
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv fZ).symm, Nat.card_sigma]
    simp_rw [hfibZ, hfib_card, hker_φ, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, hker_ℓ_units]
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) (by rw [← hZ_lhs, hZ_rhs, mul_comm])

/-- The span of two linearly independent vectors has `finrank` equal to $2$. -/
lemma finrank_span_pair_of_linearIndependent {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {u v : V} (hli : LinearIndependent F ![u, v]) :
    Module.finrank F (Submodule.span F ({u, v} : Set V)) = 2 := by
  have hr : Set.range ![u, v] = {u, v} := by
    ext x; exact ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp,
      by rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩
  rw [← hr, finrank_span_eq_card hli, Fintype.card_fin]

end RelNormQuadrics

/-! ### 2. Pencil of $q + 1$ Disjoint Elliptic Quadrics Covering $\mathrm{PG}(3, F)$ -/

section EllipticPencil

private noncomputable abbrev extChar (F : Type*) [Field F] : ℕ := ringChar F
private instance instFactPrimeExtChar (F : Type*) [Field F] [Finite F] :
    Fact (extChar F).Prime := ⟨CharP.char_is_prime F (extChar F)⟩
private abbrev fieldExtK (F : Type*) [Field F] [Finite F] : Type _ :=
  let _ : CharP F (extChar F) := ringChar.charP F; FiniteField.Extension F (extChar F) 2
private lemma finrank_fieldExtK (F : Type*) [Field F] [Finite F] :
    Module.finrank F (fieldExtK F) = 2 :=
  let _ : CharP F (extChar F) := ringChar.charP F; FiniteField.finrank_extension F (extChar F) 2
private instance instCharPFieldExtK (F : Type*) [Field F] [Finite F] :
    CharP (fieldExtK F) (extChar F) :=
  let _ : CharP F (extChar F) := ringChar.charP F
  charP_of_injective_algebraMap (algebraMap F (fieldExtK F)).injective (extChar F)
private abbrev fieldExtE (F : Type*) [Field F] [Finite F] : Type _ :=
  FiniteField.Extension (fieldExtK F) (extChar F) 2
private lemma finrank_fieldExtE (F : Type*) [Field F] [Finite F] :
    Module.finrank (fieldExtK F) (fieldExtE F) = 2 :=
  FiniteField.finrank_extension (fieldExtK F) (extChar F) 2
private noncomputable instance instAlgebraBaseFieldExtE (F : Type*) [Field F] [Finite F] :
    Algebra F (fieldExtE F) :=
  ((algebraMap (fieldExtK F) (fieldExtE F)).comp (algebraMap F (fieldExtK F))).toAlgebra
private instance instIsScalarTowerFieldExt (F : Type*) [Field F] [Finite F] :
    IsScalarTower F (fieldExtK F) (fieldExtE F) := IsScalarTower.of_algebraMap_eq' rfl
private lemma finrank_base_fieldExtE (F : Type*) [Field F] [Finite F] :
    Module.finrank F (fieldExtE F) = 4 := by
  have _ : Module.Finite F (fieldExtK F) := Module.Finite.of_finite
  have _ : Module.Finite (fieldExtK F) (fieldExtE F) := Module.Finite.of_finite
  rw [← Module.finrank_mul_finrank F (fieldExtK F) (fieldExtE F),
    finrank_fieldExtK, finrank_fieldExtE]
private noncomputable def basisExtK (F : Type*) [Field F] [Finite F] :
    Module.Basis (Fin 2) F (fieldExtK F) :=
  have _ : Module.Finite F (fieldExtK F) := Module.Finite.of_finite
  Module.finBasisOfFinrankEq F (fieldExtK F) (finrank_fieldExtK F)
private noncomputable def finFourEquivExtE (F : Type*) [Field F] [Finite F] :
    (Fin 4 → F) ≃ₗ[F] fieldExtE F :=
  have _ : Module.Finite F (fieldExtK F) := Module.Finite.of_finite
  have _ : Module.Finite (fieldExtK F) (fieldExtE F) := Module.Finite.of_finite
  have _ : Module.Finite F (fieldExtE F) := Module.Finite.trans (fieldExtK F) (fieldExtE F)
  (Module.finBasisOfFinrankEq F (fieldExtE F) (finrank_base_fieldExtE F)).equivFun.symm
private noncomputable def extNormQuadMap (F : Type*) [Field F] [Finite F] :
    QuadraticMap (fieldExtK F) (fieldExtE F) (fieldExtK F) :=
  relNormQuadMap (fieldExtK F) (fieldExtE F) (finrank_fieldExtE F)
private noncomputable def coordNormQuad (F : Type*) [Field F] [Finite F] (i : Fin 2) :
    QuadraticForm F (Fin 4 → F) :=
  have _ : Module.Finite F (fieldExtK F) := Module.Finite.of_finite
  have _ : Module.Finite (fieldExtK F) (fieldExtE F) := Module.Finite.of_finite
  have _ : Module.Finite F (fieldExtE F) := Module.Finite.trans (fieldExtK F) (fieldExtE F)
  ((basisExtK F).coord i).compQuadraticMap' (extNormQuadMap F) |>.comp
    (finFourEquivExtE F).toLinearMap

/-- First generating quadratic form $Q_0$ of the elliptic pencil on $\mathrm{Fin}\ 4 \to F$,
obtained as the first coordinate of the relative field norm $\mathrm{N}_{E/K}$ in a degree-$2$
tower $E / K / F$. -/
noncomputable def pencilQuad₀ (F : Type*) [Field F] [Finite F] :
    QuadraticForm F (Fin 4 → F) := coordNormQuad F 0

/-- Second generating quadratic form $Q_1$ of the elliptic pencil on $\mathrm{Fin}\ 4 \to F$,
obtained as the second coordinate of the relative field norm $\mathrm{N}_{E/K}$ in a degree-$2$
tower $E / K / F$. -/
noncomputable def pencilQuad₁ (F : Type*) [Field F] [Finite F] :
    QuadraticForm F (Fin 4 → F) := coordNormQuad F 1

/-- Linear combination $c_1 Q_0 + c_2 Q_1$ of the generating quadratic forms of the elliptic
pencil. -/
noncomputable def pencilQuadForm (F : Type*) [Field F] [Finite F] (c : F × F) :
    QuadraticForm F (Fin 4 → F) := c.1 • pencilQuad₀ F + c.2 • pencilQuad₁ F

/-- Definitional unfolding of `pencilQuadForm`. -/
lemma pencilQuadForm_def (F : Type*) [Field F] [Finite F] (c : F × F) :
    pencilQuadForm F c = c.1 • pencilQuad₀ F + c.2 • pencilQuad₁ F := by
  unfold pencilQuadForm; rfl

/-- Pointwise evaluation of `pencilQuadForm`. -/
@[simp, grind =]
lemma pencilQuadForm_apply {F : Type*} [Field F] [Finite F] (c : F × F) (v : Fin 4 → F) :
    pencilQuadForm F c v = c.1 * pencilQuad₀ F v + c.2 * pencilQuad₁ F v := by
  unfold pencilQuadForm; rfl

private noncomputable def linearFunctionalOfPair (F : Type*) [Field F] [Finite F] (c : F × F) :
    fieldExtK F →ₗ[F] F := c.1 • (basisExtK F).coord 0 + c.2 • (basisExtK F).coord 1

private lemma linearFunctionalOfPair_ne_zero {F : Type*} [Field F] [Finite F] {c : F × F}
    (hc : c ≠ 0) : linearFunctionalOfPair F c ≠ 0 := fun h0 ↦ by
  have h00 : linearFunctionalOfPair F c (basisExtK F 0) = 0 := by rw [h0]; rfl
  have h01 : linearFunctionalOfPair F c (basisExtK F 1) = 0 := by rw [h0]; rfl
  simp only [linearFunctionalOfPair, LinearMap.add_apply, LinearMap.smul_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
    ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero, add_zero, zero_add] at h00 h01
  exact hc (Prod.ext h00 h01)

private lemma pencilQuadForm_eq_norm {F : Type*} [Field F] [Finite F] (c : F × F)
    (v : Fin 4 → F) : pencilQuadForm F c v =
      linearFunctionalOfPair F c (Algebra.norm (fieldExtK F) (finFourEquivExtE F v)) := rfl

private lemma polar_pencilQuadForm_eq {F : Type*} [Field F] [Finite F] (c : F × F)
    (v w : Fin 4 → F) : QuadraticMap.polar (pencilQuadForm F c) v w =
      linearFunctionalOfPair F c (QuadraticMap.polar (extNormQuadMap F)
        (finFourEquivExtE F v) (finFourEquivExtE F w)) := by
  change pencilQuadForm F c (v + w) - pencilQuadForm F c v - pencilQuadForm F c w = _
  simp only [pencilQuadForm_eq_norm, map_add]
  change _ = linearFunctionalOfPair F c
    (Algebra.norm _ (_ + _) - Algebra.norm _ _ - Algebra.norm _ _); rw [map_sub, map_sub]

/-- The two generating quadratic forms `pencilQuad₀ F` and `pencilQuad₁ F` are $F$-linearly
independent, so they span a genuine $2$-dimensional pencil of quadratic forms on $F^4$. -/
theorem linearIndependent_pencilQuad (F : Type*) [Field F] [Finite F] :
    LinearIndependent F ![pencilQuad₀ F, pencilQuad₁ F] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have hsum : g 0 • pencilQuad₀ F + g 1 • pencilQuad₁ F = 0 := by
    simpa [Fin.sum_univ_two] using hg
  obtain ⟨xᵢ, hxᵢ⟩ := FiniteField.unitsMap_norm_surjective (fieldExtK F) (fieldExtE F)
    (Units.mk0 (basisExtK F i) ((basisExtK F).ne_zero i))
  let vᵢ : Fin 4 → F := (finFourEquivExtE F).symm (xᵢ : fieldExtE F)
  have heval : (g 0 • pencilQuad₀ F + g 1 • pencilQuad₁ F) vᵢ = 0 := by rw [hsum]; rfl
  change linearFunctionalOfPair F (g 0, g 1)
    (Algebra.norm (fieldExtK F) (finFourEquivExtE F vᵢ)) = 0 at heval
  rw [show Algebra.norm (fieldExtK F) (finFourEquivExtE F vᵢ) = basisExtK F i from by
    simp only [vᵢ, LinearEquiv.apply_symm_apply]; exact congrArg Units.val hxᵢ] at heval
  fin_cases i <;>
    simpa [linearFunctionalOfPair, Module.Basis.coord_apply, Module.Basis.repr_self] using heval

/-- For any nonzero vector `v : Fin 4 → F`, `(pencilQuad₀ F v, pencilQuad₁ F v) ≠ 0`. -/
lemma pencilQuad_pair_ne_zero {F : Type*} [Field F] [Finite F] {v : Fin 4 → F}
    (hv : v ≠ 0) : (pencilQuad₀ F v, pencilQuad₁ F v) ≠ (0, 0) := fun hzero ↦ hv <|
  (finFourEquivExtE F).injective <| (Algebra.norm_eq_zero_iff.mp <|
    (basisExtK F).repr.injective <| Finsupp.ext fun j ↦ by
      rw [map_zero, Finsupp.zero_apply]
      fin_cases j <;> [exact (Prod.mk.inj hzero).1; exact (Prod.mk.inj hzero).2]).trans
    (map_zero _).symm

/-- Projective quadric $\mathcal{E}_u \subseteq \mathrm{PG}(3, F)$ associated to the pencil
parameter $u \in \mathbb{P}_F(F \times F)$. -/
def ellipticPencilQuadric (F : Type*) [Field F] [Finite F] (u : ℙ F (F × F)) :
    Set (ℙ F (Fin 4 → F)) := {p : ℙ F (Fin 4 → F) | pencilQuadForm F u.rep p.rep = 0}

/-- Definitional unfolding of `ellipticPencilQuadric`. -/
lemma ellipticPencilQuadric_def (F : Type*) [Field F] [Finite F] (u : ℙ F (F × F)) :
    ellipticPencilQuadric F u = {p : ℙ F (Fin 4 → F) | pencilQuadForm F u.rep p.rep = 0} := by
  unfold ellipticPencilQuadric; rfl

/-- Membership in `ellipticPencilQuadric F u` in terms of canonical representatives. -/
@[simp, grind =]
lemma mem_ellipticPencilQuadric_iff {F : Type*} [Field F] [Finite F]
    {u : ℙ F (F × F)} {p : ℙ F (Fin 4 → F)} :
    p ∈ ellipticPencilQuadric F u ↔ pencilQuadForm F u.rep p.rep = 0 := by
  unfold ellipticPencilQuadric; rfl

/-- Representative-independent characterization of membership in `ellipticPencilQuadric`. -/
lemma mem_ellipticPencilQuadric_mk_iff {F : Type*} [Field F] [Finite F]
    {c : F × F} (hc : c ≠ 0) {v : Fin 4 → F} (hv : v ≠ 0) :
    Projectivization.mk F v hv ∈ ellipticPencilQuadric F (Projectivization.mk F c hc) ↔
      pencilQuadForm F c v = 0 := by
  rw [mem_ellipticPencilQuadric_iff]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F c hc
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  rw [← ha, ← hb, Units.smul_def b v, Units.smul_def a c,
    (pencilQuadForm F ((a : F) • c)).map_smul]
  have hsmul_c : pencilQuadForm F ((a : F) • c) v = (a : F) * pencilQuadForm F c v := by
    simp only [pencilQuadForm_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [hsmul_c, smul_eq_mul, mul_eq_zero, mul_eq_zero]; simp [a.ne_zero, b.ne_zero]

/-- The parameter space $\mathbb{P}_F(F \times F)$ of the elliptic pencil has `Nat.card` equal to
$|F| + 1$. -/
theorem natCard_pencilParam (F : Type*) [Field F] [Fintype F] :
    Nat.card (ℙ F (F × F)) = Fintype.card F + 1 := by
  rw [Projectivization.card_of_finrank_two F (F × F)
    (by rw [Module.finrank_prod, Module.finrank_self]), Nat.card_eq_fintype_card]

/-- The parameter space $\mathbb{P}_F(F \times F)$ of the elliptic pencil has `Fintype.card` equal
to $|F| + 1$. -/
theorem card_pencilParam (F : Type*) [Field F] [Fintype F] [Fintype (ℙ F (F × F))] :
    Fintype.card (ℙ F (F × F)) = Fintype.card F + 1 := by
  rw [← Nat.card_eq_fintype_card, natCard_pencilParam]

/-- Unique pencil parameter `pencilIndex F p : ℙ F (F × F)` of the elliptic quadric containing a
point `p : ℙ F (Fin 4 → F)`. -/
noncomputable def pencilIndex (F : Type*) [Field F] [Finite F] (p : ℙ F (Fin 4 → F)) :
    ℙ F (F × F) :=
  Projectivization.mk F (-pencilQuad₁ F p.rep, pencilQuad₀ F p.rep) (fun h ↦
    pencilQuad_pair_ne_zero p.rep_ne_zero
      (Prod.ext (Prod.mk.inj h).2 (neg_eq_zero.mp (Prod.mk.inj h).1)))

/-- Definitional unfolding of `pencilIndex`. -/
lemma pencilIndex_def (F : Type*) [Field F] [Finite F] (p : ℙ F (Fin 4 → F)) :
    pencilIndex F p = Projectivization.mk F (-pencilQuad₁ F p.rep, pencilQuad₀ F p.rep) (fun h ↦
      pencilQuad_pair_ne_zero p.rep_ne_zero
        (Prod.ext (Prod.mk.inj h).2 (neg_eq_zero.mp (Prod.mk.inj h).1))) := by
  unfold pencilIndex; rfl

/-- A point `p` belongs to `ellipticPencilQuadric F u` if and only if `u = pencilIndex F p`. -/
lemma mem_ellipticPencilQuadric_iff_pencilIndex {F : Type*} [Field F] [Finite F]
    {u : ℙ F (F × F)} {p : ℙ F (Fin 4 → F)} :
    p ∈ ellipticPencilQuadric F u ↔ u = pencilIndex F p := by
  have hc_ne : (-pencilQuad₁ F p.rep, pencilQuad₀ F p.rep) ≠ (0, 0) := fun h ↦
    pencilQuad_pair_ne_zero p.rep_ne_zero
      (Prod.ext (Prod.mk.inj h).2 (neg_eq_zero.mp (Prod.mk.inj h).1))
  rw [← u.mk_rep, ← p.mk_rep, mem_ellipticPencilQuadric_mk_iff u.rep_ne_zero p.rep_ne_zero,
    p.mk_rep, pencilIndex_def, Projectivization.mk_eq_mk_iff' F u.rep _ u.rep_ne_zero hc_ne,
    pencilQuadForm_apply, ← Prod.eta u.rep]
  set c₀ := pencilQuad₀ F p.rep; set c₁ := pencilQuad₁ F p.rep
  refine ⟨fun hab ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · by_cases hc₀ : c₀ = 0
    · have hc₁ : c₁ ≠ 0 := fun h1 ↦ pencilQuad_pair_ne_zero p.rep_ne_zero (Prod.ext hc₀ h1)
      have hb0 : u.rep.2 = 0 := by
        rw [hc₀, mul_zero, zero_add] at hab; exact (mul_eq_zero.mp hab).resolve_right hc₁
      exact ⟨-u.rep.1 * c₁⁻¹, Prod.ext (by simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc₁])
        (by simp [hb0, smul_eq_mul, hc₀])⟩
    · refine ⟨u.rep.2 * c₀⁻¹, Prod.ext (mul_right_cancel₀ hc₀ ?_)
        (by simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc₀])⟩
      dsimp only [Prod.smul_fst, smul_eq_mul]
      calc u.rep.2 * c₀⁻¹ * -c₁ * c₀ = -(u.rep.2 * c₁) * (c₀⁻¹ * c₀) := by ring
        _ = u.rep.1 * c₀ := by rw [inv_mul_cancel₀ hc₀, mul_one]; linear_combination -hab
  · rw [← (Prod.mk.inj ht).1, ← (Prod.mk.inj ht).2]; simp only [smul_eq_mul]; ring

/-- Every point `p` lies on the quadric indexed by `pencilIndex F p`. -/
lemma mem_ellipticPencilQuadric_pencilIndex {F : Type*} [Field F] [Finite F]
    (p : ℙ F (Fin 4 → F)) : p ∈ ellipticPencilQuadric F (pencilIndex F p) :=
  mem_ellipticPencilQuadric_iff_pencilIndex.mpr rfl

/-- Every point of $\mathrm{PG}(3, F)$ belongs to a unique quadric of the elliptic pencil. -/
theorem existsUnique_mem_ellipticPencilQuadric {F : Type*} [Field F] [Finite F]
    (p : ℙ F (Fin 4 → F)) : ∃! u : ℙ F (F × F), p ∈ ellipticPencilQuadric F u :=
  ⟨pencilIndex F p, mem_ellipticPencilQuadric_pencilIndex p,
    fun _ hu ↦ mem_ellipticPencilQuadric_iff_pencilIndex.mp hu⟩

/-- The $q + 1$ elliptic quadrics in the pencil are pairwise disjoint. -/
theorem pairwise_disjoint_ellipticPencilQuadric (F : Type*) [Field F] [Finite F] :
    Pairwise (Disjoint on ellipticPencilQuadric F) := fun _ _ hne ↦
  Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦
    hne ((mem_ellipticPencilQuadric_iff_pencilIndex.mp hp₁).trans
      (mem_ellipticPencilQuadric_iff_pencilIndex.mp hp₂).symm)

/-- The union of the $q + 1$ elliptic quadrics in the pencil covers all points of
$\mathrm{PG}(3, F)$. -/
theorem iUnion_ellipticPencilQuadric (F : Type*) [Field F] [Finite F] :
    (⋃ u : ℙ F (F × F), ellipticPencilQuadric F u) = Set.univ :=
  Set.eq_univ_of_forall fun p ↦
    Set.mem_iUnion.mpr ⟨pencilIndex F p, mem_ellipticPencilQuadric_pencilIndex p⟩

/-- Each quadric `ellipticPencilQuadric F u` in the pencil has exactly $q^2 + 1$ points. -/
theorem ncard_ellipticPencilQuadric {F : Type*} [Field F] [Fintype F]
    (u : ℙ F (F × F)) : (ellipticPencilQuadric F u).ncard = Fintype.card F ^ 2 + 1 := by
  let Φ := finFourEquivExtE F; let mapΦ := projectivizationEquivOfLinearEquiv Φ
  let ℓ := linearFunctionalOfPair F u.rep
  let Z_E : Set (ℙ F (fieldExtE F)) :=
    {q : ℙ F (fieldExtE F) | ℓ (Algebra.norm (fieldExtK F) q.rep) = 0}
  have himg : mapΦ.symm '' Z_E = ellipticPencilQuadric F u := by
    ext p; simp only [Set.mem_image, mapΦ.symm_apply_eq, exists_eq_right, Z_E, Set.mem_ofPred,
      mem_ellipticPencilQuadric_iff]
    have hne : Φ p.rep ≠ 0 := Φ.map_ne_zero_iff.mpr p.rep_ne_zero
    have hmap_eq : mapΦ p = Projectivization.mk F (Φ p.rep) hne := by
      rw [projectivizationEquivOfLinearEquiv_apply]; conv_lhs => rw [← p.mk_rep]
      exact Projectivization.map_mk Φ.toLinearMap Φ.injective p.rep p.rep_ne_zero
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (Φ p.rep) hne
    rw [hmap_eq, ← ha, Units.smul_def, algebraNorm_base_smul (finrank_fieldExtE F), map_smul,
      smul_eq_mul, mul_eq_zero, pencilQuadForm_eq_norm]; simp [a.ne_zero, ℓ, Φ]
  rw [← himg, Set.ncard_image_of_injective _ mapΦ.symm.injective]
  exact ncard_quadricZero_of_relNorm (finrank_fieldExtK F) (finrank_fieldExtE F)
    (linearFunctionalOfPair_ne_zero u.rep_ne_zero)

private lemma eq_of_quad_and_polar_zero_pencil {F : Type*} [Field F] [Finite F]
    {u : ℙ F (F × F)} {p₁ p₂ : ℙ F (Fin 4 → F)}
    (hp₁ : p₁ ∈ ellipticPencilQuadric F u) (hp₂ : p₂ ∈ ellipticPencilQuadric F u)
    (hpol : QuadraticMap.polar (pencilQuadForm F u.rep) p₁.rep p₂.rep = 0) : p₁ = p₂ := by
  let Φ := finFourEquivExtE F
  have hx₁ := Φ.map_ne_zero_iff.mpr p₁.rep_ne_zero
  have hx₂ := Φ.map_ne_zero_iff.mpr p₂.rep_ne_zero
  rw [mem_ellipticPencilQuadric_iff, pencilQuadForm_eq_norm] at hp₁ hp₂
  rw [polar_pencilQuadForm_eq] at hpol
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ hx₁ hx₂).mp
    (eq_point_of_quad_and_polar_zero (finrank_fieldExtK F) (finrank_fieldExtE F)
      (linearFunctionalOfPair_ne_zero u.rep_ne_zero) hx₁ hx₂ hp₁ hp₂ hpol)
  rw [← p₁.mk_rep, ← p₂.mk_rep]
  exact (Projectivization.mk_eq_mk_iff' F _ _ p₁.rep_ne_zero p₂.rep_ne_zero).mpr
    ⟨a, Φ.injective (by rw [map_smul, ha])⟩

/-- **Ovoid property (no three collinear points)**: no projective line ($2$-dimensional subspace)
in $\mathrm{PG}(3, F)$ contains three pairwise distinct points of `ellipticPencilQuadric F u`. -/
theorem no_three_collinear_ellipticPencilQuadric {F : Type*} [Field F] [Finite F]
    {u : ℙ F (F × F)} {p₁ p₂ p₃ : ℙ F (Fin 4 → F)}
    (hp₁ : p₁ ∈ ellipticPencilQuadric F u) (hp₂ : p₂ ∈ ellipticPencilQuadric F u)
    (hp₃ : p₃ ∈ ellipticPencilQuadric F u) {L : Submodule F (Fin 4 → F)}
    (hL : Module.finrank F L = 2)
    (h₁L : p₁.submodule ≤ L) (h₂L : p₂.submodule ≤ L) (h₃L : p₃.submodule ≤ L) :
    ¬ (p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) := by
  rintro ⟨hne₁₂, hne₁₃, hne₂₃⟩
  have hspan_le : Submodule.span F ({p₁.rep, p₂.rep} : Set (Fin 4 → F)) ≤ L := by
    rw [Submodule.span_le]; rintro v (rfl | rfl)
    · exact (p₁.submodule_eq ▸ Submodule.span_singleton_le_iff_mem _ _).mp h₁L
    · exact (p₂.submodule_eq ▸ Submodule.span_singleton_le_iff_mem _ _).mp h₂L
  have hspan_eq := Submodule.eq_of_le_of_finrank_eq hspan_le
    ((finrank_span_pair_of_linearIndependent
      (Projectivization.linearIndependent_pair_iff_ne.mpr hne₁₂)).trans hL.symm)
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp
    (hspan_eq.symm ▸ (p₃.submodule_eq ▸ Submodule.span_singleton_le_iff_mem _ _).mp h₃L)
  have ha_ne : a ≠ 0 := fun ha0 ↦ hne₂₃ <| by
    rw [ha0, zero_smul, zero_add] at hab; symm; rw [← p₃.mk_rep, ← p₂.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' F _ _ p₃.rep_ne_zero p₂.rep_ne_zero).mpr ⟨b, hab⟩
  have hb_ne : b ≠ 0 := fun hb0 ↦ hne₁₃ <| by
    rw [hb0, zero_smul, add_zero] at hab; symm; rw [← p₃.mk_rep, ← p₁.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' F _ _ p₃.rep_ne_zero p₁.rep_ne_zero).mpr ⟨a, hab⟩
  set Q := pencilQuadForm F u.rep; have hQ_sum : Q (a • p₁.rep + b • p₂.rep) = 0 := hab ▸ hp₃
  rw [QuadraticMap.map_add ⇑Q, Q.map_smul, Q.map_smul, (hp₁ : Q p₁.rep = 0),
    (hp₂ : Q p₂.rep = 0), smul_zero, smul_zero, zero_add, zero_add, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul] at hQ_sum
  exact hne₁₂ (eq_of_quad_and_polar_zero_pencil hp₁ hp₂
    (((mul_eq_zero.mp (mul_eq_zero.mp hQ_sum |>.resolve_left ha_ne))).resolve_left hb_ne))

/-- Tangent plane $S_p$ ($3$-dimensional subspace of `Fin 4 → F`) at a point `p : ℙ F (Fin 4 → F)`
with respect to the unique elliptic quadric of the pencil passing through `p`. -/
noncomputable def tangentSubspace (F : Type*) [Field F] [Finite F]
    (p : ℙ F (Fin 4 → F)) : Submodule F (Fin 4 → F) :=
  LinearMap.ker (QuadraticMap.polarBilin (pencilQuadForm F (pencilIndex F p).rep) p.rep)

/-- Definitional unfolding of `tangentSubspace`. -/
lemma tangentSubspace_def (F : Type*) [Field F] [Finite F] (p : ℙ F (Fin 4 → F)) :
    tangentSubspace F p = LinearMap.ker
      (QuadraticMap.polarBilin (pencilQuadForm F (pencilIndex F p).rep) p.rep) := by
  unfold tangentSubspace; rfl

/-- Vector membership characterization of `tangentSubspace F p`. -/
@[simp, grind =]
lemma mem_tangentSubspace_iff {F : Type*} [Field F] [Finite F] {p : ℙ F (Fin 4 → F)}
    {w : Fin 4 → F} : w ∈ tangentSubspace F p ↔
      QuadraticMap.polar (pencilQuadForm F (pencilIndex F p).rep) p.rep w = 0 := by
  unfold tangentSubspace; rfl

private lemma polar_pencilQuadForm_nondegenerate {F : Type*} [Field F] [Finite F]
    (u : ℙ F (F × F)) {v : Fin 4 → F} (hv : v ≠ 0) :
    ∃ w : Fin 4 → F, QuadraticMap.polar (pencilQuadForm F u.rep) v w ≠ 0 := by
  let Φ := finFourEquivExtE F
  obtain ⟨y₀, hy₀⟩ :=
    polar_relNormQuadMap_nondegenerate (finrank_fieldExtE F) (Φ.map_ne_zero_iff.mpr hv)
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : fieldExtK F, linearFunctionalOfPair F u.rep z₀ ≠ 0 := by
    by_contra h; push Not at h
    exact linearFunctionalOfPair_ne_zero u.rep_ne_zero (LinearMap.ext h)
  obtain ⟨y, hy⟩ := surjective_linearFunctional_of_ne_zero
    (f := QuadraticMap.polarBilin (extNormQuadMap F) (Φ v)) (v₀ := y₀) hy₀ z₀
  refine ⟨Φ.symm y, ?_⟩; rw [polar_pencilQuadForm_eq]
  change linearFunctionalOfPair F u.rep
    (QuadraticMap.polarBilin (extNormQuadMap F) (Φ v) (Φ (Φ.symm y))) ≠ 0
  rwa [Φ.apply_symm_apply, hy]

/-- Every tangent plane `tangentSubspace F p` is a $3$-dimensional subspace of `Fin 4 → F`. -/
theorem finrank_tangentSubspace {F : Type*} [Field F] [Finite F] (p : ℙ F (Fin 4 → F)) :
    Module.finrank F (tangentSubspace F p) = 3 := by
  obtain ⟨w₀, hw₀⟩ := polar_pencilQuadForm_nondegenerate (pencilIndex F p) p.rep_ne_zero
  have hk := finrank_ker_linearFunctional
    (f := QuadraticMap.polarBilin (pencilQuadForm F (pencilIndex F p).rep) p.rep) (v₀ := w₀) hw₀
  rw [Module.finrank_fin_fun] at hk; exact Nat.add_right_cancel hk

/-- Every point `p` lies in its own tangent plane `tangentSubspace F p`. -/
theorem self_le_tangentSubspace {F : Type*} [Field F] [Finite F] (p : ℙ F (Fin 4 → F)) :
    p.submodule ≤ tangentSubspace F p := by
  rw [p.submodule_eq, Submodule.span_singleton_le_iff_mem, mem_tangentSubspace_iff,
    QuadraticMap.polar_self, (mem_ellipticPencilQuadric_pencilIndex p :
      pencilQuadForm F (pencilIndex F p).rep p.rep = 0), smul_zero]

/-- The tangent plane `tangentSubspace F p` meets the elliptic quadric through `p` in the unique
point `p`. -/
theorem inter_tangentSubspace_eq_singleton {F : Type*} [Field F] [Finite F]
    {u : ℙ F (F × F)} {p : ℙ F (Fin 4 → F)} (hp : p ∈ ellipticPencilQuadric F u) :
    {r ∈ ellipticPencilQuadric F u | r.submodule ≤ tangentSubspace F p} = {p} := by
  obtain rfl := mem_ellipticPencilQuadric_iff_pencilIndex.mp hp
  ext r; simp only [Set.mem_ofPred, Set.mem_singleton_iff]
  refine ⟨fun ⟨hr_quad, hr_sub⟩ ↦ (eq_of_quad_and_polar_zero_pencil hp hr_quad
    ((r.submodule_eq ▸ Submodule.span_singleton_le_iff_mem _ _).mp hr_sub)).symm, ?_⟩
  rintro rfl; exact ⟨hp, self_le_tangentSubspace r⟩

/-- **Uniqueness of the tangent plane**: any $3$-dimensional subspace `H` meeting
`ellipticPencilQuadric F u` purely in `{p}` equals `tangentSubspace F p`. -/
theorem eq_tangentSubspace_of_inter_eq_singleton {F : Type*} [Field F] [Finite F]
    {u : ℙ F (F × F)} {p : ℙ F (Fin 4 → F)} (hp : p ∈ ellipticPencilQuadric F u)
    {H : Submodule F (Fin 4 → F)} (hH : Module.finrank F H = 3)
    (hinter : {r ∈ ellipticPencilQuadric F u | r.submodule ≤ H} = {p}) :
    H = tangentSubspace F p := by
  obtain rfl := mem_ellipticPencilQuadric_iff_pencilIndex.mp hp
  have hv_mem : p.rep ∈ H := (p.submodule_eq ▸ Submodule.span_singleton_le_iff_mem _ _).mp
    ((hinter.symm ▸ Set.mem_singleton p : p ∈ _).2)
  set Q := pencilQuadForm F (pencilIndex F p).rep
  have hpol_self : QuadraticMap.polar Q p.rep p.rep = 0 := by
    rw [QuadraticMap.polar_self, (hp : Q p.rep = 0), smul_zero]
  refine Submodule.eq_of_le_of_finrank_eq
    (fun y hyH ↦ ?_) (hH.trans (finrank_tangentSubspace p).symm)
  rw [mem_tangentSubspace_iff]; by_contra hpol_ne
  change QuadraticMap.polar Q p.rep y ≠ 0 at hpol_ne
  let z : Fin 4 → F := y + (-Q y * (QuadraticMap.polar Q p.rep y)⁻¹) • p.rep
  have hpol_z : QuadraticMap.polar Q p.rep z = QuadraticMap.polar Q p.rep y := by
    simp only [z, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
      hpol_self, smul_zero, add_zero]
  have hz_ne : z ≠ 0 := fun hz0 ↦ hpol_ne (by rw [← hpol_z, hz0, QuadraticMap.polar_zero_right])
  have hQz : Q z = 0 := by
    dsimp only [z]; rw [QuadraticMap.map_add ⇑Q, Q.map_smul, (hp : Q p.rep = 0), smul_zero,
      add_zero, QuadraticMap.polar_comm, QuadraticMap.polar_smul_left, smul_eq_mul, mul_assoc,
      inv_mul_cancel₀ hpol_ne, mul_one, add_neg_cancel]
  have hr_eq : Projectivization.mk F z hz_ne = p := by
    have hm : Projectivization.mk F z hz_ne ∈
        {r' ∈ ellipticPencilQuadric F (pencilIndex F p) | r'.submodule ≤ H} :=
      ⟨by rw [← (pencilIndex F p).mk_rep]
          exact (mem_ellipticPencilQuadric_mk_iff (pencilIndex F p).rep_ne_zero hz_ne).mpr hQz,
        by rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
           exact H.add_mem hyH (H.smul_mem _ hv_mem)⟩
    rwa [hinter, Set.mem_singleton_iff] at hm
  obtain ⟨_, hd⟩ := (Projectivization.mk_eq_mk_iff' F z p.rep hz_ne p.rep_ne_zero).mp
    (hr_eq.trans p.mk_rep.symm)
  exact hpol_ne (hpol_z.symm.trans
    (by rw [← hd, QuadraticMap.polar_smul_right, hpol_self, smul_zero]))

end EllipticPencil

end Papers.arxiv_2305_17014

end
