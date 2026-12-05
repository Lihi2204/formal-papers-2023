module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masood Aryapoor, "Skew-convex function
   rings and evaluation of skew rational functions", arXiv:2308.12402,
   https://arxiv.org/abs/2308.12402, DOI: https://doi.org/10.1080/00927872.2024.2324307.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.OreExtension.Conjugacy
public import Mathlib.Analysis.Quaternion

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Division Algebra Examples: Centrally Finite Skew Fields, `ℂ[T; conj]`, and `ℍ[T]`

This module develops the Ore-polynomial, skew-conjugacy, Leroy endomorphism (`skewModEnd`),
algebraicity, and factorization infrastructure underlying the concrete division-algebra examples
of skew-convex rational evaluation:

1. **Centrally finite division rings (`id`, `δ = 0`)**: when a division ring `K` is
   finite-dimensional over `Subfield.center K`, `K` is finite-dimensional as a right vector space
   over `centralizerSubfield (AlgHom.id k K) 0 a` for every `a : K`, so every `(id, 0)`-conjugacy
   class in `K` is algebraic.
2. **Complex conjugation skew polynomials `ℂ[T; conj, 0]`**: `(conj, 0)`-conjugacy classes in `ℂ`
   are circles `{z : ℂ | ‖z‖ = ‖b‖}` and are all algebraic; the linear metro equation for `X - C b`
   at `z` (`‖z‖ ≠ ‖b‖`) has explicit solution `(z + star b) / ((‖z‖ : ℂ) ^ 2 - (‖b‖ : ℂ) ^ 2)`;
   monic irreducible elements of `ℂ[T; conj, 0]` are classified as `X - C a` or
   `X ^ 2 + C b * X + C c` with `∀ z : ℂ, (‖z‖ : ℂ) ^ 2 + b * z + c ≠ 0`; and every such
   irreducible quadratic has an explicit everywhere-defined inverse of `skewModEnd z` at `1`.
3. **Real quaternions `ℍ[T]`**: `ℍ` is finite-dimensional over `Subfield.center ℍ`, so all
   conjugacy classes in `ℍ` are algebraic; two quaternions are conjugate iff they have equal real
   part and `normSq` (equivalently `quatCharEval q₀ q = 0`); every conjugacy class in `ℍ` is either
   a singleton `{q₀}` (`q₀.im = 0`) or homeomorphic to a Euclidean `2`-sphere of positive radius
   `‖q₀.im‖`; the linear metro equation at `q` not conjugate to `q₀` is solved by the quaternionic
   Cauchy–Fueter kernel `(q - star q₀) * (quatCharEval q₀ q)⁻¹`; and by Niven's theorem every
   irreducible polynomial in `ℍ[T]` has degree `1`, yielding complete monic linear factorizations
   and conjugacy-avoidance invertibility criteria for `skewModEnd`.

## Main declarations

- `SkewConvex.finiteDimensional_centralizerSubfield_id_zero_of_center`,
  `SkewConvex.isAlgebraicConjClass_id_zero_of_finiteDimensional_center`: right centralizer
  finite-dimensionality and algebraicity of all conjugacy classes over centrally finite skew fields.
- `SkewConvex.complexConjAlgHom`, `SkewConvex.isSkewConj_complexConj_iff`,
  `SkewConvex.skewConjClass_complexConj`, `SkewConvex.isAlgebraicConjClass_complexConj`:
  the `ℝ`-algebra conjugation twist on `ℂ`, circle characterization of `(conj, 0)`-conjugacy
  classes, and algebraicity.
- `SkewConvex.complexConj_linear_denom_ne_zero`, `SkewConvex.complexConj_linear_metro_eq_one`,
  `SkewConvex.skewModEnd_complexConj_X_sub_C_apply_eq_one`,
  `SkewConvex.isUnit_skewModEnd_complexConj_X_sub_C_iff`: explicit linear metro solution and
  invertibility criterion for `skewModEnd z (X - C b)` in `ℂ[T; conj, 0]`.
- `SkewConvex.monic_isIrreducible_complexConj_iff`, `SkewConvex.complexConj_quad_denom_ne_zero`,
  `SkewConvex.skewModEnd_complexConj_quad_apply_eq_one`,
  `SkewConvex.isUnit_skewModEnd_complexConj_quad`: classification of monic irreducibles in
  `ℂ[T; conj, 0]` and explicit quadratic `skewModEnd` inverse formula.
- `SkewConvex.quatIdAlgHom`, `SkewConvex.instFiniteDimensionalCenterQuat`,
  `SkewConvex.isAlgebraicConjClass_quat`, `SkewConvex.quatCharEval`,
  `SkewConvex.isSkewConj_quat_iff`, `SkewConvex.quatCharEval_eq_zero_iff_isSkewConj`:
  central finiteness of `ℍ`, characteristic quadratic form `quatCharEval`, and trace-norm
  conjugacy characterization.
- `SkewConvex.skewConjClass_quat_eq_singleton`, `SkewConvex.skewConjClassQuatHomeomorphSphere`,
  `SkewConvex.skewConjClass_quat_homeomorph_sphere`,
  `SkewConvex.skewConjClass_quat_singleton_or_sphere`: singleton-or-`2`-sphere topology of
  quaternionic conjugacy classes.
- `SkewConvex.quatCharEval_ne_zero_of_not_isSkewConj`, `SkewConvex.quat_linear_metro_eq_one`,
  `SkewConvex.skewModEnd_quat_X_sub_C_apply_eq_one`,
  `SkewConvex.isUnit_skewModEnd_quat_X_sub_C_iff`: quaternionic Cauchy–Fueter linear metro solution
  and `skewModEnd` invertibility criterion.
- `SkewConvex.natDegree_eq_one_of_isIrreducible_quat`,
  `SkewConvex.exists_root_of_one_le_natDegree_quat`,
  `SkewConvex.exists_list_X_sub_C_of_monic_quat`,
  `SkewConvex.skewEval_prod_X_sub_C_quat_eq_zero_iff`,
  `SkewConvex.isUnit_skewModEnd_prod_X_sub_C_quat_iff`: Niven's theorem, monic linear factorization,
  and conjugacy-class root/unit criteria over `ℍ[T]`.

## Source correspondence

- `SkewConvexFunctionRings.tex`:
  - Example `\label{(Ex)Complex}` (lines 363–369): `SkewConvex.complexConjAlgHom`,
    `SkewConvex.isSkewConj_complexConj_iff`, `SkewConvex.skewConjClass_complexConj`,
    `SkewConvex.complexConj_linear_denom_ne_zero`, `SkewConvex.complexConj_linear_metro_eq_one`,
    `SkewConvex.skewModEnd_complexConj_X_sub_C_apply_eq_one`,
    `SkewConvex.isUnit_skewModEnd_complexConj_X_sub_C_iff`.
  - Example `\label{(Ex)quaternions}` (lines 371–376): `SkewConvex.quatIdAlgHom`,
    `SkewConvex.quatCharEval`, `SkewConvex.quatCharEval_ne_zero_of_not_isSkewConj`,
    `SkewConvex.quat_linear_metro_eq_one`, `SkewConvex.skewModEnd_quat_X_sub_C_apply_eq_one`,
    `SkewConvex.isUnit_skewModEnd_quat_X_sub_C_iff`.
  - Centrally finite skew-field corollary (lines 399–402):
    `SkewConvex.finiteDimensional_centralizerSubfield_id_zero_of_center`,
    `SkewConvex.isAlgebraicConjClass_id_zero_of_finiteDimensional_center`.
  - Quaternion factorization and sphere example (lines 404–408):
    `SkewConvex.instFiniteDimensionalCenterQuat`, `SkewConvex.isAlgebraicConjClass_quat`,
    `SkewConvex.isSkewConj_quat_iff`, `SkewConvex.quatCharEval_eq_zero_iff_isSkewConj`,
    `SkewConvex.skewConjClass_quat_eq_singleton`, `SkewConvex.skewConjClassQuatHomeomorphSphere`,
    `SkewConvex.skewConjClass_quat_homeomorph_sphere`,
    `SkewConvex.skewConjClass_quat_singleton_or_sphere`,
    `SkewConvex.natDegree_eq_one_of_isIrreducible_quat`,
    `SkewConvex.exists_root_of_one_le_natDegree_quat`,
    `SkewConvex.exists_list_X_sub_C_of_monic_quat`,
    `SkewConvex.skewEval_prod_X_sub_C_quat_eq_zero_iff`.
  - Irreducible polynomials and quadratic inverse in `ℂ[T; conj]` (lines 414–419):
    `SkewConvex.isAlgebraicConjClass_complexConj`,
    `SkewConvex.monic_isIrreducible_complexConj_iff`,
    `SkewConvex.complexConj_quad_denom_ne_zero`,
    `SkewConvex.skewModEnd_complexConj_quad_apply_eq_one`,
    `SkewConvex.isUnit_skewModEnd_complexConj_quad`.
  - Quaternionic domain example (lines 463–465):
    `SkewConvex.isUnit_skewModEnd_prod_X_sub_C_quat_iff`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_12402

namespace SkewConvex

open TauCeti TauCeti.OreExtension
open scoped OreExtension

/-- Scoped notation `ℍ` for the division ring `Quaternion ℝ` of real quaternions. -/
scoped notation "ℍ" => Quaternion ℝ

/-! ### 1. Centrally finite division rings (`id`, `δ = 0`) -/

section CentrallyFinite

variable {k K : Type*} [CommSemiring k] [DivisionRing K] [Algebra k K]

/-- If a division ring `K` is finite-dimensional over `Subfield.center K`, then `K` is
finite-dimensional as a right vector space over `centralizerSubfield (AlgHom.id k K) 0 a` for every
`a : K`. -/
theorem finiteDimensional_centralizerSubfield_id_zero_of_center
    [FiniteDimensional (Subfield.center K) K] (a : K) :
    FiniteDimensional (centralizerSubfield (AlgHom.id k K) 0 a)ᵐᵒᵖ K := by
  let F := (centralizerSubfield (AlgHom.id k K) 0 a)ᵐᵒᵖ
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Subfield.center K) (M := K)
  refine ⟨⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  have hx : x ∈ Submodule.span (Subfield.center K) (s : Set K) := hs.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun y _ ↦ y ∈ Submodule.span F (s : Set K))
    (fun y hy ↦ Submodule.subset_span hy) (zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ add_mem h₁ h₂) (fun c y _ hy ↦ ?_) hx
  let c' : centralizerSubfield (AlgHom.id k K) 0 a :=
    ⟨(c : K), center_le_centralizerSubfield_id_zero a c.2⟩
  have hsmul : c • y = MulOpposite.op c' • y := by
    change (c : K) * y = y * (c : K)
    exact (Subfield.mem_center_iff.mp c.2 y).symm
  rw [hsmul]
  exact Submodule.smul_mem _ _ hy

/-- Over any division ring `K` that is finite-dimensional over `Subfield.center K`, every
`(id, 0)`-conjugacy class is algebraic. -/
theorem isAlgebraicConjClass_id_zero_of_finiteDimensional_center
    [FiniteDimensional (Subfield.center K) K] (a : K) :
    IsAlgebraicConjClass (AlgHom.id k K) 0 a :=
  (isAlgebraicConjClass_iff_finiteDimensional a).mpr
    (finiteDimensional_centralizerSubfield_id_zero_of_center a)

end CentrallyFinite

/-! ### 2. Shared degree-1 and degree-2 helpers for Ore polynomials -/

section OreQuadHelpers

variable {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]
  {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

private lemma eq_X_sub_C_of_monic_natDegree_eq_one {P : OreExtension σ δ}
    (hm : P.Monic) (hd : P.natDegree = 1) :
    P = X - C (-coeff P 0) := by
  ext n
  rcases n with _ | _ | n
  · simp
  · have h1 : coeff P 1 = 1 := by
      rw [← hd, ← leadingCoeff_def, monic_iff.mp hm]
    simp [h1]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private lemma eq_quad_of_monic_natDegree_eq_two {P : OreExtension σ δ}
    (hm : P.Monic) (hd : P.natDegree = 2) :
    P = X ^ 2 + C (coeff P 1) * X + C (coeff P 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp [X_pow_eq_monomial]
  · simp [X_pow_eq_monomial]
  · have h2 : coeff P 2 = 1 := by
      rw [← hd, ← leadingCoeff_def, monic_iff.mp hm]
    simp [X_pow_eq_monomial, h2]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [X_pow_eq_monomial]

private lemma monic_and_natDegree_quad (b c : D) :
    (X (σ := σ) (δ := δ) ^ 2 + C b * X + C c).Monic ∧
      (X (σ := σ) (δ := δ) ^ 2 + C b * X + C c).natDegree = 2 := by
  let Q : OreExtension σ δ := X ^ 2 + C b * X + C c
  have hdeg : Q.natDegree = 2 := by
    refine le_antisymm (natDegree_le_iff.mpr fun n hn ↦ ?_) (le_natDegree_of_ne_zero ?_)
    · rcases n with _ | _ | _ | n <;> first | omega | simp [Q, X_pow_eq_monomial]
    · simp [Q, X_pow_eq_monomial]
  refine ⟨?_, hdeg⟩
  rw [monic_iff, leadingCoeff_def, hdeg]
  simp [X_pow_eq_monomial]

private lemma isIrreducible_of_natDegree_eq_two_iff {Q : OreExtension σ δ}
    (hd : Q.natDegree = 2) :
    OreExtension.IsIrreducible Q ↔ ∀ z : D, skewEval z Q ≠ 0 := by
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hd
  refine ⟨fun hQ z hz ↦ ?_, fun hnz ↦ ⟨by omega, fun g h hgh ↦ ?_⟩⟩
  · obtain ⟨s, hs⟩ := (skewEval_eq_zero_iff_exists_mul_X_sub_C z Q).mp hz
    have hs_ne : s ≠ 0 := left_ne_zero_of_mul (hs ▸ hQ_ne)
    have hdeg := (monic_X_sub_C z).natDegree_mul hs_ne
    rw [← hs, hd, natDegree_X_sub_C] at hdeg
    rcases hQ.2 s (X - C z) hs with hs0 | hh0
    · omega
    · rw [natDegree_X_sub_C] at hh0
      omega
  · by_contra hboth
    push Not at hboth
    have hg_ne : g ≠ 0 := left_ne_zero_of_mul (hgh ▸ hQ_ne)
    have hh_ne : h ≠ 0 := right_ne_zero_of_mul (hgh ▸ hQ_ne)
    have hsum := natDegree_mul σ.toRingHom.injective hg_ne hh_ne
    rw [← hgh, hd] at hsum
    have hh1 : h.natDegree = 1 := by omega
    have hlc_ne : h.leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr hh_ne
    let h' : OreExtension σ δ := C h.leadingCoeff⁻¹ * h
    have hC_ne : C (σ := σ) (δ := δ) h.leadingCoeff⁻¹ ≠ 0 := fun h0 ↦
      inv_ne_zero hlc_ne (by simpa using congrArg (fun p ↦ coeff p 0) h0)
    have hh'_monic : h'.Monic := by
      rw [monic_iff, leadingCoeff_mul σ.toRingHom.injective, leadingCoeff_C, natDegree_C,
        Function.iterate_zero_apply, inv_mul_cancel₀ hlc_ne]
    have hh'_deg : h'.natDegree = 1 := by
      rw [natDegree_mul σ.toRingHom.injective hC_ne hh_ne, natDegree_C, zero_add, hh1]
    let z : D := -coeff h' 0
    have hh'_eq : h' = X - C z := eq_X_sub_C_of_monic_natDegree_eq_one hh'_monic hh'_deg
    have hfac : Q = (g * C h.leadingCoeff) * (X - C z) := by
      rw [← hh'_eq]
      calc
        Q = g * (1 * h) := by rw [one_mul, hgh]
        _ = g * ((C h.leadingCoeff * C h.leadingCoeff⁻¹) * h) := by
          rw [← C_mul, mul_inv_cancel₀ hlc_ne, C_one]
        _ = (g * C h.leadingCoeff) * h' := by simp [h', mul_assoc]
    exact hnz z ((skewEval_eq_zero_iff_exists_mul_X_sub_C z Q).mpr ⟨_, hfac⟩)

end OreQuadHelpers

/-! ### 3. Complex conjugation Ore extension `ℂ[T; conj, 0]` -/

section ComplexConj

/-- Complex conjugation viewed as an `ℝ`-algebra endomorphism `ℂ →ₐ[ℝ] ℂ`. -/
abbrev complexConjAlgHom : ℂ →ₐ[ℝ] ℂ :=
  Complex.conjAe.toAlgHom

@[simp, grind =]
lemma complexConjAlgHom_apply (z : ℂ) : complexConjAlgHom z = star z :=
  rfl

private lemma star_mul_self_complex (z : ℂ) : star z * z = (‖z‖ : ℂ) ^ 2 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', sq]

private lemma mul_star_self_complex (z : ℂ) : z * star z = (‖z‖ : ℂ) ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj', sq]

private lemma conj_mul_self_complex (z : ℂ) : (starRingEnd ℂ) z * z = (‖z‖ : ℂ) ^ 2 := by
  rw [← RCLike.star_def, star_mul_self_complex]

/-- Two complex numbers `z, w : ℂ` are `(conj, 0)`-conjugate if and only if `‖w‖ = ‖z‖`. -/
theorem isSkewConj_complexConj_iff (z w : ℂ) :
    IsSkewConj complexConjAlgHom 0 z w ↔ ‖w‖ = ‖z‖ := by
  rw [isSkewConj_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hnorm ↦ ?_⟩
  · rw [← hu, skewConj_def]
    simp only [complexConjAlgHom_apply, SigmaDerivation.coe_zero, Pi.zero_apply, zero_mul,
      add_zero, Units.val_inv_eq_inv_val, norm_mul, norm_star, norm_inv]
    have hu_norm : ‖(u : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr u.ne_zero
    rw [mul_comm ‖(u : ℂ)‖ ‖z‖, mul_assoc, mul_inv_cancel₀ hu_norm, mul_one]
  · by_cases hz : z = 0
    · subst hz
      have hw : w = 0 := norm_eq_zero.mp (by simpa using hnorm)
      subst hw
      exact ⟨1, skewConj_one 0⟩
    · let ζ : ℂ := w / z
      have hζz : ζ * z = w := div_mul_cancel₀ w hz
      have hζ_norm : ‖ζ‖ = 1 := by
        rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hz)]
      have hζ_mul : ζ * star ζ = 1 := by
        rw [mul_star_self_complex, hζ_norm, Complex.ofReal_one, one_pow]
      by_cases h1 : 1 + star ζ = 0
      · have hstarζ : star ζ = -1 := eq_neg_of_add_eq_zero_right h1
        have hζ : ζ = -1 := by
          simpa using congrArg (star : ℂ → ℂ) hstarζ
        have hw : w = -z := by
          rw [← hζz, hζ, neg_one_mul]
        refine ⟨Units.mk0 Complex.I Complex.I_ne_zero, ?_⟩
        rw [skewConj_eq_iff]
        simp [hw, mul_comm]
      · refine ⟨Units.mk0 (1 + star ζ) h1, ?_⟩
        rw [skewConj_eq_iff]
        simp only [Units.val_mk0, complexConjAlgHom_apply, SigmaDerivation.coe_zero, Pi.zero_apply,
          add_zero, star_add, star_one, star_star]
        have h1ζ : 1 + ζ = ζ * (1 + star ζ) := by
          rw [mul_add, mul_one, hζ_mul, add_comm]
        rw [h1ζ, mul_right_comm, hζz]

/-- The `(conj, 0)`-conjugacy class of `b : ℂ` is the circle `{z : ℂ | ‖z‖ = ‖b‖}`. -/
theorem skewConjClass_complexConj (b : ℂ) :
    skewConjClass complexConjAlgHom 0 b = {z : ℂ | ‖z‖ = ‖b‖} :=
  Set.ext fun z ↦ (isSkewConj_def complexConjAlgHom 0 b z).symm.trans
    (isSkewConj_complexConj_iff b z)

/-- Every `(conj, 0)`-conjugacy class in `ℂ` is algebraic, annihilated by
`X ^ 2 - C ((‖z‖ : ℂ) ^ 2)`. -/
theorem isAlgebraicConjClass_complexConj (z : ℂ) :
    IsAlgebraicConjClass complexConjAlgHom 0 z := by
  rw [isAlgebraicConjClass_def]
  let P : OreExtension complexConjAlgHom 0 := X ^ 2 - C ((‖z‖ : ℂ) ^ 2)
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have h2 := congrArg (fun q ↦ coeff q 2) h0
    simp [P, X_pow_eq_monomial] at h2
  refine ⟨P, hP_ne, fun c hc ↦ ?_⟩
  have hnorm : ‖c‖ = ‖z‖ := by
    simpa [skewConjClass_complexConj] using hc
  simp [P, map_sub, normPower_succ, conj_mul_self_complex, hnorm]

/-- If `‖z‖ ≠ ‖b‖`, the complex denominator `(‖z‖ : ℂ) ^ 2 - (‖b‖ : ℂ) ^ 2` is nonzero. -/
theorem complexConj_linear_denom_ne_zero {z b : ℂ} (hzb : ‖z‖ ≠ ‖b‖) :
    ((‖z‖ : ℂ) ^ 2 - (‖b‖ : ℂ) ^ 2) ≠ 0 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, ne_eq,
    Complex.ofReal_eq_zero, sub_eq_zero]
  exact (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg b)).not.mpr hzb

/-- Explicit solution `(z + star b) / ((‖z‖ : ℂ) ^ 2 - (‖b‖ : ℂ) ^ 2)` to the `(conj, 0)`-metro
equation `star x * z - b * x = 1` when `‖z‖ ≠ ‖b‖`. -/
theorem complexConj_linear_metro_eq_one {z b : ℂ} (hzb : ‖z‖ ≠ ‖b‖) :
    star ((z + star b) / ((‖z‖ : ℂ) ^ 2 - (‖b‖ : ℂ) ^ 2)) * z -
      b * ((z + star b) / ((‖z‖ : ℂ) ^ 2 - (‖b‖ : ℂ) ^ 2)) = 1 := by
  let d : ℂ := (‖z‖ : ℂ) ^ 2 - (‖b‖ : ℂ) ^ 2
  have hd_ne : d ≠ 0 := complexConj_linear_denom_ne_zero hzb
  have hd_star : star d = d := by
    simp [d, Complex.conj_ofReal]
  change star ((z + star b) / d) * z - b * ((z + star b) / d) = 1
  rw [star_div₀, hd_star, star_add, star_star, div_mul_eq_mul_div, mul_div_assoc', ← sub_div]
  have hnum : (star z + b) * z - b * (z + star b) = d := by
    calc
      (star z + b) * z - b * (z + star b) = star z * z - b * star b := by ring
      _ = d := by rw [star_mul_self_complex, mul_star_self_complex]
  rw [hnum, div_self hd_ne]

/-- Applying `skewModEnd z (X - C b)` to `(z + star b) / ((‖z‖ : ℂ) ^ 2 - (‖b‖ : ℂ) ^ 2)` yields
`1` whenever `‖z‖ ≠ ‖b‖`. -/
theorem skewModEnd_complexConj_X_sub_C_apply_eq_one {z b : ℂ} (hzb : ‖z‖ ≠ ‖b‖) :
    skewModEnd z (X (σ := complexConjAlgHom) (δ := 0) - C b)
      ((z + star b) / ((‖z‖ : ℂ) ^ 2 - (‖b‖ : ℂ) ^ 2)) = 1 := by
  rw [map_sub, LinearMap.sub_apply, skewModEnd_X_apply, skewModEnd_C_apply]
  simpa using complexConj_linear_metro_eq_one hzb

/-- In `ℂ[T; conj, 0]`, `skewModEnd z (X - C b)` is invertible if and only if `‖z‖ ≠ ‖b‖`. -/
theorem isUnit_skewModEnd_complexConj_X_sub_C_iff (z b : ℂ) :
    IsUnit (skewModEnd z (X (σ := complexConjAlgHom) (δ := 0) - C b)) ↔ ‖z‖ ≠ ‖b‖ := by
  rw [isUnit_skewModEnd_iff_of_isAlgebraicConjClass (isAlgebraicConjClass_complexConj z),
    skewConjClass_complexConj]
  refine ⟨fun h heq ↦ h b heq.symm (by simp), fun hne c hc h0 ↦ ?_⟩
  have hcb : c = b := sub_eq_zero.mp (by simpa using h0)
  subst hcb
  exact hne hc.symm

private lemma skewEval_complexConj_quad (b c z : ℂ) :
    skewEval z (X (σ := complexConjAlgHom) (δ := 0) ^ 2 + C b * X + C c) =
      (‖z‖ : ℂ) ^ 2 + b * z + c := by
  simp [map_add, normPower_succ, conj_mul_self_complex]

private lemma natDegree_le_two_of_isIrreducible_complexConj
    {P : OreExtension complexConjAlgHom 0} (hP : OreExtension.IsIrreducible P) :
    P.natDegree ≤ 2 := by
  classical
  let R := OreExtension complexConjAlgHom 0
  let I : Ideal R := Ideal.span {P}
  let M := R ⧸ I
  have hsimp : IsSimpleModule R M := (isIrreducible_iff_isSimpleModule P).mp hP
  have hfd : FiniteDimensional ℂ M := finite_quotient_span_singleton hP.ne_zero
  have : Nontrivial M := (Module.finrank_pos_iff (R := ℂ) (M := M)).mp
    (by rw [finrank_quotient_span_singleton hP.ne_zero]; exact hP.one_le_natDegree)
  have hX2_comm : ∀ z : ℂ, (X : R) ^ 2 * C z = C z * (X : R) ^ 2 := fun z ↦ by
    calc
      (X : R) ^ 2 * C z = X * (X * C z) := by rw [sq, mul_assoc]
      _ = X * (C (star z) * X) := by simp [X_mul_C]
      _ = (X * C (star z)) * X := (mul_assoc _ _ _).symm
      _ = C z * (X : R) ^ 2 := by simp [X_mul_C, sq, mul_assoc]
  let T₂ : Module.End ℂ M :=
    { toFun := fun m ↦ ((X : R) ^ 2) • m
      map_add' := fun m₁ m₂ ↦ smul_add _ m₁ m₂
      map_smul' := fun z m ↦ by
        simp only [RingHom.id_apply]
        obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective I m
        change Submodule.Quotient.mk (p := I) ((X : R) ^ 2 * (z • q)) =
          Submodule.Quotient.mk (p := I) (z • ((X : R) ^ 2 * q))
        rw [smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, hX2_comm z, mul_assoc] }
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T₂
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_ne : v ≠ 0 := hv.2
  have hv_eq : ((X : R) ^ 2) • v = μ • v := hv.apply_eq_smul
  let S_fin : Finset M := {v, (X : R) • v}
  let W : Submodule ℂ M := Submodule.span ℂ (S_fin : Set M)
  have hvW : v ∈ W := Submodule.subset_span (by simp [S_fin])
  have hXvW : (X : R) • v ∈ W := Submodule.subset_span (by simp [S_fin])
  have hXW : ∀ w ∈ W, (X : R) • w ∈ W := fun w hw ↦ by
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [smul_add]; exact W.add_mem hx hy)
      (fun z x _ hx ↦ ?_) hw
    · simp only [S_fin, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact hXvW
      · rw [← mul_smul, ← sq, hv_eq]
        exact W.smul_mem μ hvW
    · obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective I x
      have hXz : (X : R) • (z • Submodule.Quotient.mk (p := I) q) =
          star z • ((X : R) • Submodule.Quotient.mk (p := I) q) := by
        change Submodule.Quotient.mk (p := I) ((X : R) * (z • q)) =
          Submodule.Quotient.mk (p := I) (star z • ((X : R) * q))
        rw [smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, X_mul_C]
        simp [mul_assoc]
      rw [hXz]
      exact W.smul_mem (star z) hx
  have hRW : ∀ (r : R), ∀ w ∈ W, r • w ∈ W := fun r ↦ by
    induction r using induction_on_mul with
    | C z =>
      intro w hw
      obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective I w
      have hCz : (C z : R) • Submodule.Quotient.mk (p := I) q =
          z • Submodule.Quotient.mk (p := I) q := by
        change Submodule.Quotient.mk (C z * q) = Submodule.Quotient.mk (z • q)
        rw [smul_eq_C_mul]
      rw [hCz]
      exact W.smul_mem z hw
    | X => exact hXW
    | add p q ihp ihq =>
      intro w hw
      rw [add_smul]
      exact W.add_mem (ihp w hw) (ihq w hw)
    | mul p q ihp ihq =>
      intro w hw
      rw [mul_smul]
      exact ihp _ (ihq w hw)
  let WR : Submodule R M :=
    { carrier := W
      add_mem' := W.add_mem
      zero_mem' := W.zero_mem
      smul_mem' := fun r w hw ↦ hRW r w hw }
  have hWR_ne : WR ≠ ⊥ := fun hbot ↦ hv_ne ((Submodule.mem_bot R).mp (hbot ▸ hvW))
  have hWR_top : WR = ⊤ := (eq_bot_or_eq_top WR).resolve_left hWR_ne
  have hW_top : W = ⊤ := SetLike.ext fun m ↦
    ⟨fun _ ↦ trivial, fun hm ↦ show m ∈ WR from hWR_top.symm ▸ hm⟩
  have hcard : S_fin.card ≤ 2 :=
    (Finset.card_insert_le v {(X : R) • v}).trans (by simp)
  have hW_rk : Module.finrank ℂ W ≤ 2 :=
    (finrank_span_finset_le_card S_fin).trans hcard
  rw [← finrank_quotient_span_singleton hP.ne_zero]
  calc
    Module.finrank ℂ M = Module.finrank ℂ (⊤ : Submodule ℂ M) := (finrank_top ℂ M).symm
    _ = Module.finrank ℂ W := by rw [hW_top]
    _ ≤ 2 := hW_rk

/-- **Classification of Monic Irreducibles in `ℂ[T; conj, 0]`**: an Ore polynomial `P` in
`ℂ[T; conj, 0]` is monic and irreducible if and only if either `P = X - C a` for some `a : ℂ` or
`P = X ^ 2 + C b * X + C c` for some `b, c : ℂ` with `(‖z‖ : ℂ) ^ 2 + b * z + c ≠ 0` for all
`z : ℂ`. -/
theorem monic_isIrreducible_complexConj_iff (P : OreExtension complexConjAlgHom 0) :
    P.Monic ∧ OreExtension.IsIrreducible P ↔
      (∃ a : ℂ, P = X - C a) ∨
        ∃ b c : ℂ, P = X ^ 2 + C b * X + C c ∧ ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 + b * z + c ≠ 0 := by
  refine ⟨fun ⟨hm, hirr⟩ ↦ ?_, ?_⟩
  · have h1 : 1 ≤ P.natDegree := hirr.one_le_natDegree
    have h2 : P.natDegree ≤ 2 := natDegree_le_two_of_isIrreducible_complexConj hirr
    rcases (show P.natDegree = 1 ∨ P.natDegree = 2 by omega) with hd1 | hd2
    · exact Or.inl ⟨-coeff P 0, eq_X_sub_C_of_monic_natDegree_eq_one hm hd1⟩
    · refine Or.inr ⟨coeff P 1, coeff P 0, eq_quad_of_monic_natDegree_eq_two hm hd2, fun z ↦ ?_⟩
      have hnz := (isIrreducible_of_natDegree_eq_two_iff hd2).mp hirr z
      rwa [eq_quad_of_monic_natDegree_eq_two hm hd2, skewEval_complexConj_quad] at hnz
  · rintro (⟨a, rfl⟩ | ⟨b, c, rfl, hnz⟩)
    · exact ⟨monic_X_sub_C a, isIrreducible_X_sub_C a⟩
    · obtain ⟨hm, hd⟩ := monic_and_natDegree_quad (σ := complexConjAlgHom) (δ := 0) b c
      refine ⟨hm, (isIrreducible_of_natDegree_eq_two_iff hd).mpr fun z ↦ ?_⟩
      rw [skewEval_complexConj_quad]
      exact hnz z

/-- If `(‖w‖ : ℂ) ^ 2 + b * w + c ≠ 0` for all `w : ℂ`, then the quadratic denominator
`(‖(‖z‖ : ℂ) ^ 2 + c‖ : ℂ) ^ 2 - (‖z * b‖ : ℂ) ^ 2` is nonzero for every `z : ℂ`. -/
theorem complexConj_quad_denom_ne_zero {b c : ℂ}
    (hnz : ∀ w : ℂ, (‖w‖ : ℂ) ^ 2 + b * w + c ≠ 0) (z : ℂ) :
    ((‖(‖z‖ : ℂ) ^ 2 + c‖ : ℂ) ^ 2 - (‖z * b‖ : ℂ) ^ 2) ≠ 0 := by
  intro h0
  have hreal : ‖(‖z‖ : ℂ) ^ 2 + c‖ ^ 2 - ‖z * b‖ ^ 2 = 0 := by
    exact_mod_cast h0
  have hnorm_eq : ‖(‖z‖ : ℂ) ^ 2 + c‖ = ‖z * b‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp hreal)
  by_cases hb : b = 0
  · subst hb
    simp only [mul_zero, norm_zero, norm_eq_zero] at hnorm_eq
    exact hnz z (by simpa [add_zero] using hnorm_eq)
  · let w : ℂ := -((‖z‖ : ℂ) ^ 2 + c) / b
    have hw_norm : ‖w‖ = ‖z‖ := by
      rw [norm_div, norm_neg, hnorm_eq, norm_mul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hb)]
    have hw_eval : (‖w‖ : ℂ) ^ 2 + b * w + c = 0 := by
      rw [hw_norm]
      dsimp only [w]
      rw [mul_div_cancel₀ _ hb]
      ring
    exact hnz w hw_eval

/-- Explicit evaluation of `skewModEnd z (X ^ 2 + C b * X + C c)` at
`((‖z‖ : ℂ) ^ 2 - b * z + star c) / ((‖(‖z‖ : ℂ) ^ 2 + c‖ : ℂ) ^ 2 - (‖z * b‖ : ℂ) ^ 2)` yields
`1` whenever `(‖w‖ : ℂ) ^ 2 + b * w + c ≠ 0` for all `w : ℂ`. -/
theorem skewModEnd_complexConj_quad_apply_eq_one {b c : ℂ}
    (hnz : ∀ w : ℂ, (‖w‖ : ℂ) ^ 2 + b * w + c ≠ 0) (z : ℂ) :
    skewModEnd z (X (σ := complexConjAlgHom) (δ := 0) ^ 2 + C b * X + C c)
      (((‖z‖ : ℂ) ^ 2 - b * z + star c) /
        ((‖(‖z‖ : ℂ) ^ 2 + c‖ : ℂ) ^ 2 - (‖z * b‖ : ℂ) ^ 2)) = 1 := by
  let A : ℂ := (‖z‖ : ℂ) ^ 2 + c
  let B : ℂ := b * z
  let den : ℂ := (‖A‖ : ℂ) ^ 2 - (‖z * b‖ : ℂ) ^ 2
  have hden_ne : den ≠ 0 := complexConj_quad_denom_ne_zero hnz z
  have hden_star : star den = den := by
    simp [den, Complex.conj_ofReal]
  let num : ℂ := (‖z‖ : ℂ) ^ 2 - b * z + star c
  have hnum_eq : num = star A - B := by
    have hzr : star (‖z‖ : ℂ) = (‖z‖ : ℂ) := Complex.conj_ofReal ‖z‖
    simp only [num, A, B, star_add, star_pow, hzr]
    ring
  have hX2_apply : ∀ x : ℂ,
      skewModEnd z (X (σ := complexConjAlgHom) (δ := 0) ^ 2) x = (‖z‖ : ℂ) ^ 2 * x := fun x ↦ by
    rw [sq, map_mul, mul_apply_eq_comp, skewModEnd_X_apply, skewModEnd_X_apply]
    simp only [complexConjAlgHom_apply, SigmaDerivation.coe_zero, Pi.zero_apply, add_zero,
      star_mul, star_star]
    calc
      (star z * x) * z = x * (star z * z) := by ring
      _ = (‖z‖ : ℂ) ^ 2 * x := by rw [star_mul_self_complex, mul_comm]
  change skewModEnd z (X (σ := complexConjAlgHom) (δ := 0) ^ 2 + C b * X + C c) (num / den) = 1
  rw [map_add, map_add, map_mul, LinearMap.add_apply, LinearMap.add_apply, mul_apply_eq_comp,
    hX2_apply, skewModEnd_C_apply, skewModEnd_X_apply, skewModEnd_C_apply]
  simp only [complexConjAlgHom_apply, SigmaDerivation.coe_zero, Pi.zero_apply, add_zero]
  have hcomb : (‖z‖ : ℂ) ^ 2 * (num / den) + b * (star (num / den) * z) + c * (num / den) =
      (A * num + B * star num) / den := by
    rw [star_div₀, hden_star]
    simp only [A, B]
    ring
  rw [hcomb, hnum_eq, star_sub, star_star]
  have htop : A * (star A - B) + B * (A - star B) = den := by
    have hBB : B * star B = (‖z * b‖ : ℂ) ^ 2 := by
      rw [mul_star_self_complex, show B = z * b from mul_comm b z]
    calc
      A * (star A - B) + B * (A - star B) = A * star A - B * star B := by ring
      _ = den := by rw [mul_star_self_complex, hBB]
  rw [htop, div_self hden_ne]

/-- For every everywhere-nonvanishing quadratic `X ^ 2 + C b * X + C c` in `ℂ[T; conj, 0]`,
`skewModEnd z (X ^ 2 + C b * X + C c)` is a unit at every `z : ℂ`. -/
theorem isUnit_skewModEnd_complexConj_quad {b c : ℂ}
    (hnz : ∀ w : ℂ, (‖w‖ : ℂ) ^ 2 + b * w + c ≠ 0) (z : ℂ) :
    IsUnit (skewModEnd z (X (σ := complexConjAlgHom) (δ := 0) ^ 2 + C b * X + C c)) := by
  rw [isUnit_skewModEnd_iff_of_isAlgebraicConjClass (isAlgebraicConjClass_complexConj z)]
  intro w _
  rw [skewEval_complexConj_quad]
  exact hnz w

end ComplexConj

/-! ### 4. Real quaternions `ℍ[T]` -/

section Quaternions

/-- The identity `ℝ`-algebra endomorphism `ℍ →ₐ[ℝ] ℍ` defining central-indeterminate polynomials
`ℍ[T] = OreExtension quatIdAlgHom 0`. -/
abbrev quatIdAlgHom : ℍ →ₐ[ℝ] ℍ :=
  AlgHom.id ℝ ℍ

/-- The division ring `ℍ` of real quaternions is finite-dimensional over its center
`Subfield.center ℍ`. -/
instance instFiniteDimensionalCenterQuat : FiniteDimensional (Subfield.center ℍ) ℍ := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℝ) (M := ℍ)
  refine ⟨⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  have hx : x ∈ Submodule.span ℝ (s : Set ℍ) := hs.symm ▸ Submodule.mem_top
  refine Submodule.span_induction
    (p := fun y _ ↦ y ∈ Submodule.span (Subfield.center ℍ) (s : Set ℍ))
    (fun y hy ↦ Submodule.subset_span hy) (zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ add_mem h₁ h₂) (fun r y _ hy ↦ ?_) hx
  let r' : Subfield.center ℍ :=
    ⟨algebraMap ℝ ℍ r, Subfield.mem_center_iff.mpr fun g ↦ (Algebra.commutes r g).symm⟩
  have hsmul : r • y = r' • y := Algebra.smul_def r y
  rw [hsmul]
  exact Submodule.smul_mem _ _ hy

/-- Every conjugacy class in `ℍ` is `(id, 0)`-algebraic. -/
theorem isAlgebraicConjClass_quat (q₀ : ℍ) : IsAlgebraicConjClass quatIdAlgHom 0 q₀ :=
  isAlgebraicConjClass_id_zero_of_finiteDimensional_center q₀

/-- Evaluation `q ^ 2 - (2 * q₀.re) • q + algebraMap ℝ ℍ (Quaternion.normSq q₀)` of the real
characteristic quadratic polynomial of `q₀ : ℍ` at `q : ℍ`. -/
def quatCharEval (q₀ q : ℍ) : ℍ :=
  q ^ 2 - (2 * q₀.re) • q + algebraMap ℝ ℍ (Quaternion.normSq q₀)

/-- Defining formula for `quatCharEval`. -/
theorem quatCharEval_def (q₀ q : ℍ) :
    quatCharEval q₀ q = q ^ 2 - (2 * q₀.re) • q + algebraMap ℝ ℍ (Quaternion.normSq q₀) :=
  rfl

/-- Norm-squared formulation
`quatCharEval q₀ q = q ^ 2 - (2 * q₀.re) • q + algebraMap ℝ ℍ (‖q₀‖ ^ 2)`. -/
theorem quatCharEval_eq_norm (q₀ q : ℍ) :
    quatCharEval q₀ q = q ^ 2 - (2 * q₀.re) • q + algebraMap ℝ ℍ (‖q₀‖ ^ 2) := by
  rw [quatCharEval_def, Quaternion.normSq_eq_norm_mul_self, ← sq ‖q₀‖]

/-- Every quaternion `q : ℍ` annihilates its own characteristic quadratic `quatCharEval q`. -/
@[simp, grind =]
theorem quatCharEval_self (q : ℍ) : quatCharEval q q = 0 := by
  ext <;> simp [quatCharEval_def, sq, Quaternion.normSq_def'] <;> ring

private lemma re_mul_comm_quat (a b : ℍ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]
  ring

/-- Two quaternions `q₀, q : ℍ` are conjugate if and only if `q.re = q₀.re` and
`Quaternion.normSq q = Quaternion.normSq q₀`. -/
theorem isSkewConj_quat_iff (q₀ q : ℍ) :
    IsSkewConj quatIdAlgHom 0 q₀ q ↔
      q.re = q₀.re ∧ Quaternion.normSq q = Quaternion.normSq q₀ := by
  rw [isSkewConj_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨hre, hnsq⟩ ↦ ?_⟩
  · rw [skewConj_id_zero] at hu
    subst hu
    refine ⟨?_, ?_⟩
    · rw [mul_assoc, re_mul_comm_quat, mul_assoc q₀, Units.inv_mul, mul_one]
    · rw [map_mul, map_mul, mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]
  · let x : ℍ := q₀.im
    let y : ℍ := q.im
    have hnsq_im : Quaternion.normSq y = Quaternion.normSq x := by
      have h1 := Quaternion.normSq_def' q
      have h2 := Quaternion.normSq_def' q₀
      have hx := Quaternion.normSq_def' x
      have hy := Quaternion.normSq_def' y
      rw [hre] at h1
      simp only [x, y, Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im,
        Quaternion.imK_im] at hx hy ⊢
      linarith
    have h_im_to_full : ∀ u : ℍˣ, (u : ℍ) * x = y * (u : ℍ) →
        skewConj quatIdAlgHom 0 u q₀ = q := fun u hux ↦ by
      rw [skewConj_eq_iff]
      simp only [AlgHom.id_apply, SigmaDerivation.coe_zero, Pi.zero_apply, add_zero]
      conv_lhs => rw [← Quaternion.re_add_im q₀]
      conv_rhs => rw [← Quaternion.re_add_im q]
      rw [hre, mul_add, add_mul, hux, Quaternion.coe_commutes]
    by_cases hyx : y + x = 0
    · have hy_neg : y = -x := eq_neg_of_add_eq_zero_left hyx
      by_cases hx0 : x = 0
      · have hq_eq : q = q₀ := by
          rw [← Quaternion.re_add_im q, ← Quaternion.re_add_im q₀, hre]
          change ↑q₀.re + y = ↑q₀.re + x
          rw [hy_neg, hx0, neg_zero]
        subst hq_eq
        exact ⟨1, skewConj_one q⟩
      · by_cases hab : x.imI ≠ 0 ∨ x.imJ ≠ 0
        · let v : ℍ := ⟨0, -x.imJ, x.imI, 0⟩
          have hv_ne : v ≠ 0 := fun h0 ↦ by
            rcases hab with ha | hb
            · exact ha (by simpa [v] using congrArg QuaternionAlgebra.imJ h0)
            · exact hb (neg_eq_zero.mp (by simpa [v] using congrArg QuaternionAlgebra.imI h0))
          refine ⟨Units.mk0 v hv_ne, h_im_to_full _ ?_⟩
          have hxr : x.re = 0 := Quaternion.re_im q₀
          rw [Units.val_mk0, hy_neg]
          ext <;> simp [v, hxr] <;> ring
        · push Not at hab
          have hc_ne : x.imK ≠ 0 := fun hc0 ↦ hx0 <| by
            simp only [x, Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im] at hab hc0
            ext <;> simp [x, hab.1, hab.2, hc0]
          let v : ℍ := ⟨0, 1, 0, 0⟩
          have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero (congrArg QuaternionAlgebra.imI h0)
          refine ⟨Units.mk0 v hv_ne, h_im_to_full _ ?_⟩
          have hxr : x.re = 0 := Quaternion.re_im q₀
          rw [Units.val_mk0, hy_neg]
          ext <;> simp [v, hxr, hab.1, hab.2]
    · refine ⟨Units.mk0 (y + x) hyx, h_im_to_full _ ?_⟩
      rw [Units.val_mk0, add_mul, mul_add, ← sq x, ← sq y]
      have hx2 : x ^ 2 = -↑(Quaternion.normSq x) := by
        simpa [x] using Quaternion.im_sq q₀
      have hy2 : y ^ 2 = -↑(Quaternion.normSq x) := by
        rw [← hnsq_im]
        simpa [y] using Quaternion.im_sq q
      rw [hx2, hy2, add_comm]

/-- `quatCharEval q₀ q = 0` holds if and only if `q` is conjugate to `q₀` in `ℍ`. -/
theorem quatCharEval_eq_zero_iff_isSkewConj (q₀ q : ℍ) :
    quatCharEval q₀ q = 0 ↔ IsSkewConj quatIdAlgHom 0 q₀ q := by
  rw [isSkewConj_quat_iff]
  refine ⟨fun h0 ↦ ?_, fun ⟨hre, hnsq⟩ ↦ ?_⟩
  · have hdiff : quatCharEval q₀ q - quatCharEval q q = 0 := by
      rw [h0, quatCharEval_self, sub_zero]
    have hexp : quatCharEval q₀ q - quatCharEval q q =
        (2 * (q.re - q₀.re)) • q +
          algebraMap ℝ ℍ (Quaternion.normSq q₀ - Quaternion.normSq q) := by
      ext <;> simp [quatCharEval_def, sq, Quaternion.normSq_def'] <;> ring
    rw [hexp] at hdiff
    by_cases him : q.im = 0
    · have hqi0 : q.imI = 0 := congrArg QuaternionAlgebra.imI him
      have hqj0 : q.imJ = 0 := congrArg QuaternionAlgebra.imJ him
      have hqk0 : q.imK = 0 := congrArg QuaternionAlgebra.imK him
      have hre0 : (quatCharEval q₀ q).re = 0 := by rw [h0, Quaternion.re_zero]
      simp only [quatCharEval_def, sq, Quaternion.re_add, Quaternion.re_sub, Quaternion.re_mul,
        Quaternion.re_smul, Quaternion.algebraMap_def, Quaternion.re_coe, smul_eq_mul,
        Quaternion.normSq_def', hqi0, hqj0, hqk0] at hre0
      have hre_eq : q.re = q₀.re := by
        nlinarith [sq_nonneg (q.re - q₀.re), sq_nonneg q₀.imI, sq_nonneg q₀.imJ, sq_nonneg q₀.imK]
      have hi0 : q₀.imI = 0 := by
        nlinarith [sq_nonneg (q.re - q₀.re), sq_nonneg q₀.imI, sq_nonneg q₀.imJ, sq_nonneg q₀.imK]
      have hj0 : q₀.imJ = 0 := by
        nlinarith [sq_nonneg (q.re - q₀.re), sq_nonneg q₀.imI, sq_nonneg q₀.imJ, sq_nonneg q₀.imK]
      have hk0 : q₀.imK = 0 := by
        nlinarith [sq_nonneg (q.re - q₀.re), sq_nonneg q₀.imI, sq_nonneg q₀.imJ, sq_nonneg q₀.imK]
      refine ⟨hre_eq, ?_⟩
      rw [Quaternion.normSq_def', Quaternion.normSq_def', hre_eq, hqi0, hqj0, hqk0, hi0, hj0, hk0]
    · have him_zero : (2 * (q.re - q₀.re)) • q.im = 0 := by
        simpa [Quaternion.im_zero] using congrArg Quaternion.im hdiff
      have hre_eq : q.re = q₀.re := by
        rcases smul_eq_zero.mp him_zero with h2 | hqim
        · linarith
        · exact absurd hqim him
      refine ⟨hre_eq, ?_⟩
      rw [hre_eq, sub_self, mul_zero, zero_smul, zero_add] at hdiff
      have hsub : Quaternion.normSq q₀ - Quaternion.normSq q = 0 :=
        Quaternion.algebraMap_injective (hdiff.trans (map_zero _).symm)
      exact (sub_eq_zero.mp hsub).symm
  · rw [quatCharEval_def, ← hre, ← hnsq, ← quatCharEval_def, quatCharEval_self]

/-- When `q₀.im = 0`, the conjugacy class of `q₀` in `ℍ` is the singleton `{q₀}`. -/
theorem skewConjClass_quat_eq_singleton {q₀ : ℍ} (him : q₀.im = 0) :
    skewConjClass quatIdAlgHom 0 q₀ = {q₀} := by
  ext q
  rw [Set.mem_singleton_iff, ← isSkewConj_def, isSkewConj_quat_iff]
  refine ⟨fun ⟨hre, hnsq⟩ ↦ ?_, fun hq ↦ by subst hq; exact ⟨rfl, rfl⟩⟩
  have hi0 : q₀.imI = 0 := congrArg QuaternionAlgebra.imI him
  have hj0 : q₀.imJ = 0 := congrArg QuaternionAlgebra.imJ him
  have hk0 : q₀.imK = 0 := congrArg QuaternionAlgebra.imK him
  rw [Quaternion.normSq_def', Quaternion.normSq_def', hre, hi0, hj0, hk0] at hnsq
  ext
  · exact hre
  · rw [hi0]; nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  · rw [hj0]; nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  · rw [hk0]; nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

/-- Homeomorphism from the quaternionic conjugacy class `skewConjClass quatIdAlgHom 0 q₀` onto the
Euclidean `2`-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) ‖q₀.im‖` given by projecting
onto the imaginary coordinates `(imI, imJ, imK)`. -/
def skewConjClassQuatHomeomorphSphere (q₀ : ℍ) :
    skewConjClass quatIdAlgHom 0 q₀ ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) ‖q₀.im‖ where
  toFun q := ⟨!₂[q.1.imI, q.1.imJ, q.1.imK], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, sq ‖q₀.im‖,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    obtain ⟨hre, hnsq⟩ := (isSkewConj_quat_iff q₀ q.1).mp q.2
    rw [Quaternion.normSq_def', Quaternion.normSq_def', hre] at hnsq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Quaternion.re_im,
      Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im]
    linarith⟩
  invFun v := ⟨⟨q₀.re, v.1 0, v.1 1, v.1 2⟩, (isSkewConj_quat_iff q₀ _).mpr ⟨rfl, by
    have hv : ‖v.1‖ = ‖q₀.im‖ := mem_sphere_zero_iff_norm.mp v.2
    have hv_sq : (v.1 0) ^ 2 + (v.1 1) ^ 2 + (v.1 2) ^ 2 =
        q₀.imI ^ 2 + q₀.imJ ^ 2 + q₀.imK ^ 2 := by
      have h1 : ‖v.1‖ ^ 2 = (v.1 0) ^ 2 + (v.1 1) ^ 2 + (v.1 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have h2 : ‖q₀.im‖ ^ 2 = q₀.imI ^ 2 + q₀.imJ ^ 2 + q₀.imK ^ 2 := by
        rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        simp
      linarith [hv ▸ h1]
    rw [Quaternion.normSq_def', Quaternion.normSq_def']
    dsimp only
    linarith⟩⟩
  left_inv q := by
    obtain ⟨hre, _⟩ := (isSkewConj_quat_iff q₀ q.1).mp q.2
    ext <;> simp [hre]
  right_inv v := by
    ext ⟨i, hi⟩
    rcases i with _ | _ | _ | i <;> first | rfl | omega
  continuous_toFun := by
    refine Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)) _
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · exact Quaternion.continuous_imI.comp continuous_subtype_val
    · exact Quaternion.continuous_imJ.comp continuous_subtype_val
    · exact Quaternion.continuous_imK.comp continuous_subtype_val
    · omega
  continuous_invFun := by
    have hmap : Continuous (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) ‖q₀.im‖ ↦
        Quaternion.linearIsometryEquivTuple.symm !₂[q₀.re, v.1 0, v.1 1, v.1 2]) := by
      refine Quaternion.linearIsometryEquivTuple.symm.continuous.comp
        ((PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_))
      rcases i with ⟨_ | _ | _ | _ | i, hi⟩
      · exact continuous_const
      · exact (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
      · exact (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
      · exact (PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val
      · omega
    exact Continuous.subtype_mk hmap _

@[simp, grind =]
theorem skewConjClassQuatHomeomorphSphere_apply (q₀ : ℍ)
    (q : skewConjClass quatIdAlgHom 0 q₀) :
    (skewConjClassQuatHomeomorphSphere q₀ q : EuclideanSpace ℝ (Fin 3)) =
      !₂[q.1.imI, q.1.imJ, q.1.imK] :=
  rfl

@[simp, grind =]
theorem skewConjClassQuatHomeomorphSphere_symm_apply (q₀ : ℍ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) ‖q₀.im‖) :
    ((skewConjClassQuatHomeomorphSphere q₀).symm v : ℍ) =
      ⟨q₀.re, v.1 0, v.1 1, v.1 2⟩ :=
  rfl

/-- When `q₀.im ≠ 0`, `‖q₀.im‖ > 0` and `skewConjClass quatIdAlgHom 0 q₀` is homeomorphic to the
Euclidean `2`-sphere of positive radius `‖q₀.im‖`. -/
theorem skewConjClass_quat_homeomorph_sphere {q₀ : ℍ} (him : q₀.im ≠ 0) :
    0 < ‖q₀.im‖ ∧
      Nonempty (skewConjClass quatIdAlgHom 0 q₀ ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) ‖q₀.im‖) :=
  ⟨norm_pos_iff.mpr him, ⟨skewConjClassQuatHomeomorphSphere q₀⟩⟩

/-- Every conjugacy class in `ℍ` is either a singleton `{q₀}` or homeomorphic to a Euclidean
`2`-sphere of positive radius `‖q₀.im‖`. -/
theorem skewConjClass_quat_singleton_or_sphere (q₀ : ℍ) :
    skewConjClass quatIdAlgHom 0 q₀ = {q₀} ∨
      (0 < ‖q₀.im‖ ∧
        Nonempty (skewConjClass quatIdAlgHom 0 q₀ ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) ‖q₀.im‖)) := by
  by_cases him : q₀.im = 0
  · exact Or.inl (skewConjClass_quat_eq_singleton him)
  · exact Or.inr (skewConjClass_quat_homeomorph_sphere him)

/-- If `q` is not conjugate to `q₀` in `ℍ`, then `quatCharEval q₀ q ≠ 0`. -/
theorem quatCharEval_ne_zero_of_not_isSkewConj {q₀ q : ℍ}
    (h : ¬ IsSkewConj quatIdAlgHom 0 q₀ q) :
    quatCharEval q₀ q ≠ 0 :=
  mt (quatCharEval_eq_zero_iff_isSkewConj q₀ q).mp h

/-- Quaternionic Cauchy–Fueter solution `(q - star q₀) * (quatCharEval q₀ q)⁻¹` to the linear
metro equation `x * q - q₀ * x = 1` whenever `q` is not conjugate to `q₀`. -/
theorem quat_linear_metro_eq_one {q₀ q : ℍ} (h : ¬ IsSkewConj quatIdAlgHom 0 q₀ q) :
    (q - star q₀) * (quatCharEval q₀ q)⁻¹ * q -
      q₀ * ((q - star q₀) * (quatCharEval q₀ q)⁻¹) = 1 := by
  let D : ℍ := quatCharEval q₀ q
  have hD_ne : D ≠ 0 := quatCharEval_ne_zero_of_not_isSkewConj h
  have hDq : D * q = q * D := by
    simp only [D, quatCharEval_def, add_mul, mul_add, sub_mul, mul_sub, sq, mul_assoc,
      smul_mul_assoc, mul_smul_comm, Algebra.commutes]
  have hDinv_q : D⁻¹ * q = q * D⁻¹ := by
    calc
      D⁻¹ * q = D⁻¹ * (q * (D * D⁻¹)) := by rw [mul_inv_cancel₀ hD_ne, mul_one]
      _ = D⁻¹ * (D * (q * D⁻¹)) := by rw [← mul_assoc q D, ← hDq, mul_assoc]
      _ = q * D⁻¹ := by rw [inv_mul_cancel_left₀ hD_ne]
  have hnum : (q - star q₀) * q - q₀ * (q - star q₀) = D := by
    calc
      (q - star q₀) * q - q₀ * (q - star q₀)
        = q ^ 2 - (star q₀ + q₀) * q + q₀ * star q₀ := by
          simp only [sub_mul, mul_sub, add_mul, sq]
          abel
      _ = D := by
          rw [Quaternion.star_add_self', Quaternion.coe_mul_eq_smul, Quaternion.self_mul_star,
            ← Quaternion.algebraMap_def, ← quatCharEval_def]
  change (q - star q₀) * D⁻¹ * q - q₀ * ((q - star q₀) * D⁻¹) = 1
  calc
    (q - star q₀) * D⁻¹ * q - q₀ * ((q - star q₀) * D⁻¹)
      = (q - star q₀) * (D⁻¹ * q) - (q₀ * (q - star q₀)) * D⁻¹ := by
        rw [mul_assoc (q - star q₀), mul_assoc q₀]
    _ = ((q - star q₀) * q - q₀ * (q - star q₀)) * D⁻¹ := by
        rw [hDinv_q, ← mul_assoc (q - star q₀) q D⁻¹, ← sub_mul]
    _ = 1 := by rw [hnum, mul_inv_cancel₀ hD_ne]

/-- Evaluating `skewModEnd q (X - C q₀)` at `(q - star q₀) * (quatCharEval q₀ q)⁻¹` yields `1`
whenever `q` is not conjugate to `q₀`. -/
theorem skewModEnd_quat_X_sub_C_apply_eq_one {q₀ q : ℍ}
    (h : ¬ IsSkewConj quatIdAlgHom 0 q₀ q) :
    skewModEnd q (X (σ := quatIdAlgHom) (δ := 0) - C q₀)
      ((q - star q₀) * (quatCharEval q₀ q)⁻¹) = 1 := by
  rw [map_sub, LinearMap.sub_apply, skewModEnd_X_apply, skewModEnd_C_apply]
  simpa using quat_linear_metro_eq_one h

/-- In `ℍ[T]`, `skewModEnd q (X - C q₀)` is invertible if and only if `q` is not conjugate to
`q₀`. -/
theorem isUnit_skewModEnd_quat_X_sub_C_iff (q q₀ : ℍ) :
    IsUnit (skewModEnd q (X (σ := quatIdAlgHom) (δ := 0) - C q₀)) ↔
      ¬ IsSkewConj quatIdAlgHom 0 q₀ q := by
  rw [isUnit_skewModEnd_iff_of_isAlgebraicConjClass (isAlgebraicConjClass_quat q)]
  refine ⟨fun h hconj ↦ h q₀ hconj.symm (by simp), fun h c hc h0 ↦ ?_⟩
  have hcq : c = q₀ := sub_eq_zero.mp (by simpa using h0)
  subst hcq
  exact h (IsSkewConj.symm hc)

/-! ### 5. Niven's theorem and monic linear factorization over `ℍ[T]` -/

private lemma X_comm_quat (Q : OreExtension quatIdAlgHom 0) :
    (X : OreExtension quatIdAlgHom 0) * Q = Q * X := by
  induction Q using induction_on_mul with
  | C q => simp [X_mul_C]
  | X => rfl
  | add p q ihp ihq => rw [mul_add, add_mul, ihp, ihq]
  | mul p q ihp ihq => rw [← mul_assoc, ihp, mul_assoc, ihq, ← mul_assoc]

private lemma aeval_X_comm_quat (f : Polynomial ℝ) (Q : OreExtension quatIdAlgHom 0) :
    Polynomial.aeval (X : OreExtension quatIdAlgHom 0) f * Q =
      Q * Polynomial.aeval (X : OreExtension quatIdAlgHom 0) f := by
  induction f using Polynomial.induction_on' with
  | add f g ihf ihg => rw [map_add, add_mul, mul_add, ihf, ihg]
  | monomial n r =>
    rw [Polynomial.aeval_monomial, Algebra.commutes]
    have hpow : ∀ m : ℕ, (X : OreExtension quatIdAlgHom 0) ^ m * Q = Q * X ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, X_comm_quat, mul_assoc, ← pow_succ']
    rw [← mul_assoc, ← Algebra.commutes, mul_assoc, hpow n, ← mul_assoc, Algebra.commutes r Q,
      mul_assoc, Algebra.commutes r (X ^ n), ← mul_assoc]

private lemma exists_monic_irreducible_aeval_mem_span_quat {P : OreExtension quatIdAlgHom 0}
    (hP : OreExtension.IsIrreducible P) :
    ∃ μ : Polynomial ℝ, μ.Monic ∧ Irreducible μ ∧ μ.natDegree ≤ 2 ∧ 0 < μ.natDegree ∧
      Polynomial.aeval (X : OreExtension quatIdAlgHom 0) μ ∈ Ideal.span {P} := by
  classical
  let R := OreExtension quatIdAlgHom 0
  let I : Ideal R := Ideal.span {P}
  let M := R ⧸ I
  have : IsSimpleModule R M := (isIrreducible_iff_isSimpleModule P).mp hP
  let φ : Polynomial ℝ →ₐ[ℝ] R := Polynomial.aeval (X : R)
  let Ψ : Polynomial ℝ →+* Module.End R M :=
    { toFun := fun f ↦
        { toFun := fun m ↦ (φ f) • m
          map_add' := fun m₁ m₂ ↦ smul_add (φ f) m₁ m₂
          map_smul' := fun Q m ↦ by
            simp only [RingHom.id_apply, ← mul_smul]
            rw [show φ f * Q = Q * φ f from aeval_X_comm_quat f Q] }
      map_one' := LinearMap.ext fun m ↦ by simp
      map_mul' := fun f g ↦ LinearMap.ext fun m ↦ by
        change φ (f * g) • m = φ f • (φ g • m)
        rw [map_mul, mul_smul]
      map_zero' := LinearMap.ext fun m ↦ by simp
      map_add' := fun f g ↦ LinearMap.ext fun m ↦ by simp [add_smul] }
  let eM : M ≃ₗ[ℝ] (Fin P.natDegree → Fin 4 → ℝ) :=
    ((quotSpanEquivFin hP.ne_zero).restrictScalars ℝ).trans
      (LinearEquiv.piCongrRight fun _ ↦ QuaternionAlgebra.linearEquivTuple (-1) 0 (-1))
  have hfinM : FiniteDimensional ℝ M := Module.Finite.equiv eM.symm
  have hrkM : Module.finrank ℝ M = P.natDegree * 4 := by
    rw [eM.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      Module.finrank_fin_fun]
  let N : ℕ := P.natDegree * 4 + 1
  let evFin : (Fin N → ℝ) →ₗ[ℝ] M :=
    { toFun := fun c ↦
        Submodule.Quotient.mk (p := I) (φ (∑ i : Fin N, Polynomial.monomial (i : ℕ) (c i)))
      map_add' := fun c₁ c₂ ↦ by simp [Finset.sum_add_distrib, map_add]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← Submodule.Quotient.mk_smul, ← AlgHom.map_smul_of_tower, Finset.smul_sum]
        congr 2
        exact Finset.sum_congr rfl fun i _ ↦ (Polynomial.smul_monomial r (i : ℕ) (c i)).symm }
  have hnot_inj : ¬ Function.Injective evFin := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, hrkM] at hle
    omega
  obtain ⟨c₀, hc₀_ker, hc₀_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_eq_bot.not.mpr hnot_inj)
  let f₀ : Polynomial ℝ := ∑ i : Fin N, Polynomial.monomial (i : ℕ) (c₀ i)
  have hf₀_ne : f₀ ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc₀_ne
    intro hf0
    have hci := congrArg (Polynomial.lcoeff ℝ (i : ℕ)) hf0
    simp only [f₀, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial,
      map_zero] at hci
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Fin.ext_iff.not.mp hji])
      (fun hm ↦ absurd (Finset.mem_univ i) hm)] at hci
    simp only [Finsupp.single_eq_same] at hci
    exact hi hci
  have hΨf₀ : Ψ f₀ = 0 := by
    refine LinearMap.ext fun m ↦ ?_
    obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective I m
    have hmk1 : Ψ f₀ (Submodule.Quotient.mk (p := I) 1) = 0 := by
      change Submodule.Quotient.mk (p := I) (φ f₀ * 1) = 0
      rw [mul_one]
      exact LinearMap.mem_ker.mp hc₀_ker
    have hQm : Submodule.Quotient.mk (p := I) Q = Q • Submodule.Quotient.mk (p := I) 1 := by
      change Submodule.Quotient.mk Q = Submodule.Quotient.mk (Q * 1)
      rw [mul_one]
    rw [hQm, map_smul, hmk1, smul_zero, LinearMap.zero_apply]
  let P_ker : ℕ → Prop := fun d ↦ ∃ g : Polynomial ℝ, g ≠ 0 ∧ Ψ g = 0 ∧ g.natDegree = d
  have hP_ker : ∃ d, P_ker d := ⟨f₀.natDegree, f₀, hf₀_ne, hΨf₀, rfl⟩
  let d := Nat.find hP_ker
  obtain ⟨g, hg_ne, hΨg, hg_deg⟩ : P_ker d := Nat.find_spec hP_ker
  have hmin : ∀ h : Polynomial ℝ, h ≠ 0 → Ψ h = 0 → d ≤ h.natDegree :=
    fun h hh_ne hΨh ↦ Nat.find_min' hP_ker ⟨h, hh_ne, hΨh, rfl⟩
  have isUnit_of_deg0 : ∀ p : Polynomial ℝ, p ≠ 0 → p.natDegree = 0 → IsUnit p :=
    fun p hp_ne hp0 ↦ by
      have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
      have hc_ne : p.coeff 0 ≠ 0 := fun h0 ↦ hp_ne (by rw [hpC, h0, map_zero])
      exact hpC ▸ (isUnit_iff_ne_zero.mpr hc_ne).map Polynomial.C
  have hd_pos : 0 < d := by
    by_contra hd0
    have hΨ_unit : IsUnit (Ψ g) := (isUnit_of_deg0 g hg_ne (by omega)).map Ψ
    rw [hΨg] at hΨ_unit
    exact not_isUnit_zero hΨ_unit
  have hg_irr : Irreducible g := by
    refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hg_ne)
      have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hg_ne)
      have hmul0 : Ψ a * Ψ b = 0 := by rw [← map_mul, ← hab, hΨg]
      have hdeg_ab : d = a.natDegree + b.natDegree := by
        rw [← hg_deg, hab, Polynomial.natDegree_mul ha_ne hb_ne]
      rcases mul_eq_zero.mp hmul0 with hΨa | hΨb
      · have hle := hmin a ha_ne hΨa
        exact Or.inr (isUnit_of_deg0 b hb_ne (by omega))
      · have hle := hmin b hb_ne hΨb
        exact Or.inl (isUnit_of_deg0 a ha_ne (by omega))
  have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  let μ : Polynomial ℝ := Polynomial.C g.leadingCoeff⁻¹ * g
  have hμ_monic : μ.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc_ne]
  have hC_unit : IsUnit (Polynomial.C g.leadingCoeff⁻¹) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne)).map Polynomial.C
  have hμ_irr : Irreducible μ :=
    (Associated.irreducible_iff ⟨hC_unit.unit, by simp [μ, mul_comm]⟩).mp hg_irr
  have hμ_deg_le : μ.natDegree ≤ 2 := hμ_irr.natDegree_le_two
  have hμ_deg_eq : μ.natDegree = d := by
    rw [Polynomial.natDegree_mul hC_unit.ne_zero hg_ne, Polynomial.natDegree_C, zero_add, hg_deg]
  have hφμ_mem : φ μ ∈ I := by
    have h0 : Ψ μ (Submodule.Quotient.mk (p := I) 1) = 0 := by
      rw [show μ = Polynomial.C g.leadingCoeff⁻¹ * g from rfl, map_mul, hΨg, mul_zero,
        LinearMap.zero_apply]
    change Submodule.Quotient.mk (p := I) (φ μ * 1) = 0 at h0
    rwa [mul_one, Submodule.Quotient.mk_eq_zero] at h0
  exact ⟨μ, hμ_monic, hμ_irr, hμ_deg_le, hμ_deg_eq ▸ hd_pos, hφμ_mem⟩

/-- **Niven's Irreducibility Theorem for `ℍ[T]`**: every irreducible polynomial in
`ℍ[T] = OreExtension quatIdAlgHom 0` has degree `1`. -/
theorem natDegree_eq_one_of_isIrreducible_quat {P : OreExtension quatIdAlgHom 0}
    (hP : OreExtension.IsIrreducible P) :
    P.natDegree = 1 := by
  let R := OreExtension quatIdAlgHom 0
  let φ : Polynomial ℝ →ₐ[ℝ] R := Polynomial.aeval (X : R)
  obtain ⟨μ, hμ_monic, hμ_irr, hμ_deg_le, hμ_deg_pos, hφμ_mem⟩ :=
    exists_monic_irreducible_aeval_mem_span_quat hP
  obtain ⟨S, hSP⟩ := Ideal.mem_span_singleton'.mp hφμ_mem
  have h1 : 1 ≤ P.natDegree := hP.one_le_natDegree
  rcases (show μ.natDegree = 1 ∨ μ.natDegree = 2 by omega) with hd1 | hd2
  · have hμ_eq : μ = Polynomial.X + Polynomial.C (μ.coeff 0) := by
      have h := Polynomial.eq_X_add_C_of_natDegree_le_one hd1.le
      have hlc1 : μ.coeff 1 = 1 := by rw [← hd1]; exact hμ_monic
      conv_lhs => rw [h, hlc1, map_one, one_mul]
    have hφμ_eq : φ μ = X + C (algebraMap ℝ ℍ (μ.coeff 0)) := by
      conv_lhs => rw [hμ_eq]
      dsimp only [φ, R]
      rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C, OreExtension.algebraMap_apply]
    have hφμ_deg : (φ μ).natDegree = 1 := by
      rw [hφμ_eq, show (X : R) + C (algebraMap ℝ ℍ (μ.coeff 0)) =
        X - C (-algebraMap ℝ ℍ (μ.coeff 0)) by rw [map_neg, sub_neg_eq_add], natDegree_X_sub_C]
    have hφμ_ne : φ μ ≠ 0 := fun h0 ↦ by simp [h0] at hφμ_deg
    have hdeg_mul := natDegree_mul quatIdAlgHom.toRingHom.injective
      (left_ne_zero_of_mul (hSP.symm ▸ hφμ_ne)) hP.ne_zero
    rw [hSP, hφμ_deg] at hdeg_mul
    omega
  · let b : ℝ := μ.coeff 1
    let c : ℝ := μ.coeff 0
    have hμ_eq : μ = Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c := by
      ext n
      rcases n with _ | _ | _ | n
      · simp [c]
      · simp [b]
      · have h2 : μ.coeff 2 = 1 := by rw [← hd2]; exact hμ_monic
        simp [h2]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    have hdisc_neg : b ^ 2 - 4 * c < 0 := by
      by_contra hnn
      push Not at hnn
      let r₁ : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * c)) / 2
      let r₂ : ℝ := (-b - Real.sqrt (b ^ 2 - 4 * c)) / 2
      have hprod : r₁ * r₂ = c := by
        dsimp only [r₁, r₂]
        have hsq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hnn
        nlinarith
      have hsum : -(r₁ + r₂) = b := by dsimp only [r₁, r₂]; ring
      have hfac : μ = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
        rw [hμ_eq, ← hsum, ← hprod]
        simp only [map_neg, map_add, map_mul]
        ring
      rcases hμ_irr.isUnit_or_isUnit hfac with hu1 | hu2
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu1
        rw [Polynomial.natDegree_X_sub_C] at this; omega
      · have := Polynomial.natDegree_eq_zero_of_isUnit hu2
        rw [Polynomial.natDegree_X_sub_C] at this; omega
    have hpos : 0 ≤ c - (b / 2) ^ 2 := by nlinarith
    let s : ℝ := Real.sqrt (c - (b / 2) ^ 2)
    let α : ℍ := ⟨-b / 2, s, 0, 0⟩
    have hα_add : α + star α = -algebraMap ℝ ℍ b := by
      ext <;> simp [α]
    have hα_mul : α * star α = algebraMap ℝ ℍ c := by
      rw [Quaternion.self_mul_star, Quaternion.algebraMap_def, Quaternion.coe_inj,
        Quaternion.normSq_def']
      dsimp only [α, s]
      have hsq : Real.sqrt (c - (b / 2) ^ 2) ^ 2 = c - (b / 2) ^ 2 := Real.sq_sqrt hpos
      linarith
    have hφμ_fac : φ μ = (X - C α) * (X - C (star α)) := by
      calc
        φ μ = X ^ 2 + C (algebraMap ℝ ℍ b) * X + C (algebraMap ℝ ℍ c) := by
          rw [hμ_eq]
          dsimp only [φ, R]
          rw [map_add, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
            Polynomial.aeval_C, OreExtension.algebraMap_apply, OreExtension.algebraMap_apply]
        _ = (X : R) * X - C (α + star α) * X + C (α * star α) := by
          rw [sq, hα_add, hα_mul, map_neg, neg_mul, sub_neg_eq_add]
        _ = (X - C α) * (X - C (star α)) := by
          rw [mul_sub, sub_mul, sub_mul, X_comm_quat (C (star α)), map_add, add_mul, ← C_mul]
          abel
    have hφμ_deg : (φ μ).natDegree = 2 := by
      rw [hφμ_fac, (monic_X_sub_C (star α)).natDegree_mul (monic_X_sub_C α).ne_zero,
        natDegree_X_sub_C, natDegree_X_sub_C]
    have hφμ_ne : φ μ ≠ 0 := fun h0 ↦ by simp [h0] at hφμ_deg
    have hS_ne : S ≠ 0 := left_ne_zero_of_mul (hSP.symm ▸ hφμ_ne)
    have hdeg_mul := natDegree_mul quatIdAlgHom.toRingHom.injective hS_ne hP.ne_zero
    rw [hSP, hφμ_deg] at hdeg_mul
    by_contra hne1
    have hP2 : P.natDegree = 2 := by omega
    have hS0 : S.natDegree = 0 := by omega
    rcases isUnit_iff_ne_zero_and_natDegree_eq_zero.mpr ⟨hS_ne, hS0⟩ with ⟨u, rfl⟩
    let uinv : R := ↑u⁻¹
    have hP_fac : P = (uinv * (X - C α)) * (X - C (star α)) := by
      calc
        P = uinv * (↑u * P) := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = uinv * ((X - C α) * (X - C (star α))) := by rw [hSP, hφμ_fac]
        _ = (uinv * (X - C α)) * (X - C (star α)) := (mul_assoc _ _ _).symm
    rcases hP.2 (uinv * (X - C α)) (X - C (star α)) hP_fac with hL0 | hR0
    · have hu_inv_deg : (↑u⁻¹ : R).natDegree = 0 :=
        (isUnit_iff_ne_zero_and_natDegree_eq_zero.mp u⁻¹.isUnit).2
      have hdegL := natDegree_mul quatIdAlgHom.toRingHom.injective u⁻¹.ne_zero
        (monic_X_sub_C α).ne_zero
      rw [hu_inv_deg, natDegree_X_sub_C, zero_add] at hdegL
      dsimp only [uinv] at hL0
      omega
    · rw [natDegree_X_sub_C] at hR0
      omega

/-- **Niven's Fundamental Theorem of Algebra for `ℍ[T]`**: every polynomial `P` in `ℍ[T]` of
degree at least `1` has a right root `q : ℍ` (`skewEval q P = 0`). -/
theorem exists_root_of_one_le_natDegree_quat {P : OreExtension quatIdAlgHom 0}
    (hP : 1 ≤ P.natDegree) :
    ∃ q : ℍ, skewEval q P = 0 := by
  obtain ⟨L, hL_irr, hL_prod⟩ := exists_prod_isIrreducible hP
  rcases List.eq_nil_or_concat L with rfl | ⟨t, p, rfl⟩
  · rw [← hL_prod, List.prod_nil, natDegree_one] at hP
    omega
  · rw [List.concat_eq_append] at hL_irr hL_prod
    have hp_irr : OreExtension.IsIrreducible p := hL_irr p (by simp)
    have hp_deg : p.natDegree = 1 := natDegree_eq_one_of_isIrreducible_quat hp_irr
    have hlc_ne : p.leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr hp_irr.ne_zero
    let p' : OreExtension quatIdAlgHom 0 := C p.leadingCoeff⁻¹ * p
    have hC_ne : C (σ := quatIdAlgHom) (δ := 0) p.leadingCoeff⁻¹ ≠ 0 := fun h0 ↦
      inv_ne_zero hlc_ne (by simpa using congrArg (fun r ↦ coeff r 0) h0)
    have hp'_monic : p'.Monic := by
      rw [monic_iff, leadingCoeff_mul quatIdAlgHom.toRingHom.injective, leadingCoeff_C,
        natDegree_C, Function.iterate_zero_apply, inv_mul_cancel₀ hlc_ne]
    have hp'_deg : p'.natDegree = 1 := by
      rw [natDegree_mul quatIdAlgHom.toRingHom.injective hC_ne hp_irr.ne_zero, natDegree_C,
        zero_add, hp_deg]
    let q : ℍ := -coeff p' 0
    have hp'_eq : p' = X - C q := eq_X_sub_C_of_monic_natDegree_eq_one hp'_monic hp'_deg
    refine ⟨q, (skewEval_eq_zero_iff_exists_mul_X_sub_C q P).mpr ⟨t.prod * C p.leadingCoeff, ?_⟩⟩
    rw [← hp'_eq, ← hL_prod, List.prod_append, List.prod_singleton]
    calc
      t.prod * p = t.prod * ((C p.leadingCoeff * C p.leadingCoeff⁻¹) * p) := by
        rw [← C_mul, mul_inv_cancel₀ hlc_ne, C_one, one_mul]
      _ = (t.prod * C p.leadingCoeff) * p' := by simp [p', mul_assoc]

/-- Every monic polynomial `P` in `ℍ[T]` factors as a product of `P.natDegree` monic linear factors
`X - C q`. -/
theorem exists_list_X_sub_C_of_monic_quat {P : OreExtension quatIdAlgHom 0} (hP : P.Monic) :
    ∃ qs : List ℍ,
      qs.length = P.natDegree ∧
        P = (qs.map fun q ↦ X (σ := quatIdAlgHom) (δ := 0) - C q).prod := by
  suffices ∀ (n : ℕ) (P : OreExtension quatIdAlgHom 0), P.Monic → P.natDegree = n →
      ∃ qs : List ℍ,
        qs.length = n ∧ P = (qs.map fun q ↦ X (σ := quatIdAlgHom) (δ := 0) - C q).prod from
    this P.natDegree P hP rfl
  intro n
  induction n with
  | zero =>
    intro P hPm hPd
    refine ⟨[], rfl, ?_⟩
    have hPC := eq_C_coeff_zero_of_natDegree_eq_zero hPd
    have hc1 : coeff P 0 = 1 := by rw [← hPd, ← leadingCoeff_def, monic_iff.mp hPm]
    rw [hPC, hc1, C_one]
    rfl
  | succ m ih =>
    intro P hPm hPd
    obtain ⟨q, hq0⟩ := exists_root_of_one_le_natDegree_quat (P := P) (by omega)
    obtain ⟨Q, hPQ⟩ := (skewEval_eq_zero_iff_exists_mul_X_sub_C q P).mp hq0
    have hQm : Q.Monic := by
      rw [monic_iff, ← (monic_X_sub_C q).leadingCoeff_mul Q, ← hPQ, monic_iff.mp hPm]
    have hQd : Q.natDegree = m := by
      have hdeg := (monic_X_sub_C q).natDegree_mul hQm.ne_zero
      rw [← hPQ, hPd, natDegree_X_sub_C] at hdeg
      omega
    obtain ⟨qs', hlen', hQ_eq⟩ := ih Q hQm hQd
    refine ⟨qs' ++ [q], by simp [hlen'], ?_⟩
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ← hQ_eq, hPQ]

/-- A product `∏ (X - C q)` of linear factors in `ℍ[T]` has a right root in the conjugacy class of
`c : ℍ` if and only if `c` is conjugate to some `q ∈ qs`. -/
theorem skewEval_prod_X_sub_C_quat_eq_zero_iff (qs : List ℍ) (c : ℍ) :
    (∃ d ∈ skewConjClass quatIdAlgHom 0 c,
        skewEval d ((qs.map fun q ↦ X (σ := quatIdAlgHom) (δ := 0) - C q).prod) = 0) ↔
      ∃ q ∈ qs, IsSkewConj quatIdAlgHom 0 q c := by
  induction qs with
  | nil =>
    simp
  | cons q₀ tail ih =>
    let P_tail : OreExtension quatIdAlgHom 0 :=
      (tail.map fun q ↦ X (σ := quatIdAlgHom) (δ := 0) - C q).prod
    rw [List.map_cons, List.prod_cons]
    refine ⟨fun ⟨d, hd_mem, hd0⟩ ↦ ?_, fun ⟨q, hq_mem, hqc⟩ ↦ ?_⟩
    · rw [skewEval_mul] at hd0
      by_cases htail : skewEval d P_tail = 0
      · obtain ⟨q, hq_tail, hqc⟩ := ih.mp ⟨d, hd_mem, htail⟩
        exact ⟨q, List.mem_cons_of_mem _ hq_tail, hqc⟩
      · rw [dite_eq_right htail, mul_eq_zero] at hd0
        have hlin0 := hd0.resolve_right htail
        rw [map_sub, skewEval_X, skewEval_C, sub_eq_zero] at hlin0
        have hd_q₀ : IsSkewConj quatIdAlgHom 0 d q₀ := ⟨_, hlin0⟩
        have hc_d : IsSkewConj quatIdAlgHom 0 c d := hd_mem
        exact ⟨q₀, List.mem_cons_self .., (hc_d.trans hd_q₀).symm⟩
    · rcases List.mem_cons.mp hq_mem with rfl | hq_tail
      · refine exists_root_in_skewConjClass_of_factor (isAlgebraicConjClass_quat c)
          (Q₁ := 1) (Q := X - C q) (Q₂ := P_tail) (by rw [one_mul]) ⟨q, hqc.symm, by simp⟩
      · obtain ⟨d, hd_mem, hd0⟩ := ih.mpr ⟨q, hq_tail, hqc⟩
        refine ⟨d, hd_mem, ?_⟩
        rw [skewEval_mul, dite_eq_left hd0]

/-- In `ℍ[T]`, `skewModEnd c` of a product `∏ (X - C q)` is invertible if and only if `c` is not
conjugate to any `q ∈ qs`. -/
theorem isUnit_skewModEnd_prod_X_sub_C_quat_iff (qs : List ℍ) (c : ℍ) :
    IsUnit (skewModEnd c ((qs.map fun q ↦ X (σ := quatIdAlgHom) (δ := 0) - C q).prod)) ↔
      ∀ q ∈ qs, ¬ IsSkewConj quatIdAlgHom 0 q c := by
  rw [isUnit_skewModEnd_iff_of_isAlgebraicConjClass (isAlgebraicConjClass_quat c)]
  have hnot := (skewEval_prod_X_sub_C_quat_eq_zero_iff qs c).not
  push Not at hnot
  exact hnot

end Quaternions

end SkewConvex

end Papers.arxiv_2308_12402
