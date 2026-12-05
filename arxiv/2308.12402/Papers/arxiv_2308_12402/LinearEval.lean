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

public import Papers.arxiv_2308_12402.DivisionAlgebras
public import Papers.arxiv_2308_12402.SkewRatFunc

/-!
# Evaluation of `(T - b)⁻¹` and Skew Rational Functions over Centrally Finite Skew Fields

For a division ring `K` over a commutative semiring `k`, a `k`-algebra endomorphism
`σ : K →ₐ[k] K`, and a `σ`-derivation `δ : SigmaDerivation σ`, this module develops the domain of
definition and explicit evaluation formulas for inverse linear skew rational functions `(X - C b)⁻¹`
and for general skew rational functions on finite-codimension / algebraic `(σ, δ)`-conjugacy
classes:

1. **Metro-equation, Wedderburn, and conjugacy criteria for `(X - C b)⁻¹` (`invLinear`)**:
   `invLinear σ δ b` is defined at `a : K` if and only if `b` is not `(σ, δ)`-conjugate to `a` and
   the `(σ, δ)`-metro equation `σ x * c + δ x - b * x = 1` has a solution `x : K` for every
   `c ∈ skewConjClass σ δ a` (equivalently `(X - C c) * (X - C b)` is a Wedderburn polynomial for
   every `c ∈ skewConjClass σ δ a`). When defined at `a`, `skewRatEval (invLinear σ δ b) a` is the
   unique solution `x : K` to `σ x * a + δ x - b * x = 1`. On algebraic conjugacy classes,
   non-conjugacy `¬ IsSkewConj σ δ b a` suffices, and definedness of `invLinear σ δ b` at `a` is
   invariant under simultaneous `(σ, δ)`-conjugacy of both `a` and `b`.
2. **Concrete linear evaluation examples (`δ = 0`, `ℂ[T; conj]`, involutive fields, `ℍ[T]`)**:
   for `δ = 0`, `X⁻¹` is defined at `a` iff `a ≠ 0` and `skewConjClass σ 0 a ⊆ Set.range σ`, with
   `σ (skewRatEval X⁻¹ a) = a⁻¹` (and domain `{a | a ≠ 0}` when `σ` is bijective, contrasted with
   an explicit non-surjective counterexample at `1` for `ratFuncSqTwist`). Over `ℂ[T; conj, 0]`
   (and more generally for nontrivial involutions on commutative fields), `(X - C b)⁻¹` has domain
   `{z | ‖z‖ ≠ ‖b‖}` (resp. `{z | σ z * z ≠ σ b * b}`) and explicit rational evaluation formula.
   Over the real quaternions `ℍ[T]`, `(X - C q₀)⁻¹` is defined away from the conjugacy class of
   `q₀` and evaluates to the Cauchy–Fueter kernel `(q - star q₀) * (quatCharEval q₀ q)⁻¹`.
3. **Finite-codimension / algebraic conjugacy classes and centrally finite skew fields**:
   when `K` is finite-dimensional as a right `centralizerSubfield σ δ a`-vector space (equivalently
   `IsAlgebraicConjClass σ δ a`), a skew rational function with minimal representation `(P, Q)` is
   defined at `a` iff `P` has no right root in `skewConjClass σ δ a`. Consequently, when all
   `(σ, δ)`-conjugacy classes are algebraic, `(coePolyRingHom P)⁻¹` has domain `Set.univ` for every
   irreducible `P` of degree `> 1`, the complement `(skewRatDom f)ᶜ` is a finite union of at most
   `(minDenom f).natDegree` conjugacy classes, centrally finite division rings admit root-avoidance
   criteria on `{b * a * b⁻¹ | b : Kˣ}`, every `f` over `ℍ[T]` has a completely factored monic
   minimal denominator, and every irreducible monic quadratic in `ℂ[T; conj, 0]` has an explicit
   everywhere-defined rational inverse.

## Main declarations

- `SkewConvex.isDefinedAt_invLinear_iff`, `SkewConvex.skewRatEval_invLinear_metro`,
  `SkewConvex.skewRatEval_invLinear_eq_of_metro`,
  `SkewConvex.existsUnique_metro_of_isDefinedAt_invLinear`: metro-equation domain criterion and
  unique-solution evaluation characterization for `invLinear σ δ b`.
- `SkewConvex.isDefinedAt_invLinear_iff_isWedderburn`,
  `SkewConvex.isDefinedAt_invLinear_of_isAlgebraicConjClass`,
  `SkewConvex.isDefinedAt_invLinear_iff_of_isAlgebraicConjClass`,
  `SkewConvex.isDefinedAt_invLinear_of_isSkewConj`,
  `SkewConvex.isDefinedAt_invLinear_iff_of_isSkewConj_both`: Wedderburn-polynomial criterion,
  algebraic conjugacy class specialization, and double conjugacy invariance for `invLinear`.
- `SkewConvex.invLinear_zero`, `SkewConvex.isDefinedAt_invLinear_zero_iff`,
  `SkewConvex.isDefinedAt_inv_X_zero_iff`, `SkewConvex.sigma_skewRatEval_inv_X_zero`,
  `SkewConvex.skewRatDom_inv_X_zero_of_bijective`,
  `SkewConvex.skewRatEval_inv_X_zero_of_bijective`,
  `SkewConvex.not_isDefinedAt_inv_X_zero_one_ratFuncSqTwist`: endomorphism-type `X⁻¹` domain and
  evaluation formulas together with a non-surjective sharpness witness.
- `SkewConvex.skewRatDom_invLinear_complexConj`, `SkewConvex.skewRatEval_invLinear_complexConj`,
  `SkewConvex.isAlgebraicConjClass_involutive_field`,
  `SkewConvex.isSkewConj_involutive_field_iff`,
  `SkewConvex.skewRatDom_invLinear_involutive_field`,
  `SkewConvex.skewRatEval_invLinear_involutive_field`: domain and evaluation of `(X - C b)⁻¹` over
  `ℂ[T; conj, 0]` and commutative fields with an involution.
- `SkewConvex.skewRatDom_invLinear_quat`, `SkewConvex.skewRatEval_invLinear_quat`,
  `SkewConvex.skewRatEval_invLinear_quat_explicit`: quaternionic Cauchy–Fueter kernel domain and
  evaluation formulas.
- `SkewConvex.IsMinimalRep.isDefinedAt_iff_of_finiteDimensional`,
  `SkewConvex.isDefinedAt_iff_of_finiteDimensional`,
  `SkewConvex.IsMinimalRep.isDefinedAt_iff_of_isAlgebraicConjClass`,
  `SkewConvex.isDefinedAt_iff_of_isAlgebraicConjClass`,
  `SkewConvex.skewRatDom_inv_eq_univ_of_isIrreducible`,
  `SkewConvex.IsMinimalRep.isDefinedAt_id_zero_iff_of_finiteDimensional_center`,
  `SkewConvex.isDefinedAt_id_zero_iff_of_finiteDimensional_center`: root-avoidance definedness on
  finite-codimension / algebraic conjugacy classes, everywhere-defined irreducible inverses, and
  centrally finite division rings.
- `SkewConvex.exists_isMinimalRep_prod_X_sub_C_quat`,
  `SkewConvex.exists_finset_skewRatDom_compl_eq_biUnion`,
  `SkewConvex.skewRatDom_inv_complexConj_quad`,
  `SkewConvex.skewRatEval_inv_complexConj_quad`: quaternionic linear-product minimal
  representations, finite conjugacy-class complement of `skewRatDom f`, and everywhere-defined
  irreducible quadratic inverses in `ℂ[T; conj, 0]`.

## Source correspondence

- `SkewConvexFunctionRings.tex`:
  - Proposition `\label{(P)T-b}` (lines 329–341):
    `SkewConvex.isDefinedAt_invLinear_iff`, `SkewConvex.skewRatEval_invLinear_metro`,
    `SkewConvex.skewRatEval_invLinear_eq_of_metro`,
    `SkewConvex.existsUnique_metro_of_isDefinedAt_invLinear`.
  - Wedderburn and algebraic conjugacy class corollary (lines 343–348):
    `SkewConvex.isDefinedAt_invLinear_iff_isWedderburn`,
    `SkewConvex.isDefinedAt_invLinear_of_isAlgebraicConjClass`,
    `SkewConvex.isDefinedAt_invLinear_iff_of_isAlgebraicConjClass`.
  - Proposition `\label{(P)conjugateT-b}` (lines 350–356):
    `SkewConvex.isDefinedAt_invLinear_of_isSkewConj`,
    `SkewConvex.isDefinedAt_invLinear_iff_of_isSkewConj_both`.
  - Endomorphism-type `T⁻¹` example (lines 359–362):
    `SkewConvex.invLinear_zero`, `SkewConvex.isDefinedAt_invLinear_zero_iff`,
    `SkewConvex.isDefinedAt_inv_X_zero_iff`, `SkewConvex.sigma_skewRatEval_inv_X_zero`,
    `SkewConvex.skewRatDom_inv_X_zero_of_bijective`,
    `SkewConvex.skewRatEval_inv_X_zero_of_bijective`,
    `SkewConvex.not_isDefinedAt_inv_X_zero_one_ratFuncSqTwist`.
  - Example `\label{(Ex)Complex}` and commutative-field involution remark (lines 363–369):
    `SkewConvex.skewRatDom_invLinear_complexConj`,
    `SkewConvex.skewRatEval_invLinear_complexConj`,
    `SkewConvex.isAlgebraicConjClass_involutive_field`,
    `SkewConvex.isSkewConj_involutive_field_iff`,
    `SkewConvex.skewRatDom_invLinear_involutive_field`,
    `SkewConvex.skewRatEval_invLinear_involutive_field`.
  - Example `\label{(Ex)quaternions}` (lines 371–376):
    `SkewConvex.skewRatDom_invLinear_quat`, `SkewConvex.skewRatEval_invLinear_quat`,
    `SkewConvex.skewRatEval_invLinear_quat_explicit`.
  - Proposition `\label{(P)finite}` and Remark `\label{(Re)conjugacydimension}` (lines 386–394):
    `SkewConvex.IsMinimalRep.isDefinedAt_iff_of_finiteDimensional`,
    `SkewConvex.isDefinedAt_iff_of_finiteDimensional`,
    `SkewConvex.IsMinimalRep.isDefinedAt_iff_of_isAlgebraicConjClass`,
    `SkewConvex.isDefinedAt_iff_of_isAlgebraicConjClass`.
  - Irreducible higher-degree inverse corollary (lines 396–398):
    `SkewConvex.skewRatDom_inv_eq_univ_of_isIrreducible`.
  - Centrally finite skew-field corollary (lines 399–402):
    `SkewConvex.IsMinimalRep.isDefinedAt_id_zero_iff_of_finiteDimensional_center`,
    `SkewConvex.isDefinedAt_id_zero_iff_of_finiteDimensional_center`.
  - Quaternionic factorization and domain example (lines 404–408):
    `SkewConvex.exists_isMinimalRep_prod_X_sub_C_quat`.
  - Finite-complement algebraic conjugacy example (lines 410–412):
    `SkewConvex.exists_finset_skewRatDom_compl_eq_biUnion`.
  - Irreducible quadratic inverse example in `ℂ[T; conj]` (lines 414–419):
    `SkewConvex.skewRatDom_inv_complexConj_quad`,
    `SkewConvex.skewRatEval_inv_complexConj_quad`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_12402

namespace SkewConvex

open TauCeti TauCeti.OreExtension
open scoped OreExtension

/-! ### 1. Evaluation of `(X - C b)⁻¹`: metro equation, Wedderburn criterion, and conjugacy -/

section InvLinearGeneral

variable {k K : Type*} [CommSemiring k] [DivisionRing K] [Algebra k K]
  {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

private lemma skewModEnd_X_sub_C_apply (a b x : K) :
    skewModEnd a (X (σ := σ) (δ := δ) - C b) x = σ x * a + δ x - b * x := by
  rw [map_sub, LinearMap.sub_apply, skewModEnd_X_apply, skewModEnd_C_apply]

/-- The inverse linear skew rational function `invLinear σ δ b = (X - C b)⁻¹` is defined at `a : K`
if and only if `b` is not `(σ, δ)`-conjugate to `a` and for every `c ∈ skewConjClass σ δ a` the
`(σ, δ)`-metro equation `σ x * c + δ x - b * x = 1` admits a solution `x : K`. -/
theorem isDefinedAt_invLinear_iff (a b : K) :
    IsDefinedAt (invLinear σ δ b) a ↔
      ¬ IsSkewConj σ δ b a ∧
        ∀ c ∈ skewConjClass σ δ a, ∃ x : K, σ x * c + δ x - b * x = 1 := by
  rw [(isMinimalRep_invLinear (σ := σ) (δ := δ) b).isDefinedAt_iff a,
    (polyToOrbitRingHom a (X - C b)).isSkewConvex.isSkewInvertible_iff]
  refine and_congr ?_ ?_
  · refine ⟨fun hnz hba ↦ ?_, fun hnba y hy0 ↦ ?_⟩
    · let y : ConjOrbit σ δ a :=
        (conjOrbitEquivSkewConjClass σ δ a).symm ⟨b, (isSkewConj_def σ δ a b).mp hba.symm⟩
      apply hnz y
      rw [polyToOrbitRingHom_apply]
      have hyb : y.1.toVal = b := by simp [y]
      rw [hyb, map_sub, skewEval_X, skewEval_C, sub_self]
    · rw [polyToOrbitRingHom_apply, map_sub, skewEval_X, skewEval_C, sub_eq_zero] at hy0
      have hy_mem : y.1.toVal ∈ skewConjClass σ δ a :=
        (conjOrbitEquivSkewConjClass σ δ a y).2
      rw [hy0] at hy_mem
      exact hnba ((isSkewConj_def σ δ a b).mpr hy_mem).symm
  · refine ⟨fun hr c hc ↦ ?_, fun hmetro y ↦ ?_⟩
    · let y : ConjOrbit σ δ a := (conjOrbitEquivSkewConjClass σ δ a).symm ⟨c, hc⟩
      obtain ⟨u, hu⟩ := hr y
      have hyc : y.1.toVal = c := by simp [y]
      have hsmul : (u • y).1.toVal = skewConj σ δ u c := by
        change (u • (y : SkewConjAct σ δ)).toVal = skewConj σ δ u c
        rw [toVal_smul, hyc]
      rw [polyToOrbitRingHom_apply, hsmul, map_sub, skewEval_X, skewEval_C, sub_eq_iff_eq_add,
        add_comm, skewConj_eq_iff, add_mul, Units.inv_mul] at hu
      exact ⟨(u : K), sub_eq_of_eq_add' hu⟩
    · have hy_mem : y.1.toVal ∈ skewConjClass σ δ a :=
        (conjOrbitEquivSkewConjClass σ δ a y).2
      obtain ⟨x, hx⟩ := hmetro y.1.toVal hy_mem
      have hx_ne : x ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero, zero_mul, zero_add, map_zero δ, mul_zero, sub_zero] at hx
        exact one_ne_zero hx.symm
      let u : Kˣ := Units.mk0 x hx_ne
      refine ⟨u, ?_⟩
      have hsmul : (u • y).1.toVal = skewConj σ δ u y.1.toVal := toVal_smul u y.1
      have hconj : skewConj σ δ u y.1.toVal = (↑u⁻¹ : K) + b := by
        rw [skewConj_eq_iff, add_mul, Units.inv_mul]
        change σ x * y.1.toVal + δ x = 1 + b * x
        exact eq_add_of_sub_eq hx
      rw [polyToOrbitRingHom_apply, hsmul, map_sub, skewEval_X, skewEval_C, hconj,
        add_sub_cancel_right]

/-- When `invLinear σ δ b` is defined at `a`, its value `skewRatEval (invLinear σ δ b) a` satisfies
the `(σ, δ)`-metro equation `σ x * a + δ x - b * x = 1`. -/
theorem skewRatEval_invLinear_metro {a b : K} (hdef : IsDefinedAt (invLinear σ δ b) a) :
    σ (skewRatEval (invLinear σ δ b) a) * a + δ (skewRatEval (invLinear σ δ b) a) -
      b * skewRatEval (invLinear σ δ b) a = 1 := by
  have hbij : Function.Bijective (skewModEnd a (X (σ := σ) (δ := δ) - C b)) :=
    ((isMinimalRep_invLinear b).isDefinedAt_iff_bijective_skewModEnd a).mp hdef
  have heval := (isMinimalRep_invLinear b).skewRatEval_eq_skewModEnd_inv_apply hbij
  rw [skewEval_one] at heval
  rw [← skewModEnd_X_sub_C_apply, heval]
  exact LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ hbij) 1

/-- Uniqueness of the metro-equation characterization: when `invLinear σ δ b` is defined at `a`,
any `x : K` satisfying `σ x * a + δ x - b * x = 1` equals `skewRatEval (invLinear σ δ b) a`. -/
theorem skewRatEval_invLinear_eq_of_metro {a b x : K}
    (hdef : IsDefinedAt (invLinear σ δ b) a) (hx : σ x * a + δ x - b * x = 1) :
    skewRatEval (invLinear σ δ b) a = x := by
  have hbij : Function.Bijective (skewModEnd a (X (σ := σ) (δ := δ) - C b)) :=
    ((isMinimalRep_invLinear b).isDefinedAt_iff_bijective_skewModEnd a).mp hdef
  apply hbij.1
  rw [skewModEnd_X_sub_C_apply, skewModEnd_X_sub_C_apply, skewRatEval_invLinear_metro hdef, hx]

/-- When `invLinear σ δ b` is defined at `a`, the `(σ, δ)`-metro equation
`σ x * a + δ x - b * x = 1` has a unique solution `x : K` (namely
`skewRatEval (invLinear σ δ b) a`). -/
theorem existsUnique_metro_of_isDefinedAt_invLinear {a b : K}
    (hdef : IsDefinedAt (invLinear σ δ b) a) :
    ∃! x : K, σ x * a + δ x - b * x = 1 :=
  ⟨skewRatEval (invLinear σ δ b) a, skewRatEval_invLinear_metro hdef,
    fun _ hx ↦ (skewRatEval_invLinear_eq_of_metro hdef hx).symm⟩

/-- Wedderburn-polynomial criterion for `invLinear σ δ b`: `(X - C b)⁻¹` is defined at `a` if and
only if `b` is not `(σ, δ)`-conjugate to `a` and `(X - C c) * (X - C b)` is a Wedderburn polynomial
for every `c ∈ skewConjClass σ δ a`. -/
theorem isDefinedAt_invLinear_iff_isWedderburn (a b : K) :
    IsDefinedAt (invLinear σ δ b) a ↔
      ¬ IsSkewConj σ δ b a ∧
        ∀ c ∈ skewConjClass σ δ a, IsWedderburn ((X (σ := σ) (δ := δ) - C c) * (X - C b)) := by
  rw [isDefinedAt_invLinear_iff]
  exact and_congr_right' (forall₂_congr fun c _ ↦ (isWedderburn_X_sub_C_mul_X_sub_C_iff c b).symm)

/-- If `skewConjClass σ δ a` is algebraic and `b` is not `(σ, δ)`-conjugate to `a`, then
`invLinear σ δ b` is defined at `a`. -/
theorem isDefinedAt_invLinear_of_isAlgebraicConjClass {a b : K}
    (ha : IsAlgebraicConjClass σ δ a) (hba : ¬ IsSkewConj σ δ b a) :
    IsDefinedAt (invLinear σ δ b) a := by
  have hb_not_mem : b ∉ skewConjClass σ δ a := fun hb ↦
    hba ((isSkewConj_def σ δ a b).mpr hb).symm
  exact (isDefinedAt_invLinear_iff_isWedderburn a b).mpr
    ⟨hba, fun c hc ↦ isWedderburn_X_sub_C_mul_X_sub_C_of_isAlgebraicConjClass ha hb_not_mem hc⟩

/-- On an algebraic `(σ, δ)`-conjugacy class `skewConjClass σ δ a`, `invLinear σ δ b` is defined at
`a` if and only if `b` is not `(σ, δ)`-conjugate to `a`. -/
theorem isDefinedAt_invLinear_iff_of_isAlgebraicConjClass {a b : K}
    (ha : IsAlgebraicConjClass σ δ a) :
    IsDefinedAt (invLinear σ δ b) a ↔ ¬ IsSkewConj σ δ b a :=
  ⟨fun hdef ↦ ((isDefinedAt_invLinear_iff a b).mp hdef).1,
    isDefinedAt_invLinear_of_isAlgebraicConjClass ha⟩

/-- Simultaneous `(σ, δ)`-conjugacy transport for `invLinear`: if `a` is `(σ, δ)`-conjugate to `c`,
`b` is `(σ, δ)`-conjugate to `d`, and `invLinear σ δ b` is defined at `a`, then `invLinear σ δ d`
is defined at `c`. -/
theorem isDefinedAt_invLinear_of_isSkewConj {a b c d : K}
    (hac : IsSkewConj σ δ a c) (hbd : IsSkewConj σ δ b d)
    (hdef : IsDefinedAt (invLinear σ δ b) a) :
    IsDefinedAt (invLinear σ δ d) c := by
  have hdef_c : IsDefinedAt (invLinear σ δ b) c :=
    (isDefinedAt_iff_of_isSkewConj hac).mp hdef
  have hu_b : IsUnit (skewModEnd c (X (σ := σ) (δ := δ) - C b)) :=
    ((isMinimalRep_invLinear b).isDefinedAt_iff_isUnit_skewModEnd c).mp hdef_c
  obtain ⟨u, hu⟩ := isSkewConj_iff.mp hbd.symm
  have hXd : (X (σ := σ) (δ := δ) - C d) = C (σ u)⁻¹ * (X - C b) * C (u : K) := by
    rw [← hu]
    exact X_sub_C_eq_C_inv_sigma_mul_X_sub_C_skewConj_mul u d
  have hσu_ne : σ u ≠ 0 := fun h0 ↦
    u.ne_zero (σ.toRingHom.injective (h0.trans (map_zero σ).symm))
  have isUnit_C_of_ne_zero : ∀ {x : K}, x ≠ 0 → IsUnit (C (σ := σ) (δ := δ) x) := fun hx ↦
    ⟨⟨C _, C _, by rw [← C_mul, mul_inv_cancel₀ hx, C_one],
      by rw [← C_mul, inv_mul_cancel₀ hx, C_one]⟩, rfl⟩
  have hu_left : IsUnit (skewModEnd c (C (σ := σ) (δ := δ) (σ u)⁻¹)) :=
    (isUnit_C_of_ne_zero (inv_ne_zero hσu_ne)).map (skewModEnd c)
  have hu_right : IsUnit (skewModEnd c (C (σ := σ) (δ := δ) (u : K))) :=
    (isUnit_C_of_ne_zero u.ne_zero).map (skewModEnd c)
  refine ((isMinimalRep_invLinear d).isDefinedAt_iff_isUnit_skewModEnd c).mpr ?_
  rw [hXd, map_mul, map_mul]
  exact (hu_left.mul hu_b).mul hu_right

/-- Equivalence form of simultaneous `(σ, δ)`-conjugacy invariance: when `IsSkewConj σ δ a c` and
`IsSkewConj σ δ b d`, `invLinear σ δ b` is defined at `a` if and only if `invLinear σ δ d` is
defined at `c`. -/
theorem isDefinedAt_invLinear_iff_of_isSkewConj_both {a b c d : K}
    (hac : IsSkewConj σ δ a c) (hbd : IsSkewConj σ δ b d) :
    IsDefinedAt (invLinear σ δ b) a ↔ IsDefinedAt (invLinear σ δ d) c :=
  ⟨isDefinedAt_invLinear_of_isSkewConj hac hbd,
    isDefinedAt_invLinear_of_isSkewConj hac.symm hbd.symm⟩

/-- At `b = 0`, `invLinear σ δ 0` coincides with the inverse `(coePolyRingHom X)⁻¹` of `X`. -/
@[simp, grind =]
theorem invLinear_zero :
    invLinear σ δ 0 = (coePolyRingHom (X : OreExtension σ δ))⁻¹ := by
  rw [invLinear_def, C.map_zero, sub_zero]

end InvLinearGeneral

/-! ### 2. Endomorphism-type `X⁻¹` (`δ = 0`) and non-surjective sharpness witness -/

section EndomorphismInvX

variable {k K : Type*} [CommSemiring k] [DivisionRing K] [Algebra k K] {σ : K →ₐ[k] K}

private lemma isSkewConj_zero_left_zero_iff (a : K) :
    IsSkewConj σ 0 0 a ↔ a = 0 := by
  rw [isSkewConj_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ha ↦ by subst ha; exact ⟨1, skewConj_one 0⟩⟩
  rw [skewConj_def] at hu
  simpa using hu.symm

/-- For an endomorphism-type Ore extension (`δ = 0`), `invLinear σ 0 0` is defined at `a : K` if
and only if `a ≠ 0` and `skewConjClass σ 0 a ⊆ Set.range σ`. -/
theorem isDefinedAt_invLinear_zero_iff (a : K) :
    IsDefinedAt (invLinear σ 0 0) a ↔ a ≠ 0 ∧ skewConjClass σ 0 a ⊆ Set.range σ := by
  rw [isDefinedAt_invLinear_iff, isSkewConj_zero_left_zero_iff]
  refine ⟨fun ⟨ha, hmetro⟩ ↦ ⟨ha, fun c hc ↦ ?_⟩, fun ⟨ha, hsub⟩ ↦ ⟨ha, fun c hc ↦ ?_⟩⟩
  · have hc_ne : c ≠ 0 := fun hc0 ↦ ha <| by
      rw [hc0] at hc
      exact (isSkewConj_zero_left_zero_iff a).mp ((isSkewConj_def σ 0 a 0).mpr hc).symm
    obtain ⟨x, hx⟩ := hmetro c hc
    simp only [SigmaDerivation.coe_zero, Pi.zero_apply, add_zero, zero_mul, sub_zero] at hx
    have hσx : σ x = c⁻¹ := by
      calc
        σ x = (σ x * c) * c⁻¹ := (mul_inv_cancel_right₀ hc_ne (σ x)).symm
        _ = c⁻¹ := by rw [hx, one_mul]
    exact ⟨x⁻¹, by rw [map_inv₀, hσx, inv_inv]⟩
  · have hc_ne : c ≠ 0 := fun hc0 ↦ ha <| by
      rw [hc0] at hc
      exact (isSkewConj_zero_left_zero_iff a).mp ((isSkewConj_def σ 0 a 0).mpr hc).symm
    obtain ⟨y, hy⟩ := hsub hc
    refine ⟨y⁻¹, ?_⟩
    simp only [SigmaDerivation.coe_zero, Pi.zero_apply, add_zero, zero_mul, sub_zero]
    rw [map_inv₀, hy, inv_mul_cancel₀ hc_ne]

/-- For an endomorphism-type Ore extension (`δ = 0`), `(coePolyRingHom X)⁻¹` is defined at `a : K`
if and only if `a ≠ 0` and `skewConjClass σ 0 a ⊆ Set.range σ`. -/
theorem isDefinedAt_inv_X_zero_iff (a : K) :
    IsDefinedAt (coePolyRingHom (X : OreExtension σ 0))⁻¹ a ↔
      a ≠ 0 ∧ skewConjClass σ 0 a ⊆ Set.range σ := by
  rw [← invLinear_zero, isDefinedAt_invLinear_zero_iff]

/-- When `(coePolyRingHom X)⁻¹` (`δ = 0`) is defined at `a : K`, its value is the unique preimage
of `a⁻¹` under `σ`: `σ (skewRatEval (coePolyRingHom X)⁻¹ a) = a⁻¹`. -/
theorem sigma_skewRatEval_inv_X_zero {a : K}
    (hdef : IsDefinedAt (coePolyRingHom (X : OreExtension σ 0))⁻¹ a) :
    σ (skewRatEval (coePolyRingHom (X : OreExtension σ 0))⁻¹ a) = a⁻¹ := by
  have ha : a ≠ 0 := ((isDefinedAt_inv_X_zero_iff a).mp hdef).1
  rw [← invLinear_zero] at hdef ⊢
  have hmetro := skewRatEval_invLinear_metro hdef
  simp only [SigmaDerivation.coe_zero, Pi.zero_apply, add_zero, zero_mul, sub_zero] at hmetro
  calc
    σ (skewRatEval (invLinear σ 0 0) a)
      = (σ (skewRatEval (invLinear σ 0 0) a) * a) * a⁻¹ := (mul_inv_cancel_right₀ ha _).symm
    _ = a⁻¹ := by rw [hmetro, one_mul]

/-- When `σ` is bijective and `δ = 0`, the domain of `(coePolyRingHom X)⁻¹` is `{a : K | a ≠ 0}`. -/
theorem skewRatDom_inv_X_zero_of_bijective (hσ : Function.Bijective σ) :
    skewRatDom (coePolyRingHom (X : OreExtension σ 0))⁻¹ = {a : K | a ≠ 0} := by
  ext a
  rw [mem_skewRatDom_iff, isDefinedAt_inv_X_zero_iff, Set.range_eq_univ.mpr hσ.2]
  simp

/-- When `σ` is bijective and `δ = 0`, evaluating `(coePolyRingHom X)⁻¹` at any `a ≠ 0` yields
`σ⁻¹(a⁻¹)`. -/
theorem skewRatEval_inv_X_zero_of_bijective (hσ : Function.Bijective σ) {a : K} (ha : a ≠ 0) :
    skewRatEval (coePolyRingHom (X : OreExtension σ 0))⁻¹ a =
      (RingEquiv.ofBijective σ hσ).symm a⁻¹ := by
  have hdef : IsDefinedAt (coePolyRingHom (X : OreExtension σ 0))⁻¹ a :=
    (isDefinedAt_inv_X_zero_iff a).mpr ⟨ha, fun c _ ↦ hσ.2 c⟩
  let e : K ≃+* K := RingEquiv.ofBijective σ hσ
  apply e.injective
  change σ (skewRatEval (coePolyRingHom (X : OreExtension σ 0))⁻¹ a) = e (e.symm a⁻¹)
  rw [sigma_skewRatEval_inv_X_zero hdef, e.apply_symm_apply]

/-- Non-surjective sharpness witness in `OreExtension ratFuncSqTwist 0` over
`FractionRing (Polynomial ℚ)`: `(1 : FractionRing (Polynomial ℚ)) ≠ 0` and
`1 ∈ Set.range ratFuncSqTwist`, yet `(coePolyRingHom X)⁻¹` is not defined at `1` because
`T ∈ skewConjClass ratFuncSqTwist 0 1` lies outside `Set.range ratFuncSqTwist`. -/
theorem not_isDefinedAt_inv_X_zero_one_ratFuncSqTwist :
    (1 : FractionRing (Polynomial ℚ)) ≠ 0 ∧
      (1 : FractionRing (Polynomial ℚ)) ∈ Set.range ratFuncSqTwist ∧
      ¬ IsDefinedAt (coePolyRingHom (X : OreExtension ratFuncSqTwist 0))⁻¹ 1 := by
  refine ⟨one_ne_zero, ⟨1, map_one ratFuncSqTwist⟩, fun hdef ↦ ?_⟩
  obtain ⟨_, hsub⟩ := (isDefinedAt_inv_X_zero_iff (σ := ratFuncSqTwist) 1).mp hdef
  let t : FractionRing (Polynomial ℚ) :=
    algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) Polynomial.X
  have ht_ne : t ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (R := Polynomial ℚ)
      (K := FractionRing (Polynomial ℚ))).not.mpr Polynomial.X_ne_zero
  let u : (FractionRing (Polynomial ℚ))ˣ := Units.mk0 t ht_ne
  have ht_conj : t ∈ skewConjClass ratFuncSqTwist 0 1 := by
    refine mem_skewConjClass_iff.mpr ⟨u, ?_⟩
    rw [skewConj_eq_iff]
    simp only [u, Units.val_mk0, mul_one, SigmaDerivation.coe_zero, Pi.zero_apply, add_zero]
    rw [show ratFuncSqTwist t = t * t by
      dsimp only [t]
      rw [ratFuncSqTwist_algebraMap, Polynomial.X_comp, sq, map_mul]]
  obtain ⟨z, hz⟩ := hsub ht_conj
  obtain ⟨f, g, hg_mem, rfl⟩ := IsFractionRing.div_surjective (Polynomial ℚ) z
  have hg_ne : g ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hg_mem
  have hg_map_ne : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) g ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (R := Polynomial ℚ)
      (K := FractionRing (Polynomial ℚ))).not.mpr hg_ne
  have hσg_ne :
      ratFuncSqTwist (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) g) ≠ 0 :=
    fun h0 ↦ hg_map_ne (ratFuncSqTwist.toRingHom.injective (h0.trans (map_zero _).symm))
  have hgx2_ne : g.comp (Polynomial.X ^ 2) ≠ 0 := fun h0 ↦
    hσg_ne (by rw [ratFuncSqTwist_algebraMap, h0, map_zero])
  rw [map_div₀, div_eq_iff hσg_ne, ratFuncSqTwist_algebraMap, ratFuncSqTwist_algebraMap,
    ← map_mul] at hz
  have hpoly : f.comp (Polynomial.X ^ 2) = Polynomial.X * g.comp (Polynomial.X ^ 2) :=
    IsFractionRing.injective (Polynomial ℚ) (FractionRing (Polynomial ℚ)) hz
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_mul Polynomial.X_ne_zero hgx2_ne,
    Polynomial.natDegree_comp] at hdeg
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one] at hdeg
  omega

end EndomorphismInvX

/-! ### 3. Complex conjugation `ℂ[T; conj, 0]` and commutative-field involutions -/

section ComplexAndInvolutiveField

/-- In `ℂ[T; conj, 0]`, the domain of `invLinear complexConjAlgHom 0 b` is the complement
`{z : ℂ | ‖z‖ ≠ ‖b‖}` of the circle of radius `‖b‖`. -/
theorem skewRatDom_invLinear_complexConj (b : ℂ) :
    skewRatDom (invLinear complexConjAlgHom 0 b) = {z : ℂ | ‖z‖ ≠ ‖b‖} := by
  ext z
  rw [mem_skewRatDom_iff, (isMinimalRep_invLinear b).isDefinedAt_iff_isUnit_skewModEnd,
    isUnit_skewModEnd_complexConj_X_sub_C_iff]
  rfl

/-- In `ℂ[T; conj, 0]`, for `‖z‖ ≠ ‖b‖`, evaluating `invLinear complexConjAlgHom 0 b` at `z` yields
`(z + star b) / ((‖z‖ : ℂ) ^ 2 - (‖b‖ : ℂ) ^ 2)`. -/
theorem skewRatEval_invLinear_complexConj {z b : ℂ} (hzb : ‖z‖ ≠ ‖b‖) :
    skewRatEval (invLinear complexConjAlgHom 0 b) z =
      (z + star b) / ((‖z‖ : ℂ) ^ 2 - (‖b‖ : ℂ) ^ 2) := by
  have hdef : IsDefinedAt (invLinear complexConjAlgHom 0 b) z := by
    rw [← mem_skewRatDom_iff, skewRatDom_invLinear_complexConj]
    exact hzb
  refine skewRatEval_invLinear_eq_of_metro hdef ?_
  simpa using complexConj_linear_metro_eq_one hzb

section InvolutiveField

variable {k F : Type*} [CommSemiring k] [Field F] [Algebra k F] {σ : F →ₐ[k] F}

private lemma sigma_mul_self_eq_of_isSkewConj_involutive (hσ : Function.Involutive σ)
    {b z : F} (hbz : IsSkewConj σ 0 b z) :
    σ z * z = σ b * b := by
  obtain ⟨u, hu⟩ := isSkewConj_iff.mp hbz
  rw [skewConj_eq_iff, SigmaDerivation.coe_zero, Pi.zero_apply, add_zero] at hu
  have hσu : (u : F) * σ b = σ z * σ u := by
    have h := congrArg σ hu
    rwa [map_mul, map_mul, hσ (u : F)] at h
  have hσu_ne : σ (u : F) ≠ 0 := fun h0 ↦ u.ne_zero (hσ.injective (h0.trans (map_zero σ).symm))
  have hmul : (σ z * z) * (σ u * (u : F)) = (σ b * b) * (σ u * (u : F)) := by
    calc
      (σ z * z) * (σ u * (u : F))
        = (σ z * σ u) * (z * (u : F)) := by ring
      _ = ((u : F) * σ b) * (σ u * b) := by rw [← hσu, ← hu]
      _ = (σ b * b) * (σ u * (u : F)) := by ring
  exact mul_right_cancel₀ (mul_ne_zero hσu_ne u.ne_zero) hmul

/-- Over any commutative field `F` equipped with an involutive `k`-algebra endomorphism `σ`, every
`(σ, 0)`-conjugacy class is algebraic (annihilated by `X ^ 2 - C (σ z * z)`). -/
theorem isAlgebraicConjClass_involutive_field (hσ : Function.Involutive σ) (z : F) :
    IsAlgebraicConjClass σ 0 z := by
  rw [isAlgebraicConjClass_def]
  let P : OreExtension σ 0 := X ^ 2 - C (σ z * z)
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have h2 := congrArg (fun q ↦ coeff q 2) h0
    simp [P, X_pow_eq_monomial] at h2
  refine ⟨P, hP_ne, fun c hc ↦ ?_⟩
  have hnorm : σ c * c = σ z * z :=
    sigma_mul_self_eq_of_isSkewConj_involutive hσ ((isSkewConj_def σ 0 z c).mpr hc)
  simp [P, map_sub, normPower_succ, hnorm]

/-- Hilbert's Theorem 90 for a nontrivial involution `σ` on a commutative field `F`: `b` and `z`
are `(σ, 0)`-conjugate if and only if `σ z * z = σ b * b`. -/
theorem isSkewConj_involutive_field_iff (hσ : Function.Involutive σ)
    (hnt : ∃ α : F, σ α ≠ α) (b z : F) :
    IsSkewConj σ 0 b z ↔ σ z * z = σ b * b := by
  refine ⟨sigma_mul_self_eq_of_isSkewConj_involutive hσ, fun hnorm ↦ ?_⟩
  rw [isSkewConj_iff]
  by_cases hb : b = 0
  · subst hb
    rw [map_zero, zero_mul] at hnorm
    rcases mul_eq_zero.mp hnorm with hσz | hz
    · have hz : z = 0 := hσ.injective (hσz.trans (map_zero σ).symm)
      subst hz
      exact ⟨1, skewConj_one 0⟩
    · subst hz
      exact ⟨1, skewConj_one 0⟩
  · let ζ : F := z / b
    have hζb : ζ * b = z := div_mul_cancel₀ z hb
    have hσb_ne : σ b ≠ 0 := fun h0 ↦ hb (hσ.injective (h0.trans (map_zero σ).symm))
    have hζ_norm : ζ * σ ζ = 1 := by
      dsimp only [ζ]
      rw [map_div₀, div_mul_div_comm, mul_comm z (σ z), hnorm, mul_comm b (σ b),
        div_self (mul_ne_zero hσb_ne hb)]
    by_cases h1 : 1 + σ ζ = 0
    · have hσζ : σ ζ = -1 := eq_neg_of_add_eq_zero_right h1
      have hζ : ζ = -1 := by
        have h := congrArg σ hσζ
        rwa [hσ ζ, map_neg, map_one] at h
      obtain ⟨α, hα⟩ := hnt
      let w : F := α - σ α
      have hw_ne : w ≠ 0 := sub_ne_zero.mpr hα.symm
      refine ⟨Units.mk0 w hw_ne, ?_⟩
      rw [skewConj_eq_iff, Units.val_mk0, SigmaDerivation.coe_zero, Pi.zero_apply, add_zero]
      have hσw : σ w = ζ * w := by
        dsimp only [w]
        rw [map_sub, hσ α, hζ]
        ring
      rw [hσw, mul_right_comm, hζb]
    · refine ⟨Units.mk0 (1 + σ ζ) h1, ?_⟩
      rw [skewConj_eq_iff, Units.val_mk0, SigmaDerivation.coe_zero, Pi.zero_apply, add_zero,
        map_add, map_one, hσ ζ]
      have h1ζ : 1 + ζ = ζ * (1 + σ ζ) := by
        rw [mul_add, mul_one, hζ_norm, add_comm]
      rw [h1ζ, mul_right_comm, hζb]

/-- For a nontrivial involution `σ` on a commutative field `F`, the domain of `invLinear σ 0 b` is
`{z : F | σ z * z ≠ σ b * b}`. -/
theorem skewRatDom_invLinear_involutive_field (hσ : Function.Involutive σ)
    (hnt : ∃ α : F, σ α ≠ α) (b : F) :
    skewRatDom (invLinear σ 0 b) = {z : F | σ z * z ≠ σ b * b} := by
  ext z
  rw [mem_skewRatDom_iff,
    isDefinedAt_invLinear_iff_of_isAlgebraicConjClass (isAlgebraicConjClass_involutive_field hσ z),
    isSkewConj_involutive_field_iff hσ hnt b z]
  rfl

/-- For any involution `σ` on a commutative field `F` and `z, b : F` with `σ z * z ≠ σ b * b`,
evaluating `invLinear σ 0 b` at `z` yields `(z + σ b) / (σ z * z - σ b * b)`. -/
theorem skewRatEval_invLinear_involutive_field (hσ : Function.Involutive σ) {z b : F}
    (hzb : σ z * z ≠ σ b * b) :
    skewRatEval (invLinear σ 0 b) z = (z + σ b) / (σ z * z - σ b * b) := by
  have hnbz : ¬ IsSkewConj σ 0 b z := fun hconj ↦
    hzb (sigma_mul_self_eq_of_isSkewConj_involutive hσ hconj)
  have hdef : IsDefinedAt (invLinear σ 0 b) z :=
    isDefinedAt_invLinear_of_isAlgebraicConjClass (isAlgebraicConjClass_involutive_field hσ z) hnbz
  refine skewRatEval_invLinear_eq_of_metro hdef ?_
  let d : F := σ z * z - σ b * b
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hzb
  have hd_fix : σ d = d := by
    dsimp only [d]
    rw [map_sub, map_mul, map_mul, hσ z, hσ b]
    ring
  simp only [SigmaDerivation.coe_zero, Pi.zero_apply, add_zero]
  change σ ((z + σ b) / d) * z - b * ((z + σ b) / d) = 1
  rw [map_div₀, hd_fix, map_add, hσ b, div_mul_eq_mul_div, mul_div_assoc', ← sub_div]
  have hnum : (σ z + b) * z - b * (z + σ b) = d := by
    dsimp only [d]
    ring
  rw [hnum, div_self hd_ne]

end InvolutiveField

end ComplexAndInvolutiveField

/-! ### 4. Quaternionic Cauchy–Fueter linear inverse `(X - C q₀)⁻¹` over `ℍ[T]` -/

section QuaternionsLinear

/-- In `ℍ[T]`, the domain of `invLinear quatIdAlgHom 0 q₀` consists of all quaternions `q : ℍ` not
conjugate to `q₀`. -/
theorem skewRatDom_invLinear_quat (q₀ : ℍ) :
    skewRatDom (invLinear quatIdAlgHom 0 q₀) = {q : ℍ | ¬ IsSkewConj quatIdAlgHom 0 q₀ q} := by
  ext q
  rw [mem_skewRatDom_iff,
    isDefinedAt_invLinear_iff_of_isAlgebraicConjClass (isAlgebraicConjClass_quat q)]
  rfl

/-- In `ℍ[T]`, for `q : ℍ` not conjugate to `q₀`, evaluating `invLinear quatIdAlgHom 0 q₀` at `q`
yields the Cauchy–Fueter kernel `(q - star q₀) * (quatCharEval q₀ q)⁻¹`. -/
theorem skewRatEval_invLinear_quat {q₀ q : ℍ} (hq : ¬ IsSkewConj quatIdAlgHom 0 q₀ q) :
    skewRatEval (invLinear quatIdAlgHom 0 q₀) q = (q - star q₀) * (quatCharEval q₀ q)⁻¹ := by
  have hdef : IsDefinedAt (invLinear quatIdAlgHom 0 q₀) q :=
    isDefinedAt_invLinear_of_isAlgebraicConjClass (isAlgebraicConjClass_quat q) hq
  refine skewRatEval_invLinear_eq_of_metro hdef ?_
  simpa using quat_linear_metro_eq_one hq

/-- Expanded norm-squared formula
`skewRatEval (invLinear quatIdAlgHom 0 q₀) q = (q - star q₀) * (q ^ 2 - (2 * q₀.re) • q + |q₀|²)⁻¹`
for `q : ℍ` not conjugate to `q₀`. -/
theorem skewRatEval_invLinear_quat_explicit {q₀ q : ℍ}
    (hq : ¬ IsSkewConj quatIdAlgHom 0 q₀ q) :
    skewRatEval (invLinear quatIdAlgHom 0 q₀) q =
      (q - star q₀) * (q ^ 2 - (2 * q₀.re) • q + algebraMap ℝ ℍ (‖q₀‖ ^ 2))⁻¹ := by
  rw [skewRatEval_invLinear_quat hq, quatCharEval_eq_norm]

end QuaternionsLinear

/-! ### 5. Finite-codimension / algebraic conjugacy classes and centrally finite skew fields -/

section CentrallyFiniteEval

variable {k K : Type*} [CommSemiring k] [DivisionRing K] [Algebra k K]

section GeneralTwist

variable {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

/-- If `K` is finite-dimensional as a right vector space over `centralizerSubfield σ δ a`, then a
skew rational function `f` with minimal representation `(P, Q)` is defined at `a` if and only if
`P` has no right root in `skewConjClass σ δ a`. -/
theorem IsMinimalRep.isDefinedAt_iff_of_finiteDimensional {f : SkewRatFunc σ δ}
    {P Q : OreExtension σ δ} {a : K}
    [FiniteDimensional (centralizerSubfield σ δ a)ᵐᵒᵖ K]
    (hmin : IsMinimalRep f P Q) :
    IsDefinedAt f a ↔ ∀ c ∈ skewConjClass σ δ a, skewEval c P ≠ 0 := by
  have ha : IsAlgebraicConjClass σ δ a :=
    (isAlgebraicConjClass_iff_finiteDimensional a).mpr inferInstance
  rw [hmin.isDefinedAt_iff_isUnit_skewModEnd, isUnit_skewModEnd_iff_of_isAlgebraicConjClass ha]

/-- If `K` is finite-dimensional as a right vector space over `centralizerSubfield σ δ a`, then `f`
is defined at `a` if and only if `minDenom f` has no right root in `skewConjClass σ δ a`. -/
theorem isDefinedAt_iff_of_finiteDimensional {f : SkewRatFunc σ δ} {a : K}
    [FiniteDimensional (centralizerSubfield σ δ a)ᵐᵒᵖ K] :
    IsDefinedAt f a ↔ ∀ c ∈ skewConjClass σ δ a, skewEval c (minDenom f) ≠ 0 :=
  (isMinimalRep_minDenom_minNum f).isDefinedAt_iff_of_finiteDimensional

/-- On an algebraic `(σ, δ)`-conjugacy class `skewConjClass σ δ a`, a skew rational function `f`
with minimal representation `(P, Q)` is defined at `a` if and only if `P` has no right root in
`skewConjClass σ δ a`. -/
theorem IsMinimalRep.isDefinedAt_iff_of_isAlgebraicConjClass {f : SkewRatFunc σ δ}
    {P Q : OreExtension σ δ} {a : K} (hmin : IsMinimalRep f P Q)
    (ha : IsAlgebraicConjClass σ δ a) :
    IsDefinedAt f a ↔ ∀ c ∈ skewConjClass σ δ a, skewEval c P ≠ 0 := by
  have : FiniteDimensional (centralizerSubfield σ δ a)ᵐᵒᵖ K :=
    (isAlgebraicConjClass_iff_finiteDimensional a).mp ha
  exact hmin.isDefinedAt_iff_of_finiteDimensional

/-- On an algebraic `(σ, δ)`-conjugacy class `skewConjClass σ δ a`, `f` is defined at `a` if and
only if `minDenom f` has no right root in `skewConjClass σ δ a`. -/
theorem isDefinedAt_iff_of_isAlgebraicConjClass {f : SkewRatFunc σ δ} {a : K}
    (ha : IsAlgebraicConjClass σ δ a) :
    IsDefinedAt f a ↔ ∀ c ∈ skewConjClass σ δ a, skewEval c (minDenom f) ≠ 0 :=
  (isMinimalRep_minDenom_minNum f).isDefinedAt_iff_of_isAlgebraicConjClass ha

/-- If every `(σ, δ)`-conjugacy class of `K` is algebraic, then for every irreducible Ore
polynomial `P : OreExtension σ δ` of natural degree `> 1`, the inverse `(coePolyRingHom P)⁻¹` is
defined everywhere (`skewRatDom (coePolyRingHom P)⁻¹ = Set.univ`). -/
theorem skewRatDom_inv_eq_univ_of_isIrreducible
    (halg : ∀ a : K, IsAlgebraicConjClass σ δ a) {P : OreExtension σ δ}
    (hP : OreExtension.IsIrreducible P) (hdeg : 1 < P.natDegree) :
    skewRatDom (coePolyRingHom P)⁻¹ = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun a ↦ mem_skewRatDom_iff.mpr ?_
  rw [(isMinimalRep_inv_of_ne_zero hP.ne_zero).isDefinedAt_iff_of_isAlgebraicConjClass (halg a)]
  intro c _ hc0
  rw [skewEval_C_mul, mul_eq_zero] at hc0
  have hlc_inv_ne : P.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_eq_zero.not.mpr hP.ne_zero)
  obtain ⟨Q, hPQ⟩ := (skewEval_eq_zero_iff_exists_mul_X_sub_C c P).mp (hc0.resolve_left hlc_inv_ne)
  have hQ_ne : Q ≠ 0 := left_ne_zero_of_mul (hPQ ▸ hP.ne_zero)
  have hsum := (monic_X_sub_C c).natDegree_mul hQ_ne
  rw [← hPQ, natDegree_X_sub_C] at hsum
  rcases hP.2 Q (X - C c) hPQ with hQ0 | hX0
  · omega
  · rw [natDegree_X_sub_C] at hX0
    omega

end GeneralTwist

/-- Over a centrally finite division ring `K` (`FiniteDimensional (Subfield.center K) K`), a skew
rational function `f` in `SkewRatFunc (AlgHom.id k K) 0` with minimal representation `(P, Q)` is
defined at `a : K` if and only if `P` has no root of the form `b * a * b⁻¹` (`b : Kˣ`). -/
theorem IsMinimalRep.isDefinedAt_id_zero_iff_of_finiteDimensional_center
    [FiniteDimensional (Subfield.center K) K]
    {f : SkewRatFunc (AlgHom.id k K) 0} {P Q : OreExtension (AlgHom.id k K) 0} {a : K}
    (hmin : IsMinimalRep f P Q) :
    IsDefinedAt f a ↔ ∀ b : Kˣ, skewEval ((b : K) * a * (↑b⁻¹ : K)) P ≠ 0 := by
  have : FiniteDimensional (centralizerSubfield (AlgHom.id k K) 0 a)ᵐᵒᵖ K :=
    finiteDimensional_centralizerSubfield_id_zero_of_center a
  rw [hmin.isDefinedAt_iff_of_finiteDimensional]
  refine ⟨fun h b ↦ h _ (mem_skewConjClass_iff.mpr ⟨b, skewConj_id_zero b a⟩), fun h c hc ↦ ?_⟩
  obtain ⟨b, rfl⟩ := mem_skewConjClass_iff.mp hc
  rw [skewConj_id_zero]
  exact h b

/-- Over a centrally finite division ring `K` (`FiniteDimensional (Subfield.center K) K`), a skew
rational function `f` in `SkewRatFunc (AlgHom.id k K) 0` is defined at `a : K` if and only if
`minDenom f` has no root in the conjugacy class `{b * a * b⁻¹ | b : Kˣ}`. -/
theorem isDefinedAt_id_zero_iff_of_finiteDimensional_center
    [FiniteDimensional (Subfield.center K) K]
    {f : SkewRatFunc (AlgHom.id k K) 0} {a : K} :
    IsDefinedAt f a ↔ ∀ b : Kˣ, skewEval ((b : K) * a * (↑b⁻¹ : K)) (minDenom f) ≠ 0 :=
  (isMinimalRep_minDenom_minNum f).isDefinedAt_id_zero_iff_of_finiteDimensional_center

end CentrallyFiniteEval

/-! ### 6. Examples: `ℍ[T]` linear factorizations, finite complements, and `ℂ[T; conj]` quadratics
-/

section Section33Examples

/-- Every skew rational function `f` over `ℍ[T]` admits a minimal representation whose denominator
is a product `∏ (X - C qᵢ)` of monic linear factors, and `skewRatDom f` consists of all quaternions
`q : ℍ` not conjugate to any `qᵢ`. -/
theorem exists_isMinimalRep_prod_X_sub_C_quat (f : SkewRatFunc quatIdAlgHom 0) :
    ∃ (qs : List ℍ) (Q : OreExtension quatIdAlgHom 0),
      IsMinimalRep f ((qs.map fun q ↦ X - C q).prod) Q ∧
        skewRatDom f = {q : ℍ | ∀ qᵢ ∈ qs, ¬ IsSkewConj quatIdAlgHom 0 qᵢ q} := by
  obtain ⟨qs, _, hP_eq⟩ := exists_list_X_sub_C_of_monic_quat (monic_minDenom f)
  have hmin : IsMinimalRep f ((qs.map fun q ↦ X - C q).prod) (minNum f) :=
    hP_eq ▸ isMinimalRep_minDenom_minNum f
  refine ⟨qs, minNum f, hmin, ?_⟩
  ext q
  rw [mem_skewRatDom_iff, hmin.isDefinedAt_iff_isUnit_skewModEnd,
    isUnit_skewModEnd_prod_X_sub_C_quat_iff]
  rfl

section FiniteComplement

variable {k K : Type*} [CommSemiring k] [DivisionRing K] [Algebra k K]
  {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

/-- When every `(σ, δ)`-conjugacy class in `K` is algebraic, for every skew rational function
`f : SkewRatFunc σ δ`, the complement `(skewRatDom f)ᶜ` is a union of at most
`(minDenom f).natDegree` `(σ, δ)`-conjugacy classes. -/
theorem exists_finset_skewRatDom_compl_eq_biUnion
    (halg : ∀ a : K, IsAlgebraicConjClass σ δ a) (f : SkewRatFunc σ δ) :
    ∃ S : Finset K, S.card ≤ (minDenom f).natDegree ∧
      (skewRatDom f)ᶜ = ⋃ c ∈ S, skewConjClass σ δ c := by
  classical
  obtain ⟨S₀, hS₀_card, hS₀⟩ := exists_finset_card_le_natDegree_isSkewConj_root (minDenom_ne_zero f)
  let S : Finset K := S₀.filter fun c ↦ c ∉ skewRatDom f
  refine ⟨S, (Finset.card_filter_le _ _).trans hS₀_card, Set.Subset.antisymm ?_ ?_⟩
  · intro a ha
    have hndef : ¬ IsDefinedAt f a := by
      rwa [Set.mem_compl_iff, mem_skewRatDom_iff] at ha
    rw [isDefinedAt_iff_of_isAlgebraicConjClass (halg a)] at hndef
    push Not at hndef
    obtain ⟨d, hd_mem, hd0⟩ := hndef
    obtain ⟨c, hc_S₀, hcd⟩ := hS₀ d hd0
    have hca : IsSkewConj σ δ c a := hcd.trans ((isSkewConj_def σ δ a d).mpr hd_mem).symm
    have hc_not_dom : c ∉ skewRatDom f := fun hc_dom ↦
      ha (mem_skewRatDom_iff.mpr ((isDefinedAt_iff_of_isSkewConj hca).mp
        (mem_skewRatDom_iff.mp hc_dom)))
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hc_S₀, hc_not_dom⟩)
      ((isSkewConj_def σ δ c a).mp hca)
  · intro a ha
    obtain ⟨c, hcS, hca_mem⟩ := Set.mem_iUnion₂.mp ha
    have hc_not_dom : c ∉ skewRatDom f := (Finset.mem_filter.mp hcS).2
    have hca : IsSkewConj σ δ c a := (isSkewConj_def σ δ c a).mpr hca_mem
    rw [Set.mem_compl_iff, mem_skewRatDom_iff]
    exact fun hdef_a ↦ hc_not_dom (mem_skewRatDom_iff.mpr
      ((isDefinedAt_iff_of_isSkewConj hca).mpr hdef_a))

end FiniteComplement

/-- For any everywhere-nonvanishing monic quadratic `X ^ 2 + C b * X + C c` in `ℂ[T; conj, 0]`
(`∀ z : ℂ, (‖z‖ : ℂ) ^ 2 + b * z + c ≠ 0`), its rational inverse is defined on all of `ℂ`. -/
theorem skewRatDom_inv_complexConj_quad {b c : ℂ}
    (hnz : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 + b * z + c ≠ 0) :
    skewRatDom (coePolyRingHom (X (σ := complexConjAlgHom) (δ := 0) ^ 2 + C b * X + C c))⁻¹ =
      Set.univ := by
  let P : OreExtension complexConjAlgHom 0 := X ^ 2 + C b * X + C c
  obtain ⟨hP_monic, _⟩ := (monic_isIrreducible_complexConj_iff P).mpr (Or.inr ⟨b, c, rfl, hnz⟩)
  refine Set.eq_univ_iff_forall.mpr fun z ↦ mem_skewRatDom_iff.mpr ?_
  rw [(isMinimalRep_inv_of_monic hP_monic).isDefinedAt_iff_isUnit_skewModEnd]
  exact isUnit_skewModEnd_complexConj_quad hnz z

/-- Explicit everywhere-defined evaluation formula for the inverse of an irreducible monic
quadratic `X ^ 2 + C b * X + C c` in `ℂ[T; conj, 0]`:
`skewRatEval (X ^ 2 + C b * X + C c)⁻¹ z = (|z|² - b z + c̄) / (||z|² + c|² - |z b|²)`. -/
theorem skewRatEval_inv_complexConj_quad {b c : ℂ}
    (hnz : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 + b * z + c ≠ 0) (z : ℂ) :
    skewRatEval (coePolyRingHom (X (σ := complexConjAlgHom) (δ := 0) ^ 2 + C b * X + C c))⁻¹ z =
      ((‖z‖ : ℂ) ^ 2 - b * z + star c) /
        ((‖(‖z‖ : ℂ) ^ 2 + c‖ : ℂ) ^ 2 - (‖z * b‖ : ℂ) ^ 2) := by
  let P : OreExtension complexConjAlgHom 0 := X ^ 2 + C b * X + C c
  obtain ⟨hP_monic, _⟩ := (monic_isIrreducible_complexConj_iff P).mpr (Or.inr ⟨b, c, rfl, hnz⟩)
  have hbij : Function.Bijective (skewModEnd z P) :=
    (Module.End.isUnit_iff _).mp (isUnit_skewModEnd_complexConj_quad hnz z)
  rw [(isMinimalRep_inv_of_monic hP_monic).skewRatEval_eq_skewModEnd_inv_apply hbij, skewEval_one]
  let e := LinearEquiv.ofBijective (skewModEnd z P) hbij
  apply e.injective
  rw [e.apply_symm_apply]
  exact (skewModEnd_complexConj_quad_apply_eq_one hnz z).symm

end Section33Examples

end SkewConvex

end Papers.arxiv_2308_12402

end
