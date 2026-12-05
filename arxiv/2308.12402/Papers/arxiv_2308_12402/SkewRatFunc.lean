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
public import PaperLib.RingTheory.OreLocalization.LeftOreDomain
public import Papers.arxiv_2308_12402.SkewInvertible

import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Skew Polynomial Maps, Leroy's Endomorphism Isomorphism, and Evaluation of Skew Rational Functions

For a division ring `K` over a commutative semiring `k`, a `k`-algebra endomorphism
`σ : K →ₐ[k] K`, and a `σ`-derivation `δ : SigmaDerivation σ`, this module develops:

1. **Skew-convex function representation of Ore polynomials (`SkewMapRing`, `idSkewMap`,
   `toSkewMapRing`, `polyToOrbitRingHom`)**: equipping `SkewConjAct σ δ` with the left
   `(σ, δ)`-action of `Kˣ`, there is a unique ring homomorphism
   `toSkewMapRing σ δ : OreExtension σ δ →+* SkewMapRing σ δ` sending constants `C a` to constant
   functions and `X` to the identity map `idSkewMap σ δ`. Its pointwise values recover Lam–Leroy
   evaluation `skewEval`, the remainder characterization modulo `Ideal.span {X - C a}`, the product
   evaluation formula via `leftSkewProd`, and orbit restrictions `polyToOrbitRingHom a` on
   `(σ, δ)`-conjugacy orbits `ConjOrbit σ δ a`.
2. **Orbit-ring isomorphism with Leroy's `skewModEnd` (`mem_stabilizer_ofVal_iff`,
   `rightGLinearEquivSkewModEnd`, `skewConvexRingOrbitEquivSkewModEnd`)**: the `Kˣ`-stabilizer of
   `SkewConjAct.ofVal a` coincides with units in `centralizerSubfield σ δ a`, identifying
   `SkewConvexRing K (ConjOrbit σ δ a)` with `Module.End (centralizerSubfield σ δ a)ᵐᵒᵖ K` and
   intertwining `polyToOrbitRingHom a` with `skewModEnd a`.
3. **Skew rational functions, minimal left-quotient representations, and evaluation (`SkewRatFunc`,
   `IsMinimalRep`, `minDenom`, `minNum`, `IsDefinedAt`, `skewRatEval`, `skewRatDom`)**: the Ore
   localization `SkewRatFunc σ δ = (OreExtension σ δ)[(OreExtension σ δ)⁰⁻¹]` is a division ring in
   which every element admits a unique minimal monic left-quotient representation `P⁻¹ Q`.
   Evaluation `skewRatEval f a = (P^{\langle -1 \rangle} ⋄ Q)(a)` on `ConjOrbit σ δ a` is
   `(σ, δ)`-conjugacy invariant on `skewRatDom f`, agrees with `(skewModEnd a P)⁻¹ (skewEval a Q)`
   when `skewModEnd a P` is bijective, admits explicit closed formulas when `P` is semi-invariant
   under bijective `σ` (illustrated by `(X^2 + C b)⁻¹` for involutive `σ`), and has empty domain
   outside polynomials whenever every irreducible polynomial has degree `1` and there is a single
   `(σ, δ)`-conjugacy class.

## Main declarations

- `SkewConvex.SkewMapRing`, `SkewConvex.idSkewMap`, `SkewConvex.toSkewMapRing`,
  `SkewConvex.existsUnique_ringHom_toSkewMapRing`, `SkewConvex.toSkewMapRing_apply`,
  `SkewConvex.existsUnique_sub_C_mem_span_X_sub_C`,
  `SkewConvex.sub_C_toSkewMapRing_mem_span_X_sub_C`, `SkewConvex.toSkewMapRing_mul_apply`:
  ring of `(σ, δ)`-skew-convex maps on `K` and canonical evaluation homomorphism from
  `OreExtension σ δ`.
- `SkewConvex.ConjOrbit`, `SkewConvex.conjOrbitBase`, `SkewConvex.conjOrbitEquivSkewConjClass`,
  `SkewConvex.polyToOrbitRingHom`: `(σ, δ)`-conjugacy orbits and polynomial restriction
  homomorphisms.
- `SkewConvex.mem_stabilizer_ofVal_iff`, `SkewConvex.rightGLinearEquivSkewModEnd`,
  `SkewConvex.skewConvexRingOrbitEquivSkewModEnd`,
  `SkewConvex.skewConvexRingOrbitEquivSkewModEnd_polyToOrbitRingHom`: isomorphism between
  `SkewConvexRing K (ConjOrbit σ δ a)` and `Module.End (centralizerSubfield σ δ a)ᵐᵒᵖ K`
  intertwining `polyToOrbitRingHom a` with `skewModEnd a`.
- `SkewConvex.SkewRatFunc`, `SkewConvex.coePolyRingHom`, `SkewConvex.invLinear`,
  `SkewConvex.IsMinimalRep`, `SkewConvex.existsUnique_isMinimalRep`, `SkewConvex.minDenom`,
  `SkewConvex.minNum`, `SkewConvex.IsMinimalRep.exists_mul_eq`: division ring of skew rational
  functions and unique minimal monic left-quotient representations.
- `SkewConvex.IsDefinedAt`, `SkewConvex.skewRatEval`, `SkewConvex.skewRatDom`,
  `SkewConvex.skewRatDomEval`, `SkewConvex.isDefinedAt_iff_of_isSkewConj`,
  `SkewConvex.skewRatEval_orbit_eq`, `SkewConvex.isSkewConvex_skewRatEval_orbit`: domain of
  definition, skew rational evaluation, conjugacy invariance, and orbit skew-convexity.
- `SkewConvex.isDefinedAt_iff_isUnit_skewModEnd`, `SkewConvex.isDefinedAt_iff_bijective_skewModEnd`,
  `SkewConvex.IsMinimalRep.skewRatEval_eq_skewModEnd_comp_one`,
  `SkewConvex.IsMinimalRep.skewRatEval_eq_skewModEnd_inv_apply`: operator-theoretic criteria and
  formulas via `skewModEnd`.
- `SkewConvex.IsMinimalRep.isDefinedAt_iff_of_isSemiInvariant`,
  `SkewConvex.IsMinimalRep.skewRatEval_eq_of_isSemiInvariant`,
  `SkewConvex.IsMinimalRep.skewRatEval_eq_iterate_symm_mul_inv_of_isSemiInvariant`,
  `SkewConvex.isSemiInvariant_X_sq_add_C`, `SkewConvex.isDefinedAt_inv_X_sq_add_C_iff`,
  `SkewConvex.skewRatEval_inv_X_sq_add_C`,
  `SkewConvex.skewRatDom_eq_empty_of_irreducible_natDegree_eq_one`: semi-invariant denominator
  evaluation, involutive quadratic example, and empty-domain phenomenon.

## Source correspondence

- `SkewConvexFunctionRings.tex`:
  - Example `\label{(Ex)(s,delta)-skewmaps}` (lines 138–146):
    `SkewConvex.SkewMapRing`, `SkewConvex.idSkewMap`, `SkewConvex.toSkewMapRing`,
    `SkewConvex.existsUnique_ringHom_toSkewMapRing`, `SkewConvex.toSkewMapRing_apply`,
    `SkewConvex.existsUnique_sub_C_mem_span_X_sub_C`,
    `SkewConvex.sub_C_toSkewMapRing_mem_span_X_sub_C`, `SkewConvex.toSkewMapRing_mul_apply`,
    `SkewConvex.ConjOrbit`, `SkewConvex.conjOrbitBase`, `SkewConvex.conjOrbitEquivSkewConjClass`,
    `SkewConvex.polyToOrbitRingHom`.
  - Remark `\label{(Re)isomorphism}` (lines 191–199):
    `SkewConvex.mem_stabilizer_ofVal_iff`, `SkewConvex.rightGLinearEquivSkewModEnd`,
    `SkewConvex.skewConvexRingOrbitEquivSkewModEnd`,
    `SkewConvex.skewConvexRingOrbitEquivSkewModEnd_polyToOrbitRingHom`,
    `SkewConvex.skewConvexRingOrbitEquivSkewModEnd_comp_polyToOrbitRingHom`.
  - Section 3.1 preliminaries and minimal representation (lines 273–275):
    `SkewConvex.instIsLeftOreDomainOreExtension`,
    `SkewConvex.instOreSetOreExtensionNonZeroDivisors`, `SkewConvex.SkewRatFunc`,
    `SkewConvex.coePolyRingHom`, `SkewConvex.exists_left_quotient_rep`, `SkewConvex.invLinear`,
    `SkewConvex.IsMinimalRep`, `SkewConvex.existsUnique_isMinimalRep`, `SkewConvex.minDenom`,
    `SkewConvex.minNum`, `SkewConvex.IsMinimalRep.exists_mul_eq`.
  - Definitions of definedness, evaluation, and domain (lines 277–292):
    `SkewConvex.IsDefinedAt`, `SkewConvex.skewRatEval`, `SkewConvex.skewRatDom`,
    `SkewConvex.skewRatDomEval`, `SkewConvex.isDefinedAt_iff_of_isSkewConj`,
    `SkewConvex.skewConj_mem_skewRatDom`, `SkewConvex.skewRatEval_orbit_eq`,
    `SkewConvex.isSkewConvex_skewRatEval_orbit`.
  - Proposition `\label{(P)semi-invariant}` (lines 295–303):
    `SkewConvex.IsMinimalRep.isDefinedAt_iff_of_isSemiInvariant`,
    `SkewConvex.IsMinimalRep.skewRatEval_eq_of_isSemiInvariant`,
    `SkewConvex.IsMinimalRep.skewRatEval_eq_of_isSemiInvariant_of_ne_zero`,
    `SkewConvex.IsMinimalRep.skewRatEval_eq_iterate_symm_mul_inv_of_isSemiInvariant`.
  - Quadratic involutive example (lines 305–308):
    `SkewConvex.isSemiInvariant_X_sq_add_C`, `SkewConvex.isDefinedAt_inv_X_sq_add_C_iff`,
    `SkewConvex.skewRatEval_inv_X_sq_add_C`.
  - Empty-domain remark (lines 310–313):
    `SkewConvex.skewRatDom_eq_empty_of_irreducible_natDegree_eq_one`.
  - Operator-bijectivity remarks (lines 315–322):
    `SkewConvex.isDefinedAt_iff_isUnit_skewModEnd`,
    `SkewConvex.isDefinedAt_iff_bijective_skewModEnd`,
    `SkewConvex.IsMinimalRep.skewRatEval_eq_skewModEnd_comp_one`,
    `SkewConvex.IsMinimalRep.skewRatEval_eq_skewModEnd_inv_apply`,
    `SkewConvex.skewEval_minDenom_ne_zero_of_isDefinedAt`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_12402

namespace SkewConvex

open TauCeti TauCeti.OreExtension
open scoped nonZeroDivisors OreExtension

/-! ### 1. Skew-convex maps on `K` and evaluation of Ore polynomials -/

section SkewMapRing

variable {k K : Type*} [CommSemiring k] [DivisionRing K] [Algebra k K]

/-- The ring `K[σ, δ]` of skew-convex functions on `K` equipped with the `(σ, δ)`-conjugation action
of `Kˣ` via `SkewConjAct σ δ`. -/
abbrev SkewMapRing (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) : Type _ :=
  SkewConvexRing K (SkewConjAct σ δ)

private lemma leftSkewProd_toVal_const {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}
    (c : K) (x : SkewConjAct σ δ) :
    leftSkewProd (fun y : SkewConjAct σ δ ↦ y.toVal) (Function.const _ c) x =
      σ c * x.toVal + δ c := by
  by_cases hc : c = 0
  · simp [leftSkewProd_of_eq_zero, hc]
  · have hfn : Function.const (SkewConjAct σ δ) c x ≠ 0 := hc
    rw [leftSkewProd_of_ne_zero hfn]
    let u : Kˣ := Units.mk0 c hc
    have hu : Units.mk0 (Function.const (SkewConjAct σ δ) c x) hfn = u := Units.ext rfl
    rw [hu, Function.const_apply, toVal_smul]
    exact ((skewConj_eq_iff u x.toVal _).mp rfl).symm

private lemma isSkewConvex_toVal (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) :
    IsSkewConvex (fun x : SkewConjAct σ δ ↦ x.toVal) := by
  rw [isSkewConvex_def]
  intro a b
  ext x
  simp only [Pi.add_apply, leftSkewProd_toVal_const, map_add σ, map_add δ, add_mul]
  exact add_add_add_comm _ _ _ _

/-- The identity function `x ↦ x.toVal` on `SkewConjAct σ δ` as an element of `SkewMapRing σ δ`. -/
def idSkewMap (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) : SkewMapRing σ δ :=
  ⟨fun x ↦ x.toVal, by exact isSkewConvex_toVal σ δ⟩

lemma idSkewMap_def (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) :
    (idSkewMap σ δ : SkewConjAct σ δ → K) = fun x ↦ x.toVal :=
  rfl

@[simp, grind =]
lemma idSkewMap_apply {σ : K →ₐ[k] K} {δ : SigmaDerivation σ} (x : SkewConjAct σ δ) :
    idSkewMap σ δ x = x.toVal :=
  rfl

private lemma idSkewMap_mul_constRingHom (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) :
    idSkewMap σ δ * constRingHom a = constRingHom (σ a) * idSkewMap σ δ + constRingHom (δ a) := by
  ext x
  rw [SkewConvexRing.mul_apply, coe_constRingHom, idSkewMap_def, leftSkewProd_toVal_const,
    SkewConvexRing.add_apply, SkewConvexRing.mul_apply, coe_constRingHom, constRingHom_apply,
    leftSkewProd_const_left, Pi.smul_apply, smul_eq_mul, idSkewMap_apply]

/-- Canonical ring homomorphism `OreExtension σ δ →+* SkewMapRing σ δ` sending each constant `C a`
to `constRingHom a` and `X` to `idSkewMap σ δ`. -/
def toSkewMapRing (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) :
    OreExtension σ δ →+* SkewMapRing σ δ :=
  OreExtension.lift (constRingHom (K := K) (X := SkewConjAct σ δ)) (idSkewMap σ δ) fun a ↦ by
    exact idSkewMap_mul_constRingHom σ δ a

lemma toSkewMapRing_def (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) :
    toSkewMapRing σ δ =
      OreExtension.lift (constRingHom (K := K) (X := SkewConjAct σ δ)) (idSkewMap σ δ)
        (fun a ↦ by exact idSkewMap_mul_constRingHom σ δ a) :=
  rfl

section FixedTwist

variable {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

@[simp, grind =]
theorem toSkewMapRing_C (a : K) :
    toSkewMapRing σ δ (C a) = constRingHom a :=
  lift_C _ _ _ a

@[simp, grind =]
theorem toSkewMapRing_X :
    toSkewMapRing σ δ X = idSkewMap σ δ :=
  lift_X _ _ _

end FixedTwist

/-- Existence and uniqueness of the ring homomorphism `OreExtension σ δ →+* SkewMapRing σ δ` sending
constants `C a` to `constRingHom a` and `X` to `idSkewMap σ δ`. -/
theorem existsUnique_ringHom_toSkewMapRing (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) :
    ∃! Φ : OreExtension σ δ →+* SkewMapRing σ δ,
      (∀ a : K, Φ (C a) = constRingHom a) ∧ Φ X = idSkewMap σ δ :=
  ⟨toSkewMapRing σ δ, ⟨fun a ↦ toSkewMapRing_C a, toSkewMapRing_X⟩, fun _ ⟨hC, hX⟩ ↦
    ringHom_ext (fun a ↦ (hC a).trans (toSkewMapRing_C a).symm) (hX.trans toSkewMapRing_X.symm)⟩

section EvalAndOrbit

variable {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

private lemma toSkewMapRing_X_pow_apply (n : ℕ) (a : K) :
    toSkewMapRing σ δ (X ^ n) (SkewConjAct.ofVal a) = normPower σ δ a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, toSkewMapRing_X, SkewConvexRing.mul_apply,
      leftSkewProd_apply_eq_const, idSkewMap_def, leftSkewProd_toVal_const, ih]
    rfl

/-- Evaluating `toSkewMapRing σ δ P` at `SkewConjAct.ofVal a` coincides with Lam–Leroy skew
evaluation `skewEval a P`. -/
@[simp, grind =]
theorem toSkewMapRing_apply (P : OreExtension σ δ) (a : K) :
    toSkewMapRing σ δ P (SkewConjAct.ofVal a) = skewEval a P := by
  induction P using induction_on with
  | zero => simp
  | add n r p _ _ ih =>
    rw [← C_mul_X_pow_eq_monomial, map_add, map_mul, toSkewMapRing_C,
      SkewConvexRing.add_apply, SkewConvexRing.mul_apply, coe_constRingHom,
      leftSkewProd_const_left, Pi.smul_apply, smul_eq_mul, toSkewMapRing_X_pow_apply, ih,
      map_add (skewEval a), skewEval_C_mul, skewEval_X_pow]

/-- Subtracting `C (toSkewMapRing σ δ P (SkewConjAct.ofVal a))` from `P` lands in the principal left
ideal `Ideal.span {X - C a}`. -/
theorem sub_C_toSkewMapRing_mem_span_X_sub_C (P : OreExtension σ δ) (a : K) :
    P - C (toSkewMapRing σ δ P (SkewConjAct.ofVal a)) ∈
      Ideal.span ({X - C a} : Set (OreExtension σ δ)) := by
  rw [← skewEval_eq_zero_iff_mem_span, map_sub, skewEval_C, toSkewMapRing_apply, sub_self]

/-- For every `P : OreExtension σ δ` and `a : K`, there exists a unique scalar `c : K` such that
`P - C c` belongs to `Ideal.span {X - C a}` (namely `toSkewMapRing σ δ P (SkewConjAct.ofVal a)`). -/
theorem existsUnique_sub_C_mem_span_X_sub_C (P : OreExtension σ δ) (a : K) :
    ∃! c : K, P - C c ∈ Ideal.span ({X - C a} : Set (OreExtension σ δ)) := by
  refine ⟨toSkewMapRing σ δ P (SkewConjAct.ofVal a), sub_C_toSkewMapRing_mem_span_X_sub_C P a,
    fun c hc ↦ ?_⟩
  have h0 : skewEval a (P - C c) = 0 := (skewEval_eq_zero_iff_mem_span a (P - C c)).mpr hc
  rw [map_sub, skewEval_C, sub_eq_zero] at h0
  rw [toSkewMapRing_apply, h0]

/-- Multiplicativity of `toSkewMapRing σ δ` expresses evaluation of a product `P * Q` at `a : K` via
the left skew product `leftSkewProd`. -/
theorem toSkewMapRing_mul_apply (P Q : OreExtension σ δ) (a : K) :
    toSkewMapRing σ δ (P * Q) (SkewConjAct.ofVal a) =
      leftSkewProd (toSkewMapRing σ δ P) (toSkewMapRing σ δ Q) (SkewConjAct.ofVal a) := by
  rw [map_mul, SkewConvexRing.mul_apply]

end EvalAndOrbit

/-- The `Kˣ`-orbit of `SkewConjAct.ofVal a` in `SkewConjAct σ δ`, carrying the restricted left
`(σ, δ)`-conjugation action. -/
abbrev ConjOrbit (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) : Type _ :=
  MulAction.orbit Kˣ (SkewConjAct.ofVal (σ := σ) (δ := δ) a)

/-- The basepoint `SkewConjAct.ofVal a` viewed as an element of `ConjOrbit σ δ a`. -/
def conjOrbitBase (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) : ConjOrbit σ δ a :=
  ⟨SkewConjAct.ofVal a, MulAction.mem_orbit_self _⟩

lemma conjOrbitBase_def (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) :
    conjOrbitBase σ δ a = ⟨SkewConjAct.ofVal a, MulAction.mem_orbit_self _⟩ :=
  rfl

@[simp, grind =]
lemma coe_conjOrbitBase {σ : K →ₐ[k] K} {δ : SigmaDerivation σ} (a : K) :
    (conjOrbitBase σ δ a : SkewConjAct σ δ) = SkewConjAct.ofVal a :=
  rfl

/-- Canonical bijection between the `Kˣ`-orbit `ConjOrbit σ δ a` and the `(σ, δ)`-conjugacy class
subtype `skewConjClass σ δ a`. -/
def conjOrbitEquivSkewConjClass (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) :
    ConjOrbit σ δ a ≃ skewConjClass σ δ a where
  toFun x := ⟨x.1.toVal, let ⟨u, hu⟩ := x.2; mem_skewConjClass_iff.mpr ⟨u, by
    simpa only [toVal_smul, SkewConjAct.toVal_ofVal] using congrArg SkewConjAct.toVal hu⟩⟩
  invFun y := ⟨SkewConjAct.ofVal y.1, let ⟨u, hu⟩ := mem_skewConjClass_iff.mp y.2;
    ⟨u, SkewConjAct.ext (by simpa only [toVal_smul, SkewConjAct.toVal_ofVal] using hu)⟩⟩
  left_inv x := Subtype.ext (SkewConjAct.ofVal_toVal x.1)
  right_inv _ := Subtype.ext rfl

@[simp, grind =]
lemma coe_conjOrbitEquivSkewConjClass_apply {σ : K →ₐ[k] K} {δ : SigmaDerivation σ} (a : K)
    (x : ConjOrbit σ δ a) :
    (conjOrbitEquivSkewConjClass σ δ a x : K) = x.1.toVal :=
  rfl

@[simp, grind =]
lemma coe_conjOrbitEquivSkewConjClass_symm_apply {σ : K →ₐ[k] K} {δ : SigmaDerivation σ} (a : K)
    (y : skewConjClass σ δ a) :
    ((conjOrbitEquivSkewConjClass σ δ a).symm y : SkewConjAct σ δ) = SkewConjAct.ofVal y.1 :=
  rfl

section OrbitHom

variable {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

/-- Ring homomorphism `OreExtension σ δ →+* SkewConvexRing K (ConjOrbit σ δ a)` restricting
`toSkewMapRing σ δ` to the `(σ, δ)`-conjugacy orbit of `a`. -/
def polyToOrbitRingHom (a : K) :
    OreExtension σ δ →+* SkewConvexRing K (ConjOrbit σ δ a) :=
  (pullbackRingHom Subtype.val (fun _ _ ↦ rfl)).comp (toSkewMapRing σ δ)

lemma polyToOrbitRingHom_def (a : K) :
    polyToOrbitRingHom (σ := σ) (δ := δ) a =
      (pullbackRingHom Subtype.val (fun _ _ ↦ rfl)).comp (toSkewMapRing σ δ) :=
  rfl

@[simp, grind =]
lemma polyToOrbitRingHom_apply (a : K) (P : OreExtension σ δ) (x : ConjOrbit σ δ a) :
    polyToOrbitRingHom a P x = skewEval x.1.toVal P := by
  change toSkewMapRing σ δ P x.1 = skewEval x.1.toVal P
  rw [← SkewConjAct.ofVal_toVal x.1, toSkewMapRing_apply]

@[grind =]
lemma polyToOrbitRingHom_apply_base (a : K) (P : OreExtension σ δ) :
    polyToOrbitRingHom a P (conjOrbitBase σ δ a) = skewEval a P := by
  simp

end OrbitHom

end SkewMapRing

/-! ### 2. Isomorphism between `SkewConvexRing K (ConjOrbit σ δ a)` and Leroy's `skewModEnd` -/

section OrbitSkewModEnd

variable {k K : Type*} [CommSemiring k] [DivisionRing K] [Algebra k K]
  {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

/-- A unit `u : Kˣ` belongs to the `Kˣ`-stabilizer of `SkewConjAct.ofVal a` if and only if
`(u : K)` belongs to `centralizerSubfield σ δ a`. -/
theorem mem_stabilizer_ofVal_iff (u : Kˣ) (a : K) :
    u ∈ MulAction.stabilizer Kˣ (SkewConjAct.ofVal (σ := σ) (δ := δ) a) ↔
      (u : K) ∈ centralizerSubfield σ δ a := by
  rw [MulAction.mem_stabilizer_iff, SkewConjAct.ext_iff, toVal_smul, SkewConjAct.toVal_ofVal,
    units_coe_mem_centralizerSubfield_iff]

/-- Ring isomorphism identifying right `stabilizer Kˣ (SkewConjAct.ofVal a)`-linear additive
endomorphisms of `K` with right `centralizerSubfield σ δ a`-linear endomorphisms of `K`. -/
def rightGLinearEquivSkewModEnd (a : K) :
    RightGLinearEndSubring K (MulAction.stabilizer Kˣ (SkewConjAct.ofVal (σ := σ) (δ := δ) a)) ≃+*
      Module.End (centralizerSubfield σ δ a)ᵐᵒᵖ K where
  toFun Φ :=
    { toFun := Φ.1
      map_add' := map_add Φ.1
      map_smul' := fun b x ↦ by
        simp only [RingHom.id_apply, Subfield.smul_eq_mul_unop]
        by_cases hb0 : (b.unop : K) = 0
        · rw [hb0, mul_zero, map_zero Φ.1, mul_zero]
        · let u : Kˣ := Units.mk0 (b.unop : K) hb0
          have hu : u ∈ MulAction.stabilizer Kˣ (SkewConjAct.ofVal (σ := σ) (δ := δ) a) :=
            (mem_stabilizer_ofVal_iff u a).mpr b.unop.2
          exact Φ.2.map_mul_mem x hu }
  invFun ψ :=
    ⟨ψ.toAddMonoidHom, ⟨fun x y ↦ map_sub ψ x y, fun x c hc ↦ by
      let b : centralizerSubfield σ δ a := ⟨(c : K), (mem_stabilizer_ofVal_iff c a).mp hc⟩
      exact map_smul ψ (MulOpposite.op b) x⟩⟩
  left_inv _ := Subtype.ext (AddMonoidHom.ext fun _ ↦ rfl)
  right_inv _ := LinearMap.ext fun _ ↦ rfl
  map_mul' _ _ := LinearMap.ext fun _ ↦ rfl
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl

@[simp, grind =]
lemma rightGLinearEquivSkewModEnd_apply (a : K)
    (Φ : RightGLinearEndSubring K
      (MulAction.stabilizer Kˣ (SkewConjAct.ofVal (σ := σ) (δ := δ) a)))
    (x : K) :
    rightGLinearEquivSkewModEnd (σ := σ) (δ := δ) a Φ x = Φ.1 x :=
  rfl

@[simp, grind =]
lemma rightGLinearEquivSkewModEnd_symm_apply (a : K)
    (ψ : Module.End (centralizerSubfield σ δ a)ᵐᵒᵖ K) (x : K) :
    ((rightGLinearEquivSkewModEnd (σ := σ) (δ := δ) a).symm ψ : AddMonoid.End K) x = ψ x :=
  rfl

/-- Ring isomorphism between the skew-convex function ring `SkewConvexRing K (ConjOrbit σ δ a)` on
the `(σ, δ)`-conjugacy orbit of `a` and the right `centralizerSubfield σ δ a`-linear endomorphism
ring `Module.End (centralizerSubfield σ δ a)ᵐᵒᵖ K`. -/
def skewConvexRingOrbitEquivSkewModEnd (a : K) :
    SkewConvexRing K (ConjOrbit σ δ a) ≃+* Module.End (centralizerSubfield σ δ a)ᵐᵒᵖ K :=
  (skewConvexRingOrbitEquivEnd (SkewConjAct.ofVal (σ := σ) (δ := δ) a)).trans
    (rightGLinearEquivSkewModEnd a)

lemma skewConvexRingOrbitEquivSkewModEnd_def (a : K) :
    skewConvexRingOrbitEquivSkewModEnd (σ := σ) (δ := δ) a =
      (skewConvexRingOrbitEquivEnd (SkewConjAct.ofVal (σ := σ) (δ := δ) a)).trans
        (rightGLinearEquivSkewModEnd a) :=
  rfl

@[simp, grind =]
lemma skewConvexRingOrbitEquivSkewModEnd_apply_coe_unit (a : K)
    (f : SkewConvexRing K (ConjOrbit σ δ a)) (u : Kˣ) :
    skewConvexRingOrbitEquivSkewModEnd a f (u : K) =
      f ⟨u • SkewConjAct.ofVal a, MulAction.mem_orbit _ u⟩ * (u : K) := by
  let x₀ : SkewConjAct σ δ := SkewConjAct.ofVal a
  let e : Kˣ ⧸ MulAction.stabilizer Kˣ x₀ ≃ MulAction.orbit Kˣ x₀ :=
    (MulAction.orbitEquivQuotientStabilizer Kˣ x₀).symm
  have he : ∀ (c : Kˣ) (q : Kˣ ⧸ MulAction.stabilizer Kˣ x₀), e (c • q) = c • e q := fun c q ↦ by
    induction q using Quotient.inductionOn' with | _ b =>
    exact Subtype.ext (mul_smul c b x₀)
  rw [skewConvexRingOrbitEquivSkewModEnd_def, RingEquiv.trans_apply,
    rightGLinearEquivSkewModEnd_apply]
  have horb : skewConvexRingOrbitEquivEnd x₀ f =
      skewConvexRingQuotientEquivEnd (MulAction.stabilizer Kˣ x₀) (pullbackRingEquiv e he f) := rfl
  rw [horb, skewConvexRingQuotientEquivEnd_apply_coe_unit, pullbackRingEquiv_apply]
  rfl

@[simp, grind =]
lemma skewConvexRingOrbitEquivSkewModEnd_apply_one (a : K)
    (f : SkewConvexRing K (ConjOrbit σ δ a)) :
    skewConvexRingOrbitEquivSkewModEnd a f 1 = f (conjOrbitBase σ δ a) := by
  have h := skewConvexRingOrbitEquivSkewModEnd_apply_coe_unit a f 1
  rw [Units.val_one, mul_one] at h
  exact h.trans (congrArg f (Subtype.ext (one_smul Kˣ (SkewConjAct.ofVal a))))

/-- Under `skewConvexRingOrbitEquivSkewModEnd a`, the restricted polynomial evaluation
`polyToOrbitRingHom a P` corresponds to Leroy's operator `skewModEnd a P`. -/
@[simp, grind =]
theorem skewConvexRingOrbitEquivSkewModEnd_polyToOrbitRingHom (a : K) (P : OreExtension σ δ) :
    skewConvexRingOrbitEquivSkewModEnd a (polyToOrbitRingHom a P) = skewModEnd a P := by
  ext x
  by_cases hx : x = 0
  · subst hx
    simp
  · let u : Kˣ := Units.mk0 x hx
    have hu_coe : (u : K) = x := rfl
    rw [← hu_coe, skewConvexRingOrbitEquivSkewModEnd_apply_coe_unit, polyToOrbitRingHom_apply,
      toVal_smul, SkewConjAct.toVal_ofVal, hu_coe, skewModEnd_apply, dite_eq_right hx]

/-- Composing `skewConvexRingOrbitEquivSkewModEnd a` with `polyToOrbitRingHom a` yields Leroy's
representation `skewModEnd a`. -/
@[simp, grind =]
theorem skewConvexRingOrbitEquivSkewModEnd_comp_polyToOrbitRingHom (a : K) :
    ((skewConvexRingOrbitEquivSkewModEnd (σ := σ) (δ := δ) a :
        SkewConvexRing K (ConjOrbit σ δ a) →+* Module.End (centralizerSubfield σ δ a)ᵐᵒᵖ K)).comp
      (polyToOrbitRingHom a) = skewModEnd a :=
  RingHom.ext (skewConvexRingOrbitEquivSkewModEnd_polyToOrbitRingHom a)

end OrbitSkewModEnd

/-! ### 3. Skew rational functions, minimal representations, and evaluation -/

section SkewRatFunc

variable {k K : Type*} [CommSemiring k] [DivisionRing K] [Algebra k K]

/-- Over a division ring `K`, every Ore extension `OreExtension σ δ` is a left Ore domain. -/
instance instIsLeftOreDomainOreExtension {σ : K →ₐ[k] K} {δ : SigmaDerivation σ} :
    IsLeftOreDomain (OreExtension σ δ) :=
  IsNoetherianRing.isLeftOreDomain

/-- Canonical left `OreSet` structure on the nonzero elements `(OreExtension σ δ)⁰`. -/
instance instOreSetOreExtensionNonZeroDivisors {σ : K →ₐ[k] K} {δ : SigmaDerivation σ} :
    OreLocalization.OreSet (OreExtension σ δ)⁰ :=
  oreSetOfIsNoetherianDomain

/-- The skew rational function division ring `K(T; σ, δ)`, defined as the left Ore localization of
`OreExtension σ δ` at its regular submonoid `(OreExtension σ δ)⁰`. -/
abbrev SkewRatFunc (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) : Type _ :=
  OreLocalization (OreExtension σ δ)⁰ (OreExtension σ δ)

section BasicQuotients

variable {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

/-- Canonical ring embedding `OreExtension σ δ →+* SkewRatFunc σ δ` sending `P` to `P /ₒ 1`. -/
def coePolyRingHom : OreExtension σ δ →+* SkewRatFunc σ δ :=
  OreLocalization.numeratorRingHom

lemma coePolyRingHom_def :
    coePolyRingHom (σ := σ) (δ := δ) = OreLocalization.numeratorRingHom :=
  rfl

/-- The polynomial embedding `coePolyRingHom : OreExtension σ δ →+* SkewRatFunc σ δ` is
injective. -/
theorem coePolyRingHom_injective :
    Function.Injective (coePolyRingHom (σ := σ) (δ := δ)) :=
  GoldieQuotient.numeratorRingHom_injective

@[simp, grind =]
theorem coePolyRingHom_eq_zero_iff {P : OreExtension σ δ} :
    coePolyRingHom P = 0 ↔ P = 0 :=
  GoldieQuotient.numeratorRingHom_eq_zero_iff

private lemma coePolyRingHom_ne_zero {P : OreExtension σ δ} (hP : P ≠ 0) :
    coePolyRingHom P ≠ 0 :=
  coePolyRingHom_eq_zero_iff.not.mpr hP

private lemma eq_inv_coePolyRingHom_mul_iff {f : SkewRatFunc σ δ} {P Q : OreExtension σ δ}
    (hP : P ≠ 0) :
    f = (coePolyRingHom P)⁻¹ * coePolyRingHom Q ↔ coePolyRingHom P * f = coePolyRingHom Q := by
  have hP0 := coePolyRingHom_ne_zero hP
  exact ⟨fun hf ↦ by rw [hf, mul_inv_cancel_left₀ hP0],
    fun hmul ↦ by rw [← hmul, inv_mul_cancel_left₀ hP0]⟩

/-- Every skew rational function `f : SkewRatFunc σ δ` admits a left-quotient representation
`f = (coePolyRingHom P)⁻¹ * coePolyRingHom Q` with `P ≠ 0`. -/
theorem exists_left_quotient_rep (f : SkewRatFunc σ δ) :
    ∃ P Q : OreExtension σ δ, P ≠ 0 ∧ f = (coePolyRingHom P)⁻¹ * coePolyRingHom Q := by
  obtain ⟨Q, s, hs⟩ := GoldieQuotient.isLeftOreLocalization_numeratorRingHom.exists_mul_eq f
  have hs_ne : (s : OreExtension σ δ) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  exact ⟨s, Q, hs_ne, (eq_inv_coePolyRingHom_mul_iff hs_ne).mpr hs⟩

end BasicQuotients

/-- The inverse linear skew rational function `(X - C b)⁻¹` in `SkewRatFunc σ δ`. -/
def invLinear (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (b : K) : SkewRatFunc σ δ :=
  (coePolyRingHom (X (σ := σ) (δ := δ) - C b))⁻¹

lemma invLinear_def (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (b : K) :
    invLinear σ δ b = (coePolyRingHom (X (σ := σ) (δ := δ) - C b))⁻¹ :=
  rfl

/-! ### 4. Minimal left-quotient representations -/

section MinimalRep

variable {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

/-- `(P, Q)` is the *minimal representation* of `f : SkewRatFunc σ δ` if `P` is monic,
`f = P⁻¹ * Q`, and `P` has minimal natural degree among all nonzero left denominators of `f`. -/
def IsMinimalRep (f : SkewRatFunc σ δ) (P Q : OreExtension σ δ) : Prop :=
  P.Monic ∧ f = (coePolyRingHom P)⁻¹ * coePolyRingHom Q ∧
    ∀ P' Q' : OreExtension σ δ, P' ≠ 0 → f = (coePolyRingHom P')⁻¹ * coePolyRingHom Q' →
      P.natDegree ≤ P'.natDegree

theorem isMinimalRep_def (f : SkewRatFunc σ δ) (P Q : OreExtension σ δ) :
    IsMinimalRep f P Q ↔
      P.Monic ∧ f = (coePolyRingHom P)⁻¹ * coePolyRingHom Q ∧
        ∀ P' Q' : OreExtension σ δ, P' ≠ 0 → f = (coePolyRingHom P')⁻¹ * coePolyRingHom Q' →
          P.natDegree ≤ P'.natDegree :=
  Iff.rfl

/-- Left ideal of `OreExtension σ δ` consisting of all left denominators clearing `f` into
`OreExtension σ δ` (together with `0`). -/
private def denomIdeal (f : SkewRatFunc σ δ) : Ideal (OreExtension σ δ) where
  carrier :=
    {P : OreExtension σ δ | ∃ Q : OreExtension σ δ, coePolyRingHom P * f = coePolyRingHom Q}
  zero_mem' := ⟨0, by simp⟩
  add_mem' {P₁ P₂} := fun ⟨Q₁, h₁⟩ ⟨Q₂, h₂⟩ ↦
    ⟨Q₁ + Q₂, by rw [map_add, add_mul, h₁, h₂, map_add]⟩
  smul_mem' M {P} := fun ⟨Q, h⟩ ↦
    ⟨M * Q, by rw [smul_eq_mul, map_mul, mul_assoc, h, map_mul]⟩

private lemma denomIdeal_ne_bot (f : SkewRatFunc σ δ) : denomIdeal f ≠ ⊥ := by
  obtain ⟨P, Q, hP, hf⟩ := exists_left_quotient_rep f
  intro hbot
  have hmem : P ∈ denomIdeal f := ⟨Q, (eq_inv_coePolyRingHom_mul_iff hP).mp hf⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact hP hmem

/-- Every skew rational function `f : SkewRatFunc σ δ` admits a unique minimal monic left-quotient
representation `(P, Q)`. -/
theorem existsUnique_isMinimalRep (f : SkewRatFunc σ δ) :
    ∃! PQ : OreExtension σ δ × OreExtension σ δ, IsMinimalRep f PQ.1 PQ.2 := by
  obtain ⟨P₀, hP₀_monic, hI⟩ := exists_monic_span_singleton_of_ne_bot (denomIdeal_ne_bot f)
  have hP₀_mem : P₀ ∈ denomIdeal f := by
    rw [hI]
    exact Ideal.mem_span_singleton_self P₀
  obtain ⟨Q₀, hQ₀⟩ := hP₀_mem
  have hf₀ : f = (coePolyRingHom P₀)⁻¹ * coePolyRingHom Q₀ :=
    (eq_inv_coePolyRingHom_mul_iff hP₀_monic.ne_zero).mpr hQ₀
  have hmin₀ : IsMinimalRep f P₀ Q₀ := by
    refine ⟨hP₀_monic, hf₀, fun P' Q' hP' hf' ↦ ?_⟩
    have hP'_mem : P' ∈ Ideal.span ({P₀} : Set (OreExtension σ δ)) := by
      rw [← hI]
      exact ⟨Q', (eq_inv_coePolyRingHom_mul_iff hP').mp hf'⟩
    exact (rightDvd_iff_mem_span.mpr hP'_mem).natDegree_le hP'
  refine ⟨(P₀, Q₀), hmin₀, ?_⟩
  rintro ⟨P₁, Q₁⟩ ⟨hP₁_monic, hf₁, hdeg₁⟩
  have hP₁_mem : P₁ ∈ Ideal.span ({P₀} : Set (OreExtension σ δ)) := by
    rw [← hI]
    exact ⟨Q₁, (eq_inv_coePolyRingHom_mul_iff hP₁_monic.ne_zero).mp hf₁⟩
  obtain ⟨M, hMP⟩ := Ideal.mem_span_singleton'.mp hP₁_mem
  have hM_ne : M ≠ 0 := left_ne_zero_of_mul (hMP ▸ hP₁_monic.ne_zero)
  have hdeg_le : P₁.natDegree ≤ P₀.natDegree := hdeg₁ P₀ Q₀ hP₀_monic.ne_zero hf₀
  have hdeg_mul := hP₀_monic.natDegree_mul hM_ne
  rw [hMP] at hdeg_mul
  have hM_deg : M.natDegree = 0 := by omega
  have hMC : M = C (coeff M 0) := eq_C_coeff_zero_of_natDegree_eq_zero hM_deg
  have hM0 : coeff M 0 = 1 := by
    have hlc := hP₀_monic.leadingCoeff_mul M
    rw [hMP, monic_iff.mp hP₁_monic, hMC, leadingCoeff_C] at hlc
    exact hlc.symm
  have hP_eq : P₁ = P₀ := by rw [← hMP, hMC, hM0, C_one, one_mul]
  subst hP_eq
  have hQ_eq : Q₁ = Q₀ := coePolyRingHom_injective <| by
    rw [← (eq_inv_coePolyRingHom_mul_iff hP₀_monic.ne_zero).mp hf₁, hQ₀]
  exact Prod.ext rfl hQ_eq

/-- Denominator `P` of the unique minimal monic representation `P⁻¹ Q` of `f : SkewRatFunc σ δ`. -/
def minDenom (f : SkewRatFunc σ δ) : OreExtension σ δ :=
  (existsUnique_isMinimalRep f).choose.1

/-- Numerator `Q` of the unique minimal monic representation `P⁻¹ Q` of `f : SkewRatFunc σ δ`. -/
def minNum (f : SkewRatFunc σ δ) : OreExtension σ δ :=
  (existsUnique_isMinimalRep f).choose.2

/-- `(minDenom f, minNum f)` is the minimal monic left-quotient representation of `f`. -/
theorem isMinimalRep_minDenom_minNum (f : SkewRatFunc σ δ) :
    IsMinimalRep f (minDenom f) (minNum f) :=
  (existsUnique_isMinimalRep f).choose_spec.1

/-- The minimal denominator `minDenom f` of any skew rational function `f` is monic. -/
theorem monic_minDenom (f : SkewRatFunc σ δ) : (minDenom f).Monic :=
  (isMinimalRep_minDenom_minNum f).1

/-- The minimal denominator `minDenom f` of any skew rational function `f` is nonzero. -/
theorem minDenom_ne_zero (f : SkewRatFunc σ δ) : minDenom f ≠ 0 :=
  (monic_minDenom f).ne_zero

/-- Canonical minimal left-quotient identity `f = (minDenom f)⁻¹ * minNum f`. -/
theorem eq_inv_minDenom_mul_minNum (f : SkewRatFunc σ δ) :
    f = (coePolyRingHom (minDenom f))⁻¹ * coePolyRingHom (minNum f) :=
  (isMinimalRep_minDenom_minNum f).2.1

/-- Uniqueness of the minimal denominator: `IsMinimalRep f P Q` forces `P = minDenom f`. -/
theorem IsMinimalRep.eq_minDenom {f : SkewRatFunc σ δ} {P Q : OreExtension σ δ}
    (hmin : IsMinimalRep f P Q) : P = minDenom f :=
  congrArg Prod.fst ((existsUnique_isMinimalRep f).choose_spec.2 (P, Q) hmin)

/-- Uniqueness of the minimal numerator: `IsMinimalRep f P Q` forces `Q = minNum f`. -/
theorem IsMinimalRep.eq_minNum {f : SkewRatFunc σ δ} {P Q : OreExtension σ δ}
    (hmin : IsMinimalRep f P Q) : Q = minNum f :=
  congrArg Prod.snd ((existsUnique_isMinimalRep f).choose_spec.2 (P, Q) hmin)

/-- Left-factorization property of minimal representations: every left-quotient representation
`f = (P')⁻¹ * Q'` with `P' ≠ 0` is a nonzero left multiple `(M * P, M * Q)` of `(P, Q)`. -/
theorem IsMinimalRep.exists_mul_eq {f : SkewRatFunc σ δ} {P Q P' Q' : OreExtension σ δ}
    (hmin : IsMinimalRep f P Q) (hP' : P' ≠ 0)
    (hf' : f = (coePolyRingHom P')⁻¹ * coePolyRingHom Q') :
    ∃ M : OreExtension σ δ, M ≠ 0 ∧ P' = M * P ∧ Q' = M * Q := by
  obtain ⟨P₀, hP₀_monic, hI⟩ := exists_monic_span_singleton_of_ne_bot (denomIdeal_ne_bot f)
  have hP₀_mem : P₀ ∈ denomIdeal f := by
    rw [hI]
    exact Ideal.mem_span_singleton_self P₀
  obtain ⟨Q₀, hQ₀⟩ := hP₀_mem
  have hmin₀ : IsMinimalRep f P₀ Q₀ := by
    refine ⟨hP₀_monic, (eq_inv_coePolyRingHom_mul_iff hP₀_monic.ne_zero).mpr hQ₀,
      fun A B hA hfA ↦ ?_⟩
    have hA_mem : A ∈ Ideal.span ({P₀} : Set (OreExtension σ δ)) := by
      rw [← hI]
      exact ⟨B, (eq_inv_coePolyRingHom_mul_iff hA).mp hfA⟩
    exact (rightDvd_iff_mem_span.mpr hA_mem).natDegree_le hA
  have hPP₀ : P = P₀ := hmin.eq_minDenom.trans hmin₀.eq_minDenom.symm
  subst hPP₀
  have hP'_mem : P' ∈ Ideal.span ({P} : Set (OreExtension σ δ)) := by
    rw [← hI]
    exact ⟨Q', (eq_inv_coePolyRingHom_mul_iff hP').mp hf'⟩
  obtain ⟨M, hMP⟩ := Ideal.mem_span_singleton'.mp hP'_mem
  have hM_ne : M ≠ 0 := left_ne_zero_of_mul (hMP ▸ hP')
  refine ⟨M, hM_ne, hMP.symm, coePolyRingHom_injective ?_⟩
  rw [← (eq_inv_coePolyRingHom_mul_iff hP').mp hf', ← hMP, map_mul, mul_assoc,
    (eq_inv_coePolyRingHom_mul_iff hmin.1.ne_zero).mp hmin.2.1, ← map_mul]

/-- A skew polynomial `coePolyRingHom Q` has minimal representation `(1, Q)`. -/
theorem isMinimalRep_coePolyRingHom (Q : OreExtension σ δ) :
    IsMinimalRep (coePolyRingHom Q) 1 Q :=
  ⟨monic_one, by simp, fun _ _ _ _ ↦ by simp⟩

@[simp, grind =]
theorem minDenom_coePolyRingHom (Q : OreExtension σ δ) :
    minDenom (coePolyRingHom Q) = 1 :=
  (isMinimalRep_coePolyRingHom Q).eq_minDenom.symm

@[simp, grind =]
theorem minNum_coePolyRingHom (Q : OreExtension σ δ) :
    minNum (coePolyRingHom Q) = Q :=
  (isMinimalRep_coePolyRingHom Q).eq_minNum.symm

/-- For a monic Ore polynomial `P`, the inverse `(coePolyRingHom P)⁻¹` has minimal representation
`(P, 1)`. -/
theorem isMinimalRep_inv_of_monic {P : OreExtension σ δ} (hP : P.Monic) :
    IsMinimalRep (coePolyRingHom P)⁻¹ P 1 := by
  refine ⟨hP, by simp, fun P' Q' hP' hf' ↦ ?_⟩
  have hmul : coePolyRingHom P' * (coePolyRingHom P)⁻¹ = coePolyRingHom Q' :=
    (eq_inv_coePolyRingHom_mul_iff hP').mp hf'
  have hP_ne := coePolyRingHom_ne_zero hP.ne_zero
  have hQP : P' = Q' * P := coePolyRingHom_injective <| by
    rw [map_mul, ← hmul, inv_mul_cancel_right₀ hP_ne]
  exact RightDvd.natDegree_le ⟨Q', hQP⟩ hP'

theorem minDenom_inv_of_monic {P : OreExtension σ δ} (hP : P.Monic) :
    minDenom (coePolyRingHom P)⁻¹ = P :=
  (isMinimalRep_inv_of_monic hP).eq_minDenom.symm

theorem minNum_inv_of_monic {P : OreExtension σ δ} (hP : P.Monic) :
    minNum (coePolyRingHom P)⁻¹ = 1 :=
  (isMinimalRep_inv_of_monic hP).eq_minNum.symm

/-- For any nonzero Ore polynomial `P`, `(coePolyRingHom P)⁻¹` has minimal representation
`(C P.leadingCoeff⁻¹ * P, C P.leadingCoeff⁻¹)`. -/
theorem isMinimalRep_inv_of_ne_zero {P : OreExtension σ δ} (hP : P ≠ 0) :
    IsMinimalRep (coePolyRingHom P)⁻¹ (C P.leadingCoeff⁻¹ * P) (C P.leadingCoeff⁻¹) := by
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr hP
  have hCc_ne : C (σ := σ) (δ := δ) P.leadingCoeff⁻¹ ≠ 0 := fun h0 ↦
    inv_ne_zero hlc (C_injective (h0.trans C.map_zero.symm))
  have hmonic : (C P.leadingCoeff⁻¹ * P).Monic := by
    rw [monic_iff, leadingCoeff_mul σ.toRingHom.injective, leadingCoeff_C, natDegree_C,
      Function.iterate_zero_apply, inv_mul_cancel₀ hlc]
  have hrep : (coePolyRingHom P)⁻¹ =
      (coePolyRingHom (C P.leadingCoeff⁻¹ * P))⁻¹ * coePolyRingHom (C P.leadingCoeff⁻¹) := by
    rw [map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (coePolyRingHom_ne_zero hCc_ne), mul_one]
  refine ⟨hmonic, hrep, fun P' Q' hP' hf' ↦ ?_⟩
  have hmul : coePolyRingHom P' * (coePolyRingHom P)⁻¹ = coePolyRingHom Q' :=
    (eq_inv_coePolyRingHom_mul_iff hP').mp hf'
  have hQP : P' = Q' * P := coePolyRingHom_injective <| by
    rw [map_mul, ← hmul, inv_mul_cancel_right₀ (coePolyRingHom_ne_zero hP)]
  rw [natDegree_mul σ.toRingHom.injective hCc_ne hP, natDegree_C, zero_add]
  exact RightDvd.natDegree_le ⟨Q', hQP⟩ hP'

/-- Minimal representation `(X - C b, 1)` of `invLinear σ δ b = (X - C b)⁻¹`. -/
theorem isMinimalRep_invLinear (b : K) :
    IsMinimalRep (invLinear σ δ b) (X - C b) 1 :=
  isMinimalRep_inv_of_monic (monic_X_sub_C b)

end MinimalRep

/-! ### 5. Domain of definition, skew rational evaluation, and conjugacy invariance -/

section EvaluationAndDomain

variable {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

/-- A skew rational function `f : SkewRatFunc σ δ` is *defined at* `a : K` if its minimal
denominator `minDenom f` is skew-invertible on the `(σ, δ)`-conjugacy orbit `ConjOrbit σ δ a`. -/
def IsDefinedAt (f : SkewRatFunc σ δ) (a : K) : Prop :=
  IsSkewInvertible (polyToOrbitRingHom a (minDenom f) : ConjOrbit σ δ a → K)

theorem isDefinedAt_def (f : SkewRatFunc σ δ) (a : K) :
    IsDefinedAt f a ↔ IsSkewInvertible (polyToOrbitRingHom a (minDenom f) : ConjOrbit σ δ a → K) :=
  Iff.rfl

/-- Characterization of `IsDefinedAt f a` using any minimal representation `(P, Q)` of `f`. -/
theorem IsMinimalRep.isDefinedAt_iff {f : SkewRatFunc σ δ} {P Q : OreExtension σ δ}
    (hmin : IsMinimalRep f P Q) (a : K) :
    IsDefinedAt f a ↔ IsSkewInvertible (polyToOrbitRingHom a P : ConjOrbit σ δ a → K) := by
  rw [isDefinedAt_def, hmin.eq_minDenom]

/-- `f` is defined at `a` if and only if `polyToOrbitRingHom a (minDenom f)` is a unit in
`SkewConvexRing K (ConjOrbit σ δ a)`. -/
theorem isDefinedAt_iff_isUnit_polyToOrbitRingHom (f : SkewRatFunc σ δ) (a : K) :
    IsDefinedAt f a ↔ IsUnit (polyToOrbitRingHom a (minDenom f)) :=
  (isUnit_skewConvexRing_iff (polyToOrbitRingHom a (minDenom f))).symm

/-- Value `f(a) = (P^{\langle -1 \rangle} ⋄ Q)(a)` of a skew rational function `f : SkewRatFunc σ δ`
at `a : K`, computed from its minimal representation `(minDenom f, minNum f)` on `ConjOrbit σ δ a`.
-/
def skewRatEval (f : SkewRatFunc σ δ) (a : K) : K :=
  leftSkewProd (skewInv (polyToOrbitRingHom a (minDenom f)))
    (polyToOrbitRingHom a (minNum f)) (conjOrbitBase σ δ a)

theorem skewRatEval_def (f : SkewRatFunc σ δ) (a : K) :
    skewRatEval f a =
      leftSkewProd (skewInv (polyToOrbitRingHom a (minDenom f)))
        (polyToOrbitRingHom a (minNum f)) (conjOrbitBase σ δ a) :=
  rfl

/-- Formula for `skewRatEval f a` in terms of any minimal representation `(P, Q)` of `f`. -/
theorem IsMinimalRep.skewRatEval_eq {f : SkewRatFunc σ δ} {P Q : OreExtension σ δ}
    (hmin : IsMinimalRep f P Q) (a : K) :
    skewRatEval f a =
      leftSkewProd (skewInv (polyToOrbitRingHom a P))
        (polyToOrbitRingHom a Q) (conjOrbitBase σ δ a) := by
  rw [skewRatEval_def, hmin.eq_minDenom, hmin.eq_minNum]

/-- Every Ore polynomial `coePolyRingHom Q` is defined everywhere on `K`. -/
@[simp]
theorem isDefinedAt_coePolyRingHom (Q : OreExtension σ δ) (a : K) :
    IsDefinedAt (coePolyRingHom Q) a := by
  rw [isDefinedAt_def, minDenom_coePolyRingHom, map_one, SkewConvexRing.coe_one]
  exact isSkewInvertible_one

/-- Skew rational evaluation of an embedded Ore polynomial `coePolyRingHom Q` agrees with
`skewEval a Q`. -/
@[simp, grind =]
theorem skewRatEval_coePolyRingHom (Q : OreExtension σ δ) (a : K) :
    skewRatEval (coePolyRingHom Q) a = skewEval a Q := by
  rw [skewRatEval_def, minDenom_coePolyRingHom, minNum_coePolyRingHom, map_one,
    SkewConvexRing.coe_one, skewInv_one, leftSkewProd_one_left, polyToOrbitRingHom_apply_base]

/-- The domain `dom(f) = {a : K | IsDefinedAt f a}` of a skew rational function `f`. -/
def skewRatDom (f : SkewRatFunc σ δ) : Set K :=
  {a : K | IsDefinedAt f a}

theorem skewRatDom_def (f : SkewRatFunc σ δ) :
    skewRatDom f = {a : K | IsDefinedAt f a} :=
  rfl

@[simp, grind =]
theorem mem_skewRatDom_iff {f : SkewRatFunc σ δ} {a : K} :
    a ∈ skewRatDom f ↔ IsDefinedAt f a :=
  Iff.rfl

/-- The evaluation map `dom(f) → K` sending `a ∈ skewRatDom f` to `skewRatEval f a`. -/
def skewRatDomEval (f : SkewRatFunc σ δ) : skewRatDom f → K :=
  fun a ↦ skewRatEval f a.1

@[simp, grind =]
theorem skewRatDomEval_apply (f : SkewRatFunc σ δ) (a : skewRatDom f) :
    skewRatDomEval f a = skewRatEval f a.1 :=
  rfl

/-- `Kˣ`-equivariant identification `ConjOrbit σ δ c ≃ ConjOrbit σ δ a` for `(σ, δ)`-conjugate
elements `a, c : K`. -/
private def conjOrbitCongr {a c : K} (hac : IsSkewConj σ δ a c) :
    ConjOrbit σ δ c ≃ ConjOrbit σ δ a where
  toFun y := ⟨y.1, by
    obtain ⟨u, hu⟩ := isSkewConj_iff.mp hac
    obtain ⟨v, hv⟩ := y.2
    dsimp only at hv
    refine ⟨v * u, ?_⟩
    change (v * u) • SkewConjAct.ofVal (σ := σ) (δ := δ) a = y.1
    have hua : u • SkewConjAct.ofVal (σ := σ) (δ := δ) a = SkewConjAct.ofVal c :=
      SkewConjAct.ext (by simpa only [toVal_smul, SkewConjAct.toVal_ofVal] using hu)
    rw [mul_smul, hua, hv]⟩
  invFun x := ⟨x.1, by
    obtain ⟨u, hu⟩ := isSkewConj_iff.mp hac.symm
    obtain ⟨v, hv⟩ := x.2
    dsimp only at hv
    refine ⟨v * u, ?_⟩
    change (v * u) • SkewConjAct.ofVal (σ := σ) (δ := δ) c = x.1
    have huc : u • SkewConjAct.ofVal (σ := σ) (δ := δ) c = SkewConjAct.ofVal a :=
      SkewConjAct.ext (by simpa only [toVal_smul, SkewConjAct.toVal_ofVal] using hu)
    rw [mul_smul, huc, hv]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private lemma conjOrbitCongr_smul {a c : K} (hac : IsSkewConj σ δ a c)
    (u : Kˣ) (y : ConjOrbit σ δ c) :
    conjOrbitCongr hac (u • y) = u • conjOrbitCongr hac y :=
  Subtype.ext rfl

private lemma pullback_conjOrbitCongr_polyToOrbitRingHom {a c : K} (hac : IsSkewConj σ δ a c)
    (P : OreExtension σ δ) :
    pullbackRingEquiv (conjOrbitCongr hac) (conjOrbitCongr_smul hac) (polyToOrbitRingHom a P) =
      polyToOrbitRingHom c P := by
  ext y
  change polyToOrbitRingHom a P (conjOrbitCongr hac y) = polyToOrbitRingHom c P y
  rw [polyToOrbitRingHom_apply, polyToOrbitRingHom_apply]
  rfl

/-- `(σ, δ)`-conjugate elements simultaneously belong or fail to belong to the domain of definition
of `f`. -/
theorem isDefinedAt_iff_of_isSkewConj {f : SkewRatFunc σ δ} {a c : K}
    (hac : IsSkewConj σ δ a c) :
    IsDefinedAt f a ↔ IsDefinedAt f c := by
  rw [isDefinedAt_iff_isUnit_polyToOrbitRingHom, isDefinedAt_iff_isUnit_polyToOrbitRingHom,
    ← pullback_conjOrbitCongr_polyToOrbitRingHom hac (minDenom f)]
  exact ⟨fun h ↦ h.map (pullbackRingEquiv (conjOrbitCongr hac) (conjOrbitCongr_smul hac)),
    fun h ↦ by
      simpa using h.map (pullbackRingEquiv (conjOrbitCongr hac) (conjOrbitCongr_smul hac)).symm⟩

/-- The domain `skewRatDom f` of any skew rational function `f` is `(σ, δ)`-conjugacy invariant. -/
theorem skewConj_mem_skewRatDom {f : SkewRatFunc σ δ} {a : K} (u : Kˣ)
    (ha : a ∈ skewRatDom f) :
    skewConj σ δ u a ∈ skewRatDom f :=
  mem_skewRatDom_iff.mpr
    ((isDefinedAt_iff_of_isSkewConj (isSkewConj_iff.mpr ⟨u, rfl⟩)).mp (mem_skewRatDom_iff.mp ha))

/-- When `f` is defined at `a`, evaluating `f` across all points `x` of `ConjOrbit σ δ a` coincides
with the single orbit function `(P^{\langle -1 \rangle} ⋄ Q)` on `ConjOrbit σ δ a`. -/
theorem skewRatEval_orbit_eq {f : SkewRatFunc σ δ} {a : K} (hdef : IsDefinedAt f a)
    (x : ConjOrbit σ δ a) :
    skewRatEval f x.1.toVal =
      leftSkewProd (skewInv (polyToOrbitRingHom a (minDenom f)))
        (polyToOrbitRingHom a (minNum f)) x := by
  let c : K := x.1.toVal
  have hac : IsSkewConj σ δ a c := by
    obtain ⟨u, hu⟩ := x.2
    exact isSkewConj_iff.mpr ⟨u, by
      simpa only [toVal_smul, SkewConjAct.toVal_ofVal] using congrArg SkewConjAct.toVal hu⟩
  have hdef_c : IsDefinedAt f c := (isDefinedAt_iff_of_isSkewConj hac).mp hdef
  let e := conjOrbitCongr hac
  let Φ := pullbackRingEquiv e (conjOrbitCongr_smul hac)
  let Pa : SkewConvexRing K (ConjOrbit σ δ a) := polyToOrbitRingHom a (minDenom f)
  let Qa : SkewConvexRing K (ConjOrbit σ δ a) := polyToOrbitRingHom a (minNum f)
  let Pinv : SkewConvexRing K (ConjOrbit σ δ a) := ⟨skewInv Pa, Pa.isSkewConvex.skewInv hdef⟩
  have hPa_mul : Pa * Pinv = 1 := SkewConvexRing.ext (congrFun (leftSkewProd_self_skewInv hdef))
  have hΦPa : Φ Pa = polyToOrbitRingHom c (minDenom f) :=
    pullback_conjOrbitCongr_polyToOrbitRingHom hac (minDenom f)
  have hΦQa : Φ Qa = polyToOrbitRingHom c (minNum f) :=
    pullback_conjOrbitCongr_polyToOrbitRingHom hac (minNum f)
  have hΦ_mul : leftSkewProd (polyToOrbitRingHom c (minDenom f)) (Φ Pinv) = 1 := by
    have h1 : Φ Pa * Φ Pinv = 1 := by rw [← map_mul, hPa_mul, map_one]
    rw [hΦPa] at h1
    exact funext (DFunLike.congr_fun h1)
  have hΦPinv : (Φ Pinv : ConjOrbit σ δ c → K) = skewInv (polyToOrbitRingHom c (minDenom f)) :=
    eq_skewInv_of_leftSkewProd_eq_one_right (isDefinedAt_def f c |>.mp hdef_c) hΦ_mul
  have he_base : e (conjOrbitBase σ δ c) = x := Subtype.ext (SkewConjAct.ofVal_toVal x.1)
  calc
    skewRatEval f c
      = (Φ Pinv * Φ Qa) (conjOrbitBase σ δ c) := by
          rw [skewRatEval_def, SkewConvexRing.mul_apply, hΦPinv, hΦQa]
    _ = Φ (Pinv * Qa) (conjOrbitBase σ δ c) := by rw [map_mul]
    _ = (Pinv * Qa) x := by
          change (Pinv * Qa) (e (conjOrbitBase σ δ c)) = (Pinv * Qa) x
          rw [he_base]
    _ = leftSkewProd (skewInv Pa) Qa x := rfl

/-- When `f` is defined at `a`, the restriction `x ↦ skewRatEval f x.1.toVal` to `ConjOrbit σ δ a`
is a skew-convex function. -/
theorem isSkewConvex_skewRatEval_orbit {f : SkewRatFunc σ δ} {a : K} (hdef : IsDefinedAt f a) :
    IsSkewConvex (fun x : ConjOrbit σ δ a ↦ skewRatEval f x.1.toVal) := by
  have heq : (fun x : ConjOrbit σ δ a ↦ skewRatEval f x.1.toVal) =
      leftSkewProd (skewInv (polyToOrbitRingHom a (minDenom f)))
        (polyToOrbitRingHom a (minNum f)) :=
    funext (skewRatEval_orbit_eq hdef)
  rw [heq]
  exact ((polyToOrbitRingHom a (minDenom f)).isSkewConvex.skewInv hdef).leftSkewProd
    (polyToOrbitRingHom a (minNum f)).isSkewConvex

end EvaluationAndDomain

/-! ### 6. Operator-bijectivity criteria and formulas via `skewModEnd` -/

section SkewModEndCriteria

variable {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

/-- `f` is defined at `a` if and only if `skewModEnd a (minDenom f)` is a unit in
`Module.End (centralizerSubfield σ δ a)ᵐᵒᵖ K`. -/
theorem isDefinedAt_iff_isUnit_skewModEnd (f : SkewRatFunc σ δ) (a : K) :
    IsDefinedAt f a ↔ IsUnit (skewModEnd a (minDenom f)) := by
  rw [isDefinedAt_iff_isUnit_polyToOrbitRingHom,
    ← skewConvexRingOrbitEquivSkewModEnd_polyToOrbitRingHom a (minDenom f)]
  exact ⟨fun h ↦ h.map (skewConvexRingOrbitEquivSkewModEnd (σ := σ) (δ := δ) a),
    fun h ↦ by
      simpa only [RingEquiv.coe_toMulEquiv, RingEquiv.symm_apply_apply] using
        h.map (skewConvexRingOrbitEquivSkewModEnd (σ := σ) (δ := δ) a).symm⟩

/-- For any minimal representation `(P, Q)` of `f`, `IsDefinedAt f a` holds if and only if
`skewModEnd a P` is a unit. -/
theorem IsMinimalRep.isDefinedAt_iff_isUnit_skewModEnd {f : SkewRatFunc σ δ}
    {P Q : OreExtension σ δ} (hmin : IsMinimalRep f P Q) (a : K) :
    IsDefinedAt f a ↔ IsUnit (skewModEnd a P) := by
  rw [SkewConvex.isDefinedAt_iff_isUnit_skewModEnd, hmin.eq_minDenom]

/-- `f` is defined at `a` if and only if Leroy's operator `skewModEnd a (minDenom f) : K → K` is
bijective. -/
theorem isDefinedAt_iff_bijective_skewModEnd (f : SkewRatFunc σ δ) (a : K) :
    IsDefinedAt f a ↔ Function.Bijective (skewModEnd a (minDenom f)) := by
  rw [isDefinedAt_iff_isUnit_skewModEnd, Module.End.isUnit_iff]

/-- For any minimal representation `(P, Q)` of `f`, `IsDefinedAt f a` holds if and only if
`skewModEnd a P` is bijective. -/
theorem IsMinimalRep.isDefinedAt_iff_bijective_skewModEnd {f : SkewRatFunc σ δ}
    {P Q : OreExtension σ δ} (hmin : IsMinimalRep f P Q) (a : K) :
    IsDefinedAt f a ↔ Function.Bijective (skewModEnd a P) := by
  rw [SkewConvex.isDefinedAt_iff_bijective_skewModEnd, hmin.eq_minDenom]

/-- Operator-inverse evaluation formula `skewRatEval f a = (skewModEnd a P)⁻¹ (skewEval a Q)` when
`(P, Q)` is the minimal representation of `f` and `skewModEnd a P` is bijective. -/
theorem IsMinimalRep.skewRatEval_eq_skewModEnd_inv_apply {f : SkewRatFunc σ δ}
    {P Q : OreExtension σ δ} {a : K} (hmin : IsMinimalRep f P Q)
    (hbij : Function.Bijective (skewModEnd a P)) :
    skewRatEval f a = (LinearEquiv.ofBijective (skewModEnd a P) hbij).symm (skewEval a Q) := by
  have hinv : IsSkewInvertible (polyToOrbitRingHom a P : ConjOrbit σ δ a → K) :=
    (hmin.isDefinedAt_iff a).mp ((hmin.isDefinedAt_iff_bijective_skewModEnd a).mpr hbij)
  let Ψ := skewConvexRingOrbitEquivSkewModEnd (σ := σ) (δ := δ) a
  let Pa : SkewConvexRing K (ConjOrbit σ δ a) := polyToOrbitRingHom a P
  let Qa : SkewConvexRing K (ConjOrbit σ δ a) := polyToOrbitRingHom a Q
  let Pinv : SkewConvexRing K (ConjOrbit σ δ a) := ⟨skewInv Pa, Pa.isSkewConvex.skewInv hinv⟩
  let e := LinearEquiv.ofBijective (skewModEnd a P) hbij
  have hPa_mul : Pa * Pinv = 1 := SkewConvexRing.ext (congrFun (leftSkewProd_self_skewInv hinv))
  have hΨ_mul : skewModEnd a P * Ψ Pinv = 1 := by
    rw [← skewConvexRingOrbitEquivSkewModEnd_polyToOrbitRingHom a P, ← map_mul, hPa_mul, map_one]
  have hΨPinv_apply : ∀ y : K, Ψ Pinv y = e.symm y := fun y ↦ by
    apply e.injective
    rw [e.apply_symm_apply]
    exact LinearMap.congr_fun hΨ_mul y
  calc
    skewRatEval f a
      = (Pinv * Qa) (conjOrbitBase σ δ a) := hmin.skewRatEval_eq a
    _ = Ψ (Pinv * Qa) 1 := (skewConvexRingOrbitEquivSkewModEnd_apply_one a (Pinv * Qa)).symm
    _ = Ψ Pinv (Ψ Qa 1) := by rw [map_mul]; rfl
    _ = e.symm (skewEval a Q) := by
        rw [hΨPinv_apply, skewConvexRingOrbitEquivSkewModEnd_polyToOrbitRingHom,
          skewModEnd_apply_one]

/-- Operator-composition evaluation formula
`skewRatEval f a = ((skewModEnd a P)⁻¹ ∘ skewModEnd a Q) 1` when `(P, Q)` is the minimal
representation of `f` and `skewModEnd a P` is bijective. -/
theorem IsMinimalRep.skewRatEval_eq_skewModEnd_comp_one {f : SkewRatFunc σ δ}
    {P Q : OreExtension σ δ} {a : K} (hmin : IsMinimalRep f P Q)
    (hbij : Function.Bijective (skewModEnd a P)) :
    skewRatEval f a =
      ((LinearEquiv.ofBijective (skewModEnd a P) hbij).symm.toLinearMap.comp
        (skewModEnd a Q)) 1 := by
  rw [hmin.skewRatEval_eq_skewModEnd_inv_apply hbij, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, skewModEnd_apply_one]

/-- If `f` is defined at `a`, then `minDenom f` has no right root in `skewConjClass σ δ a`. -/
theorem skewEval_minDenom_ne_zero_of_isDefinedAt {f : SkewRatFunc σ δ} {a c : K}
    (hdef : IsDefinedAt f a) (hc : c ∈ skewConjClass σ δ a) :
    skewEval c (minDenom f) ≠ 0 := by
  obtain ⟨hnz, -⟩ := (isSkewInvertible_iff _).mp ((isDefinedAt_def f a).mp hdef)
  let x : ConjOrbit σ δ a := (conjOrbitEquivSkewConjClass σ δ a).symm ⟨c, hc⟩
  simpa [x] using hnz x

end SkewModEndCriteria

/-! ### 7. Semi-invariant denominators, quadratic involutive example, and empty domains -/

section SemiInvariantAndExamples

variable {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

private lemma skewModEnd_apply_of_monic_isSemiInvariant {P : OreExtension σ δ} {n : ℕ}
    (hP : P.Monic) (hsemi : IsSemiInvariant P) (hn : P.natDegree = n) (a x : K) :
    skewModEnd a P x = (σ : K → K)^[n] x * skewEval a P := by
  rw [skewModEnd_apply]
  by_cases hx : x = 0
  · subst hx
    rw [dite_eq_left rfl, iterate_map_zero σ n, zero_mul]
  · rw [dite_eq_right hx]
    have heq := skewEval_skewConj_mul_of_monic_isSemiInvariant hP hsemi (Units.mk0 x hx) a
    rw [hn] at heq
    exact heq

private lemma ringEquiv_iterate_symm_apply (e : K ≃+* K) (n : ℕ) (x : K) :
    (e.symm : K → K)^[n] ((e : K → K)^[n] x) = x :=
  (Function.LeftInverse.iterate e.symm_apply_apply n) x

private lemma ringEquiv_iterate_apply_symm (e : K ≃+* K) (n : ℕ) (x : K) :
    (e : K → K)^[n] ((e.symm : K → K)^[n] x) = x :=
  (Function.RightInverse.iterate e.apply_symm_apply n) x

private lemma ringEquiv_iterate_map_inv (e : K ≃+* K) :
    ∀ (n : ℕ) (x : K), (e : K → K)^[n] x⁻¹ = ((e : K → K)^[n] x)⁻¹
  | 0, _ => rfl
  | n + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ringEquiv_iterate_map_inv e n x, map_inv₀ e]

private lemma bijective_skewModEnd_of_isSemiInvariant (hσ : Function.Bijective σ)
    {P : OreExtension σ δ} {n : ℕ} (hP : P.Monic) (hsemi : IsSemiInvariant P)
    (hn : P.natDegree = n) {a : K} (ha : skewEval a P ≠ 0) :
    Function.Bijective (skewModEnd a P) := by
  let eσ : K ≃+* K := RingEquiv.ofBijective σ hσ
  have hcoe : (eσ : K → K) = (σ : K → K) := rfl
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun y ↦ eσ.symm^[n] (y * (skewEval a P)⁻¹), fun x ↦ ?_, fun y ↦ ?_⟩
  · dsimp only
    rw [skewModEnd_apply_of_monic_isSemiInvariant hP hsemi hn, ← hcoe, mul_inv_cancel_right₀ ha,
      ringEquiv_iterate_symm_apply]
  · dsimp only
    rw [skewModEnd_apply_of_monic_isSemiInvariant hP hsemi hn, ← hcoe,
      ringEquiv_iterate_apply_symm, inv_mul_cancel_right₀ ha]

/-- When `σ` is bijective and `(P, Q)` is the minimal representation of `f` with `P` semi-invariant,
`f` is defined at `a` if and only if `skewEval a P ≠ 0`. -/
theorem IsMinimalRep.isDefinedAt_iff_of_isSemiInvariant (hσ : Function.Bijective σ)
    {f : SkewRatFunc σ δ} {P Q : OreExtension σ δ} (hmin : IsMinimalRep f P Q)
    (hsemi : IsSemiInvariant P) (a : K) :
    IsDefinedAt f a ↔ skewEval a P ≠ 0 := by
  rw [hmin.isDefinedAt_iff_bijective_skewModEnd]
  refine ⟨fun hbij ha0 ↦ ?_, bijective_skewModEnd_of_isSemiInvariant hσ hmin.1 hsemi rfl⟩
  have h10 : skewModEnd a P 1 = skewModEnd a P 0 := by
    rw [skewModEnd_apply_one, ha0, map_zero]
  exact one_ne_zero (hbij.1 h10)

/-- When `σ` is bijective and `(P, Q)` is the minimal representation of `f` with `P` semi-invariant
of degree `n`, `skewRatEval f a = σ^{-n}(Q(a)) * σ^{-n}(P(a))⁻¹` for every `a` with `P(a) ≠ 0`. -/
theorem IsMinimalRep.skewRatEval_eq_iterate_symm_mul_inv_of_isSemiInvariant
    (hσ : Function.Bijective σ) {f : SkewRatFunc σ δ} {P Q : OreExtension σ δ} {n : ℕ}
    (hmin : IsMinimalRep f P Q) (hsemi : IsSemiInvariant P) (hn : P.natDegree = n) {a : K}
    (ha : skewEval a P ≠ 0) :
    skewRatEval f a =
      (RingEquiv.ofBijective σ hσ).symm^[n] (skewEval a Q) *
        ((RingEquiv.ofBijective σ hσ).symm^[n] (skewEval a P))⁻¹ := by
  let eσ : K ≃+* K := RingEquiv.ofBijective σ hσ
  have hcoe : (eσ : K → K) = (σ : K → K) := rfl
  have hbij := bijective_skewModEnd_of_isSemiInvariant hσ hmin.1 hsemi hn ha
  rw [hmin.skewRatEval_eq_skewModEnd_inv_apply hbij]
  let e := LinearEquiv.ofBijective (skewModEnd a P) hbij
  change e.symm (skewEval a Q) = eσ.symm^[n] (skewEval a Q) * (eσ.symm^[n] (skewEval a P))⁻¹
  apply e.injective
  rw [e.apply_symm_apply]
  symm
  change skewModEnd a P (eσ.symm^[n] (skewEval a Q) * (eσ.symm^[n] (skewEval a P))⁻¹) = skewEval a Q
  rw [← ringEquiv_iterate_map_inv eσ.symm n (skewEval a P), ← iterate_map_mul eσ.symm n,
    skewModEnd_apply_of_monic_isSemiInvariant hmin.1 hsemi hn, ← hcoe,
    ringEquiv_iterate_apply_symm, inv_mul_cancel_right₀ ha]

/-- Nonzero-numerator semi-invariant evaluation formula
`skewRatEval f a = (σ^{-n}(P(^{Q(a)} a)))⁻¹ * Q(a)` when `P(a) ≠ 0` and `Q(a) ≠ 0`. -/
theorem IsMinimalRep.skewRatEval_eq_of_isSemiInvariant_of_ne_zero
    (hσ : Function.Bijective σ) {f : SkewRatFunc σ δ} {P Q : OreExtension σ δ} {n : ℕ}
    (hmin : IsMinimalRep f P Q) (hsemi : IsSemiInvariant P) (hn : P.natDegree = n) {a : K}
    (ha : skewEval a P ≠ 0) (hQ : skewEval a Q ≠ 0) :
    skewRatEval f a =
      ((RingEquiv.ofBijective σ hσ).symm^[n]
        (skewEval (skewConj σ δ (Units.mk0 (skewEval a Q) hQ) a) P))⁻¹ * skewEval a Q := by
  let eσ : K ≃+* K := RingEquiv.ofBijective σ hσ
  have hcoe : (eσ : K → K) = (σ : K → K) := rfl
  let u : Kˣ := Units.mk0 (skewEval a Q) hQ
  rw [hmin.skewRatEval_eq_iterate_symm_mul_inv_of_isSemiInvariant hσ hsemi hn ha]
  have hconj := skewEval_skewConj_mul_of_monic_isSemiInvariant hmin.1 hsemi u a
  rw [hn, ← hcoe] at hconj
  have hconj_symm :
      eσ.symm^[n] (skewEval (skewConj σ δ u a) P) * eσ.symm^[n] (u : K) =
        (u : K) * eσ.symm^[n] (skewEval a P) := by
    have h1 := congrArg (eσ.symm^[n]) hconj
    rw [iterate_map_mul eσ.symm n, iterate_map_mul eσ.symm n,
      ringEquiv_iterate_symm_apply eσ n (u : K)] at h1
    exact h1
  have hC_ne : eσ.symm^[n] (skewEval a P) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg ((eσ : K → K)^[n]) h0
    rw [ringEquiv_iterate_apply_symm eσ n, iterate_map_zero eσ n] at h1
    exact ha h1
  have hA_ne : eσ.symm^[n] (skewEval (skewConj σ δ u a) P) ≠ 0 :=
    left_ne_zero_of_mul (hconj_symm.symm ▸ mul_ne_zero hQ hC_ne)
  change eσ.symm^[n] (u : K) * (eσ.symm^[n] (skewEval a P))⁻¹ =
    (eσ.symm^[n] (skewEval (skewConj σ δ u a) P))⁻¹ * (u : K)
  calc
    eσ.symm^[n] (u : K) * (eσ.symm^[n] (skewEval a P))⁻¹
      = (eσ.symm^[n] (skewEval (skewConj σ δ u a) P))⁻¹ *
          (eσ.symm^[n] (skewEval (skewConj σ δ u a) P) * eσ.symm^[n] (u : K)) *
          (eσ.symm^[n] (skewEval a P))⁻¹ := by
            rw [inv_mul_cancel_left₀ hA_ne]
    _ = (eσ.symm^[n] (skewEval (skewConj σ δ u a) P))⁻¹ * (u : K) := by
          rw [hconj_symm, mul_assoc, mul_inv_cancel_right₀ hC_ne]

/-- Semi-invariant denominator evaluation formula for `skewRatEval f a` when `σ` is bijective and
`P(a) ≠ 0`, returning `0` when `Q(a) = 0` and `(σ^{-n}(P(^{Q(a)} a)))⁻¹ * Q(a)` when `Q(a) ≠ 0`. -/
theorem IsMinimalRep.skewRatEval_eq_of_isSemiInvariant
    (hσ : Function.Bijective σ) {f : SkewRatFunc σ δ} {P Q : OreExtension σ δ} {n : ℕ}
    (hmin : IsMinimalRep f P Q) (hsemi : IsSemiInvariant P) (hn : P.natDegree = n) {a : K}
    (ha : skewEval a P ≠ 0) :
    skewRatEval f a =
      @dite K (skewEval a Q = 0) (Classical.propDecidable _) (fun _ ↦ 0)
        (fun hQ ↦ ((RingEquiv.ofBijective σ hσ).symm^[n]
          (skewEval (skewConj σ δ (Units.mk0 (skewEval a Q) hQ) a) P))⁻¹ * skewEval a Q) := by
  by_cases hQ : skewEval a Q = 0
  · rw [dite_eq_left hQ, hmin.skewRatEval_eq_iterate_symm_mul_inv_of_isSemiInvariant hσ hsemi hn ha,
      hQ, iterate_map_zero (RingEquiv.ofBijective σ hσ).symm n, zero_mul]
  · rw [dite_eq_right hQ]
    exact hmin.skewRatEval_eq_of_isSemiInvariant_of_ne_zero hσ hsemi hn ha hQ

/-- When `σ` is involutive, `δ = 0`, and `b` lies in the center of `K`, the quadratic skew
polynomial `X ^ 2 + C b` is semi-invariant. -/
theorem isSemiInvariant_X_sq_add_C (hσ : Function.Involutive σ) {b : K}
    (hb : b ∈ Subfield.center K) :
    IsSemiInvariant (X (σ := σ) (δ := 0) ^ 2 + C b) := by
  rw [isSemiInvariant_def]
  intro x
  refine ⟨x, ?_⟩
  have hσ2 : (σ : K → K)^[2] x = x := hσ x
  have hbx : b * x = x * b := (Subfield.mem_center_iff.mp hb x).symm
  rw [add_mul, X_pow_mul_C_zero, hσ2, ← C_mul, hbx, C_mul, mul_add]

private lemma monic_and_natDegree_X_sq_add_C (b : K) :
    (X (σ := σ) (δ := 0) ^ 2 + C b).Monic ∧ (X (σ := σ) (δ := 0) ^ 2 + C b).natDegree = 2 := by
  have hle : (X (σ := σ) (δ := 0) ^ 2 + C b).natDegree ≤ 2 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    rw [X_pow_eq_monomial]
    exact natDegree_monomial_le 2 1
  have hcoeff2 : coeff (X (σ := σ) (δ := 0) ^ 2 + C b) 2 = 1 := by
    rw [coeff_add, X_pow_eq_monomial, coeff_monomial, coeff_C]
    simp
  have hdeg : (X (σ := σ) (δ := 0) ^ 2 + C b).natDegree = 2 :=
    hle.antisymm (le_natDegree_of_ne_zero (by rw [hcoeff2]; exact one_ne_zero))
  exact ⟨monic_iff.mpr (by rw [leadingCoeff_def, hdeg, hcoeff2]), hdeg⟩

private lemma skewEval_X_sq_add_C (a b : K) :
    skewEval a (X (σ := σ) (δ := 0) ^ 2 + C b) = σ a * a + b := by
  rw [map_add, skewEval_X_pow, skewEval_C, normPower_succ, normPower_one]
  simp

/-- When `σ` is involutive and `b ∈ Subfield.center K`, `(X ^ 2 + C b)⁻¹` is defined at `a : K` if
and only if `σ a * a + b ≠ 0`. -/
theorem isDefinedAt_inv_X_sq_add_C_iff (hσ : Function.Involutive σ) {b : K}
    (hb : b ∈ Subfield.center K) (a : K) :
    IsDefinedAt (coePolyRingHom (X (σ := σ) (δ := 0) ^ 2 + C b))⁻¹ a ↔ σ a * a + b ≠ 0 := by
  obtain ⟨hmonic, _⟩ := monic_and_natDegree_X_sq_add_C (σ := σ) b
  rw [(isMinimalRep_inv_of_monic hmonic).isDefinedAt_iff_of_isSemiInvariant hσ.bijective
    (isSemiInvariant_X_sq_add_C hσ hb) a, skewEval_X_sq_add_C]

/-- When `σ` is involutive, `b ∈ Subfield.center K`, and `σ a * a + b ≠ 0`, evaluating
`(X ^ 2 + C b)⁻¹` at `a` yields `(σ a * a + b)⁻¹`. -/
theorem skewRatEval_inv_X_sq_add_C (hσ : Function.Involutive σ) {b : K}
    (hb : b ∈ Subfield.center K) {a : K} (ha : σ a * a + b ≠ 0) :
    skewRatEval (coePolyRingHom (X (σ := σ) (δ := 0) ^ 2 + C b))⁻¹ a = (σ a * a + b)⁻¹ := by
  obtain ⟨hmonic, hdeg⟩ := monic_and_natDegree_X_sq_add_C (σ := σ) b
  have heval_ne : skewEval a (X (σ := σ) (δ := 0) ^ 2 + C b) ≠ 0 := by
    rwa [skewEval_X_sq_add_C]
  rw [(isMinimalRep_inv_of_monic hmonic).skewRatEval_eq_iterate_symm_mul_inv_of_isSemiInvariant
    hσ.bijective (isSemiInvariant_X_sq_add_C hσ hb) hdeg heval_ne, skewEval_one,
    skewEval_X_sq_add_C]
  let eσ : K ≃+* K := RingEquiv.ofBijective σ hσ.bijective
  have hsymm_sq : ∀ y : K, eσ.symm^[2] y = y := fun y ↦ by
    apply (show Function.Injective (eσ : K → K) from eσ.injective)
    apply (show Function.Injective (eσ : K → K) from eσ.injective)
    change (eσ : K → K)^[2] (eσ.symm^[2] y) = σ (σ y)
    rw [ringEquiv_iterate_apply_symm eσ 2 y, hσ y]
  change eσ.symm^[2] 1 * (eσ.symm^[2] (σ a * a + b))⁻¹ = (σ a * a + b)⁻¹
  rw [hsymm_sq 1, hsymm_sq (σ a * a + b), one_mul]

/-- If every irreducible Ore polynomial in `OreExtension σ δ` has degree `1` and every `(σ, δ)`-
conjugacy class is all of `K`, then every non-polynomial skew rational function has empty domain. -/
theorem skewRatDom_eq_empty_of_irreducible_natDegree_eq_one
    (hirr : ∀ P : OreExtension σ δ, IsIrreducible P → P.natDegree = 1)
    (hconj : ∀ a : K, skewConjClass σ δ a = Set.univ)
    {f : SkewRatFunc σ δ} (hf : f ∉ Set.range (coePolyRingHom (σ := σ) (δ := δ))) :
    skewRatDom f = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_
  have hdef : IsDefinedAt f a := mem_skewRatDom_iff.mp ha
  have hP_deg_pos : 1 ≤ (minDenom f).natDegree := by
    by_contra hlt
    have hdeg0 : (minDenom f).natDegree = 0 := by omega
    have hPC : minDenom f = C (coeff (minDenom f) 0) := eq_C_coeff_zero_of_natDegree_eq_zero hdeg0
    have hP0 : coeff (minDenom f) 0 = 1 := by
      have hlc := monic_iff.mp (monic_minDenom f)
      rwa [hPC, leadingCoeff_C] at hlc
    have hP1 : minDenom f = 1 := by rw [hPC, hP0, C_one]
    refine hf ⟨minNum f, ?_⟩
    have hrep := eq_inv_minDenom_mul_minNum f
    rw [hP1, map_one, inv_one, one_mul] at hrep
    exact hrep.symm
  obtain ⟨L, hL_irr, hL_prod⟩ := exists_prod_isIrreducible hP_deg_pos
  rcases List.eq_nil_or_concat L with rfl | ⟨L', R, rfl⟩
  · rw [List.prod_nil] at hL_prod
    rw [← hL_prod, natDegree_one] at hP_deg_pos
    omega
  · rw [List.concat_eq_append] at hL_irr hL_prod
    have hR_irr : IsIrreducible R := hL_irr R (by simp)
    have hR_deg1 : R.natDegree = 1 := hirr R hR_irr
    have hR_eq : R = C (coeff R 1) * X + C (coeff R 0) := by
      ext i
      rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
      rcases i with _ | _ | i
      · simp
      · simp
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < i + 2)]
        simp
    have hr1_ne : coeff R 1 ≠ 0 := by
      rw [← hR_deg1, ← leadingCoeff_def]
      exact leadingCoeff_eq_zero.not.mpr hR_irr.ne_zero
    let c : K := -(coeff R 1)⁻¹ * coeff R 0
    have hc_root_R : skewEval c R = 0 := by
      rw [hR_eq, map_add, skewEval_C_mul, skewEval_X, skewEval_C]
      change coeff R 1 * (-(coeff R 1)⁻¹ * coeff R 0) + coeff R 0 = 0
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hr1_ne, neg_one_mul, neg_add_cancel]
    have hc_root_P : skewEval c (minDenom f) = 0 := by
      rw [← hL_prod, List.prod_append, List.prod_singleton, skewEval_mul, dite_eq_left hc_root_R]
    have hc_mem : c ∈ skewConjClass σ δ a := by
      rw [hconj a]
      exact Set.mem_univ c
    exact skewEval_minDenom_ne_zero_of_isDefinedAt hdef hc_mem hc_root_P

end SemiInvariantAndExamples

end SkewRatFunc

end SkewConvex

end Papers.arxiv_2308_12402

end
