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
# Maximal Left Ore Subsets, the Ring Homomorphism `ev_a`, and the Product Formula

For a division ring `K` over a commutative semiring `k`, a `k`-algebra endomorphism
`σ : K →ₐ[k] K`, a `σ`-derivation `δ : SigmaDerivation σ`, and a basepoint `a : K`, this module
formalizes Section 3.4 of Aryapoor's *Skew-Convex Function Rings and Evaluation of Skew Rational
Functions*:

1. **Definedness set `Def(a)` and orbit evaluation `ev_a` (`skewRatDefSet`,
   `skewRatOrbitEval`)**: the set `skewRatDefSet σ δ a` of skew rational functions defined at `a`
   admits the canonical orbit evaluation map
   `skewRatOrbitEval a : skewRatDefSet σ δ a → SkewConvexRing K (ConjOrbit σ δ a)`.
2. **Left Ore subsets, factor-definedness, and the unique maximal left Ore subset `S(a)`
   (`IsLeftOreSubset`, `IsPolyFactor`, `HasDefinedFactors`, `maxOreSet`, `maxOreSubmonoid`)**:
   left Ore subsets of `OreExtension σ δ` are closed under arbitrary unions, yielding a unique
   maximal left Ore subset `maxOreSet σ δ a` all of whose monic irreducible factors have inverses
   in `skewRatDefSet σ δ a`. Via Ore's unique factorization theorem and similarity invariance of
   `skewModEnd` units, `maxOreSet σ δ a` is closed under `1` and multiplication without any
   finite-dimensionality assumption, forming a regular left Ore submonoid `maxOreSubmonoid σ δ a`.
3. **The Ore localization subring `Def_o(a)`, ring homomorphism `ev_a`, and product formula
   (`skewRatDefOre`, `oreLocalizationMaxOreEquiv`, `skewRatDefOre_le_skewRatDefSet`,
   `skewRatDefOreEvalRingHom`, `skewRatEval_mul_of_mem_skewRatDefOre`)**: the left-quotient subring
   `skewRatDefOre σ δ a ≤ SkewRatFunc σ δ` is canonically ring-isomorphic to the abstract Ore
   localization `(maxOreSubmonoid σ δ a)⁻¹ K[T; σ, δ]`, is contained in `skewRatDefSet σ δ a`, and
   restricts `ev_a` to a unital ring homomorphism into `SkewConvexRing K (ConjOrbit σ δ a)`. At the
   basepoint `a`, multiplicativity yields the twisted product evaluation formula for `f * g`.
4. **Linear membership, algebraic conjugacy classes, and real quaternions
   (`X_sub_C_mem_maxOreSet_iff`, `mem_maxOreSet_iff_of_isAlgebraicConjClass`,
   `skewRatDefOre_eq_skewRatDefSet_of_isAlgebraicConjClass`, `skewRatDefOre_quat_eq_skewRatDefSet`,
   `mem_skewRatDefOre_quat_iff`, `quat_product_formula_nontrivial_witness`)**: a linear polynomial
   `X - C b` lies in `maxOreSet σ δ a` iff `(X - C b)⁻¹ ∈ skewRatDefSet σ δ a`; when the conjugacy
   class of `a` is `(σ, δ)`-algebraic, `maxOreSet σ δ a` consists of all polynomials without right
   roots in `skewConjClass σ δ a` and `Def_o(a) = Def(a)`. Specializing to `ℍ[T]` characterizes
   `Def(q₀)` as a subring of `ℍ(T)` and witnesses strict non-commutativity of the conjugation twist
   in the product formula.

## Main declarations

- `SkewConvex.skewRatDefSet`, `SkewConvex.skewRatOrbitEval`: the set `Def(a)` of skew rational
  functions defined at `a` and the evaluation map `ev_a : Def(a) → 𝒮(Δ^{σ, δ}(a))`.
- `SkewConvex.IsLeftOreSubset`, `SkewConvex.isLeftOreSubset_sUnion`, `SkewConvex.IsPolyFactor`,
  `SkewConvex.HasDefinedFactors`: left Ore subsets, two-sided polynomial factors, and definedness
  of inverses of all monic irreducible factors.
- `SkewConvex.maxOreSet`, `SkewConvex.isLeftOreSubset_maxOreSet`,
  `SkewConvex.hasDefinedFactors_of_mem_maxOreSet`,
  `SkewConvex.subset_maxOreSet_of_isLeftOreSubset`, `SkewConvex.existsUnique_maxOreSet`:
  the unique maximal left Ore subset `S(a)` with defined monic irreducible factor inverses.
- `SkewConvex.isUnit_polyToOrbitRingHom_of_hasDefinedFactors`,
  `SkewConvex.isUnit_skewModEnd_of_hasDefinedFactors`, `SkewConvex.HasDefinedFactors.mul`,
  `SkewConvex.one_mem_maxOreSet`, `SkewConvex.mul_mem_maxOreSet`, `SkewConvex.maxOreSubmonoid`,
  `SkewConvex.isRegularSubmonoid_maxOreSubmonoid`, `SkewConvex.satisfiesLeftOre_maxOreSubmonoid`,
  `SkewConvex.instOreSetMaxOreSubmonoid`: multiplicative closure and `OreSet` structure on `S(a)`.
- `SkewConvex.skewRatDefOre`, `SkewConvex.polyToSkewRatDefOreRingHom`,
  `SkewConvex.isLeftOreLocalization_polyToSkewRatDefOreRingHom`,
  `SkewConvex.oreLocalizationMaxOreEquiv`, `SkewConvex.skewRatDefOre_le_skewRatDefSet`:
  the Ore localization subring `Def_o(a) ≤ SkewRatFunc σ δ`, its isomorphism with
  `S(a)⁻¹ K[T; σ, δ]`, and the inclusion `Def_o(a) ⊆ Def(a)`.
- `SkewConvex.skewRatDefOreEvalRingHom`, `SkewConvex.skewRatEval_mul_of_mem_skewRatDefOre`,
  `SkewConvex.skewRatEval_mul_of_mem_skewRatDefOre_of_eq_zero`,
  `SkewConvex.skewRatEval_mul_of_mem_skewRatDefOre_of_ne_zero`: ring homomorphism
  `ev_a : Def_o(a) →+* 𝒮(Δ^{σ, δ}(a))` and the product formula for skew rational functions.
- `SkewConvex.X_sub_C_mem_maxOreSet_iff`, `SkewConvex.invLinear_mem_skewRatDefOre_iff`,
  `SkewConvex.mem_maxOreSet_iff_of_isAlgebraicConjClass`,
  `SkewConvex.skewRatDefOre_eq_skewRatDefSet_of_isAlgebraicConjClass`: linear membership in `S(a)`
  and complete characterization of `S(a)` and `Def_o(a) = Def(a)` for algebraic conjugacy classes.
- `SkewConvex.mem_maxOreSet_quat_iff`, `SkewConvex.skewRatDefOre_quat_eq_skewRatDefSet`,
  `SkewConvex.mem_skewRatDefOre_quat_iff`, `SkewConvex.mem_skewRatDefSet_quat_iff`,
  `SkewConvex.quat_product_formula_nontrivial_witness`: quaternionic specialization over `ℍ(T)`
  and non-commutative product-formula witness.

## Source correspondence

- `SkewConvexFunctionRings.tex`:
  - Definitions of `Def(a)` and `ev_a` (lines 425–426):
    `SkewConvex.skewRatDefSet`, `SkewConvex.skewRatDefSet_def`,
    `SkewConvex.mem_skewRatDefSet_iff`, `SkewConvex.skewRatOrbitEval`,
    `SkewConvex.skewRatOrbitEval_def`, `SkewConvex.skewRatOrbitEval_apply`,
    `SkewConvex.skewRatOrbitEval_apply_base`.
  - Maximal left Ore subset `S(a)` and `Def_o(a) = S(a)⁻¹ K[T; σ, δ] ⊆ Def(a)` (lines 428–431):
    `SkewConvex.IsLeftOreSubset`, `SkewConvex.isLeftOreSubset_def`,
    `SkewConvex.isLeftOreSubset_empty`, `SkewConvex.isLeftOreSubset_sUnion`,
    `SkewConvex.IsPolyFactor`, `SkewConvex.isPolyFactor_def`, `SkewConvex.isPolyFactor_refl`,
    `SkewConvex.HasDefinedFactors`, `SkewConvex.hasDefinedFactors_def`,
    `SkewConvex.maxOreSet`, `SkewConvex.maxOreSet_def`, `SkewConvex.isLeftOreSubset_maxOreSet`,
    `SkewConvex.ne_zero_of_mem_maxOreSet`, `SkewConvex.hasDefinedFactors_of_mem_maxOreSet`,
    `SkewConvex.subset_maxOreSet_of_isLeftOreSubset`, `SkewConvex.existsUnique_maxOreSet`,
    `SkewConvex.isUnit_polyToOrbitRingHom_of_hasDefinedFactors`,
    `SkewConvex.isUnit_skewModEnd_of_hasDefinedFactors`, `SkewConvex.hasDefinedFactors_one`,
    `SkewConvex.HasDefinedFactors.mul`, `SkewConvex.one_mem_maxOreSet`,
    `SkewConvex.mul_mem_maxOreSet`, `SkewConvex.maxOreSubmonoid`, `SkewConvex.maxOreSubmonoid_def`,
    `SkewConvex.coe_maxOreSubmonoid`, `SkewConvex.mem_maxOreSubmonoid_iff`,
    `SkewConvex.isRegularSubmonoid_maxOreSubmonoid`, `SkewConvex.satisfiesLeftOre_maxOreSubmonoid`,
    `SkewConvex.instOreSetMaxOreSubmonoid`, `SkewConvex.skewRatDefOre`,
    `SkewConvex.mem_skewRatDefOre_iff`, `SkewConvex.coePolyRingHom_mem_skewRatDefOre`,
    `SkewConvex.polyToSkewRatDefOreRingHom`, `SkewConvex.polyToSkewRatDefOreRingHom_def`,
    `SkewConvex.coe_polyToSkewRatDefOreRingHom`,
    `SkewConvex.isLeftOreLocalization_polyToSkewRatDefOreRingHom`,
    `SkewConvex.oreLocalizationMaxOreEquiv`, `SkewConvex.oreLocalizationMaxOreEquiv_def`,
    `SkewConvex.coe_oreLocalizationMaxOreEquiv_oreDiv`,
    `SkewConvex.coe_oreLocalizationMaxOreEquiv_numeratorRingHom`,
    `SkewConvex.skewRatDefOre_le_skewRatDefSet`.
  - Ring homomorphism `ev_a : Def_o(a) →+* 𝒮(Δ^{σ, δ}(a))` (lines 432–437):
    `SkewConvex.skewRatDefOreEvalRingHom`,
    `SkewConvex.skewRatDefOreEvalRingHom_eq_skewRatOrbitEval`,
    `SkewConvex.skewRatDefOreEvalRingHom_apply`,
    `SkewConvex.skewRatDefOreEvalRingHom_apply_base`,
    `SkewConvex.skewRatDefOreEvalRingHom_comp_poly`.
  - Product formula corollary (lines 439–445):
    `SkewConvex.skewRatEval_mul_of_mem_skewRatDefOre`,
    `SkewConvex.skewRatEval_mul_of_mem_skewRatDefOre_of_eq_zero`,
    `SkewConvex.skewRatEval_mul_of_mem_skewRatDefOre_of_ne_zero`.
  - Degree-`1` membership in `S(a)` (lines 447–454):
    `SkewConvex.X_sub_C_mem_maxOreSet_iff`, `SkewConvex.invLinear_mem_skewRatDefOre_iff`.
  - Algebraic conjugacy class characterization of `S(a)` and `Def_o(a) = Def(a)` (lines 456–461):
    `SkewConvex.mem_maxOreSet_iff_of_isAlgebraicConjClass`,
    `SkewConvex.skewRatDefOre_eq_skewRatDefSet_of_isAlgebraicConjClass`.
  - Quaternionic `Def(q₀)` ring example (lines 463–465):
    `SkewConvex.mem_maxOreSet_quat_iff`, `SkewConvex.skewRatDefOre_quat_eq_skewRatDefSet`,
    `SkewConvex.mem_skewRatDefOre_quat_iff`, `SkewConvex.mem_skewRatDefSet_quat_iff`,
    `SkewConvex.quat_product_formula_nontrivial_witness`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_12402

namespace SkewConvex

open TauCeti TauCeti.OreExtension
open scoped nonZeroDivisors OreExtension

/-! ### 1. The set `Def(a)` and the orbit evaluation map `ev_a` -/

section DefSetAndOrbitEval

variable {k K : Type*} [CommSemiring k] [DivisionRing K] [Algebra k K]

/-- The set `Def(a)` of all skew rational functions in `SkewRatFunc σ δ` that are defined at
`a : K`. -/
def skewRatDefSet (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) : Set (SkewRatFunc σ δ) :=
  {f | IsDefinedAt f a}

/-- Defining formula for `skewRatDefSet`. -/
theorem skewRatDefSet_def (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) :
    skewRatDefSet σ δ a = {f | IsDefinedAt f a} :=
  rfl

section FixedTwist

variable {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

@[simp, grind =]
theorem mem_skewRatDefSet_iff {a : K} {f : SkewRatFunc σ δ} :
    f ∈ skewRatDefSet σ δ a ↔ IsDefinedAt f a :=
  Iff.rfl

/-- Evaluation map `ev_a : Def(a) → 𝒮(Δ^{σ, δ}(a))` sending each skew rational function
`f ∈ skewRatDefSet σ δ a` to its restricted evaluation `x ↦ skewRatEval f.1 x.1.toVal` on the
`(σ, δ)`-conjugacy orbit `ConjOrbit σ δ a`. -/
def skewRatOrbitEval (a : K) (f : skewRatDefSet σ δ a) :
    SkewConvexRing K (ConjOrbit σ δ a) :=
  ⟨fun x ↦ skewRatEval f.1 x.1.toVal, isSkewConvex_skewRatEval_orbit f.2⟩

/-- Defining formula for `skewRatOrbitEval`. -/
theorem skewRatOrbitEval_def (a : K) (f : skewRatDefSet σ δ a) :
    skewRatOrbitEval a f =
      ⟨fun x ↦ skewRatEval f.1 x.1.toVal, isSkewConvex_skewRatEval_orbit f.2⟩ :=
  rfl

@[simp, grind =]
theorem skewRatOrbitEval_apply (a : K) (f : skewRatDefSet σ δ a) (x : ConjOrbit σ δ a) :
    skewRatOrbitEval a f x = skewRatEval f.1 x.1.toVal :=
  rfl

/-- Evaluating `skewRatOrbitEval a f` at the basepoint `conjOrbitBase σ δ a` recovers
`skewRatEval f.1 a`. -/
@[grind =]
theorem skewRatOrbitEval_apply_base (a : K) (f : skewRatDefSet σ δ a) :
    skewRatOrbitEval a f (conjOrbitBase σ δ a) = skewRatEval f.1 a :=
  rfl

end FixedTwist

end DefSetAndOrbitEval

/-! ### 2. Left Ore subsets, `HasDefinedFactors`, maximal Ore set `S(a)`, and submonoid closure -/

section MaxOreSet

variable {k K : Type*} [CommSemiring k] [DivisionRing K] [Algebra k K]

section TwistImplicit

variable {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

/-- A subset `S` of `OreExtension σ δ` is a *left Ore subset* if `0 ∉ S` and for every `P ∈ S` and
`R : OreExtension σ δ` there exist `P' ∈ S` and `R' : OreExtension σ δ` such that
`P' * R = R' * P`. -/
def IsLeftOreSubset (S : Set (OreExtension σ δ)) : Prop :=
  (0 : OreExtension σ δ) ∉ S ∧
    ∀ P ∈ S, ∀ R : OreExtension σ δ, ∃ P' ∈ S, ∃ R' : OreExtension σ δ, P' * R = R' * P

/-- Defining characterization of `IsLeftOreSubset`. -/
theorem isLeftOreSubset_def (S : Set (OreExtension σ δ)) :
    IsLeftOreSubset S ↔
      (0 : OreExtension σ δ) ∉ S ∧
        ∀ P ∈ S, ∀ R : OreExtension σ δ, ∃ P' ∈ S, ∃ R' : OreExtension σ δ, P' * R = R' * P :=
  Iff.rfl

/-- The empty subset of `OreExtension σ δ` is a left Ore subset. -/
@[simp]
theorem isLeftOreSubset_empty : IsLeftOreSubset (∅ : Set (OreExtension σ δ)) :=
  ⟨Set.notMem_empty 0, fun _ hP ↦ False.elim (Set.notMem_empty _ hP)⟩

/-- Arbitrary unions of left Ore subsets of `OreExtension σ δ` are left Ore subsets. -/
theorem isLeftOreSubset_sUnion {ℱ : Set (Set (OreExtension σ δ))}
    (hℱ : ∀ S ∈ ℱ, IsLeftOreSubset S) :
    IsLeftOreSubset (⋃₀ ℱ) := by
  refine ⟨fun ⟨S, hS, h0⟩ ↦ (hℱ S hS).1 h0, fun P ⟨S, hS, hPS⟩ R ↦ ?_⟩
  obtain ⟨P', hP'S, R', heq⟩ := (hℱ S hS).2 P hPS R
  exact ⟨P', ⟨S, hS, hP'S⟩, R', heq⟩

/-- `Q` is a two-sided polynomial *factor* of `P` in `OreExtension σ δ` if `P = Q₁ * Q * Q₂` for
some `Q₁, Q₂ : OreExtension σ δ`. -/
def IsPolyFactor (Q P : OreExtension σ δ) : Prop :=
  ∃ Q₁ Q₂ : OreExtension σ δ, P = Q₁ * Q * Q₂

/-- Defining characterization of `IsPolyFactor`. -/
theorem isPolyFactor_def (Q P : OreExtension σ δ) :
    IsPolyFactor Q P ↔ ∃ Q₁ Q₂ : OreExtension σ δ, P = Q₁ * Q * Q₂ :=
  Iff.rfl

/-- Every Ore polynomial is a two-sided polynomial factor of itself. -/
@[simp]
theorem isPolyFactor_refl (P : OreExtension σ δ) : IsPolyFactor P P :=
  ⟨1, 1, by simp⟩

private lemma IsPolyFactor.trans {A B D : OreExtension σ δ}
    (hAB : IsPolyFactor A B) (hBD : IsPolyFactor B D) :
    IsPolyFactor A D := by
  obtain ⟨P₁, P₂, rfl⟩ := hAB
  obtain ⟨Q₁, Q₂, rfl⟩ := hBD
  exact ⟨Q₁ * P₁, P₂ * Q₂, by simp only [mul_assoc]⟩

private lemma isPolyFactor_mul_left (A B : OreExtension σ δ) :
    IsPolyFactor B (A * B) :=
  ⟨A, 1, by simp⟩

private lemma isPolyFactor_mul_right (A B : OreExtension σ δ) :
    IsPolyFactor A (A * B) :=
  ⟨1, B, by simp⟩

/-- An Ore polynomial `P` has *defined factors* at `a : K` if `(coePolyRingHom Q)⁻¹` belongs to
`skewRatDefSet σ δ a` for every monic irreducible two-sided factor `Q` of `P`. -/
def HasDefinedFactors (a : K) (P : OreExtension σ δ) : Prop :=
  ∀ Q : OreExtension σ δ, Q.Monic → OreExtension.IsIrreducible Q → IsPolyFactor Q P →
    (coePolyRingHom Q)⁻¹ ∈ skewRatDefSet σ δ a

/-- Defining characterization of `HasDefinedFactors`. -/
theorem hasDefinedFactors_def (a : K) (P : OreExtension σ δ) :
    HasDefinedFactors a P ↔
      ∀ Q : OreExtension σ δ, Q.Monic → OreExtension.IsIrreducible Q → IsPolyFactor Q P →
        (coePolyRingHom Q)⁻¹ ∈ skewRatDefSet σ δ a :=
  Iff.rfl

end TwistImplicit

/-- The maximal left Ore subset `S(a)` of `OreExtension σ δ` whose elements have all monic
irreducible factor inverses in `skewRatDefSet σ δ a`. -/
def maxOreSet (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) : Set (OreExtension σ δ) :=
  ⋃₀ {S : Set (OreExtension σ δ) | IsLeftOreSubset S ∧ ∀ P ∈ S, HasDefinedFactors a P}

/-- Defining formula for `maxOreSet`. -/
theorem maxOreSet_def (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) :
    maxOreSet σ δ a =
      ⋃₀ {S : Set (OreExtension σ δ) | IsLeftOreSubset S ∧ ∀ P ∈ S, HasDefinedFactors a P} :=
  rfl

/-- `maxOreSet σ δ a` is a left Ore subset of `OreExtension σ δ`. -/
theorem isLeftOreSubset_maxOreSet (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) :
    IsLeftOreSubset (maxOreSet σ δ a) :=
  isLeftOreSubset_sUnion fun _ hS ↦ hS.1

section MaxOreProperties

variable {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

/-- Every element of `maxOreSet σ δ a` is nonzero. -/
theorem ne_zero_of_mem_maxOreSet {a : K} {P : OreExtension σ δ} (hP : P ∈ maxOreSet σ δ a) :
    P ≠ 0 :=
  fun h0 ↦ (isLeftOreSubset_maxOreSet σ δ a).1 (h0 ▸ hP)

/-- Every element of `maxOreSet σ δ a` satisfies `HasDefinedFactors a`. -/
theorem hasDefinedFactors_of_mem_maxOreSet {a : K} {P : OreExtension σ δ}
    (hP : P ∈ maxOreSet σ δ a) :
    HasDefinedFactors a P := by
  obtain ⟨S, ⟨-, hdef⟩, hPS⟩ := hP
  exact hdef P hPS

/-- Any left Ore subset `S` whose elements satisfy `HasDefinedFactors a` is contained in
`maxOreSet σ δ a`. -/
theorem subset_maxOreSet_of_isLeftOreSubset {a : K} {S : Set (OreExtension σ δ)}
    (hS : IsLeftOreSubset S) (hdef : ∀ P ∈ S, HasDefinedFactors a P) :
    S ⊆ maxOreSet σ δ a :=
  Set.subset_sUnion_of_mem ⟨hS, hdef⟩

end MaxOreProperties

/-- Existence and uniqueness of the inclusion-maximal left Ore subset `S(a)` of `OreExtension σ δ`
all of whose elements satisfy `HasDefinedFactors a`. -/
theorem existsUnique_maxOreSet (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) :
    ∃! S : Set (OreExtension σ δ),
      (IsLeftOreSubset S ∧ ∀ P ∈ S, HasDefinedFactors a P) ∧
        ∀ S' : Set (OreExtension σ δ),
          IsLeftOreSubset S' → (∀ P ∈ S', HasDefinedFactors a P) → S' ⊆ S := by
  refine ⟨maxOreSet σ δ a,
    ⟨⟨isLeftOreSubset_maxOreSet σ δ a, fun _ hP ↦ hasDefinedFactors_of_mem_maxOreSet hP⟩,
      fun _ hS' hdef' ↦ subset_maxOreSet_of_isLeftOreSubset hS' hdef'⟩,
    fun S ⟨⟨hS_ore, hS_def⟩, hS_max⟩ ↦ Set.Subset.antisymm
      (subset_maxOreSet_of_isLeftOreSubset hS_ore hS_def)
      (hS_max (maxOreSet σ δ a) (isLeftOreSubset_maxOreSet σ δ a)
        fun _ hP ↦ hasDefinedFactors_of_mem_maxOreSet hP)⟩

section MultiplicativeClosure

variable {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

private lemma isUnit_C_of_ne_zero {c : K} (hc : c ≠ 0) :
    IsUnit (C (σ := σ) (δ := δ) c) :=
  ⟨⟨C c, C c⁻¹, by rw [← C_mul, mul_inv_cancel₀ hc, C_one],
      by rw [← C_mul, inv_mul_cancel₀ hc, C_one]⟩,
    rfl⟩

private lemma monic_C_inv_leadingCoeff_mul {P : OreExtension σ δ} (hP : P ≠ 0) :
    (C P.leadingCoeff⁻¹ * P).Monic := by
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr hP
  rw [monic_iff, leadingCoeff_mul σ.toRingHom.injective, leadingCoeff_C, natDegree_C,
    Function.iterate_zero_apply, inv_mul_cancel₀ hlc]

private lemma eq_C_leadingCoeff_mul_monic {P : OreExtension σ δ} (hP : P ≠ 0) :
    P = C P.leadingCoeff * (C P.leadingCoeff⁻¹ * P) := by
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr hP
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, C_one, one_mul]

/-- Every monic polynomial in `OreExtension σ δ` factors as a product of monic irreducible
polynomials. -/
private lemma exists_list_monic_isIrreducible {P : OreExtension σ δ} (hP : P.Monic) :
    ∃ L : List (OreExtension σ δ),
      (∀ Q ∈ L, Q.Monic ∧ OreExtension.IsIrreducible Q) ∧ L.prod = P := by
  suffices ∀ (n : ℕ) (P : OreExtension σ δ), P.Monic → P.natDegree = n →
      ∃ L : List (OreExtension σ δ),
        (∀ Q ∈ L, Q.Monic ∧ OreExtension.IsIrreducible Q) ∧ L.prod = P from
    this P.natDegree P hP rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hPm hPn
    by_cases hn0 : n = 0
    · subst hn0
      have hPC := eq_C_coeff_zero_of_natDegree_eq_zero hPn
      have hc1 : coeff P 0 = 1 := by
        rw [← hPn, ← leadingCoeff_def, monic_iff.mp hPm]
      refine ⟨[], fun _ hQ ↦ False.elim (List.not_mem_nil hQ), ?_⟩
      rw [List.prod_nil, hPC, hc1, C_one]
    · by_cases hirr : OreExtension.IsIrreducible P
      · exact ⟨[P], fun Q hQ ↦ List.mem_singleton.mp hQ ▸ ⟨hPm, hirr⟩, List.prod_singleton⟩
      · rw [isIrreducible_def, hPn] at hirr
        push Not at hirr
        obtain ⟨A, B, hAB, hA0, hB0⟩ := hirr (by omega)
        have hA_ne : A ≠ 0 := left_ne_zero_of_mul (hAB ▸ hPm.ne_zero)
        have hB_ne : B ≠ 0 := right_ne_zero_of_mul (hAB ▸ hPm.ne_zero)
        have hdeg_AB := natDegree_mul σ.toRingHom.injective hA_ne hB_ne
        rw [← hAB, hPn] at hdeg_AB
        have hblc : B.leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr hB_ne
        let A' : OreExtension σ δ := A * C B.leadingCoeff
        let B' : OreExtension σ δ := C B.leadingCoeff⁻¹ * B
        have hB'_monic : B'.Monic := monic_C_inv_leadingCoeff_mul hB_ne
        have hA'B' : P = A' * B' := by
          dsimp only [A', B']
          rw [mul_assoc, ← mul_assoc (C B.leadingCoeff), ← C_mul, mul_inv_cancel₀ hblc, C_one,
            one_mul, hAB]
        have hA'_monic : A'.Monic := by
          rw [monic_iff, ← hB'_monic.leadingCoeff_mul A', ← hA'B', monic_iff.mp hPm]
        have hCb_ne : C (σ := σ) (δ := δ) B.leadingCoeff ≠ 0 :=
          (isUnit_C_of_ne_zero hblc).ne_zero
        have hCbinv_ne : C (σ := σ) (δ := δ) B.leadingCoeff⁻¹ ≠ 0 :=
          (isUnit_C_of_ne_zero (inv_ne_zero hblc)).ne_zero
        have hA'_deg : A'.natDegree = A.natDegree := by
          dsimp only [A']
          rw [natDegree_mul σ.toRingHom.injective hA_ne hCb_ne, natDegree_C, add_zero]
        have hB'_deg : B'.natDegree = B.natDegree := by
          dsimp only [B']
          rw [natDegree_mul σ.toRingHom.injective hCbinv_ne hB_ne, natDegree_C, zero_add]
        obtain ⟨L₁, hL₁, hp₁⟩ := ih A'.natDegree (by omega) A' hA'_monic rfl
        obtain ⟨L₂, hL₂, hp₂⟩ := ih B'.natDegree (by omega) B' hB'_monic rfl
        exact ⟨L₁ ++ L₂, fun Q hQ ↦ (List.mem_append.mp hQ).elim (hL₁ Q) (hL₂ Q),
          by rw [List.prod_append, hp₁, hp₂, ← hA'B']⟩

private lemma isPolyFactor_of_mem_list {L : List (OreExtension σ δ)} {Q : OreExtension σ δ}
    (hQ : Q ∈ L) :
    IsPolyFactor Q L.prod := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil hQ)
  | cons hd tl ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hQ with hQhd | htl
    · rw [hQhd]
      exact isPolyFactor_mul_right hd tl.prod
    · exact (ih htl).trans (isPolyFactor_mul_left hd tl.prod)

private lemma isUnit_list_prod_map {E : Type*} [Monoid E] {L : List (OreExtension σ δ)}
    (f : OreExtension σ δ →* E) (hL : ∀ Q ∈ L, IsUnit (f Q)) :
    IsUnit (f L.prod) := by
  induction L with
  | nil =>
    rw [List.prod_nil, map_one]
    exact isUnit_one
  | cons hd tl ih =>
    rw [List.prod_cons, map_mul]
    exact (hL hd (List.mem_cons_self ..)).mul
      (ih fun Q hQ ↦ hL Q (List.mem_cons_of_mem _ hQ))

/-- Every nonzero Ore polynomial `P` satisfying `HasDefinedFactors a P` maps to a unit in
`SkewConvexRing K (ConjOrbit σ δ a)` under `polyToOrbitRingHom a`. -/
theorem isUnit_polyToOrbitRingHom_of_hasDefinedFactors {a : K} {P : OreExtension σ δ}
    (hP : P ≠ 0) (hdef : HasDefinedFactors a P) :
    IsUnit (polyToOrbitRingHom a P) := by
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr hP
  let P' : OreExtension σ δ := C P.leadingCoeff⁻¹ * P
  have hP'_monic : P'.Monic := monic_C_inv_leadingCoeff_mul hP
  have hPP' : P = C P.leadingCoeff * P' := eq_C_leadingCoeff_mul_monic hP
  obtain ⟨L, hL, hL_prod⟩ := exists_list_monic_isIrreducible hP'_monic
  have hunit_P' : IsUnit (polyToOrbitRingHom a P') := by
    rw [← hL_prod]
    refine isUnit_list_prod_map (polyToOrbitRingHom a).toMonoidHom fun Q hQ ↦ ?_
    obtain ⟨hQm, hQirr⟩ := hL Q hQ
    have hfac : IsPolyFactor Q P :=
      (isPolyFactor_of_mem_list hQ).trans (hL_prod ▸ hPP' ▸ isPolyFactor_mul_left _ P')
    have hmem : IsDefinedAt (coePolyRingHom Q)⁻¹ a :=
      mem_skewRatDefSet_iff.mp (hdef Q hQm hQirr hfac)
    rw [isUnit_skewConvexRing_iff]
    exact ((isMinimalRep_inv_of_monic hQm).isDefinedAt_iff a).mp hmem
  rw [hPP', map_mul]
  exact ((isUnit_C_of_ne_zero hlc).map (polyToOrbitRingHom a)).mul hunit_P'

/-- Every nonzero Ore polynomial `P` satisfying `HasDefinedFactors a P` maps to a unit under
Leroy's representation `skewModEnd a`. -/
theorem isUnit_skewModEnd_of_hasDefinedFactors {a : K} {P : OreExtension σ δ}
    (hP : P ≠ 0) (hdef : HasDefinedFactors a P) :
    IsUnit (skewModEnd a P) := by
  rw [← skewConvexRingOrbitEquivSkewModEnd_polyToOrbitRingHom a P]
  exact (isUnit_polyToOrbitRingHom_of_hasDefinedFactors hP hdef).map
    (skewConvexRingOrbitEquivSkewModEnd a)

/-- The multiplicative identity `1` satisfies `HasDefinedFactors a` at every `a : K`. -/
theorem hasDefinedFactors_one (a : K) :
    HasDefinedFactors (σ := σ) (δ := δ) a 1 := by
  intro Q _ hQirr ⟨Q₁, Q₂, h1⟩
  exfalso
  have hQ₁Q_ne : Q₁ * Q ≠ 0 := left_ne_zero_of_mul (h1 ▸ one_ne_zero)
  have hQ₁_ne : Q₁ ≠ 0 := left_ne_zero_of_mul hQ₁Q_ne
  have hQ₂_ne : Q₂ ≠ 0 := right_ne_zero_of_mul (h1 ▸ one_ne_zero)
  have hdeg1 := natDegree_mul σ.toRingHom.injective hQ₁Q_ne hQ₂_ne
  have hdeg2 := natDegree_mul σ.toRingHom.injective hQ₁_ne hQirr.ne_zero
  rw [← h1, natDegree_one, hdeg2] at hdeg1
  have h1le := hQirr.one_le_natDegree
  omega

/-- Auxiliary irreducible factorization of `Q₁ * Q * Q₂` tracking a factor similar to `Q`. -/
private lemma exists_list_isIrreducible_of_polyFactor {Q₁ Q Q₂ : OreExtension σ δ}
    (hQ₁ : Q₁ ≠ 0) (hQ : OreExtension.IsIrreducible Q) (hQ₂ : Q₂ ≠ 0) :
    ∃ M : List (OreExtension σ δ),
      (∀ p ∈ M, OreExtension.IsIrreducible p) ∧
        M.prod = Q₁ * Q * Q₂ ∧
        ∃ q' ∈ M, IsSimilar q' Q := by
  have step1 : ∃ M₁ : List (OreExtension σ δ),
      M₁ ≠ [] ∧ (∀ p ∈ M₁, OreExtension.IsIrreducible p) ∧
        M₁.prod = Q₁ * Q ∧ ∃ q' ∈ M₁, IsSimilar q' Q := by
    by_cases hdeg1 : Q₁.natDegree = 0
    · have hu₁ : IsUnit Q₁ := isUnit_iff_ne_zero_and_natDegree_eq_zero.mpr ⟨hQ₁, hdeg1⟩
      have hsim : IsSimilar (Q₁ * Q) Q := isSimilar_mul_unit_left hu₁ Q
      exact ⟨[Q₁ * Q], List.cons_ne_nil _ _,
        fun p hp ↦ List.mem_singleton.mp hp ▸ hQ.of_isSimilar hsim.symm,
        List.prod_singleton, Q₁ * Q, List.mem_singleton_self _, hsim⟩
    · obtain ⟨L₁, hL₁, hp₁⟩ := exists_prod_isIrreducible (f := Q₁) (by omega)
      exact ⟨L₁ ++ [Q], List.append_ne_nil_of_right_ne_nil L₁ (List.cons_ne_nil _ _),
        fun p hp ↦ (List.mem_append.mp hp).elim (hL₁ p)
          (fun h ↦ List.mem_singleton.mp h ▸ hQ),
        by rw [List.prod_append, hp₁, List.prod_singleton],
        Q, List.mem_append_right _ (List.mem_singleton_self _), IsSimilar.refl Q⟩
  obtain ⟨M₁, hM₁_ne, hM₁_irr, hM₁_prod, q', hq'_mem, hq'_sim⟩ := step1
  by_cases hdeg2 : Q₂.natDegree = 0
  · have hu₂ : IsUnit Q₂ := isUnit_iff_ne_zero_and_natDegree_eq_zero.mpr ⟨hQ₂, hdeg2⟩
    rcases List.eq_nil_or_concat M₁ with rfl | ⟨init, last, rfl⟩
    · exact False.elim (hM₁_ne rfl)
    · rw [List.concat_eq_append] at hM₁_irr hM₁_prod hq'_mem
      have hlast_irr : OreExtension.IsIrreducible last :=
        hM₁_irr last (List.mem_append_right _ (List.mem_singleton_self _))
      have hsim_last : IsSimilar (last * Q₂) last := isSimilar_mul_unit_right last hu₂
      refine ⟨init ++ [last * Q₂],
        fun p hp ↦ (List.mem_append.mp hp).elim
          (fun hi ↦ hM₁_irr p (List.mem_append_left _ hi))
          (fun hl ↦ List.mem_singleton.mp hl ▸ hlast_irr.of_isSimilar hsim_last.symm),
        by
          calc
            (init ++ [last * Q₂]).prod = init.prod * (last * Q₂) := by
              rw [List.prod_append, List.prod_singleton]
            _ = (init.prod * last) * Q₂ := (mul_assoc _ _ _).symm
            _ = (init ++ [last]).prod * Q₂ := by
              rw [List.prod_append, List.prod_singleton]
            _ = Q₁ * Q * Q₂ := by rw [hM₁_prod],
        ?_⟩
      rcases List.mem_append.mp hq'_mem with hinit | hlast
      · exact ⟨q', List.mem_append_left _ hinit, hq'_sim⟩
      · rw [List.mem_singleton.mp hlast] at hq'_sim
        exact ⟨last * Q₂, List.mem_append_right _ (List.mem_singleton_self _),
          hsim_last.trans hq'_sim⟩
  · obtain ⟨L₂, hL₂, hp₂⟩ := exists_prod_isIrreducible (f := Q₂) (by omega)
    exact ⟨M₁ ++ L₂,
      fun p hp ↦ (List.mem_append.mp hp).elim (hM₁_irr p) (hL₂ p),
      by rw [List.prod_append, hM₁_prod, hp₂],
      q', List.mem_append_left _ hq'_mem, hq'_sim⟩

private lemma isUnit_skewModEnd_of_isIrreducible_polyFactor {a : K} {R P : OreExtension σ δ}
    (hR : OreExtension.IsIrreducible R) (hfac : IsPolyFactor R P) (hdef : HasDefinedFactors a P) :
    IsUnit (skewModEnd a R) := by
  have hlc : R.leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr hR.ne_zero
  let R' : OreExtension σ δ := C R.leadingCoeff⁻¹ * R
  have hR'_monic : R'.Monic := monic_C_inv_leadingCoeff_mul hR.ne_zero
  have hsim : IsSimilar R' R :=
    isSimilar_mul_unit_left (isUnit_C_of_ne_zero (inv_ne_zero hlc)) R
  have hR'_irr : OreExtension.IsIrreducible R' := hR.of_isSimilar hsim.symm
  have hRR' : R = C R.leadingCoeff * R' := eq_C_leadingCoeff_mul_monic hR.ne_zero
  have hfac_R : IsPolyFactor R' R := ⟨C R.leadingCoeff, 1, by rw [mul_one, ← hRR']⟩
  have hfac' : IsPolyFactor R' P := hfac_R.trans hfac
  have hmem : IsDefinedAt (coePolyRingHom R')⁻¹ a :=
    mem_skewRatDefSet_iff.mp (hdef R' hR'_monic hR'_irr hfac')
  have hunit' : IsUnit (skewModEnd a R') :=
    ((isMinimalRep_inv_of_monic hR'_monic).isDefinedAt_iff_isUnit_skewModEnd a).mp hmem
  exact (hsim.isUnit_skewModEnd_iff a).mp hunit'

/-- `HasDefinedFactors a` is closed under products of nonzero Ore polynomials, proved via Ore's
unique factorization theorem and similarity invariance of `skewModEnd` units. -/
theorem HasDefinedFactors.mul {a : K} {P₁ P₂ : OreExtension σ δ}
    (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0)
    (h₁ : HasDefinedFactors a P₁) (h₂ : HasDefinedFactors a P₂) :
    HasDefinedFactors a (P₁ * P₂) := by
  intro Q hQm hQirr ⟨Q₁, Q₂, hfac⟩
  have hprod_ne : P₁ * P₂ ≠ 0 := mul_ne_zero hP₁ hP₂
  have hQ₁Q_ne : Q₁ * Q ≠ 0 := left_ne_zero_of_mul (hfac ▸ hprod_ne)
  have hQ₁_ne : Q₁ ≠ 0 := left_ne_zero_of_mul hQ₁Q_ne
  have hQ₂_ne : Q₂ ≠ 0 := right_ne_zero_of_mul (hfac ▸ hprod_ne)
  by_cases hd₁ : P₁.natDegree = 0
  · rcases isUnit_iff_ne_zero_and_natDegree_eq_zero.mpr ⟨hP₁, hd₁⟩ with ⟨u₁, rfl⟩
    have hfac₂ : IsPolyFactor Q P₂ :=
      ⟨↑u₁⁻¹ * Q₁, Q₂, by
        calc
          P₂ = ↑u₁⁻¹ * (↑u₁ * P₂) := by rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = ↑u₁⁻¹ * (Q₁ * Q * Q₂) := by rw [hfac]
          _ = (↑u₁⁻¹ * Q₁) * Q * Q₂ := by simp only [mul_assoc]⟩
    exact h₂ Q hQm hQirr hfac₂
  · by_cases hd₂ : P₂.natDegree = 0
    · rcases isUnit_iff_ne_zero_and_natDegree_eq_zero.mpr ⟨hP₂, hd₂⟩ with ⟨u₂, rfl⟩
      have hfac₁ : IsPolyFactor Q P₁ :=
        ⟨Q₁, Q₂ * ↑u₂⁻¹, by
          calc
            P₁ = (P₁ * ↑u₂) * ↑u₂⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
            _ = (Q₁ * Q * Q₂) * ↑u₂⁻¹ := by rw [hfac]
            _ = Q₁ * Q * (Q₂ * ↑u₂⁻¹) := by simp only [mul_assoc]⟩
      exact h₁ Q hQm hQirr hfac₁
    · obtain ⟨N₁, hN₁_irr, hN₁_prod⟩ := exists_prod_isIrreducible (f := P₁) (by omega)
      obtain ⟨N₂, hN₂_irr, hN₂_prod⟩ := exists_prod_isIrreducible (f := P₂) (by omega)
      obtain ⟨M, hM_irr, hM_prod, q', hq'_mem, hq'_sim⟩ :=
        exists_list_isIrreducible_of_polyFactor hQ₁_ne hQirr hQ₂_ne
      have hMN_prod : M.prod = (N₁ ++ N₂).prod := by
        rw [hM_prod, List.prod_append, hN₁_prod, hN₂_prod, hfac]
      obtain ⟨_, e, he⟩ := ore_unique_factorization hM_irr
        (fun p hp ↦ (List.mem_append.mp hp).elim (hN₁_irr p) (hN₂_irr p)) hMN_prod
      obtain ⟨i, hi_lt, rfl⟩ := List.getElem_of_mem hq'_mem
      let j := e ⟨i, hi_lt⟩
      let R := (N₁ ++ N₂)[j]
      have hR_mem : R ∈ N₁ ++ N₂ := List.getElem_mem j.isLt
      have hsim_QR : IsSimilar Q R := hq'_sim.symm.trans (he ⟨i, hi_lt⟩)
      have hunit_R : IsUnit (skewModEnd a R) := by
        rcases List.mem_append.mp hR_mem with hR₁ | hR₂
        · exact isUnit_skewModEnd_of_isIrreducible_polyFactor (hN₁_irr R hR₁)
            (hN₁_prod ▸ isPolyFactor_of_mem_list hR₁) h₁
        · exact isUnit_skewModEnd_of_isIrreducible_polyFactor (hN₂_irr R hR₂)
            (hN₂_prod ▸ isPolyFactor_of_mem_list hR₂) h₂
      have hunit_Q : IsUnit (skewModEnd a Q) := (hsim_QR.isUnit_skewModEnd_iff a).mpr hunit_R
      exact mem_skewRatDefSet_iff.mpr
        (((isMinimalRep_inv_of_monic hQm).isDefinedAt_iff_isUnit_skewModEnd a).mpr hunit_Q)

/-- Submonoid-closure criterion for `IsLeftOreSubset`: if `G` consists of nonzero polynomials and
each generator in `G` admits left Ore common multiples with multipliers in `Submonoid.closure G`,
then `(Submonoid.closure G : Set (OreExtension σ δ))` is a left Ore subset. -/
private lemma isLeftOreSubset_closure {G : Set (OreExtension σ δ)}
    (h0 : ∀ P ∈ G, P ≠ 0)
    (hore : ∀ P ∈ G, ∀ R : OreExtension σ δ,
      ∃ P' ∈ Submonoid.closure G, ∃ R' : OreExtension σ δ, P' * R = R' * P) :
    IsLeftOreSubset (Submonoid.closure G : Set (OreExtension σ δ)) := by
  have hne : ∀ P ∈ Submonoid.closure G, P ≠ 0 := fun P hP ↦
    Submonoid.closure_induction (fun Q hQ ↦ h0 Q hQ) one_ne_zero
      (fun _ _ _ _ hA hB ↦ mul_ne_zero hA hB) hP
  refine ⟨fun h0_mem ↦ hne 0 h0_mem rfl, fun P hP ↦ ?_⟩
  refine Submonoid.closure_induction
    (fun Q hQ R ↦ hore Q hQ R)
    (fun R ↦ ⟨1, (Submonoid.closure G).one_mem, R, by rw [one_mul, mul_one]⟩)
    (fun A B _ _ ihA ihB R ↦ ?_) hP
  obtain ⟨B', hB', R₁, hB'R⟩ := ihB R
  obtain ⟨A', hA', R₂, hA'R₁⟩ := ihA R₁
  refine ⟨A' * B', (Submonoid.closure G).mul_mem hA' hB', R₂, ?_⟩
  rw [mul_assoc, hB'R, ← mul_assoc, hA'R₁, mul_assoc]

end MultiplicativeClosure

private lemma closure_maxOreSet_subset (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) :
    (Submonoid.closure (maxOreSet σ δ a) : Set (OreExtension σ δ)) ⊆ maxOreSet σ δ a := by
  let M := Submonoid.closure (maxOreSet σ δ a)
  have hM_ore : IsLeftOreSubset (M : Set (OreExtension σ δ)) :=
    isLeftOreSubset_closure (fun _ hP ↦ ne_zero_of_mem_maxOreSet hP) fun P hP R ↦ by
      obtain ⟨P', hP', R', heq⟩ := (isLeftOreSubset_maxOreSet σ δ a).2 P hP R
      exact ⟨P', Submonoid.subset_closure hP', R', heq⟩
  have hM_def : ∀ P ∈ M, P ≠ 0 ∧ HasDefinedFactors a P := fun P hP ↦
    Submonoid.closure_induction
      (fun _ hQ ↦ ⟨ne_zero_of_mem_maxOreSet hQ, hasDefinedFactors_of_mem_maxOreSet hQ⟩)
      ⟨one_ne_zero, hasDefinedFactors_one a⟩
      (fun _ _ _ _ hA hB ↦ ⟨mul_ne_zero hA.1 hB.1, hA.2.mul hA.1 hB.1 hB.2⟩) hP
  exact subset_maxOreSet_of_isLeftOreSubset hM_ore (fun P hP ↦ (hM_def P hP).2)

/-- The multiplicative identity `1` belongs to `maxOreSet σ δ a`. -/
theorem one_mem_maxOreSet (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) :
    (1 : OreExtension σ δ) ∈ maxOreSet σ δ a :=
  closure_maxOreSet_subset σ δ a (Submonoid.closure (maxOreSet σ δ a)).one_mem

/-- `maxOreSet σ δ a` is closed under multiplication. -/
theorem mul_mem_maxOreSet {σ : K →ₐ[k] K} {δ : SigmaDerivation σ} {a : K}
    {P₁ P₂ : OreExtension σ δ} (h₁ : P₁ ∈ maxOreSet σ δ a) (h₂ : P₂ ∈ maxOreSet σ δ a) :
    P₁ * P₂ ∈ maxOreSet σ δ a :=
  closure_maxOreSet_subset σ δ a
    ((Submonoid.closure (maxOreSet σ δ a)).mul_mem
      (Submonoid.subset_closure h₁) (Submonoid.subset_closure h₂))

/-- Multiplicative submonoid `S(a)` of `OreExtension σ δ` with underlying set `maxOreSet σ δ a`. -/
def maxOreSubmonoid (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) :
    Submonoid (OreExtension σ δ) where
  carrier := maxOreSet σ δ a
  one_mem' := one_mem_maxOreSet σ δ a
  mul_mem' := mul_mem_maxOreSet

/-- Defining formula for `maxOreSubmonoid`. -/
theorem maxOreSubmonoid_def (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) :
    maxOreSubmonoid σ δ a =
      { carrier := maxOreSet σ δ a
        one_mem' := one_mem_maxOreSet σ δ a
        mul_mem' := mul_mem_maxOreSet } :=
  rfl

@[simp]
theorem coe_maxOreSubmonoid (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) :
    (maxOreSubmonoid σ δ a : Set (OreExtension σ δ)) = maxOreSet σ δ a :=
  rfl

@[simp, grind =]
theorem mem_maxOreSubmonoid_iff {σ : K →ₐ[k] K} {δ : SigmaDerivation σ} {a : K}
    {P : OreExtension σ δ} :
    P ∈ maxOreSubmonoid σ δ a ↔ P ∈ maxOreSet σ δ a :=
  Iff.rfl

/-- `maxOreSubmonoid σ δ a` is a regular multiplicative submonoid of `OreExtension σ δ`. -/
theorem isRegularSubmonoid_maxOreSubmonoid (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) :
    OreLocalization.IsRegularSubmonoid (maxOreSubmonoid σ δ a) :=
  OreLocalization.isRegularSubmonoid_of_zero_notMem (isLeftOreSubset_maxOreSet σ δ a).1

/-- `maxOreSubmonoid σ δ a` satisfies the left Ore condition in `OreExtension σ δ`. -/
theorem satisfiesLeftOre_maxOreSubmonoid (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) :
    OreLocalization.SatisfiesLeftOre (maxOreSubmonoid σ δ a) :=
  fun R s ↦
    let ⟨P', hP', R', heq⟩ := (isLeftOreSubset_maxOreSet σ δ a).2 s.1 s.2 R
    ⟨R', ⟨P', hP'⟩, heq⟩

/-- Canonical `OreLocalization.OreSet` instance on `maxOreSubmonoid σ δ a`. -/
instance instOreSetMaxOreSubmonoid {σ : K →ₐ[k] K} {δ : SigmaDerivation σ} {a : K} :
    OreLocalization.OreSet (maxOreSubmonoid σ δ a) :=
  OreLocalization.oreSetOfRegularAndLeftOre
    (isRegularSubmonoid_maxOreSubmonoid σ δ a)
    (satisfiesLeftOre_maxOreSubmonoid σ δ a)

end MaxOreSet

/-! ### 3. The Ore localization subring `Def_o(a)` and inclusion `Def_o(a) ⊆ Def(a)` -/

section DefOreSubring

variable {k K : Type*} [CommSemiring k] [DivisionRing K] [Algebra k K]

private lemma coePolyRingHom_ne_zero_of_mem_maxOreSet {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}
    {a : K} {P : OreExtension σ δ} (hP : P ∈ maxOreSet σ δ a) :
    coePolyRingHom P ≠ 0 :=
  coePolyRingHom_eq_zero_iff.not.mpr (ne_zero_of_mem_maxOreSet hP)

private lemma ore_mul_repr {σ : K →ₐ[k] K} {δ : SigmaDerivation σ} {a : K}
    (P₁ Q₁ : OreExtension σ δ) {P₂ : OreExtension σ δ} (Q₂ : OreExtension σ δ)
    (hP₂ : P₂ ∈ maxOreSet σ δ a) :
    ∃ P₂' ∈ maxOreSet σ δ a, ∃ Q₁' : OreExtension σ δ,
      P₂' * Q₁ = Q₁' * P₂ ∧
      ((coePolyRingHom P₁)⁻¹ * coePolyRingHom Q₁) *
        ((coePolyRingHom P₂)⁻¹ * coePolyRingHom Q₂) =
          (coePolyRingHom (P₂' * P₁))⁻¹ * coePolyRingHom (Q₁' * Q₂) := by
  obtain ⟨P₂', hP₂', Q₁', heq⟩ := (isLeftOreSubset_maxOreSet σ δ a).2 P₂ hP₂ Q₁
  have hP₂_ne := coePolyRingHom_ne_zero_of_mem_maxOreSet hP₂
  have hP₂'_ne := coePolyRingHom_ne_zero_of_mem_maxOreSet hP₂'
  have hcomm : coePolyRingHom Q₁ * (coePolyRingHom P₂)⁻¹ =
      (coePolyRingHom P₂')⁻¹ * coePolyRingHom Q₁' := by
    have hmap : coePolyRingHom P₂' * coePolyRingHom Q₁ =
        coePolyRingHom Q₁' * coePolyRingHom P₂ := by
      rw [← map_mul, heq, map_mul]
    calc
      coePolyRingHom Q₁ * (coePolyRingHom P₂)⁻¹
        = (coePolyRingHom P₂')⁻¹ * (coePolyRingHom P₂' * coePolyRingHom Q₁) *
            (coePolyRingHom P₂)⁻¹ := by
            rw [inv_mul_cancel_left₀ hP₂'_ne]
      _ = (coePolyRingHom P₂')⁻¹ * coePolyRingHom Q₁' := by
            rw [hmap, mul_assoc, mul_inv_cancel_right₀ hP₂_ne]
  refine ⟨P₂', hP₂', Q₁', heq, ?_⟩
  rw [map_mul, mul_inv_rev, map_mul]
  calc
    (coePolyRingHom P₁)⁻¹ * coePolyRingHom Q₁ *
        ((coePolyRingHom P₂)⁻¹ * coePolyRingHom Q₂)
      = (coePolyRingHom P₁)⁻¹ * (coePolyRingHom Q₁ * (coePolyRingHom P₂)⁻¹) *
          coePolyRingHom Q₂ := by simp only [mul_assoc]
    _ = (coePolyRingHom P₁)⁻¹ * (coePolyRingHom P₂')⁻¹ *
          (coePolyRingHom Q₁' * coePolyRingHom Q₂) := by
          rw [hcomm]
          simp only [mul_assoc]

private lemma ore_add_repr {σ : K →ₐ[k] K} {δ : SigmaDerivation σ} {a : K}
    {P₁ Q₁ P₂ Q₂ : OreExtension σ δ} (hP₁ : P₁ ∈ maxOreSet σ δ a)
    (hP₂ : P₂ ∈ maxOreSet σ δ a) :
    ∃ P₂' ∈ maxOreSet σ δ a, ∃ R : OreExtension σ δ,
      P₂' * P₁ = R * P₂ ∧
      (coePolyRingHom P₁)⁻¹ * coePolyRingHom Q₁ +
        (coePolyRingHom P₂)⁻¹ * coePolyRingHom Q₂ =
          (coePolyRingHom (P₂' * P₁))⁻¹ * coePolyRingHom (P₂' * Q₁ + R * Q₂) := by
  obtain ⟨P₂', hP₂', R, heq⟩ := (isLeftOreSubset_maxOreSet σ δ a).2 P₂ hP₂ P₁
  have hP₂'_ne := coePolyRingHom_ne_zero_of_mem_maxOreSet hP₂'
  have hprod_mem : P₂' * P₁ ∈ maxOreSet σ δ a := mul_mem_maxOreSet hP₂' hP₁
  have hR_ne : coePolyRingHom R ≠ 0 :=
    coePolyRingHom_eq_zero_iff.not.mpr
      (left_ne_zero_of_mul (heq ▸ ne_zero_of_mem_maxOreSet hprod_mem))
  refine ⟨P₂', hP₂', R, heq, ?_⟩
  have h1 : (coePolyRingHom (P₂' * P₁))⁻¹ * coePolyRingHom (P₂' * Q₁) =
      (coePolyRingHom P₁)⁻¹ * coePolyRingHom Q₁ := by
    rw [map_mul, mul_inv_rev, map_mul, mul_assoc ((coePolyRingHom P₁)⁻¹),
      inv_mul_cancel_left₀ hP₂'_ne]
  have h2 : (coePolyRingHom (P₂' * P₁))⁻¹ * coePolyRingHom (R * Q₂) =
      (coePolyRingHom P₂)⁻¹ * coePolyRingHom Q₂ := by
    rw [heq, map_mul, mul_inv_rev, map_mul, mul_assoc ((coePolyRingHom P₂)⁻¹),
      inv_mul_cancel_left₀ hR_ne]
  rw [map_add, mul_add, h1, h2]

/-- The Ore localization subring `Def_o(a) = S(a)⁻¹ K[T; σ, δ]` inside `SkewRatFunc σ δ`,
consisting of all left quotients `(coePolyRingHom P)⁻¹ * coePolyRingHom Q` with
`P ∈ maxOreSet σ δ a`. -/
def skewRatDefOre (σ : K →ₐ[k] K) (δ : SigmaDerivation σ) (a : K) :
    Subring (SkewRatFunc σ δ) where
  carrier :=
    {f : SkewRatFunc σ δ |
      ∃ P ∈ maxOreSet σ δ a, ∃ Q : OreExtension σ δ,
        f = (coePolyRingHom P)⁻¹ * coePolyRingHom Q}
  one_mem' := ⟨1, one_mem_maxOreSet σ δ a, 1, by simp⟩
  zero_mem' := ⟨1, one_mem_maxOreSet σ δ a, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨P, hP, Q, rfl⟩
    exact ⟨P, hP, -Q, by rw [map_neg, mul_neg]⟩
  mul_mem' := by
    rintro _ _ ⟨P₁, hP₁, Q₁, rfl⟩ ⟨P₂, hP₂, Q₂, rfl⟩
    obtain ⟨P₂', hP₂', Q₁', -, hmul⟩ := ore_mul_repr P₁ Q₁ Q₂ hP₂
    exact ⟨P₂' * P₁, mul_mem_maxOreSet hP₂' hP₁, Q₁' * Q₂, hmul⟩
  add_mem' := by
    rintro _ _ ⟨P₁, hP₁, Q₁, rfl⟩ ⟨P₂, hP₂, Q₂, rfl⟩
    obtain ⟨P₂', hP₂', R, -, hadd⟩ := ore_add_repr hP₁ hP₂
    exact ⟨P₂' * P₁, mul_mem_maxOreSet hP₂' hP₁, P₂' * Q₁ + R * Q₂, hadd⟩

section FixedTwist

variable {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

/-- Left-quotient membership characterization of `skewRatDefOre σ δ a`. -/
@[grind =]
theorem mem_skewRatDefOre_iff {a : K} {f : SkewRatFunc σ δ} :
    f ∈ skewRatDefOre σ δ a ↔
      ∃ P ∈ maxOreSet σ δ a, ∃ Q : OreExtension σ δ,
        f = (coePolyRingHom P)⁻¹ * coePolyRingHom Q :=
  Iff.rfl

/-- Every embedded Ore polynomial `coePolyRingHom Q` belongs to `skewRatDefOre σ δ a`. -/
@[simp]
theorem coePolyRingHom_mem_skewRatDefOre (a : K) (Q : OreExtension σ δ) :
    coePolyRingHom Q ∈ skewRatDefOre σ δ a :=
  ⟨1, one_mem_maxOreSet σ δ a, Q, by simp⟩

/-- Canonical polynomial embedding `OreExtension σ δ →+* skewRatDefOre σ δ a`. -/
def polyToSkewRatDefOreRingHom (a : K) :
    OreExtension σ δ →+* skewRatDefOre σ δ a :=
  coePolyRingHom.codRestrict (skewRatDefOre σ δ a) (coePolyRingHom_mem_skewRatDefOre a)

/-- Defining formula for `polyToSkewRatDefOreRingHom`. -/
theorem polyToSkewRatDefOreRingHom_def (a : K) :
    polyToSkewRatDefOreRingHom (σ := σ) (δ := δ) a =
      coePolyRingHom.codRestrict (skewRatDefOre σ δ a) (coePolyRingHom_mem_skewRatDefOre a) :=
  rfl

@[simp, grind =]
theorem coe_polyToSkewRatDefOreRingHom (a : K) (Q : OreExtension σ δ) :
    (polyToSkewRatDefOreRingHom a Q : SkewRatFunc σ δ) = coePolyRingHom Q :=
  rfl

/-- `polyToSkewRatDefOreRingHom a` is a left Ore localization of `OreExtension σ δ` at
`maxOreSubmonoid σ δ a`. -/
theorem isLeftOreLocalization_polyToSkewRatDefOreRingHom (a : K) :
    OreLocalization.IsLeftOreLocalization (maxOreSubmonoid σ δ a)
      (polyToSkewRatDefOreRingHom a) := by
  refine ⟨fun P Q hPQ ↦ coePolyRingHom_injective (congrArg Subtype.val hPQ), fun s ↦ ?_,
    fun f ↦ ?_⟩
  · have hs_ne := coePolyRingHom_ne_zero_of_mem_maxOreSet s.2
    let inv_s : skewRatDefOre σ δ a :=
      ⟨(coePolyRingHom s.1)⁻¹, s.1, s.2, 1, by simp⟩
    exact ⟨⟨polyToSkewRatDefOreRingHom a s.1, inv_s,
      Subtype.ext (mul_inv_cancel₀ hs_ne), Subtype.ext (inv_mul_cancel₀ hs_ne)⟩, rfl⟩
  · obtain ⟨P, hP, Q, hf⟩ := f.2
    refine ⟨Q, ⟨P, hP⟩, Subtype.ext ?_⟩
    change coePolyRingHom P * f.1 = coePolyRingHom Q
    rw [hf, mul_inv_cancel_left₀ (coePolyRingHom_ne_zero_of_mem_maxOreSet hP)]

/-- Canonical ring isomorphism identifying the abstract Ore localization
`OreLocalization (maxOreSubmonoid σ δ a) (OreExtension σ δ)` (`S(a)⁻¹ K[T; σ, δ]`) with the
subring `skewRatDefOre σ δ a` (`Def_o(a)`). -/
def oreLocalizationMaxOreEquiv (a : K) :
    OreLocalization (maxOreSubmonoid σ δ a) (OreExtension σ δ) ≃+* skewRatDefOre σ δ a :=
  (isLeftOreLocalization_polyToSkewRatDefOreRingHom a).ringEquiv

/-- Defining formula for `oreLocalizationMaxOreEquiv`. -/
theorem oreLocalizationMaxOreEquiv_def (a : K) :
    oreLocalizationMaxOreEquiv (σ := σ) (δ := δ) a =
      (isLeftOreLocalization_polyToSkewRatDefOreRingHom a).ringEquiv :=
  rfl

@[simp, grind =]
theorem coe_oreLocalizationMaxOreEquiv_oreDiv (a : K) (Q : OreExtension σ δ)
    (s : maxOreSubmonoid σ δ a) :
    (oreLocalizationMaxOreEquiv a (Q /ₒ s) : SkewRatFunc σ δ) =
      (coePolyRingHom (s : OreExtension σ δ))⁻¹ * coePolyRingHom Q := by
  let hh := isLeftOreLocalization_polyToSkewRatDefOreRingHom (σ := σ) (δ := δ) a
  have hmul : ((hh.unitMonoidHom s : (skewRatDefOre σ δ a)ˣ) : SkewRatFunc σ δ) *
      ((↑(hh.unitMonoidHom s)⁻¹ : skewRatDefOre σ δ a) : SkewRatFunc σ δ) = 1 :=
    congrArg Subtype.val (Units.mul_inv (hh.unitMonoidHom s))
  have hcoe : ((hh.unitMonoidHom s : (skewRatDefOre σ δ a)ˣ) : SkewRatFunc σ δ) =
      coePolyRingHom (s : OreExtension σ δ) :=
    congrArg Subtype.val (hh.coe_unitMonoidHom s)
  rw [hcoe] at hmul
  have hs_ne := coePolyRingHom_ne_zero_of_mem_maxOreSet s.2
  have hinv : ((↑(hh.unitMonoidHom s)⁻¹ : skewRatDefOre σ δ a) : SkewRatFunc σ δ) =
      (coePolyRingHom (s : OreExtension σ δ))⁻¹ :=
    mul_left_cancel₀ hs_ne (hmul.trans (mul_inv_cancel₀ hs_ne).symm)
  rw [oreLocalizationMaxOreEquiv_def, hh.ringEquiv_oreDiv, Subring.coe_mul, hinv,
    coe_polyToSkewRatDefOreRingHom]

/-- `oreLocalizationMaxOreEquiv a` maps `numeratorRingHom Q` to `coePolyRingHom Q`. -/
@[grind =]
theorem coe_oreLocalizationMaxOreEquiv_numeratorRingHom (a : K) (Q : OreExtension σ δ) :
    (oreLocalizationMaxOreEquiv a (OreLocalization.numeratorRingHom Q) : SkewRatFunc σ δ) =
      coePolyRingHom Q := by
  rw [oreLocalizationMaxOreEquiv_def,
    (isLeftOreLocalization_polyToSkewRatDefOreRingHom a).ringEquiv_numeratorRingHom,
    coe_polyToSkewRatDefOreRingHom]

/-- Inclusion `Def_o(a) ⊆ Def(a)`: every skew rational function in `skewRatDefOre σ δ a` is
defined at `a`. -/
theorem skewRatDefOre_le_skewRatDefSet (a : K) :
    (skewRatDefOre σ δ a : Set (SkewRatFunc σ δ)) ⊆ skewRatDefSet σ δ a := by
  rintro f ⟨P, hP, Q, hf⟩
  obtain ⟨M, -, hPM, -⟩ :=
    (isMinimalRep_minDenom_minNum f).exists_mul_eq (ne_zero_of_mem_maxOreSet hP) hf
  have hdef_min : HasDefinedFactors a (minDenom f) := fun R hRm hRirr hRfac ↦
    hasDefinedFactors_of_mem_maxOreSet hP R hRm hRirr
      (hRfac.trans (hPM ▸ isPolyFactor_mul_left M (minDenom f)))
  exact mem_skewRatDefSet_iff.mpr ((isDefinedAt_iff_isUnit_polyToOrbitRingHom f a).mpr
    (isUnit_polyToOrbitRingHom_of_hasDefinedFactors (minDenom_ne_zero f) hdef_min))

end FixedTwist

end DefOreSubring

/-! ### 4. The ring homomorphism `ev_a : Def_o(a) →+* 𝒮(Δ^{σ, δ}(a))` and the product formula -/

section EvalRingHomAndProductFormula

variable {k K : Type*} [CommSemiring k] [DivisionRing K] [Algebra k K]
  {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

/-- Key clearing equation for `skewRatOrbitEval` on `skewRatDefOre σ δ a`: whenever
`f = (coePolyRingHom P)⁻¹ * coePolyRingHom Q` with `P ∈ maxOreSet σ δ a`, multiplying
`skewRatOrbitEval a ⟨f, _⟩` on the left by `polyToOrbitRingHom a P` yields
`polyToOrbitRingHom a Q`. -/
private lemma polyToOrbitRingHom_mul_skewRatOrbitEval {a : K} {f : SkewRatFunc σ δ}
    {P Q : OreExtension σ δ} (hP : P ∈ maxOreSet σ δ a)
    (hf : f = (coePolyRingHom P)⁻¹ * coePolyRingHom Q) :
    polyToOrbitRingHom a P *
      skewRatOrbitEval a ⟨f, skewRatDefOre_le_skewRatDefSet a ⟨P, hP, Q, hf⟩⟩ =
        polyToOrbitRingHom a Q := by
  have hdef : IsDefinedAt f a := skewRatDefOre_le_skewRatDefSet a ⟨P, hP, Q, hf⟩
  obtain ⟨M, -, hPM, hQM⟩ :=
    (isMinimalRep_minDenom_minNum f).exists_mul_eq (ne_zero_of_mem_maxOreSet hP) hf
  let Pa : SkewConvexRing K (ConjOrbit σ δ a) := polyToOrbitRingHom a (minDenom f)
  let Qa : SkewConvexRing K (ConjOrbit σ δ a) := polyToOrbitRingHom a (minNum f)
  have hinv_Pa : IsSkewInvertible (Pa : ConjOrbit σ δ a → K) := (isDefinedAt_def f a).mp hdef
  let Pinv : SkewConvexRing K (ConjOrbit σ δ a) := ⟨skewInv Pa, Pa.isSkewConvex.skewInv hinv_Pa⟩
  have hPa_Pinv : Pa * Pinv = 1 :=
    SkewConvexRing.ext (congrFun (leftSkewProd_self_skewInv hinv_Pa))
  have horb_eq : skewRatOrbitEval a ⟨f, hdef⟩ = Pinv * Qa :=
    SkewConvexRing.ext (skewRatEval_orbit_eq hdef)
  calc
    polyToOrbitRingHom a P * skewRatOrbitEval a ⟨f, hdef⟩
      = polyToOrbitRingHom a M * (Pa * Pinv) * Qa := by
          rw [hPM, map_mul, horb_eq]
          simp only [mul_assoc, Pa]
    _ = polyToOrbitRingHom a Q := by
          rw [hPa_Pinv, mul_one, hQM, map_mul]

/-- The evaluation map `ev_a : Def_o(a) →+* 𝒮(Δ^{σ, δ}(a))` on the Ore localization subring
`skewRatDefOre σ δ a` is a unital ring homomorphism. -/
def skewRatDefOreEvalRingHom (a : K) :
    skewRatDefOre σ δ a →+* SkewConvexRing K (ConjOrbit σ δ a) where
  toFun f := skewRatOrbitEval a ⟨f.1, skewRatDefOre_le_skewRatDefSet a f.2⟩
  map_one' := SkewConvexRing.ext fun x ↦ by
    rw [skewRatOrbitEval_apply, Subring.coe_one, ← map_one coePolyRingHom,
      skewRatEval_coePolyRingHom, skewEval_one, SkewConvexRing.one_apply]
  map_zero' := SkewConvexRing.ext fun x ↦ by
    rw [skewRatOrbitEval_apply, Subring.coe_zero, ← map_zero coePolyRingHom,
      skewRatEval_coePolyRingHom, map_zero (skewEval x.1.toVal), SkewConvexRing.zero_apply]
  map_mul' := by
    rintro ⟨f₁, P₁, hP₁, Q₁, hf₁⟩ ⟨f₂, P₂, hP₂, Q₂, hf₂⟩
    obtain ⟨P₂', hP₂', Q₁', heq, hmul⟩ := ore_mul_repr P₁ Q₁ Q₂ hP₂
    have hprod_mem : P₂' * P₁ ∈ maxOreSet σ δ a := mul_mem_maxOreSet hP₂' hP₁
    have hf₁₂ : f₁ * f₂ = (coePolyRingHom (P₂' * P₁))⁻¹ * coePolyRingHom (Q₁' * Q₂) := by
      rw [hf₁, hf₂, hmul]
    have hunit : IsUnit (polyToOrbitRingHom a (P₂' * P₁)) :=
      isUnit_polyToOrbitRingHom_of_hasDefinedFactors
        (ne_zero_of_mem_maxOreSet hprod_mem) (hasDefinedFactors_of_mem_maxOreSet hprod_mem)
    refine hunit.mul_left_cancel ?_
    calc
      polyToOrbitRingHom a (P₂' * P₁) *
          skewRatOrbitEval a ⟨f₁ * f₂, skewRatDefOre_le_skewRatDefSet a ⟨_, hprod_mem, _, hf₁₂⟩⟩
        = polyToOrbitRingHom a (Q₁' * Q₂) :=
          polyToOrbitRingHom_mul_skewRatOrbitEval hprod_mem hf₁₂
      _ = polyToOrbitRingHom a Q₁' *
            (polyToOrbitRingHom a P₂ *
              skewRatOrbitEval a ⟨f₂, skewRatDefOre_le_skewRatDefSet a ⟨P₂, hP₂, Q₂, hf₂⟩⟩) := by
          rw [map_mul, polyToOrbitRingHom_mul_skewRatOrbitEval hP₂ hf₂]
      _ = polyToOrbitRingHom a (P₂' * Q₁) *
            skewRatOrbitEval a ⟨f₂, skewRatDefOre_le_skewRatDefSet a ⟨P₂, hP₂, Q₂, hf₂⟩⟩ := by
          rw [← mul_assoc, ← map_mul, ← heq]
      _ = polyToOrbitRingHom a (P₂' * P₁) *
            (skewRatOrbitEval a ⟨f₁, skewRatDefOre_le_skewRatDefSet a ⟨P₁, hP₁, Q₁, hf₁⟩⟩ *
              skewRatOrbitEval a ⟨f₂, skewRatDefOre_le_skewRatDefSet a ⟨P₂, hP₂, Q₂, hf₂⟩⟩) := by
          rw [map_mul, ← polyToOrbitRingHom_mul_skewRatOrbitEval hP₁ hf₁, map_mul]
          simp only [mul_assoc]
  map_add' := by
    rintro ⟨f₁, P₁, hP₁, Q₁, hf₁⟩ ⟨f₂, P₂, hP₂, Q₂, hf₂⟩
    obtain ⟨P₂', hP₂', R, heq, hadd⟩ := ore_add_repr hP₁ hP₂
    have hprod_mem : P₂' * P₁ ∈ maxOreSet σ δ a := mul_mem_maxOreSet hP₂' hP₁
    have hf_add : f₁ + f₂ =
        (coePolyRingHom (P₂' * P₁))⁻¹ * coePolyRingHom (P₂' * Q₁ + R * Q₂) := by
      rw [hf₁, hf₂, hadd]
    have hunit : IsUnit (polyToOrbitRingHom a (P₂' * P₁)) :=
      isUnit_polyToOrbitRingHom_of_hasDefinedFactors
        (ne_zero_of_mem_maxOreSet hprod_mem) (hasDefinedFactors_of_mem_maxOreSet hprod_mem)
    refine hunit.mul_left_cancel ?_
    calc
      polyToOrbitRingHom a (P₂' * P₁) *
          skewRatOrbitEval a
            ⟨f₁ + f₂, skewRatDefOre_le_skewRatDefSet a ⟨_, hprod_mem, _, hf_add⟩⟩
        = polyToOrbitRingHom a (P₂' * Q₁ + R * Q₂) :=
          polyToOrbitRingHom_mul_skewRatOrbitEval hprod_mem hf_add
      _ = polyToOrbitRingHom a P₂' *
            (polyToOrbitRingHom a P₁ *
              skewRatOrbitEval a ⟨f₁, skewRatDefOre_le_skewRatDefSet a ⟨P₁, hP₁, Q₁, hf₁⟩⟩) +
          polyToOrbitRingHom a R *
            (polyToOrbitRingHom a P₂ *
              skewRatOrbitEval a ⟨f₂, skewRatDefOre_le_skewRatDefSet a ⟨P₂, hP₂, Q₂, hf₂⟩⟩) := by
          rw [map_add, map_mul, map_mul,
            polyToOrbitRingHom_mul_skewRatOrbitEval hP₁ hf₁,
            polyToOrbitRingHom_mul_skewRatOrbitEval hP₂ hf₂]
      _ = polyToOrbitRingHom a (P₂' * P₁) *
            (skewRatOrbitEval a ⟨f₁, skewRatDefOre_le_skewRatDefSet a ⟨P₁, hP₁, Q₁, hf₁⟩⟩ +
              skewRatOrbitEval a ⟨f₂, skewRatDefOre_le_skewRatDefSet a ⟨P₂, hP₂, Q₂, hf₂⟩⟩) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← heq]

/-- `skewRatDefOreEvalRingHom a` restricts `skewRatOrbitEval a` along the inclusion
`skewRatDefOre σ δ a ⊆ skewRatDefSet σ δ a`. -/
theorem skewRatDefOreEvalRingHom_eq_skewRatOrbitEval (a : K) (f : skewRatDefOre σ δ a) :
    skewRatDefOreEvalRingHom a f =
      skewRatOrbitEval a ⟨f.1, skewRatDefOre_le_skewRatDefSet a f.2⟩ :=
  rfl

@[simp, grind =]
theorem skewRatDefOreEvalRingHom_apply (a : K) (f : skewRatDefOre σ δ a)
    (x : ConjOrbit σ δ a) :
    skewRatDefOreEvalRingHom a f x = skewRatEval f.1 x.1.toVal :=
  rfl

/-- Evaluating `skewRatDefOreEvalRingHom a f` at `conjOrbitBase σ δ a` recovers
`skewRatEval f.1 a`. -/
@[grind =]
theorem skewRatDefOreEvalRingHom_apply_base (a : K) (f : skewRatDefOre σ δ a) :
    skewRatDefOreEvalRingHom a f (conjOrbitBase σ δ a) = skewRatEval f.1 a :=
  rfl

/-- Composing `skewRatDefOreEvalRingHom a` with `polyToSkewRatDefOreRingHom a` recovers
`polyToOrbitRingHom a`. -/
@[simp, grind =]
theorem skewRatDefOreEvalRingHom_comp_poly (a : K) :
    (skewRatDefOreEvalRingHom (σ := σ) (δ := δ) a).comp (polyToSkewRatDefOreRingHom a) =
      polyToOrbitRingHom a := by
  ext Q x
  simp

/-- **Product Formula for Skew Rational Functions**: for `f, g ∈ skewRatDefOre σ δ a`, evaluating
`f * g` at `a` yields `0` when `skewRatEval g a = 0` and
`skewRatEval f (skewConj σ δ (skewRatEval g a) a) * skewRatEval g a` when `skewRatEval g a ≠ 0`. -/
theorem skewRatEval_mul_of_mem_skewRatDefOre {a : K} {f g : SkewRatFunc σ δ}
    (hf : f ∈ skewRatDefOre σ δ a) (hg : g ∈ skewRatDefOre σ δ a) :
    skewRatEval (f * g) a =
      @dite K (skewRatEval g a = 0) (Classical.propDecidable _)
        (fun _ ↦ 0)
        (fun hg0 ↦ skewRatEval f (skewConj σ δ (Units.mk0 (skewRatEval g a) hg0) a) *
          skewRatEval g a) := by
  let F : skewRatDefOre σ δ a := ⟨f, hf⟩
  let G : skewRatDefOre σ δ a := ⟨g, hg⟩
  have hmul := DFunLike.congr_fun (map_mul (skewRatDefOreEvalRingHom a) F G) (conjOrbitBase σ δ a)
  rw [SkewConvexRing.mul_apply, leftSkewProd_apply] at hmul
  exact hmul

/-- Zero-factor case of the product formula: if `f, g ∈ skewRatDefOre σ δ a` and
`skewRatEval g a = 0`, then `skewRatEval (f * g) a = 0`. -/
theorem skewRatEval_mul_of_mem_skewRatDefOre_of_eq_zero {a : K} {f g : SkewRatFunc σ δ}
    (hf : f ∈ skewRatDefOre σ δ a) (hg : g ∈ skewRatDefOre σ δ a)
    (hg0 : skewRatEval g a = 0) :
    skewRatEval (f * g) a = 0 := by
  rw [skewRatEval_mul_of_mem_skewRatDefOre hf hg, dite_eq_left hg0]

/-- Nonzero-factor case of the product formula: if `f, g ∈ skewRatDefOre σ δ a` and
`skewRatEval g a ≠ 0`, then
`skewRatEval (f * g) a = skewRatEval f (skewConj σ δ (skewRatEval g a) a) * skewRatEval g a`. -/
theorem skewRatEval_mul_of_mem_skewRatDefOre_of_ne_zero {a : K} {f g : SkewRatFunc σ δ}
    (hf : f ∈ skewRatDefOre σ δ a) (hg : g ∈ skewRatDefOre σ δ a)
    (hg0 : skewRatEval g a ≠ 0) :
    skewRatEval (f * g) a =
      skewRatEval f (skewConj σ δ (Units.mk0 (skewRatEval g a) hg0) a) * skewRatEval g a := by
  rw [skewRatEval_mul_of_mem_skewRatDefOre hf hg, dite_eq_right hg0]

end EvalRingHomAndProductFormula

/-! ### 5. Degree-1 membership in `S(a)` and complete characterization for algebraic classes -/

section LinearAndAlgebraic

variable {k K : Type*} [CommSemiring k] [DivisionRing K] [Algebra k K]
  {σ : K →ₐ[k] K} {δ : SigmaDerivation σ}

/-- Private transfer of definedness of `(X - C b)⁻¹` at `a` along `(σ, δ)`-conjugacy of `b` and
`c`. -/
private lemma isDefinedAt_invLinear_of_isSkewConj_right {a b c : K}
    (hbc : IsSkewConj σ δ b c) (hdef : IsDefinedAt (invLinear σ δ b) a) :
    IsDefinedAt (invLinear σ δ c) a := by
  obtain ⟨u, rfl⟩ := isSkewConj_iff.mp hbc
  have hσu : σ u ≠ 0 := fun h0 ↦
    u.ne_zero (σ.toRingHom.injective (h0.trans (map_zero σ).symm))
  have hsim₁ : IsSimilar ((X (σ := σ) (δ := δ) - C (skewConj σ δ u b)) * C (u : K))
      (X - C (skewConj σ δ u b)) :=
    isSimilar_mul_unit_right _ (isUnit_C_of_ne_zero u.ne_zero)
  have hsim₂ : IsSimilar (C (σ u) * (X (σ := σ) (δ := δ) - C b)) (X - C b) :=
    isSimilar_mul_unit_left (isUnit_C_of_ne_zero hσu) _
  have hsim : IsSimilar (X (σ := σ) (δ := δ) - C (skewConj σ δ u b)) (X - C b) := by
    have hmid : IsSimilar ((X (σ := σ) (δ := δ) - C (skewConj σ δ u b)) * C (u : K))
        (X - C b) := by
      rw [X_sub_C_skewConj_mul_C]
      exact hsim₂
    exact hsim₁.symm.trans hmid
  have hunit_b : IsUnit (skewModEnd a (X - C b)) :=
    ((isMinimalRep_invLinear b).isDefinedAt_iff_isUnit_skewModEnd a).mp hdef
  exact ((isMinimalRep_invLinear _).isDefinedAt_iff_isUnit_skewModEnd a).mpr
    ((hsim.isUnit_skewModEnd_iff a).mpr hunit_b)

/-- A degree-`1` polynomial `X - C b` belongs to `maxOreSet σ δ a` if and only if its inverse
`invLinear σ δ b = (X - C b)⁻¹` belongs to `skewRatDefSet σ δ a`. -/
theorem X_sub_C_mem_maxOreSet_iff (a b : K) :
    X (σ := σ) (δ := δ) - C b ∈ maxOreSet σ δ a ↔ invLinear σ δ b ∈ skewRatDefSet σ δ a := by
  refine ⟨fun hmem ↦ ?_, fun hdef ↦ ?_⟩
  · rw [invLinear_def]
    exact hasDefinedFactors_of_mem_maxOreSet hmem (X - C b) (monic_X_sub_C b)
      (isIrreducible_X_sub_C b) (isPolyFactor_refl _)
  · let S : Set (OreExtension σ δ) :=
      {P | ∃ c : K, IsSkewConj σ δ b c ∧ P = X - C c}
    have hS_ore : IsLeftOreSubset S := by
      refine ⟨fun ⟨c, _, h0⟩ ↦ (monic_X_sub_C c).ne_zero h0.symm, ?_⟩
      rintro _ ⟨c, hbc, rfl⟩ R
      by_cases hRc : skewEval c R = 0
      · obtain ⟨Q, rfl⟩ := (skewEval_eq_zero_iff_exists_mul_X_sub_C c R).mp hRc
        exact ⟨X - C c, ⟨c, hbc, rfl⟩, (X - C c) * Q, (mul_assoc _ _ _).symm⟩
      · let u : Kˣ := Units.mk0 (skewEval c R) hRc
        let c' : K := skewConj σ δ u c
        have hbc' : IsSkewConj σ δ b c' := hbc.trans (isSkewConj_iff.mpr ⟨u, rfl⟩)
        obtain ⟨R', hR'⟩ := Ideal.mem_span_singleton'.mp (X_sub_C_skewConj_mul_mem_span hRc)
        exact ⟨X - C c', ⟨c', hbc', rfl⟩, R', hR'.symm⟩
    have hS_def : ∀ P ∈ S, HasDefinedFactors a P := by
      rintro _ ⟨c, hbc, rfl⟩ Q hQm hQirr ⟨Q₁, Q₂, hfac⟩
      have hne : X (σ := σ) (δ := δ) - C c ≠ 0 := (monic_X_sub_C c).ne_zero
      have hQ₁Q_ne : Q₁ * Q ≠ 0 := left_ne_zero_of_mul (hfac ▸ hne)
      have hQ₁_ne : Q₁ ≠ 0 := left_ne_zero_of_mul hQ₁Q_ne
      have hQ₂_ne : Q₂ ≠ 0 := right_ne_zero_of_mul (hfac ▸ hne)
      have hdeg1 := natDegree_mul σ.toRingHom.injective hQ₁Q_ne hQ₂_ne
      have hdeg2 := natDegree_mul σ.toRingHom.injective hQ₁_ne hQirr.ne_zero
      rw [← hfac, natDegree_X_sub_C, hdeg2] at hdeg1
      have hQ1 : 1 ≤ Q.natDegree := hQirr.one_le_natDegree
      have hu₁ : IsUnit Q₁ := isUnit_iff_ne_zero_and_natDegree_eq_zero.mpr ⟨hQ₁_ne, by omega⟩
      have hu₂ : IsUnit Q₂ := isUnit_iff_ne_zero_and_natDegree_eq_zero.mpr ⟨hQ₂_ne, by omega⟩
      have hsim : IsSimilar (X - C c) Q :=
        hfac ▸ (isSimilar_mul_unit_right (Q₁ * Q) hu₂).trans (isSimilar_mul_unit_left hu₁ Q)
      have hc_def : IsDefinedAt (invLinear σ δ c) a :=
        isDefinedAt_invLinear_of_isSkewConj_right hbc (mem_skewRatDefSet_iff.mp hdef)
      have hunit_c : IsUnit (skewModEnd a (X - C c)) :=
        ((isMinimalRep_invLinear c).isDefinedAt_iff_isUnit_skewModEnd a).mp hc_def
      exact mem_skewRatDefSet_iff.mpr
        (((isMinimalRep_inv_of_monic hQm).isDefinedAt_iff_isUnit_skewModEnd a).mpr
          ((hsim.isUnit_skewModEnd_iff a).mp hunit_c))
    exact subset_maxOreSet_of_isLeftOreSubset hS_ore hS_def ⟨b, IsSkewConj.refl b, rfl⟩

/-- `invLinear σ δ b = (X - C b)⁻¹` belongs to `skewRatDefOre σ δ a` if and only if it belongs to
`skewRatDefSet σ δ a`. -/
theorem invLinear_mem_skewRatDefOre_iff (a b : K) :
    invLinear σ δ b ∈ skewRatDefOre σ δ a ↔ invLinear σ δ b ∈ skewRatDefSet σ δ a := by
  refine ⟨fun h ↦ skewRatDefOre_le_skewRatDefSet a h, fun h ↦ ?_⟩
  exact ⟨X - C b, (X_sub_C_mem_maxOreSet_iff a b).mpr h, 1, by simp [invLinear_def]⟩

/-- **Characterization of `S(a)` for Algebraic Conjugacy Classes**: when `skewConjClass σ δ a` is
`(σ, δ)`-algebraic, an Ore polynomial `P` belongs to `maxOreSet σ δ a` if and only if `P` has no
right root in `skewConjClass σ δ a`. -/
theorem mem_maxOreSet_iff_of_isAlgebraicConjClass {a : K}
    (ha : IsAlgebraicConjClass σ δ a) (P : OreExtension σ δ) :
    P ∈ maxOreSet σ δ a ↔ ∀ c ∈ skewConjClass σ δ a, skewEval c P ≠ 0 := by
  refine ⟨fun hP ↦ (isUnit_skewModEnd_iff_of_isAlgebraicConjClass ha P).mp
    (isUnit_skewModEnd_of_hasDefinedFactors (ne_zero_of_mem_maxOreSet hP)
      (hasDefinedFactors_of_mem_maxOreSet hP)), fun hno_root ↦ ?_⟩
  let S_alg : Set (OreExtension σ δ) :=
    {Q | ∀ c ∈ skewConjClass σ δ a, skewEval c Q ≠ 0}
  let G : Set (OreExtension σ δ) :=
    {Q | IsUnit Q ∨ (OreExtension.IsIrreducible Q ∧ Q ∈ S_alg)}
  have hG_le : (Submonoid.closure G : Set (OreExtension σ δ)) ⊆ S_alg := fun Q hQ ↦ by
    change ∀ c ∈ skewConjClass σ δ a, skewEval c Q ≠ 0
    rw [← isUnit_skewModEnd_iff_of_isAlgebraicConjClass ha Q]
    refine Submonoid.closure_induction (fun B hB ↦ ?_)
      (by rw [map_one]; exact isUnit_one)
      (fun B₁ B₂ _ _ h₁ h₂ ↦ by rw [map_mul]; exact h₁.mul h₂) hQ
    rcases hB with hu | ⟨-, hBS⟩
    · exact hu.map (skewModEnd a)
    · exact (isUnit_skewModEnd_iff_of_isAlgebraicConjClass ha B).mpr hBS
  have hS_le_G : S_alg ⊆ (Submonoid.closure G : Set (OreExtension σ δ)) := fun Q hQS ↦ by
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hQS a (self_mem_skewConjClass a) (by simp [h0])
    by_cases hdeg0 : Q.natDegree = 0
    · exact Submonoid.subset_closure
        (Or.inl (isUnit_iff_ne_zero_and_natDegree_eq_zero.mpr ⟨hQ_ne, hdeg0⟩))
    · obtain ⟨L, hL_irr, hL_prod⟩ := exists_prod_isIrreducible (f := Q) (by omega)
      rw [← hL_prod]
      refine (Submonoid.closure G).list_prod_mem fun B hB ↦ Submonoid.subset_closure (Or.inr ?_)
      refine ⟨hL_irr B hB, fun c hc hBc0 ↦ ?_⟩
      obtain ⟨B₁, B₂, hQ_fac⟩ := hL_prod ▸ isPolyFactor_of_mem_list hB
      obtain ⟨c', hc'_mem, hc'0⟩ :=
        exists_root_in_skewConjClass_of_factor ha hQ_fac ⟨c, hc, hBc0⟩
      exact hQS c' hc'_mem hc'0
  have hclosure_eq : (Submonoid.closure G : Set (OreExtension σ δ)) = S_alg :=
    Set.Subset.antisymm hG_le hS_le_G
  have hG_ne_zero : ∀ Q ∈ G, Q ≠ 0 := by
    rintro Q (hu | ⟨hirr, -⟩)
    · exact hu.ne_zero
    · exact hirr.ne_zero
  have hG_ore : ∀ Q ∈ G, ∀ R : OreExtension σ δ,
      ∃ Q' ∈ Submonoid.closure G, ∃ R' : OreExtension σ δ, Q' * R = R' * Q := by
    rintro Q (hu | ⟨hQirr, hQS⟩) R
    · rcases hu with ⟨u, rfl⟩
      exact ⟨1, (Submonoid.closure G).one_mem, R * ↑u⁻¹,
        by rw [one_mul, mul_assoc, Units.inv_mul, mul_one]⟩
    · by_cases hR_mem : R ∈ Ideal.span ({Q} : Set (OreExtension σ δ))
      · obtain ⟨R', hR'⟩ := Ideal.mem_span_singleton'.mp hR_mem
        exact ⟨1, (Submonoid.closure G).one_mem, R', by rw [one_mul, hR']⟩
      · have hR_ne : R ≠ 0 := fun h0 ↦ hR_mem (h0 ▸ (Ideal.span {Q}).zero_mem)
        have hcoatom : IsCoatom (Ideal.span ({Q} : Set (OreExtension σ δ))) :=
          isSimpleModule_iff_isCoatom.mp ((isIrreducible_iff_isSimpleModule Q).mp hQirr)
        have hlt : Ideal.span ({Q} : Set (OreExtension σ δ)) <
            Ideal.span {Q} ⊔ Ideal.span {R} :=
          lt_of_le_of_ne le_sup_left fun heq ↦
            hR_mem (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self R))
        have hgcd : IsRightGcd Q R 1 := by
          rw [isRightGcd_def, hcoatom.2 _ hlt, Ideal.span_singleton_one]
        obtain ⟨L, -, hlclm⟩ := exists_monic_isLclm hQirr.ne_zero hR_ne
        obtain ⟨Q₁, hLQ₁⟩ := hlclm.rightDvd_left
        obtain ⟨P₁, hLP₁⟩ := hlclm.rightDvd_right
        have hsim : IsSimilar P₁ Q :=
          isSimilar_of_isRightGcd_one_isLclm hR_ne hgcd (hLP₁ ▸ hlclm)
        have hP₁_irr : OreExtension.IsIrreducible P₁ := hQirr.of_isSimilar hsim.symm
        have hP₁_S : P₁ ∈ S_alg := fun c hc hc0 ↦ by
          obtain ⟨c', hc', hc'0⟩ := (hsim.exists_root_in_skewConjClass_iff a).mp ⟨c, hc, hc0⟩
          exact hQS c' hc' hc'0
        exact ⟨P₁, Submonoid.subset_closure (Or.inr ⟨hP₁_irr, hP₁_S⟩), Q₁,
          hLP₁.symm.trans hLQ₁⟩
  have hS_ore : IsLeftOreSubset S_alg := hclosure_eq ▸ isLeftOreSubset_closure hG_ne_zero hG_ore
  have hS_def : ∀ B ∈ S_alg, HasDefinedFactors a B := by
    intro B hBS Q hQm _ ⟨Q₁, Q₂, hfac⟩
    have hQ_no_root : ∀ c ∈ skewConjClass σ δ a, skewEval c Q ≠ 0 := fun c hc hc0 ↦ by
      obtain ⟨c', hc', hc'0⟩ := exists_root_in_skewConjClass_of_factor ha hfac ⟨c, hc, hc0⟩
      exact hBS c' hc' hc'0
    have hunit_Q : IsUnit (skewModEnd a Q) :=
      (isUnit_skewModEnd_iff_of_isAlgebraicConjClass ha Q).mpr hQ_no_root
    exact mem_skewRatDefSet_iff.mpr
      (((isMinimalRep_inv_of_monic hQm).isDefinedAt_iff_isUnit_skewModEnd a).mpr hunit_Q)
  exact subset_maxOreSet_of_isLeftOreSubset hS_ore hS_def hno_root

/-- **Equality `Def_o(a) = Def(a)` for Algebraic Conjugacy Classes**: when `skewConjClass σ δ a` is
`(σ, δ)`-algebraic, `skewRatDefOre σ δ a` coincides as a set with `skewRatDefSet σ δ a` (making
`Def(a)` a subring of `SkewRatFunc σ δ`). -/
theorem skewRatDefOre_eq_skewRatDefSet_of_isAlgebraicConjClass {a : K}
    (ha : IsAlgebraicConjClass σ δ a) :
    (skewRatDefOre σ δ a : Set (SkewRatFunc σ δ)) = skewRatDefSet σ δ a := by
  refine Set.Subset.antisymm (skewRatDefOre_le_skewRatDefSet a) fun f hf ↦ ?_
  have hdef : IsDefinedAt f a := mem_skewRatDefSet_iff.mp hf
  have hmin_mem : minDenom f ∈ maxOreSet σ δ a :=
    (mem_maxOreSet_iff_of_isAlgebraicConjClass ha (minDenom f)).mpr fun c hc ↦
      skewEval_minDenom_ne_zero_of_isDefinedAt hdef hc
  exact ⟨minDenom f, hmin_mem, minNum f, eq_inv_minDenom_mul_minNum f⟩

end LinearAndAlgebraic

/-! ### 6. Concluding quaternion example over `ℍ(T)` and non-commutative witness -/

section Quaternions

/-- Over the real quaternions `ℍ[T]`, a polynomial `P` belongs to `maxOreSet quatIdAlgHom 0 q₀` if
and only if `skewEval q P ≠ 0` whenever `q` is conjugate to `q₀`. -/
theorem mem_maxOreSet_quat_iff (q₀ : ℍ) (P : OreExtension quatIdAlgHom 0) :
    P ∈ maxOreSet quatIdAlgHom 0 q₀ ↔
      ∀ q : ℍ, IsSkewConj quatIdAlgHom 0 q₀ q → skewEval q P ≠ 0 :=
  mem_maxOreSet_iff_of_isAlgebraicConjClass (isAlgebraicConjClass_quat q₀) P

/-- Over the real quaternions `ℍ(T)`, `Def_o(q₀)` coincides with `Def(q₀)` for every `q₀ : ℍ`,
realizing `Def(q₀)` as a subring of `ℍ(T)`. -/
theorem skewRatDefOre_quat_eq_skewRatDefSet (q₀ : ℍ) :
    (skewRatDefOre quatIdAlgHom 0 q₀ : Set (SkewRatFunc quatIdAlgHom 0)) =
      skewRatDefSet quatIdAlgHom 0 q₀ :=
  skewRatDefOre_eq_skewRatDefSet_of_isAlgebraicConjClass (isAlgebraicConjClass_quat q₀)

/-- Explicit description of `skewRatDefOre quatIdAlgHom 0 q₀` over `ℍ(T)`: it consists of all
fractions `(coePolyRingHom P)⁻¹ * coePolyRingHom Q` with `P ≠ 0` and `skewEval q P ≠ 0` for every
`q` conjugate to `q₀`. -/
theorem mem_skewRatDefOre_quat_iff (q₀ : ℍ) (f : SkewRatFunc quatIdAlgHom 0) :
    f ∈ skewRatDefOre quatIdAlgHom 0 q₀ ↔
      ∃ P Q : OreExtension quatIdAlgHom 0, P ≠ 0 ∧
        f = (coePolyRingHom P)⁻¹ * coePolyRingHom Q ∧
        ∀ q : ℍ, IsSkewConj quatIdAlgHom 0 q₀ q → skewEval q P ≠ 0 := by
  rw [mem_skewRatDefOre_iff]
  refine ⟨fun ⟨P, hP, Q, hf⟩ ↦ ⟨P, Q, ne_zero_of_mem_maxOreSet hP, hf,
    (mem_maxOreSet_quat_iff q₀ P).mp hP⟩, fun ⟨P, Q, _, hf, hno⟩ ↦
      ⟨P, (mem_maxOreSet_quat_iff q₀ P).mpr hno, Q, hf⟩⟩

/-- Explicit description of `Def(q₀)` (`skewRatDefSet quatIdAlgHom 0 q₀`) over `ℍ(T)`: a skew
rational function belongs to `Def(q₀)` if and only if it is of the form
`(coePolyRingHom P)⁻¹ * coePolyRingHom Q` with `P ≠ 0` and `skewEval q P ≠ 0` whenever `q` is
conjugate to `q₀`. -/
theorem mem_skewRatDefSet_quat_iff (q₀ : ℍ) (f : SkewRatFunc quatIdAlgHom 0) :
    f ∈ skewRatDefSet quatIdAlgHom 0 q₀ ↔
      ∃ P Q : OreExtension quatIdAlgHom 0, P ≠ 0 ∧
        f = (coePolyRingHom P)⁻¹ * coePolyRingHom Q ∧
        ∀ q : ℍ, IsSkewConj quatIdAlgHom 0 q₀ q → skewEval q P ≠ 0 := by
  rw [← skewRatDefOre_quat_eq_skewRatDefSet q₀, SetLike.mem_coe, mem_skewRatDefOre_quat_iff]

private lemma skewRatEval_invLinear_quat_of_not_isSkewConj {q₀ q : ℍ}
    (h : ¬ IsSkewConj quatIdAlgHom 0 q₀ q) :
    skewRatEval (invLinear quatIdAlgHom 0 q₀) q =
      (q - star q₀) * (quatCharEval q₀ q)⁻¹ := by
  have hunit : IsUnit (skewModEnd q (X (σ := quatIdAlgHom) (δ := 0) - C q₀)) :=
    (isUnit_skewModEnd_quat_X_sub_C_iff q q₀).mpr h
  have hbij : Function.Bijective (skewModEnd q (X (σ := quatIdAlgHom) (δ := 0) - C q₀)) :=
    (Module.End.isUnit_iff _).mp hunit
  rw [(isMinimalRep_invLinear q₀).skewRatEval_eq_skewModEnd_inv_apply hbij, skewEval_one]
  let e := LinearEquiv.ofBijective (skewModEnd q (X (σ := quatIdAlgHom) (δ := 0) - C q₀)) hbij
  apply e.injective
  rw [e.apply_symm_apply]
  exact (skewModEnd_quat_X_sub_C_apply_eq_one h).symm

/-- Concrete intended-domain witness over `ℍ(T)` demonstrating that all hypotheses of the skew
rational product formula hold simultaneously at `a = i` for `f = (T - 2i)⁻¹` and `g = (T - 2j)⁻¹`,
and that the `(σ, δ)`-conjugation twist is strictly nontrivial
(`skewRatEval (f * g) a ≠ skewRatEval f a * skewRatEval g a`). -/
theorem quat_product_formula_nontrivial_witness :
    let a : ℍ := ⟨0, 1, 0, 0⟩
    let f : SkewRatFunc quatIdAlgHom 0 := invLinear quatIdAlgHom 0 ⟨0, 2, 0, 0⟩
    let g : SkewRatFunc quatIdAlgHom 0 := invLinear quatIdAlgHom 0 ⟨0, 0, 2, 0⟩
    f ∈ skewRatDefOre quatIdAlgHom 0 a ∧
      g ∈ skewRatDefOre quatIdAlgHom 0 a ∧
      skewRatEval g a ≠ 0 ∧
      skewRatEval (f * g) a ≠ skewRatEval f a * skewRatEval g a := by
  let a : ℍ := ⟨0, 1, 0, 0⟩
  let b₁ : ℍ := ⟨0, 2, 0, 0⟩
  let b₂ : ℍ := ⟨0, 0, 2, 0⟩
  let f : SkewRatFunc quatIdAlgHom 0 := invLinear quatIdAlgHom 0 b₁
  let g : SkewRatFunc quatIdAlgHom 0 := invLinear quatIdAlgHom 0 b₂
  have hnot_conj₁ : ¬ IsSkewConj quatIdAlgHom 0 b₁ a := by
    rw [isSkewConj_quat_iff]
    rintro ⟨-, hnsq⟩
    simp only [a, b₁, Quaternion.normSq_def'] at hnsq
    norm_num at hnsq
  have hnot_conj₂ : ¬ IsSkewConj quatIdAlgHom 0 b₂ a := by
    rw [isSkewConj_quat_iff]
    rintro ⟨-, hnsq⟩
    simp only [a, b₂, Quaternion.normSq_def'] at hnsq
    norm_num at hnsq
  have hf_mem : f ∈ skewRatDefOre quatIdAlgHom 0 a := by
    rw [invLinear_mem_skewRatDefOre_iff, mem_skewRatDefSet_iff,
      (isMinimalRep_invLinear b₁).isDefinedAt_iff_isUnit_skewModEnd,
      isUnit_skewModEnd_quat_X_sub_C_iff]
    exact hnot_conj₁
  have hg_mem : g ∈ skewRatDefOre quatIdAlgHom 0 a := by
    rw [invLinear_mem_skewRatDefOre_iff, mem_skewRatDefSet_iff,
      (isMinimalRep_invLinear b₂).isDefinedAt_iff_isUnit_skewModEnd,
      isUnit_skewModEnd_quat_X_sub_C_iff]
    exact hnot_conj₂
  have h3inv : (algebraMap ℝ ℍ 3)⁻¹ = ⟨1 / 3, 0, 0, 0⟩ :=
    inv_eq_of_mul_eq_one_right (by
      ext <;> simp only [Quaternion.algebraMap_def, Quaternion.re_coe, Quaternion.imI_coe,
        Quaternion.imJ_coe, Quaternion.imK_coe, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_one, Quaternion.imI_one,
        Quaternion.imJ_one, Quaternion.imK_one] <;> norm_num)
  have hchar_b₂_a : quatCharEval b₂ a = algebraMap ℝ ℍ 3 := by
    ext <;> simp only [quatCharEval_def, a, b₂, sq, Quaternion.normSq_def',
      Quaternion.algebraMap_def, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
      Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
      Quaternion.imK_smul, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
      Quaternion.imK_coe, smul_eq_mul] <;> norm_num
  have hchar_b₁_a : quatCharEval b₁ a = algebraMap ℝ ℍ 3 := by
    ext <;> simp only [quatCharEval_def, a, b₁, sq, Quaternion.normSq_def',
      Quaternion.algebraMap_def, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
      Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
      Quaternion.imK_smul, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
      Quaternion.imK_coe, smul_eq_mul] <;> norm_num
  have hga : skewRatEval g a = ⟨0, 1 / 3, 2 / 3, 0⟩ := by
    dsimp only [g]
    rw [skewRatEval_invLinear_quat_of_not_isSkewConj hnot_conj₂, hchar_b₂_a, h3inv]
    ext <;> simp only [a, b₂, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
      Quaternion.imK_sub, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star] <;> norm_num
  have hfa : skewRatEval f a = ⟨0, 1, 0, 0⟩ := by
    dsimp only [f]
    rw [skewRatEval_invLinear_quat_of_not_isSkewConj hnot_conj₁, hchar_b₁_a, h3inv]
    ext <;> simp only [a, b₁, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
      Quaternion.imK_sub, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star] <;> norm_num
  have hga_ne : skewRatEval g a ≠ 0 := by
    rw [hga]
    intro h0
    have hI := congrArg QuaternionAlgebra.imI h0
    norm_num at hI
  let a' : ℍ := ⟨0, -3 / 5, 4 / 5, 0⟩
  have hconj_eq : skewConj quatIdAlgHom 0 (Units.mk0 (skewRatEval g a) hga_ne) a = a' := by
    rw [skewConj_eq_iff, Units.val_mk0, hga]
    ext <;> simp only [a, a', AlgHom.id_apply, SigmaDerivation.coe_zero, Pi.zero_apply,
      add_zero, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> norm_num
  have hnot_conj₁' : ¬ IsSkewConj quatIdAlgHom 0 b₁ a' := by
    rw [isSkewConj_quat_iff]
    rintro ⟨-, hnsq⟩
    simp only [a', b₁, Quaternion.normSq_def'] at hnsq
    norm_num at hnsq
  have hchar_b₁_a' : quatCharEval b₁ a' = algebraMap ℝ ℍ 3 := by
    ext <;> simp only [quatCharEval_def, a', b₁, sq, Quaternion.normSq_def',
      Quaternion.algebraMap_def, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
      Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
      Quaternion.imK_smul, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
      Quaternion.imK_coe, smul_eq_mul] <;> norm_num
  have hfa' : skewRatEval f a' = ⟨0, 7 / 15, 4 / 15, 0⟩ := by
    dsimp only [f]
    rw [skewRatEval_invLinear_quat_of_not_isSkewConj hnot_conj₁', hchar_b₁_a', h3inv]
    ext <;> simp only [a', b₁, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
      Quaternion.imK_sub, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star] <;> norm_num
  have hfg_eval : skewRatEval (f * g) a = ⟨-1 / 3, 0, 0, 2 / 9⟩ := by
    rw [skewRatEval_mul_of_mem_skewRatDefOre_of_ne_zero hf_mem hg_mem hga_ne, hconj_eq, hfa', hga]
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> norm_num
  have hnaive : skewRatEval f a * skewRatEval g a = ⟨-1 / 3, 0, 0, 2 / 3⟩ := by
    rw [hfa, hga]
    ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> norm_num
  refine ⟨hf_mem, hg_mem, hga_ne, ?_⟩
  rw [hfg_eval, hnaive]
  intro heq
  have hK := congrArg QuaternionAlgebra.imK heq
  norm_num at hK

end Quaternions

end SkewConvex

end Papers.arxiv_2308_12402

end
