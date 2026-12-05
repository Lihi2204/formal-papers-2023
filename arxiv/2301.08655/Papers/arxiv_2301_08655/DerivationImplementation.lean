module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slawomir Klimek, Matt McBride, Kaoru Sakai,
   "Implementations of Derivations on the Quantum Annulus", arXiv:2301.08655v1,
   https://arxiv.org/abs/2301.08655v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.SpectralTriple.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.LinearPMap

public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Implementations of Unbounded Derivations Between Hilbert Spaces

Formalizes the general framework of Section 2 of *Implementations of Derivations on the Quantum
Annulus* (`arXiv:2301.08655`):

* `DerivationImplementation`: an implementation `(dom(D), D, i)` of an unbounded derivation
  `δ : 𝒜 → A` on a dense `⋆`-subalgebra `𝒜 ⊆ A` between two Hilbert-space `⋆`-representations
  `(H₁, π₁)` and `(H₂, π₂)` of a `C⋆`-algebra `A`.
* `DerivationImplementation.ofSelf`: the single-Hilbert-space commutator special case `H₁ = H₂`
  with identity intertwiner `i = id`.
* `HasCompactParametrices`, `HasCompactRightInverse`: Fredholm operators with compact parametrices,
  permanence under bounded additive perturbations, and compact resolvent for self-adjoint operators
  with compact parametrices.
* `DerivationImplementation.offDiagDirac`, `DerivationImplementation.evenSpectralTriple`, and
  `DerivationImplementation.evenSpectralTriple_of_hasCompactParametrices`: construction of an even
  spectral triple on `H₁ ⊕₂ H₂` when `i` is bounded and the off-diagonal Dirac operator is
  self-adjoint with compact parametrices.
* `DerivationImplementation.ofGNS`: canonical implementation between GNS Hilbert spaces induced
  by two faithful positive linear functionals `τ₁, τ₂` on `A`.

## Main declarations

* `Papers.«arxiv-2301.08655».IsStarSubalgebraDerivation`
* `Papers.«arxiv-2301.08655».DerivationImplementation`
* `Papers.«arxiv-2301.08655».DerivationImplementation.ofSelf`
* `Papers.«arxiv-2301.08655».HasBoundedRightInverse`
* `Papers.«arxiv-2301.08655».HasCompactRightInverse`
* `Papers.«arxiv-2301.08655».HasCompactParametrices`
* `Papers.«arxiv-2301.08655».HasCompactParametrices.vadd_bounded`
* `Papers.«arxiv-2301.08655».HasCompactParametrices.hasCompactResolvent`
* `Papers.«arxiv-2301.08655».DerivationImplementation.offDiagDirac`
* `Papers.«arxiv-2301.08655».DerivationImplementation.evenSpectralTriple`
* `Papers.«arxiv-2301.08655».DerivationImplementation.evenSpectralTriple_of_hasCompactParametrices`
* `Papers.«arxiv-2301.08655».DerivationImplementation.ofGNS`

## Source correspondence

* `Implem_Der_Annulus.tex` (Section 2, lines 149–208):
  * Definition of derivation implementation (lines 154–169): `DerivationImplementation`.
  * Single-space commutator case (lines 170–175): `DerivationImplementation.ofSelf`.
  * Closed operators with compact parametrices and bounded perturbation invariance (lines 176–177
    and Section 4.1 Remark, lines 678–680): `HasCompactParametrices`, `HasCompactRightInverse`,
    `HasCompactRightInverse.hasCompactParametrices`, `HasCompactParametrices.vadd_bounded`,
    `HasCompactParametrices.hasCompactResolvent`.
  * Even spectral triple construction on `H₁ ⊕₂ H₂` (lines 178–190):
    `DerivationImplementation.offDiagDirac`,
    `DerivationImplementation.isOperatorLipschitz_offDiagDirac`,
    `DerivationImplementation.evenSpectralTriple`,
    `DerivationImplementation.evenSpectralTriple_of_hasCompactParametrices`.
  * GNS implementation from faithful states (lines 191–208): `DerivationImplementation.ofGNS`.

## Formalization notes

None in this module; see `README.md#formalization-notes` for Section 3–4 items.
-/

public section

open Complex ContinuousLinearMap Filter Topology
open scoped InnerProductSpace ComplexStarModule ComplexOrder

namespace Papers.arxiv_2301_08655

section Derivation

/-- A `ℂ`-linear derivation `δ : 𝒜 → A` from a `⋆`-subalgebra `𝒜 ⊆ A` into `A`, satisfying the
Leibniz rule `δ (a * b) = δ a * b + a * δ b`. -/
def IsStarSubalgebraDerivation {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (𝒜 : StarSubalgebra ℂ A) (δ : 𝒜 →ₗ[ℂ] A) : Prop :=
  ∀ a b : 𝒜, δ (a * b) = δ a * (b : A) + (a : A) * δ b

/-- Definitional characterization of `IsStarSubalgebraDerivation`. -/
theorem isStarSubalgebraDerivation_def {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] (𝒜 : StarSubalgebra ℂ A) (δ : 𝒜 →ₗ[ℂ] A) :
    IsStarSubalgebraDerivation 𝒜 δ ↔
      ∀ a b : 𝒜, δ (a * b) = δ a * (b : A) + (a : A) * δ b := by
  rfl

/-- An **implementation of an unbounded derivation** `δ : 𝒜 → A` between two Hilbert spaces
`H₁` and `H₂` carrying `⋆`-representations `π₁` and `π₂` of a `C⋆`-algebra `A`.

Consists of a dense domain `domain ⊆ H₁`, an implementing linear operator `op : domain →ₗ[ℂ] H₂`,
and an intertwiner `intertwiner : domain →ₗ[ℂ] H₂` satisfying:
1. `π₁ a x ∈ domain` for all `a ∈ 𝒜` and `x ∈ domain`;
2. `intertwiner (π₁ a x) = π₂ a (intertwiner x)`;
3. `op (π₁ a x) - π₂ a (op x) = π₂ (δ a) (intertwiner x)`. -/
structure DerivationImplementation (A : Type*) [CStarAlgebra A]
    (𝒜 : StarSubalgebra ℂ A) (δ : 𝒜 →ₗ[ℂ] A)
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : A →⋆ₐ[ℂ] H₁ →L[ℂ] H₁) (π₂ : A →⋆ₐ[ℂ] H₂ →L[ℂ] H₂) where
  /-- Dense domain `dom(D) ⊆ H₁` of the implementing operator. -/
  domain : Submodule ℂ H₁
  /-- Density of `dom(D)` in `H₁`. -/
  dense_domain : Dense (domain : Set H₁)
  /-- The implementing linear operator `D : dom(D) → H₂`. -/
  op : domain →ₗ[ℂ] H₂
  /-- The intertwiner linear map `i : dom(D) → H₂`. -/
  intertwiner : domain →ₗ[ℂ] H₂
  /-- Invariance of `dom(D)` under `π₁(a)` for `a ∈ 𝒜`. -/
  rep_mem_domain : ∀ (a : 𝒜) (x : domain), π₁ (a : A) (x : H₁) ∈ domain
  /-- Intertwining property `i(π₁(a) x) = π₂(a) i(x)` for `a ∈ 𝒜`, `x ∈ dom(D)`. -/
  intertwiner_rep : ∀ (a : 𝒜) (x : domain),
    intertwiner ⟨π₁ (a : A) (x : H₁), rep_mem_domain a x⟩ = π₂ (a : A) (intertwiner x)
  /-- Commutator implementation law `D π₁(a) x - π₂(a) D x = π₂(δ(a)) i(x)`. -/
  commutator_eq : ∀ (a : 𝒜) (x : domain),
    op ⟨π₁ (a : A) (x : H₁), rep_mem_domain a x⟩ - π₂ (a : A) (op x) =
      π₂ (δ a) (intertwiner x)

namespace DerivationImplementation

/-- View the implementing operator `D : dom(D) → H₂` as a partial linear map `H₁ →ₗ.[ℂ] H₂`. -/
@[expose] def toLinearPMap {A : Type*} [CStarAlgebra A] {𝒜 : StarSubalgebra ℂ A} {δ : 𝒜 →ₗ[ℂ] A}
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : A →⋆ₐ[ℂ] H₁ →L[ℂ] H₁} {π₂ : A →⋆ₐ[ℂ] H₂ →L[ℂ] H₂}
    (impl : DerivationImplementation A 𝒜 δ π₁ π₂) : H₁ →ₗ.[ℂ] H₂ :=
  ⟨impl.domain, impl.op⟩

/-- Definitional formula for `toLinearPMap`. -/
theorem toLinearPMap_def {A : Type*} [CStarAlgebra A] {𝒜 : StarSubalgebra ℂ A} {δ : 𝒜 →ₗ[ℂ] A}
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : A →⋆ₐ[ℂ] H₁ →L[ℂ] H₁} {π₂ : A →⋆ₐ[ℂ] H₂ →L[ℂ] H₂}
    (impl : DerivationImplementation A 𝒜 δ π₁ π₂) :
    impl.toLinearPMap = ⟨impl.domain, impl.op⟩ := by
  rfl

/-- Domain of `impl.toLinearPMap` is `impl.domain`. -/
@[simp]
theorem toLinearPMap_domain {A : Type*} [CStarAlgebra A] {𝒜 : StarSubalgebra ℂ A} {δ : 𝒜 →ₗ[ℂ] A}
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : A →⋆ₐ[ℂ] H₁ →L[ℂ] H₁} {π₂ : A →⋆ₐ[ℂ] H₂ →L[ℂ] H₂}
    (impl : DerivationImplementation A 𝒜 δ π₁ π₂) :
    impl.toLinearPMap.domain = impl.domain := by
  rfl

/-- Pointwise evaluation of `impl.toLinearPMap`. -/
@[simp]
theorem toLinearPMap_apply {A : Type*} [CStarAlgebra A] {𝒜 : StarSubalgebra ℂ A} {δ : 𝒜 →ₗ[ℂ] A}
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : A →⋆ₐ[ℂ] H₁ →L[ℂ] H₁} {π₂ : A →⋆ₐ[ℂ] H₂ →L[ℂ] H₂}
    (impl : DerivationImplementation A 𝒜 δ π₁ π₂) (x : impl.domain) :
    impl.toLinearPMap ⟨(x : H₁), x.2⟩ = impl.op x := by
  rfl

/-- The single-Hilbert-space special case `H₁ = H₂ = H`, `π₁ = π₂ = π`, with identity intertwiner
`i = id`, where `(D π(a) - π(a) D) x = π(δ(a)) x` on `dom(D)`. -/
@[expose] def ofSelf {A : Type*} [CStarAlgebra A] (𝒜 : StarSubalgebra ℂ A) (δ : 𝒜 →ₗ[ℂ] A)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] H →L[ℂ] H) (domain : Submodule ℂ H) (hdense : Dense (domain : Set H))
    (op : domain →ₗ[ℂ] H)
    (hrep : ∀ (a : 𝒜) (x : domain), π (a : A) (x : H) ∈ domain)
    (hcomm : ∀ (a : 𝒜) (x : domain),
      op ⟨π (a : A) (x : H), hrep a x⟩ - π (a : A) (op x) = π (δ a) (x : H)) :
    DerivationImplementation A 𝒜 δ π π where
  domain := domain
  dense_domain := hdense
  op := op
  intertwiner := domain.subtype
  rep_mem_domain := hrep
  intertwiner_rep _ _ := rfl
  commutator_eq := hcomm

/-- Domain of `ofSelf` is `domain`. -/
@[simp]
theorem ofSelf_domain {A : Type*} [CStarAlgebra A] (𝒜 : StarSubalgebra ℂ A) (δ : 𝒜 →ₗ[ℂ] A)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] H →L[ℂ] H) (domain : Submodule ℂ H) (hdense : Dense (domain : Set H))
    (op : domain →ₗ[ℂ] H)
    (hrep : ∀ (a : 𝒜) (x : domain), π (a : A) (x : H) ∈ domain)
    (hcomm : ∀ (a : 𝒜) (x : domain),
      op ⟨π (a : A) (x : H), hrep a x⟩ - π (a : A) (op x) = π (δ a) (x : H)) :
    (ofSelf 𝒜 δ π domain hdense op hrep hcomm).domain = domain := by
  rfl

/-- Implementing operator of `ofSelf` is `op`. -/
@[simp]
theorem ofSelf_op {A : Type*} [CStarAlgebra A] (𝒜 : StarSubalgebra ℂ A) (δ : 𝒜 →ₗ[ℂ] A)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] H →L[ℂ] H) (domain : Submodule ℂ H) (hdense : Dense (domain : Set H))
    (op : domain →ₗ[ℂ] H)
    (hrep : ∀ (a : 𝒜) (x : domain), π (a : A) (x : H) ∈ domain)
    (hcomm : ∀ (a : 𝒜) (x : domain),
      op ⟨π (a : A) (x : H), hrep a x⟩ - π (a : A) (op x) = π (δ a) (x : H)) :
    (ofSelf 𝒜 δ π domain hdense op hrep hcomm).op = op := by
  rfl

/-- Intertwiner of `ofSelf` is the subspace inclusion. -/
@[simp]
theorem ofSelf_intertwiner {A : Type*} [CStarAlgebra A] (𝒜 : StarSubalgebra ℂ A)
    (δ : 𝒜 →ₗ[ℂ] A) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A →⋆ₐ[ℂ] H →L[ℂ] H) (domain : Submodule ℂ H)
    (hdense : Dense (domain : Set H)) (op : domain →ₗ[ℂ] H)
    (hrep : ∀ (a : 𝒜) (x : domain), π (a : A) (x : H) ∈ domain)
    (hcomm : ∀ (a : 𝒜) (x : domain),
      op ⟨π (a : A) (x : H), hrep a x⟩ - π (a : A) (op x) = π (δ a) (x : H)) :
    (ofSelf 𝒜 δ π domain hdense op hrep hcomm).intertwiner = domain.subtype := by
  rfl

end DerivationImplementation

end Derivation

section CompactParametrices

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- A partial linear map `D : H₁ →ₗ.[ℂ] H₂` has a **bounded two-sided inverse** `Q : H₂ →L[ℂ] H₁`
if `Q` maps `H₂` into `D.domain`, `D (Q y) = y` for all `y : H₂`, and `Q (D x) = x` for all
`x : D.domain`. -/
structure HasBoundedRightInverse (D : H₁ →ₗ.[ℂ] H₂) : Prop where
  /-- Existence of a bounded linear two-sided inverse `Q : H₂ →L[ℂ] H₁`. -/
  exists_inv : ∃ Q : H₂ →L[ℂ] H₁, ∃ hQ : ∀ y : H₂, Q y ∈ D.domain,
    (∀ y : H₂, D ⟨Q y, hQ y⟩ = y) ∧ (∀ x : D.domain, Q (D x) = (x : H₁))

/-- A partial linear map `D : H₁ →ₗ.[ℂ] H₂` has a **compact bounded inverse** `Q : H₂ →L[ℂ] H₁`. -/
structure HasCompactRightInverse (D : H₁ →ₗ.[ℂ] H₂) : Prop where
  /-- Existence of a compact bounded linear two-sided inverse `Q : H₂ →L[ℂ] H₁`. -/
  exists_compact_inv : ∃ Q : H₂ →L[ℂ] H₁, IsCompactOperator Q ∧
    ∃ hQ : ∀ y : H₂, Q y ∈ D.domain,
      (∀ y : H₂, D ⟨Q y, hQ y⟩ = y) ∧ (∀ x : D.domain, Q (D x) = (x : H₁))

/-- A closed partial linear map `D : H₁ →ₗ.[ℂ] H₂` has **compact parametrices** if there exist
bounded operators `Q₁, Q₂ : H₂ →L[ℂ] H₁` such that `Q₁ D - I` extends to a compact operator on `H₁`,
`D Q₂ - I` is a compact operator on `H₂`, and at least one of `Q₁, Q₂` is compact. -/
structure HasCompactParametrices (D : H₁ →ₗ.[ℂ] H₂) : Prop where
  /-- `D` is closed. -/
  isClosed : D.IsClosed
  /-- Existence of left and right parametrices `Q₁, Q₂` with compact defects and compact `Q₁` or
  `Q₂`. -/
  exists_parametrices : ∃ (Q₁ Q₂ : H₂ →L[ℂ] H₁) (K₁ : H₁ →L[ℂ] H₁) (K₂ : H₂ →L[ℂ] H₂),
    (∀ x : D.domain, Q₁ (D x) - (x : H₁) = K₁ (x : H₁)) ∧
    (∃ hQ₂ : ∀ y : H₂, Q₂ y ∈ D.domain, ∀ y : H₂, D ⟨Q₂ y, hQ₂ y⟩ - y = K₂ y) ∧
    IsCompactOperator K₁ ∧ IsCompactOperator K₂ ∧
    (IsCompactOperator Q₁ ∨ IsCompactOperator Q₂)

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Every closed operator with a compact bounded two-sided inverse has compact parametrices. -/
theorem HasCompactRightInverse.hasCompactParametrices {D : H₁ →ₗ.[ℂ] H₂}
    (hclosed : D.IsClosed) (hinv : HasCompactRightInverse D) : HasCompactParametrices D where
  isClosed := hclosed
  exists_parametrices := by
    obtain ⟨Q, hQcomp, hQmem, hDQ, hQD⟩ := hinv.exists_compact_inv
    refine ⟨Q, Q, 0, 0, ?_, ⟨hQmem, ?_⟩, isCompactOperator_zero, isCompactOperator_zero,
      Or.inl hQcomp⟩
    · intro x; simp [hQD x]
    · intro y; simp [hDQ y]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- If at least one of a pair of left and right parametrices `Q₁, Q₂` is compact, then both `Q₁`
and `Q₂` are compact operators (Section 2, lines 176–177). -/
theorem isCompactOperator_parametrices_both {D : H₁ →ₗ.[ℂ] H₂}
    {Q₁ Q₂ : H₂ →L[ℂ] H₁} {K₁ : H₁ →L[ℂ] H₁} {K₂ : H₂ →L[ℂ] H₂}
    (hK₁ : ∀ x : D.domain, Q₁ (D x) - (x : H₁) = K₁ (x : H₁))
    (hQ₂ : ∀ y : H₂, Q₂ y ∈ D.domain)
    (hK₂ : ∀ y : H₂, D ⟨Q₂ y, hQ₂ y⟩ - y = K₂ y)
    (hK₁c : IsCompactOperator K₁) (hK₂c : IsCompactOperator K₂)
    (hQc : IsCompactOperator Q₁ ∨ IsCompactOperator Q₂) :
    IsCompactOperator Q₁ ∧ IsCompactOperator Q₂ := by
  have hdiff_eq : Q₁ - Q₂ = K₁.comp Q₂ - Q₁.comp K₂ := by
    ext y
    have h1 := hK₁ ⟨Q₂ y, hQ₂ y⟩
    have h2 := hK₂ y
    have h3 : D ⟨Q₂ y, hQ₂ y⟩ = K₂ y + y := sub_eq_iff_eq_add.mp h2
    have h4 : Q₁ (K₂ y) + Q₁ y - Q₂ y = K₁ (Q₂ y) := by
      simpa [h3, map_add] using h1
    simp only [sub_apply, ContinuousLinearMap.comp_apply]
    rw [← h4]
    abel
  have hdiff_comp : IsCompactOperator (Q₁ - Q₂) := by
    rw [hdiff_eq]
    exact (hK₁c.comp_clm Q₂).sub (hK₂c.clm_comp Q₁)
  refine ⟨?_, ?_⟩
  · rcases hQc with h1 | h2
    · exact h1
    · simpa using hdiff_comp.add h2
  · rcases hQc with h1 | h2
    · simpa using h1.sub hdiff_comp
    · exact h2

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Scaling a closed operator with compact parametrices by a nonzero scalar `c : ℂ` preserves the
compact parametrix property. -/
theorem HasCompactParametrices.smul {D : H₁ →ₗ.[ℂ] H₂} (hD : HasCompactParametrices D)
    {c : ℂ} (hc : c ≠ 0) : HasCompactParametrices (c • D) where
  isClosed := by
    change _root_.IsClosed (((c • D).graph : Submodule ℂ (H₁ × H₂)) : Set (H₁ × H₂))
    let φ : (H₁ × H₂) ≃L[ℂ] (H₁ × H₂) :=
      { toFun p := (p.1, c • p.2)
        invFun p := (p.1, c⁻¹ • p.2)
        left_inv p := Prod.ext rfl (by simp [smul_smul, hc])
        right_inv p := Prod.ext rfl (by simp [smul_smul, hc])
        map_add' p q := Prod.ext rfl (smul_add c p.2 q.2)
        map_smul' a p := Prod.ext rfl (by dsimp; exact smul_comm c a p.2)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hgraph : (((c • D).graph : Submodule ℂ (H₁ × H₂)) : Set (H₁ × H₂)) =
        (φ : H₁ × H₂ → H₁ × H₂) '' ((D.graph : Submodule ℂ (H₁ × H₂)) : Set (H₁ × H₂)) := by
      ext ⟨x, y⟩
      simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, LinearPMap.smul_domain,
        Set.mem_image, Prod.exists]
      constructor
      · rintro ⟨hx, h1, h2⟩
        subst h1
        refine ⟨(hx : H₁), D hx, ⟨hx, rfl, rfl⟩, Prod.ext rfl ?_⟩
        dsimp [φ]
        rw [← h2, LinearPMap.smul_apply]
      · rintro ⟨x', y', ⟨hx', h1, h2⟩, hxy⟩
        subst h1
        have hx1 : (hx' : H₁) = x := congrArg Prod.fst hxy
        have hy1 : c • y' = y := congrArg Prod.snd hxy
        have hxmem : x ∈ D.domain := hx1 ▸ hx'.2
        refine ⟨⟨x, hxmem⟩, rfl, ?_⟩
        rw [LinearPMap.smul_apply]
        have hDeq : D ⟨x, hxmem⟩ = y' := by
          rw [← h2]
          congr 1
          exact Subtype.ext hx1.symm
        rw [hDeq, hy1]
    rw [hgraph]
    exact φ.toHomeomorph.isClosed_image.mpr hD.isClosed
  exists_parametrices := by
    obtain ⟨Q₁, Q₂, K₁, K₂, hK₁, ⟨hQ₂, hK₂⟩, hK₁c, hK₂c, hQc⟩ := hD.exists_parametrices
    refine ⟨c⁻¹ • Q₁, c⁻¹ • Q₂, K₁, K₂, ?_, ⟨fun y ↦ ?_, ?_⟩, hK₁c, hK₂c, ?_⟩
    · intro x
      rw [LinearPMap.smul_apply, smul_apply, map_smul, smul_smul,
        inv_mul_cancel₀ hc, one_smul]
      exact hK₁ ⟨(x : H₁), x.2⟩
    · simpa [LinearPMap.smul_domain] using D.domain.smul_mem c⁻¹ (hQ₂ y)
    · intro y
      have hmem : (c⁻¹ • Q₂) y ∈ D.domain := D.domain.smul_mem c⁻¹ (hQ₂ y)
      change (c • D) ⟨c⁻¹ • Q₂ y, hmem⟩ - y = K₂ y
      rw [LinearPMap.smul_apply]
      have hDeq : D ⟨c⁻¹ • Q₂ y, hmem⟩ = c⁻¹ • D ⟨Q₂ y, hQ₂ y⟩ := by
        simpa [Subtype.ext_iff] using D.map_smul c⁻¹ ⟨Q₂ y, hQ₂ y⟩
      rw [hDeq, smul_smul, mul_inv_cancel₀ hc, one_smul]
      exact hK₂ y
    · rcases hQc with h1 | h2
      · exact Or.inl (h1.smul c⁻¹)
      · exact Or.inr (h2.smul c⁻¹)

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Adding a bounded linear operator `B : H₁ →L[ℂ] H₂` to a closed partial linear map `D` with
compact parametrices preserves closedness and the compact parametrix property (with the same
parametrices `Q₁, Q₂`). -/
theorem HasCompactParametrices.vadd_bounded {D : H₁ →ₗ.[ℂ] H₂} (hD : HasCompactParametrices D)
    (B : H₁ →L[ℂ] H₂) : HasCompactParametrices (B.toLinearMap +ᵥ D) where
  isClosed := by
    change _root_.IsClosed (((B.toLinearMap +ᵥ D).graph : Submodule ℂ (H₁ × H₂)) : Set (H₁ × H₂))
    let φ : (H₁ × H₂) ≃L[ℂ] (H₁ × H₂) :=
      { toFun p := (p.1, p.2 + B p.1)
        invFun p := (p.1, p.2 - B p.1)
        left_inv p := Prod.ext rfl (by simp)
        right_inv p := Prod.ext rfl (by simp)
        map_add' p q := Prod.ext rfl (by simp [add_add_add_comm])
        map_smul' c p := Prod.ext rfl (by simp)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hgraph : (((B.toLinearMap +ᵥ D).graph : Submodule ℂ (H₁ × H₂)) : Set (H₁ × H₂)) =
        (φ : H₁ × H₂ → H₁ × H₂) '' ((D.graph : Submodule ℂ (H₁ × H₂)) : Set (H₁ × H₂)) := by
      ext ⟨x, y⟩
      simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, LinearPMap.vadd_domain,
        Set.mem_image, Prod.exists]
      constructor
      · rintro ⟨hx, h1, h2⟩
        subst h1
        refine ⟨(hx : H₁), D hx, ⟨hx, rfl, rfl⟩, Prod.ext rfl ?_⟩
        dsimp [φ]
        rw [← h2, LinearPMap.vadd_apply, add_comm]
        rfl
      · rintro ⟨x', y', ⟨hx', h1, h2⟩, hxy⟩
        subst h1
        have hxy' : ((hx' : H₁), y' + B hx') = (x, y) := hxy
        have hx1 : (hx' : H₁) = x := congrArg Prod.fst hxy'
        have hy1 : y' + B hx' = y := congrArg Prod.snd hxy'
        have hxmem : x ∈ D.domain := hx1 ▸ hx'.2
        refine ⟨⟨x, hxmem⟩, rfl, ?_⟩
        rw [LinearPMap.vadd_apply]
        have hDeq : D ⟨x, hxmem⟩ = y' := by
          rw [← h2]
          congr 1
          exact Subtype.ext hx1.symm
        rw [hDeq, add_comm]
        change y' + B x = y
        rwa [← hx1]
    rw [hgraph]
    exact φ.toHomeomorph.isClosed_image.mpr hD.isClosed
  exists_parametrices := by
    obtain ⟨Q₁, Q₂, K₁, K₂, hK₁, ⟨hQ₂, hK₂⟩, hK₁c, hK₂c, hQc⟩ := hD.exists_parametrices
    obtain ⟨hQ₁c, hQ₂c⟩ := isCompactOperator_parametrices_both hK₁ hQ₂ hK₂ hK₁c hK₂c hQc
    have hcomp1 : IsCompactOperator (Q₁.comp B) := hQ₁c.comp_clm B
    have hcomp2 : IsCompactOperator (B.comp Q₂) := hQ₂c.clm_comp B
    refine ⟨Q₁, Q₂, K₁ + Q₁.comp B, K₂ + B.comp Q₂, ?_, ⟨hQ₂, ?_⟩,
      hK₁c.add hcomp1, hK₂c.add hcomp2, Or.inl hQ₁c⟩
    · intro x
      rw [LinearPMap.vadd_apply, map_add, add_apply, ContinuousLinearMap.comp_apply,
        add_sub_assoc, hK₁ x, add_comm]
      rfl
    · intro y
      rw [LinearPMap.vadd_apply, add_apply, ContinuousLinearMap.comp_apply,
        add_sub_assoc, hK₂ y, add_comm]
      rfl

/-- Any self-adjoint operator `T : H₁ →ₗ.[ℂ] H₁` with compact parametrices has compact
resolvent. -/
theorem HasCompactParametrices.hasCompactResolvent {T : H₁ →ₗ.[ℂ] H₁}
    (hsa : IsSelfAdjoint T) (hcp : HasCompactParametrices T) : T.HasCompactResolvent := by
  obtain ⟨Q₁, Q₂, K₁, K₂, hK₁, ⟨hQ₂, hK₂⟩, hK₁c, hK₂c, hQc⟩ := hcp.exists_parametrices
  obtain ⟨hQ₁c, _⟩ := isCompactOperator_parametrices_both hK₁ hQ₂ hK₂ hK₁c hK₂c hQc
  have hres : I ∈ T.resolventSet := hsa.I_mem_resolventSet
  let R := T.resolvent I
  have hReq : R = (I • Q₁).comp R - Q₁ - K₁.comp R := by
    ext y
    let x : T.domain := ⟨R y, T.resolvent_mem_domain hres y⟩
    have hTx : T x = I • R y - y := T.apply_resolvent hres y
    have h1 := hK₁ x
    rw [hTx, map_sub, map_smul] at h1
    change R y = (I • Q₁) (R y) - Q₁ y - K₁ (R y)
    have h2 : I • Q₁ (R y) - Q₁ y - R y = K₁ (R y) := h1
    rw [sub_eq_iff_eq_add] at h2
    simp only [smul_apply]
    rw [eq_sub_iff_add_eq, add_comm (R y)]
    exact h2.symm
  have hIQ₁ : IsCompactOperator (I • Q₁) := by
    have heq : (I • Q₁ : H₁ →L[ℂ] H₁) = (I • ContinuousLinearMap.id ℂ H₁).comp Q₁ := by
      ext v; simp
    rw [heq]
    exact hQ₁c.clm_comp (I • ContinuousLinearMap.id ℂ H₁)
  have hRcomp : IsCompactOperator R := by
    rw [hReq]
    exact ((hIQ₁.comp_clm R).sub hQ₁c).sub (hK₁c.comp_clm R)
  exact LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent hres hRcomp

end CompactParametrices

section EvenSpectralTripleConstruction

/-- The graded Hilbert space `H₁ ⊕₂ H₂` (`WithLp 2 (H₁ × H₂)`) attached to a derivation
implementation between `H₁` and `H₂`. -/
abbrev GradedHilbertSpace (H₁ H₂ : Type*) := WithLp 2 (H₁ × H₂)

/-- The chirality grading `Γ = diag(1, -1)` on `H₁ ⊕₂ H₂`. -/
noncomputable def chiralityGrading (H₁ H₂ : Type*) [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] :
    GradedHilbertSpace H₁ H₂ →L[ℂ] GradedHilbertSpace H₁ H₂ where
  toLinearMap :=
    { toFun z := WithLp.toLp 2 (z.fst, -z.snd)
      map_add' z w := (WithLp.ext_iff 2).2 (Prod.ext rfl (neg_add _ _))
      map_smul' c z := (WithLp.ext_iff 2).2 (Prod.ext rfl (smul_neg c z.snd).symm) }
  cont := by fun_prop

variable {A : Type*} [CStarAlgebra A] {𝒜 : StarSubalgebra ℂ A} {δ : 𝒜 →ₗ[ℂ] A}
  {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {π₁ : A →⋆ₐ[ℂ] H₁ →L[ℂ] H₁} {π₂ : A →⋆ₐ[ℂ] H₂ →L[ℂ] H₂}

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Pointwise evaluation of `chiralityGrading`. -/
@[simp]
theorem chiralityGrading_apply (z : GradedHilbertSpace H₁ H₂) :
    chiralityGrading H₁ H₂ z = WithLp.toLp 2 (z.fst, -z.snd) := by
  rfl

/-- The diagonal `⋆`-representation `π(a) = (π₁(a), π₂(a))` of `A` on `H₁ ⊕₂ H₂`. -/
noncomputable def diagonalRep (π₁ : A →⋆ₐ[ℂ] H₁ →L[ℂ] H₁) (π₂ : A →⋆ₐ[ℂ] H₂ →L[ℂ] H₂) :
    A →⋆ₐ[ℂ] GradedHilbertSpace H₁ H₂ →L[ℂ] GradedHilbertSpace H₁ H₂ where
  toFun a :=
    { toLinearMap :=
        { toFun z := WithLp.toLp 2 (π₁ a z.fst, π₂ a z.snd)
          map_add' z w := (WithLp.ext_iff 2).2 (Prod.ext (map_add _ _ _) (map_add _ _ _))
          map_smul' c z := (WithLp.ext_iff 2).2 (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
      cont := by fun_prop }
  map_one' := ContinuousLinearMap.ext fun z ↦ (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by simp))
  map_mul' a b := ContinuousLinearMap.ext fun z ↦
    (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by simp))
  map_zero' := ContinuousLinearMap.ext fun z ↦ (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by simp))
  map_add' a b := ContinuousLinearMap.ext fun z ↦
    (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by simp))
  commutes' r := ContinuousLinearMap.ext fun z ↦
    (WithLp.ext_iff 2).2 (Prod.ext
      (by simp [Algebra.algebraMap_eq_smul_one])
      (by simp [Algebra.algebraMap_eq_smul_one]))
  map_star' a := by
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    rfl

/-- Pointwise evaluation of `diagonalRep`. -/
@[simp]
theorem diagonalRep_apply (π₁ : A →⋆ₐ[ℂ] H₁ →L[ℂ] H₁) (π₂ : A →⋆ₐ[ℂ] H₂ →L[ℂ] H₂)
    (a : A) (z : GradedHilbertSpace H₁ H₂) :
    diagonalRep π₁ π₂ a z = WithLp.toLp 2 (π₁ a z.fst, π₂ a z.snd) := by
  rfl

/-- Boundedness of the intertwiner `i : dom(D) → H₂` as a linear map on `dom(D) ⊆ H₁`. -/
def DerivationImplementation.HasBoundedIntertwiner
    (impl : DerivationImplementation A 𝒜 δ π₁ π₂) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : impl.domain, ‖impl.intertwiner x‖ ≤ C * ‖(x : H₁)‖

/-- Definitional characterization of `HasBoundedIntertwiner`. -/
theorem DerivationImplementation.hasBoundedIntertwiner_def
    (impl : DerivationImplementation A 𝒜 δ π₁ π₂) :
    impl.HasBoundedIntertwiner ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : impl.domain, ‖impl.intertwiner x‖ ≤ C * ‖(x : H₁)‖ := by
  rfl

/-- The off-diagonal Dirac operator `𝒟(x₁, x₂) = (D* x₂, D x₁)` on `dom(D) ⊕ dom(D*)` in
`H₁ ⊕₂ H₂`. -/
noncomputable def DerivationImplementation.offDiagDirac
    (impl : DerivationImplementation A 𝒜 δ π₁ π₂) :
    GradedHilbertSpace H₁ H₂ →ₗ.[ℂ] GradedHilbertSpace H₁ H₂ :=
  let D := impl.toLinearPMap
  let Dadj := LinearPMap.adjoint D
  let domDirac : Submodule ℂ (GradedHilbertSpace H₁ H₂) :=
    { carrier := {z | z.fst ∈ D.domain ∧ z.snd ∈ Dadj.domain}
      add_mem' {z w} hz hw := ⟨D.domain.add_mem hz.1 hw.1, Dadj.domain.add_mem hz.2 hw.2⟩
      zero_mem' := ⟨D.domain.zero_mem, Dadj.domain.zero_mem⟩
      smul_mem' c {z} hz := ⟨D.domain.smul_mem c hz.1, Dadj.domain.smul_mem c hz.2⟩ }
  ⟨domDirac,
    { toFun z := WithLp.toLp 2 (Dadj ⟨z.1.snd, z.2.2⟩, D ⟨z.1.fst, z.2.1⟩)
      map_add' z w := by
        refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
        · exact Dadj.map_add ⟨z.1.snd, z.2.2⟩ ⟨w.1.snd, w.2.2⟩
        · exact D.map_add ⟨z.1.fst, z.2.1⟩ ⟨w.1.fst, w.2.1⟩
      map_smul' c z := (WithLp.ext_iff 2).2
        (Prod.ext (Dadj.map_smul c ⟨z.1.snd, z.2.2⟩) (D.map_smul c ⟨z.1.fst, z.2.1⟩)) }⟩

/-- Domain membership characterization for `impl.offDiagDirac`. -/
@[simp]
theorem DerivationImplementation.mem_offDiagDirac_domain_iff
    (impl : DerivationImplementation A 𝒜 δ π₁ π₂) (z : GradedHilbertSpace H₁ H₂) :
    z ∈ impl.offDiagDirac.domain ↔
      z.fst ∈ impl.toLinearPMap.domain ∧ z.snd ∈ (LinearPMap.adjoint impl.toLinearPMap).domain := by
  rfl

/-- Evaluation formula for `impl.offDiagDirac`. -/
theorem DerivationImplementation.offDiagDirac_apply
    (impl : DerivationImplementation A 𝒜 δ π₁ π₂) (z : impl.offDiagDirac.domain) :
    impl.offDiagDirac z =
      WithLp.toLp 2
        (LinearPMap.adjoint impl.toLinearPMap
            ⟨z.1.snd, (impl.mem_offDiagDirac_domain_iff z.1).mp z.2 |>.2⟩,
         impl.toLinearPMap
            ⟨z.1.fst, (impl.mem_offDiagDirac_domain_iff z.1).mp z.2 |>.1⟩) := by
  rfl

/-- The chirality grading preserves `impl.offDiagDirac.domain` and anticommutes with
`impl.offDiagDirac`. -/
theorem DerivationImplementation.chiralityGrading_mem_and_anticommute
    (impl : DerivationImplementation A 𝒜 δ π₁ π₂) (z : impl.offDiagDirac.domain) :
    ∃ hΓ : chiralityGrading H₁ H₂ (z : GradedHilbertSpace H₁ H₂) ∈ impl.offDiagDirac.domain,
      impl.offDiagDirac ⟨chiralityGrading H₁ H₂ (z : GradedHilbertSpace H₁ H₂), hΓ⟩ =
        -chiralityGrading H₁ H₂ (impl.offDiagDirac z) := by
  have hz := (impl.mem_offDiagDirac_domain_iff (z : GradedHilbertSpace H₁ H₂)).mp z.2
  have hΓ : chiralityGrading H₁ H₂ (z : GradedHilbertSpace H₁ H₂) ∈ impl.offDiagDirac.domain := by
    rw [impl.mem_offDiagDirac_domain_iff, chiralityGrading_apply]
    exact ⟨hz.1, (LinearPMap.adjoint impl.toLinearPMap).domain.neg_mem hz.2⟩
  refine ⟨hΓ, ?_⟩
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
  · simp only [offDiagDirac_apply, chiralityGrading_apply, WithLp.ofLp_neg, WithLp.ofLp_toLp,
      Prod.fst_neg]
    exact (LinearPMap.adjoint impl.toLinearPMap).map_neg ⟨z.1.snd, hz.2⟩
  · simp only [offDiagDirac_apply, chiralityGrading_apply, WithLp.ofLp_neg, WithLp.ofLp_toLp,
      Prod.snd_neg, neg_neg]
    rfl

/-- If the intertwiner `i` of a derivation implementation is bounded, then every `a ∈ 𝒜` has
bounded commutator `[𝒟, π(a)]` with `impl.offDiagDirac` on `H₁ ⊕₂ H₂`. -/
theorem DerivationImplementation.isOperatorLipschitz_offDiagDirac
    (impl : DerivationImplementation A 𝒜 δ π₁ π₂)
    (hi : impl.HasBoundedIntertwiner) (a : 𝒜) :
    impl.offDiagDirac.IsOperatorLipschitz (diagonalRep π₁ π₂ (a : A)) := by
  let D := impl.toLinearPMap
  let Dadj := LinearPMap.adjoint D
  let dirac := impl.offDiagDirac
  obtain ⟨Ci, _, hCi⟩ := hi
  let iCLM : H₁ →L[ℂ] H₂ :=
    (impl.intertwiner.mkContinuous Ci hCi).extend (Submodule.subtypeL impl.domain)
  have hiCLM (x : impl.domain) : iCLM (x : H₁) = impl.intertwiner x :=
    ContinuousLinearMap.extend_eq _ impl.dense_domain.denseRange_val
      isUniformEmbedding_subtype_val.isUniformInducing x
  have hdenseD : Dense (D.domain : Set H₁) := impl.dense_domain
  have hrep2 (x₂ : Dadj.domain) : π₂ (a : A) (x₂ : H₂) ∈ Dadj.domain := by
    rw [LinearPMap.mem_adjoint_domain_iff]
    have hcont1 : Continuous fun y : D.domain ↦
        ⟪(x₂ : H₂), π₂ (↑(star a) : A) (D y)⟫_ℂ := by
      have heq : (fun y : D.domain ↦ ⟪(x₂ : H₂), π₂ (↑(star a) : A) (D y)⟫_ℂ) =
          fun y : D.domain ↦
            ⟪(Dadj x₂ : H₁), π₁ (↑(star a) : A) (y : H₁)⟫_ℂ -
              ⟪(x₂ : H₂), π₂ (δ (star a)) (iCLM (y : H₁))⟫_ℂ := by
        funext y
        have hcomm := impl.commutator_eq (star a) y
        have hD : π₂ (↑(star a) : A) (D y) =
            D ⟨π₁ (↑(star a) : A) (y : H₁), impl.rep_mem_domain (star a) y⟩ -
              π₂ (δ (star a)) (impl.intertwiner y) := by
          change π₂ (↑(star a) : A) (impl.op y) =
            impl.op ⟨π₁ (↑(star a) : A) (y : H₁), impl.rep_mem_domain (star a) y⟩ -
              π₂ (δ (star a)) (impl.intertwiner y)
          rw [eq_sub_iff_add_eq, ← hcomm]
          abel
        rw [hD, inner_sub_right, hiCLM y]
        change ⟪(x₂ : H₂), D ⟨π₁ (↑(star a) : A) (y : H₁), impl.rep_mem_domain (star a) y⟩⟫_ℂ -
            ⟪(x₂ : H₂), π₂ (δ (star a)) (impl.intertwiner y)⟫_ℂ =
          ⟪(Dadj x₂ : H₁),
              ((⟨π₁ (↑(star a) : A) (y : H₁),
                impl.rep_mem_domain (star a) y⟩ : D.domain) : H₁)⟫_ℂ -
            ⟪(x₂ : H₂), π₂ (δ (star a)) (impl.intertwiner y)⟫_ℂ
        rw [LinearPMap.adjoint_isFormalAdjoint hdenseD x₂
          ⟨π₁ (↑(star a) : A) (y : H₁), impl.rep_mem_domain (star a) y⟩]
      rw [heq]
      exact ((innerSL ℂ (Dadj x₂ : H₁)).comp
        ((π₁ (↑(star a) : A)).comp (Submodule.subtypeL D.domain))).continuous.sub
        ((innerSL ℂ (x₂ : H₂)).comp
          ((π₂ (δ (star a))).comp (iCLM.comp (Submodule.subtypeL D.domain)))).continuous
    have heq2 : ((innerₛₗ ℂ (π₂ (a : A) (x₂ : H₂))).comp D.toFun) =
        fun y : D.domain ↦ ⟪(x₂ : H₂), π₂ (↑(star a) : A) (D y)⟫_ℂ := by
      funext y
      simp only [LinearMap.comp_apply, LinearPMap.toFun_eq_coe, innerₛₗ_apply_apply]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, ← StarMemClass.coe_star]
    rw [heq2]
    exact hcont1
  have hdom : ∀ z : dirac.domain, diagonalRep π₁ π₂ (a : A) z ∈ dirac.domain := fun z ↦ by
    have hz := (impl.mem_offDiagDirac_domain_iff (z : GradedHilbertSpace H₁ H₂)).mp z.2
    rw [impl.mem_offDiagDirac_domain_iff, diagonalRep_apply]
    exact ⟨impl.rep_mem_domain a ⟨z.1.fst, hz.1⟩, hrep2 ⟨z.1.snd, hz.2⟩⟩
  let K : GradedHilbertSpace H₁ H₂ →L[ℂ] GradedHilbertSpace H₁ H₂ :=
    { toLinearMap :=
        { toFun z := WithLp.toLp 2
            (-((ContinuousLinearMap.adjoint iCLM).comp
              (ContinuousLinearMap.adjoint (π₂ (δ (star a))))) z.snd,
             (π₂ (δ a)).comp iCLM z.fst)
          map_add' z w := (WithLp.ext_iff 2).2 (Prod.ext (by simp; abel) (by simp))
          map_smul' c z := (WithLp.ext_iff 2).2
            (Prod.ext (by simp [map_smul]) (by simp [map_smul])) }
      cont := by fun_prop }
  refine ⟨hdom, ‖K‖, norm_nonneg K, fun z ↦ ?_⟩
  have hdiff : dirac ⟨diagonalRep π₁ π₂ (a : A) z, hdom z⟩ -
      diagonalRep π₁ π₂ (a : A) (dirac z) = K (z : GradedHilbertSpace H₁ H₂) := by
    have hz := (impl.mem_offDiagDirac_domain_iff (z : GradedHilbertSpace H₁ H₂)).mp z.2
    refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
    · apply ext_inner_right ℂ fun y₁ ↦ ?_
      have hsub : (D.domain : Set H₁) ⊆ {y : H₁ |
          ⟪(dirac ⟨diagonalRep π₁ π₂ (a : A) z, hdom z⟩ -
            diagonalRep π₁ π₂ (a : A) (dirac z)).fst, y⟫_ℂ =
          ⟪(K (z : GradedHilbertSpace H₁ H₂)).fst, y⟫_ℂ} := by
        intro y hy
        let yd : D.domain := ⟨y, hy⟩
        simp only [Set.mem_ofPred_eq, dirac, DerivationImplementation.offDiagDirac_apply,
          diagonalRep_apply, WithLp.fst, WithLp.snd, WithLp.ofLp_sub, Prod.fst_sub,
          WithLp.ofLp_toLp, inner_sub_left, K, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk]
        have hleft : ⟪(Dadj ⟨π₂ (a : A) z.1.snd, hrep2 ⟨z.1.snd, hz.2⟩⟩ : H₁), (yd : H₁)⟫_ℂ =
            ⟪(z.1.snd : H₂), π₂ (↑(star a) : A) (D yd)⟫_ℂ := by
          rw [LinearPMap.adjoint_isFormalAdjoint hdenseD
              ⟨π₂ (a : A) z.1.snd, hrep2 ⟨z.1.snd, hz.2⟩⟩ yd,
            ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            ← map_star, ← StarMemClass.coe_star]
        have hright : ⟪π₁ (a : A) (Dadj ⟨z.1.snd, hz.2⟩ : H₁), (yd : H₁)⟫_ℂ =
            ⟪(z.1.snd : H₂),
              D ⟨π₁ (↑(star a) : A) (yd : H₁), impl.rep_mem_domain (star a) yd⟩⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            ← map_star, ← StarMemClass.coe_star]
          exact LinearPMap.adjoint_isFormalAdjoint hdenseD ⟨z.1.snd, hz.2⟩
            ⟨π₁ (↑(star a) : A) (yd : H₁), impl.rep_mem_domain (star a) yd⟩
        dsimp only [Dadj, yd, WithLp.fst, WithLp.snd] at hleft hright
        rw [hleft, hright]
        have hcomm := impl.commutator_eq (star a) yd
        have hD : D ⟨π₁ (↑(star a) : A) y, impl.rep_mem_domain (star a) yd⟩ =
            π₂ (↑(star a) : A) (D ⟨y, hy⟩) + π₂ (δ (star a)) (impl.intertwiner yd) :=
          (sub_eq_iff_eq_add.mp hcomm).trans (add_comm _ _)
        have hhi : impl.intertwiner yd = iCLM y := (hiCLM yd).symm
        rw [hD, hhi, inner_add_right, sub_add_eq_sub_sub, sub_self, zero_sub, inner_neg_left,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
          ContinuousLinearMap.adjoint_inner_left]
      have hclosed : _root_.IsClosed {y : H₁ |
          ⟪(dirac ⟨diagonalRep π₁ π₂ (a : A) z, hdom z⟩ -
            diagonalRep π₁ π₂ (a : A) (dirac z)).fst, y⟫_ℂ =
          ⟪(K (z : GradedHilbertSpace H₁ H₂)).fst, y⟫_ℂ} :=
        isClosed_eq ((innerSL ℂ _).continuous) ((innerSL ℂ _).continuous)
      exact closure_minimal hsub hclosed (hdenseD y₁)
    · simp only [dirac, DerivationImplementation.offDiagDirac_apply, diagonalRep_apply,
        WithLp.ofLp_sub, Prod.snd_sub, WithLp.ofLp_toLp, K, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply]
      rw [hiCLM ⟨z.1.fst, hz.1⟩]
      exact impl.commutator_eq a ⟨z.1.fst, hz.1⟩
  rw [hdiff]
  exact K.le_opNorm (z : GradedHilbertSpace H₁ H₂)

/-- Construct a compact even spectral triple `(𝒜, H₁ ⊕₂ H₂, 𝒟, Γ)` from any self-adjoint Dirac
operator `𝒟` with compact resolvent and Lipschitz representation `diagonalRep π₁ π₂`. -/
noncomputable def DerivationImplementation.evenSpectralTriple
    (dirac : GradedHilbertSpace H₁ H₂ →ₗ.[ℂ] GradedHilbertSpace H₁ H₂)
    (hsa : IsSelfAdjoint dirac)
    (hcomp : dirac.HasCompactResolvent)
    (hflip : ∀ z : dirac.domain,
      ∃ hΓ : chiralityGrading H₁ H₂ (z : GradedHilbertSpace H₁ H₂) ∈ dirac.domain,
        dirac ⟨chiralityGrading H₁ H₂ (z : GradedHilbertSpace H₁ H₂), hΓ⟩ =
          -chiralityGrading H₁ H₂ (dirac z))
    (hrep_lip : ∀ a : 𝒜, dirac.IsOperatorLipschitz (diagonalRep π₁ π₂ (a : A))) :
    TauCeti.EvenSpectralTriple 𝒜 (GradedHilbertSpace H₁ H₂) where
  rep := (diagonalRep π₁ π₂).toNonUnitalStarAlgHom.comp 𝒜.subtype.toNonUnitalStarAlgHom
  dirac := dirac
  isSelfAdjoint_dirac := hsa
  isOperatorLipschitz_rep a := hrep_lip a
  isCompactOperator_rep_mul_resolvent a {_z} hz :=
    (hcomp.isCompactOperator_resolvent (hsa.mem_resolventSet_of_im_ne_zero hz)).mul_left _
  grading := chiralityGrading H₁ H₂
  isSelfAdjoint_grading := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply,
      WithLp.prod_inner_apply]
    simp only [chiralityGrading_apply, WithLp.ofLp_toLp, inner_neg_left, inner_neg_right]
    rfl
  grading_mul_grading := ContinuousLinearMap.ext fun z ↦
    (WithLp.ext_iff 2).2 (Prod.ext rfl (neg_neg z.snd))
  commute_grading_rep a := ContinuousLinearMap.ext fun z ↦
    (WithLp.ext_iff 2).2 (Prod.ext rfl (map_neg (π₂ (a : A)) z.snd).symm)
  grading_mem_domain z := (hflip z).choose
  dirac_grading z := (hflip z).choose_spec

/-- Representation of `DerivationImplementation.evenSpectralTriple` is the restriction of
`diagonalRep π₁ π₂` to `𝒜`. -/
@[simp]
theorem DerivationImplementation.evenSpectralTriple_rep
    (dirac : GradedHilbertSpace H₁ H₂ →ₗ.[ℂ] GradedHilbertSpace H₁ H₂)
    (hsa : IsSelfAdjoint dirac) (hcomp : dirac.HasCompactResolvent)
    (hflip : ∀ z : dirac.domain,
      ∃ hΓ : chiralityGrading H₁ H₂ (z : GradedHilbertSpace H₁ H₂) ∈ dirac.domain,
        dirac ⟨chiralityGrading H₁ H₂ (z : GradedHilbertSpace H₁ H₂), hΓ⟩ =
          -chiralityGrading H₁ H₂ (dirac z))
    (hrep_lip : ∀ a : 𝒜, dirac.IsOperatorLipschitz (diagonalRep π₁ π₂ (a : A))) :
    (DerivationImplementation.evenSpectralTriple (𝒜 := 𝒜) (π₁ := π₁) (π₂ := π₂)
        dirac hsa hcomp hflip hrep_lip).rep =
      (diagonalRep π₁ π₂).toNonUnitalStarAlgHom.comp 𝒜.subtype.toNonUnitalStarAlgHom := by
  rfl

/-- Dirac operator of `DerivationImplementation.evenSpectralTriple` is `dirac`. -/
@[simp]
theorem DerivationImplementation.evenSpectralTriple_dirac
    (dirac : GradedHilbertSpace H₁ H₂ →ₗ.[ℂ] GradedHilbertSpace H₁ H₂)
    (hsa : IsSelfAdjoint dirac) (hcomp : dirac.HasCompactResolvent)
    (hflip : ∀ z : dirac.domain,
      ∃ hΓ : chiralityGrading H₁ H₂ (z : GradedHilbertSpace H₁ H₂) ∈ dirac.domain,
        dirac ⟨chiralityGrading H₁ H₂ (z : GradedHilbertSpace H₁ H₂), hΓ⟩ =
          -chiralityGrading H₁ H₂ (dirac z))
    (hrep_lip : ∀ a : 𝒜, dirac.IsOperatorLipschitz (diagonalRep π₁ π₂ (a : A))) :
    (DerivationImplementation.evenSpectralTriple (𝒜 := 𝒜) (π₁ := π₁) (π₂ := π₂)
        dirac hsa hcomp hflip hrep_lip).dirac = dirac := by
  rfl

/-- Grading operator of `DerivationImplementation.evenSpectralTriple` is `chiralityGrading`. -/
@[simp]
theorem DerivationImplementation.evenSpectralTriple_grading
    (dirac : GradedHilbertSpace H₁ H₂ →ₗ.[ℂ] GradedHilbertSpace H₁ H₂)
    (hsa : IsSelfAdjoint dirac) (hcomp : dirac.HasCompactResolvent)
    (hflip : ∀ z : dirac.domain,
      ∃ hΓ : chiralityGrading H₁ H₂ (z : GradedHilbertSpace H₁ H₂) ∈ dirac.domain,
        dirac ⟨chiralityGrading H₁ H₂ (z : GradedHilbertSpace H₁ H₂), hΓ⟩ =
          -chiralityGrading H₁ H₂ (dirac z))
    (hrep_lip : ∀ a : 𝒜, dirac.IsOperatorLipschitz (diagonalRep π₁ π₂ (a : A))) :
    (DerivationImplementation.evenSpectralTriple (𝒜 := 𝒜) (π₁ := π₁) (π₂ := π₂)
        dirac hsa hcomp hflip hrep_lip).grading = chiralityGrading H₁ H₂ := by
  rfl

/-- **Even spectral triple from a derivation implementation** (Section 2, lines 178–190): if the
intertwiner `i` is bounded and `impl.offDiagDirac` is self-adjoint with compact parametrices, then
`(𝒜, H₁ ⊕₂ H₂, 𝒟, Γ)` is a compact even spectral triple over `𝒜`. -/
noncomputable def DerivationImplementation.evenSpectralTriple_of_hasCompactParametrices
    (impl : DerivationImplementation A 𝒜 δ π₁ π₂)
    (hi : impl.HasBoundedIntertwiner)
    (hsa : IsSelfAdjoint impl.offDiagDirac)
    (hcp : HasCompactParametrices impl.offDiagDirac) :
    TauCeti.EvenSpectralTriple 𝒜 (GradedHilbertSpace H₁ H₂) :=
  DerivationImplementation.evenSpectralTriple impl.offDiagDirac hsa
    (HasCompactParametrices.hasCompactResolvent hsa hcp)
    impl.chiralityGrading_mem_and_anticommute
    (impl.isOperatorLipschitz_offDiagDirac hi)

end EvenSpectralTripleConstruction

section GNSImplementation

variable {A : Type*} [CStarAlgebra A] [PartialOrder A]

/-- Faithfulness of a positive linear functional `τ : A →ₚ[ℂ] ℂ`: `τ (star a * a) = 0 → a = 0`. -/
def IsFaithfulPositiveFunctional (τ : A →ₚ[ℂ] ℂ) : Prop :=
  ∀ a : A, τ (star a * a) = 0 → a = 0

/-- Definitional characterization of `IsFaithfulPositiveFunctional`. -/
theorem isFaithfulPositiveFunctional_def (τ : A →ₚ[ℂ] ℂ) :
    IsFaithfulPositiveFunctional τ ↔ ∀ a : A, τ (star a * a) = 0 → a = 0 := by
  rfl

/-- If `τ` is faithful, the canonical GNS map `τ.toGNS : A →L[ℂ] τ.GNS` is injective. -/
theorem injective_gnsEmbedding [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ}
    (hτ : IsFaithfulPositiveFunctional τ) :
    Function.Injective τ.toGNS := by
  intro a b hab
  have hsub_coe : (τ.toPreGNS (a - b) : τ.GNS) = 0 := by
    rw [map_sub, UniformSpace.Completion.coe_sub, sub_eq_zero]
    simpa [PositiveLinearMap.toGNS_apply] using hab
  have hnorm0 : ‖τ.toPreGNS (a - b)‖ = 0 := by
    rw [← UniformSpace.Completion.norm_coe, hsub_coe, norm_zero]
  have hsq : ((‖τ.toPreGNS (a - b)‖ : ℂ) ^ 2) = 0 := by
    rw [hnorm0]
    norm_num
  rw [τ.preGNS_norm_sq, τ.ofPreGNS_toPreGNS] at hsq
  exact sub_eq_zero.mp (hτ (a - b) hsq)

/-- **GNS Implementation of a Derivation** (Section 2, lines 191–208): given two faithful positive
linear functionals `τ₁, τ₂` on a `C⋆`-algebra `A`, a dense `⋆`-subalgebra `𝒜 ⊆ A`, and a
derivation `δ : 𝒜 → A`, the canonical embeddings `φᵢ : A → τᵢ.GNS` induce a derivation
implementation between `τ₁.GNS` and `τ₂.GNS` with domain `φ₁(𝒜)`, `D(φ₁(b)) = φ₂(δ(b))`, and
intertwiner `i(φ₁(b)) = φ₂(b)`. -/
noncomputable def DerivationImplementation.ofGNS [StarOrderedRing A]
    (τ₁ τ₂ : A →ₚ[ℂ] ℂ)
    (hτ₁ : IsFaithfulPositiveFunctional τ₁)
    (𝒜 : StarSubalgebra ℂ A) (h𝒜 : Dense (𝒜 : Set A))
    (δ : 𝒜 →ₗ[ℂ] A) (hδ : IsStarSubalgebraDerivation 𝒜 δ) :
    DerivationImplementation A 𝒜 δ τ₁.gnsStarAlgHom τ₂.gnsStarAlgHom := by
  let emb₁ : A →L[ℂ] τ₁.GNS := τ₁.toGNS
  let emb₂ : A →L[ℂ] τ₂.GNS := τ₂.toGNS
  have hemb₁_inj : Function.Injective emb₁ := injective_gnsEmbedding hτ₁
  let dom : Submodule ℂ τ₁.GNS := Submodule.map emb₁.toLinearMap 𝒜.toSubmodule
  have hmem_iff (x : τ₁.GNS) : x ∈ dom ↔ ∃ b : 𝒜, emb₁ (b : A) = x := by
    simp only [dom, Submodule.mem_map, ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ ⟨⟨a, ha⟩, hax⟩, fun ⟨b, hbx⟩ ↦ ⟨b, b.2, hbx⟩⟩
  let hlin_equiv : 𝒜 ≃ₗ[ℂ] dom :=
    { toFun b := ⟨emb₁ (b : A), (hmem_iff _).mpr ⟨b, rfl⟩⟩
      invFun x := ((hmem_iff x.1).mp x.2).choose
      left_inv b := by
        have hb : emb₁ (b : A) ∈ dom := (hmem_iff _).mpr ⟨b, rfl⟩
        exact Subtype.ext (hemb₁_inj ((hmem_iff _).mp hb).choose_spec)
      right_inv x := Subtype.ext (((hmem_iff x.1).mp x.2).choose_spec)
      map_add' a b := Subtype.ext (emb₁.map_add a b)
      map_smul' c a := Subtype.ext (emb₁.map_smul c a) }
  have hlin_equiv_apply (b : 𝒜) : (hlin_equiv b : τ₁.GNS) = emb₁ (b : A) := rfl
  have hrep_mem (a : 𝒜) (x : dom) : τ₁.gnsStarAlgHom (a : A) (x : τ₁.GNS) ∈ dom := by
    obtain ⟨b, hb⟩ := (hmem_iff x.1).mp x.2
    rw [← hb]
    refine (hmem_iff _).mpr ⟨a * b, ?_⟩
    simp [emb₁, PositiveLinearMap.toGNS_apply, PositiveLinearMap.leftMulMapPreGNS_apply]
  refine
    { domain := dom
      dense_domain := by
        have him : (dom : Set τ₁.GNS) = emb₁ '' (𝒜 : Set A) := by
          ext x
          rw [SetLike.mem_coe, hmem_iff]
          exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, b.2, hb⟩, fun ⟨a, ha, ha_eq⟩ ↦ ⟨⟨a, ha⟩, ha_eq⟩⟩
        rw [him]
        exact DenseRange.dense_image τ₁.denseRange_toGNS emb₁.continuous h𝒜
      op := emb₂.toLinearMap.comp (δ.comp hlin_equiv.symm.toLinearMap)
      intertwiner := emb₂.toLinearMap.comp
        (𝒜.subtype.toLinearMap.comp hlin_equiv.symm.toLinearMap)
      rep_mem_domain := hrep_mem
      intertwiner_rep := fun a x ↦ by
        obtain ⟨b, hb⟩ := (hmem_iff x.1).mp x.2
        have hx : hlin_equiv.symm x = b :=
          hlin_equiv.symm_apply_eq.mpr (Subtype.ext (by rw [hlin_equiv_apply, hb]))
        have hax_eq : (⟨τ₁.gnsStarAlgHom (a : A) (x : τ₁.GNS), hrep_mem a x⟩ : dom) =
            hlin_equiv (a * b) := by
          apply Subtype.ext
          rw [hlin_equiv_apply]
          change τ₁.gnsStarAlgHom (a : A) (x : τ₁.GNS) = emb₁ ((a * b : 𝒜) : A)
          rw [← hb]
          simp [emb₁, PositiveLinearMap.toGNS_apply, PositiveLinearMap.leftMulMapPreGNS_apply]
        have hax : hlin_equiv.symm ⟨τ₁.gnsStarAlgHom (a : A) (x : τ₁.GNS), hrep_mem a x⟩ = a * b :=
          hlin_equiv.symm_apply_eq.mpr hax_eq
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hax, hx,
          ContinuousLinearMap.coe_coe]
        simp [emb₂, PositiveLinearMap.toGNS_apply, PositiveLinearMap.leftMulMapPreGNS_apply]
      commutator_eq := fun a x ↦ by
        obtain ⟨b, hb⟩ := (hmem_iff x.1).mp x.2
        have hx : hlin_equiv.symm x = b :=
          hlin_equiv.symm_apply_eq.mpr (Subtype.ext (by rw [hlin_equiv_apply, hb]))
        have hax_eq : (⟨τ₁.gnsStarAlgHom (a : A) (x : τ₁.GNS), hrep_mem a x⟩ : dom) =
            hlin_equiv (a * b) := by
          apply Subtype.ext
          rw [hlin_equiv_apply]
          change τ₁.gnsStarAlgHom (a : A) (x : τ₁.GNS) = emb₁ ((a * b : 𝒜) : A)
          rw [← hb]
          simp [emb₁, PositiveLinearMap.toGNS_apply, PositiveLinearMap.leftMulMapPreGNS_apply]
        have hax : hlin_equiv.symm ⟨τ₁.gnsStarAlgHom (a : A) (x : τ₁.GNS), hrep_mem a x⟩ = a * b :=
          hlin_equiv.symm_apply_eq.mpr hax_eq
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hax, hx, hδ a b, map_add,
          ContinuousLinearMap.coe_coe]
        have hmul1 : τ₂.gnsStarAlgHom (a : A) (emb₂ (δ b)) = emb₂ ((a : A) * δ b) := by
          simp [emb₂, PositiveLinearMap.toGNS_apply, PositiveLinearMap.leftMulMapPreGNS_apply]
        have hmul2 : τ₂.gnsStarAlgHom (δ a) (emb₂ (b : A)) = emb₂ (δ a * (b : A)) := by
          simp [emb₂, PositiveLinearMap.toGNS_apply, PositiveLinearMap.leftMulMapPreGNS_apply]
        change emb₂ (δ a * (b : A)) + emb₂ ((a : A) * δ b) -
            τ₂.gnsStarAlgHom (a : A) (emb₂ (δ b)) =
          τ₂.gnsStarAlgHom (δ a) (emb₂ (b : A))
        rw [hmul1, hmul2, add_sub_cancel_right] }

/-- Domain of `DerivationImplementation.ofGNS` is
`Submodule.map τ₁.toGNS.toLinearMap 𝒜.toSubmodule`. -/
@[simp]
theorem DerivationImplementation.ofGNS_domain [StarOrderedRing A]
    (τ₁ τ₂ : A →ₚ[ℂ] ℂ) (hτ₁ : IsFaithfulPositiveFunctional τ₁)
    (𝒜 : StarSubalgebra ℂ A) (h𝒜 : Dense (𝒜 : Set A))
    (δ : 𝒜 →ₗ[ℂ] A) (hδ : IsStarSubalgebraDerivation 𝒜 δ) :
    (DerivationImplementation.ofGNS τ₁ τ₂ hτ₁ 𝒜 h𝒜 δ hδ).domain =
      Submodule.map τ₁.toGNS.toLinearMap 𝒜.toSubmodule := by
  rfl

/-- Evaluation of `DerivationImplementation.ofGNS`'s operator on `τ₁.toGNS b`. -/
theorem DerivationImplementation.ofGNS_op_apply [StarOrderedRing A]
    (τ₁ τ₂ : A →ₚ[ℂ] ℂ) (hτ₁ : IsFaithfulPositiveFunctional τ₁)
    (𝒜 : StarSubalgebra ℂ A) (h𝒜 : Dense (𝒜 : Set A))
    (δ : 𝒜 →ₗ[ℂ] A) (hδ : IsStarSubalgebraDerivation 𝒜 δ)
    (b : 𝒜)
    (hb : τ₁.toGNS (b : A) ∈ (DerivationImplementation.ofGNS τ₁ τ₂ hτ₁ 𝒜 h𝒜 δ hδ).domain) :
    (DerivationImplementation.ofGNS τ₁ τ₂ hτ₁ 𝒜 h𝒜 δ hδ).op ⟨τ₁.toGNS (b : A), hb⟩ =
      τ₂.toGNS (δ b) := by
  classical
  have hinj := injective_gnsEmbedding hτ₁
  change τ₂.toGNS (δ _) = τ₂.toGNS (δ b)
  congr 2
  apply Subtype.ext
  exact hinj (Classical.choose_spec (p := fun b' : 𝒜 ↦ τ₁.toGNS (b' : A) = τ₁.toGNS (b : A))
    ⟨b, rfl⟩)

/-- Evaluation of `DerivationImplementation.ofGNS`'s intertwiner on `τ₁.toGNS b`. -/
theorem DerivationImplementation.ofGNS_intertwiner_apply [StarOrderedRing A]
    (τ₁ τ₂ : A →ₚ[ℂ] ℂ) (hτ₁ : IsFaithfulPositiveFunctional τ₁)
    (𝒜 : StarSubalgebra ℂ A) (h𝒜 : Dense (𝒜 : Set A))
    (δ : 𝒜 →ₗ[ℂ] A) (hδ : IsStarSubalgebraDerivation 𝒜 δ)
    (b : 𝒜)
    (hb : τ₁.toGNS (b : A) ∈ (DerivationImplementation.ofGNS τ₁ τ₂ hτ₁ 𝒜 h𝒜 δ hδ).domain) :
    (DerivationImplementation.ofGNS τ₁ τ₂ hτ₁ 𝒜 h𝒜 δ hδ).intertwiner ⟨τ₁.toGNS (b : A), hb⟩ =
      τ₂.toGNS (b : A) := by
  classical
  have hinj := injective_gnsEmbedding hτ₁
  change τ₂.toGNS (𝒜.subtype _) = τ₂.toGNS (b : A)
  congr 1
  exact hinj (Classical.choose_spec (p := fun b' : 𝒜 ↦ τ₁.toGNS (b' : A) = τ₁.toGNS (b : A))
    ⟨b, rfl⟩)

end GNSImplementation

end Papers.arxiv_2301_08655
