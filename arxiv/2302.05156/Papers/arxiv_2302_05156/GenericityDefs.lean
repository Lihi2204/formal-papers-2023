module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achim Ilchmann, Jonas Kirchhoff, Manuel
   Schaller, "Port-Hamiltonian descriptor systems are relative generically controllable and
   stabilizable", arXiv:2302.05156, https://arxiv.org/abs/2302.05156v2, DOI:
   https://doi.org/10.1007/s00498-024-00392-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Genericity, Relative Genericity, and Matrix Minor Definitions

This module defines the topological, measure-theoretic, algebraic, and relative genericity notions
and order-`d` matrix minors studied in Subsection 2.3 and Section 3 of `arXiv:2302.05156v2`
(Ilchmann, Kirchhoff, and Schaller, *Port-Hamiltonian descriptor systems are relative generically
controllable and stabilizable*).

## Main declarations

* `Papers.arxiv_2302_05156.IsTopoGeneric`, `IsMeasureGeneric`: topological (residual-superset)
  and measure-theoretic (conull) genericity.
* `Papers.arxiv_2302_05156.IsAlgebraicSet`, `IsZariskiOpen`, `IsGeneric`: real algebraic sets,
  Zariski-open sets, and Wonham genericity in `ℝⁿ`.
* `Papers.arxiv_2302_05156.IsRelDense`, `IsRelZariskiOpen`, `IsRelGeneric`,
  `IsRelGenericComplex`: Kirchhoff-Ilchmann relative genericity in `ℝⁿ` and `ℂⁿ`.
* `Papers.arxiv_2302_05156.IsAlgebraicSetVS`, `IsZariskiOpenVS`, `IsGenericVS`,
  `IsRelGenericVS`: coordinate-free real-vector-space genericity and relative genericity.
* `Papers.arxiv_2302_05156.matrixMinor`: order-`d` minor of an `ℓ × n` matrix.

## Source correspondence

* Subsection 2.3 (`def:gen_topo`, measure-theoretic genericity, `def:gen`, `def:rel_gen`,
  `def:complex`)
* Section 3 (`def:minor`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_05156

open Matrix MeasureTheory Topology

/-! ### Genericity and Relative Genericity (Subsection 2.3) -/

/-- Topological genericity (`def:gen_topo`): a subset `S` of a topological space `X` is generic if
it contains the countable intersection of a family of open dense subsets of `X`. -/
def IsTopoGeneric {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ O : ℕ → Set X, (∀ k : ℕ, IsOpen (O k) ∧ Dense (O k)) ∧ (⋂ k : ℕ, O k) ⊆ S

theorem isTopoGeneric_def {X : Type*} [TopologicalSpace X] (S : Set X) :
    IsTopoGeneric S =
      (∃ O : ℕ → Set X, (∀ k : ℕ, IsOpen (O k) ∧ Dense (O k)) ∧ (⋂ k : ℕ, O k) ⊆ S) := by
  rfl

@[simp]
lemma isTopoGeneric_iff {X : Type*} [TopologicalSpace X] {S : Set X} :
    IsTopoGeneric S ↔
      ∃ O : ℕ → Set X, (∀ k : ℕ, IsOpen (O k) ∧ Dense (O k)) ∧ (⋂ k : ℕ, O k) ⊆ S := by
  rfl

/-- Measure-theoretic genericity: a subset `S` of a measure space `(X, μ)` is `μ`-generic
(`μ`-conull) if `Sᶜ` is measurable and `μ(Sᶜ) = 0`. -/
def IsMeasureGeneric {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X) : Prop :=
  MeasurableSet Sᶜ ∧ μ Sᶜ = 0

theorem isMeasureGeneric_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X) :
    IsMeasureGeneric μ S = (MeasurableSet Sᶜ ∧ μ Sᶜ = 0) := by
  rfl

@[simp]
lemma isMeasureGeneric_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X} :
    IsMeasureGeneric μ S ↔ MeasurableSet Sᶜ ∧ μ Sᶜ = 0 := by
  rfl

/-- Real algebraic set in `ℝⁿ` (`def:gen`): the common zero locus of finitely many real
multivariate polynomials in `n` indeterminates. -/
def IsAlgebraicSet {n : ℕ} (V : Set (Fin n → ℝ)) : Prop :=
  ∃ (k : ℕ) (p : Fin k → MvPolynomial (Fin n) ℝ),
    V = ⋂ i : Fin k, { x : Fin n → ℝ | MvPolynomial.eval x (p i) = 0 }

theorem isAlgebraicSet_def {n : ℕ} (V : Set (Fin n → ℝ)) :
    IsAlgebraicSet V =
      ∃ (k : ℕ) (p : Fin k → MvPolynomial (Fin n) ℝ),
        V = ⋂ i : Fin k, { x : Fin n → ℝ | MvPolynomial.eval x (p i) = 0 } := by
  rfl

@[simp]
lemma isAlgebraicSet_iff {n : ℕ} {V : Set (Fin n → ℝ)} :
    IsAlgebraicSet V ↔
      ∃ (k : ℕ) (p : Fin k → MvPolynomial (Fin n) ℝ),
        V = ⋂ i : Fin k, { x : Fin n → ℝ | MvPolynomial.eval x (p i) = 0 } := by
  rfl

/-- Zariski-open subset of `ℝⁿ`: a set whose complement is an algebraic set. -/
def IsZariskiOpen {n : ℕ} (O : Set (Fin n → ℝ)) : Prop :=
  IsAlgebraicSet Oᶜ

theorem isZariskiOpen_def {n : ℕ} (O : Set (Fin n → ℝ)) :
    IsZariskiOpen O = IsAlgebraicSet Oᶜ := by
  rfl

@[simp]
lemma isZariskiOpen_iff {n : ℕ} {O : Set (Fin n → ℝ)} :
    IsZariskiOpen O ↔ IsAlgebraicSet Oᶜ := by
  rfl

/-- Wonham genericity in `ℝⁿ` (`def:gen`): `S ⊆ ℝⁿ` is generic if `Sᶜ` is contained in a strict
algebraic subset `𝕍 ⊂neq ℝⁿ`. -/
def IsGeneric {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ V : Set (Fin n → ℝ), IsAlgebraicSet V ∧ V ≠ Set.univ ∧ Sᶜ ⊆ V

theorem isGeneric_def {n : ℕ} (S : Set (Fin n → ℝ)) :
    IsGeneric S = (∃ V : Set (Fin n → ℝ), IsAlgebraicSet V ∧ V ≠ Set.univ ∧ Sᶜ ⊆ V) := by
  rfl

@[simp]
lemma isGeneric_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsGeneric S ↔ ∃ V : Set (Fin n → ℝ), IsAlgebraicSet V ∧ V ≠ Set.univ ∧ Sᶜ ⊆ V := by
  rfl

/-- Relative Euclidean density: `A ⊆ X` is relative Euclidean dense in `V ⊆ X` if
`(Subtype.val ⁻¹' A)` is dense in the subspace topology on `V` (`V ⊆ closure (A ∩ V)`). -/
def IsRelDense {X : Type*} [TopologicalSpace X] (A V : Set X) : Prop :=
  Dense ((Subtype.val : V → X) ⁻¹' A)

theorem isRelDense_def {X : Type*} [TopologicalSpace X] (A V : Set X) :
    IsRelDense A V = Dense ((Subtype.val : V → X) ⁻¹' A) := by
  rfl

@[simp]
lemma isRelDense_iff_subset_closure {X : Type*} [TopologicalSpace X] {A V : Set X} :
    IsRelDense A V ↔ V ⊆ closure (A ∩ V) := by
  rw [IsRelDense, dense_iff_closure_eq, Set.ext_iff]
  simp only [Subtype.forall, closure_subtype, Set.mem_univ, iff_true]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hsub : Subtype.val '' ((Subtype.val : V → X) ⁻¹' A) ⊆ A ∩ V := by
      rintro _ ⟨⟨y, hyV⟩, hyA, rfl⟩
      exact ⟨hyA, hyV⟩
    exact closure_mono hsub (h x hx)
  · have hsub : A ∩ V ⊆ Subtype.val '' ((Subtype.val : V → X) ⁻¹' A) := by
      rintro y ⟨hyA, hyV⟩
      exact ⟨⟨y, hyV⟩, hyA, rfl⟩
    exact closure_mono hsub (h hx)

/-- Relative Zariski-open subset of a reference set `V ⊆ ℝⁿ`: `O ⊆ V` of the form `U ∩ V` for some
Zariski-open `U ⊆ ℝⁿ`. -/
def IsRelZariskiOpen {n : ℕ} (O V : Set (Fin n → ℝ)) : Prop :=
  ∃ U : Set (Fin n → ℝ), IsZariskiOpen U ∧ O = U ∩ V

theorem isRelZariskiOpen_def {n : ℕ} (O V : Set (Fin n → ℝ)) :
    IsRelZariskiOpen O V = (∃ U : Set (Fin n → ℝ), IsZariskiOpen U ∧ O = U ∩ V) := by
  rfl

@[simp]
lemma isRelZariskiOpen_iff {n : ℕ} {O V : Set (Fin n → ℝ)} :
    IsRelZariskiOpen O V ↔ ∃ U : Set (Fin n → ℝ), IsZariskiOpen U ∧ O = U ∩ V := by
  rfl

/-- Relative genericity in `ℝⁿ` (`def:rel_gen`): `S ⊆ ℝⁿ` is relative generic in `V ⊆ ℝⁿ` if there
exists an algebraic set `𝕍 ⊆ ℝⁿ` such that `Sᶜ ∩ V ⊆ 𝕍 ∩ V` and `𝕍ᶜ ∩ V` is relative Euclidean
dense in `V`. -/
def IsRelGeneric {n : ℕ} (S V : Set (Fin n → ℝ)) : Prop :=
  ∃ W : Set (Fin n → ℝ), IsAlgebraicSet W ∧ Sᶜ ∩ V ⊆ W ∩ V ∧ IsRelDense (Wᶜ ∩ V) V

theorem isRelGeneric_def {n : ℕ} (S V : Set (Fin n → ℝ)) :
    IsRelGeneric S V =
      (∃ W : Set (Fin n → ℝ), IsAlgebraicSet W ∧ Sᶜ ∩ V ⊆ W ∩ V ∧ IsRelDense (Wᶜ ∩ V) V) := by
  rfl

@[simp]
lemma isRelGeneric_iff {n : ℕ} {S V : Set (Fin n → ℝ)} :
    IsRelGeneric S V ↔
      ∃ W : Set (Fin n → ℝ), IsAlgebraicSet W ∧ Sᶜ ∩ V ⊆ W ∩ V ∧ V ⊆ closure (Wᶜ ∩ V) := by
  simp [IsRelGeneric]

/-- Relative genericity in `ℂⁿ` wrt a real vector space isomorphism `φ : ℂⁿ ≃ₗ[ℝ] ℝ²ⁿ`
(`def:complex`). -/
def IsRelGenericComplex {n : ℕ} (φ : (Fin n → ℂ) ≃ₗ[ℝ] (Fin (2 * n) → ℝ))
    (S V : Set (Fin n → ℂ)) : Prop :=
  IsRelGeneric (φ '' S) (φ '' V)

theorem isRelGenericComplex_def {n : ℕ} (φ : (Fin n → ℂ) ≃ₗ[ℝ] (Fin (2 * n) → ℝ))
    (S V : Set (Fin n → ℂ)) :
    IsRelGenericComplex φ S V = IsRelGeneric (φ '' S) (φ '' V) := by
  rfl

@[simp]
lemma isRelGenericComplex_iff {n : ℕ} (φ : (Fin n → ℂ) ≃ₗ[ℝ] (Fin (2 * n) → ℝ))
    {S V : Set (Fin n → ℂ)} :
    IsRelGenericComplex φ S V ↔ IsRelGeneric (φ '' S) (φ '' V) := by
  rfl

/-- Real algebraic subset of a finite-dimensional real vector space `E`, transported along a real
linear isomorphism `φ : E ≃ₗ[ℝ] ℝⁿ` (proved independent of `φ` in `Genericity.lean`). -/
def IsAlgebraicSetVS {E : Type*} [AddCommGroup E] [Module ℝ E] (V : Set E) : Prop :=
  ∃ (n : ℕ) (φ : E ≃ₗ[ℝ] (Fin n → ℝ)), IsAlgebraicSet (φ '' V)

theorem isAlgebraicSetVS_def {E : Type*} [AddCommGroup E] [Module ℝ E] (V : Set E) :
    IsAlgebraicSetVS V = ∃ (n : ℕ) (φ : E ≃ₗ[ℝ] (Fin n → ℝ)), IsAlgebraicSet (φ '' V) := by
  rfl

@[simp]
lemma isAlgebraicSetVS_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {V : Set E} :
    IsAlgebraicSetVS V ↔ ∃ (n : ℕ) (φ : E ≃ₗ[ℝ] (Fin n → ℝ)), IsAlgebraicSet (φ '' V) := by
  rfl

/-- Real Zariski-open subset of a finite-dimensional real vector space `E`. -/
def IsZariskiOpenVS {E : Type*} [AddCommGroup E] [Module ℝ E] (O : Set E) : Prop :=
  IsAlgebraicSetVS Oᶜ

theorem isZariskiOpenVS_def {E : Type*} [AddCommGroup E] [Module ℝ E] (O : Set E) :
    IsZariskiOpenVS O = IsAlgebraicSetVS Oᶜ := by
  rfl

@[simp]
lemma isZariskiOpenVS_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {O : Set E} :
    IsZariskiOpenVS O ↔ IsAlgebraicSetVS Oᶜ := by
  rfl

/-- Wonham genericity in a finite-dimensional real vector space `E`, transported along a real
linear isomorphism `φ : E ≃ₗ[ℝ] ℝⁿ`. -/
def IsGenericVS {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) : Prop :=
  ∃ (n : ℕ) (φ : E ≃ₗ[ℝ] (Fin n → ℝ)), IsGeneric (φ '' S)

theorem isGenericVS_def {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) :
    IsGenericVS S = ∃ (n : ℕ) (φ : E ≃ₗ[ℝ] (Fin n → ℝ)), IsGeneric (φ '' S) := by
  rfl

@[simp]
lemma isGenericVS_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} :
    IsGenericVS S ↔ ∃ (n : ℕ) (φ : E ≃ₗ[ℝ] (Fin n → ℝ)), IsGeneric (φ '' S) := by
  rfl

/-- Relative genericity in a finite-dimensional real vector space `E` (unifying `ℝⁿ`, `ℂⁿ`, and
finite products of real/complex matrix spaces as in `def:rel_gen` and `def:complex`). -/
def IsRelGenericVS {E : Type*} [AddCommGroup E] [Module ℝ E] (S V : Set E) : Prop :=
  ∃ (n : ℕ) (φ : E ≃ₗ[ℝ] (Fin n → ℝ)), IsRelGeneric (φ '' S) (φ '' V)

theorem isRelGenericVS_def {E : Type*} [AddCommGroup E] [Module ℝ E] (S V : Set E) :
    IsRelGenericVS S V = ∃ (n : ℕ) (φ : E ≃ₗ[ℝ] (Fin n → ℝ)), IsRelGeneric (φ '' S) (φ '' V) := by
  rfl

@[simp]
lemma isRelGenericVS_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {S V : Set E} :
    IsRelGenericVS S V ↔ ∃ (n : ℕ) (φ : E ≃ₗ[ℝ] (Fin n → ℝ)), IsRelGeneric (φ '' S) (φ '' V) := by
  rfl

/-! ### Matrix Minors (Section 3, Definition 3.1) -/

/-- Minor `M_{σ, π}(A) = det [A_{σ(i), π(j)}]_{i, j}` of order `d` of an `ℓ × n` matrix `A` over a
commutative ring `R`, indexed by strictly increasing embeddings `σ : Fin d ↪o Fin ℓ` and
`π : Fin d ↪o Fin n` (`def:minor`; for `d = 0`, `det` of a `0 × 0` matrix is `1`). -/
def matrixMinor {R : Type*} [CommRing R] {d ℓ n : ℕ}
    (σ : Fin d ↪o Fin ℓ) (π : Fin d ↪o Fin n) (A : Matrix (Fin ℓ) (Fin n) R) : R :=
  (A.submatrix σ π).det

theorem matrixMinor_def {R : Type*} [CommRing R] {d ℓ n : ℕ}
    (σ : Fin d ↪o Fin ℓ) (π : Fin d ↪o Fin n) (A : Matrix (Fin ℓ) (Fin n) R) :
    matrixMinor σ π A = (A.submatrix σ π).det := by
  rfl

@[simp]
lemma matrixMinor_zero {R : Type*} [CommRing R] {ℓ n : ℕ}
    (σ : Fin 0 ↪o Fin ℓ) (π : Fin 0 ↪o Fin n) (A : Matrix (Fin ℓ) (Fin n) R) :
    matrixMinor σ π A = 1 := by
  simp [matrixMinor]

@[simp]
lemma matrixMinor_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {d ℓ n : ℕ}
    (σ : Fin d ↪o Fin ℓ) (π : Fin d ↪o Fin n) (A : Matrix (Fin ℓ) (Fin n) R) :
    matrixMinor σ π (A.map f) = f (matrixMinor σ π A) := by
  have hsub : (A.map f).submatrix σ π = f.mapMatrix (A.submatrix σ π) := by
    ext i j
    rfl
  rw [matrixMinor, matrixMinor, hsub, RingHom.map_det]

end Papers.arxiv_2302_05156
