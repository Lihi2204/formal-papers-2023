module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritik Jain, Han-Bom Moon, Peter Wu,
   "Distribution of the number of zeros of polynomials over a finite field", arXiv:2308.14580,
   https://arxiv.org/abs/2308.14580, DOI: https://doi.org/10.2140/involve.2025.18.707. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.RingTheory.MvPolynomial.Box

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Sample spaces, cardinalities, and zero counts (`arXiv:2308.14580`, Section 2)

Foundational polynomial sample-space and zero/root-counting infrastructure for *Distribution of the
number of zeros of polynomials over a finite field* (`arXiv:2308.14580`):
1. Scoped discrete measurable-space and finiteness instances (`FiniteFieldPolyZeros`) for bounded
   partial-degree, bounded total-degree, homogeneous, and univariate polynomial subspaces, as well
   as projective spaces.
2. Canonical linear equivalences, subspace inclusions, and exact cardinalities
   (`restrictDegreeLinearEquiv`, `card_restrictDegree`, `card_restrictTotalDegree`,
   `restrictTotalDegree_le_restrictDegree`, `restrictTotalDegree_fin_one_eq_restrictDegree`,
   `card_homogeneousSubmodule`, `restrictDegreeFinOneLinearEquiv`, `degreeLELinearEquiv`,
   `card_degreeLE`).
3. Canonical zero-counting and root-counting functions (`evalZeroCount` and `rootCount`) with
   bounds, unit-scaling invariance, and univariate correspondence (`evalZeroCount_uniqueAlgEquiv`).

## Main declarations

- `Papers.arxiv_2308_14580.FiniteFieldPolyZeros.instMeasurableSpaceMvPolynomial`,
  `Papers.arxiv_2308_14580.FiniteFieldPolyZeros.instDiscreteMeasurableSpaceMvPolynomial`,
  `Papers.arxiv_2308_14580.FiniteFieldPolyZeros.instMeasurableSpacePolynomial`,
  `Papers.arxiv_2308_14580.FiniteFieldPolyZeros.instDiscreteMeasurableSpacePolynomial`,
  `Papers.arxiv_2308_14580.FiniteFieldPolyZeros.instMeasurableSpaceProjectivization`,
  `Papers.arxiv_2308_14580.FiniteFieldPolyZeros.instDiscreteMeasurableSpaceProjectivization`,
  `Papers.arxiv_2308_14580.FiniteFieldPolyZeros.instFiniteRestrictDegree`,
  `Papers.arxiv_2308_14580.FiniteFieldPolyZeros.instFiniteRestrictTotalDegree`,
  `Papers.arxiv_2308_14580.FiniteFieldPolyZeros.instFiniteHomogeneousSubmodule`,
  `Papers.arxiv_2308_14580.FiniteFieldPolyZeros.instFiniteDegreeLT`,
  `Papers.arxiv_2308_14580.FiniteFieldPolyZeros.instFiniteDegreeLE`
- `Papers.arxiv_2308_14580.restrictDegreeLinearEquiv`,
  `Papers.arxiv_2308_14580.restrictDegreeLinearEquiv_apply`,
  `Papers.arxiv_2308_14580.coe_restrictDegreeLinearEquiv_symm`,
  `Papers.arxiv_2308_14580.coeff_restrictDegreeLinearEquiv_symm`
- `Papers.arxiv_2308_14580.card_restrictDegree`,
  `Papers.arxiv_2308_14580.card_restrictTotalDegree`,
  `Papers.arxiv_2308_14580.restrictTotalDegree_le_restrictDegree`,
  `Papers.arxiv_2308_14580.restrictTotalDegree_fin_one_eq_restrictDegree`,
  `Papers.arxiv_2308_14580.card_homogeneousSubmodule`
- `Papers.arxiv_2308_14580.restrictDegreeFinOneLinearEquiv`,
  `Papers.arxiv_2308_14580.coe_restrictDegreeFinOneLinearEquiv`,
  `Papers.arxiv_2308_14580.restrictDegreeFinOneLinearEquiv_coeff`,
  `Papers.arxiv_2308_14580.coe_restrictDegreeFinOneLinearEquiv_symm`,
  `Papers.arxiv_2308_14580.eval_restrictDegreeFinOneLinearEquiv`
- `Papers.arxiv_2308_14580.degreeLELinearEquiv`,
  `Papers.arxiv_2308_14580.degreeLELinearEquiv_apply`,
  `Papers.arxiv_2308_14580.coeff_degreeLELinearEquiv_symm`,
  `Papers.arxiv_2308_14580.card_degreeLE`
- `Papers.arxiv_2308_14580.evalZeroCount`,
  `Papers.arxiv_2308_14580.evalZeroCount_def`,
  `Papers.arxiv_2308_14580.evalZeroCount_le`,
  `Papers.arxiv_2308_14580.evalZeroCount_eq_card_filter`,
  `Papers.arxiv_2308_14580.evalZeroCount_zero`,
  `Papers.arxiv_2308_14580.evalZeroCount_C_of_ne_zero`,
  `Papers.arxiv_2308_14580.evalZeroCount_eq_of_forall_eval_eq`,
  `Papers.arxiv_2308_14580.evalZeroCount_uniqueAlgEquiv`
- `Papers.arxiv_2308_14580.rootCount`,
  `Papers.arxiv_2308_14580.rootCount_def`,
  `Papers.arxiv_2308_14580.rootCount_le`,
  `Papers.arxiv_2308_14580.rootCount_le_natDegree`,
  `Papers.arxiv_2308_14580.rootCount_zero`,
  `Papers.arxiv_2308_14580.rootCount_C_mul_of_isUnit`

## Source correspondence

`Probability_distribution.tex`:
- `\label{def:multidegree}` (lines 201–205): bounded partial-degree and total-degree polynomial
  spaces `MvPolynomial.restrictDegree`, `MvPolynomial.restrictTotalDegree`, their inclusion and
  univariate coincidence, linear equivalences, and exact cardinalities.
- `\label{def:zero}`, `\label{def:Xnd}` (lines 209–211, 269–271): zero-counting and root-counting
  functions `evalZeroCount` and `rootCount`.
- `\label{que:projective}` (lines 544–552): homogeneous polynomial space cardinality
  `card_homogeneousSubmodule`.

## Formalization Notes

None in the sample-space infrastructure formalized here.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_14580

/-! ### 1. Scoped discrete measurable-space and finiteness instances -/

namespace FiniteFieldPolyZeros

/-- Discrete measurable space on multivariate polynomials. -/
scoped instance instMeasurableSpaceMvPolynomial (σ R : Type*) [CommSemiring R] :
    MeasurableSpace (MvPolynomial σ R) := ⊤

/-- All sets of multivariate polynomials are measurable under the discrete `σ`-algebra. -/
scoped instance instDiscreteMeasurableSpaceMvPolynomial (σ R : Type*) [CommSemiring R] :
    DiscreteMeasurableSpace (MvPolynomial σ R) :=
  ⟨fun _ ↦ trivial⟩

/-- Discrete measurable space on univariate polynomials. -/
scoped instance instMeasurableSpacePolynomial (R : Type*) [Semiring R] :
    MeasurableSpace (Polynomial R) := ⊤

/-- All sets of univariate polynomials are measurable under the discrete `σ`-algebra. -/
scoped instance instDiscreteMeasurableSpacePolynomial (R : Type*) [Semiring R] :
    DiscreteMeasurableSpace (Polynomial R) :=
  ⟨fun _ ↦ trivial⟩

/-- Discrete measurable space on projective spaces. -/
scoped instance instMeasurableSpaceProjectivization (K V : Type*) [DivisionRing K]
    [AddCommGroup V] [Module K V] : MeasurableSpace (Projectivization K V) := ⊤

/-- All sets of projective points are measurable under the discrete `σ`-algebra. -/
scoped instance instDiscreteMeasurableSpaceProjectivization (K V : Type*) [DivisionRing K]
    [AddCommGroup V] [Module K V] : DiscreteMeasurableSpace (Projectivization K V) :=
  ⟨fun _ ↦ trivial⟩

/-- Bounded partial-degree multivariate polynomials over a finite commutative semiring in finitely
many variables form a finite type. -/
scoped instance instFiniteRestrictDegree {σ R : Type*} [Finite σ] [CommSemiring R] [Finite R]
    (d : ℕ) : Finite (MvPolynomial.restrictDegree σ R d) := by
  classical
  let eExp : {ν : σ →₀ ℕ // ∀ j, ν j ≤ d} → (σ → Fin (d + 1)) :=
    fun ν j ↦ ⟨ν.1 j, Nat.lt_succ_of_le (ν.2 j)⟩
  let _ : Finite {ν : σ →₀ ℕ // ∀ j, ν j ≤ d} := by
    refine Finite.of_injective eExp fun ν₁ ν₂ h ↦ Subtype.ext <| Finsupp.ext fun j ↦ ?_
    exact Fin.ext_iff.mp (congrFun h j)
  let b := MvPolynomial.basisRestrictSupport R {ν : σ →₀ ℕ | ∀ j, ν j ≤ d}
  exact Finite.of_equiv _ (b.repr.toEquiv.trans Finsupp.equivFunOnFinite).symm

/-- Bounded total-degree multivariate polynomials over a finite commutative semiring in finitely
many variables form a finite type. -/
scoped instance instFiniteRestrictTotalDegree {σ R : Type*} [Finite σ] [CommSemiring R]
    [Finite R] (d : ℕ) : Finite (MvPolynomial.restrictTotalDegree σ R d) := by
  classical
  let _ : Finite {ν : σ →₀ ℕ // ∀ j, ν j ≤ d} := by
    refine Finite.of_injective
      (fun ν : {ν : σ →₀ ℕ // ∀ j, ν j ≤ d} ↦ fun j ↦ (⟨ν.1 j, Nat.lt_succ_of_le (ν.2 j)⟩ :
        Fin (d + 1)))
      fun ν₁ ν₂ h ↦ Subtype.ext <| Finsupp.ext fun j ↦ Fin.ext_iff.mp (congrFun h j)
  let _ : Finite {s : σ →₀ ℕ // s.degree ≤ d} := by
    refine Finite.of_injective
      (fun s : {s : σ →₀ ℕ // s.degree ≤ d} ↦
        (⟨s.1, fun j ↦ (Finsupp.le_degree j s.1).trans s.2⟩ :
          {ν : σ →₀ ℕ // ∀ j, ν j ≤ d}))
      fun s₁ s₂ h ↦ Subtype.ext (congrArg (fun s : {ν : σ →₀ ℕ // ∀ j, ν j ≤ d} ↦ s.1) h)
  let b := MvPolynomial.basisRestrictTotalDegree σ R d
  exact Finite.of_equiv _ (b.repr.toEquiv.trans Finsupp.equivFunOnFinite).symm

/-- Homogeneous multivariate polynomials of fixed degree over a finite commutative semiring in
finitely many variables form a finite type. -/
scoped instance instFiniteHomogeneousSubmodule {σ R : Type*} [Finite σ] [CommSemiring R]
    [Finite R] (d : ℕ) : Finite (MvPolynomial.homogeneousSubmodule σ R d) := by
  classical
  let _ : Finite {s : σ →₀ ℕ // s.degree = d} := by
    refine Finite.of_injective
      (fun s : {s : σ →₀ ℕ // s.degree = d} ↦
        fun j ↦ (⟨s.1 j, Nat.lt_succ_of_le ((Finsupp.le_degree j s.1).trans s.2.le)⟩ :
          Fin (d + 1)))
      fun s₁ s₂ h ↦ Subtype.ext <| Finsupp.ext fun j ↦ Fin.ext_iff.mp (congrFun h j)
  let b := TauCeti.homogeneousMonomialBasis (σ := σ) (R := R) d
  exact Finite.of_equiv _ (b.repr.toEquiv.trans Finsupp.equivFunOnFinite).symm

/-- Univariate polynomials of degree strictly less than `n` over a finite semiring form a finite
type. -/
scoped instance instFiniteDegreeLT {R : Type*} [Semiring R] [Finite R] (n : ℕ) :
    Finite (Polynomial.degreeLT R n) :=
  Finite.of_equiv _ (Polynomial.degreeLTEquiv R n).symm.toEquiv

/-- Univariate polynomials of degree at most `d` over a finite semiring form a finite type. -/
scoped instance instFiniteDegreeLE {R : Type*} [Semiring R] [Finite R] (d : ℕ) :
    Finite (Polynomial.degreeLE R d) := by
  rw [← Polynomial.degreeLT_succ_eq_degreeLE]
  infer_instance

end FiniteFieldPolyZeros

/-! ### 2. Canonical linear equivalences, inclusions, and cardinalities -/

section RestrictDegree

open MvPolynomial

section Equiv

variable (σ R : Type*) [Fintype σ] [DecidableEq σ] [CommSemiring R] (d : ℕ)

/-- Coefficient coordinates on the box `σ → Fin (d + 1)` identify the submodule
`MvPolynomial.restrictDegree σ R d` with `(σ → Fin (d + 1)) → R`. -/
def restrictDegreeLinearEquiv :
    restrictDegree σ R d ≃ₗ[R] ((σ → Fin (d + 1)) → R) where
  toFun p I := (p : MvPolynomial σ R).coeff (boxMonomial (fun _ ↦ d) I)
  invFun x := ⟨ofBox (fun _ ↦ d) x, ofBox_mem_restrictSupport x⟩
  map_add' p q := by
    ext I
    simp
  map_smul' a p := by
    ext I
    simp
  left_inv p := by
    apply Subtype.ext
    exact ofBox_coeff fun j ↦ degreeOf_le_iff.2 fun m hm ↦ (mem_restrictDegree σ p.1 d).1 p.2 m hm j
  right_inv x := by
    ext I
    exact coeff_ofBox x I

variable {σ R d}

@[simp]
theorem restrictDegreeLinearEquiv_apply (p : restrictDegree σ R d) (I : σ → Fin (d + 1)) :
    restrictDegreeLinearEquiv σ R d p I =
      (p : MvPolynomial σ R).coeff (boxMonomial (fun _ ↦ d) I) :=
  (rfl)

@[simp]
theorem coe_restrictDegreeLinearEquiv_symm (x : (σ → Fin (d + 1)) → R) :
    ((restrictDegreeLinearEquiv σ R d).symm x : MvPolynomial σ R) = ofBox (fun _ ↦ d) x :=
  (rfl)

/-- Extracting a box-monomial coefficient from the polynomial built by
`restrictDegreeLinearEquiv.symm` recovers the corresponding coordinate. -/
theorem coeff_restrictDegreeLinearEquiv_symm (x : (σ → Fin (d + 1)) → R) (I : σ → Fin (d + 1)) :
    ((restrictDegreeLinearEquiv σ R d).symm x : MvPolynomial σ R).coeff
      (boxMonomial (fun _ ↦ d) I) = x I := by
  simp

end Equiv

/-- Cardinality of the bounded partial-degree polynomial space `MvPolynomial.restrictDegree σ R d`
over a commutative semiring `R` in finitely many variables `σ`. -/
theorem card_restrictDegree (σ R : Type*) [Finite σ] [CommSemiring R] (d : ℕ) :
    Nat.card (restrictDegree σ R d) = Nat.card R ^ (d + 1) ^ Nat.card σ := by
  cases nonempty_fintype σ
  classical
  rw [Nat.card_congr (restrictDegreeLinearEquiv σ R d).toEquiv, Nat.card_fun, Nat.card_fun,
    Nat.card_fin]

/-- Cardinality of the bounded total-degree polynomial space
`MvPolynomial.restrictTotalDegree σ R d` over a commutative semiring `R` in finitely many
variables `σ`. -/
theorem card_restrictTotalDegree (σ R : Type*) [Finite σ] [CommSemiring R] (d : ℕ) :
    Nat.card (restrictTotalDegree σ R d) =
      Nat.card R ^ (d + Nat.card σ).choose (Nat.card σ) := by
  cases nonempty_fintype σ
  classical
  let sExp : Finset (σ →₀ ℕ) :=
    (Finset.range (d + 1)).biUnion ((Finset.univ : Finset σ).finsuppAntidiag ·)
  let eExp : {s : σ →₀ ℕ // s.degree ≤ d} ≃ sExp :=
    Equiv.subtypeEquiv (Equiv.refl _) fun s ↦ by
      simp [sExp, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  have hcardExp : Nat.card {s : σ →₀ ℕ // s.degree ≤ d} =
      (d + Nat.card σ).choose (Nat.card σ) := by
    rw [Nat.card_congr eExp, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_biUnion]
    · simp [Finset.card_finsuppAntidiag_nat_eq_multichoose, Nat.sum_range_multichoose,
        Nat.card_eq_fintype_card]
    · intro k _ l _ hkl
      refine Finset.disjoint_left.2 fun s hk hl ↦ hkl ?_
      rw [Finset.mem_finsuppAntidiag] at hk hl
      exact hk.1.symm.trans hl.1
  let _ : Finite {s : σ →₀ ℕ // s.degree ≤ d} := Finite.of_equiv _ eExp.symm
  let e : restrictTotalDegree σ R d ≃ ({s : σ →₀ ℕ // s.degree ≤ d} → R) :=
    (basisRestrictTotalDegree σ R d).repr.toEquiv.trans Finsupp.equivFunOnFinite
  rw [Nat.card_congr e, Nat.card_fun, hcardExp]

/-- Every polynomial of total degree at most `d` has partial degree at most `d` in every
variable. -/
theorem restrictTotalDegree_le_restrictDegree (σ R : Type*) [CommSemiring R] (d : ℕ) :
    restrictTotalDegree σ R d ≤ restrictDegree σ R d := by
  classical
  intro p hp
  rw [mem_restrictTotalDegree] at hp
  rw [mem_restrictDegree]
  intro s hs i
  exact (degreeOf_le_iff.mp (degreeOf_le_totalDegree p i) s hs).trans hp

/-- In a single variable `Fin 1`, bounded total degree `d` coincides with bounded partial degree
`d`. -/
theorem restrictTotalDegree_fin_one_eq_restrictDegree (R : Type*) [CommSemiring R] (d : ℕ) :
    restrictTotalDegree (Fin 1) R d = restrictDegree (Fin 1) R d := by
  classical
  refine (restrictTotalDegree_le_restrictDegree (Fin 1) R d).antisymm fun p hp ↦ ?_
  rw [mem_restrictDegree] at hp
  rw [mem_restrictTotalDegree, totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_
  simpa [Finsupp.sum_fintype] using hp s hs 0

/-- Cardinality of the degree-`d` homogeneous polynomial space
`MvPolynomial.homogeneousSubmodule σ R d` over a commutative semiring `R` in finitely many
variables `σ`. -/
theorem card_homogeneousSubmodule (σ R : Type*) [Finite σ] [CommSemiring R] (d : ℕ) :
    Nat.card (homogeneousSubmodule σ R d) = Nat.card R ^ (Nat.card σ).multichoose d := by
  cases nonempty_fintype σ
  classical
  let sExp : Finset (σ →₀ ℕ) := (Finset.univ : Finset σ).finsuppAntidiag d
  let eExp : {s : σ →₀ ℕ // s.degree = d} ≃ sExp :=
    Equiv.subtypeEquiv (Equiv.refl _) fun s ↦ by
      simp [sExp, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  have hcardExp : Nat.card {s : σ →₀ ℕ // s.degree = d} = (Nat.card σ).multichoose d := by
    rw [Nat.card_congr eExp, Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Nat.card_eq_fintype_card]
  let _ : Finite {s : σ →₀ ℕ // s.degree = d} := Finite.of_equiv _ eExp.symm
  let e : homogeneousSubmodule σ R d ≃ ({s : σ →₀ ℕ // s.degree = d} → R) :=
    (TauCeti.homogeneousMonomialBasis (σ := σ) (R := R) d).repr.toEquiv.trans
      Finsupp.equivFunOnFinite
  rw [Nat.card_congr e, Nat.card_fun, hcardExp]

private theorem mem_degreeLE_uniqueAlgEquiv_iff {R : Type*} [CommSemiring R] {d : ℕ}
    (p : MvPolynomial (Fin 1) R) :
    p ∈ restrictDegree (Fin 1) R d ↔ uniqueAlgEquiv R (Fin 1) p ∈ Polynomial.degreeLE R d := by
  rw [mem_restrictDegree, Polynomial.mem_degreeLE, Polynomial.degree_le_iff_coeff_zero]
  constructor
  · intro hp n hn
    rw [coeff_uniqueAlgEquiv]
    by_contra hne
    have hmem : Finsupp.single (0 : Fin 1) n ∈ p.support := mem_support_iff.mpr hne
    have hle := hp _ hmem 0
    simp only [Finsupp.single_eq_same] at hle
    exact (WithBot.coe_lt_coe.mp hn).not_ge hle
  · intro hq s hs i
    rw [Fin.eq_zero i]
    by_contra! hgt
    have hcoeff : (uniqueAlgEquiv R (Fin 1) p : Polynomial R).coeff (s 0) = 0 :=
      hq (s 0) (WithBot.coe_lt_coe.mpr hgt)
    rw [coeff_uniqueAlgEquiv, show (0 : Fin 1) = default from rfl, ← Finsupp.unique_single s]
      at hcoeff
    exact mem_support_iff.mp hs hcoeff

/-- Identification of single-variable polynomials of bounded partial degree `d` with univariate
polynomials of degree at most `d`. -/
def restrictDegreeFinOneLinearEquiv (R : Type*) [CommSemiring R] (d : ℕ) :
    restrictDegree (Fin 1) R d ≃ₗ[R] Polynomial.degreeLE R d where
  toFun p := ⟨uniqueAlgEquiv R (Fin 1) p.1, (mem_degreeLE_uniqueAlgEquiv_iff p.1).mp p.2⟩
  invFun q := ⟨(uniqueAlgEquiv R (Fin 1)).symm q.1,
    (mem_degreeLE_uniqueAlgEquiv_iff _).mpr (by rw [AlgEquiv.apply_symm_apply]; exact q.2)⟩
  map_add' p₁ p₂ := Subtype.ext (map_add _ p₁.1 p₂.1)
  map_smul' a p := Subtype.ext (map_smul (uniqueAlgEquiv R (Fin 1)) a p.1)
  left_inv p := Subtype.ext ((uniqueAlgEquiv R (Fin 1)).symm_apply_apply p.1)
  right_inv q := Subtype.ext ((uniqueAlgEquiv R (Fin 1)).apply_symm_apply q.1)

/-- The underlying univariate polynomial of `restrictDegreeFinOneLinearEquiv R d p`. -/
theorem coe_restrictDegreeFinOneLinearEquiv {R : Type*} [CommSemiring R] {d : ℕ}
    (p : restrictDegree (Fin 1) R d) :
    (restrictDegreeFinOneLinearEquiv R d p : Polynomial R) =
      uniqueAlgEquiv R (Fin 1) (p : MvPolynomial (Fin 1) R) :=
  (rfl)

@[simp]
theorem restrictDegreeFinOneLinearEquiv_coeff {R : Type*} [CommSemiring R] {d : ℕ}
    (p : restrictDegree (Fin 1) R d) (k : ℕ) :
    (restrictDegreeFinOneLinearEquiv R d p : Polynomial R).coeff k =
      (p : MvPolynomial (Fin 1) R).coeff (Finsupp.single 0 k) :=
  coeff_uniqueAlgEquiv R p.1 k

@[simp]
theorem coe_restrictDegreeFinOneLinearEquiv_symm {R : Type*} [CommSemiring R] {d : ℕ}
    (q : Polynomial.degreeLE R d) :
    ((restrictDegreeFinOneLinearEquiv R d).symm q : MvPolynomial (Fin 1) R) =
      (uniqueAlgEquiv R (Fin 1)).symm (q : Polynomial R) :=
  (rfl)

@[simp]
theorem eval_restrictDegreeFinOneLinearEquiv {R : Type*} [CommSemiring R] {d : ℕ}
    (p : restrictDegree (Fin 1) R d) (x : R) :
    (restrictDegreeFinOneLinearEquiv R d p : Polynomial R).eval x =
      eval (fun _ ↦ x) (p : MvPolynomial (Fin 1) R) :=
  eval₂_const_uniqueAlgEquiv

end RestrictDegree

section DegreeLE

open Polynomial

/-- Coefficient coordinates identify `Polynomial.degreeLE R d` with `Fin (d + 1) → R`. -/
def degreeLELinearEquiv (R : Type*) [Semiring R] (d : ℕ) :
    degreeLE R d ≃ₗ[R] (Fin (d + 1) → R) :=
  (LinearEquiv.ofEq _ _ degreeLT_succ_eq_degreeLE.symm).trans (degreeLTEquiv R (d + 1))

@[simp]
theorem degreeLELinearEquiv_apply {R : Type*} [Semiring R] {d : ℕ}
    (p : degreeLE R d) (i : Fin (d + 1)) :
    degreeLELinearEquiv R d p i = (p : Polynomial R).coeff i :=
  (rfl)

@[simp]
theorem coeff_degreeLELinearEquiv_symm {R : Type*} [Semiring R] {d : ℕ}
    (f : Fin (d + 1) → R) (i : Fin (d + 1)) :
    ((degreeLELinearEquiv R d).symm f : Polynomial R).coeff i = f i := by
  rw [← degreeLELinearEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Cardinality of the bounded-degree univariate polynomial space `Polynomial.degreeLE R d` over a
semiring `R`. -/
theorem card_degreeLE (R : Type*) [Semiring R] (d : ℕ) :
    Nat.card (degreeLE R d) = Nat.card R ^ (d + 1) := by
  rw [Nat.card_congr (degreeLELinearEquiv R d).toEquiv, Nat.card_fun, Nat.card_fin]

end DegreeLE

/-! ### 3. Zero-counting and root-counting functions -/

section EvalZeroCount

open MvPolynomial

/-- Number of distinct zeros in `R^n` of a multivariate polynomial `f : MvPolynomial (Fin n) R`. -/
def evalZeroCount {R : Type*} [CommRing R] {n : ℕ} (f : MvPolynomial (Fin n) R) : ℕ :=
  Nat.card {x : Fin n → R // eval x f = 0}

/-- Defining cardinality formula for `evalZeroCount`. -/
theorem evalZeroCount_def {R : Type*} [CommRing R] {n : ℕ} (f : MvPolynomial (Fin n) R) :
    evalZeroCount f = Nat.card {x : Fin n → R // eval x f = 0} :=
  (rfl)

/-- The number of zeros of a polynomial in `n` variables over a finite ring `R` is at most
`(Nat.card R) ^ n`. -/
theorem evalZeroCount_le {R : Type*} [CommRing R] [Finite R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) : evalZeroCount f ≤ Nat.card R ^ n := by
  rw [evalZeroCount_def]
  exact (Finite.card_subtype_le _).trans_eq (by rw [Nat.card_fun, Nat.card_fin])

/-- Over a finite ring with decidable equality, `evalZeroCount` equals the cardinality of the
filtered finset of zeros. -/
theorem evalZeroCount_eq_card_filter {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {n : ℕ} (f : MvPolynomial (Fin n) R) :
    evalZeroCount f = (Finset.univ.filter fun x : Fin n → R ↦ eval x f = 0).card := by
  rw [evalZeroCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The zero polynomial in `n` variables vanishes at every point of `R^n`. -/
theorem evalZeroCount_zero {R : Type*} [CommRing R] (n : ℕ) :
    evalZeroCount (0 : MvPolynomial (Fin n) R) = Nat.card R ^ n := by
  rw [evalZeroCount_def]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ (eval x).map_zero)).trans
    (by rw [Nat.card_fun, Nat.card_fin])

/-- A nonzero constant polynomial has zero roots. -/
theorem evalZeroCount_C_of_ne_zero {R : Type*} [CommRing R] {n : ℕ} {c : R} (hc : c ≠ 0) :
    evalZeroCount (C c : MvPolynomial (Fin n) R) = 0 := by
  rw [evalZeroCount_def]
  have : IsEmpty {x : Fin n → R // eval x (C c) = 0} :=
    ⟨fun x ↦ hc (by simpa using x.2)⟩
  exact Nat.card_of_isEmpty

/-- Two polynomials that induce the same evaluation function on `R^n` have the same number of
zeros. -/
theorem evalZeroCount_eq_of_forall_eval_eq {R : Type*} [CommRing R] {n : ℕ}
    {f g : MvPolynomial (Fin n) R} (h : ∀ x : Fin n → R, eval x f = eval x g) :
    evalZeroCount f = evalZeroCount g := by
  rw [evalZeroCount_def, evalZeroCount_def]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun x ↦ by simp [h x])

end EvalZeroCount

section RootCount

open Polynomial

/-- Number of distinct roots in `R` of a univariate polynomial `f : R[X]`. -/
def rootCount {R : Type*} [CommRing R] (f : Polynomial R) : ℕ :=
  Nat.card {x : R // f.eval x = 0}

/-- Defining cardinality formula for `rootCount`. -/
theorem rootCount_def {R : Type*} [CommRing R] (f : Polynomial R) :
    rootCount f = Nat.card {x : R // f.eval x = 0} :=
  (rfl)

/-- The number of roots of a univariate polynomial over a finite ring `R` is at most
`Nat.card R`. -/
theorem rootCount_le {R : Type*} [CommRing R] [Finite R] (f : Polynomial R) :
    rootCount f ≤ Nat.card R := by
  rw [rootCount_def]
  exact Finite.card_subtype_le _

/-- A nonzero polynomial over an integral domain has at most `f.natDegree` distinct roots. -/
theorem rootCount_le_natDegree {R : Type*} [CommRing R] [IsDomain R] {f : Polynomial R}
    (hf : f ≠ 0) : rootCount f ≤ f.natDegree := by
  classical
  let e : {x : R // f.eval x = 0} ≃ f.roots.toFinset :=
    { toFun := fun x ↦ ⟨x.1, Multiset.mem_toFinset.mpr ((mem_roots hf).mpr x.2)⟩
      invFun := fun x ↦ ⟨x.1, (mem_roots hf).mp (Multiset.mem_toFinset.mp x.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [rootCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (Multiset.toFinset_card_le f.roots).trans (card_roots' f)

/-- The zero polynomial vanishes at every element of `R`. -/
theorem rootCount_zero (R : Type*) [CommRing R] :
    rootCount (0 : Polynomial R) = Nat.card R := by
  rw [rootCount_def]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ eval_zero)

/-- Multiplying a univariate polynomial by a unit constant preserves its number of roots. -/
theorem rootCount_C_mul_of_isUnit {R : Type*} [CommRing R] {c : R} (hc : IsUnit c)
    (f : Polynomial R) : rootCount (C c * f) = rootCount f := by
  rw [rootCount_def, rootCount_def]
  exact Nat.card_congr <| Equiv.subtypeEquiv (Equiv.refl _) fun x ↦ by
    simp [eval_mul, eval_C, hc.mul_right_eq_zero]

end RootCount

/-- For a single-variable polynomial, `evalZeroCount` coincides with `rootCount` under
`MvPolynomial.uniqueAlgEquiv`. -/
theorem evalZeroCount_uniqueAlgEquiv {R : Type*} [CommRing R] (f : MvPolynomial (Fin 1) R) :
    evalZeroCount f = rootCount (MvPolynomial.uniqueAlgEquiv R (Fin 1) f) := by
  rw [evalZeroCount_def, rootCount_def]
  have hiff (x : Fin 1 → R) :
      MvPolynomial.eval x f = 0 ↔
        Polynomial.eval (x 0) (MvPolynomial.uniqueAlgEquiv R (Fin 1) f) = 0 := by
    have hx : x = fun _ ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]
    conv_lhs => rw [hx]
    change (MvPolynomial.eval fun _ ↦ x 0) f = 0 ↔
      Polynomial.eval (x 0) (MvPolynomial.uniqueAlgEquiv R (Fin 1) f) = 0
    rw [Polynomial.eval, MvPolynomial.eval₂_const_uniqueAlgEquiv]
    rfl
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.funUnique (Fin 1) R) hiff)

end Papers.arxiv_2308_14580
