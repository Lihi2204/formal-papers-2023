module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Silversmith, "Cross‐ratio degrees and
   triangulations", arXiv:2310.07377 (v2), https://arxiv.org/abs/2310.07377v2, DOI:
   https://doi.org/10.1112/blms.13148. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Generic Fiber Degrees and Jacobian Criterion for Rational Maps

This module develops the intrinsic function-field degree and characteristic-zero Jacobian
nondegeneracy engine for rational maps `F = (N_j / Q_j)_{j ∈ ι} : U_K ⊆ K^ι → K^ι` defined by
integer polynomials `N, Q` on the open complement `U_K` of a denominator hypersurface `D(x) ≠ 0`.

## Main declarations

* `Papers.arxiv_2310_07377.FracRat`: the rational function field
  `FractionRing (MvPolynomial ι ℚ)`.
* `Papers.arxiv_2310_07377.ratMapFrac`, `Papers.arxiv_2310_07377.ratMapSubfield`,
  `Papers.arxiv_2310_07377.ratMapDegree`: rational map components, pullback subfield, and
  intrinsic generic degree.
* `Papers.arxiv_2310_07377.ratMapFiber`, `Papers.arxiv_2310_07377.ratMapClearedPoly`,
  `Papers.arxiv_2310_07377.ratMapJacobiMatrix`,
  `Papers.arxiv_2310_07377.ratMapJacobiNumPoly`: fibers, cleared equations, rational Jacobian
  matrix, and polynomial Jacobian numerator.
* `Papers.arxiv_2310_07377.det_jacobiMatrixAt_ratMapClearedPoly`,
  `Papers.arxiv_2310_07377.det_ratMapJacobiMatrix_eq_aeval_numPoly`: Jacobian identities.
* `Papers.arxiv_2310_07377.finite_iff_algebraicIndependent_ratMapFrac`,
  `Papers.arxiv_2310_07377.ratMapDegree_eq_zero_of_dependent_subset`: transcendence dichotomy
  and dependent-subset vanishing.
* `Papers.arxiv_2310_07377.det_ratMapJacobiNumPoly_ne_zero_of_finite`: characteristic-zero
  Jacobian nondegeneracy for generically finite rational maps.

## Source correspondence

Foundational algebraic-geometry engine supporting generic fiber cardinality, base-field
invariance, Lemma 2.1, and Jacobian nondegeneracy in
`CrossRatioEmbeddings_v2.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_07377

open MvPolynomial
open scoped Cardinal Polynomial

/-! ### Core definitions and basic API -/

section CoreDefs

variable {ι : Type*}

/-- The field of rational functions over `ℚ` in variables indexed by `ι`. -/
abbrev FracRat (ι : Type*) := FractionRing (MvPolynomial ι ℚ)

/-- The `j`-th component `N_j / Q_j` of a rational map in the rational function field
`FracRat ι`. -/
noncomputable def ratMapFrac (N Q : ι → MvPolynomial ι ℤ) (j : ι) : FracRat ι :=
  algebraMap (MvPolynomial ι ℚ) (FracRat ι) ((N j).map (Int.castRingHom ℚ)) /
    algebraMap (MvPolynomial ι ℚ) (FracRat ι) ((Q j).map (Int.castRingHom ℚ))

theorem ratMapFrac_def (N Q : ι → MvPolynomial ι ℤ) (j : ι) :
    ratMapFrac N Q j =
      algebraMap (MvPolynomial ι ℚ) (FracRat ι) ((N j).map (Int.castRingHom ℚ)) /
        algebraMap (MvPolynomial ι ℚ) (FracRat ι) ((Q j).map (Int.castRingHom ℚ)) := rfl

/-- The intermediate field of `FracRat ι` generated over `ℚ` by the rational map components
`ratMapFrac N Q`. -/
noncomputable def ratMapSubfield (N Q : ι → MvPolynomial ι ℤ) : IntermediateField ℚ (FracRat ι) :=
  IntermediateField.adjoin ℚ (Set.range (ratMapFrac N Q))

theorem ratMapSubfield_def (N Q : ι → MvPolynomial ι ℤ) :
    ratMapSubfield N Q = IntermediateField.adjoin ℚ (Set.range (ratMapFrac N Q)) := rfl

theorem ratMapFrac_mem_ratMapSubfield (N Q : ι → MvPolynomial ι ℤ) (j : ι) :
    ratMapFrac N Q j ∈ ratMapSubfield N Q := by
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  exact IntermediateField.subset_adjoin ℚ (Set.range (ratMapFrac N Q)) ⟨j, rfl⟩

/-- The intrinsic degree of the rational map `F = (N_j / Q_j)` defined over `ℤ`: the field
extension degree `[FracRat ι : ratMapSubfield N Q]` when finite, and `0` otherwise. -/
noncomputable def ratMapDegree (N Q : ι → MvPolynomial ι ℤ) : ℕ := by
  classical
  exact if Module.Finite (ratMapSubfield N Q) (FracRat ι) then
    Module.finrank (ratMapSubfield N Q) (FracRat ι)
  else 0

theorem ratMapDegree_def (N Q : ι → MvPolynomial ι ℤ) :
    ratMapDegree N Q =
      @ite ℕ (Module.Finite (ratMapSubfield N Q) (FracRat ι)) (Classical.propDecidable _)
        (Module.finrank (ratMapSubfield N Q) (FracRat ι)) 0 := by
  unfold ratMapDegree; congr!

theorem ratMapDegree_eq_finrank {N Q : ι → MvPolynomial ι ℤ}
    (hfin : Module.Finite (ratMapSubfield N Q) (FracRat ι)) :
    ratMapDegree N Q = Module.finrank (ratMapSubfield N Q) (FracRat ι) := by
  classical simp [ratMapDegree, hfin]

theorem ratMapDegree_eq_zero_of_not_finite {N Q : ι → MvPolynomial ι ℤ}
    (hnot : ¬ Module.Finite (ratMapSubfield N Q) (FracRat ι)) :
    ratMapDegree N Q = 0 := by
  classical simp [ratMapDegree, hnot]

/-- The intrinsic rational-map degree is strictly positive if and only if the function-field
extension `FracRat ι / ratMapSubfield N Q` is finite. -/
theorem ratMapDegree_pos_iff {N Q : ι → MvPolynomial ι ℤ} :
    0 < ratMapDegree N Q ↔ Module.Finite (ratMapSubfield N Q) (FracRat ι) := by
  by_cases hfin : Module.Finite (ratMapSubfield N Q) (FracRat ι)
  · rw [ratMapDegree_eq_finrank hfin]; exact ⟨fun _ ↦ hfin, fun _ ↦ Module.finrank_pos⟩
  · rw [ratMapDegree_eq_zero_of_not_finite hfin]
    exact ⟨fun h ↦ (lt_irrefl 0 h).elim, fun h ↦ (hfin h).elim⟩

/-- The fiber over `y : ι → K` of the rational map `F = (N_j / Q_j)` restricted to the open locus
`{x : ι → K | aeval x D ≠ 0 ∧ ∀ j, aeval x (Q j) ≠ 0}`. -/
def ratMapFiber (K : Type*) [Field K] (D : MvPolynomial ι ℤ) (N Q : ι → MvPolynomial ι ℤ)
    (y : ι → K) : Set (ι → K) :=
  {x : ι → K | MvPolynomial.aeval x D ≠ 0 ∧
    ∀ j, MvPolynomial.aeval x (Q j) ≠ 0 ∧
      MvPolynomial.aeval x (N j) / MvPolynomial.aeval x (Q j) = y j}

theorem ratMapFiber_def (K : Type*) [Field K] (D : MvPolynomial ι ℤ) (N Q : ι → MvPolynomial ι ℤ)
    (y : ι → K) :
    ratMapFiber K D N Q y =
      {x : ι → K | MvPolynomial.aeval x D ≠ 0 ∧
        ∀ j, MvPolynomial.aeval x (Q j) ≠ 0 ∧
          MvPolynomial.aeval x (N j) / MvPolynomial.aeval x (Q j) = y j} := rfl

@[simp, grind =]
theorem mem_ratMapFiber_iff {K : Type*} [Field K] {D : MvPolynomial ι ℤ}
    {N Q : ι → MvPolynomial ι ℤ} {y x : ι → K} :
    x ∈ ratMapFiber K D N Q y ↔
      MvPolynomial.aeval x D ≠ 0 ∧
      ∀ j, MvPolynomial.aeval x (Q j) ≠ 0 ∧
        MvPolynomial.aeval x (N j) / MvPolynomial.aeval x (Q j) = y j := Iff.rfl

/-- The denominator-cleared polynomial `N_j - y_j * Q_j` over a commutative ring `R` cutting out
the `j`-th fiber equation `N_j(x) / Q_j(x) = y_j`. -/
noncomputable def ratMapClearedPoly {R : Type*} [CommRing R] (N Q : ι → MvPolynomial ι ℤ)
    (y : ι → R) (j : ι) : MvPolynomial ι R :=
  (N j).map (Int.castRingHom R) - MvPolynomial.C (y j) * (Q j).map (Int.castRingHom R)

theorem ratMapClearedPoly_def {R : Type*} [CommRing R] (N Q : ι → MvPolynomial ι ℤ)
    (y : ι → R) (j : ι) :
    ratMapClearedPoly N Q y j =
      (N j).map (Int.castRingHom R) - MvPolynomial.C (y j) * (Q j).map (Int.castRingHom R) := rfl

@[simp, grind =]
theorem eval_ratMapClearedPoly {R : Type*} [CommRing R] (N Q : ι → MvPolynomial ι ℤ)
    (y x : ι → R) (j : ι) :
    MvPolynomial.eval x (ratMapClearedPoly N Q y j) =
      MvPolynomial.aeval x (N j) - y j * MvPolynomial.aeval x (Q j) := by
  simp [ratMapClearedPoly, MvPolynomial.aeval_def, MvPolynomial.eval_map]

/-- The rational Jacobian matrix `(∂(N_j / Q_j)/∂X_i)(x)` of `F = (N_j / Q_j)` at `x : ι → K`,
computed by the formal quotient rule. -/
noncomputable def ratMapJacobiMatrix {K : Type*} [Field K] (N Q : ι → MvPolynomial ι ℤ)
    (x : ι → K) : Matrix ι ι K :=
  Matrix.of fun j i ↦
    (MvPolynomial.aeval x (MvPolynomial.pderiv i (N j)) * MvPolynomial.aeval x (Q j) -
      MvPolynomial.aeval x (N j) * MvPolynomial.aeval x (MvPolynomial.pderiv i (Q j))) /
    (MvPolynomial.aeval x (Q j)) ^ 2

theorem ratMapJacobiMatrix_def {K : Type*} [Field K] (N Q : ι → MvPolynomial ι ℤ) (x : ι → K) :
    ratMapJacobiMatrix N Q x =
      Matrix.of fun j i ↦
        (MvPolynomial.aeval x (MvPolynomial.pderiv i (N j)) * MvPolynomial.aeval x (Q j) -
          MvPolynomial.aeval x (N j) * MvPolynomial.aeval x (MvPolynomial.pderiv i (Q j))) /
        (MvPolynomial.aeval x (Q j)) ^ 2 := rfl

@[simp, grind =]
theorem ratMapJacobiMatrix_apply {K : Type*} [Field K] (N Q : ι → MvPolynomial ι ℤ)
    (x : ι → K) (j i : ι) :
    ratMapJacobiMatrix N Q x j i =
      (MvPolynomial.aeval x (MvPolynomial.pderiv i (N j)) * MvPolynomial.aeval x (Q j) -
        MvPolynomial.aeval x (N j) * MvPolynomial.aeval x (MvPolynomial.pderiv i (Q j))) /
      (MvPolynomial.aeval x (Q j)) ^ 2 := rfl

/-- The formal polynomial-ring Jacobian numerator matrix with `(j, i)` entry
`(∂N_j/∂X_i) * Q_j - N_j * (∂Q_j/∂X_i)`. -/
noncomputable def ratMapJacobiNumPoly (N Q : ι → MvPolynomial ι ℤ) :
    Matrix ι ι (MvPolynomial ι ℤ) :=
  Matrix.of fun j i ↦ MvPolynomial.pderiv i (N j) * Q j - N j * MvPolynomial.pderiv i (Q j)

theorem ratMapJacobiNumPoly_def (N Q : ι → MvPolynomial ι ℤ) :
    ratMapJacobiNumPoly N Q =
      Matrix.of fun j i ↦
        MvPolynomial.pderiv i (N j) * Q j - N j * MvPolynomial.pderiv i (Q j) := rfl

@[simp, grind =]
theorem ratMapJacobiNumPoly_apply (N Q : ι → MvPolynomial ι ℤ) (j i : ι) :
    ratMapJacobiNumPoly N Q j i =
      MvPolynomial.pderiv i (N j) * Q j - N j * MvPolynomial.pderiv i (Q j) := rfl

end CoreDefs

/-! ### Cleared-system and formal Jacobian determinant identities -/

section JacobianIdentities

variable {ι : Type*}

private lemma eval_map_intCast_eq_aeval {R : Type*} [CommRing R] (x : ι → R)
    (p : MvPolynomial ι ℤ) :
    MvPolynomial.eval x (p.map (Int.castRingHom R)) = MvPolynomial.aeval x p := by
  simp [MvPolynomial.aeval_def, MvPolynomial.eval_map]

/-- On a fiber point `x` where every `Q j` is nonvanishing and `N_j(x) / Q_j(x) = y_j`, the
Jacobian matrix of the cleared polynomial system `ratMapClearedPoly N Q y` equals the rational
Jacobian matrix left-multiplied by `diag(Q_j(x))`. -/
theorem jacobiMatrixAt_ratMapClearedPoly [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    {N Q : ι → MvPolynomial ι ℤ} {x y : ι → K}
    (hQ : ∀ j, MvPolynomial.aeval x (Q j) ≠ 0)
    (hxy : ∀ j, MvPolynomial.aeval x (N j) / MvPolynomial.aeval x (Q j) = y j) :
    TauCeti.jacobiMatrixAt (ratMapClearedPoly N Q y) x =
      Matrix.diagonal (fun j ↦ MvPolynomial.aeval x (Q j)) * ratMapJacobiMatrix N Q x := by
  ext j i
  rw [TauCeti.jacobiMatrixAt_apply, Matrix.diagonal_mul, ratMapJacobiMatrix_apply,
    ratMapClearedPoly_def]
  simp only [map_sub, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_map, map_mul, eval_C,
    eval_map_intCast_eq_aeval, ← hxy j]
  have hQj : MvPolynomial.aeval x (Q j) ≠ 0 := hQ j
  field_simp [hQj]

/-- On a fiber point `x` where every `Q j` is nonvanishing and `N_j(x) / Q_j(x) = y_j`, the
Jacobian determinant of the cleared polynomial system equals `(∏ j, Q_j(x))` times the rational
Jacobian determinant. -/
theorem det_jacobiMatrixAt_ratMapClearedPoly [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    {N Q : ι → MvPolynomial ι ℤ} {x y : ι → K}
    (hQ : ∀ j, MvPolynomial.aeval x (Q j) ≠ 0)
    (hxy : ∀ j, MvPolynomial.aeval x (N j) / MvPolynomial.aeval x (Q j) = y j) :
    (TauCeti.jacobiMatrixAt (ratMapClearedPoly N Q y) x).det =
      (∏ j : ι, MvPolynomial.aeval x (Q j)) * (ratMapJacobiMatrix N Q x).det := by
  rw [jacobiMatrixAt_ratMapClearedPoly hQ hxy, Matrix.det_mul, Matrix.det_diagonal]

/-- On a fiber point `x` where every `Q j` is nonvanishing and `N_j(x) / Q_j(x) = y_j`, the
cleared-system Jacobian determinant is nonzero if and only if the rational Jacobian determinant is
nonzero. -/
theorem det_jacobiMatrixAt_ratMapClearedPoly_ne_zero_iff [Fintype ι] [DecidableEq ι]
    {K : Type*} [Field K] {N Q : ι → MvPolynomial ι ℤ} {x y : ι → K}
    (hQ : ∀ j, MvPolynomial.aeval x (Q j) ≠ 0)
    (hxy : ∀ j, MvPolynomial.aeval x (N j) / MvPolynomial.aeval x (Q j) = y j) :
    (TauCeti.jacobiMatrixAt (ratMapClearedPoly N Q y) x).det ≠ 0 ↔
      (ratMapJacobiMatrix N Q x).det ≠ 0 := by
  rw [det_jacobiMatrixAt_ratMapClearedPoly hQ hxy, mul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.prod_ne_zero_iff.mpr fun j _ ↦ hQ j, h⟩⟩

/-- The determinant of the rational Jacobian matrix at `x` equals the evaluation of the formal
polynomial Jacobian numerator determinant divided by `(∏ j, Q_j(x))^2`. -/
theorem det_ratMapJacobiMatrix_eq_aeval_numPoly [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    (N Q : ι → MvPolynomial ι ℤ) (x : ι → K) :
    (ratMapJacobiMatrix N Q x).det =
      MvPolynomial.aeval x (ratMapJacobiNumPoly N Q).det /
        (∏ j : ι, MvPolynomial.aeval x (Q j)) ^ 2 := by
  let f : MvPolynomial ι ℤ →+* K := (MvPolynomial.aeval x).toRingHom
  have hmat : ratMapJacobiMatrix N Q x =
      Matrix.diagonal (fun j ↦ ((MvPolynomial.aeval x (Q j)) ^ 2)⁻¹) *
        f.mapMatrix (ratMapJacobiNumPoly N Q) := by
    ext j i
    simp [f, Matrix.diagonal_mul, ratMapJacobiMatrix_apply, ratMapJacobiNumPoly_apply,
      div_eq_inv_mul]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det, Finset.prod_inv_distrib,
    Finset.prod_pow, div_eq_inv_mul]; rfl

/-- When every denominator `Q j` is nonvanishing at `x`, the rational Jacobian determinant is
nonzero if and only if the formal polynomial Jacobian numerator determinant does not vanish at
`x`. -/
theorem det_ratMapJacobiMatrix_ne_zero_iff [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    {N Q : ι → MvPolynomial ι ℤ} {x : ι → K}
    (hQ : ∀ j, MvPolynomial.aeval x (Q j) ≠ 0) :
    (ratMapJacobiMatrix N Q x).det ≠ 0 ↔
      MvPolynomial.aeval x (ratMapJacobiNumPoly N Q).det ≠ 0 := by
  rw [det_ratMapJacobiMatrix_eq_aeval_numPoly, div_ne_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hQ j)⟩⟩

end JacobianIdentities

/-! ### Transcendence degree and algebraic independence dichotomy -/

section TranscendenceDichotomy

variable {ι : Type*}

private lemma isAlgebraic_adjoin_intermediateField {K L : Type*} [Field K] [Field L]
    [Algebra K L] (s : Set L) :
    let A := Algebra.adjoin K s
    let E := IntermediateField.adjoin K s
    let _ : Algebra A E :=
      RingHom.toAlgebra (Subalgebra.inclusion (Algebra.adjoin_le
        (IntermediateField.subset_adjoin K s))).toRingHom
    Algebra.IsAlgebraic A E := by
  intro A E
  let _ : Algebra A E :=
    RingHom.toAlgebra (Subalgebra.inclusion (Algebra.adjoin_le
      (IntermediateField.subset_adjoin K s))).toRingHom
  let S : Subfield L :=
    { carrier := {z : L | ∃ a b : A, (b : L) ≠ 0 ∧ z = (a : L) / (b : L)}
      mul_mem' := by rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
                     exact ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by push_cast; ring⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
                     exact ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
                       push_cast; field_simp [hb₁, hb₂]⟩
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      neg_mem' := by rintro _ ⟨a, b, hb, rfl⟩; exact ⟨-a, b, hb, by push_cast; ring⟩
      inv_mem' := by rintro _ ⟨a, b, hb, rfl⟩; by_cases ha : (a : L) = 0
                     · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
                     · exact ⟨b, a, ha, by rw [inv_div]⟩ }
  have hle : E ≤ S.toIntermediateField (fun r ↦ ⟨algebraMap K A r, 1, one_ne_zero, by simp⟩) :=
    IntermediateField.adjoin_le_iff.mpr fun x hx ↦
      ⟨⟨x, Algebra.subset_adjoin hx⟩, 1, one_ne_zero, by simp⟩
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨a, b, hb, hEq⟩ := hle x.2
  refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, fun h0 ↦ hb ?_, Subtype.ext ?_⟩
  · have h1 := congrArg (fun p : Polynomial A ↦ p.coeff 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, mul_one,
      Polynomial.coeff_C, Nat.one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h1
    exact congrArg Subtype.val h1
  · have hEq' : (b : L) * (x : L) = (a : L) := by rw [hEq, mul_div_cancel₀ _ hb]
    have hcoe : ∀ z : A, ((algebraMap A E z : E) : L) = (z : L) := fun _ ↦ rfl
    simpa [Polynomial.aeval_def, hcoe, sub_eq_zero] using hEq'

private lemma trdeg_fracRat_ore (ι : Type*) :
    @Algebra.trdeg ℚ (FracRat ι) _ _ OreLocalization.instAlgebra = Cardinal.lift #ι := by
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  have halg : Algebra.IsAlgebraic (MvPolynomial ι ℚ) (FracRat ι) := ⟨fun z ↦ by
    obtain ⟨a, b, hb, hEq⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι ℚ) z
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, fun h0 ↦ hb0 ?_, ?_⟩
    · simpa [Polynomial.coeff_C] using congrArg (fun p ↦ p.coeff 1) h0
    · have hbm : algebraMap (MvPolynomial ι ℚ) (FracRat ι) b ≠ 0 :=
        (IsFractionRing.to_map_eq_zero_iff (K := FracRat ι)).not.mpr hb0
      have hEq' : algebraMap (MvPolynomial ι ℚ) (FracRat ι) b * z =
          algebraMap (MvPolynomial ι ℚ) (FracRat ι) a := by rw [← hEq, mul_div_cancel₀ _ hbm]
      simpa [Polynomial.aeval_def, sub_eq_zero] using hEq'⟩
  have hadd := lift_trdeg_add_eq ℚ (MvPolynomial ι ℚ) (FracRat ι)
  rw [trdeg_eq_zero_iff.mpr halg, Cardinal.lift_zero, add_zero,
    MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.lift_id] at hadd
  simpa using hadd.symm

private lemma adjoin_xFrac_eq_top_ore (E : @IntermediateField ℚ (FracRat ι) _ _
    OreLocalization.instAlgebra) :
    IntermediateField.adjoin E
      (Set.range fun i : ι ↦ algebraMap (MvPolynomial ι ℚ) (FracRat ι) (MvPolynomial.X i)) = ⊤ := by
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  refine top_unique fun z _ ↦ ?_
  obtain ⟨a, b, _, hEq⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι ℚ) z
  rw [← hEq]
  have hmem : ∀ p : MvPolynomial ι ℚ, algebraMap (MvPolynomial ι ℚ) (FracRat ι) p ∈
      IntermediateField.adjoin E
        (Set.range fun i : ι ↦ algebraMap (MvPolynomial ι ℚ) (FracRat ι) (MvPolynomial.X i)) := by
    intro p; induction p using MvPolynomial.induction_on with
    | C r =>
      have h1 : (algebraMap (MvPolynomial ι ℚ) (FracRat ι)).comp
          (algebraMap ℚ (MvPolynomial ι ℚ)) = algebraMap ℚ (FracRat ι) := Subsingleton.elim _ _
      have h2 : (algebraMap E (FracRat ι)).comp (algebraMap ℚ E) = algebraMap ℚ (FracRat ι) :=
        Subsingleton.elim _ _
      have hrat : algebraMap (MvPolynomial ι ℚ) (FracRat ι) (MvPolynomial.C r) =
          algebraMap E (FracRat ι) (algebraMap ℚ E r) :=
        (RingHom.congr_fun h1 r).trans (RingHom.congr_fun h2 r).symm
      rw [hrat]; exact IntermediateField.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  exact div_mem (hmem a) (hmem b)

private lemma finite_iff_algebraicIndependent_ratMapFrac_aux [Finite ι]
    (N Q : ι → MvPolynomial ι ℤ) :
    Module.Finite (ratMapSubfield N Q) (FracRat ι) ↔
      @AlgebraicIndependent ι ℚ (FracRat ι) (ratMapFrac N Q) _ _ OreLocalization.instAlgebra := by
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  constructor
  · intro hfin
    let A := Algebra.adjoin ℚ (Set.range (ratMapFrac N Q))
    let E := ratMapSubfield N Q
    let _ : Algebra A E := RingHom.toAlgebra (Subalgebra.inclusion (Algebra.adjoin_le
      (IntermediateField.subset_adjoin ℚ (Set.range (ratMapFrac N Q))))).toRingHom
    have : IsScalarTower A E (FracRat ι) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.IsAlgebraic E (FracRat ι) := Algebra.IsAlgebraic.of_finite E (FracRat ι)
    have : Algebra.IsAlgebraic A E :=
      isAlgebraic_adjoin_intermediateField (Set.range (ratMapFrac N Q))
    have : Algebra.IsAlgebraic A (FracRat ι) := Algebra.IsAlgebraic.trans A E (FracRat ι)
    have hle : Cardinal.lift #ι ≤ Cardinal.lift (Algebra.trdeg ℚ (FracRat ι)) := by
      rw [trdeg_fracRat_ore, Cardinal.lift_id, Cardinal.lift_id]
    exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite
      ℚ (ratMapFrac N Q) hle).1
  · intro hind
    have hle : Cardinal.lift (Algebra.trdeg ℚ (FracRat ι)) ≤ Cardinal.lift #ι := by
      rw [trdeg_fracRat_ore, Cardinal.lift_id, Cardinal.lift_id]
    have : Algebra.IsAlgebraic (ratMapSubfield N Q) (FracRat ι) :=
      (hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite hle).isAlgebraic_field
    set S : Set (FracRat ι) :=
      Set.range fun i : ι ↦ algebraMap (MvPolynomial ι ℚ) (FracRat ι) (MvPolynomial.X i)
    have : Finite S := Set.finite_range _
    have hfd : FiniteDimensional (ratMapSubfield N Q)
        (IntermediateField.adjoin (ratMapSubfield N Q) S) :=
      IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
    rw [adjoin_xFrac_eq_top_ore (ratMapSubfield N Q)] at hfd
    let e := IntermediateField.topEquiv (F := ratMapSubfield N Q) (E := FracRat ι)
    exact Module.Finite.of_surjective e.toLinearEquiv.toLinearMap e.surjective

/-- Over a finite index type `ι`, the function-field extension `FracRat ι / ratMapSubfield N Q`
is finite if and only if the rational map components `ratMapFrac N Q` are algebraically
independent over `ℚ`. -/
theorem finite_iff_algebraicIndependent_ratMapFrac [Finite ι]
    {N Q : ι → MvPolynomial ι ℤ} :
    Module.Finite (ratMapSubfield N Q) (FracRat ι) ↔ AlgebraicIndependent ℚ (ratMapFrac N Q) := by
  have h : (DivisionRing.toRatAlgebra : Algebra ℚ (FracRat ι)) =
      (OreLocalization.instAlgebra : Algebra ℚ (FracRat ι)) := Subsingleton.elim _ _
  simpa [h] using finite_iff_algebraicIndependent_ratMapFrac_aux N Q

/-- Over a finite index type `ι`, `ratMapDegree N Q > 0` holds if and only if the rational map
components `ratMapFrac N Q` are algebraically independent over `ℚ`. -/
theorem ratMapDegree_pos_iff_algebraicIndependent [Finite ι]
    {N Q : ι → MvPolynomial ι ℤ} :
    0 < ratMapDegree N Q ↔ AlgebraicIndependent ℚ (ratMapFrac N Q) :=
  ratMapDegree_pos_iff.trans finite_iff_algebraicIndependent_ratMapFrac

/-- If some denominator polynomial `Q j` vanishes over `ℚ`, then `ratMapDegree N Q = 0`. -/
theorem ratMapDegree_eq_zero_of_exists_den_eq_zero [Finite ι]
    {N Q : ι → MvPolynomial ι ℤ} (hQ : ∃ j, (Q j).map (Int.castRingHom ℚ) = 0) :
    ratMapDegree N Q = 0 := by
  apply ratMapDegree_eq_zero_of_not_finite
  rw [finite_iff_algebraicIndependent_ratMapFrac_aux]
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  intro hind; obtain ⟨j, hj⟩ := hQ
  have hX : MvPolynomial.aeval (ratMapFrac N Q) (MvPolynomial.X j : MvPolynomial ι ℚ) = 0 := by
    simp [ratMapFrac, hj]
  exact MvPolynomial.X_ne_zero j (algebraicIndependent_iff.mp hind (MvPolynomial.X j) hX)

/-- **Dependent-subset (surplus) vanishing criterion**: if a subset `J` of rational map components
depends only on variables in a strictly smaller subset `V` (`V.card < J.card`), then the intrinsic
rational-map degree vanishes (`ratMapDegree N Q = 0`). -/
theorem ratMapDegree_eq_zero_of_dependent_subset [Finite ι]
    {N Q : ι → MvPolynomial ι ℤ} {J V : Finset ι}
    (hcard : V.card < J.card)
    (hvars : ∀ j ∈ J, (N j).vars ⊆ V ∧ (Q j).vars ⊆ V) :
    ratMapDegree N Q = 0 := by
  classical
  apply ratMapDegree_eq_zero_of_not_finite
  rw [finite_iff_algebraicIndependent_ratMapFrac_aux]
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  let _ : Algebra ℚ (FracRat {i : ι // i ∈ V}) := OreLocalization.instAlgebra
  intro hind
  let ren : MvPolynomial {i : ι // i ∈ V} ℚ →ₐ[ℚ] MvPolynomial ι ℚ :=
    MvPolynomial.rename Subtype.val
  have hemb_inj : Function.Injective
      ((algebraMap (MvPolynomial ι ℚ) (FracRat ι)).comp ren.toRingHom) :=
    (IsFractionRing.injective (MvPolynomial ι ℚ) (FracRat ι)).comp
      (MvPolynomial.rename_injective _ Subtype.val_injective)
  let emb : FracRat {i : ι // i ∈ V} →+* FracRat ι := IsFractionRing.lift hemb_inj
  let embAlg : FracRat {i : ι // i ∈ V} →ₐ[ℚ] FracRat ι :=
    { emb with commutes' := fun q ↦ RingHom.map_rat_algebraMap emb q }
  have hmem_poly : ∀ p : MvPolynomial ι ℤ, p.vars ⊆ V →
      ∃ q : MvPolynomial {i : ι // i ∈ V} ℚ, ren q = p.map (Int.castRingHom ℚ) := fun p hp ↦
    MvPolynomial.exists_rename_eq_of_vars_subset_range (p.map (Int.castRingHom ℚ))
      Subtype.val Subtype.val_injective fun x hx ↦
        ⟨⟨x, hp (MvPolynomial.vars_map p (Int.castRingHom ℚ) (Finset.mem_coe.mp hx))⟩, rfl⟩
  have hmem_J : ∀ j : {j : ι // j ∈ J}, ∃ z : FracRat {i : ι // i ∈ V},
      embAlg z = ratMapFrac N Q j.1 := fun j ↦ by
    obtain ⟨qn, hqn⟩ := hmem_poly (N j.1) (hvars j.1 j.2).1
    obtain ⟨qd, hqd⟩ := hmem_poly (Q j.1) (hvars j.1 j.2).2
    refine ⟨algebraMap _ _ qn / algebraMap _ _ qd, ?_⟩
    simp only [embAlg, AlgHom.coe_mk, map_div₀, emb, IsFractionRing.lift_algebraMap,
      RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hqn, hqd, ratMapFrac_def]
  choose g hg using hmem_J
  have hg_ind : AlgebraicIndependent ℚ g := by
    have hcomp := hind.comp (Subtype.val : {j : ι // j ∈ J} → ι) Subtype.val_injective
    refine algebraicIndependent_iff.mpr fun p hp ↦ algebraicIndependent_iff.mp hcomp p ?_
    have hval := congrArg embAlg hp
    rw [map_zero, MvPolynomial.comp_aeval_apply, show (fun j ↦ embAlg (g j)) =
      fun j : {j : ι // j ∈ J} ↦ ratMapFrac N Q j.1 from funext hg] at hval
    exact hval
  have hle := hg_ind.lift_cardinalMk_le_trdeg
  rw [trdeg_fracRat_ore, Cardinal.lift_id, Cardinal.lift_id, Cardinal.lift_id,
    Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_coe, Fintype.card_coe,
    Nat.cast_le] at hle
  omega

end TranscendenceDichotomy

/-! ### Characteristic-zero Jacobian nondegeneracy -/

section JacobianCriterion

variable {ι : Type*}

private noncomputable def dualDerivPolyHom (i : ι) :
    MvPolynomial ι ℚ →+* TrivSqZeroExt (FracRat ι) (FracRat ι) where
  toFun p :=
    TrivSqZeroExt.inl (algebraMap (MvPolynomial ι ℚ) (FracRat ι) p) +
      TrivSqZeroExt.inr (algebraMap (MvPolynomial ι ℚ) (FracRat ι) (MvPolynomial.pderiv i p))
  map_one' := by ext <;> simp
  map_mul' p q := by
    ext; · simp
    · simp only [map_mul, MvPolynomial.pderiv_mul, map_add, TrivSqZeroExt.snd_mul,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp [Algebra.smul_def]

private lemma dualDerivPolyHom_fst (i : ι) (p : MvPolynomial ι ℚ) :
    (dualDerivPolyHom i p).fst = algebraMap (MvPolynomial ι ℚ) (FracRat ι) p := by
  simp [dualDerivPolyHom]

private lemma dualDerivPolyHom_snd (i : ι) (p : MvPolynomial ι ℚ) :
    (dualDerivPolyHom i p).snd =
      algebraMap (MvPolynomial ι ℚ) (FracRat ι) (MvPolynomial.pderiv i p) := by
  change TrivSqZeroExt.snd (TrivSqZeroExt.inl (algebraMap (MvPolynomial ι ℚ) (FracRat ι) p) +
    TrivSqZeroExt.inr (algebraMap (MvPolynomial ι ℚ) (FracRat ι) (MvPolynomial.pderiv i p))) = _
  rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

private noncomputable def dualDerivHom (i : ι) :
    FracRat ι →+* TrivSqZeroExt (FracRat ι) (FracRat ι) :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι ℚ)) (g := dualDerivPolyHom i)
    fun y ↦ by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, dualDerivPolyHom_fst, isUnit_iff_ne_zero]
      exact (IsFractionRing.to_map_eq_zero_iff (K := FracRat ι)).not.mpr
        (nonZeroDivisors.ne_zero y.2)

private lemma dualDerivHom_algebraMap (i : ι) (p : MvPolynomial ι ℚ) :
    dualDerivHom i (algebraMap (MvPolynomial ι ℚ) (FracRat ι) p) = dualDerivPolyHom i p :=
  IsLocalization.lift_eq (M := nonZeroDivisors (MvPolynomial ι ℚ)) _ p

private lemma dualDerivHom_fst (i : ι) (z : FracRat ι) : (dualDerivHom i z).fst = z := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι ℚ) z
  have hbm : algebraMap (MvPolynomial ι ℚ) (FracRat ι) b ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (K := FracRat ι)).not.mpr (nonZeroDivisors.ne_zero hb)
  have hmul := mul_div_cancel₀ (algebraMap (MvPolynomial ι ℚ) (FracRat ι) a) hbm
  have h := congrArg (fun u ↦ (dualDerivHom i u).fst) hmul
  rw [map_mul, TrivSqZeroExt.fst_mul, dualDerivHom_algebraMap, dualDerivHom_algebraMap,
    dualDerivPolyHom_fst, dualDerivPolyHom_fst] at h
  exact mul_left_cancel₀ hbm (h.trans hmul.symm)

private lemma dualDerivHom_snd_div (i : ι) (a b : MvPolynomial ι ℚ) (hb : b ≠ 0) :
    (dualDerivHom i (algebraMap (MvPolynomial ι ℚ) (FracRat ι) a /
      algebraMap (MvPolynomial ι ℚ) (FracRat ι) b)).snd =
      (algebraMap (MvPolynomial ι ℚ) (FracRat ι) (MvPolynomial.pderiv i a * b -
        a * MvPolynomial.pderiv i b)) /
      (algebraMap (MvPolynomial ι ℚ) (FracRat ι) b) ^ 2 := by
  set α : FracRat ι := algebraMap (MvPolynomial ι ℚ) (FracRat ι) a
  set β : FracRat ι := algebraMap (MvPolynomial ι ℚ) (FracRat ι) b
  have hbm : β ≠ 0 := (IsFractionRing.to_map_eq_zero_iff (K := FracRat ι)).not.mpr hb
  have h := congrArg (fun u ↦ (dualDerivHom i u).snd) (mul_div_cancel₀ α hbm)
  rw [map_mul, TrivSqZeroExt.snd_mul, dualDerivHom_fst, dualDerivHom_fst,
    dualDerivHom_algebraMap, dualDerivHom_algebraMap, dualDerivPolyHom_snd,
    dualDerivPolyHom_snd] at h
  simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h
  have h1 := congrArg (β * ·) h
  rw [mul_add, ← mul_assoc, mul_left_comm β, mul_div_cancel₀ _ hbm] at h1
  rw [map_sub, map_mul, map_mul, eq_div_iff (pow_ne_zero 2 hbm), mul_comm]
  linear_combination h1

private lemma dualDerivHom_snd_mvPoly_aeval [Fintype ι] (i : ι)
    (P : MvPolynomial ι ℚ) (f : ι → FracRat ι) :
    (dualDerivHom i (@MvPolynomial.aeval ℚ (FracRat ι) ι _ _ OreLocalization.instAlgebra f P)).snd =
      ∑ j : ι, @MvPolynomial.aeval ℚ (FracRat ι) ι _ _ OreLocalization.instAlgebra f
        (MvPolynomial.pderiv j P) * (dualDerivHom i (f j)).snd := by
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  induction P using MvPolynomial.induction_on with
  | C r =>
    have h : (algebraMap (MvPolynomial ι ℚ) (FracRat ι)).comp
        (algebraMap ℚ (MvPolynomial ι ℚ)) = algebraMap ℚ (FracRat ι) := Subsingleton.elim _ _
    have hC : (dualDerivHom i (algebraMap ℚ (FracRat ι) r)).snd = 0 := by
      rw [← RingHom.congr_fun h r, RingHom.comp_apply,
        show algebraMap ℚ (MvPolynomial ι ℚ) r = MvPolynomial.C r from rfl,
        dualDerivHom_algebraMap, dualDerivPolyHom_snd, MvPolynomial.pderiv_C, map_zero]
    rw [MvPolynomial.aeval_C, hC]; simp
  | add p q hp hq =>
    simp only [map_add, TrivSqZeroExt.snd_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    classical
    simp only [map_mul, aeval_X, TrivSqZeroExt.snd_mul, dualDerivHom_fst, hp,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    have hterm : ∀ j : ι,
        (aeval f (pderiv j p) * f k +
          aeval f p * aeval f (if j = k then (1 : MvPolynomial ι ℚ) else 0)) *
          (dualDerivHom i (f j)).snd =
        (aeval f (pderiv j p) * (dualDerivHom i (f j)).snd) * f k +
          if j = k then aeval f p * (dualDerivHom i (f k)).snd else 0 := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simp; ring
      · simp [hjk]; ring
    have hcomm : ∀ j : ι, (if k = j then (1 : MvPolynomial ι ℚ) else 0) =
        if j = k then 1 else 0 := fun j ↦ by
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h]
    simp only [hcomm]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.sum_ite_eq' Finset.univ k]
    simp [add_comm]

/-- Every element of the pullback subfield `ratMapSubfield N Q` is a quotient `a(F) / b(F)` of
polynomial evaluations at `F = ratMapFrac N Q` with `b(F) ≠ 0`. -/
theorem exists_mvPoly_div_of_mem_ratMapSubfield {N Q : ι → MvPolynomial ι ℤ}
    (c : ratMapSubfield N Q) :
    let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
    ∃ a b : MvPolynomial ι ℚ,
      MvPolynomial.aeval (ratMapFrac N Q) b ≠ 0 ∧
      (c : FracRat ι) = MvPolynomial.aeval (ratMapFrac N Q) a /
        MvPolynomial.aeval (ratMapFrac N Q) b := by
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  let S : Subfield (FracRat ι) :=
    { carrier := {z : FracRat ι | ∃ a b : MvPolynomial ι ℚ,
        MvPolynomial.aeval (ratMapFrac N Q) b ≠ 0 ∧
        z = MvPolynomial.aeval (ratMapFrac N Q) a / MvPolynomial.aeval (ratMapFrac N Q) b}
      mul_mem' := by rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
                     exact ⟨a₁ * a₂, b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂,
                       by rw [map_mul, map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
                     refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂,
                       by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, ?_⟩
                     simp only [map_add, map_mul]; field_simp [hb₁, hb₂]
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      neg_mem' := by rintro _ ⟨a, b, hb, rfl⟩; exact ⟨-a, b, hb, by rw [map_neg, neg_div]⟩
      inv_mem' := by rintro _ ⟨a, b, hb, rfl⟩
                     by_cases ha : MvPolynomial.aeval (ratMapFrac N Q) a = 0
                     · exact ⟨0, 1, by simp, by simp [ha]⟩
                     · exact ⟨b, a, ha, by rw [inv_div]⟩ }
  have hle : ratMapSubfield N Q ≤
      S.toIntermediateField (fun q ↦ ⟨MvPolynomial.C q, 1, by simp, by simp⟩) :=
    IntermediateField.adjoin_le_iff.mpr fun z ⟨j, hj⟩ ↦
      ⟨MvPolynomial.X j, 1, by simp, by simp [hj]⟩
  exact hle c.2

/-- **Characteristic-zero Jacobian criterion**: if every denominator `Q j` is nonzero over `ℚ`
and `FracRat ι` is finite over `ratMapSubfield N Q`, then the formal polynomial Jacobian numerator
determinant `(ratMapJacobiNumPoly N Q).det` is nonzero over `ℚ`. -/
theorem det_ratMapJacobiNumPoly_ne_zero_of_finite [Fintype ι] [DecidableEq ι]
    {N Q : ι → MvPolynomial ι ℤ}
    (hQ : ∀ j, (Q j).map (Int.castRingHom ℚ) ≠ 0)
    (hfin : Module.Finite (ratMapSubfield N Q) (FracRat ι)) :
    (ratMapJacobiNumPoly N Q).det.map (Int.castRingHom ℚ) ≠ 0 := by
  let _ : Algebra ℚ (FracRat ι) := OreLocalization.instAlgebra
  let E := ratMapSubfield N Q
  let xFrac : ι → FracRat ι := fun i ↦
    algebraMap (MvPolynomial ι ℚ) (FracRat ι) (MvPolynomial.X i)
  let J : Matrix ι ι (FracRat ι) := Matrix.of fun j i ↦ (dualDerivHom i (ratMapFrac N Q j)).snd
  have hJ_det : J.det =
      algebraMap (MvPolynomial ι ℚ) (FracRat ι)
        ((ratMapJacobiNumPoly N Q).det.map (Int.castRingHom ℚ)) /
      (∏ j : ι, algebraMap (MvPolynomial ι ℚ) (FracRat ι) ((Q j).map (Int.castRingHom ℚ))) ^ 2 := by
    let φ : MvPolynomial ι ℤ →+* FracRat ι :=
      (algebraMap (MvPolynomial ι ℚ) (FracRat ι)).comp (MvPolynomial.map (Int.castRingHom ℚ))
    have hmat : J = Matrix.diagonal (fun j ↦
        (algebraMap (MvPolynomial ι ℚ) (FracRat ι) ((Q j).map (Int.castRingHom ℚ)) ^ 2)⁻¹) *
        φ.mapMatrix (ratMapJacobiNumPoly N Q) := by
      ext j i; rw [Matrix.diagonal_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
      dsimp only [J, Matrix.of_apply, ratMapFrac, ratMapJacobiNumPoly_apply, φ, RingHom.comp_apply]
      rw [dualDerivHom_snd_div i _ _ (hQ j)]
      simp only [map_sub, map_mul, MvPolynomial.pderiv_map, div_eq_inv_mul]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det, Finset.prod_inv_distrib,
      Finset.prod_pow, div_eq_inv_mul]; rfl
  have hrow : ∀ i : ι, ∃ (d : FracRat ι) (v : ι → FracRat ι), d ≠ 0 ∧
      ∀ k : ι, ∑ j : ι, v j * J j k = if i = k then d else 0 := fun i ↦ by
    let P : Polynomial E := minpoly E (xFrac i)
    have hP_sep : P.Separable := Algebra.IsSeparable.isSeparable E (xFrac i)
    have hP_eval : P.eval₂ (algebraMap E (FracRat ι)) (xFrac i) = 0 := minpoly.aeval E (xFrac i)
    have hP_deriv_ne : P.derivative.eval₂ (algebraMap E (FracRat ι)) (xFrac i) ≠ 0 :=
      hP_sep.aeval_derivative_ne_zero (minpoly.aeval E (xFrac i))
    choose a b hb hcab using fun m : ℕ ↦ exists_mvPoly_div_of_mem_ratMapSubfield (P.coeff m)
    let R := Finset.range (P.natDegree + 1)
    let B : MvPolynomial ι ℚ := ∏ m ∈ R, b m
    have hB_ne : MvPolynomial.aeval (ratMapFrac N Q) B ≠ 0 := by
      simp only [B, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ hb m
    let cPoly : ℕ → MvPolynomial ι ℚ := fun m ↦ a m * ∏ r ∈ R.erase m, b r
    have hcPoly : ∀ m ∈ R, MvPolynomial.aeval (ratMapFrac N Q) (cPoly m) =
        MvPolynomial.aeval (ratMapFrac N Q) B * (P.coeff m : FracRat ι) := fun m hm ↦ by
      have hBsplit : B = b m * ∏ r ∈ R.erase m, b r := (Finset.mul_prod_erase R b hm).symm
      rw [hBsplit, hcab m]; simp only [cPoly, map_mul]
      have hbm : MvPolynomial.aeval (ratMapFrac N Q) (b m) ≠ 0 := hb m
      field_simp [hbm]
    have hsum_zero :
        ∑ m ∈ R, MvPolynomial.aeval (ratMapFrac N Q) (cPoly m) * (xFrac i) ^ m = 0 := by
      have h1 : ∑ m ∈ R, MvPolynomial.aeval (ratMapFrac N Q) (cPoly m) * (xFrac i) ^ m =
          MvPolynomial.aeval (ratMapFrac N Q) B *
            ∑ m ∈ R, (P.coeff m : FracRat ι) * (xFrac i) ^ m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m hm ↦ by rw [hcPoly m hm, mul_assoc]
      have h2 : ∑ m ∈ R, (P.coeff m : FracRat ι) * (xFrac i) ^ m =
          P.eval₂ (algebraMap E (FracRat ι)) (xFrac i) := by
        rw [Polynomial.eval₂_eq_sum_range]; rfl
      rw [h1, h2, hP_eval, mul_zero]
    let d : FracRat ι := -(MvPolynomial.aeval (ratMapFrac N Q) B *
      P.derivative.eval₂ (algebraMap E (FracRat ι)) (xFrac i))
    let v : ι → FracRat ι := fun j ↦
      ∑ m ∈ R, MvPolynomial.aeval (ratMapFrac N Q) (MvPolynomial.pderiv j (cPoly m)) * (xFrac i) ^ m
    refine ⟨d, v, neg_ne_zero.mpr (mul_ne_zero hB_ne hP_deriv_ne), fun k ↦ ?_⟩
    have hdiff := congrArg (fun z ↦ (dualDerivHom k z).snd) hsum_zero
    rw [map_zero, TrivSqZeroExt.snd_zero, map_sum, TrivSqZeroExt.snd_sum] at hdiff
    have hxi : (dualDerivHom k (xFrac i)).snd = if i = k then 1 else 0 := by
      simp only [xFrac, dualDerivHom_algebraMap, dualDerivPolyHom_snd, MvPolynomial.pderiv_X,
        Pi.single_apply]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    have hpow : ∀ m : ℕ, (dualDerivHom k ((xFrac i) ^ m)).snd =
        (m : FracRat ι) * (xFrac i) ^ (m - 1) * (dualDerivHom k (xFrac i)).snd := fun m ↦ by
      induction m with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, map_mul, TrivSqZeroExt.snd_mul, dualDerivHom_fst, dualDerivHom_fst, ih]
        simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        cases n with
        | zero => simp
        | succ n' => simp only [Nat.add_sub_cancel, pow_succ]; ring
    have hterm : ∀ m ∈ R,
        (dualDerivHom k (MvPolynomial.aeval (ratMapFrac N Q) (cPoly m) * (xFrac i) ^ m)).snd =
          (∑ j : ι, MvPolynomial.aeval (ratMapFrac N Q) (MvPolynomial.pderiv j (cPoly m)) *
            J j k) * (xFrac i) ^ m +
          MvPolynomial.aeval (ratMapFrac N Q) (cPoly m) *
            ((m : FracRat ι) * (xFrac i) ^ (m - 1) * (if i = k then (1 : FracRat ι) else 0)) := by
      intro m _
      rw [map_mul, TrivSqZeroExt.snd_mul, dualDerivHom_fst, dualDerivHom_fst, hpow m, hxi,
        dualDerivHom_snd_mvPoly_aeval k (cPoly m) (ratMapFrac N Q)]
      simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, J, Matrix.of_apply]
      ring
    have hsum1 : ∑ m ∈ R,
        (dualDerivHom k (MvPolynomial.aeval (ratMapFrac N Q) (cPoly m) * (xFrac i) ^ m)).snd =
        (∑ j : ι, v j * J j k) +
          (MvPolynomial.aeval (ratMapFrac N Q) B *
            P.derivative.eval₂ (algebraMap E (FracRat ι)) (xFrac i)) *
            (if i = k then (1 : FracRat ι) else 0) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      · simp only [v, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
      · have hderiv : P.derivative.eval₂ (algebraMap E (FracRat ι)) (xFrac i) =
            ∑ m ∈ R, (P.coeff m : FracRat ι) * ((m : FracRat ι) * (xFrac i) ^ (m - 1)) := by
          have hlt : P.derivative.natDegree < P.natDegree + 1 :=
            Nat.lt_succ_of_le ((Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _))
          rw [Polynomial.eval₂_eq_sum_range' (algebraMap E (FracRat ι)) hlt (xFrac i)]
          have hshift : ∑ m ∈ Finset.range (P.natDegree + 1),
              (P.coeff m : FracRat ι) * ((m : FracRat ι) * (xFrac i) ^ (m - 1)) =
              ∑ m ∈ Finset.range P.natDegree,
                (P.coeff (m + 1) : FracRat ι) * (((m + 1 : ℕ) : FracRat ι) * (xFrac i) ^ m) := by
            rw [Finset.sum_range_succ']; simp
          rw [hshift, Finset.sum_range_succ]
          have htop : P.derivative.coeff P.natDegree = 0 := by
            rw [Polynomial.coeff_derivative,
              Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self P.natDegree), zero_mul]
          rw [htop, map_zero, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Polynomial.coeff_derivative]
          simp only [IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
            IntermediateField.coe_add, IntermediateField.coe_one, Nat.cast_add, Nat.cast_one]
          rw [show ((m : E) : FracRat ι) = (m : FracRat ι) from
            map_natCast (algebraMap E (FracRat ι)) m]; ring
        rw [hderiv, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m hm ↦ by rw [hcPoly m hm]; ring
    rw [hsum1] at hdiff
    have hEq : ∑ j : ι, v j * J j k =
        -(MvPolynomial.aeval (ratMapFrac N Q) B *
          P.derivative.eval₂ (algebraMap E (FracRat ι)) (xFrac i)) *
          (if i = k then (1 : FracRat ι) else 0) := by linear_combination hdiff
    rw [hEq]; split_ifs <;> simp [d]
  choose d v hd hVJ using hrow
  let V : Matrix ι ι (FracRat ι) := Matrix.of fun i j ↦ v i j
  have hmul : V * J = Matrix.diagonal d := by
    ext i k; rw [Matrix.mul_apply, Matrix.diagonal_apply]; simpa [V] using hVJ i k
  have hdet_ne : J.det ≠ 0 := fun hJ0 ↦ by
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hJ0, mul_zero, Matrix.det_diagonal] at h1
    exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i) h1.symm
  intro h0; rw [h0, map_zero, zero_div] at hJ_det; exact hdet_ne hJ_det

end JacobianCriterion

end Papers.arxiv_2310_07377
