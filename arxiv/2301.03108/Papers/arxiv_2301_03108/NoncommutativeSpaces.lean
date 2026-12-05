module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poula Tadros, "Fields and strings on non
   commutative q-deformed spaces", arXiv:2301.03108 (v1), https://arxiv.org/abs/2301.03108.
   Original paper copyright (c) 2023 Poula Tadros, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2301_03108.Defs
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.QuantumGroups.QuantumPlane.Basic

import PaperLib.RingTheory.WeylAlgebra.Simplicity
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

/-!
# Noncommutative Space Models: Canonical, Lie-Type, and $q$-Deformed Spaces

This module formalizes the canonical, Lie-type, and $q$-deformed noncommutative space models from
Poula Tadros, *Fields and strings on non commutative q-deformed spaces*, verified under standard
Lean axioms.

## Main declarations

* **Canonical noncommutative algebras and 2D smearing**: `CanonicalNCAlgebra` commutator
  properties, classical limits `CanonicalNCAlgebra.classicalAlgEquivOfZero` and
  `CanonicalNCAlgebra.classicalAlgEquivOfThetaZero`, Weyl realization
  `CanonicalNCAlgebra.toWeylAlgebra` (`CanonicalNCAlgebra.coord_zero_mul_coord_one_ne`),
  noncommutative quadratic expansion `ring_sub_sq_of_commutator` /
  `CanonicalNCAlgebra.coord_sub_sq`, planar decomposition `canonicalSmearedLocus_eq_union`,
  exact Euclidean separation `infDist_euclideanLinePos_neg`, and scaling counterexample
  `not_exists_linear_sep_constant`.
* **Lie-type noncommutativity and rigidity counterexample**: `lieCoord_comm`,
  `lieCoord_comm_structureConstants`, `universalEnvelopingAlgebra_mul_comm_of_isLieAbelian`,
  `lieCoord_heisenberg_noncomm`, `deformedHeisenbergBracket`, `DeformedHeisenberg`,
  `isLieAbelian_deformedHeisenberg_zero`, `deformedHeisenbergEquivHeisenberg`, and
  `not_nonempty_deformedHeisenberg_zero_lieEquiv`.
* **$q$-deformed $R$-matrix spaces and quantum plane**: `RMatrixAlgebra.coord_comm`,
  `RMatrixAlgebra.rel_iff_comm`, `qTensor_one_flipRMatrix`, `RMatrixAlgebra.classicalAlgEquiv`,
  `heckeOperator_quadratic`, `RMatrixAlgebra.quantumPlaneAlgEquiv`, and
  `RMatrixAlgebra.coord_zero_mul_coord_one_ne_of_ne_one`.

## Formalization notes

See `Papers/arxiv-2301.03108/README.md` (`## Formalization Notes`) for the Euclidean separation
scaling claim (`not_exists_linear_sep_constant`) and the unguarded Lie-algebra rigidity claim
(`not_nonempty_deformedHeisenberg_zero_lieEquiv`).
-/

public section

namespace Papers.arxiv_2301_03108

/-! ### Canonical Noncommutative Algebras and 2D Smearing -/

private lemma ringQuot_mul_comm_of_generators {R ι : Type*} [CommRing R]
    (rel : FreeAlgebra R ι → FreeAlgebra R ι → Prop)
    (hgen : ∀ i j : ι,
      RingQuot.mkAlgHom R rel (FreeAlgebra.ι R i) *
          RingQuot.mkAlgHom R rel (FreeAlgebra.ι R j) =
        RingQuot.mkAlgHom R rel (FreeAlgebra.ι R j) *
          RingQuot.mkAlgHom R rel (FreeAlgebra.ι R i))
    (x y : RingQuot rel) : x * y = y * x := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective (S := R) rel x
  obtain ⟨v, rfl⟩ := RingQuot.mkAlgHom_surjective (S := R) rel y
  have hcomm : ∀ a b : FreeAlgebra R ι,
      Commute (RingQuot.mkAlgHom R rel a) (RingQuot.mkAlgHom R rel b) := by
    intro a
    induction a using FreeAlgebra.induction with
    | grade0 r => intro b; rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r _
    | grade1 i =>
      intro b
      induction b using FreeAlgebra.induction with
      | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
      | grade1 j => exact hgen i j
      | mul _ _ hb₁ hb₂ => rw [map_mul]; exact hb₁.mul_right hb₂
      | add _ _ hb₁ hb₂ => rw [map_add]; exact hb₁.add_right hb₂
    | mul _ _ ha₁ ha₂ => intro b; rw [map_mul]; exact (ha₁ b).mul_left (ha₂ b)
    | add _ _ ha₁ ha₂ => intro b; rw [map_add]; exact (ha₁ b).add_left (ha₂ b)
  exact hcomm u v

private noncomputable def ringQuotClassicalAlgEquiv {R : Type*} [CommRing R] {D : ℕ}
    (rel : FreeAlgebra R (Fin D) → FreeAlgebra R (Fin D) → Prop)
    (hfwd : ∀ ⦃x y : FreeAlgebra R (Fin D)⦄, rel x y →
      FreeAlgebra.lift R (MvPolynomial.X : Fin D → MvPolynomial (Fin D) R) x =
        FreeAlgebra.lift R (MvPolynomial.X : Fin D → MvPolynomial (Fin D) R) y)
    (hgen : ∀ i j : Fin D,
      RingQuot.mkAlgHom R rel (FreeAlgebra.ι R i) *
          RingQuot.mkAlgHom R rel (FreeAlgebra.ι R j) =
        RingQuot.mkAlgHom R rel (FreeAlgebra.ι R j) *
          RingQuot.mkAlgHom R rel (FreeAlgebra.ι R i)) :
    RingQuot rel ≃ₐ[R] MvPolynomial (Fin D) R :=
  let commA : CommRing (RingQuot rel) :=
    { (inferInstance : Ring (RingQuot rel)) with
      mul_comm := ringQuot_mul_comm_of_generators rel hgen }
  let fwd : RingQuot rel →ₐ[R] MvPolynomial (Fin D) R :=
    RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R MvPolynomial.X, hfwd⟩
  let bwd : MvPolynomial (Fin D) R →ₐ[R] RingQuot rel :=
    @MvPolynomial.aeval R (RingQuot rel) (Fin D) _ commA.toCommSemiring _
      (fun μ ↦ RingQuot.mkAlgHom R rel (FreeAlgebra.ι R μ))
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply MvPolynomial.algHom_ext; intro μ
      change fwd (bwd (MvPolynomial.X μ)) = MvPolynomial.X μ
      have hb : bwd (MvPolynomial.X μ) = RingQuot.mkAlgHom R rel (FreeAlgebra.ι R μ) :=
        @MvPolynomial.aeval_X R (RingQuot rel) (Fin D) _ commA.toCommSemiring _ _ μ
      rw [hb]; simp [fwd])
    (by
      apply RingQuot.ringQuot_ext'; ext μ
      change bwd (fwd (RingQuot.mkAlgHom R rel (FreeAlgebra.ι R μ))) =
        RingQuot.mkAlgHom R rel (FreeAlgebra.ι R μ)
      have hf : fwd (RingQuot.mkAlgHom R rel (FreeAlgebra.ι R μ)) = MvPolynomial.X μ := by
        simp [fwd]
      rw [hf]
      exact @MvPolynomial.aeval_X R (RingQuot rel) (Fin D) _ commA.toCommSemiring _ _ μ)

private lemma ringQuotClassicalAlgEquiv_mkAlgHom {R : Type*} [CommRing R] {D : ℕ}
    {rel : FreeAlgebra R (Fin D) → FreeAlgebra R (Fin D) → Prop}
    {hfwd : ∀ ⦃x y : FreeAlgebra R (Fin D)⦄, rel x y →
      FreeAlgebra.lift R (MvPolynomial.X : Fin D → MvPolynomial (Fin D) R) x =
        FreeAlgebra.lift R (MvPolynomial.X : Fin D → MvPolynomial (Fin D) R) y}
    {hgen : ∀ i j : Fin D,
      RingQuot.mkAlgHom R rel (FreeAlgebra.ι R i) *
          RingQuot.mkAlgHom R rel (FreeAlgebra.ι R j) =
        RingQuot.mkAlgHom R rel (FreeAlgebra.ι R j) *
          RingQuot.mkAlgHom R rel (FreeAlgebra.ι R i)}
    (μ : Fin D) :
    ringQuotClassicalAlgEquiv rel hfwd hgen (RingQuot.mkAlgHom R rel (FreeAlgebra.ι R μ)) =
      MvPolynomial.X μ := by
  rw [ringQuotClassicalAlgEquiv]; simp

namespace CanonicalNCAlgebra

/-- Antisymmetry of $\theta$ turns the canonical commutator into the negated swapped entry. -/
theorem coord_comm_eq_neg_algebraMap {R : Type*} [CommRing R] {D : ℕ} {c : R}
    {θ : Fin D → Fin D → R} (hθ : ∀ μ ν, θ ν μ = -θ μ ν) (μ ν : Fin D) :
    (coord μ : CanonicalNCAlgebra R D c θ) * coord ν - coord ν * coord μ =
      -algebraMap R (CanonicalNCAlgebra R D c θ) (c * θ ν μ) := by
  rw [coord_comm, hθ ν μ, mul_neg, map_neg]

/-- Antisymmetry of the Lie bracket of canonical coordinates: $[x^\mu, x^\nu] + [x^\nu, x^\mu]
= 0$. -/
theorem lie_coord_add_swap {R : Type*} [CommRing R] {D : ℕ} {c : R} {θ : Fin D → Fin D → R}
    (μ ν : Fin D) :
    ⁅(coord μ : CanonicalNCAlgebra R D c θ), (coord ν : CanonicalNCAlgebra R D c θ)⁆ +
      ⁅(coord ν : CanonicalNCAlgebra R D c θ), (coord μ : CanonicalNCAlgebra R D c θ)⁆ = 0 := by
  rw [Ring.lie_def, Ring.lie_def]; abel

/-- Every canonical coordinate commutes with itself: $[x^\mu, x^\mu] = 0$. -/
theorem lie_coord_self {R : Type*} [CommRing R] {D : ℕ} {c : R} {θ : Fin D → Fin D → R}
    (μ : Fin D) :
    ⁅(coord μ : CanonicalNCAlgebra R D c θ), (coord μ : CanonicalNCAlgebra R D c θ)⁆ = 0 := by
  rw [Ring.lie_def, sub_self]

/-- Every canonical coordinate satisfies `Commute (coord μ) (coord μ)`. -/
theorem commute_coord_self {R : Type*} [CommRing R] {D : ℕ} {c : R} {θ : Fin D → Fin D → R}
    (μ : Fin D) : Commute (coord μ : CanonicalNCAlgebra R D c θ) (coord μ) :=
  Commute.refl _

/-- Consistency of the diagonal commutator with vanishing diagonal entries $\theta^{\mu\mu} = 0$.
-/
theorem algebraMap_mul_theta_diag_eq_zero {R : Type*} [CommRing R] {D : ℕ} {c : R}
    {θ : Fin D → Fin D → R} (hdiag : ∀ μ, θ μ μ = 0) (μ : Fin D) :
    algebraMap R (CanonicalNCAlgebra R D c θ) (c * θ μ μ) = 0 := by
  rw [hdiag μ, mul_zero, map_zero]

/-- Classical commutative limit at $c = 0$: `CanonicalNCAlgebra R D 0 θ` is canonically
isomorphic as an $R$-algebra to `MvPolynomial (Fin D) R`. -/
noncomputable def classicalAlgEquivOfZero (R : Type*) [CommRing R] (D : ℕ)
    (θ : Fin D → Fin D → R) : CanonicalNCAlgebra R D 0 θ ≃ₐ[R] MvPolynomial (Fin D) R :=
  ringQuotClassicalAlgEquiv (CanonicalNCRel D 0 θ)
    (by
      rintro x y ⟨μ, ν⟩
      simp [map_sub, map_mul, mul_comm])
    (fun i j ↦ by
      rw [← coord_def i, ← coord_def j]
      have hc := coord_comm (R := R) (D := D) (c := 0) (θ := θ) i j
      rw [zero_mul, map_zero] at hc
      exact sub_eq_zero.mp hc)

/-- Evaluation of `classicalAlgEquivOfZero` on coordinate generators. -/
@[simp, grind =]
theorem classicalAlgEquivOfZero_coord (R : Type*) [CommRing R] (D : ℕ) (θ : Fin D → Fin D → R)
    (μ : Fin D) : classicalAlgEquivOfZero R D θ (coord μ) = MvPolynomial.X μ := by
  rw [classicalAlgEquivOfZero, coord_def, ringQuotClassicalAlgEquiv_mkAlgHom]

/-- Evaluation of the inverse of `classicalAlgEquivOfZero` on polynomial variables. -/
@[simp, grind =]
theorem classicalAlgEquivOfZero_symm_X (R : Type*) [CommRing R] (D : ℕ) (θ : Fin D → Fin D → R)
    (μ : Fin D) : (classicalAlgEquivOfZero R D θ).symm (MvPolynomial.X μ) = coord μ := by
  rw [AlgEquiv.symm_apply_eq, classicalAlgEquivOfZero_coord]

/-- Classical commutative limit at $\theta = 0$: `CanonicalNCAlgebra R D c 0` is canonically
isomorphic as an $R$-algebra to `MvPolynomial (Fin D) R`. -/
noncomputable def classicalAlgEquivOfThetaZero (R : Type*) [CommRing R] (D : ℕ) (c : R) :
    CanonicalNCAlgebra R D c 0 ≃ₐ[R] MvPolynomial (Fin D) R :=
  ringQuotClassicalAlgEquiv (CanonicalNCRel D c 0)
    (by
      rintro x y ⟨μ, ν⟩
      simp [map_sub, map_mul, mul_comm])
    (fun i j ↦ by
      rw [← coord_def i, ← coord_def j]
      have hc := coord_comm (R := R) (D := D) (c := c) (θ := 0) i j
      rw [Pi.zero_apply, Pi.zero_apply, mul_zero, map_zero] at hc
      exact sub_eq_zero.mp hc)

/-- Evaluation of `classicalAlgEquivOfThetaZero` on coordinate generators. -/
@[simp, grind =]
theorem classicalAlgEquivOfThetaZero_coord (R : Type*) [CommRing R] (D : ℕ) (c : R)
    (μ : Fin D) : classicalAlgEquivOfThetaZero R D c (coord μ) = MvPolynomial.X μ := by
  rw [classicalAlgEquivOfThetaZero, coord_def, ringQuotClassicalAlgEquiv_mkAlgHom]

/-- Evaluation of the inverse of `classicalAlgEquivOfThetaZero` on polynomial variables. -/
@[simp, grind =]
theorem classicalAlgEquivOfThetaZero_symm_X (R : Type*) [CommRing R] (D : ℕ) (c : R)
    (μ : Fin D) : (classicalAlgEquivOfThetaZero R D c).symm (MvPolynomial.X μ) = coord μ := by
  rw [AlgEquiv.symm_apply_eq, classicalAlgEquivOfThetaZero_coord]

/-- Canonical $R$-algebra homomorphism from the two-dimensional canonical noncommutative space
with unit symplectic form into the first Weyl algebra `WeylAlgebra R Unit`, mapping
`coord 0 ↦ WeylAlgebra.D R ()` and `coord 1 ↦ WeylAlgebra.X R ()`. -/
noncomputable def toWeylAlgebra (R : Type*) [CommRing R] :
    CanonicalNCAlgebra R 2 1 ![![0, 1], ![-1, 0]] →ₐ[R] WeylAlgebra R Unit :=
  lift ![WeylAlgebra.D R (), WeylAlgebra.X R ()] fun μ ν ↦ by
    fin_cases μ <;> fin_cases ν
    · simp
    · change WeylAlgebra.D R () * WeylAlgebra.X R () -
          WeylAlgebra.X R () * WeylAlgebra.D R () = algebraMap R _ (1 * 1)
      rw [WeylAlgebra.D_mul_X_sub_X_mul_D_self, one_mul, map_one]
    · change WeylAlgebra.X R () * WeylAlgebra.D R () -
          WeylAlgebra.D R () * WeylAlgebra.X R () = algebraMap R _ (1 * (-1))
      rw [one_mul, map_neg, map_one, ← neg_sub, WeylAlgebra.D_mul_X_sub_X_mul_D_self]
    · simp

/-- Evaluation of `toWeylAlgebra` on `coord 0`. -/
@[simp, grind =]
theorem toWeylAlgebra_coord_zero (R : Type*) [CommRing R] :
    toWeylAlgebra R (coord 0) = WeylAlgebra.D R () := by
  rw [toWeylAlgebra, lift_coord]; rfl

/-- Evaluation of `toWeylAlgebra` on `coord 1`. -/
@[simp, grind =]
theorem toWeylAlgebra_coord_one (R : Type*) [CommRing R] :
    toWeylAlgebra R (coord 1) = WeylAlgebra.X R () := by
  rw [toWeylAlgebra, lift_coord]; rfl

/-- Non-triviality of canonical noncommutativity: in
`CanonicalNCAlgebra R 2 1 ![![0, 1], ![-1, 0]]` over any nontrivial commutative ring `R`,
`coord 0` and `coord 1` do not commute. -/
theorem coord_zero_mul_coord_one_ne (R : Type*) [CommRing R] [Nontrivial R] :
    (coord 0 : CanonicalNCAlgebra R 2 1 ![![0, 1], ![-1, 0]]) * coord 1 ≠ coord 1 * coord 0 := by
  intro hcomm
  have hmap := congrArg (toWeylAlgebra R) hcomm
  simp only [map_mul, toWeylAlgebra_coord_zero, toWeylAlgebra_coord_one] at hmap
  have hsub : WeylAlgebra.D R () * WeylAlgebra.X R () -
      WeylAlgebra.X R () * WeylAlgebra.D R () = 0 := sub_eq_zero.mpr hmap
  rw [WeylAlgebra.D_mul_X_sub_X_mul_D_self] at hsub
  exact one_ne_zero hsub

end CanonicalNCAlgebra

/-- General ring identity relating $(x - y)^2$ and the shifted quadratic form when $[x, y] = k$.
-/
theorem ring_sub_sq_of_commutator {A : Type*} [Ring A] {x y k : A} (hxy : x * y - y * x = k) :
    (x - y) ^ 2 = x ^ 2 - 2 * (y * x) + y ^ 2 - k := by
  have hmul : x * y = y * x + k := by rw [← hxy]; noncomm_ring
  calc
    (x - y) ^ 2 = (x - y) * (x - y) := sq (x - y)
    _ = x * x - x * y - y * x + y * y := by noncomm_ring
    _ = x ^ 2 - (y * x + k) - y * x + y ^ 2 := by rw [sq, sq, hmul]
    _ = x ^ 2 - 2 * (y * x) + y ^ 2 - k := by noncomm_ring

/-- Equivalence $(x - y)^2 = 0 \iff x^2 - 2yx + y^2 = k$ in any ring with $[x, y] = k$. -/
theorem ring_sub_sq_eq_zero_iff {A : Type*} [Ring A] {x y k : A} (hxy : x * y - y * x = k) :
    (x - y) ^ 2 = 0 ↔ x ^ 2 - 2 * (y * x) + y ^ 2 = k := by
  rw [ring_sub_sq_of_commutator hxy, sub_eq_zero]

/-- Specialization of $(x - y)^2 = x^2 - 2yx + y^2 - k$ to the 2D canonical noncommutative
algebra. -/
theorem CanonicalNCAlgebra.coord_sub_sq {R : Type*} [CommRing R] (k : R) :
    ((CanonicalNCAlgebra.coord 0 - CanonicalNCAlgebra.coord 1 :
        CanonicalNCAlgebra R 2 k ![![0, 1], ![-1, 0]]) ^ 2) =
      (CanonicalNCAlgebra.coord 0 : CanonicalNCAlgebra R 2 k ![![0, 1], ![-1, 0]]) ^ 2 -
        2 * (CanonicalNCAlgebra.coord 1 * CanonicalNCAlgebra.coord 0) +
        CanonicalNCAlgebra.coord 1 ^ 2 - algebraMap R _ k := by
  refine ring_sub_sq_of_commutator ?_
  rw [CanonicalNCAlgebra.coord_comm (R := R) (D := 2) (c := k) 0 1]; simp

/-- Specialization of $(x - y)^2 = 0 \iff x^2 - 2yx + y^2 = k$ to the 2D canonical noncommutative
algebra. -/
theorem CanonicalNCAlgebra.coord_sub_sq_eq_zero_iff {R : Type*} [CommRing R] (k : R) :
    ((CanonicalNCAlgebra.coord 0 - CanonicalNCAlgebra.coord 1 :
        CanonicalNCAlgebra R 2 k ![![0, 1], ![-1, 0]]) ^ 2) = 0 ↔
      (CanonicalNCAlgebra.coord 0 : CanonicalNCAlgebra R 2 k ![![0, 1], ![-1, 0]]) ^ 2 -
          2 * (CanonicalNCAlgebra.coord 1 * CanonicalNCAlgebra.coord 0) +
          CanonicalNCAlgebra.coord 1 ^ 2 =
        algebraMap R _ k := by
  refine ring_sub_sq_eq_zero_iff ?_
  rw [CanonicalNCAlgebra.coord_comm (R := R) (D := 2) (c := k) 0 1]; simp

/-- The classical zero locus of $(p_0 - p_1)^2 = 0$ is the main diagonal $\{p \mid p_0 = p_1\}$.
-/
theorem commutativeDiagLocus_eq_diag :
    commutativeDiagLocus = {p : EuclideanSpace ℝ (Fin 2) | p 0 = p 1} := by
  ext p; rw [mem_commutativeDiagLocus, Set.mem_ofPred_eq, sq_eq_zero_iff, sub_eq_zero]

/-- At $k = 0$, the smeared locus recovers the classical diagonal locus. -/
theorem canonicalSmearedLocus_zero : canonicalSmearedLocus 0 = commutativeDiagLocus := by
  ext p
  rw [mem_canonicalSmearedLocus, mem_commutativeDiagLocus]
  rw [show p 0 ^ 2 - 2 * p 1 * p 0 + p 1 ^ 2 = (p 0 - p 1) ^ 2 by ring]

/-- For $k \ge 0$, the smeared locus decomposes into the union of the two parallel lines
$p_0 - p_1 = \sqrt{k}$ and $p_0 - p_1 = -\sqrt{k}$. -/
theorem canonicalSmearedLocus_eq_union {k : ℝ} (hk : 0 ≤ k) :
    canonicalSmearedLocus k = euclideanLinePos k ∪ euclideanLineNeg k := by
  ext p
  rw [mem_canonicalSmearedLocus, Set.mem_union, mem_euclideanLinePos, mem_euclideanLineNeg]
  have hsq : (p 0 - p 1) ^ 2 = k ↔ (p 0 - p 1) ^ 2 = √k ^ 2 := by rw [Real.sq_sqrt hk]
  rw [show p 0 ^ 2 - 2 * p 1 * p 0 + p 1 ^ 2 = (p 0 - p 1) ^ 2 by ring, hsq,
    sq_eq_sq_iff_eq_or_eq_neg]

/-- For $k > 0$, the two parallel smeared lines are disjoint. -/
theorem euclideanLinePos_disjoint_neg {k : ℝ} (hk : 0 < k) :
    Disjoint (euclideanLinePos k) (euclideanLineNeg k) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [mem_euclideanLinePos] at hp; rw [mem_euclideanLineNeg] at hq
  have hsqrt : 0 < √k := Real.sqrt_pos.mpr hk
  linarith

/-- The positive smeared line is nonempty for every parameter $k$. -/
theorem euclideanLinePos_nonempty (k : ℝ) : (euclideanLinePos k).Nonempty := by
  refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![√k, 0], ?_⟩
  rw [mem_euclideanLinePos]; simp

/-- The negative smeared line is nonempty for every parameter $k$. -/
theorem euclideanLineNeg_nonempty (k : ℝ) : (euclideanLineNeg k).Nonempty := by
  refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![-√k, 0], ?_⟩
  rw [mem_euclideanLineNeg]; simp

/-- At $k = 0$, `euclideanLinePos 0` coincides with `commutativeDiagLocus`. -/
theorem euclideanLinePos_zero : euclideanLinePos 0 = commutativeDiagLocus := by
  ext p; rw [mem_euclideanLinePos, Real.sqrt_zero, commutativeDiagLocus_eq_diag,
    Set.mem_ofPred_eq, sub_eq_zero]

/-- At $k = 0$, `euclideanLineNeg 0` coincides with `commutativeDiagLocus`. -/
theorem euclideanLineNeg_zero : euclideanLineNeg 0 = commutativeDiagLocus := by
  ext p; rw [mem_euclideanLineNeg, Real.sqrt_zero, neg_zero, commutativeDiagLocus_eq_diag,
    Set.mem_ofPred_eq, sub_eq_zero]

/-- For $k < 0$, the smeared planar locus is empty. -/
theorem canonicalSmearedLocus_of_neg {k : ℝ} (hk : k < 0) : canonicalSmearedLocus k = ∅ := by
  ext p
  rw [mem_canonicalSmearedLocus, Set.mem_empty_iff_false, iff_false]
  rw [show p 0 ^ 2 - 2 * p 1 * p 0 + p 1 ^ 2 = (p 0 - p 1) ^ 2 by ring]
  have hsq : 0 ≤ (p 0 - p 1) ^ 2 := sq_nonneg _
  linarith

/-- Exact Euclidean distance from any point on `euclideanLinePos k` to `euclideanLineNeg k` is
$\sqrt{2k}$ for every $k \ge 0$. -/
theorem infDist_euclideanLinePos_neg {k : ℝ} (hk : 0 ≤ k) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ euclideanLinePos k) : Metric.infDist p (euclideanLineNeg k) = √(2 * k) := by
  rw [mem_euclideanLinePos] at hp
  let q : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0 - √k, p 1 + √k]
  have hq_mem : q ∈ euclideanLineNeg k := by
    rw [mem_euclideanLineNeg]; change (p 0 - √k) - (p 1 + √k) = -√k; linarith
  have hdist_q : dist p q = √(2 * k) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have hq0 : q 0 = p 0 - √k := rfl
    have hq1 : q 1 = p 1 + √k := rfl
    rw [hq0, hq1, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    rw [show (p 0 - (p 0 - √k)) ^ 2 + (p 1 - (p 1 + √k)) ^ 2 = 2 * √k ^ 2 by ring,
      Real.sq_sqrt hk]
  have hle : Metric.infDist p (euclideanLineNeg k) ≤ √(2 * k) :=
    hdist_q ▸ Metric.infDist_le_dist_of_mem hq_mem
  have hge : √(2 * k) ≤ Metric.infDist p (euclideanLineNeg k) := by
    refine (Metric.le_infDist (euclideanLineNeg_nonempty k)).mpr fun r hr ↦ ?_
    rw [mem_euclideanLineNeg] at hr
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    refine Real.sqrt_le_sqrt ?_
    have hdiff : (p 0 - r 0) - (p 1 - r 1) = 2 * √k := by linarith
    have hid : 2 * ((p 0 - r 0) ^ 2 + (p 1 - r 1) ^ 2) =
        ((p 0 - r 0) - (p 1 - r 1)) ^ 2 + ((p 0 - r 0) + (p 1 - r 1)) ^ 2 := by ring
    have hsq1 : ((p 0 - r 0) - (p 1 - r 1)) ^ 2 = 4 * k := by
      rw [hdiff, mul_pow, Real.sq_sqrt hk]; norm_num
    have hsq2 : 0 ≤ ((p 0 - r 0) + (p 1 - r 1)) ^ 2 := sq_nonneg _
    linarith
  exact le_antisymm hle hge

/-- Counterexample showing that the Euclidean separation $\sqrt{2k}$ between the two smeared
lines is not proportional to $k$ over $k > 0$. -/
theorem not_exists_linear_sep_constant : ¬ ∃ c : ℝ, ∀ k : ℝ, 0 < k → √(2 * k) = c * k := by
  rintro ⟨c, hc⟩
  have h1 : √2 = c := by simpa using hc 1 one_pos
  have h4 : √8 = 4 * c := by
    have h := hc 4 (by norm_num)
    rw [show (2 : ℝ) * 4 = 8 by norm_num] at h; linarith
  have h8 : √8 = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-! ### Lie-Type Noncommutativity and Deformation Counterexample -/

/-- The commutator of Lie-type coordinates in `UniversalEnvelopingAlgebra R L` equals the
canonical embedding of their Lie bracket: $[x^\mu, x^\nu] = \iota([b_\mu, b_\nu])$. -/
theorem lieCoord_comm {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {D : ℕ}
    (b : Fin D → L) (μ ν : Fin D) :
    lieCoord (R := R) b μ * lieCoord b ν - lieCoord b ν * lieCoord b μ =
      UniversalEnvelopingAlgebra.ι R ⁅b μ, b ν⁆ := by
  rw [lieCoord_def, lieCoord_def]
  exact TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie
    (AlgHom.id R (UniversalEnvelopingAlgebra R L)) (b μ) (b ν)

/-- Structure-constant expansion of the commutator of Lie-type coordinates in
`UniversalEnvelopingAlgebra R L`. -/
theorem lieCoord_comm_structureConstants {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {D : ℕ} (b : Fin D → L) (c : R) (f : Fin D → Fin D → Fin D → R)
    (hf : ∀ μ ν, ⁅b μ, b ν⁆ = ∑ ρ : Fin D, (c * f μ ν ρ) • b ρ) (μ ν : Fin D) :
    lieCoord (R := R) b μ * lieCoord b ν - lieCoord b ν * lieCoord b μ =
      ∑ ρ : Fin D, (c * f μ ν ρ) • lieCoord (R := R) b ρ := by
  rw [lieCoord_comm, hf μ ν, map_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [map_smul, lieCoord_def]

/-- If `L` is an abelian Lie algebra, its universal enveloping algebra
`UniversalEnvelopingAlgebra R L` is commutative. -/
theorem universalEnvelopingAlgebra_mul_comm_of_isLieAbelian {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [IsLieAbelian L] (a b : UniversalEnvelopingAlgebra R L) :
    a * b = b * a := by
  have hcomm : ∀ x y : UniversalEnvelopingAlgebra R L, Commute x y := by
    intro x
    induction x using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | ι u =>
      intro y
      induction y using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
      | ι v =>
        exact TauCeti.UniversalEnvelopingAlgebra.commute_of_lie_eq_zero
          (AlgHom.id R (UniversalEnvelopingAlgebra R L)) (trivial_lie_zero L L u v)
      | algebraMap r => exact Algebra.commute_algebraMap_right r _
      | add _ _ hy₁ hy₂ => exact hy₁.add_right hy₂
      | mul _ _ hy₁ hy₂ => exact hy₁.mul_right hy₂
    | algebraMap r => intro y; exact Algebra.commute_algebraMap_left r y
    | add _ _ hx₁ hx₂ => intro y; exact (hx₁ y).add_left (hx₂ y)
    | mul _ _ hx₁ hx₂ => intro y; exact (hx₁ y).mul_left (hx₂ y)
  exact hcomm a b

/-- Non-abelian realization of Lie-type coordinates on the 3-dimensional Heisenberg Lie algebra
`TauCeti.heisenberg R` over any nontrivial commutative ring `R`. -/
theorem lieCoord_heisenberg_noncomm (R : Type*) [CommRing R] [Nontrivial R] :
    let b : Fin 3 → TauCeti.heisenberg R :=
      ![TauCeti.heisenbergX R, TauCeti.heisenbergY R, TauCeti.heisenbergZ R]
    lieCoord (R := R) b 0 * lieCoord b 1 ≠ lieCoord b 1 * lieCoord b 0 := by
  intro b hcomm
  have hsub : lieCoord (R := R) b 0 * lieCoord b 1 - lieCoord b 1 * lieCoord b 0 = 0 :=
    sub_eq_zero.mpr hcomm
  rw [lieCoord_comm] at hsub
  have hb0 : b 0 = TauCeti.heisenbergX R := rfl
  have hb1 : b 1 = TauCeti.heisenbergY R := rfl
  rw [hb0, hb1, TauCeti.lie_heisenbergX_heisenbergY] at hsub
  let _ := LieRing.ofAssociativeRing (A := Matrix (Fin 3) (Fin 3) R)
  let _ := LieAlgebra.ofAssociativeAlgebra (A := Matrix (Fin 3) (Fin 3) R) (R := R)
  let rep : UniversalEnvelopingAlgebra R (TauCeti.heisenberg R) →ₐ[R]
      Matrix (Fin 3) (Fin 3) R :=
    UniversalEnvelopingAlgebra.lift R (TauCeti.heisenberg R).incl
  have hmat := congrArg rep hsub
  simp only [map_zero, rep, UniversalEnvelopingAlgebra.lift_ι_apply, LieSubalgebra.coe_incl,
    TauCeti.coe_heisenbergZ] at hmat
  have h02 := congrFun (congrFun hmat 0) 2
  simp at h02

/-- Concrete 1-parameter Lie bracket family on `Fin 3 → ℝ`, giving the abelian bracket at
$\varepsilon = 0$ and the Heisenberg bracket for $\varepsilon \ne 0$. -/
def deformedHeisenbergBracket (ε : ℝ) (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, 0, ε * (u 0 * v 1 - u 1 * v 0)]

/-- Unfolding lemma for `deformedHeisenbergBracket`. -/
theorem deformedHeisenbergBracket_def (ε : ℝ) (u v : Fin 3 → ℝ) :
    deformedHeisenbergBracket ε u v = ![0, 0, ε * (u 0 * v 1 - u 1 * v 0)] := by
  rfl

/-- Zeroth coordinate of `deformedHeisenbergBracket`. -/
@[simp, grind =]
theorem deformedHeisenbergBracket_zero (ε : ℝ) (u v : Fin 3 → ℝ) :
    deformedHeisenbergBracket ε u v 0 = 0 := by
  rw [deformedHeisenbergBracket_def]; rfl

/-- First coordinate of `deformedHeisenbergBracket`. -/
@[simp, grind =]
theorem deformedHeisenbergBracket_one (ε : ℝ) (u v : Fin 3 → ℝ) :
    deformedHeisenbergBracket ε u v 1 = 0 := by
  rw [deformedHeisenbergBracket_def]; rfl

/-- Second coordinate of `deformedHeisenbergBracket`. -/
@[simp, grind =]
theorem deformedHeisenbergBracket_two (ε : ℝ) (u v : Fin 3 → ℝ) :
    deformedHeisenbergBracket ε u v 2 = ε * (u 0 * v 1 - u 1 * v 0) := by
  rw [deformedHeisenbergBracket_def]; rfl

private lemma fin3_eq_iff {f g : Fin 3 → ℝ} :
    f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, fun ⟨h0, h1, h2⟩ ↦ by
    funext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2⟩

/-- Three-dimensional real vector space equipped with the 1-parameter deformed Heisenberg Lie
bracket `deformedHeisenbergBracket ε`. -/
@[ext]
structure DeformedHeisenberg (ε : ℝ) where
  /-- Underlying coordinate vector in `Fin 3 → ℝ`. -/
  toFun : Fin 3 → ℝ

namespace DeformedHeisenberg

instance instZero (ε : ℝ) : Zero (DeformedHeisenberg ε) := ⟨⟨0⟩⟩
instance instAdd (ε : ℝ) : Add (DeformedHeisenberg ε) := ⟨fun x y ↦ ⟨x.toFun + y.toFun⟩⟩
instance instNeg (ε : ℝ) : Neg (DeformedHeisenberg ε) := ⟨fun x ↦ ⟨-x.toFun⟩⟩
instance instSub (ε : ℝ) : Sub (DeformedHeisenberg ε) := ⟨fun x y ↦ ⟨x.toFun - y.toFun⟩⟩
instance instSMul (ε : ℝ) : SMul ℝ (DeformedHeisenberg ε) := ⟨fun r x ↦ ⟨r • x.toFun⟩⟩

instance instBracket (ε : ℝ) : Bracket (DeformedHeisenberg ε) (DeformedHeisenberg ε) :=
  ⟨fun x y ↦ ⟨deformedHeisenbergBracket ε x.toFun y.toFun⟩⟩

/-- Coordinate projection of `0` in `DeformedHeisenberg ε`. -/
@[simp, grind =] theorem toFun_zero (ε : ℝ) : (0 : DeformedHeisenberg ε).toFun = 0 := rfl

/-- Coordinate projection of `x + y` in `DeformedHeisenberg ε`. -/
@[simp, grind =]
theorem toFun_add {ε : ℝ} (x y : DeformedHeisenberg ε) : (x + y).toFun = x.toFun + y.toFun := rfl

/-- Coordinate projection of `-x` in `DeformedHeisenberg ε`. -/
@[simp, grind =]
theorem toFun_neg {ε : ℝ} (x : DeformedHeisenberg ε) : (-x).toFun = -x.toFun := rfl

/-- Coordinate projection of `x - y` in `DeformedHeisenberg ε`. -/
@[simp, grind =]
theorem toFun_sub {ε : ℝ} (x y : DeformedHeisenberg ε) : (x - y).toFun = x.toFun - y.toFun := rfl

/-- Coordinate projection of `r • x` in `DeformedHeisenberg ε`. -/
@[simp, grind =]
theorem toFun_smul {ε : ℝ} (r : ℝ) (x : DeformedHeisenberg ε) :
    (r • x).toFun = r • x.toFun := rfl

/-- Coordinate projection of the Lie bracket `⁅x, y⁆` in `DeformedHeisenberg ε`. -/
@[simp, grind =]
theorem toFun_bracket {ε : ℝ} (x y : DeformedHeisenberg ε) :
    ⁅x, y⁆.toFun = deformedHeisenbergBracket ε x.toFun y.toFun := rfl

private lemma ext_three {ε : ℝ} {x y : DeformedHeisenberg ε} :
    x = y ↔ x.toFun 0 = y.toFun 0 ∧ x.toFun 1 = y.toFun 1 ∧ x.toFun 2 = y.toFun 2 := by
  rw [DeformedHeisenberg.ext_iff, fin3_eq_iff]

instance instAddCommGroup (ε : ℝ) : AddCommGroup (DeformedHeisenberg ε) where
  add_assoc a b c := by ext i; simp [add_assoc]
  zero_add a := by ext i; simp
  add_zero a := by ext i; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext i; simp
  add_comm a b := by ext i; simp [add_comm]
  sub_eq_add_neg a b := by ext i; simp [sub_eq_add_neg]

instance instModule (ε : ℝ) : Module ℝ (DeformedHeisenberg ε) where
  one_smul a := by ext i; simp
  mul_smul r s a := by ext i; simp [mul_assoc]
  smul_zero r := by ext i; simp
  smul_add r a b := by ext i; simp [mul_add]
  add_smul r s a := by ext i; simp [add_mul]
  zero_smul a := by ext i; simp

instance instLieRing (ε : ℝ) : LieRing (DeformedHeisenberg ε) where
  add_lie a b c := by rw [ext_three]; exact ⟨by simp, by simp, by simp; ring⟩
  lie_add a b c := by rw [ext_three]; exact ⟨by simp, by simp, by simp; ring⟩
  lie_self a := by
    rw [ext_three]
    refine ⟨by simp, by simp, ?_⟩
    simp only [toFun_bracket, toFun_zero, deformedHeisenbergBracket_two, Pi.zero_apply]
    ring
  leibniz_lie a b c := by rw [ext_three]; exact ⟨by simp, by simp, by simp⟩

instance instLieAlgebra (ε : ℝ) : LieAlgebra ℝ (DeformedHeisenberg ε) where
  lie_smul r a b := by rw [ext_three]; exact ⟨by simp, by simp, by simp; ring⟩

end DeformedHeisenberg

/-- At $\varepsilon = 0$, `DeformedHeisenberg 0` is an abelian Lie algebra. -/
theorem isLieAbelian_deformedHeisenberg_zero : IsLieAbelian (DeformedHeisenberg 0) := by
  refine ⟨fun x y ↦ DeformedHeisenberg.ext_three.mpr ?_⟩
  exact ⟨by simp, by simp, by simp⟩

private lemma heisenbergEquivFun_symm_01 (a b c : ℝ) :
    ((TauCeti.heisenbergEquivFun ℝ).symm ![a, b, c] : Matrix (Fin 3) (Fin 3) ℝ) 0 1 = a := by
  have h := TauCeti.heisenbergEquivFun_apply ((TauCeti.heisenbergEquivFun ℝ).symm ![a, b, c])
  rw [LinearEquiv.apply_symm_apply] at h; exact (congrFun h 0).symm

private lemma heisenbergEquivFun_symm_12 (a b c : ℝ) :
    ((TauCeti.heisenbergEquivFun ℝ).symm ![a, b, c] : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = b := by
  have h := TauCeti.heisenbergEquivFun_apply ((TauCeti.heisenbergEquivFun ℝ).symm ![a, b, c])
  rw [LinearEquiv.apply_symm_apply] at h; exact (congrFun h 1).symm

private lemma heisenbergEquivFun_symm_02 (a b c : ℝ) :
    ((TauCeti.heisenbergEquivFun ℝ).symm ![a, b, c] : Matrix (Fin 3) (Fin 3) ℝ) 0 2 = c := by
  have h := TauCeti.heisenbergEquivFun_apply ((TauCeti.heisenbergEquivFun ℝ).symm ![a, b, c])
  rw [LinearEquiv.apply_symm_apply] at h; exact (congrFun h 2).symm

/-- For every $\varepsilon \ne 0$, `DeformedHeisenberg ε` is isomorphic as a real Lie algebra to
`TauCeti.heisenberg ℝ`. -/
noncomputable def deformedHeisenbergEquivHeisenberg {ε : ℝ} (hε : ε ≠ 0) :
    DeformedHeisenberg ε ≃ₗ⁅ℝ⁆ TauCeti.heisenberg ℝ :=
  { toFun := fun x ↦
      (TauCeti.heisenbergEquivFun ℝ).symm ![x.toFun 0, x.toFun 1, ε⁻¹ * x.toFun 2]
    invFun := fun A ↦
      ⟨![(A : Matrix (Fin 3) (Fin 3) ℝ) 0 1, (A : Matrix (Fin 3) (Fin 3) ℝ) 1 2,
         ε * (A : Matrix (Fin 3) (Fin 3) ℝ) 0 2]⟩
    left_inv := fun x ↦ by
      dsimp only; rw [DeformedHeisenberg.ext_three]
      exact ⟨heisenbergEquivFun_symm_01 _ _ _, heisenbergEquivFun_symm_12 _ _ _,
        by change ε * _ = _; rw [heisenbergEquivFun_symm_02, mul_inv_cancel_left₀ hε]⟩
    right_inv := fun A ↦ by
      dsimp only; apply (TauCeti.heisenbergEquivFun ℝ).injective
      rw [LinearEquiv.apply_symm_apply, TauCeti.heisenbergEquivFun_apply, fin3_eq_iff]
      exact ⟨rfl, rfl, inv_mul_cancel_left₀ hε _⟩
    map_add' := fun x y ↦ by
      rw [← map_add]; congr 1; rw [fin3_eq_iff]; exact ⟨rfl, rfl, by simp [mul_add]⟩
    map_smul' := fun r x ↦ by
      rw [← map_smul, RingHom.id_apply]; congr 1; rw [fin3_eq_iff]
      exact ⟨rfl, rfl, by simp; ring⟩
    map_lie' := fun {x y} ↦ by
      apply (TauCeti.heisenbergEquivFun ℝ).injective
      rw [LinearEquiv.apply_symm_apply, TauCeti.lie_eq_smul_heisenbergZ,
        heisenbergEquivFun_symm_01, heisenbergEquivFun_symm_12, heisenbergEquivFun_symm_01,
        heisenbergEquivFun_symm_12, map_smul, TauCeti.heisenbergEquivFun_apply,
        TauCeti.coe_heisenbergZ, fin3_eq_iff]
      refine ⟨by simp [Fin.ext_iff], by simp [Fin.ext_iff], ?_⟩
      change ε⁻¹ * ⁅x, y⁆.toFun 2 =
        (x.toFun 0 * y.toFun 1 - y.toFun 0 * x.toFun 1) *
          Matrix.single (0 : Fin 3) 2 (1 : ℝ) 0 2
      simp only [DeformedHeisenberg.toFun_bracket, deformedHeisenbergBracket_two,
        Matrix.single_apply, and_self, ↓reduceIte, mul_one, inv_mul_cancel_left₀ hε]
      ring }

/-- Existence of a Lie-algebra isomorphism `DeformedHeisenberg ε ≃ₗ⁅ℝ⁆ TauCeti.heisenberg ℝ`
for every $\varepsilon \ne 0$. -/
theorem nonempty_deformedHeisenberg_lieEquiv_heisenberg {ε : ℝ} (hε : ε ≠ 0) :
    Nonempty (DeformedHeisenberg ε ≃ₗ⁅ℝ⁆ TauCeti.heisenberg ℝ) :=
  ⟨deformedHeisenbergEquivHeisenberg hε⟩

/-- For every $\varepsilon \ne 0$, `DeformedHeisenberg ε` is non-abelian. -/
theorem not_isLieAbelian_deformedHeisenberg {ε : ℝ} (hε : ε ≠ 0) :
    ¬ IsLieAbelian (DeformedHeisenberg ε) := by
  intro hab
  let x : DeformedHeisenberg ε := ⟨![1, 0, 0]⟩
  let y : DeformedHeisenberg ε := ⟨![0, 1, 0]⟩
  have hzero : ⁅x, y⁆ = 0 := trivial_lie_zero (DeformedHeisenberg ε) (DeformedHeisenberg ε) x y
  have h2 := congrArg (fun z : DeformedHeisenberg ε ↦ z.toFun 2) hzero
  simp only [DeformedHeisenberg.toFun_bracket, DeformedHeisenberg.toFun_zero,
    deformedHeisenbergBracket_two, x, y, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.zero_apply, mul_one, mul_zero, sub_zero] at h2
  exact hε h2

/-- Counterexample refuting general Lie-algebra rigidity: for every $\varepsilon \ne 0$,
`DeformedHeisenberg 0` is not isomorphic as a real Lie algebra to `DeformedHeisenberg ε`. -/
theorem not_nonempty_deformedHeisenberg_zero_lieEquiv {ε : ℝ} (hε : ε ≠ 0) :
    ¬ Nonempty (DeformedHeisenberg 0 ≃ₗ⁅ℝ⁆ DeformedHeisenberg ε) := by
  rintro ⟨e⟩
  have hab : IsLieAbelian (DeformedHeisenberg ε) :=
    e.surjective.isLieAbelian isLieAbelian_deformedHeisenberg_zero
  exact not_isLieAbelian_deformedHeisenberg hε hab

/-! ### $q$-Deformations and $R$-Matrix Quantum Spaces -/

namespace RMatrixAlgebra

/-- Contracting any family `f : Fin n → Fin n → A` against `flipRMatrix μ ν` extracts `f ν μ`. -/
theorem sum_flipRMatrix_smul {K : Type*} [Semiring K] {n : ℕ} {A : Type*} [AddCommMonoid A]
    [Module K A] (f : Fin n → Fin n → A) (μ ν : Fin n) :
    ∑ σ : Fin n, ∑ τ : Fin n, flipRMatrix (K := K) μ ν σ τ • f σ τ = f ν μ := by
  have hinner : ∀ σ : Fin n,
      (∑ τ : Fin n, flipRMatrix (K := K) μ ν σ τ • f σ τ) = if ν = σ then f σ μ else 0 := by
    intro σ
    rw [Finset.sum_eq_single μ]
    · simp only [flipRMatrix_apply, ↓reduceIte, one_mul]; split_ifs <;> simp
    · intro τ _ hτ; simp [flipRMatrix_apply, hτ.symm]
    · intro hμ; exact absurd (Finset.mem_univ μ) hμ
  simp_rw [hinner]
  rw [Finset.sum_eq_single ν]
  · simp
  · intro σ _ hσ; simp [hσ.symm]
  · intro hν; exact absurd (Finset.mem_univ ν) hν

private lemma sum_qTensor_smul {K : Type*} [CommRing K] {n : ℕ} {A : Type*} [AddCommGroup A]
    [Module K A] (qInv : K) (Rmat : Fin n → Fin n → Fin n → Fin n → K)
    (f : Fin n → Fin n → A) (μ ν : Fin n) :
    ∑ σ : Fin n, ∑ τ : Fin n, qTensor qInv Rmat μ ν σ τ • f σ τ =
      (qInv • ∑ σ : Fin n, ∑ τ : Fin n, Rmat μ ν σ τ • f σ τ) - f ν μ := by
  have hsum : ∀ σ τ : Fin n,
      qTensor qInv Rmat μ ν σ τ • f σ τ =
        (qInv * Rmat μ ν σ τ) • f σ τ - flipRMatrix (K := K) μ ν σ τ • f σ τ := by
    intro σ τ; rw [qTensor_def, sub_smul]
  simp_rw [hsum, Finset.sum_sub_distrib, sum_flipRMatrix_smul, Finset.smul_sum, mul_smul]

/-- Commutator expansion in `RMatrixAlgebra K n qInv Rmat`:
$[x^\mu, x^\nu] = \sum_{\sigma,\tau} Q^{\mu\nu}_{\sigma\tau} x^\sigma x^\tau$. -/
theorem coord_comm {K : Type*} [CommRing K] {n : ℕ} {qInv : K}
    {Rmat : Fin n → Fin n → Fin n → Fin n → K} (μ ν : Fin n) :
    (coord μ : RMatrixAlgebra K n qInv Rmat) * coord ν - coord ν * coord μ =
      ∑ σ : Fin n, ∑ τ : Fin n, qTensor qInv Rmat μ ν σ τ •
        ((coord σ : RMatrixAlgebra K n qInv Rmat) * coord τ) := by
  rw [sum_qTensor_smul, ← coord_mul_coord]

/-- Universal characterization: a family `f : Fin n → A` satisfies the quadratic $R$-matrix
relations iff it satisfies the $Q$-tensor commutator relations. -/
theorem rel_iff_comm {K : Type*} [CommRing K] {n : ℕ} {qInv : K}
    {Rmat : Fin n → Fin n → Fin n → Fin n → K} {A : Type*} [Ring A] [Algebra K A]
    (f : Fin n → A) :
    (∀ μ ν, f μ * f ν =
        qInv • ∑ σ : Fin n, ∑ τ : Fin n, Rmat μ ν σ τ • (f σ * f τ)) ↔
      (∀ μ ν, f μ * f ν - f ν * f μ =
        ∑ σ : Fin n, ∑ τ : Fin n, qTensor qInv Rmat μ ν σ τ • (f σ * f τ)) := by
  constructor
  · intro h μ ν; rw [sum_qTensor_smul, ← h μ ν]
  · intro h μ ν; have hμν := h μ ν; rw [sum_qTensor_smul] at hμν; exact sub_left_inj.mp hμν

end RMatrixAlgebra

/-- At $q = 1$ with the flip $R$-matrix, the commutator tensor `qTensor` vanishes identically. -/
theorem qTensor_one_flipRMatrix {K : Type*} [Ring K] {n : ℕ} :
    qTensor (1 : K) (flipRMatrix (K := K) (n := n)) = 0 := by
  funext μ ν σ τ; rw [qTensor_def, one_mul, sub_self]; rfl

/-- Pointwise vanishing of `qTensor 1 flipRMatrix`. -/
@[simp, grind =]
theorem qTensor_one_flipRMatrix_apply {K : Type*} [Ring K] {n : ℕ} (μ ν σ τ : Fin n) :
    qTensor (1 : K) (flipRMatrix (K := K) (n := n)) μ ν σ τ = 0 := by
  rw [qTensor_one_flipRMatrix]; rfl

/-- Classical limit at $q = 1$ with the flip $R$-matrix: `RMatrixAlgebra K n 1 flipRMatrix` is
canonically isomorphic as a $K$-algebra to `MvPolynomial (Fin n) K`. -/
noncomputable def RMatrixAlgebra.classicalAlgEquiv (K : Type*) [CommRing K] (n : ℕ) :
    RMatrixAlgebra K n 1 flipRMatrix ≃ₐ[K] MvPolynomial (Fin n) K :=
  ringQuotClassicalAlgEquiv (RMatrixRel n 1 flipRMatrix)
    (by
      rintro x y ⟨μ, ν⟩
      simp only [map_mul, map_smul, map_sum, FreeAlgebra.lift_ι_apply, one_smul]
      rw [RMatrixAlgebra.sum_flipRMatrix_smul (fun σ τ ↦ MvPolynomial.X σ * MvPolynomial.X τ),
        mul_comm])
    (fun i j ↦ by
      rw [← RMatrixAlgebra.coord_def i, ← RMatrixAlgebra.coord_def j]
      have hc := RMatrixAlgebra.coord_comm (K := K) (n := n) (qInv := 1) (Rmat := flipRMatrix) i j
      simp only [qTensor_one_flipRMatrix_apply, zero_smul, Finset.sum_const_zero] at hc
      exact sub_eq_zero.mp hc)

/-- Evaluation of `RMatrixAlgebra.classicalAlgEquiv` on coordinate generators. -/
@[simp, grind =]
theorem RMatrixAlgebra.classicalAlgEquiv_coord (K : Type*) [CommRing K] (n : ℕ) (μ : Fin n) :
    RMatrixAlgebra.classicalAlgEquiv K n (RMatrixAlgebra.coord μ) = MvPolynomial.X μ := by
  rw [RMatrixAlgebra.classicalAlgEquiv, RMatrixAlgebra.coord_def,
    ringQuotClassicalAlgEquiv_mkAlgHom]

/-- Evaluation of the inverse of `RMatrixAlgebra.classicalAlgEquiv` on polynomial variables. -/
@[simp, grind =]
theorem RMatrixAlgebra.classicalAlgEquiv_symm_X (K : Type*) [CommRing K] (n : ℕ) (μ : Fin n) :
    (RMatrixAlgebra.classicalAlgEquiv K n).symm (MvPolynomial.X μ) = RMatrixAlgebra.coord μ := by
  rw [AlgEquiv.symm_apply_eq, RMatrixAlgebra.classicalAlgEquiv_coord]

/-- Hecke quadratic relation $(\hat{R} - q I)(\hat{R} + q^{-1} I) = 0$ for `heckeOperator q`. -/
theorem heckeOperator_quadratic {K : Type*} [CommRing K] (q : Kˣ) :
    (heckeOperator q - (q : K) • LinearMap.id) ∘ₗ
        (heckeOperator q + ((q⁻¹ : Kˣ) : K) • LinearMap.id) = 0 := by
  ext v p
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.zero_apply, Pi.zero_apply, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, heckeOperator_apply, Fin.sum_univ_two]
  have hq : (q : K) * ((q⁻¹ : Kˣ) : K) = 1 := Units.mul_inv q
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [hq]

private lemma quantumPlane_hecke_rel {K : Type*} [CommRing K] (q : Kˣ) (μ ν : Fin 2) :
    (![TauCeti.QuantumPlane.x (q : K), TauCeti.QuantumPlane.y (q : K)] μ) *
        (![TauCeti.QuantumPlane.x (q : K), TauCeti.QuantumPlane.y (q : K)] ν) =
      ((q⁻¹ : Kˣ) : K) • ∑ σ : Fin 2, ∑ τ : Fin 2,
        heckeRMatrix q μ ν σ τ •
          ((![TauCeti.QuantumPlane.x (q : K), TauCeti.QuantumPlane.y (q : K)] σ) *
            (![TauCeti.QuantumPlane.x (q : K), TauCeti.QuantumPlane.y (q : K)] τ)) := by
  have hyx : TauCeti.QuantumPlane.y (q : K) * TauCeti.QuantumPlane.x (q : K) =
      ((q⁻¹ : Kˣ) : K) • (TauCeti.QuantumPlane.x (q : K) * TauCeti.QuantumPlane.y (q : K)) := by
    rw [TauCeti.QuantumPlane.x_mul_y, smul_smul, Units.inv_mul, one_smul]
  fin_cases μ <;> fin_cases ν <;> simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, heckeRMatrix_00_00, heckeRMatrix_00_01,
    heckeRMatrix_00_10, heckeRMatrix_00_11, heckeRMatrix_01_00, heckeRMatrix_01_01,
    heckeRMatrix_01_10, heckeRMatrix_01_11, heckeRMatrix_10_00, heckeRMatrix_10_01,
    heckeRMatrix_10_10, heckeRMatrix_10_11, heckeRMatrix_11_00, heckeRMatrix_11_01,
    heckeRMatrix_11_10, heckeRMatrix_11_11, zero_smul, one_smul, zero_add, add_zero]
  · rw [smul_smul, Units.inv_mul, one_smul]
  · rw [hyx, sub_smul, sub_add_cancel, smul_smul, Units.inv_mul, one_smul]
  · exact hyx
  · rw [smul_smul, Units.inv_mul, one_smul]

private lemma hecke_coord_mul_coord {K : Type*} [CommRing K] (q : Kˣ) :
    (RMatrixAlgebra.coord 0 : RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q)) *
        RMatrixAlgebra.coord 1 =
      (q : K) • (RMatrixAlgebra.coord 1 * RMatrixAlgebra.coord 0) := by
  have h10 := RMatrixAlgebra.coord_mul_coord (K := K) (n := 2) (qInv := ((q⁻¹ : Kˣ) : K))
    (Rmat := heckeRMatrix q) 1 0
  simp only [Fin.sum_univ_two, Fin.isValue, heckeRMatrix_10_00, zero_smul, heckeRMatrix_10_01,
    one_smul, heckeRMatrix_10_10, heckeRMatrix_10_11, add_zero, zero_add] at h10
  have h01 := congrArg (fun a : RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q) ↦
    (q : K) • a) h10
  rw [smul_smul, Units.mul_inv, one_smul] at h01
  exact h01.symm

/-- Canonical $K$-algebra isomorphism between the two-dimensional Hecke $R$-matrix algebra and
the quantum plane `TauCeti.QuantumPlane (q : K)`. -/
noncomputable def RMatrixAlgebra.quantumPlaneAlgEquiv (K : Type*) [CommRing K] (q : Kˣ) :
    RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q) ≃ₐ[K]
      TauCeti.QuantumPlane (q : K) :=
  AlgEquiv.ofAlgHom
    (RMatrixAlgebra.lift ![TauCeti.QuantumPlane.x (q : K), TauCeti.QuantumPlane.y (q : K)]
      (quantumPlane_hecke_rel q))
    (TauCeti.QuantumPlane.lift (coord 0) (coord 1) (hecke_coord_mul_coord q))
    (by
      apply TauCeti.QuantumPlane.algHom_ext
      · simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply,
          TauCeti.QuantumPlane.lift_x, lift_coord, Matrix.cons_val_zero]
      · simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply,
          TauCeti.QuantumPlane.lift_y, lift_coord, Matrix.cons_val_one, Matrix.cons_val_zero])
    (by
      apply RMatrixAlgebra.algHom_ext; intro μ
      fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, AlgHom.coe_comp, Function.comp_apply,
        AlgHom.id_apply, lift_coord, Matrix.cons_val_one, Matrix.cons_val_zero,
        TauCeti.QuantumPlane.lift_x, TauCeti.QuantumPlane.lift_y])

/-- Evaluation of `RMatrixAlgebra.quantumPlaneAlgEquiv` on `coord 0`. -/
@[simp, grind =]
theorem RMatrixAlgebra.quantumPlaneAlgEquiv_coord_zero (K : Type*) [CommRing K] (q : Kˣ) :
    RMatrixAlgebra.quantumPlaneAlgEquiv K q (RMatrixAlgebra.coord 0) =
      TauCeti.QuantumPlane.x (q : K) := by
  rw [RMatrixAlgebra.quantumPlaneAlgEquiv]; simp

/-- Evaluation of `RMatrixAlgebra.quantumPlaneAlgEquiv` on `coord 1`. -/
@[simp, grind =]
theorem RMatrixAlgebra.quantumPlaneAlgEquiv_coord_one (K : Type*) [CommRing K] (q : Kˣ) :
    RMatrixAlgebra.quantumPlaneAlgEquiv K q (RMatrixAlgebra.coord 1) =
      TauCeti.QuantumPlane.y (q : K) := by
  rw [RMatrixAlgebra.quantumPlaneAlgEquiv]; simp

/-- Evaluation of the inverse of `RMatrixAlgebra.quantumPlaneAlgEquiv` on `QuantumPlane.x`. -/
@[simp, grind =]
theorem RMatrixAlgebra.quantumPlaneAlgEquiv_symm_x (K : Type*) [CommRing K] (q : Kˣ) :
    (RMatrixAlgebra.quantumPlaneAlgEquiv K q).symm (TauCeti.QuantumPlane.x (q : K)) =
      RMatrixAlgebra.coord 0 := by
  rw [AlgEquiv.symm_apply_eq, RMatrixAlgebra.quantumPlaneAlgEquiv_coord_zero]

/-- Evaluation of the inverse of `RMatrixAlgebra.quantumPlaneAlgEquiv` on `QuantumPlane.y`. -/
@[simp, grind =]
theorem RMatrixAlgebra.quantumPlaneAlgEquiv_symm_y (K : Type*) [CommRing K] (q : Kˣ) :
    (RMatrixAlgebra.quantumPlaneAlgEquiv K q).symm (TauCeti.QuantumPlane.y (q : K)) =
      RMatrixAlgebra.coord 1 := by
  rw [AlgEquiv.symm_apply_eq, RMatrixAlgebra.quantumPlaneAlgEquiv_coord_one]

/-- Noncommutativity of the Hecke $R$-matrix quantum plane whenever $q \ne 1$. -/
theorem RMatrixAlgebra.coord_zero_mul_coord_one_ne_of_ne_one {K : Type*} [CommRing K] {q : Kˣ}
    (hq : (q : K) ≠ 1) :
    (RMatrixAlgebra.coord 0 : RMatrixAlgebra K 2 ((q⁻¹ : Kˣ) : K) (heckeRMatrix q)) *
        RMatrixAlgebra.coord 1 ≠
      RMatrixAlgebra.coord 1 * RMatrixAlgebra.coord 0 := by
  intro hcomm
  have hmap := congrArg (RMatrixAlgebra.quantumPlaneAlgEquiv K q) hcomm
  simp only [map_mul, RMatrixAlgebra.quantumPlaneAlgEquiv_coord_zero,
    RMatrixAlgebra.quantumPlaneAlgEquiv_coord_one] at hmap
  rw [TauCeti.QuantumPlane.x_mul_y, ← pow_one (TauCeti.QuantumPlane.y (q : K)),
    ← pow_one (TauCeti.QuantumPlane.x (q : K)),
    ← TauCeti.QuantumPlane.basis_apply (q : K) 1 1] at hmap
  have hrepr := congrArg (fun a : TauCeti.QuantumPlane (q : K) ↦
    (TauCeti.QuantumPlane.basis (q : K)).repr a (1, 1)) hmap
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at hrepr
  exact hq hrepr

end Papers.arxiv_2301_03108

end
