module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleanor McSpirit, Ken Ono, "Hypergeometry
   and the AGM over Finite Fields", arXiv:2302.10387, https://arxiv.org/abs/2302.10387v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ClassFieldHecke.EndomorphismOrder
public import PaperLib.NumberTheory.ClassFieldHecke.IdealQuotient
public import Papers.arxiv_2302_10387.Defs
public import TauCeti.NumberTheory.NumberField.Global.Orders.RayClass
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Isogenous
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Coordinates
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Equation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.NumberTheory.QuadraticOrder.Embedding
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Explicit AGM 2-Isogeny and Picard Group Action

This module constructs the explicit degree-2 Vélu isogeny
$\varphi_{a,b} : E_{a,b} \to E_{a',b'}$ realizing a single finite-field AGM step, proves that
every AGM curve has endomorphism discriminant $\equiv 7 \pmod 8$ (so `(2)` splits into two
distinct primes $\mathfrak{p}_1, \mathfrak{p}_2$ of norm `2` coprime to the conductor), shows
that $\varphi_{a,b}$ is horizontal and non-backtracking, and establishes that the isomorphism
classes along the AGM orbit have exact period equal to the order of $[\mathfrak{p}_2]$ in
$\mathrm{Pic}(\mathcal{O})$.

## Main declarations

* `Papers.arxiv_2302_10387.agmCurve`: the Weierstrass curve $E_{a,b} : y^2 = x(x - a^2)(x - b^2)$
  attached to an admissible pair $(a, b)$.
* `Papers.arxiv_2302_10387.agmIsogeny`: the explicit separable degree-2 isogeny
  $E_{a,b} \to E_{a',b'}$ constructed via Vélu's formulas and an explicit variable change.
* `Papers.arxiv_2302_10387.endDiscr_agmCurve_mod_eight`: for $q = p^r \equiv 3 \pmod 4$,
  $p > 3$, every AGM curve has endomorphism discriminant $D \equiv 7 \pmod 8$.
* `Papers.arxiv_2302_10387.pairIsoClass_agmStep_iterate_eq_iff`: the exact base period of
  `pairIsoClass h2 ((agmStep hnsq)^[n] v)` is `orderOf (O.picClass ⟨𝔭, _⟩)`.

## Source correspondence

* Section 1 and Section 3 (`arXiv:2302.10387`, `Hyper_Jelly_Draft.tex`), Theorem 1.3
  (`thm: jellysize`) and its 2-isogeny / class-group action step.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_10387

open WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauCeti.Isogeny TauCeti.BurnsideMass TauCeti.EndomorphismOrder
open TauCeti.IdealQuotient TauCeti.GlobalNumberFields NumberField
open scoped WeierstrassCurve NumberField

/-! ### Part 1: Explicit Vélu Degree-2 Isogeny for an AGM Step -/

/-- The Weierstrass curve $E_{a,b} : y^2 = x(x - a^2)(x - b^2)$ attached to an admissible pair
`(a, b)`, represented via `TauCeti.freyCurve (v.a ^ 2) (-v.b ^ 2)`. -/
def agmCurve {F : Type*} [Field F] (v : AdmissiblePair F) : WeierstrassCurve F :=
  TauCeti.freyCurve (v.a ^ 2) (-v.b ^ 2)

theorem agmCurve_def {F : Type*} [Field F] (v : AdmissiblePair F) :
    agmCurve v = TauCeti.freyCurve (v.a ^ 2) (-v.b ^ 2) := by rfl

@[simp]
theorem agmCurve_a₁ {F : Type*} [Field F] (v : AdmissiblePair F) : (agmCurve v).a₁ = 0 :=
  TauCeti.freyCurve_a₁ _ _

@[simp]
theorem agmCurve_a₂ {F : Type*} [Field F] (v : AdmissiblePair F) :
    (agmCurve v).a₂ = -(v.a ^ 2 + v.b ^ 2) := by
  rw [agmCurve, TauCeti.freyCurve_a₂]; ring

@[simp]
theorem agmCurve_a₃ {F : Type*} [Field F] (v : AdmissiblePair F) : (agmCurve v).a₃ = 0 :=
  TauCeti.freyCurve_a₃ _ _

@[simp]
theorem agmCurve_a₄ {F : Type*} [Field F] (v : AdmissiblePair F) :
    (agmCurve v).a₄ = v.a ^ 2 * v.b ^ 2 := by
  rw [agmCurve, TauCeti.freyCurve_a₄]; ring

@[simp]
theorem agmCurve_a₆ {F : Type*} [Field F] (v : AdmissiblePair F) : (agmCurve v).a₆ = 0 :=
  TauCeti.freyCurve_a₆ _ _

theorem a_sq_ne_b_sq {F : Type*} [Field F] (v : AdmissiblePair F) : v.a ^ 2 ≠ v.b ^ 2 := by
  intro h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h2
  · exact v.hne h1
  · exact v.hne_neg h2

/-- Over a field of characteristic `≠ 2`, `agmCurve v` is an elliptic curve. -/
theorem isElliptic_agmCurve {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) :
    (agmCurve v).IsElliptic := by
  rw [agmCurve, TauCeti.isElliptic_freyCurve_iff_ne_zero h2]
  refine ⟨pow_ne_zero 2 v.ha, neg_ne_zero.mpr (pow_ne_zero 2 v.hb), ?_⟩
  intro h
  exact a_sq_ne_b_sq v (by linear_combination h)

/-- Explicit change of variables scaling `agmCurve v` to `legendreCurve v.legendreParam`. -/
def agmToLegendreChange {F : Type*} [Field F] (v : AdmissiblePair F) : VariableChange F :=
  ⟨Units.mk0 v.a v.ha, 0, 0, 0⟩

theorem agmCurve_iso_legendreCurve {F : Type*} [Field F] (v : AdmissiblePair F) :
    agmToLegendreChange v • agmCurve v = legendreCurve v.legendreParam := by
  ext
  · simp [agmToLegendreChange, variableChange_a₁]
  · simp [agmToLegendreChange, AdmissiblePair.legendreParam_def, variableChange_a₂]
    field_simp [v.ha]; ring
  · simp [agmToLegendreChange, variableChange_a₃]
  · simp [agmToLegendreChange, AdmissiblePair.legendreParam_def, variableChange_a₄]
    field_simp [v.ha]
  · simp [agmToLegendreChange, variableChange_a₆]

theorem agmCurve_isoClass_eq_legendreCurve {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (v : AdmissiblePair F) :
    Quotient.mk (isoSetoid F) ⟨agmCurve v, isElliptic_agmCurve h2 v⟩ =
      Quotient.mk (isoSetoid F) ⟨legendreCurve v.legendreParam,
        isElliptic_legendreCurve h2 v.legendreParam_ne_zero v.legendreParam_ne_one⟩ :=
  Quotient.sound (show (isoSetoid F).r ⟨agmCurve v, isElliptic_agmCurve h2 v⟩
    ⟨legendreCurve v.legendreParam,
      isElliptic_legendreCurve h2 v.legendreParam_ne_zero v.legendreParam_ne_one⟩ from
    ⟨agmToLegendreChange v, agmCurve_iso_legendreCurve v⟩)

/-! #### Explicit 2-torsion points and Vélu 2-isogeny on `agmCurve v` -/

private theorem agmCurve_equation_iff {F : Type*} [Field F] (v : AdmissiblePair F) (x y : F) :
    (agmCurve v).toAffine.Equation x y ↔ y ^ 2 = x * (x - v.a ^ 2) * (x - v.b ^ 2) := by
  rw [Affine.equation_iff]
  change y ^ 2 + (agmCurve v).a₁ * x * y + (agmCurve v).a₃ * y =
      x ^ 3 + (agmCurve v).a₂ * x ^ 2 + (agmCurve v).a₄ * x + (agmCurve v).a₆ ↔ _
  simp only [agmCurve_a₁, agmCurve_a₂, agmCurve_a₃, agmCurve_a₄, agmCurve_a₆]
  constructor <;> intro h <;> linear_combination h

private theorem agmCurve_baseChange_equation_iff {F K : Type*} [Field F] [Field K] [Algebra F K]
    (v : AdmissiblePair F) (x y : K) :
    ((agmCurve v)⁄K).toAffine.Equation x y ↔
      y ^ 2 = x * (x - algebraMap F K (v.a ^ 2)) * (x - algebraMap F K (v.b ^ 2)) := by
  rw [Affine.equation_iff]
  change y ^ 2 + ((agmCurve v).map (algebraMap F K)).a₁ * x * y +
      ((agmCurve v).map (algebraMap F K)).a₃ * y =
      x ^ 3 + ((agmCurve v).map (algebraMap F K)).a₂ * x ^ 2 +
        ((agmCurve v).map (algebraMap F K)).a₄ * x +
        ((agmCurve v).map (algebraMap F K)).a₆ ↔ _
  simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    agmCurve_a₁, agmCurve_a₂, agmCurve_a₃, agmCurve_a₄, agmCurve_a₆,
    map_zero, map_neg, map_add, map_mul]
  constructor <;> intro h <;> linear_combination h

private theorem agmCurve_nonsingular_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (v : AdmissiblePair F) : (agmCurve v).toAffine.Nonsingular 0 0 := by
  have _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
  exact (Affine.equation_iff_nonsingular).mp ((agmCurve_equation_iff v 0 0).mpr (by ring))

private theorem agmCurve_nonsingular_aSq {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (v : AdmissiblePair F) : (agmCurve v).toAffine.Nonsingular (v.a ^ 2) 0 := by
  have _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
  exact (Affine.equation_iff_nonsingular).mp ((agmCurve_equation_iff v (v.a ^ 2) 0).mpr (by ring))

private theorem agmCurve_nonsingular_bSq {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (v : AdmissiblePair F) : (agmCurve v).toAffine.Nonsingular (v.b ^ 2) 0 := by
  have _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
  exact (Affine.equation_iff_nonsingular).mp ((agmCurve_equation_iff v (v.b ^ 2) 0).mpr (by ring))

/-- The 2-torsion point `(0, 0)` on `agmCurve v`. -/
def agmZeroPoint {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) :
    (agmCurve v).toAffine.Point :=
  .some 0 0 (agmCurve_nonsingular_zero h2 v)

/-- The 2-torsion point `(a², 0)` on `agmCurve v`. -/
def agmASqPoint {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) :
    (agmCurve v).toAffine.Point :=
  .some (v.a ^ 2) 0 (agmCurve_nonsingular_aSq h2 v)

/-- The 2-torsion point `(b², 0)` on `agmCurve v`. -/
def agmBSqPoint {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) :
    (agmCurve v).toAffine.Point :=
  .some (v.b ^ 2) 0 (agmCurve_nonsingular_bSq h2 v)

private theorem two_nsmul_some_zero_eq_zero {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve F} (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) {x : F}
    (h : W.toAffine.Nonsingular x 0) :
    (2 : ℕ) • (Affine.Point.some x 0 h) = 0 := by
  rw [two_nsmul]
  have hneg : -(Affine.Point.some x 0 h) = Affine.Point.some x 0 h := by
    rw [Affine.Point.neg_some]
    congr 1
    simp [Affine.negY, ha₁, ha₃]
  conv_lhs => rhs; rw [← hneg]
  exact add_neg_cancel _

/-- The point `(a², 0)` on `agmCurve v` satisfies `2 • (a², 0) = 0`. -/
theorem two_nsmul_agmASqPoint {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) :
    (2 : ℕ) • agmASqPoint h2 v = 0 :=
  two_nsmul_some_zero_eq_zero (agmCurve_a₁ v) (agmCurve_a₃ v) (agmCurve_nonsingular_aSq h2 v)

private theorem agmZeroPoint_baseChange_two_nsmul {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) :
    (2 : ℕ) • (Affine.Point.equivBaseChangeSelf (agmCurve v).toAffine (agmZeroPoint h2 v)) = 0 := by
  rw [← map_nsmul]
  have h0 : (2 : ℕ) • agmZeroPoint h2 v = 0 :=
    two_nsmul_some_zero_eq_zero (agmCurve_a₁ v) (agmCurve_a₃ v) _
  rw [h0, map_zero]

/-- The order-2 subgroup `Φ = {O, (0, 0)}` of `((agmCurve v)⁄F).toAffine.Point`. -/
noncomputable def agmKernelSubgroup {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) :
    AddSubgroup (((agmCurve v)⁄F).toAffine.Point) :=
  AddSubgroup.zmultiples
    (Affine.Point.equivBaseChangeSelf (agmCurve v).toAffine (agmZeroPoint h2 v))

private theorem mem_agmKernelSubgroup_iff {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F)
    (P : ((agmCurve v)⁄F).toAffine.Point) :
    P ∈ agmKernelSubgroup h2 v ↔
      P = 0 ∨ P = Affine.Point.equivBaseChangeSelf (agmCurve v).toAffine (agmZeroPoint h2 v) := by
  set P₀ := Affine.Point.equivBaseChangeSelf (agmCurve v).toAffine (agmZeroPoint h2 v)
  have h2P₀ : (2 : ℕ) • P₀ = 0 := agmZeroPoint_baseChange_two_nsmul h2 v
  constructor
  · rintro ⟨k, rfl⟩
    dsimp only
    have h2z : (2 : ℤ) • P₀ = 0 := by
      have h := natCast_zsmul P₀ 2
      rw [h2P₀] at h
      exact h
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      rw [hm, ← two_mul, mul_comm 2 m, mul_zsmul, h2z, smul_zero]
    · right
      rw [hm, add_zsmul, one_zsmul, mul_comm 2 m, mul_zsmul, h2z, smul_zero, zero_add]
  · rintro (rfl | rfl)
    · exact zero_mem _
    · exact AddSubgroup.mem_zmultiples P₀

private theorem agmZeroPoint_baseChange_ne_zero {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) :
    Affine.Point.equivBaseChangeSelf (agmCurve v).toAffine (agmZeroPoint h2 v) ≠ 0 := by
  rw [agmZeroPoint, Affine.Point.equivBaseChangeSelf_some]
  exact Affine.Point.some_ne_zero _

private theorem finite_agmKernelSubgroup {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) : Finite (agmKernelSubgroup h2 v) := by
  set P₀ := Affine.Point.equivBaseChangeSelf (agmCurve v).toAffine (agmZeroPoint h2 v)
  have hsub : (agmKernelSubgroup h2 v : Set (((agmCurve v)⁄F).toAffine.Point)) = {0, P₀} := by
    ext P
    simp [SetLike.mem_coe, mem_agmKernelSubgroup_iff, P₀]
  have hfin : (agmKernelSubgroup h2 v : Set (((agmCurve v)⁄F).toAffine.Point)).Finite := by
    rw [hsub]; exact Set.toFinite _
  exact Set.finite_coe_iff.mpr hfin

private theorem card_agmKernelSubgroup {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) :
    Nat.card (agmKernelSubgroup h2 v) = 2 := by
  set P₀ := Affine.Point.equivBaseChangeSelf (agmCurve v).toAffine (agmZeroPoint h2 v)
  have hne : P₀ ≠ 0 := agmZeroPoint_baseChange_ne_zero h2 v
  let e : agmKernelSubgroup h2 v ≃ Bool :=
    { toFun := fun Q ↦ if Q.1 = 0 then false else true
      invFun := fun b ↦ if b then ⟨P₀, AddSubgroup.mem_zmultiples P₀⟩ else ⟨0, zero_mem _⟩
      left_inv := fun ⟨Q, hQ⟩ ↦ by
        rcases (mem_agmKernelSubgroup_iff h2 v Q).mp hQ with rfl | rfl
        · simp
        · exact Subtype.ext (by dsimp only; rw [ite_eq_right hne]; rfl)
      right_inv := fun b ↦ by cases b <;> simp [hne] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The intermediate Vélu quotient curve
$W' : Y^2 = X^3 - (a^2 + b^2) X^2 - 4 a^2 b^2 X + 4 a^2 b^2 (a^2 + b^2)$. -/
def agmVeluTarget {F : Type*} [Field F] (v : AdmissiblePair F) : WeierstrassCurve F where
  a₁ := 0
  a₂ := -(v.a ^ 2 + v.b ^ 2)
  a₃ := 0
  a₄ := -(4 * v.a ^ 2 * v.b ^ 2)
  a₆ := 4 * v.a ^ 2 * v.b ^ 2 * (v.a ^ 2 + v.b ^ 2)

private theorem agmKernel_finset_univ {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) [Fintype (agmKernelSubgroup h2 v)] :
    (Finset.univ : Finset (agmKernelSubgroup h2 v)) =
      {⟨0, zero_mem _⟩, ⟨Affine.Point.equivBaseChangeSelf (agmCurve v).toAffine
        (agmZeroPoint h2 v), AddSubgroup.mem_zmultiples _⟩} := by
  ext ⟨Q, hQ⟩
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
  rcases (mem_agmKernelSubgroup_iff h2 v Q).mp hQ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Subtype.ext rfl)

private theorem veluXY_agmKernelSubgroup {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) :
    let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
    let _ : Finite (agmKernelSubgroup h2 v) := finite_agmKernelSubgroup h2 v
    Affine.veluX (agmCurve v).toAffine (agmKernelSubgroup h2 v) =
      (agmCurve v).toAffine.genericX +
        algebraMap F (agmCurve v).toAffine.FunctionField (v.a ^ 2 * v.b ^ 2) /
          (agmCurve v).toAffine.genericX ∧
    Affine.veluY (agmCurve v).toAffine (agmKernelSubgroup h2 v) =
      (agmCurve v).toAffine.genericY *
        (1 - algebraMap F (agmCurve v).toAffine.FunctionField (v.a ^ 2 * v.b ^ 2) /
          (agmCurve v).toAffine.genericX ^ 2) := by
  let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
  let _ : Finite (agmKernelSubgroup h2 v) := finite_agmKernelSubgroup h2 v
  let _ : Fintype (agmKernelSubgroup h2 v) := Fintype.ofFinite _
  dsimp only
  set W := (agmCurve v).toAffine
  set P₀ := Affine.Point.equivBaseChangeSelf W (agmZeroPoint h2 v)
  have hP₀_ne : P₀ ≠ 0 := agmZeroPoint_baseChange_ne_zero h2 v
  have hXne : W.genericX ≠ 0 := by simpa only [map_zero] using W.genericX_ne_algebraMap 0
  have huniv := agmKernel_finset_univ h2 v
  have hne_sub : (⟨0, zero_mem _⟩ : agmKernelSubgroup h2 v) ≠
      ⟨P₀, AddSubgroup.mem_zmultiples P₀⟩ := fun h ↦ hP₀_ne (congrArg Subtype.val h).symm
  have hns0 : (W⁄F).toAffine.Nonsingular 0 0 :=
    (W.baseChange_nonsingular (f := Algebra.ofId F F) (Algebra.ofId F F).injective 0 0).mpr
      (agmCurve_nonsingular_zero h2 v)
  have hP₀_eq : P₀ = Affine.Point.some 0 0 hns0 := by
    simp [P₀, agmZeroPoint, Affine.Point.equivBaseChangeSelf_some]
  have hslope : (W⁄W.FunctionField).toAffine.slope W.genericX
      (algebraMap F W.FunctionField 0) W.genericY (algebraMap F W.FunctionField 0) =
      W.genericY / W.genericX := by
    rw [Affine.slope_of_X_ne (W.genericX_ne_algebraMap 0), map_zero, sub_zero, sub_zero]
  have ha1 : (W⁄W.FunctionField).toAffine.a₁ = 0 := by
    change ((agmCurve v).map (algebraMap F W.FunctionField)).a₁ = 0; simp
  have ha2 : (W⁄W.FunctionField).toAffine.a₂ =
      -(algebraMap F W.FunctionField v.a ^ 2 + algebraMap F W.FunctionField v.b ^ 2) := by
    change ((agmCurve v).map (algebraMap F W.FunctionField)).a₂ = _; simp
  have ha3 : (W⁄W.FunctionField).toAffine.a₃ = 0 := by
    change ((agmCurve v).map (algebraMap F W.FunctionField)).a₃ = 0; simp
  have heq := (agmCurve_baseChange_equation_iff v W.genericX W.genericY).mp
    (Affine.equation_genericX_genericY (agmCurve v).toAffine)
  simp only [map_pow] at heq
  constructor
  · have htrX : Affine.translation W P₀ W.genericX =
        algebraMap F W.FunctionField (v.a ^ 2 * v.b ^ 2) / W.genericX := by
      rw [hP₀_eq, Affine.translation_apply_genericX_some W hns0, hslope, Affine.addX, ha1, ha2]
      simp only [map_zero, map_mul, map_pow, sub_zero]
      field_simp [hXne]; linear_combination heq
    rw [Affine.veluX_def, huniv, Finset.sum_pair hne_sub, Finset.sum_pair hne_sub]
    simp only [Affine.translation_zero, AlgEquiv.one_apply, Affine.Point.xCoord_zero, zero_add]
    have hxP₀ : Affine.Point.xCoord P₀ = 0 := by
      simp [P₀, agmZeroPoint, Affine.Point.equivBaseChangeSelf_some]
    rw [hxP₀, map_zero, sub_zero]
    exact congrArg (W.genericX + ·) htrX
  · have htrY : Affine.translation W P₀ W.genericY =
        -(W.genericY * (algebraMap F W.FunctionField (v.a ^ 2 * v.b ^ 2) / W.genericX ^ 2)) := by
      rw [hP₀_eq, Affine.translation_apply_genericY_some W hns0, hslope, Affine.addY, Affine.negY,
        Affine.negAddY, Affine.addX, ha1, ha2, ha3]
      simp only [map_zero, map_mul, map_pow, sub_zero]
      field_simp [hXne]; linear_combination -W.genericY * heq
    rw [Affine.veluY_def, huniv, Finset.sum_pair hne_sub, Finset.sum_pair hne_sub]
    simp only [Affine.translation_zero, AlgEquiv.one_apply, Affine.Point.yCoord_zero, zero_add]
    have hyP₀ : Affine.Point.yCoord P₀ = 0 := by
      simp [P₀, agmZeroPoint, Affine.Point.equivBaseChangeSelf_some]
    rw [hyP₀, map_zero, sub_zero]
    change W.genericY + Affine.translation W P₀ W.genericY = _
    rw [htrY]; ring

private theorem veluCurve_agmKernelSubgroup {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) :
    let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
    let _ : Finite (agmKernelSubgroup h2 v) := finite_agmKernelSubgroup h2 v
    Affine.veluCurve (agmCurve v).toAffine (agmKernelSubgroup h2 v) = agmVeluTarget v := by
  let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
  let _ : Finite (agmKernelSubgroup h2 v) := finite_agmKernelSubgroup h2 v
  dsimp only
  symm
  apply Affine.eq_veluCurve_of_equation
  rw [Affine.equation_baseChange_iff, (veluXY_agmKernelSubgroup h2 v).1,
    (veluXY_agmKernelSubgroup h2 v).2]
  set W := (agmCurve v).toAffine
  set X := W.genericX
  set Y := W.genericY
  have hXne : X ≠ 0 := by simpa only [map_zero] using W.genericX_ne_algebraMap 0
  have heq := (agmCurve_baseChange_equation_iff v X Y).mp
    (Affine.equation_genericX_genericY (agmCurve v).toAffine)
  simp only [agmVeluTarget, map_zero, map_neg, map_add, map_mul, map_pow, map_ofNat] at heq ⊢
  field_simp [hXne]
  linear_combination (X ^ 2 - algebraMap F W.FunctionField v.a ^ 2 *
    algebraMap F W.FunctionField v.b ^ 2) ^ 2 * heq

/-- Explicit change of variables transforming `agmVeluTarget v` into `agmCurve (agmStep hnsq v)`.
Since `agmVeluTarget v` has roots `a² + b²`, `2 a b`, `-2 a b` and `b'² = a b`, translating `X`
by `-2 b'²` and scaling by `u = 2` produces `x(x - a'²)(x - b'²)`. -/
noncomputable def agmVeluChange {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) : VariableChange F :=
  ⟨Units.mk0 2 (two_ne_zero_of_not_isSquare_neg_one hnsq), -2 * (agmStep hnsq v).b ^ 2, 0, 0⟩

private theorem agmVeluChange_smul {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    agmVeluChange hnsq v • agmVeluTarget v = agmCurve (agmStep hnsq v) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  have hb' : (agmStep hnsq v).b ^ 2 = v.a * v.b := agmStep_b_sq hnsq v
  ext
  · simp [agmVeluChange, agmVeluTarget, variableChange_a₁]
  · simp [agmVeluChange, agmVeluTarget, hb', variableChange_a₂]; field_simp [h2]; ring
  · simp [agmVeluChange, agmVeluTarget, variableChange_a₃]
  · simp [agmVeluChange, agmVeluTarget, hb', variableChange_a₄]; field_simp [h2]; ring
  · simp only [agmVeluChange, agmVeluTarget, agmCurve_a₆, variableChange_a₆,
      Units.val_inv_eq_inv_val, Units.val_mk0, hb', sub_zero, mul_zero]
    field_simp [h2]; ring

/-- The explicit degree-2 AGM isogeny `agmCurve v → agmCurve (agmStep hnsq v)`, constructed as the
composition of the Vélu quotient by `{O, (0, 0)}` and the variable change `agmVeluChange`. -/
noncomputable def agmIsogeny {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    Isogeny (agmCurve v).toAffine (agmCurve (agmStep hnsq v)).toAffine := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
  let _ : Finite (agmKernelSubgroup h2 v) := finite_agmKernelSubgroup h2 v
  have hC : agmVeluChange hnsq v •
      (Affine.veluCurve (agmCurve v).toAffine (agmKernelSubgroup h2 v)).toAffine =
      (agmCurve (agmStep hnsq v)).toAffine := by
    rw [veluCurve_agmKernelSubgroup h2 v]
    exact congrArg WeierstrassCurve.toAffine (agmVeluChange_smul hnsq v)
  exact (variableChangeIsogeny (agmVeluChange hnsq v) hC).comp
    (Affine.veluIsogeny (agmCurve v).toAffine (agmKernelSubgroup h2 v))

/-- The explicit AGM isogeny has degree `2`. -/
theorem agmIsogeny_degree {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    (agmIsogeny hnsq v).degree = 2 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
  let _ : Finite (agmKernelSubgroup h2 v) := finite_agmKernelSubgroup h2 v
  dsimp only [agmIsogeny]
  rw [Isogeny.degree_comp, degree_variableChangeIsogeny, one_mul, Affine.degree_veluIsogeny,
    card_agmKernelSubgroup h2 v]

/-- The explicit AGM isogeny is separable. -/
theorem agmIsogeny_isSeparable {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    Algebra.IsSeparable (agmIsogeny hnsq v).fieldPullback.fieldRange
      (agmCurve v).toAffine.FunctionField := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
  let _ : Finite (agmKernelSubgroup h2 v) := finite_agmKernelSubgroup h2 v
  dsimp only [agmIsogeny]
  have hC : agmVeluChange hnsq v •
      (Affine.veluCurve (agmCurve v).toAffine (agmKernelSubgroup h2 v)).toAffine =
      (agmCurve (agmStep hnsq v)).toAffine := by
    rw [veluCurve_agmKernelSubgroup h2 v]
    exact congrArg WeierstrassCurve.toAffine (agmVeluChange_smul hnsq v)
  let ι := variableChangeIsogeny (agmVeluChange hnsq v) hC
  have _ : Algebra.IsSeparable ι.fieldPullback.fieldRange
      (Affine.veluCurve (agmCurve v).toAffine (agmKernelSubgroup h2 v)).toAffine.FunctionField := by
    rw [← Isogeny.inseparableDegree_eq_one_iff_isSeparable]
    have h := ι.separableDegree_mul_inseparableDegree
    rw [degree_variableChangeIsogeny] at h
    exact (mul_eq_one.mp h).2
  exact Isogeny.isSeparable_comp _ _

private theorem agmIsogeny_fieldPullback_genericX {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    (agmIsogeny hnsq v).fieldPullback (agmCurve (agmStep hnsq v)).toAffine.genericX =
      algebraMap F (agmCurve v).toAffine.FunctionField (4 : F)⁻¹ *
        ((agmCurve v).toAffine.genericX +
          algebraMap F (agmCurve v).toAffine.FunctionField (v.a ^ 2 * v.b ^ 2) /
            (agmCurve v).toAffine.genericX +
          algebraMap F (agmCurve v).toAffine.FunctionField (2 * (agmStep hnsq v).b ^ 2)) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
  let _ : Finite (agmKernelSubgroup h2 v) := finite_agmKernelSubgroup h2 v
  dsimp only [agmIsogeny]
  rw [Isogeny.comp_fieldPullback, AlgHom.comp_apply, Affine.genericX_def,
    Isogeny.fieldPullback_algebraMap, variableChangeIsogeny_pullback,
    variableChangePullback_apply, Affine.CoordinateRing.mk, AdjoinRoot.mk_C,
    CoordinateRing.variableChangeEquiv_symm_of_X]
  simp only [VariableChange.inv_def, agmVeluChange, Units.val_inv_eq_inv_val, Units.val_mk0,
    map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, ← AdjoinRoot.mk_C]
  rw [← Affine.genericX_def, Affine.fieldPullback_veluIsogeny_genericX,
    (veluXY_agmKernelSubgroup h2 v).1]
  simp only [AlgHom.commutes, map_neg, map_mul, map_pow, map_ofNat, map_inv₀]
  have h4 : (4 : (agmCurve v).toAffine.FunctionField) = 2 ^ 2 := by norm_num
  rw [h4, inv_pow]; ring

private theorem agmIsogeny_fieldPullback_genericY {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    (agmIsogeny hnsq v).fieldPullback (agmCurve (agmStep hnsq v)).toAffine.genericY =
      algebraMap F (agmCurve v).toAffine.FunctionField (8 : F)⁻¹ *
        ((agmCurve v).toAffine.genericY *
          (1 - algebraMap F (agmCurve v).toAffine.FunctionField (v.a ^ 2 * v.b ^ 2) /
            (agmCurve v).toAffine.genericX ^ 2)) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
  let _ : Finite (agmKernelSubgroup h2 v) := finite_agmKernelSubgroup h2 v
  dsimp only [agmIsogeny]
  rw [Isogeny.comp_fieldPullback, AlgHom.comp_apply, Affine.genericY_def,
    Isogeny.fieldPullback_algebraMap, variableChangeIsogeny_pullback,
    variableChangePullback_apply, Affine.CoordinateRing.mk, AdjoinRoot.mk_X,
    CoordinateRing.variableChangeEquiv_symm_root]
  simp only [VariableChange.inv_def, agmVeluChange, Units.val_inv_eq_inv_val, Units.val_mk0,
    map_mul, map_pow, map_zero, zero_mul, neg_zero, sub_zero, mul_zero, add_zero,
    ← IsScalarTower.algebraMap_apply, ← AdjoinRoot.mk_X]
  rw [← Affine.genericY_def, Affine.fieldPullback_veluIsogeny_genericY,
    (veluXY_agmKernelSubgroup h2 v).2]
  simp only [map_inv₀, map_ofNat, map_mul, map_pow]
  have h8 : (8 : (agmCurve v).toAffine.FunctionField) = 2 ^ 3 := by norm_num
  rw [h8, inv_pow]

/-- The point `(a², 0)` on `agmCurve v` maps under `agmIsogeny` to `(a'², 0)` on
`agmCurve (agmStep hnsq v)`. -/
theorem agmIsogeny_pointMap_aSq {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
    let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
    let _ : (agmCurve (agmStep hnsq v)).IsElliptic := isElliptic_agmCurve h2 (agmStep hnsq v)
    (Hom.ofIsogeny (agmIsogeny hnsq v)).pointMap (agmASqPoint h2 v) =
      agmASqPoint h2 (agmStep hnsq v) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
  let _ : (agmCurve (agmStep hnsq v)).IsElliptic := isElliptic_agmCurve h2 (agmStep hnsq v)
  set W₁ := (agmCurve v).toAffine
  rw [Hom.pointMap_eq_iff, Hom.tautologicalPoint_ofIsogeny,
    Isogeny.tautologicalPoint_eq_map_genericPoint, Affine.genericPoint_eq_some,
    Affine.Point.map_some]
  simp only [agmASqPoint, Affine.Point.equivBaseChangeSelf_some,
    Affine.some_sub_baseChange_mem_polePoints_iff, Affine.coe_pointEquivDegreeOnePlace_some]
  set vP := (Place.ofPrime F W₁.FunctionField
    (CoordinateRing.pointPlace (agmCurve_nonsingular_aSq h2 v).1)).valuation
  have hXlt : vP (W₁.genericX - algebraMap F W₁.FunctionField (v.a ^ 2)) < 1 :=
    Affine.valuation_pointPlace_genericX_sub_lt_one W₁ (agmCurve_nonsingular_aSq h2 v).1
  have hYlt : vP W₁.genericY < 1 := by
    simpa only [map_zero, sub_zero] using
      Affine.valuation_pointPlace_genericY_sub_lt_one W₁ (agmCurve_nonsingular_aSq h2 v).1
  have hXval : vP W₁.genericX = 1 := by
    have ha : vP (algebraMap F W₁.FunctionField (v.a ^ 2)) = 1 :=
      Valuation.IsTrivialOn.eq_one _ (pow_ne_zero 2 v.ha)
    have hsplit : W₁.genericX = (W₁.genericX - algebraMap F W₁.FunctionField (v.a ^ 2)) +
        algebraMap F W₁.FunctionField (v.a ^ 2) := by ring
    rw [hsplit, Valuation.map_add_eq_of_lt_right _ (by rwa [ha]), ha]
  have hXne : W₁.genericX ≠ 0 := by simpa only [map_zero] using W₁.genericX_ne_algebraMap 0
  have hc_le : ∀ c : F, vP (algebraMap F W₁.FunctionField c) ≤ 1 :=
    Valuation.IsTrivialOn.valuation_algebraMap_le_one _
  constructor
  · rw [agmIsogeny_fieldPullback_genericX hnsq v]
    have hdiff : algebraMap F W₁.FunctionField (4 : F)⁻¹ *
          (W₁.genericX + algebraMap F W₁.FunctionField (v.a ^ 2 * v.b ^ 2) / W₁.genericX +
            algebraMap F W₁.FunctionField (2 * (agmStep hnsq v).b ^ 2)) -
          algebraMap F W₁.FunctionField ((agmStep hnsq v).a ^ 2) =
        algebraMap F W₁.FunctionField (4 : F)⁻¹ *
          (W₁.genericX - algebraMap F W₁.FunctionField (v.a ^ 2)) *
          (W₁.genericX - algebraMap F W₁.FunctionField (v.b ^ 2)) / W₁.genericX := by
      rw [agmStep_a hnsq v, agmStep_b_sq hnsq v]
      simp only [map_inv₀, map_div₀, map_add, map_mul, map_pow, map_ofNat]
      have h2' : (2 : W₁.FunctionField) ≠ 0 := fun hz ↦
        h2 ((algebraMap F W₁.FunctionField).injective (by rw [map_ofNat, map_zero]; exact hz))
      have h4' : (4 : W₁.FunctionField) = 2 ^ 2 := by norm_num
      rw [h4']; field_simp [hXne, h2']; ring
    rw [hdiff, map_div₀, hXval, div_one, map_mul, map_mul]
    have h2' : vP (W₁.genericX - algebraMap F W₁.FunctionField (v.b ^ 2)) ≤ 1 :=
      vP.map_sub_le (le_of_eq hXval) (hc_le _)
    calc vP (algebraMap F W₁.FunctionField (4 : F)⁻¹) *
            vP (W₁.genericX - algebraMap F W₁.FunctionField (v.a ^ 2)) *
            vP (W₁.genericX - algebraMap F W₁.FunctionField (v.b ^ 2))
        ≤ 1 * vP (W₁.genericX - algebraMap F W₁.FunctionField (v.a ^ 2)) * 1 :=
          mul_le_mul' (mul_le_mul' (hc_le _) le_rfl) h2'
      _ < 1 := by simpa using hXlt
  · rw [agmIsogeny_fieldPullback_genericY hnsq v, map_zero, sub_zero, map_mul, map_mul]
    have h2' :
        vP (1 - algebraMap F W₁.FunctionField (v.a ^ 2 * v.b ^ 2) / W₁.genericX ^ 2) ≤ 1 :=
      vP.map_sub_le (by simp) (by rw [map_div₀, map_pow, hXval, one_pow, div_one]; exact hc_le _)
    calc vP (algebraMap F W₁.FunctionField (8 : F)⁻¹) *
            (vP W₁.genericY *
              vP (1 - algebraMap F W₁.FunctionField (v.a ^ 2 * v.b ^ 2) / W₁.genericX ^ 2))
        ≤ 1 * (vP W₁.genericY * 1) := mul_le_mul' (hc_le _) (mul_le_mul' le_rfl h2')
      _ < 1 := by simpa using hYlt

/-- **Non-backtracking property**: `(a², 0)` is NOT in the geometric kernel of the two-step
composition `agmIsogeny (agmStep v) ∘ agmIsogeny v`, so its kernel is NOT `E[2]`. -/
theorem agmIsogeny_twoStep_not_ker_aSq {F : Type*} [Field F] [Finite F] [DecidableEq F]
    [DecidableEq (AlgebraicClosure F)]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    let h2 := two_ne_zero_of_not_isSquare_neg_one hnsq
    let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
    let _ : (agmCurve (agmStep hnsq v)).IsElliptic := isElliptic_agmCurve h2 (agmStep hnsq v)
    let _ : (agmCurve (agmStep hnsq (agmStep hnsq v))).IsElliptic :=
      isElliptic_agmCurve h2 (agmStep hnsq (agmStep hnsq v))
    let Kbar := AlgebraicClosure F
    let φ₁ := agmIsogeny hnsq v
    let φ₂ := agmIsogeny hnsq (agmStep hnsq v)
    Affine.Point.equivBaseChangeSelf ((agmCurve v).toAffine.map (algebraMap F Kbar))
      ((agmASqPoint h2 v).mapAlong (algebraMap F Kbar) (algebraMap F Kbar).injective) ∉
      ((φ₂.comp φ₁).map (algebraMap F Kbar)).ker := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
  let _ : (agmCurve (agmStep hnsq v)).IsElliptic := isElliptic_agmCurve h2 (agmStep hnsq v)
  let _ : (agmCurve (agmStep hnsq (agmStep hnsq v))).IsElliptic :=
    isElliptic_agmCurve h2 (agmStep hnsq (agmStep hnsq v))
  let Kbar := AlgebraicClosure F
  let φ₁ := agmIsogeny hnsq v
  let φ₂ := agmIsogeny hnsq (agmStep hnsq v)
  let _ := agmIsogeny_isSeparable hnsq v
  let _ := agmIsogeny_isSeparable hnsq (agmStep hnsq v)
  let _ := Isogeny.isSeparable_comp φ₂ φ₁
  let _ := Isogeny.isSeparable_map (φ₂.comp φ₁) (algebraMap F Kbar)
  dsimp only
  intro hmem
  rw [Isogeny.mem_ker_iff_toPointHom_eq_zero, ← Hom.pointMap_ofIsogeny_eq_toPointHom,
    ← Hom.ofIsogeny_map, Hom.pointMap_map, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap,
    agmIsogeny_pointMap_aSq hnsq v, agmIsogeny_pointMap_aSq hnsq (agmStep hnsq v)] at hmem
  rw [agmASqPoint, Affine.Point.mapAlong_some] at hmem
  exact Affine.Point.some_ne_zero _ hmem

/-! ### Part 2: Endomorphism Discriminant `≡ 7 (mod 8)` and Splitting of `(2)` -/

/-- If `p^r ≡ 3 (mod 4)`, then `r` is odd and `p^r` is not a square. -/
theorem odd_of_prime_pow_mod_four {p r : ℕ} (hq4 : p ^ r % 4 = 3) :
    Odd r ∧ ¬ IsSquare (p ^ r) := by
  have hnsq : ¬ IsSquare (p ^ r) := by
    rintro ⟨k, hk⟩
    have hmod : (k * k) % 4 = 0 ∨ (k * k) % 4 = 1 := by
      rw [Nat.mul_mod]
      have : k % 4 < 4 := Nat.mod_lt k (by norm_num)
      interval_cases (k % 4) <;> decide
    omega
  refine ⟨?_, hnsq⟩
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | hr
  · exact (hnsq ⟨p ^ k, by rw [← pow_add]⟩).elim
  · exact hr

/-- Any type whose cardinality satisfies `q ≡ 3 (mod 4)` has non-square cardinality. -/
theorem not_isSquare_card_of_mod_four {F : Type*}
    (hq4 : Nat.card F % 4 = 3) : ¬ IsSquare (Nat.card F) := by
  rintro ⟨k, hk⟩
  have hmod : (k * k) % 4 = 0 ∨ (k * k) % 4 = 1 := by
    rw [Nat.mul_mod]
    have : k % 4 < 4 := Nat.mod_lt k (by norm_num)
    interval_cases (k % 4) <;> decide
  omega

/-- Over a finite field of cardinality `q ≡ 3 (mod 4)`, Frobenius is never an integer on any
elliptic curve. -/
theorem frobenius_notMem_intCast_of_card_mod_four {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) (W : WeierstrassCurve F) [W.IsElliptic] :
    Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine) :=
  EndomorphismOrder.frobenius_notMem_intCast_of_not_isSquare
    (not_isSquare_card_of_mod_four hq4)

/-- Doubling helper: on `y² = x(x - r₁²)(x - r₂²)` (`agmCurve v`), if `r₁² - r₂² = w²`, then
`Q = (r₁² + r₁ w, r₁ w (r₁ + w))` satisfies `2 • Q = (r₁², 0)`. -/
private theorem agmCurve_double_eq_root {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) {r₁ r₂ w : F}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hne : r₁ ^ 2 ≠ r₂ ^ 2)
    (heq_sum : r₁ ^ 2 + r₂ ^ 2 = v.a ^ 2 + v.b ^ 2)
    (heq_prod : r₁ ^ 2 * r₂ ^ 2 = v.a ^ 2 * v.b ^ 2)
    (hw : w ^ 2 = r₁ ^ 2 - r₂ ^ 2) (hns_r : (agmCurve v).toAffine.Nonsingular (r₁ ^ 2) 0) :
    ∃ Q : (agmCurve v).toAffine.Point, (2 : ℕ) • Q = Affine.Point.some (r₁ ^ 2) 0 hns_r := by
  have _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
  have hw0 : w ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (by rw [← hw, h0]; ring))
  have hrw : r₁ + w ≠ 0 := fun h0 ↦ by
    have : w = -r₁ := eq_neg_of_add_eq_zero_right h0
    rw [this, neg_sq] at hw
    exact hr₂ (sq_eq_zero_iff.mp (by linear_combination hw))
  set x₀ : F := r₁ ^ 2 + r₁ * w
  set y₀ : F := r₁ * w * (r₁ + w)
  have hy₀ : y₀ ≠ 0 := mul_ne_zero (mul_ne_zero hr₁ hw0) hrw
  have hEq : (agmCurve v).toAffine.Equation x₀ y₀ := by
    rw [agmCurve_equation_iff]
    dsimp only [x₀, y₀]
    have h1 : (r₁ ^ 2 + r₁ * w) * (r₁ ^ 2 + r₁ * w - v.a ^ 2) * (r₁ ^ 2 + r₁ * w - v.b ^ 2) =
        (r₁ ^ 2 + r₁ * w) * ((r₁ ^ 2 + r₁ * w) ^ 2 - (r₁ ^ 2 + r₂ ^ 2) * (r₁ ^ 2 + r₁ * w) +
          r₁ ^ 2 * r₂ ^ 2) := by
      rw [heq_sum, heq_prod]; ring
    rw [h1]
    have h2' : r₂ ^ 2 = r₁ ^ 2 - w ^ 2 := by linear_combination hw
    rw [h2']; ring
  have hns : (agmCurve v).toAffine.Nonsingular x₀ y₀ := (Affine.equation_iff_nonsingular).mp hEq
  refine ⟨.some x₀ y₀ hns, ?_⟩
  rw [two_nsmul]
  have hnegY : (agmCurve v).toAffine.negY x₀ y₀ = -y₀ := by
    rw [Affine.negY]
    change -y₀ - (agmCurve v).a₁ * x₀ - (agmCurve v).a₃ = -y₀
    simp only [agmCurve_a₁, agmCurve_a₃, zero_mul, sub_zero]
  have hnotneg : ¬ (x₀ = x₀ ∧ y₀ = (agmCurve v).toAffine.negY x₀ y₀) := by
    rintro ⟨-, hy⟩; rw [hnegY] at hy
    exact mul_ne_zero h2 hy₀ (by linear_combination hy)
  rw [Affine.Point.add_some hnotneg]
  simp only [Affine.Point.some.injEq]
  have hslope_val : (agmCurve v).toAffine.slope x₀ x₀ y₀ y₀ = r₁ + w := by
    rw [Affine.slope_of_Y_ne rfl (fun h ↦ hnotneg ⟨rfl, h⟩), hnegY]
    change (3 * x₀ ^ 2 + 2 * (agmCurve v).a₂ * x₀ + (agmCurve v).a₄ - (agmCurve v).a₁ * y₀) /
        (y₀ - -y₀) = _
    simp only [agmCurve_a₁, agmCurve_a₂, agmCurve_a₄]
    have h2y : y₀ - -y₀ ≠ 0 := by rw [sub_neg_eq_add, ← two_mul]; exact mul_ne_zero h2 hy₀
    rw [div_eq_iff h2y, ← heq_sum, ← heq_prod]
    dsimp only [x₀, y₀]
    have h2' : r₂ ^ 2 = r₁ ^ 2 - w ^ 2 := by linear_combination hw
    rw [h2']; ring
  have haddX : (agmCurve v).toAffine.addX x₀ x₀ (r₁ + w) = r₁ ^ 2 := by
    rw [Affine.addX]
    change (r₁ + w) ^ 2 + (agmCurve v).a₁ * (r₁ + w) - (agmCurve v).a₂ - x₀ - x₀ = r₁ ^ 2
    simp only [agmCurve_a₁, agmCurve_a₂]
    rw [← heq_sum]
    have h2' : r₂ ^ 2 = r₁ ^ 2 - w ^ 2 := by linear_combination hw
    dsimp only [x₀]; rw [h2']; ring
  refine ⟨by rw [hslope_val]; exact haddX, ?_⟩
  rw [hslope_val, Affine.addY, Affine.negY, Affine.negAddY, haddX]
  change -((r₁ + w) * (r₁ ^ 2 - x₀) + y₀) - (agmCurve v).a₁ * r₁ ^ 2 -
      (agmCurve v).a₃ = 0
  simp only [agmCurve_a₁, agmCurve_a₃]; dsimp only [x₀, y₀]; ring

/-- `agmCurve v` has full rational 2-torsion `E(F)[2] ≃+ ZMod 2 × ZMod 2`. -/
private theorem agmCurve_hasFullTwoTorsion {F : Type*} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (v : AdmissiblePair F) :
    let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
    Nonempty (AddSubgroup.torsionBy (agmCurve v).toAffine.Point (2 : ℤ) ≃+ (ZMod 2 × ZMod 2)) := by
  let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
  set P₀ := agmZeroPoint h2 v
  set Pa := agmASqPoint h2 v
  set Pb := agmBSqPoint h2 v
  have h2_of : ∀ {x : F} (h : (agmCurve v).toAffine.Nonsingular x 0),
      (2 : ℤ) • (Affine.Point.some x 0 h) = 0 := fun h ↦ by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul]
    exact two_nsmul_some_zero_eq_zero (agmCurve_a₁ v) (agmCurve_a₃ v) h
  have h2P₀ : (2 : ℤ) • P₀ = 0 := h2_of (agmCurve_nonsingular_zero h2 v)
  have h2Pa : (2 : ℤ) • Pa = 0 := h2_of (agmCurve_nonsingular_aSq h2 v)
  have h2Pb : (2 : ℤ) • Pb = 0 := h2_of (agmCurve_nonsingular_bSq h2 v)
  have hP₀2 : P₀ + P₀ = 0 := by
    have h := two_nsmul_some_zero_eq_zero (agmCurve_a₁ v) (agmCurve_a₃ v)
      (agmCurve_nonsingular_zero h2 v)
    rwa [two_nsmul] at h
  have hPa2 : Pa + Pa = 0 := by
    have h := two_nsmul_some_zero_eq_zero (agmCurve_a₁ v) (agmCurve_a₃ v)
      (agmCurve_nonsingular_aSq h2 v)
    rwa [two_nsmul] at h
  have hP₀_add_Pa : P₀ + Pa = Pb := by
    dsimp only [P₀, Pa, Pb, agmZeroPoint, agmASqPoint, agmBSqPoint]
    have hne : ¬ ((0 : F) = v.a ^ 2 ∧ (0 : F) = (agmCurve v).toAffine.negY (v.a ^ 2) 0) :=
      fun h ↦ pow_ne_zero 2 v.ha h.1.symm
    rw [Affine.Point.add_some hne]
    simp only [Affine.Point.some.injEq]
    have hslope : (agmCurve v).toAffine.slope 0 (v.a ^ 2) 0 0 = 0 := by
      rw [Affine.slope_of_X_ne (pow_ne_zero 2 v.ha).symm]; simp
    rw [hslope, Affine.addX, Affine.addY, Affine.negY, Affine.negAddY, Affine.addX]
    change (0 ^ 2 + (agmCurve v).a₁ * 0 - (agmCurve v).a₂ - 0 - v.a ^ 2 = v.b ^ 2) ∧
      (-(0 * (0 ^ 2 + (agmCurve v).a₁ * 0 - (agmCurve v).a₂ - 0 - v.a ^ 2 - 0) + 0) -
        (agmCurve v).a₁ * (0 ^ 2 + (agmCurve v).a₁ * 0 - (agmCurve v).a₂ - 0 - v.a ^ 2) -
        (agmCurve v).a₃ = 0)
    simp only [agmCurve_a₁, agmCurve_a₂, agmCurve_a₃]
    constructor <;> ring
  have hmem_iff : ∀ P : (agmCurve v).toAffine.Point, (2 : ℤ) • P = 0 ↔
      P = 0 ∨ P = P₀ ∨ P = Pa ∨ P = Pb := by
    intro P
    refine ⟨fun hP ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;> simp [h2P₀, h2Pa, h2Pb]⟩
    cases P with
    | zero => exact Or.inl rfl
    | some x y hns =>
      have h2n : Affine.Point.some x y hns + Affine.Point.some x y hns = 0 := by
        rw [← two_nsmul, ← natCast_zsmul]; exact hP
      have hneg : -(Affine.Point.some x y hns) = Affine.Point.some x y hns :=
        (eq_neg_of_add_eq_zero_left h2n).symm
      rw [Affine.Point.neg_some, Affine.Point.some.injEq] at hneg
      have hy0 : y = 0 := by
        have hy : -y - (agmCurve v).a₁ * x - (agmCurve v).a₃ = y := hneg.2
        simp only [agmCurve_a₁, agmCurve_a₃, zero_mul, sub_zero] at hy
        exact (mul_eq_zero.mp (show 2 * y = 0 by linear_combination -hy)).resolve_left h2
      have hEq := (agmCurve_equation_iff v x y).mp hns.1
      rw [hy0, zero_pow two_ne_zero] at hEq
      rcases mul_eq_zero.mp hEq.symm with h1 | hx3
      · rcases mul_eq_zero.mp h1 with rfl | hx2
        · right; left; subst hy0; rfl
        · right; right; left; subst hy0; have hxa := sub_eq_zero.mp hx2; subst hxa; rfl
      · right; right; right; subst hy0; have hxb := sub_eq_zero.mp hx3; subst hxb; rfl
  let φ : (ZMod 2 × ZMod 2) →+ AddSubgroup.torsionBy (agmCurve v).toAffine.Point (2 : ℤ) :=
    { toFun := fun p ↦
        ⟨(if p.1 = 0 then 0 else P₀) + (if p.2 = 0 then 0 else Pa), by
          change (2 : ℤ) • ((if p.1 = 0 then 0 else P₀) + (if p.2 = 0 then 0 else Pa)) = 0
          rw [smul_add]
          split_ifs <;> simp [h2P₀, h2Pa]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ Subtype.ext <| by
        have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have hadd1 : ∀ a b : ZMod 2,
            (if a + b = 0 then (0 : (agmCurve v).toAffine.Point) else P₀) =
              (if a = 0 then 0 else P₀) + (if b = 0 then 0 else P₀) := by
          intro a b
          rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
          · simp
          · simp [h1ne0]
          · simp [h1ne0]
          · simp [h11, h1ne0, hP₀2]
        have hadd2 : ∀ a b : ZMod 2,
            (if a + b = 0 then (0 : (agmCurve v).toAffine.Point) else Pa) =
              (if a = 0 then 0 else Pa) + (if b = 0 then 0 else Pa) := by
          intro a b
          rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
          · simp
          · simp [h1ne0]
          · simp [h1ne0]
          · simp [h11, h1ne0, hPa2]
        change (if x₁ + x₂ = 0 then 0 else P₀) + (if y₁ + y₂ = 0 then 0 else Pa) =
          ((if x₁ = 0 then 0 else P₀) + (if y₁ = 0 then 0 else Pa)) +
            ((if x₂ = 0 then 0 else P₀) + (if y₂ = 0 then 0 else Pa))
        rw [hadd1, hadd2]; abel }
  have hbij : Function.Bijective φ := by
    have hP₀_ne0 : P₀ ≠ 0 := Affine.Point.some_ne_zero _
    have hPa_ne0 : Pa ≠ 0 := Affine.Point.some_ne_zero _
    have hPb_ne0 : Pb ≠ 0 := Affine.Point.some_ne_zero _
    have hP₀_ne_Pa : P₀ ≠ Pa := fun h ↦ by
      have hx := congrArg Affine.Point.xCoord h
      simp only [P₀, Pa, agmZeroPoint, agmASqPoint, Affine.Point.xCoord_some] at hx
      exact pow_ne_zero 2 v.ha hx.symm
    have hP₀_ne_Pb : P₀ ≠ Pb := fun h ↦ by
      have hx := congrArg Affine.Point.xCoord h
      simp only [P₀, Pb, agmZeroPoint, agmBSqPoint, Affine.Point.xCoord_some] at hx
      exact pow_ne_zero 2 v.hb hx.symm
    have hPa_ne_Pb : Pa ≠ Pb := fun h ↦ by
      have hx := congrArg Affine.Point.xCoord h
      simp only [Pa, Pb, agmASqPoint, agmBSqPoint, Affine.Point.xCoord_some] at hx
      exact a_sq_ne_b_sq v hx
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      rintro ⟨x, y⟩ h
      have hv : (if x = 0 then 0 else P₀) + (if y = 0 then 0 else Pa) = 0 :=
        congrArg Subtype.val h
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
      rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl
      · rfl
      · exfalso
        simp only [ite_true, h1ne0, ite_false, zero_add] at hv
        exact hPa_ne0 hv
      · exfalso
        simp only [h1ne0, ite_false, ite_true, add_zero] at hv
        exact hP₀_ne0 hv
      · exfalso
        simp only [h1ne0, ite_false, hP₀_add_Pa] at hv
        exact hPb_ne0 hv
    · rintro ⟨P, hP⟩
      rcases (hmem_iff P).mp (AddSubgroup.torsionBy.nsmul_iff.mp hP) with rfl | rfl | rfl | rfl
      · exact ⟨(0, 0), Subtype.ext (by simp [φ])⟩
      · exact ⟨(1, 0), Subtype.ext (by simp [φ])⟩
      · exact ⟨(0, 1), Subtype.ext (by simp [φ])⟩
      · exact ⟨(1, 1), Subtype.ext (by simp [φ, hP₀_add_Pa])⟩
  exact ⟨(AddEquiv.ofBijective φ hbij).symm⟩

/-- Over a finite field with `-1` non-square, `8` divides `#(agmCurve v)(F)`. -/
theorem eight_dvd_card_agmCurve_point {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    let h2 := two_ne_zero_of_not_isSquare_neg_one hnsq
    let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
    8 ∣ Nat.card (agmCurve v).toAffine.Point := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
  dsimp only
  have hsub8 : ∀ (Q R T : (agmCurve v).toAffine.Point),
      (2 : ℕ) • Q = T → (2 : ℕ) • T = 0 → T ≠ 0 → (2 : ℕ) • R = 0 → R ≠ 0 → R ≠ T →
      8 ∣ Nat.card (agmCurve v).toAffine.Point := by
    intro Q R T h2Q h2T hT0 h2R hR0 hRT
    have h4Q : (4 : ℕ) • Q = 0 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_nsmul, h2Q, h2T]
    let f : (ZMod 4 × ZMod 2) →+ (agmCurve v).toAffine.Point :=
      { toFun := fun p ↦ p.1.val • Q + p.2.val • R
        map_zero' := by simp
        map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
          have hmod4 : ∀ n : ℕ, (n % 4) • Q = n • Q := fun n ↦ by
            conv_rhs => rw [← Nat.div_add_mod n 4, add_nsmul, mul_comm 4, mul_nsmul', h4Q,
              smul_zero, zero_add]
          have hmod2 : ∀ n : ℕ, (n % 2) • R = n • R := fun n ↦ by
            conv_rhs => rw [← Nat.div_add_mod n 2, add_nsmul, mul_comm 2, mul_nsmul', h2R,
              smul_zero, zero_add]
          simp only [Prod.fst_add, Prod.snd_add, ZMod.val_add, hmod4, hmod2, add_nsmul]
          abel }
    have hfinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨a, b⟩ hab
      have hQ0 : Q ≠ 0 := fun h ↦ hT0 (by rw [← h2Q, h, smul_zero])
      have hQR : Q ≠ R := fun h ↦ hT0 (by rw [← h2Q, h, h2R])
      have h3Q0 : (3 : ℕ) • Q ≠ 0 := fun h ↦ hQ0 (by
        have : (3 : ℕ) • Q + Q = 0 := by rwa [← succ_nsmul]
        rw [h, zero_add] at this; exact this)
      have h3QR : (3 : ℕ) • Q ≠ R := fun h ↦ by
        have h6 : (2 : ℕ) • ((3 : ℕ) • Q) = T := by
          rw [← mul_nsmul, show 2 * 3 = 4 + 2 by norm_num, add_nsmul, h4Q, zero_add, h2Q]
        rw [h, h2R] at h6; exact hT0 h6.symm
      have hRneg : -R = R := (eq_neg_of_add_eq_zero_left (by rwa [← two_nsmul])).symm
      have hTneg : -T = T := (eq_neg_of_add_eq_zero_left (by rwa [← two_nsmul])).symm
      change a.val • Q + b.val • R = 0 at hab
      have hz4 : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      have hv04 : (0 : ZMod 4).val = 0 := rfl
      have hv14 : (1 : ZMod 4).val = 1 := rfl
      have hv24 : (2 : ZMod 4).val = 2 := rfl
      have hv34 : (3 : ZMod 4).val = 3 := rfl
      have hv02 : (0 : ZMod 2).val = 0 := rfl
      have hv12 : (1 : ZMod 2).val = 1 := rfl
      rcases hz4 a with rfl | rfl | rfl | rfl <;> rcases hz2 b with rfl | rfl
      · rfl
      · exfalso
        rw [hv04, hv12, zero_smul, one_smul, zero_add] at hab
        exact hR0 hab
      · exfalso
        rw [hv14, hv02, one_smul, zero_smul, add_zero] at hab
        exact hQ0 hab
      · exfalso
        rw [hv14, hv12, one_smul, one_smul] at hab
        exact hQR (by rw [eq_neg_of_add_eq_zero_left hab, hRneg])
      · exfalso
        rw [hv24, hv02, zero_smul, add_zero, h2Q] at hab
        exact hT0 hab
      · exfalso
        rw [hv24, hv12, one_smul, h2Q] at hab
        exact hRT (by rw [eq_neg_of_add_eq_zero_right hab, hTneg])
      · exfalso
        rw [hv34, hv02, zero_smul, add_zero] at hab
        exact h3Q0 hab
      · exfalso
        rw [hv34, hv12, one_smul] at hab
        exact h3QR (by rw [eq_neg_of_add_eq_zero_left hab, hRneg])
    have hcard_range : Nat.card f.range = 8 := by
      have heq : Nat.card (Set.range f) = Nat.card (ZMod 4 × ZMod 2) :=
        Nat.card_congr (Equiv.ofInjective f hfinj).symm
      change Nat.card (Set.range f) = 8
      rw [heq, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    have hdvd := Subgroup.card_subgroup_dvd_card f.range.toSubgroup
    exact hcard_range ▸ hdvd
  by_cases hsq : IsSquare (v.a ^ 2 - v.b ^ 2)
  · rcases hsq with ⟨w, hw⟩
    obtain ⟨Q, hQ⟩ := agmCurve_double_eq_root h2 v (w := w) v.ha v.hb (a_sq_ne_b_sq v) rfl rfl
      (by linear_combination -hw) (agmCurve_nonsingular_aSq h2 v)
    exact hsub8 Q (agmZeroPoint h2 v) (agmASqPoint h2 v) hQ
      (two_nsmul_some_zero_eq_zero (agmCurve_a₁ v) (agmCurve_a₃ v) _)
      (Affine.Point.some_ne_zero _)
      (two_nsmul_some_zero_eq_zero (agmCurve_a₁ v) (agmCurve_a₃ v) _)
      (Affine.Point.some_ne_zero _) (fun h ↦ by
        have hx := congrArg Affine.Point.xCoord h
        simp only [agmZeroPoint, agmASqPoint, Affine.Point.xCoord_some] at hx
        exact pow_ne_zero 2 v.ha hx.symm)
  · have hneg : IsSquare (v.b ^ 2 - v.a ^ 2) := by
      rw [show v.b ^ 2 - v.a ^ 2 = -(v.a ^ 2 - v.b ^ 2) by ring]
      exact (isSquare_neg_iff_not_isSquare hnsq (sub_ne_zero.mpr (a_sq_ne_b_sq v))).mpr hsq
    rcases hneg with ⟨w, hw⟩
    obtain ⟨Q, hQ⟩ := agmCurve_double_eq_root h2 v (w := w) v.hb v.ha (a_sq_ne_b_sq v).symm
      (add_comm _ _) (mul_comm _ _) (by linear_combination -hw) (agmCurve_nonsingular_bSq h2 v)
    exact hsub8 Q (agmZeroPoint h2 v) (agmBSqPoint h2 v) hQ
      (two_nsmul_some_zero_eq_zero (agmCurve_a₁ v) (agmCurve_a₃ v) _)
      (Affine.Point.some_ne_zero _)
      (two_nsmul_some_zero_eq_zero (agmCurve_a₁ v) (agmCurve_a₃ v) _)
      (Affine.Point.some_ne_zero _) (fun h ↦ by
        have hx := congrArg Affine.Point.xCoord h
        simp only [agmZeroPoint, agmBSqPoint, Affine.Point.xCoord_some] at hx
        exact pow_ne_zero 2 v.hb hx.symm)

/-- **Discriminant congruence mod 8**: over a finite field of cardinality `q ≡ 3 (mod 4)`, every
AGM curve `agmCurve v` has endomorphism discriminant `endDiscr (agmCurve v) hπ ≡ 7 (mod 8)`. -/
theorem endDiscr_agmCurve_mod_eight {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) (v : AdmissiblePair F) :
    let h2 := two_ne_zero_of_card_mod_four hq4
    let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
    let hπ := frobenius_notMem_intCast_of_card_mod_four hq4 (agmCurve v)
    QuadraticEnd.endDiscr (agmCurve v) hπ % 8 = 7 := by
  classical
  have hnsq : ¬ IsSquare (-1 : F) := not_isSquare_neg_one_of_card_mod_four hq4
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four hq4
  let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
  let hπ := frobenius_notMem_intCast_of_card_mod_four hq4 (agmCurve v)
  dsimp only
  obtain ⟨m, hm⟩ := eight_dvd_card_agmCurve_point hnsq v
  have ht_eq := (agmCurve v).frobeniusTrace_eq_card_point
  set q : ℤ := (Nat.card F : ℤ)
  set t : ℤ := (agmCurve v).frobeniusTrace
  have htm : t = q + 1 - 8 * (m : ℤ) := by
    have hmZ : (Nat.card (agmCurve v).toAffine.Point : ℤ) = 8 * (m : ℤ) := by exact_mod_cast hm
    linarith
  obtain ⟨f, hf⟩ :=
    (EndomorphismOrder.hasFullNTorsion_iff_exists_nsmul_eq_one_sub_frobenius (agmCurve v) h2).mp
      (agmCurve_hasFullTwoTorsion h2 v)
  have hq4Z : q % 4 = 3 := by dsimp only [q]; exact_mod_cast hq4
  set k : ℤ := q / 4
  have hq_eq : q = 4 * k + 3 := by omega
  set b : ℤ := 4 * (m : ℤ) - 2 * k - 1
  set c : ℤ := 2 * (m : ℤ)
  have hb_eq : 2 * b = 2 - t := by omega
  have hc_eq : 4 * c = q + 1 - t := by omega
  have hf_poly : f * f - b • f + c • 1 = 0 := by
    apply QuadraticEnd.toFractionField_injective hπ
    have hπeq := QuadraticEnd.frobenius_sq_sub_trace_mul_add_card hπ
    have hfK : (2 : QuadraticEnd.FractionField hπ) * QuadraticEnd.toFractionField hπ f =
        1 - QuadraticEnd.frobenius hπ := by
      have h := congrArg (QuadraticEnd.toFractionField hπ) hf
      rw [map_nsmul, map_sub, map_one, ← QuadraticEnd.frobenius_def, nsmul_eq_mul] at h
      simpa using h
    have hbK : (2 : QuadraticEnd.FractionField hπ) * (b : QuadraticEnd.FractionField hπ) =
        2 - (t : QuadraticEnd.FractionField hπ) := by exact_mod_cast hb_eq
    have hcK : (4 : QuadraticEnd.FractionField hπ) * (c : QuadraticEnd.FractionField hπ) =
        (q : QuadraticEnd.FractionField hπ) + 1 - (t : QuadraticEnd.FractionField hπ) := by
      exact_mod_cast hc_eq
    simp only [map_add, map_sub, map_mul, map_zero, zsmul_eq_mul, mul_one, map_intCast]
    have h4 : (4 : QuadraticEnd.FractionField hπ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h4
    rw [mul_zero]
    have hqK : (q : QuadraticEnd.FractionField hπ) = ((Nat.card F : ℕ) :
        QuadraticEnd.FractionField hπ) := by dsimp only [q]; push_cast; rfl
    linear_combination (2 * QuadraticEnd.toFractionField hπ f + 1 - QuadraticEnd.frobenius hπ) *
      hfK - 2 * QuadraticEnd.toFractionField hπ f * hbK + hcK + hπeq + hqK -
      (2 - (t : QuadraticEnd.FractionField hπ)) * hfK
  have hdisc_eq : 4 * (4 * c - b ^ 2) = 4 * q - t ^ 2 := by
    linear_combination 4 * hc_eq - (2 * b + 2 - t) * hb_eq
  have hlt := QuadraticEnd.frobeniusTrace_sq_lt_four_mul_card hπ
  have hdisc_lt : b ^ 2 < 4 * c := by linarith
  obtain ⟨d, hdpos, hd_eq⟩ :=
    QuadraticEnd.exists_sq_mul_endDiscr_eq_of_endomorphism hπ hf_poly hdisc_lt
  have hodd_sq : ∀ u : ℤ, (2 * u + 1) ^ 2 % 8 = 1 := fun u ↦ by
    have hsq : (2 * u + 1) ^ 2 = 4 * (u * (u + 1)) + 1 := by ring
    rw [hsq]
    have ⟨r, hr⟩ : 2 ∣ u * (u + 1) := by
      rcases Int.even_or_odd u with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (2 * r + 1), by rw [hr]; ring⟩
      · exact ⟨(2 * r + 1) * (r + 1), by rw [hr]; ring⟩
    rw [hr]; omega
  have hmod8 : (4 * c - b ^ 2) % 8 = 7 := by
    have h1 : 4 * c - b ^ 2 = 8 * (m : ℤ) - (2 * (2 * (m : ℤ) - k - 1) + 1) ^ 2 := by
      dsimp only [b, c]; ring
    have h2 := hodd_sq (2 * (m : ℤ) - k - 1)
    omega
  have hdD_mod8 : (d ^ 2 * QuadraticEnd.endDiscr (agmCurve v) hπ) % 8 = 7 := by
    rw [hd_eq]
    have hpos : 0 ≤ 4 * c - b ^ 2 := by linarith
    omega
  have hd_odd : Odd d := by
    rcases Nat.even_or_odd d with ⟨r, rfl⟩ | hodd
    · exfalso
      have : 4 ∣ (r + r) ^ 2 * QuadraticEnd.endDiscr (agmCurve v) hπ :=
        ⟨r ^ 2 * QuadraticEnd.endDiscr (agmCurve v) hπ, by ring⟩
      omega
    · exact hodd
  obtain ⟨r, rfl⟩ := hd_odd
  have hdsq8 : (2 * r + 1) ^ 2 % 8 = 1 := by
    have hZ := hodd_sq (r : ℤ)
    exact_mod_cast hZ
  rw [Nat.mul_mod, hdsq8, one_mul, Nat.mod_mod] at hdD_mod8
  exact hdD_mod8

/-! #### Odd conductor and splitting of `(2)` in quadratic orders of discriminant `≡ 1 (mod 8)` -/

/-- If an order `O` in a quadratic number field `K` has negative discriminant `-D` with
`D % 8 = 7`, then `O.index` is odd and `(2 : 𝓞 K)` splits as `𝔭₁ * 𝔭₂` for two distinct prime
ideals `𝔭₁, 𝔭₂` of `𝓞 K` with `Ideal.absNorm = 2` and `𝔭₁ = Ideal.span {2, ω}`,
`𝔭₂ = Ideal.span {2, ω - 1}` for an explicit `ω ∈ O.toRingOfIntegers`. -/
theorem exists_splitting_two_of_discr_mod_eight {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K) {D : ℕ}
    (hdiscr : O.discr = -(D : ℤ)) (hD8 : D % 8 = 7) :
    Odd O.index ∧
    ∃ (ω : 𝓞 K) (𝔭₁ 𝔭₂ : Ideal (𝓞 K)),
      ω ∈ O.toRingOfIntegers ∧
      𝔭₁ = Ideal.span {(2 : 𝓞 K), ω} ∧
      𝔭₂ = Ideal.span {(2 : 𝓞 K), ω - 1} ∧
      𝔭₁.IsPrime ∧ 𝔭₂.IsPrime ∧ 𝔭₁ ≠ 𝔭₂ ∧
      Ideal.absNorm 𝔭₁ = 2 ∧ Ideal.absNorm 𝔭₂ = 2 ∧
      𝔭₁ * 𝔭₂ = Ideal.span {(2 : 𝓞 K)} := by
  have hDpos : 0 < D := by omega
  have hD4 : (-(D : ℤ)) % 4 = 0 ∨ (-(D : ℤ)) % 4 = 1 := Or.inr (by omega)
  have _ : Fact (¬ IsSquare (-(D : ℤ))) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩
  have hidx_odd : Odd O.index := by
    rcases Nat.even_or_odd O.index with ⟨k, hk⟩ | hodd
    · exfalso
      have h := O.discr_eq_index_sq_mul
      rw [hdiscr, hk] at h
      have h4 : (4 : ℤ) ∣ -(D : ℤ) :=
        ⟨(k : ℤ) ^ 2 * NumberField.discr K, by rw [h]; push_cast; ring⟩
      omega
    · exact hodd
  obtain ⟨δ, hδ⟩ := Multiquadratic.exists_sq_eq_discr hK
  have hfδ : ((O.index : K) * δ) ^ 2 = ((-(D : ℤ) : ℤ) : K) := by
    rw [mul_pow, hδ]
    have h := O.discr_eq_index_sq_mul
    rw [hdiscr] at h
    exact_mod_cast h.symm
  have _ : NeZero O.index := ⟨O.index_ne_zero⟩
  have hOeq : QuadraticOrder.numberFieldOrderOfSqrt (-(D : ℤ)) hD4 ((O.index : K) * δ) hfδ hK =
      O := by
    rw [QuadraticOrder.numberFieldOrderOfSqrt_eq_intAddMulOrder hK
      (f := O.index) hD4 (hdiscr.symm.trans O.discr_eq_index_sq_mul) _ hfδ,
      ← NumberFieldOrder.eq_intAddMulOrder_index hK O]
  set δ' : K := (O.index : K) * δ
  set ωK : K := (1 + δ') / 2
  set m : ℤ := (((D + 1) / 4 : ℕ) : ℤ)
  have hm_eq : 4 * m = (D : ℤ) + 1 := by omega
  have hm_even : Even m := ⟨(((D + 1) / 8 : ℕ) : ℤ), by omega⟩
  have hωK_mem : ωK ∈ O.toSubalgebra := by
    rw [← hOeq, QuadraticOrder.mem_numberFieldOrderOfSqrt_iff]
    refine ⟨(((D + 1) / 2 : ℕ) : ℤ), 1, ?_⟩
    dsimp only [ωK]
    have hD1 : (((D + 1) / 2 : ℕ) : K) * 2 = (D : K) + 1 := by
      have : 2 * ((D + 1) / 2) = D + 1 := by omega
      exact_mod_cast (mul_comm _ 2).trans this
    simp only [zsmul_eq_mul, Int.cast_natCast, Int.cast_neg]
    have h2 : (2 : K) ≠ 0 := by norm_num
    field_simp [h2]; linear_combination -hD1
  let ω : 𝓞 K := ⟨ωK, O.le_ringOfIntegers hωK_mem⟩
  have hω_mem : ω ∈ O.toRingOfIntegers := (NumberFieldOrder.mem_toRingOfIntegers _).mpr hωK_mem
  have hω_quad : ω * (ω - 1) = -(m : 𝓞 K) := by
    apply Subtype.ext
    change ωK * (ωK - 1) = -(m : K)
    have hmK : (4 : K) * (m : K) = (D : K) + 1 := by exact_mod_cast hm_eq
    have hδ'2 : δ' ^ 2 = -(D : K) := by simpa using hfδ
    dsimp only [ωK]
    have h2 : (2 : K) ≠ 0 := by norm_num
    field_simp [h2]; linear_combination hδ'2 + hmK
  set 𝔭₁ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), ω}
  set 𝔭₂ : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), ω - 1}
  have h2_in_p1 : (2 : 𝓞 K) ∈ 𝔭₁ := Ideal.subset_span (Set.mem_insert _ _)
  have hω_in_p1 : ω ∈ 𝔭₁ := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have h2_in_p2 : (2 : 𝓞 K) ∈ 𝔭₂ := Ideal.subset_span (Set.mem_insert _ _)
  have hω1_in_p2 : ω - 1 ∈ 𝔭₂ := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hsup : 𝔭₁ ⊔ 𝔭₂ = ⊤ := by
    rw [Ideal.eq_top_iff_one, show (1 : 𝓞 K) = ω + (-(ω - 1)) by ring]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hω_in_p1)
      (Submodule.mem_sup_right (neg_mem hω1_in_p2))
  have hmul : 𝔭₁ * 𝔭₂ = Ideal.span {(2 : 𝓞 K)} := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.mul_le]
      intro x hx y hy
      obtain ⟨a₁, b₁, rfl⟩ := Ideal.mem_span_pair.mp hx
      obtain ⟨a₂, b₂, rfl⟩ := Ideal.mem_span_pair.mp hy
      obtain ⟨r, hr⟩ := hm_even
      have h2m : (2 : 𝓞 K) ∣ ω * (ω - 1) := by
        rw [hω_quad]; refine ⟨-(r : 𝓞 K), ?_⟩
        rw [show m = 2 * r by omega]; push_cast; ring
      obtain ⟨t, ht⟩ := h2m
      rw [Ideal.mem_span_singleton]
      exact ⟨2 * a₁ * a₂ + a₁ * b₂ * (ω - 1) + b₁ * a₂ * ω + b₁ * b₂ * t, by
        linear_combination b₁ * b₂ * ht⟩
    · rw [Ideal.span_singleton_le_iff_mem, show (2 : 𝓞 K) = ω * 2 - 2 * (ω - 1) by ring]
      exact sub_mem (Ideal.mul_mem_mul hω_in_p1 h2_in_p2) (Ideal.mul_mem_mul h2_in_p1 hω1_in_p2)
  have _ : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have htrace_ωK : Algebra.trace ℚ K ωK = 1 := by
    have hδ'_not_rat : δ' ∉ Set.range (algebraMap ℚ K) := by
      rintro ⟨q, hq⟩
      have hq2 : q ^ 2 = -(D : ℚ) := (algebraMap ℚ K).injective <| by
        rw [map_pow, hq, hfδ]; simp
      have : (0 : ℚ) ≤ q ^ 2 := sq_nonneg q
      have : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hDpos
      linarith
    have htrδ' : Algebra.trace ℚ K δ' = 0 := by
      simpa using _root_.Algebra.IsQuadraticExtension.trace_eq_neg_of_sq_add_mul_add_eq_zero
        (K := ℚ) (L := K) hδ'_not_rat (t := 0) (c := (D : ℚ)) (by simp [hfδ])
    have hω_split : ωK = algebraMap ℚ K (1 / 2) + algebraMap ℚ K (1 / 2) * δ' := by
      dsimp only [ωK]; simp; ring
    rw [hω_split, _root_.Algebra.IsQuadraticExtension.trace_algebraMap_add_algebraMap_mul,
      htrδ']; ring
  have hnot_div2 : ∀ (z : 𝓞 K) (c : ℚ), (Algebra.trace ℚ K (z : K) = c) →
      (c = 1 ∨ c = -1) → z ∉ Ideal.span {(2 : 𝓞 K)} := fun z c htr hc hmem ↦ by
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
    have huK : (u : K) = (1 / 2 : ℚ) • (z : K) := by
      have h := congrArg (algebraMap (𝓞 K) K) hu
      simp only [map_mul, map_ofNat] at h
      rw [Algebra.smul_def]; simp only [map_div₀, map_one, map_ofNat]
      have h2 : (2 : K) ≠ 0 := by norm_num
      linear_combination -(1 / 2 : K) * h
    have htr_u : (Algebra.trace ℤ (𝓞 K) u : ℚ) = c / 2 := by
      rw [Algebra.coe_trace_int, huK, map_smul, htr]; ring
    have h2u : 2 * (Algebra.trace ℤ (𝓞 K) u : ℚ) = c := by rw [htr_u]; ring
    rcases hc with rfl | rfl
    · have : 2 * Algebra.trace ℤ (𝓞 K) u = 1 := by exact_mod_cast h2u
      omega
    · have : 2 * Algebra.trace ℤ (𝓞 K) u = -1 := by exact_mod_cast h2u
      omega
  have htr_one : Algebra.trace ℚ K (1 : K) = 2 := by
    rw [show (1 : K) = algebraMap ℚ K 1 by simp, Algebra.trace_algebraMap, hK]; norm_num
  have hp1_ne_top : 𝔭₁ ≠ ⊤ := fun htop ↦ by
    rw [htop, Ideal.top_mul] at hmul
    exact hnot_div2 (ω - 1) (-1)
      (by change Algebra.trace ℚ K (ωK - 1) = -1; rw [map_sub, htrace_ωK, htr_one]; norm_num)
      (Or.inr rfl) (hmul ▸ hω1_in_p2)
  have hp2_ne_top : 𝔭₂ ≠ ⊤ := fun htop ↦ by
    rw [htop, Ideal.mul_top] at hmul
    exact hnot_div2 ω 1 htrace_ωK (Or.inl rfl) (hmul ▸ hω_in_p1)
  have hnorm2 : Ideal.absNorm (Ideal.span {(2 : 𝓞 K)}) = 4 := by
    rw [Ideal.absNorm_span_singleton, show (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 by simp,
      Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank K, hK]
    norm_num
  have hnorm_mul : Ideal.absNorm 𝔭₁ * Ideal.absNorm 𝔭₂ = 4 := by rw [← map_mul, hmul, hnorm2]
  have hnorm1_ne1 : Ideal.absNorm 𝔭₁ ≠ 1 := fun h ↦ hp1_ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hnorm2_ne1 : Ideal.absNorm 𝔭₂ ≠ 1 := fun h ↦ hp2_ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hnorm1_ne0 : Ideal.absNorm 𝔭₁ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hnorm_mul; omega
  have hnorm2_ne0 : Ideal.absNorm 𝔭₂ ≠ 0 := fun h ↦ by rw [h, mul_zero] at hnorm_mul; omega
  have hnorm1 : Ideal.absNorm 𝔭₁ = 2 := by
    have : 2 ≤ Ideal.absNorm 𝔭₁ := by omega
    have : 2 ≤ Ideal.absNorm 𝔭₂ := by omega
    nlinarith
  have hnorm2' : Ideal.absNorm 𝔭₂ = 2 := by rw [hnorm1] at hnorm_mul; omega
  exact ⟨hidx_odd, ω, 𝔭₁, 𝔭₂, hω_mem, rfl, rfl,
    Ideal.isPrime_of_irreducible_absNorm (hnorm1 ▸ Nat.prime_two),
    Ideal.isPrime_of_irreducible_absNorm (hnorm2' ▸ Nat.prime_two),
    fun h ↦ hp1_ne_top (by rw [← hsup, h, sup_idem]), hnorm1, hnorm2', hmul⟩

/-- Any prime ideal `𝔭` of `𝓞 K` containing `2` must be one of `𝔭₁, 𝔭₂`, is prime to the
conductor, and both primes above `(2)` have the same order in `Pic O`. -/
theorem prime_above_two_pic_orderOf {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K) {D : ℕ}
    (hdiscr : O.discr = -(D : ℤ)) (hD8 : D % 8 = 7)
    {𝔭 𝔮 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsPrime) (h2𝔭 : (2 : 𝓞 K) ∈ 𝔭)
    (h𝔮 : 𝔮.IsPrime) (h2𝔮 : (2 : 𝓞 K) ∈ 𝔮) :
    ∃ (h𝔭_mem : 𝔭 ∈ integralIdealsPrimeTo O.conductorModulus)
      (h𝔮_mem : 𝔮 ∈ integralIdealsPrimeTo O.conductorModulus),
      orderOf (O.picClass ⟨𝔭, h𝔭_mem⟩) = orderOf (O.picClass ⟨𝔮, h𝔮_mem⟩) := by
  obtain ⟨hidx_odd, _, 𝔭₁, 𝔭₂, -, -, -, hp1, hp2, -, hnorm1, hnorm2, hmul⟩ :=
    exists_splitting_two_of_discr_mod_eight hK O hdiscr hD8
  have hcop2 : Nat.Coprime 2 O.index := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    exact fun ⟨m, hm⟩ ↦ by obtain ⟨k, hk⟩ := hidx_odd; omega
  have hmem_cond : ∀ (I : Ideal (𝓞 K)), Ideal.absNorm I = 2 →
      I ∈ integralIdealsPrimeTo O.conductorModulus := fun I hI ↦
    O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr
      ⟨fun hbot ↦ by rw [hbot, Ideal.absNorm_bot] at hI; omega,
       by rw [O.conductor_eq_span_index hK]; exact sup_span_natCast_eq_top_of_coprime_absNorm
            (hI ▸ hcop2)⟩
  have hmem_cases : ∀ (I : Ideal (𝓞 K)), I.IsPrime → (2 : 𝓞 K) ∈ I → I = 𝔭₁ ∨ I = 𝔭₂ := by
    intro I hI h2I
    rcases (hI.mul_le).mp (by rw [hmul, Ideal.span_singleton_le_iff_mem]; exact h2I) with h1 | h2
    · exact Or.inl ((hp1.isMaximal (fun hbot ↦ by
        rw [hbot, Ideal.absNorm_bot] at hnorm1; omega)).eq_of_le hI.ne_top h1).symm
    · exact Or.inr ((hp2.isMaximal (fun hbot ↦ by
        rw [hbot, Ideal.absNorm_bot] at hnorm2; omega)).eq_of_le hI.ne_top h2).symm
  have hp1_mem := hmem_cond 𝔭₁ hnorm1
  have hp2_mem := hmem_cond 𝔭₂ hnorm2
  have hinv : O.picClass ⟨𝔭₁, hp1_mem⟩ * O.picClass ⟨𝔭₂, hp2_mem⟩ = 1 := by
    rw [← map_mul, O.picClass_eq_one_iff]
    exact ⟨(2 : 𝓞 K), Subalgebra.natCast_mem _ 2, hmul⟩
  have hord_eq : orderOf (O.picClass ⟨𝔭₁, hp1_mem⟩) = orderOf (O.picClass ⟨𝔭₂, hp2_mem⟩) := by
    rw [eq_inv_of_mul_eq_one_right hinv, orderOf_inv]
  rcases hmem_cases 𝔭 h𝔭 h2𝔭 with rfl | rfl <;> rcases hmem_cases 𝔮 h𝔮 h2𝔮 with rfl | rfl
  · exact ⟨hp1_mem, hp1_mem, rfl⟩
  · exact ⟨hp1_mem, hp2_mem, hord_eq⟩
  · exact ⟨hp2_mem, hp1_mem, hord_eq.symm⟩
  · exact ⟨hp2_mem, hp2_mem, rfl⟩

end Papers.arxiv_2302_10387
