module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham Roy, "Generalized Mahler measures of
   Laurent polynomials", arXiv:2308.04601, https://arxiv.org/abs/2308.04601, DOI:
   https://doi.org/10.1007/s11139-023-00814-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.TorusGelfond.MahlerMeasure
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Connected.PathConnected

/-!
# Core Definitions for Generalized Mahler Measure of Laurent Polynomials

This module defines multivariate complex Laurent polynomials on Mathlib's `AddMonoidAlgebra`,
evaluation on arbitrary poly-tori $\mathbb{T}_{\mathfrak{a}}^n$, the generalized Mahler measure
$\mathrm{m}_{\mathfrak{a}}(P)$ (Definition 1.1), the torus image $\mathcal{K}_{\mathfrak{a}}$
and its unbounded complement component $U_{\mathfrak{a}}$, univariate slice polynomials, root
counts $\varrho_{\mathfrak{a}, k}^j$, Laurent orders $\nu_{\mathfrak{a}, k}^j$, and foundational
bridges to `MvPolynomial.logMahlerMeasure` and `Polynomial.logMahlerMeasure`.

## Source correspondence

* `Main_Article_Subham_Roy.tex`:
  - Definition 1.1 (`\label{def3}`, L159–161): `generalizedMahlerMeasure`, `standardMahlerMeasure`.
  - Equations (3)–(4) (`\label{Rh}`, L174–179) and §7 (L939–974):
    `familyPoly`, `torusImage`, `torusRadius`, `unboundedComponent`, `poleOrderVar`, `degVar`,
    `slicePoly`, `leadingCoeffVar`, `constCoeffVar`, `rootsInsideCount`, `laurentOrder`.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_04601

open MeasureTheory AddCircle Real UnitAddTorus
open scoped ComplexConjugate

/-! ### Multivariate complex Laurent polynomials -/

/-- Multivariate complex Laurent polynomials $\mathbb{C}[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$,
represented canonically as `AddMonoidAlgebra ℂ (Fin n → ℤ)`. -/
abbrev LaurentPoly (n : ℕ) := AddMonoidAlgebra ℂ (Fin n → ℤ)

/-- Constant complex Laurent polynomial `c`. -/
def laurentC {n : ℕ} (c : ℂ) : LaurentPoly n := AddMonoidAlgebra.single 0 c

/-- Monomial $c \cdot x^m$ in `LaurentPoly n`. -/
def laurentMonomial {n : ℕ} (m : Fin n → ℤ) (c : ℂ) : LaurentPoly n :=
  AddMonoidAlgebra.single m c

/-- Coordinate Laurent monomial $x_j^e$ in `LaurentPoly n`. -/
def laurentVarPow {n : ℕ} (j : Fin n) (e : ℤ) : LaurentPoly n :=
  AddMonoidAlgebra.single (Pi.single j e) 1

/-- Bivariate variable $x$ in `LaurentPoly 2`. -/
def varX : LaurentPoly 2 := laurentVarPow 0 1

/-- Bivariate variable $y$ in `LaurentPoly 2`. -/
def varY : LaurentPoly 2 := laurentVarPow 1 1

/-- Evaluation of a complex Laurent polynomial $P \in \mathbb{C}[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$
at a point $z \in \mathbb{C}^n$ (well-defined on $(\mathbb{C}^*)^n$). -/
def evalLaurent {n : ℕ} (P : LaurentPoly n) (z : Fin n → ℂ) : ℂ :=
  P.coeff.sum fun m c ↦ c * ∏ i : Fin n, (z i) ^ (m i)

/-- Constant term $[P]_0$ of a Laurent polynomial $P$. -/
def constTerm {n : ℕ} (P : LaurentPoly n) : ℂ := P.coeff 0

/-- A Laurent polynomial $Q$ has no constant term iff $[Q]_0 = 0$. -/
def HasNoConstTerm {n : ℕ} (Q : LaurentPoly n) : Prop := constTerm Q = 0

/-- The parameter family $P_k(x_1, \dots, x_n) = k - P(x_1, \dots, x_n)$. -/
def familyPoly {n : ℕ} (P : LaurentPoly n) (k : ℂ) : LaurentPoly n := laurentC k - P

/-- Scaling a Laurent polynomial by radii $\mathfrak{a} \in (\mathbb{R}_{>0})^n$:
$P_{\mathfrak{a}}(u) = P(a_1 u_1, \dots, a_n u_n)$. -/
def scaleLaurent {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) : LaurentPoly n :=
  P.coeff.sum fun m c ↦ AddMonoidAlgebra.single m (c * ∏ i : Fin n, (a i : ℂ) ^ (m i))

/-- Parameterization of the arbitrary poly-torus $\mathbb{T}_{\mathfrak{a}}^n$ by
`UnitAddTorus (Fin n)`: $\theta \mapsto (a_1 e^{2\pi i \theta_1}, \dots, a_n e^{2\pi i \theta_n})$.
-/
def torusParam {n : ℕ} (a : Fin n → ℝ) (θ : UnitAddTorus (Fin n)) : Fin n → ℂ :=
  fun i ↦ (a i : ℂ) * fourier 1 (θ i)

/-- Two-variable radius pair `![a, b]`. -/
def pairRadii (a b : ℝ) : Fin 2 → ℝ := ![a, b]

/-- Two-variable complex point `![x, y]`. -/
def pairPoint (x y : ℂ) : Fin 2 → ℂ := ![x, y]

theorem laurentC_def {n : ℕ} (c : ℂ) :
    laurentC (n := n) c = AddMonoidAlgebra.single 0 c := by rfl

theorem laurentMonomial_def {n : ℕ} (m : Fin n → ℤ) (c : ℂ) :
    laurentMonomial m c = AddMonoidAlgebra.single m c := by rfl

theorem laurentVarPow_def {n : ℕ} (j : Fin n) (e : ℤ) :
    laurentVarPow j e = AddMonoidAlgebra.single (Pi.single j e) 1 := by rfl

theorem varX_def : varX = laurentVarPow 0 1 := by rfl

theorem varY_def : varY = laurentVarPow 1 1 := by rfl

theorem evalLaurent_def {n : ℕ} (P : LaurentPoly n) (z : Fin n → ℂ) :
    evalLaurent P z = P.coeff.sum fun m c ↦ c * ∏ i : Fin n, (z i) ^ (m i) := by rfl

theorem constTerm_def {n : ℕ} (P : LaurentPoly n) : constTerm P = P.coeff 0 := by rfl

@[simp] theorem hasNoConstTerm_iff {n : ℕ} (Q : LaurentPoly n) :
    HasNoConstTerm Q ↔ constTerm Q = 0 := by rfl

theorem familyPoly_def {n : ℕ} (P : LaurentPoly n) (k : ℂ) :
    familyPoly P k = laurentC k - P := by rfl

theorem scaleLaurent_def {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) :
    scaleLaurent a P =
      P.coeff.sum fun m c ↦ AddMonoidAlgebra.single m (c * ∏ i : Fin n, (a i : ℂ) ^ (m i)) := by
  rfl

@[simp] theorem torusParam_apply {n : ℕ} (a : Fin n → ℝ) (θ : UnitAddTorus (Fin n)) (i : Fin n) :
    torusParam a θ i = (a i : ℂ) * fourier 1 (θ i) := by rfl

@[simp] theorem pairRadii_zero (a b : ℝ) : pairRadii a b 0 = a := by rfl

@[simp] theorem pairRadii_one (a b : ℝ) : pairRadii a b 1 = b := by rfl

@[simp] theorem pairPoint_zero (x y : ℂ) : pairPoint x y 0 = x := by rfl

@[simp] theorem pairPoint_one (x y : ℂ) : pairPoint x y 1 = y := by rfl

@[simp] theorem evalLaurent_zero {n : ℕ} (z : Fin n → ℂ) :
    evalLaurent (0 : LaurentPoly n) z = 0 := by
  simp [evalLaurent]

@[simp] theorem evalLaurent_single {n : ℕ} (m : Fin n → ℤ) (c : ℂ) (z : Fin n → ℂ) :
    evalLaurent (AddMonoidAlgebra.single m c) z = c * ∏ i : Fin n, (z i) ^ (m i) := by
  classical
  simp [evalLaurent, Finsupp.sum_single_index]

@[simp] theorem evalLaurent_laurentC {n : ℕ} (c : ℂ) (z : Fin n → ℂ) :
    evalLaurent (laurentC c) z = c := by
  simp [laurentC]

@[simp] theorem evalLaurent_laurentMonomial {n : ℕ} (m : Fin n → ℤ) (c : ℂ) (z : Fin n → ℂ) :
    evalLaurent (laurentMonomial m c) z = c * ∏ i : Fin n, (z i) ^ (m i) := by
  simp [laurentMonomial]

@[simp] theorem evalLaurent_one {n : ℕ} (z : Fin n → ℂ) :
    evalLaurent (1 : LaurentPoly n) z = 1 := by
  rw [AddMonoidAlgebra.one_def, evalLaurent_single]
  simp

@[simp] theorem evalLaurent_add {n : ℕ} (P Q : LaurentPoly n) (z : Fin n → ℂ) :
    evalLaurent (P + Q) z = evalLaurent P z + evalLaurent Q z := by
  classical
  simp only [evalLaurent, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)

@[simp] theorem evalLaurent_neg {n : ℕ} (P : LaurentPoly n) (z : Fin n → ℂ) :
    evalLaurent (-P) z = -evalLaurent P z := by
  have h := evalLaurent_add P (-P) z
  rw [add_neg_cancel, evalLaurent_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

@[simp] theorem evalLaurent_sub {n : ℕ} (P Q : LaurentPoly n) (z : Fin n → ℂ) :
    evalLaurent (P - Q) z = evalLaurent P z - evalLaurent Q z := by
  rw [sub_eq_add_neg, evalLaurent_add, evalLaurent_neg, sub_eq_add_neg]

@[simp] theorem evalLaurent_familyPoly {n : ℕ} (P : LaurentPoly n) (k : ℂ) (z : Fin n → ℂ) :
    evalLaurent (familyPoly P k) z = k - evalLaurent P z := by
  simp [familyPoly]

@[simp] theorem evalLaurent_smul {n : ℕ} (c : ℂ) (P : LaurentPoly n) (z : Fin n → ℂ) :
    evalLaurent (c • P) z = c * evalLaurent P z := by
  classical
  simp only [evalLaurent, AddMonoidAlgebra.coeff_smul]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  simp [mul_assoc]

/-- Evaluation of a product of Laurent polynomials at a nowhere-zero point `z ∈ (ℂ*)^n`. -/
theorem evalLaurent_mul {n : ℕ} (P Q : LaurentPoly n) {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0) :
    evalLaurent (P * Q) z = evalLaurent P z * evalLaurent Q z := by
  classical
  induction P using AddMonoidAlgebra.induction_on with
  | of m =>
    induction Q using AddMonoidAlgebra.induction_on with
    | of m' =>
      change evalLaurent (AddMonoidAlgebra.single m 1 * AddMonoidAlgebra.single m' 1) z =
        evalLaurent (AddMonoidAlgebra.single m 1) z *
          evalLaurent (AddMonoidAlgebra.single m' 1) z
      rw [AddMonoidAlgebra.single_mul_single, evalLaurent_single, evalLaurent_single,
        evalLaurent_single]
      simp only [one_mul]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact zpow_add₀ (hz i) (m i) (m' i)
    | add q₁ q₂ ih₁ ih₂ =>
      rw [mul_add, evalLaurent_add, evalLaurent_add, ih₁, ih₂, mul_add]
    | smul c q ih =>
      rw [mul_smul_comm, evalLaurent_smul, evalLaurent_smul, ih, mul_left_comm]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_mul, evalLaurent_add, evalLaurent_add, ih₁, ih₂, add_mul]
  | smul c p ih =>
    rw [smul_mul_assoc, evalLaurent_smul, evalLaurent_smul, ih, mul_assoc]

/-- Evaluation of `scaleLaurent a P` at `u` equals evaluation of `P` at `a_i * u_i`. -/
theorem evalLaurent_scaleLaurent {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) (u : Fin n → ℂ) :
    evalLaurent (scaleLaurent a P) u = evalLaurent P (fun i ↦ (a i : ℂ) * u i) := by
  classical
  have hsum : ∀ (S : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → ℂ),
      evalLaurent (∑ m ∈ S, AddMonoidAlgebra.single m (f m)) u =
        ∑ m ∈ S, f m * ∏ i : Fin n, (u i) ^ (m i) := by
    intro S f
    induction S using Finset.induction with
    | empty => simp
    | insert m s hms ih =>
      rw [Finset.sum_insert hms, evalLaurent_add, evalLaurent_single, ih, Finset.sum_insert hms]
  rw [scaleLaurent_def, Finsupp.sum, hsum, evalLaurent_def, Finsupp.sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (mul_zpow (a i : ℂ) (u i) (m i)).symm

/-- Coefficient formula for `scaleLaurent`. -/
@[simp] theorem scaleLaurent_coeff {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n)
    (m : Fin n → ℤ) :
    (scaleLaurent a P).coeff m = P.coeff m * ∏ i : Fin n, (a i : ℂ) ^ (m i) := by
  classical
  rw [scaleLaurent_def, Finsupp.sum, AddMonoidAlgebra.coeff_sum,
    ← Finsupp.applyAddHom_apply, map_sum]
  simp only [Finsupp.applyAddHom_apply]
  by_cases hm : m ∈ P.coeff.support
  · rw [Finset.sum_eq_single m]
    · simp [AddMonoidAlgebra.coeff_single]
    · intro k _ hkm
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
      exact fun h ↦ absurd h hkm
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · have h0 : P.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
      simp [h0]
    · intro k hk
      have hkm : k ≠ m := fun h ↦ hm (h ▸ hk)
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
      exact fun h ↦ absurd h hkm

/-- `scaleLaurent a P ≠ 0` iff `P ≠ 0` when all radii are nonzero. -/
theorem scaleLaurent_ne_zero_iff {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (P : LaurentPoly n) : scaleLaurent a P ≠ 0 ↔ P ≠ 0 := by
  constructor
  · intro h hP; apply h; ext m; simp [hP]
  · intro h hS
    apply h
    ext m
    have hm : (scaleLaurent a P).coeff m = 0 := by simp [hS]
    rw [scaleLaurent_coeff] at hm
    have hprod : ∏ i : Fin n, (a i : ℂ) ^ (m i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        zpow_ne_zero (m i) (Complex.ofReal_ne_zero.mpr (ha i))
    exact (mul_eq_zero.mp hm).resolve_right hprod

private lemma norm_fourier_one (x : UnitAddCircle) : ‖(fourier 1 x : ℂ)‖ = 1 := by
  rw [fourier_apply]
  simp

/-- Every point `torusParam a θ` has nonzero coordinates when `a i > 0`. -/
theorem torusParam_ne_zero {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (θ : UnitAddTorus (Fin n)) (i : Fin n) : torusParam a θ i ≠ 0 := by
  simp only [torusParam_apply]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (ha i))) ?_
  exact norm_ne_zero_iff.mp (by rw [norm_fourier_one]; norm_num)

/-- Norm of the `i`-th coordinate of `torusParam a θ` is `a i`. -/
theorem norm_torusParam {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (θ : UnitAddTorus (Fin n)) (i : Fin n) : ‖torusParam a θ i‖ = a i := by
  simp only [torusParam_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (ha i), norm_fourier_one, mul_one]

/-- Continuity of `θ ↦ evalLaurent P (torusParam a θ)` on `UnitAddTorus (Fin n)`. -/
theorem continuous_evalLaurent_torusParam {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (P : LaurentPoly n) :
    Continuous (fun θ : UnitAddTorus (Fin n) ↦ evalLaurent P (torusParam a θ)) := by
  classical
  simp only [evalLaurent, Finsupp.sum]
  have hsum : ∀ (S : Finset (Fin n → ℤ)),
      Continuous (fun θ : UnitAddTorus (Fin n) ↦
        ∑ m ∈ S, P.coeff m * ∏ i : Fin n, (torusParam a θ i) ^ (m i)) := by
    intro S
    induction S using Finset.induction with
    | empty => simpa using continuous_const
    | insert m s hms ih =>
      simp_rw [Finset.sum_insert hms]
      refine (continuous_const.mul ?_).add ih
      have hprod : ∀ (T : Finset (Fin n)),
          Continuous (fun θ : UnitAddTorus (Fin n) ↦ ∏ i ∈ T, (torusParam a θ i) ^ (m i)) := by
        intro T
        induction T using Finset.induction with
        | empty => simpa using continuous_const
        | insert i t hit iht =>
          simp_rw [Finset.prod_insert hit]
          have hbase : Continuous (fun θ : UnitAddTorus (Fin n) ↦ torusParam a θ i) :=
            continuous_const.mul ((fourier 1).continuous.comp (continuous_apply i))
          exact (hbase.zpow₀ (m i) (fun θ ↦ Or.inl (torusParam_ne_zero ha θ i))).mul iht
      exact hprod Finset.univ
  exact hsum P.coeff.support

/-! ### Generalized Mahler measure (Definition 1.1) and bridge to `MvPolynomial` -/

/-- **Definition 1.1**: The generalized logarithmic Mahler measure of a Laurent
polynomial $P \in \mathbb{C}[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$ over the torus
$\mathbb{T}_{\mathfrak{a}}^n$:
$$\mathrm{m}_{\mathfrak{a}}(P) = \frac{1}{(2\pi i)^n} \int_{\mathbb{T}_{\mathfrak{a}}^n}
\log |P(x_1, \dots, x_n)| \frac{dx_1}{x_1} \cdots \frac{dx_n}{x_n}.$$ -/
def generalizedMahlerMeasure {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) : ℝ :=
  ∫ θ : UnitAddTorus (Fin n), Real.log ‖evalLaurent P (torusParam a θ)‖

/-- Standard logarithmic Mahler measure $\mathrm{m}(P) = \mathrm{m}_{(1,\dots,1)}(P)$. -/
def standardMahlerMeasure {n : ℕ} (P : LaurentPoly n) : ℝ :=
  generalizedMahlerMeasure (fun _ ↦ 1) P

/-- Two-variable generalized Mahler measure $\mathrm{m}_{a, b}(P)$. -/
def generalizedMahlerMeasure2 (a b : ℝ) (P : LaurentPoly 2) : ℝ :=
  generalizedMahlerMeasure (pairRadii a b) P

theorem generalizedMahlerMeasure_def {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) :
    generalizedMahlerMeasure a P =
      ∫ θ : UnitAddTorus (Fin n), Real.log ‖evalLaurent P (torusParam a θ)‖ := by rfl

theorem standardMahlerMeasure_def {n : ℕ} (P : LaurentPoly n) :
    standardMahlerMeasure P = generalizedMahlerMeasure (fun _ ↦ 1) P := by rfl

theorem generalizedMahlerMeasure2_def (a b : ℝ) (P : LaurentPoly 2) :
    generalizedMahlerMeasure2 a b P = generalizedMahlerMeasure (pairRadii a b) P := by rfl

/-- Minimum exponent shift needed to clear all negative powers in `P`. -/
def minShift {n : ℕ} (P : LaurentPoly n) : Fin n → ℕ :=
  fun i ↦ P.coeff.support.sup fun m ↦ (-m i).toNat

/-- Shifting `P : LaurentPoly n` by a sufficiently large multi-index `s : Fin n → ℕ` yields an
ordinary polynomial `MvPolynomial (Fin n) ℂ`. -/
def shiftToMvPoly {n : ℕ} (s : Fin n → ℕ) (P : LaurentPoly n) : MvPolynomial (Fin n) ℂ :=
  P.coeff.sum fun m c ↦
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (m i + s i).toNat) c

/-- Evaluation of `shiftToMvPoly` on `UnitAddTorus (Fin n)` differs from `evalLaurent` by a
unit-modulus monomial factor. -/
theorem toUnitAddTorus_shiftToMvPoly {n : ℕ} (P : LaurentPoly n) (s : Fin n → ℕ)
    (hs : ∀ m ∈ P.coeff.support, ∀ i, -(s i : ℤ) ≤ m i) (θ : UnitAddTorus (Fin n)) :
    MvPolynomial.toUnitAddTorus (Fin n) (shiftToMvPoly s P) θ =
      (∏ i : Fin n, (fourier 1 (θ i) : ℂ) ^ (s i)) *
        evalLaurent P (torusParam (fun _ ↦ 1) θ) := by
  classical
  rw [shiftToMvPoly, evalLaurent, Finsupp.sum, Finsupp.sum, map_sum, ContinuousMap.coe_sum,
    Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.toUnitAddTorus_monomial]
  change P.coeff m *
      mFourier (fun i ↦ (((Finsupp.equivFunOnFinite.symm fun j ↦ (m j + s j).toNat) i : ℕ) : ℤ))
        θ =
    (∏ i : Fin n, (fourier 1 (θ i) : ℂ) ^ (s i)) *
      (P.coeff m * ∏ i : Fin n, (torusParam (fun _ ↦ 1) θ i) ^ (m i))
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  change ∏ i : Fin n,
      (fourier (((Finsupp.equivFunOnFinite.symm fun j ↦ (m j + s j).toNat) i : ℕ) : ℤ) (θ i) : ℂ) =
    ∏ i : Fin n, ((fourier 1 (θ i) : ℂ) ^ (s i) * (torusParam (fun _ ↦ 1) θ i) ^ (m i))
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hnonneg : 0 ≤ m i + (s i : ℤ) := by linarith [hs m hm i]
  have hf_ne : (fourier 1 (θ i) : ℂ) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_fourier_one]; norm_num)
  have hfourier_zpow : ∀ (k : ℤ) (x : UnitAddCircle),
      (fourier k x : ℂ) = (fourier 1 x : ℂ) ^ k := by
    intro k x
    induction x using QuotientAddGroup.induction_on with
    | H t =>
      rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
  have hsymm : (Finsupp.equivFunOnFinite.symm fun j ↦ (m j + (s j : ℤ)).toNat) i =
      (m i + (s i : ℤ)).toNat := rfl
  rw [hsymm, hfourier_zpow, Int.toNat_of_nonneg hnonneg, add_comm, zpow_add₀ hf_ne, zpow_natCast]
  simp [torusParam_apply]

/-- Shifting a nonzero Laurent polynomial produces a nonzero `MvPolynomial`. -/
theorem shiftToMvPoly_ne_zero {n : ℕ} {P : LaurentPoly n} (hP : P ≠ 0) (s : Fin n → ℕ)
    (hs : ∀ m ∈ P.coeff.support, ∀ i, -(s i : ℤ) ≤ m i) : shiftToMvPoly s P ≠ 0 := by
  classical
  have hcoeff_ne : P.coeff ≠ 0 := by
    intro h0; apply hP; ext m; simp [h0]
  have hne : P.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hcoeff_ne
  obtain ⟨m₀, hm₀⟩ := hne
  intro hzero
  let d₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (m₀ i + s i).toNat
  have hcoeff : MvPolynomial.coeffAddMonoidHom d₀ (shiftToMvPoly s P) = 0 := by
    rw [hzero, map_zero]
  rw [shiftToMvPoly, Finsupp.sum, map_sum] at hcoeff
  change ∑ m ∈ P.coeff.support,
    (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (m i + s i).toNat)
      (P.coeff m)).coeff d₀ = 0 at hcoeff
  simp only [MvPolynomial.coeff_monomial] at hcoeff
  rw [Finset.sum_eq_single m₀] at hcoeff
  · simp only [d₀, ↓reduceIte] at hcoeff
    exact Finsupp.mem_support_iff.mp hm₀ hcoeff
  · intro m hm hne'
    rw [ite_eq_right]
    intro heq
    exfalso
    apply hne'
    ext i
    have hi : (m i + (s i : ℤ)).toNat = (m₀ i + (s i : ℤ)).toNat := by
      have := congr_arg (fun f : Fin n →₀ ℕ ↦ f i) heq
      simpa [d₀, Finsupp.equivFunOnFinite] using this
    have h1 : 0 ≤ m i + (s i : ℤ) := by linarith [hs m hm i]
    have h2 : 0 ≤ m₀ i + (s i : ℤ) := by linarith [hs m₀ hm₀ i]
    have h3 : m i + (s i : ℤ) = m₀ i + (s i : ℤ) := by
      rw [← Int.toNat_of_nonneg h1, ← Int.toNat_of_nonneg h2, hi]
    linarith
  · intro h; exact absurd hm₀ h

/-- `minShift P` clears all negative exponents of `P`. -/
theorem neg_minShift_le {n : ℕ} (P : LaurentPoly n) :
    ∀ m ∈ P.coeff.support, ∀ i, -(minShift P i : ℤ) ≤ m i := by
  intro m hm i
  have hle : (-m i).toNat ≤ minShift P i := Finset.le_sup (f := fun k ↦ (-k i).toNat) hm
  have hle' : ((-m i).toNat : ℤ) ≤ (minShift P i : ℤ) := Int.ofNat_le.mpr hle
  have hself : -m i ≤ ((-m i).toNat : ℤ) := Int.self_le_toNat _
  linarith

/-- Norm equality on the unit torus between `evalLaurent` and `shiftToMvPoly`. -/
theorem norm_toUnitAddTorus_shiftToMvPoly {n : ℕ} (P : LaurentPoly n) (s : Fin n → ℕ)
    (hs : ∀ m ∈ P.coeff.support, ∀ i, -(s i : ℤ) ≤ m i) (θ : UnitAddTorus (Fin n)) :
    ‖MvPolynomial.toUnitAddTorus (Fin n) (shiftToMvPoly s P) θ‖ =
      ‖evalLaurent P (torusParam (fun _ ↦ 1) θ)‖ := by
  rw [toUnitAddTorus_shiftToMvPoly P s hs θ, norm_mul, norm_prod]
  have h1 : ∏ i : Fin n, ‖(fourier 1 (θ i) : ℂ) ^ (s i)‖ = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [norm_pow, norm_fourier_one, one_pow]
  rw [h1, one_mul]

/-- The generalized Mahler measure of `P` on `𝕋_a^n` equals the standard Mahler measure of
`scaleLaurent a P`. -/
theorem generalizedMahlerMeasure_eq_standard_scale {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) :
    generalizedMahlerMeasure a P = standardMahlerMeasure (scaleLaurent a P) := by
  simp only [generalizedMahlerMeasure, standardMahlerMeasure]
  congr 1; ext θ
  have h1 := evalLaurent_scaleLaurent a P (torusParam (fun _ ↦ 1) θ)
  have h2 : (fun i ↦ (a i : ℂ) * torusParam (fun _ ↦ 1) θ i) = torusParam a θ := by
    ext i; simp [torusParam]
  rw [h2] at h1
  rw [h1]

/-- The generalized Mahler measure of `P` equals `MvPolynomial.logMahlerMeasure` of its shifted
scaled polynomial. -/
theorem generalizedMahlerMeasure_eq_mvPoly {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) :
    generalizedMahlerMeasure a P =
      (shiftToMvPoly (minShift (scaleLaurent a P)) (scaleLaurent a P)).logMahlerMeasure := by
  rw [generalizedMahlerMeasure_eq_standard_scale a P, standardMahlerMeasure,
    generalizedMahlerMeasure, MvPolynomial.logMahlerMeasure_def]
  congr 1; ext θ
  rw [norm_toUnitAddTorus_shiftToMvPoly _ _ (neg_minShift_le _)]

/-- Log-integrability of `θ ↦ log ‖evalLaurent P (torusParam a θ)‖` for any nonzero Laurent
polynomial `P` and positive radii `a`. -/
theorem integrable_log_norm_evalLaurent {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    {P : LaurentPoly n} (hP : P ≠ 0) :
    Integrable (fun θ : UnitAddTorus (Fin n) ↦ Real.log ‖evalLaurent P (torusParam a θ)‖)
      volume := by
  let S := scaleLaurent a P
  have hS : S ≠ 0 := (scaleLaurent_ne_zero_iff (fun i ↦ ne_of_gt (ha i)) P).mpr hP
  let Q := shiftToMvPoly (minShift S) S
  have hQ : Q ≠ 0 := shiftToMvPoly_ne_zero hS (minShift S) (neg_minShift_le S)
  have hint := MvPolynomial.integrable_log_norm_toUnitAddTorus hQ
  refine hint.congr (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only [Q, S]
  rw [norm_toUnitAddTorus_shiftToMvPoly _ _ (neg_minShift_le _)]
  have h1 := evalLaurent_scaleLaurent a P (torusParam (fun _ ↦ 1) θ)
  have h2 : (fun i ↦ (a i : ℂ) * torusParam (fun _ ↦ 1) θ i) = torusParam a θ := by
    ext i; simp [torusParam]
  rw [h2] at h1
  rw [h1]

/-- The zero locus of a nonzero Laurent polynomial on `𝕋_a^n` has Haar measure zero. -/
theorem volume_evalLaurent_eq_zero {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    {P : LaurentPoly n} (hP : P ≠ 0) :
    volume {θ : UnitAddTorus (Fin n) | evalLaurent P (torusParam a θ) = 0} = 0 := by
  let S := scaleLaurent a P
  have hS : S ≠ 0 := (scaleLaurent_ne_zero_iff (fun i ↦ ne_of_gt (ha i)) P).mpr hP
  let Q := shiftToMvPoly (minShift S) S
  have hQ : Q ≠ 0 := shiftToMvPoly_ne_zero hS (minShift S) (neg_minShift_le S)
  have hvol := MvPolynomial.volume_setOfPred_toUnitAddTorus_eq_zero hQ
  have hset : {θ : UnitAddTorus (Fin n) | evalLaurent P (torusParam a θ) = 0} =
      {θ : UnitAddTorus (Fin n) | MvPolynomial.toUnitAddTorus (Fin n) Q θ = 0} := by
    ext θ
    simp only [Set.mem_ofPred_eq]
    have hnorm : ‖MvPolynomial.toUnitAddTorus (Fin n) Q θ‖ =
        ‖evalLaurent P (torusParam a θ)‖ := by
      dsimp only [Q, S]
      rw [norm_toUnitAddTorus_shiftToMvPoly _ _ (neg_minShift_le _)]
      have h1 := evalLaurent_scaleLaurent a P (torusParam (fun _ ↦ 1) θ)
      have h2 : (fun i ↦ (a i : ℂ) * torusParam (fun _ ↦ 1) θ i) = torusParam a θ := by
        ext i; simp [torusParam]
      rw [h2] at h1
      rw [h1]
    constructor
    · intro h; rw [← norm_eq_zero, hnorm, h, norm_zero]
    · intro h; rw [← norm_eq_zero, ← hnorm, h, norm_zero]
  rw [hset]
  exact hvol

/-- Additivity of the generalized logarithmic Mahler measure on nonzero products:
$\mathrm{m}_{\mathfrak{a}}(PQ) = \mathrm{m}_{\mathfrak{a}}(P) + \mathrm{m}_{\mathfrak{a}}(Q)$. -/
theorem generalizedMahlerMeasure_mul {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    {P Q : LaurentPoly n} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    generalizedMahlerMeasure a (P * Q) =
      generalizedMahlerMeasure a P + generalizedMahlerMeasure a Q := by
  simp only [generalizedMahlerMeasure]
  rw [← integral_add (integrable_log_norm_evalLaurent ha hP)
    (integrable_log_norm_evalLaurent ha hQ)]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (volume_evalLaurent_eq_zero ha hP),
    compl_mem_ae_iff.mpr (volume_evalLaurent_eq_zero ha hQ)] with θ hθP hθQ
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hθP hθQ
  rw [evalLaurent_mul P Q (torusParam_ne_zero ha θ), norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hθP) (norm_ne_zero_iff.mpr hθQ)]

/-- Generalized Mahler measure of a monomial $c \cdot x^m$:
$\mathrm{m}_{\mathfrak{a}}(c x^m) = \log |c| + \sum_i m_i \log a_i$ for $c \neq 0$. -/
theorem generalizedMahlerMeasure_monomial {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (m : Fin n → ℤ) {c : ℂ} (hc : c ≠ 0) :
    generalizedMahlerMeasure a (laurentMonomial m c) =
      Real.log ‖c‖ + ∑ i : Fin n, (m i : ℝ) * Real.log (a i) := by
  simp only [generalizedMahlerMeasure, laurentMonomial, evalLaurent_single]
  have hconst : ∀ θ : UnitAddTorus (Fin n),
      Real.log ‖c * ∏ i : Fin n, (torusParam a θ i) ^ (m i)‖ =
        Real.log ‖c‖ + ∑ i : Fin n, (m i : ℝ) * Real.log (a i) := by
    intro θ
    rw [norm_mul, norm_prod]
    have hprod : ∏ i : Fin n, ‖(torusParam a θ i) ^ (m i)‖ = ∏ i : Fin n, (a i) ^ (m i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [norm_zpow, norm_torusParam ha θ i]
    rw [hprod, Real.log_mul (norm_ne_zero_iff.mpr hc)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero (m i) (ne_of_gt (ha i))),
      Real.log_prod fun i _ ↦ zpow_ne_zero (m i) (ne_of_gt (ha i))]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Real.log_zpow (a i) (m i)
  simp_rw [hconst]
  simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]

@[simp] theorem generalizedMahlerMeasure_laurentC {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (c : ℂ) : generalizedMahlerMeasure a (laurentC c) = Real.log ‖c‖ := by
  by_cases hc : c = 0
  · simp [hc, generalizedMahlerMeasure, laurentC]
  · simpa [laurentC, laurentMonomial] using generalizedMahlerMeasure_monomial ha 0 hc

/-! ### Torus image $\mathcal{K}_{\mathfrak{a}}$, radius $K_{\mathfrak{a}}$, and $U_{\mathfrak{a}}$
-/

/-- The image $\mathcal{K}_{\mathfrak{a}} = \{P(z) : z \in \mathbb{T}_{\mathfrak{a}}^n\}$ of the
poly-torus under $P$ (denoted $\mathcal{R}_{a, b}$ when $n = 2$). -/
def torusImage {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) : Set ℂ :=
  Set.range fun θ : UnitAddTorus (Fin n) ↦ evalLaurent P (torusParam a θ)

/-- Maximum modulus $K_{\mathfrak{a}} = \sup_{k \in \mathcal{K}_{\mathfrak{a}}} |k|$
(denoted $R_{a, b}$ when $n = 2$). -/
def torusRadius {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖z‖) '' torusImage a P)

/-- The unbounded open connected component $U_{\mathfrak{a}}$ of
$\mathbb{C} \setminus \mathcal{K}_{\mathfrak{a}}$, defined as the connected component containing
any (hence every) point of norm strictly exceeding $K_{\mathfrak{a}}$. -/
def unboundedComponent {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) : Set ℂ :=
  connectedComponentIn (torusImage a P)ᶜ ((torusRadius a P + 1 : ℝ) : ℂ)

theorem torusImage_def {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) :
    torusImage a P = Set.range fun θ : UnitAddTorus (Fin n) ↦ evalLaurent P (torusParam a θ) := by
  rfl

theorem mem_torusImage_iff {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) (k : ℂ) :
    k ∈ torusImage a P ↔ ∃ θ : UnitAddTorus (Fin n), evalLaurent P (torusParam a θ) = k := by
  rfl

theorem torusRadius_def {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) :
    torusRadius a P = sSup ((fun z : ℂ ↦ ‖z‖) '' torusImage a P) := by rfl

theorem unboundedComponent_def {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) :
    unboundedComponent a P =
      connectedComponentIn (torusImage a P)ᶜ ((torusRadius a P + 1 : ℝ) : ℂ) := by rfl

/-- `torusImage a P` is compact when all radii are positive. -/
theorem isCompact_torusImage {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (P : LaurentPoly n) :
    IsCompact (torusImage a P) :=
  isCompact_range (continuous_evalLaurent_torusParam ha P)

/-- `torusImage a P` is closed when all radii are positive. -/
theorem isClosed_torusImage {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (P : LaurentPoly n) :
    IsClosed (torusImage a P) :=
  (isCompact_torusImage ha P).isClosed

/-- `torusImage a P` is nonempty. -/
theorem torusImage_nonempty {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) :
    (torusImage a P).Nonempty :=
  Set.range_nonempty _

/-- Every point of `torusImage a P` has norm at most `torusRadius a P`. -/
theorem norm_le_torusRadius {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (P : LaurentPoly n)
    {k : ℂ} (hk : k ∈ torusImage a P) : ‖k‖ ≤ torusRadius a P := by
  have hcomp : IsCompact ((fun z : ℂ ↦ ‖z‖) '' torusImage a P) :=
    (isCompact_torusImage ha P).image continuous_norm
  exact le_csSup hcomp.bddAbove ⟨k, hk, rfl⟩

/-- `torusRadius a P` is nonnegative. -/
theorem torusRadius_nonneg {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (P : LaurentPoly n) :
    0 ≤ torusRadius a P := by
  obtain ⟨k, hk⟩ := torusImage_nonempty a P
  exact le_trans (norm_nonneg k) (norm_le_torusRadius ha P hk)

/-- Every point with `‖k‖ > torusRadius a P` lies outside `torusImage a P`. -/
theorem not_mem_torusImage_of_torusRadius_lt {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (P : LaurentPoly n) {k : ℂ} (hk : torusRadius a P < ‖k‖) : k ∉ torusImage a P :=
  fun hmem ↦ not_le_of_gt hk (norm_le_torusRadius ha P hmem)

/-- The exterior region `{k : ℂ | torusRadius a P < ‖k‖}` is in `unboundedComponent a P`. -/
theorem exterior_subset_unboundedComponent {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (P : LaurentPoly n) {k : ℂ} (hk : torusRadius a P < ‖k‖) :
    k ∈ unboundedComponent a P := by
  let R := torusRadius a P
  have hR : 0 ≤ R := torusRadius_nonneg ha P
  let S : Set ℂ := {z : ℂ | R < ‖z‖}
  have hS_sub : S ⊆ (torusImage a P)ᶜ := fun z hz ↦ not_mem_torusImage_of_torusRadius_lt ha P hz
  have hbase_mem : ((R + 1 : ℝ) : ℂ) ∈ S := by
    change R < ‖((R + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hS_conn : IsPreconnected S := by
    have hpath : IsPathConnected S := by
      refine ⟨((R + 1 : ℝ) : ℂ), hbase_mem, fun z hz ↦ ?_⟩
      have hz' : R < ‖z‖ := hz
      let θ₀ : ℝ := Complex.arg z
      have harg : z = (‖z‖ : ℂ) * Complex.exp (θ₀ * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I z).symm
      have h1 : JoinedIn S z (‖z‖ : ℂ) := by
        refine ⟨⟨⟨fun t ↦ (‖z‖ : ℂ) * Complex.exp (((1 - (t : ℝ)) * θ₀ : ℝ) * Complex.I),
          by fun_prop⟩, ?_, ?_⟩, ?_⟩
        · simp [← harg]
        · simp
        · intro t
          change R < ‖(‖z‖ : ℂ) * Complex.exp (((1 - (t : ℝ)) * θ₀ : ℝ) * Complex.I)‖
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hz'
      have h2 : JoinedIn S (‖z‖ : ℂ) ((R + 1 : ℝ) : ℂ) := by
        refine ⟨⟨⟨fun t ↦ (((1 - (t : ℝ)) * ‖z‖ + (t : ℝ) * (R + 1) : ℝ) : ℂ), by fun_prop⟩,
          ?_, ?_⟩, ?_⟩
        · simp
        · simp
        · intro t
          have ht0 : 0 ≤ (t : ℝ) := t.2.1
          have ht1 : (t : ℝ) ≤ 1 := t.2.2
          have hpos : R < (1 - (t : ℝ)) * ‖z‖ + (t : ℝ) * (R + 1) := by
            by_cases ht : (t : ℝ) = 0
            · simp [ht, hz']
            · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
              have h1 : (1 - (t : ℝ)) * R ≤ (1 - (t : ℝ)) * ‖z‖ :=
                mul_le_mul_of_nonneg_left hz'.le (by linarith)
              linarith
          change R < ‖(((1 - (t : ℝ)) * ‖z‖ + (t : ℝ) * (R + 1) : ℝ) : ℂ)‖
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          exact hpos
      exact (h1.trans h2).symm
    exact hpath.isConnected.isPreconnected
  exact hS_conn.subset_connectedComponentIn hbase_mem hS_sub hk

/-- `unboundedComponent a P` is open. -/
theorem isOpen_unboundedComponent {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (P : LaurentPoly n) :
    IsOpen (unboundedComponent a P) :=
  (isClosed_torusImage ha P).isOpen_compl.connectedComponentIn

/-- `unboundedComponent a P` is connected. -/
theorem isConnected_unboundedComponent {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (P : LaurentPoly n) : IsConnected (unboundedComponent a P) := by
  have hmem : ((torusRadius a P + 1 : ℝ) : ℂ) ∈ (torusImage a P)ᶜ := by
    refine not_mem_torusImage_of_torusRadius_lt ha P ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [torusRadius_nonneg ha P])]
    linarith
  exact isConnected_connectedComponentIn_iff.mpr hmem

/-- `unboundedComponent a P` is disjoint from `torusImage a P`. -/
theorem unboundedComponent_subset_compl_torusImage {n : ℕ} (a : Fin n → ℝ) (P : LaurentPoly n) :
    unboundedComponent a P ⊆ (torusImage a P)ᶜ :=
  connectedComponentIn_subset _ _

/-! ### Univariate slices, pole orders, leading/constant coefficients, and orders $\varrho, \nu$
-/

/-- Largest power $v_j$ of $x_j^{-1}$ appearing in
$P \in \mathbb{C}[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$. -/
def poleOrderVar {n : ℕ} (j : Fin n) (P : LaurentPoly n) : ℕ :=
  P.coeff.support.sup fun m ↦ (-m j).toNat

/-- Polynomial degree $d_j$ of $x_j^{v_j} P$ with respect to the $j$-th variable. -/
def degVar {n : ℕ} (j : Fin n) (P : LaurentPoly n) : ℕ :=
  P.coeff.support.sup fun m ↦ (m j + poleOrderVar j P).toNat

/-- The $(n - 1)$-variable coefficient of $x_j^e$ in $P$ (for `n = m + 1`). -/
def coeffVar {m : ℕ} (j : Fin (m + 1)) (e : ℤ) (P : LaurentPoly (m + 1)) : LaurentPoly m :=
  P.coeff.sum fun α c ↦ if α j = e then AddMonoidAlgebra.single (α ∘ j.succAbove) c else 0

/-- Leading coefficient $P_F^j$ of $x_j^{v_j} P$ with respect to variable $x_j$. -/
def leadingCoeffVar {m : ℕ} (j : Fin (m + 1)) (P : LaurentPoly (m + 1)) : LaurentPoly m :=
  coeffVar j ((degVar j P : ℤ) - (poleOrderVar j P : ℤ)) P

/-- Constant coefficient $P_f^j$ of $x_j^{v_j} P$ with respect to variable $x_j$. -/
def constCoeffVar {m : ℕ} (j : Fin (m + 1)) (P : LaurentPoly (m + 1)) : LaurentPoly m :=
  coeffVar j (-(poleOrderVar j P : ℤ)) P

/-- Univariate slice polynomial $y \mapsto y^{v_j} P(u_1, \dots, y, \dots, u_n) \in \mathbb{C}[y]$,
where `u : Fin m → ℂ` specifies the remaining `m` coordinates via `j.insertNth`. -/
def slicePoly {m : ℕ} (j : Fin (m + 1)) (u : Fin m → ℂ) (P : LaurentPoly (m + 1)) :
    Polynomial ℂ :=
  P.coeff.sum fun α c ↦
    Polynomial.monomial (α j + poleOrderVar j P).toNat
      (c * ∏ i : Fin m, (u i) ^ (α (j.succAbove i)))

/-- Number of roots (counted with multiplicity) of the univariate slice polynomial
$y \mapsto y^{v_j} P(u_1, \dots, y, \dots, u_n)$ inside the open disk $|y| < a_j$,
corresponding to $\varrho_{\mathfrak{a}}^j(u)$. -/
def rootsInsideCount {m : ℕ} (j : Fin (m + 1)) (a : Fin (m + 1) → ℝ) (u : Fin m → ℂ)
    (P : LaurentPoly (m + 1)) : ℕ :=
  ((slicePoly j u P).roots.filter fun z ↦ ‖z‖ < a j).card

/-- The Laurent order $\nu_{\mathfrak{a}}^j(u) = \varrho_{\mathfrak{a}}^j(u) - v_j \in \mathbb{Z}$,
equal to $Z - P$ (number of zeros inside $|x_j| < a_j$ minus pole order at $x_j = 0$). -/
def laurentOrder {m : ℕ} (j : Fin (m + 1)) (a : Fin (m + 1) → ℝ) (u : Fin m → ℂ)
    (P : LaurentPoly (m + 1)) : ℤ :=
  (rootsInsideCount j a u P : ℤ) - (poleOrderVar j P : ℤ)

/-- Radii tuple with the $j$-th entry omitted: $(a_1, \dots, \widehat{a_j}, \dots, a_{m+1})$. -/
def omitRadius {m : ℕ} (j : Fin (m + 1)) (a : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  a ∘ j.succAbove

/-- Default real slice point `(a_1, ..., \widehat{a_j}, ..., a_{m+1}) : Fin m → ℂ`. -/
def realSlicePoint {m : ℕ} (j : Fin (m + 1)) (a : Fin (m + 1) → ℝ) : Fin m → ℂ :=
  fun i ↦ (a (j.succAbove i) : ℂ)

theorem poleOrderVar_def {n : ℕ} (j : Fin n) (P : LaurentPoly n) :
    poleOrderVar j P = P.coeff.support.sup fun m ↦ (-m j).toNat := by rfl

theorem degVar_def {n : ℕ} (j : Fin n) (P : LaurentPoly n) :
    degVar j P = P.coeff.support.sup fun m ↦ (m j + poleOrderVar j P).toNat := by rfl

theorem coeffVar_def {m : ℕ} (j : Fin (m + 1)) (e : ℤ) (P : LaurentPoly (m + 1)) :
    coeffVar j e P =
      P.coeff.sum fun α c ↦
        if α j = e then AddMonoidAlgebra.single (α ∘ j.succAbove) c else 0 := by rfl

theorem leadingCoeffVar_def {m : ℕ} (j : Fin (m + 1)) (P : LaurentPoly (m + 1)) :
    leadingCoeffVar j P = coeffVar j ((degVar j P : ℤ) - (poleOrderVar j P : ℤ)) P := by rfl

theorem constCoeffVar_def {m : ℕ} (j : Fin (m + 1)) (P : LaurentPoly (m + 1)) :
    constCoeffVar j P = coeffVar j (-(poleOrderVar j P : ℤ)) P := by rfl

theorem slicePoly_def {m : ℕ} (j : Fin (m + 1)) (u : Fin m → ℂ) (P : LaurentPoly (m + 1)) :
    slicePoly j u P =
      P.coeff.sum fun α c ↦
        Polynomial.monomial (α j + poleOrderVar j P).toNat
          (c * ∏ i : Fin m, (u i) ^ (α (j.succAbove i))) := by rfl

theorem rootsInsideCount_def {m : ℕ} (j : Fin (m + 1)) (a : Fin (m + 1) → ℝ) (u : Fin m → ℂ)
    (P : LaurentPoly (m + 1)) :
    rootsInsideCount j a u P = ((slicePoly j u P).roots.filter fun z ↦ ‖z‖ < a j).card := by rfl

theorem omitRadius_def {m : ℕ} (j : Fin (m + 1)) (a : Fin (m + 1) → ℝ) :
    omitRadius j a = a ∘ j.succAbove := by rfl

theorem realSlicePoint_def {m : ℕ} (j : Fin (m + 1)) (a : Fin (m + 1) → ℝ) :
    realSlicePoint j a = fun i ↦ (a (j.succAbove i) : ℂ) := by rfl

@[simp] theorem omitRadius_apply {m : ℕ} (j : Fin (m + 1)) (a : Fin (m + 1) → ℝ) (i : Fin m) :
    omitRadius j a i = a (j.succAbove i) := by rfl

@[simp] theorem realSlicePoint_apply {m : ℕ} (j : Fin (m + 1)) (a : Fin (m + 1) → ℝ) (i : Fin m) :
    realSlicePoint j a i = (a (j.succAbove i) : ℂ) := by rfl

theorem laurentOrder_def {m : ℕ} (j : Fin (m + 1)) (a : Fin (m + 1) → ℝ) (u : Fin m → ℂ)
    (P : LaurentPoly (m + 1)) :
    laurentOrder j a u P = (rootsInsideCount j a u P : ℤ) - (poleOrderVar j P : ℤ) := by rfl

/-- Evaluation of `slicePoly j u P` at any nonzero `y : ℂ` equals
`y ^ (poleOrderVar j P) * evalLaurent P (j.insertNth y u)`. -/
theorem eval_slicePoly {m : ℕ} (j : Fin (m + 1)) (u : Fin m → ℂ) (P : LaurentPoly (m + 1))
    {y : ℂ} (hy : y ≠ 0) :
    (slicePoly j u P).eval y =
      y ^ (poleOrderVar j P) * evalLaurent P (j.insertNth y u) := by
  classical
  rw [slicePoly, evalLaurent, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  have heval : ∀ (S : Finset (Fin (m + 1) → ℤ)) (f : (Fin (m + 1) → ℤ) → Polynomial ℂ),
      (∑ α ∈ S, f α).eval y = ∑ α ∈ S, (f α).eval y := by
    intro S f
    induction S using Finset.induction with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, Polynomial.eval_add, ih, Finset.sum_insert has]
  rw [heval]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Polynomial.eval_monomial]
  have hle : (-α j).toNat ≤ poleOrderVar j P :=
    Finset.le_sup (f := fun k ↦ (-k j).toNat) hα
  have hnonneg : 0 ≤ α j + (poleOrderVar j P : ℤ) := by
    have h1 : ((-α j).toNat : ℤ) ≤ (poleOrderVar j P : ℤ) := Int.ofNat_le.mpr hle
    have h2 : -α j ≤ ((-α j).toNat : ℤ) := Int.self_le_toNat _
    linarith
  have hprod : ∏ i : Fin (m + 1), (j.insertNth y u i) ^ (α i) =
      y ^ (α j) * ∏ i : Fin m, (u i) ^ (α (j.succAbove i)) := by
    rw [Fin.prod_univ_succAbove _ j]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [hprod]
  have hy_pow : y ^ (α j + (poleOrderVar j P : ℤ)).toNat =
      y ^ (poleOrderVar j P) * y ^ (α j) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, add_comm, zpow_add₀ hy, zpow_natCast]
  rw [hy_pow]
  ring

/-- The degree of `slicePoly j u P` is at most `degVar j P`. -/
theorem natDegree_slicePoly_le {m : ℕ} (j : Fin (m + 1)) (u : Fin m → ℂ)
    (P : LaurentPoly (m + 1)) : (slicePoly j u P).natDegree ≤ degVar j P := by
  classical
  rw [slicePoly, Finsupp.sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun α hα ↦ ?_⟩
  refine (Polynomial.natDegree_monomial_le _).trans ?_
  exact Finset.le_sup (f := fun k : Fin (m + 1) → ℤ ↦ (k j + (poleOrderVar j P : ℤ)).toNat) hα

/-- Coefficient of `slicePoly j u P` at degree `k` equals `evalLaurent (coeffVar j (k - v_j) P) u`.
-/
theorem coeff_slicePoly {m : ℕ} (j : Fin (m + 1)) (u : Fin m → ℂ) (P : LaurentPoly (m + 1))
    (k : ℕ) :
    (slicePoly j u P).coeff k =
      evalLaurent (coeffVar j ((k : ℤ) - (poleOrderVar j P : ℤ)) P) u := by
  classical
  rw [slicePoly, coeffVar, Finsupp.sum, Finsupp.sum,
    ← Polynomial.lcoeff_apply (R := ℂ), map_sum]
  have hsum : ∀ (S : Finset (Fin (m + 1) → ℤ)) (f : (Fin (m + 1) → ℤ) → LaurentPoly m),
      evalLaurent (∑ α ∈ S, f α) u = ∑ α ∈ S, evalLaurent (f α) u := by
    intro S f
    induction S using Finset.induction with
    | empty => simp
    | insert a s has ih => rw [Finset.sum_insert has, evalLaurent_add, ih, Finset.sum_insert has]
  rw [hsum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  have hle : (-α j).toNat ≤ poleOrderVar j P :=
    Finset.le_sup (f := fun β ↦ (-β j).toNat) hα
  have hnonneg : 0 ≤ α j + (poleOrderVar j P : ℤ) := by
    have h1 : ((-α j).toNat : ℤ) ≤ (poleOrderVar j P : ℤ) := Int.ofNat_le.mpr hle
    have h2 : -α j ≤ ((-α j).toNat : ℤ) := Int.self_le_toNat _
    linarith
  have hiff : (α j + (poleOrderVar j P : ℤ)).toNat = k ↔
      α j = (k : ℤ) - (poleOrderVar j P : ℤ) := by
    constructor
    · intro h
      have h1 : α j + (poleOrderVar j P : ℤ) = k := by
        rw [← Int.toNat_of_nonneg hnonneg, h]
      linarith
    · intro h
      rw [h]; simp
  by_cases hc : α j = (k : ℤ) - (poleOrderVar j P : ℤ)
  · simp [hc]
  · simp [mt hiff.mp hc, hc]

/-- Constant term of `slicePoly j u P` equals `evalLaurent (constCoeffVar j P) u`. -/
theorem coeff_zero_slicePoly {m : ℕ} (j : Fin (m + 1)) (u : Fin m → ℂ)
    (P : LaurentPoly (m + 1)) :
    (slicePoly j u P).coeff 0 = evalLaurent (constCoeffVar j P) u := by
  simpa [constCoeffVar] using coeff_slicePoly j u P 0

/-- Top (`degVar j P`)-coefficient of `slicePoly j u P` equals
`evalLaurent (leadingCoeffVar j P) u`. -/
theorem coeff_degVar_slicePoly {m : ℕ} (j : Fin (m + 1)) (u : Fin m → ℂ)
    (P : LaurentPoly (m + 1)) :
    (slicePoly j u P).coeff (degVar j P) = evalLaurent (leadingCoeffVar j P) u := by
  simpa [leadingCoeffVar] using coeff_slicePoly j u P (degVar j P)

end Papers.arxiv_2308_04601
