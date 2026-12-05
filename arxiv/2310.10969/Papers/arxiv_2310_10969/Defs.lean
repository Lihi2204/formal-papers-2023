module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Santa Cruz Baur, Vladimir Itskov,
   "On the spectrum of the Hodge Laplacian on sequences", arXiv:2310.10969,
   https://arxiv.org/abs/2310.10969. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.Analysis.InnerProductSpace.HodgeLaplacian

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Abstract Cell Complexes, Graded Cochain Spaces, and the Hodge Laplacian

Core definitions for abstract cell complexes, arbitrary degree-orthogonal real inner products on
cochain spaces `C^*(X) = ⨁_n C^n(X)`, diagonal positive cell weight functions, coboundary
operators, cohomology, the Hodge Laplacian built on `ContinuousLinearMap.hodgeLaplacian`, and the
positive eigenvalue multiset.

## Main declarations

- `Papers.arxiv_2310_10969.AbstractCellComplex`: an abstract cell complex `(X, ≤, dim, κ)` with
  finite `n`-dimensional cell layers.
- `Papers.arxiv_2310_10969.AbstractCellComplex.CellAt`: the subtype of `n`-dimensional cells.
- `Papers.arxiv_2310_10969.GradedInnerProduct` and `Papers.arxiv_2310_10969.CochainSpace`:
  an arbitrary degree-orthogonal real inner product on `C^*(X) = ⨁_n C^n(X)` and the resulting
  finite-dimensional real inner product space `C^n(X)` (Section 2.5).
- `Papers.arxiv_2310_10969.PositiveCellWeight` and `Papers.arxiv_2310_10969.WeightedCochain`:
  a strictly positive real weight function on cells and its diagonal weighted cochain space
  `⟪f, g⟫ = ∑ ξ, w(ξ) f(ξ) g(ξ)` (Sections 4.1 and 5.1).
- `Papers.arxiv_2310_10969.rawCoboundary` and `Papers.arxiv_2310_10969.Cohomology`: the
  inner-product-independent coboundary operator `δ_n` and cohomology
  `H^n(X) = ker δ_n / im δ_{n-1}`.
- `Papers.arxiv_2310_10969.gradedCoboundaryOp`, `Papers.arxiv_2310_10969.gradedUpLaplacian`,
  `Papers.arxiv_2310_10969.gradedDownLaplacian`, and
  `Papers.arxiv_2310_10969.gradedHodgeLaplacian` (plus diagonal-weight specializations
  `coboundaryOp`, `upLaplacian`, `downLaplacian`, `hodgeLaplacian`): the continuous coboundary
  operator and Hodge Laplacians `L_n^up`, `L_n^down`, and `L_n`.
- `Papers.arxiv_2310_10969.gradedBplus`, `Papers.arxiv_2310_10969.gradedBminus` (and `Bplus`,
  `Bminus`), and `Papers.arxiv_2310_10969.posSpectrum`: the Hodge image subspaces and strictly
  positive spectrum.

## Source correspondence

- `main.tex` (`arXiv:2310.10969`):
  - `\label{def:ACC}` (Section 2.1): `AbstractCellComplex`, `AbstractCellComplex.CellAt`.
  - Section 2.4: `rawCoboundary`, `Cohomology`.
  - Section 2.5: `GradedInnerProduct`, `CochainSpace`,
    `gradedCoboundaryOp`, `gradedUpLaplacian`, `gradedDownLaplacian`, `gradedHodgeLaplacian`,
    `gradedBplus`, `gradedBminus`, `posSpectrum`.
  - Sections 4.1 & 5.1: `PositiveCellWeight`,
    `WeightedCochain`, `WeightedCochain.basisVec`, `coboundaryOp_basisVec`,
    `coboundaryOp_adjoint_basisVec`.

## Formalization Notes

None in the definitions contained in this module; see `README.md#formalization-notes`.
-/

open scoped InnerProductSpace

universe u

namespace Papers.arxiv_2310_10969

/-! ### 1. Abstract cell complexes (`def:ACC`) -/

public section

/-- An abstract cell complex `X = (X, ≤, dim, κ)` consists of a poset `Cell`, a monotone integer
dimension function `dim`, finite dimension fibers, and an integer incidence function `κ` supported
on codimension-1 covering pairs whose pairwise product sums to zero. -/
structure AbstractCellComplex where
  /-- The underlying type of cells. -/
  Cell : Type u
  /-- Partial order on cells. -/
  partialOrder : PartialOrder Cell
  /-- Integer dimension function on cells. -/
  dim : Cell → ℤ
  /-- Incidence function `κ : Cell × Cell → ℤ`. -/
  kappa : Cell → Cell → ℤ
  /-- Dimension is monotone with respect to the partial order. -/
  dim_mono : @Monotone Cell ℤ partialOrder.toPreorder _ dim
  /-- Nonzero incidence implies `ξ' ≤ ξ` and `dim ξ = dim ξ' + 1`. -/
  kappa_ne_zero : ∀ ξ ξ', kappa ξ ξ' ≠ 0 → @LE.le Cell partialOrder.toLE ξ' ξ ∧
    dim ξ = dim ξ' + 1
  /-- Each `n`-dimensional cell layer `dim⁻¹(n)` is finite. -/
  cellsFinite : ∀ n : ℤ, Finite {ξ : Cell // dim ξ = n}
  /-- Boundary-squared-zero incidence condition `∑ ξ', κ(ξ, ξ') κ(ξ', ξ'') = 0`. -/
  kappa_sq_zero : ∀ ξ ξ'',
    let _ : Finite {x : Cell // dim x = dim ξ - 1} := cellsFinite (dim ξ - 1)
    let _ : Fintype {x : Cell // dim x = dim ξ - 1} := Fintype.ofFinite _
    ∑ ξ' : {x : Cell // dim x = dim ξ - 1}, kappa ξ ξ'.1 * kappa ξ'.1 ξ'' = 0

attribute [instance] AbstractCellComplex.partialOrder

namespace AbstractCellComplex

/-- The type of `n`-dimensional cells `X_n = dim⁻¹(n)` of an abstract cell complex `X`. -/
@[ext]
structure CellAt (X : AbstractCellComplex.{u}) (n : ℤ) : Type u where
  /-- The underlying cell in `X`. -/
  val : X.Cell
  /-- Proof that the cell has dimension `n`. -/
  dim_eq : X.dim val = n

/-- Equivalence between `X.CellAt n` and the subtype `{ξ : X.Cell // X.dim ξ = n}`. -/
def cellAtEquivSubtype (X : AbstractCellComplex.{u}) (n : ℤ) :
    X.CellAt n ≃ {ξ : X.Cell // X.dim ξ = n} where
  toFun ξ := ⟨ξ.val, ξ.dim_eq⟩
  invFun ξ := ⟨ξ.1, ξ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem cellAtEquivSubtype_apply (X : AbstractCellComplex.{u}) (n : ℤ) (ξ : X.CellAt n) :
    (X.cellAtEquivSubtype n ξ).1 = ξ.val := by
  rfl

@[simp]
theorem cellAtEquivSubtype_symm_apply (X : AbstractCellComplex.{u}) (n : ℤ)
    (ξ : {x : X.Cell // X.dim x = n}) :
    ((X.cellAtEquivSubtype n).symm ξ).val = ξ.1 := by
  rfl

/-- Each dimension layer `X.CellAt n` is finite. -/
instance instFiniteCellAt (X : AbstractCellComplex.{u}) (n : ℤ) : Finite (X.CellAt n) := by
  have : Finite {ξ : X.Cell // X.dim ξ = n} := X.cellsFinite n
  exact Finite.of_equiv {ξ : X.Cell // X.dim ξ = n} (X.cellAtEquivSubtype n).symm

/-- Canonical `Fintype` structure on `X.CellAt n` derived from `cellsFinite`. -/
noncomputable instance instFintypeCellAt (X : AbstractCellComplex.{u}) (n : ℤ) :
    Fintype (X.CellAt n) :=
  Fintype.ofFinite (X.CellAt n)

/-- Incidence cancellation summed over `X.CellAt m` for arbitrary `n m k : ℤ`. -/
theorem sum_kappa_mul_kappa (X : AbstractCellComplex.{u}) {n m k : ℤ}
    (ξ : X.CellAt k) (ξ'' : X.CellAt n) :
    ∑ ξ' : X.CellAt m, X.kappa ξ.val ξ'.val * X.kappa ξ'.val ξ''.val = 0 := by
  by_cases hm : m = k - 1
  · subst hm
    have hdim : X.dim ξ.val - 1 = k - 1 := by rw [ξ.dim_eq]
    have h0 := X.kappa_sq_zero ξ.val ξ''.val
    have : Finite {x : X.Cell // X.dim x = X.dim ξ.val - 1} := X.cellsFinite (X.dim ξ.val - 1)
    let _ : Fintype {x : X.Cell // X.dim x = X.dim ξ.val - 1} := Fintype.ofFinite _
    let e : X.CellAt (k - 1) ≃ {x : X.Cell // X.dim x = X.dim ξ.val - 1} :=
      { toFun := fun c ↦ ⟨c.val, c.dim_eq.trans hdim.symm⟩
        invFun := fun c ↦ ⟨c.1, c.2.trans hdim⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv e (fun c : X.CellAt (k - 1) ↦
        X.kappa ξ.val c.val * X.kappa c.val ξ''.val)
      (fun c : {x : X.Cell // X.dim x = X.dim ξ.val - 1} ↦
        X.kappa ξ.val c.1 * X.kappa c.1 ξ''.val) (fun _ ↦ rfl)]
    exact h0
  · apply Finset.sum_eq_zero
    intro ξ' _
    by_cases h1 : X.kappa ξ.val ξ'.val = 0
    · simp [h1]
    · exfalso
      have hdim := (X.kappa_ne_zero ξ.val ξ'.val h1).2
      rw [ξ.dim_eq, ξ'.dim_eq] at hdim
      omega

end AbstractCellComplex

/-! ### 2. Weight-independent coboundary and cohomology (Section 2.4) -/

/-- The weight-independent coboundary operator `δ_{n,m} : (X_n → ℝ) →ₗ[ℝ] (X_m → ℝ)` defined by
`(δ f)(ξ) = ∑ ξ' ∈ X_n, κ(ξ, ξ') f(ξ')`. -/
noncomputable def rawCoboundary (X : AbstractCellComplex.{u}) (n m : ℤ) :
    (X.CellAt n → ℝ) →ₗ[ℝ] (X.CellAt m → ℝ) where
  toFun f ξ := ∑ ξ' : X.CellAt n, (X.kappa ξ.val ξ'.val : ℝ) * f ξ'
  map_add' f g := by
    ext ξ
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext ξ
    simp [Finset.mul_sum, mul_left_comm]

theorem rawCoboundary_def (X : AbstractCellComplex.{u}) (n m : ℤ) (f : X.CellAt n → ℝ) :
    rawCoboundary X n m f = fun ξ ↦ ∑ ξ' : X.CellAt n, (X.kappa ξ.val ξ'.val : ℝ) * f ξ' := by
  rfl

@[simp]
theorem rawCoboundary_apply (X : AbstractCellComplex.{u}) (n m : ℤ)
    (f : X.CellAt n → ℝ) (ξ : X.CellAt m) :
    rawCoboundary X n m f ξ = ∑ ξ' : X.CellAt n, (X.kappa ξ.val ξ'.val : ℝ) * f ξ' := by
  rfl

/-- `δ_{m,k} ∘ δ_{n,m} = 0` for all integer degrees `n, m, k`. -/
theorem rawCoboundary_comp_eq_zero (X : AbstractCellComplex.{u}) (n m k : ℤ) :
    (rawCoboundary X m k).comp (rawCoboundary X n m) = 0 := by
  ext f ξ
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, rawCoboundary_apply, Pi.zero_apply]
  calc
    ∑ ξ' : X.CellAt m, (X.kappa ξ.val ξ'.val : ℝ) *
        ∑ ξ'' : X.CellAt n, (X.kappa ξ'.val ξ''.val : ℝ) * f ξ''
      = ∑ ξ' : X.CellAt m, ∑ ξ'' : X.CellAt n,
          ((X.kappa ξ.val ξ'.val * X.kappa ξ'.val ξ''.val : ℤ) : ℝ) * f ξ'' := by
        refine Finset.sum_congr rfl fun ξ' _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ'' _ ↦ ?_
        push_cast
        ring
    _ = ∑ ξ'' : X.CellAt n,
          ((∑ ξ' : X.CellAt m, X.kappa ξ.val ξ'.val * X.kappa ξ'.val ξ''.val : ℤ) : ℝ) *
            f ξ'' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ξ'' _ ↦ ?_
        rw [← Finset.sum_mul]
        push_cast
        rfl
    _ = 0 := by
        refine Finset.sum_eq_zero fun ξ'' _ ↦ ?_
        rw [X.sum_kappa_mul_kappa (m := m) ξ ξ'', Int.cast_zero, zero_mul]

/-- The image of `δ_{n-1,n}` lies inside the kernel of `δ_{n,n+1}`. -/
theorem range_rawCoboundary_le_ker (X : AbstractCellComplex.{u}) (n : ℤ) :
    LinearMap.range (rawCoboundary X (n - 1) n) ≤ LinearMap.ker (rawCoboundary X n (n + 1)) := by
  intro f hf
  rcases hf with ⟨g, rfl⟩
  rw [LinearMap.mem_ker]
  have h := LinearMap.congr_fun (rawCoboundary_comp_eq_zero X (n - 1) n (n + 1)) g
  simpa using h

/-- The real `n`-th cohomology `H^n(X) = ker δ_n / im δ_{n-1}` of an abstract cell complex `X`. -/
noncomputable abbrev Cohomology (X : AbstractCellComplex.{u}) (n : ℤ) : Type u :=
  LinearMap.ker (rawCoboundary X n (n + 1)) ⧸
    (LinearMap.range (rawCoboundary X (n - 1) n)).comap
      (LinearMap.ker (rawCoboundary X n (n + 1))).subtype

/-! ### 3. Arbitrary degree-orthogonal inner products and cochain spaces (Section 2.5) -/

/-- An arbitrary degree-orthogonal real inner product on `C^*(X) = ⨁_n C^n(X)`, specified by a
real inner product core on each `n`-cochain space `X.CellAt n → ℝ` (Section 2.5). -/
structure GradedInnerProduct (X : AbstractCellComplex.{u}) where
  /-- The real inner product core on `X.CellAt n → ℝ` in degree `n`. -/
  core : ∀ n : ℤ, InnerProductSpace.Core ℝ (X.CellAt n → ℝ)

/-- The space `C^n(X)` of real `n`-cochains on `X` equipped with the degree-`n` inner product of a
degree-orthogonal inner product `ip` on `C^*(X)` (Section 2.5). -/
structure CochainSpace (X : AbstractCellComplex.{u}) (ip : GradedInnerProduct X) (n : ℤ) :
    Type u where
  /-- The underlying real-valued function on `n`-dimensional cells. -/
  toFun : X.CellAt n → ℝ

end

namespace CochainSpace

@[expose] public section ExposedInstances

variable {X : AbstractCellComplex.{u}} {ip : GradedInnerProduct X} {n : ℤ}

/-- Function coercion on `CochainSpace`. -/
instance instFunLike : FunLike (CochainSpace X ip n) (X.CellAt n) ℝ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- Extensionality for cochains in terms of function application. -/
@[ext]
theorem ext {f g : CochainSpace X ip n} (h : ∀ ξ, f ξ = g ξ) : f = g :=
  DFunLike.ext f g h

/-- Zero cochain. -/
instance instZero : Zero (CochainSpace X ip n) := ⟨⟨0⟩⟩
/-- Addition of cochains. -/
instance instAdd : Add (CochainSpace X ip n) := ⟨fun f g ↦ ⟨f.toFun + g.toFun⟩⟩
/-- Negation of cochains. -/
instance instNeg : Neg (CochainSpace X ip n) := ⟨fun f ↦ ⟨-f.toFun⟩⟩
/-- Subtraction of cochains. -/
instance instSub : Sub (CochainSpace X ip n) := ⟨fun f g ↦ ⟨f.toFun - g.toFun⟩⟩
/-- Real scalar multiplication on cochains. -/
instance instSMul : SMul ℝ (CochainSpace X ip n) := ⟨fun c f ↦ ⟨c • f.toFun⟩⟩

/-- Additive commutative group structure on `CochainSpace X ip n`. -/
instance instAddCommGroup : AddCommGroup (CochainSpace X ip n) where
  add_assoc a b c := by ext ξ; exact add_assoc (a.toFun ξ) (b.toFun ξ) (c.toFun ξ)
  zero_add a := by ext ξ; exact zero_add (a.toFun ξ)
  add_zero a := by ext ξ; exact add_zero (a.toFun ξ)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext ξ; exact neg_add_cancel (a.toFun ξ)
  add_comm a b := by ext ξ; exact add_comm (a.toFun ξ) (b.toFun ξ)
  sub_eq_add_neg a b := by ext ξ; exact sub_eq_add_neg (a.toFun ξ) (b.toFun ξ)

/-- Real vector space structure on `CochainSpace X ip n`. -/
instance instModule : Module ℝ (CochainSpace X ip n) where
  one_smul a := by ext ξ; exact one_mul (a.toFun ξ)
  mul_smul c d a := by ext ξ; exact mul_assoc c d (a.toFun ξ)
  smul_zero c := by ext ξ; exact mul_zero c
  smul_add c a b := by ext ξ; exact mul_add c (a.toFun ξ) (b.toFun ξ)
  add_smul c d a := by ext ξ; exact add_mul c d (a.toFun ξ)
  zero_smul a := by ext ξ; exact zero_mul (a.toFun ξ)

/-- The inner product core on `CochainSpace X ip n` induced by `ip.core n`. -/
@[instance_reducible]
noncomputable def innerCore : InnerProductSpace.Core ℝ (CochainSpace X ip n) where
  inner f g := (ip.core n).inner f.toFun g.toFun
  conj_inner_symm f g := (ip.core n).conj_inner_symm f.toFun g.toFun
  re_inner_nonneg f := (ip.core n).re_inner_nonneg f.toFun
  definite f hf := by
    have h0 : f.toFun = 0 := (ip.core n).definite f.toFun hf
    ext ξ
    exact congrFun h0 ξ
  add_left f g h := (ip.core n).add_left f.toFun g.toFun h.toFun
  smul_left f g c := (ip.core n).smul_left f.toFun g.toFun c

/-- Normed additive commutative group structure induced by `ip.core n`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (CochainSpace X ip n) :=
  (innerCore (X := X) (ip := ip) (n := n)).toNormedAddCommGroup

/-- Real inner product space structure on `CochainSpace X ip n`. -/
noncomputable instance instInnerProductSpace :
    InnerProductSpace ℝ (CochainSpace X ip n) :=
  InnerProductSpace.ofCore (innerCore (X := X) (ip := ip) (n := n)).toCore

end ExposedInstances

public section API

variable {X : AbstractCellComplex.{u}} {ip : GradedInnerProduct X} {n : ℤ}

@[simp]
theorem mk_apply (f : X.CellAt n → ℝ) (ξ : X.CellAt n) :
    (CochainSpace.mk f : CochainSpace X ip n) ξ = f ξ := by
  rfl

@[simp]
theorem toFun_eq_coe (f : CochainSpace X ip n) : f.toFun = ⇑f := by
  rfl

@[simp] theorem zero_apply (ξ : X.CellAt n) : (0 : CochainSpace X ip n) ξ = 0 := by rfl
@[simp] theorem add_apply (f g : CochainSpace X ip n) (ξ : X.CellAt n) :
    (f + g) ξ = f ξ + g ξ := by rfl
@[simp] theorem neg_apply (f : CochainSpace X ip n) (ξ : X.CellAt n) :
    (-f) ξ = -f ξ := by rfl
@[simp] theorem sub_apply (f g : CochainSpace X ip n) (ξ : X.CellAt n) :
    (f - g) ξ = f ξ - g ξ := by rfl
@[simp] theorem smul_apply (c : ℝ) (f : CochainSpace X ip n) (ξ : X.CellAt n) :
    (c • f) ξ = c * f ξ := by rfl

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → CochainSpace X ip n) (ξ : X.CellAt n) :
    (∑ i ∈ s, f i) ξ = ∑ i ∈ s, f i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The linear equivalence forgetting the inner product on `CochainSpace X ip n`. -/
def toFunLinearEquiv (X : AbstractCellComplex.{u}) (ip : GradedInnerProduct X) (n : ℤ) :
    CochainSpace X ip n ≃ₗ[ℝ] (X.CellAt n → ℝ) where
  toFun f := f.toFun
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toFunLinearEquiv_apply (f : CochainSpace X ip n) (ξ : X.CellAt n) :
    toFunLinearEquiv X ip n f ξ = f ξ := by
  rfl

@[simp]
theorem toFunLinearEquiv_symm_apply (f : X.CellAt n → ℝ) (ξ : X.CellAt n) :
    (toFunLinearEquiv X ip n).symm f ξ = f ξ := by
  rfl

/-- Evaluation of the inner product on `CochainSpace X ip n`. -/
theorem inner_eq (f g : CochainSpace X ip n) :
    ⟪f, g⟫_ℝ = (ip.core n).inner f.toFun g.toFun := by
  rfl

/-- `CochainSpace X ip n` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensional : FiniteDimensional ℝ (CochainSpace X ip n) :=
  FiniteDimensional.of_injective (toFunLinearEquiv X ip n).toLinearMap
    (toFunLinearEquiv X ip n).injective

/-- `CochainSpace X ip n` is complete (as a finite-dimensional real normed space). -/
instance instCompleteSpace : CompleteSpace (CochainSpace X ip n) :=
  FiniteDimensional.completeSpace ℝ (CochainSpace X ip n)

/-- Coordinate-wise identity linear equivalence between cochain spaces with different inner
products on the same complex and degree. -/
def changeInnerProductEquiv (X : AbstractCellComplex.{u}) (ip ip' : GradedInnerProduct X)
    (n : ℤ) : CochainSpace X ip n ≃ₗ[ℝ] CochainSpace X ip' n :=
  (toFunLinearEquiv X ip n).trans (toFunLinearEquiv X ip' n).symm

@[simp]
theorem changeInnerProductEquiv_apply (ip ip' : GradedInnerProduct X) (f : CochainSpace X ip n)
    (ξ : X.CellAt n) :
    changeInnerProductEquiv X ip ip' n f ξ = f ξ := by
  rfl

end API

end CochainSpace

/-! ### 4. Graded coboundary operator and Hodge Laplacians (`def::Laplacian`) -/

public section GradedLaplacian

variable (X : AbstractCellComplex.{u}) (ip : GradedInnerProduct X)

/-- The continuous coboundary operator `δ_{n,m} : C^n(X) →L[ℝ] C^m(X)` with respect to an arbitrary
degree-orthogonal inner product `ip` (Section 2.5). -/
noncomputable def gradedCoboundaryOp (n m : ℤ) :
    CochainSpace X ip n →L[ℝ] CochainSpace X ip m :=
  LinearMap.toContinuousLinearMap
    (((CochainSpace.toFunLinearEquiv X ip m).symm.toLinearMap.comp
      (rawCoboundary X n m)).comp
      (CochainSpace.toFunLinearEquiv X ip n).toLinearMap)

theorem gradedCoboundaryOp_def (n m : ℤ) :
    gradedCoboundaryOp X ip n m =
      LinearMap.toContinuousLinearMap
        (((CochainSpace.toFunLinearEquiv X ip m).symm.toLinearMap.comp
          (rawCoboundary X n m)).comp
          (CochainSpace.toFunLinearEquiv X ip n).toLinearMap) := by
  rfl

@[simp]
theorem gradedCoboundaryOp_apply (n m : ℤ) (f : CochainSpace X ip n) (ξ : X.CellAt m) :
    gradedCoboundaryOp X ip n m f ξ = ∑ ξ' : X.CellAt n, (X.kappa ξ.val ξ'.val : ℝ) * f ξ' := by
  rfl

/-- `gradedCoboundaryOp` intertwines `CochainSpace.toFunLinearEquiv` with `rawCoboundary`. -/
theorem toFunLinearEquiv_gradedCoboundaryOp (n m : ℤ) (f : CochainSpace X ip n) :
    CochainSpace.toFunLinearEquiv X ip m (gradedCoboundaryOp X ip n m f) =
      rawCoboundary X n m (CochainSpace.toFunLinearEquiv X ip n f) := by
  rfl

/-- `δ_{m,k} ∘ δ_{n,m} = 0` for all integer degrees `n, m, k`. -/
theorem gradedCoboundaryOp_comp_eq_zero (n m k : ℤ) :
    (gradedCoboundaryOp X ip m k).comp (gradedCoboundaryOp X ip n m) = 0 := by
  ext f ξ
  have h := LinearMap.congr_fun (rawCoboundary_comp_eq_zero X n m k)
    (CochainSpace.toFunLinearEquiv X ip n f)
  have hξ := congrFun h ξ
  simpa [ContinuousLinearMap.comp_apply, gradedCoboundaryOp_apply, rawCoboundary_apply,
    CochainSpace.toFunLinearEquiv_apply] using hξ

/-- The up-Laplacian `L_n^up = δ_n^* δ_n : C^n(X) →L[ℝ] C^n(X)` for an arbitrary degree-orthogonal
inner product `ip` (`def::Laplacian`). -/
noncomputable def gradedUpLaplacian (n : ℤ) :
    CochainSpace X ip n →L[ℝ] CochainSpace X ip n :=
  ContinuousLinearMap.adjoint (gradedCoboundaryOp X ip n (n + 1)) ∘L
    gradedCoboundaryOp X ip n (n + 1)

theorem gradedUpLaplacian_def (n : ℤ) :
    gradedUpLaplacian X ip n =
      ContinuousLinearMap.adjoint (gradedCoboundaryOp X ip n (n + 1)) ∘L
        gradedCoboundaryOp X ip n (n + 1) := by
  rfl

/-- The down-Laplacian `L_n^down = δ_{n-1} δ_{n-1}^* : C^n(X) →L[ℝ] C^n(X)` for an arbitrary
degree-orthogonal inner product `ip` (`def::Laplacian`). -/
noncomputable def gradedDownLaplacian (n : ℤ) :
    CochainSpace X ip n →L[ℝ] CochainSpace X ip n :=
  gradedCoboundaryOp X ip (n - 1) n ∘L
    ContinuousLinearMap.adjoint (gradedCoboundaryOp X ip (n - 1) n)

theorem gradedDownLaplacian_def (n : ℤ) :
    gradedDownLaplacian X ip n =
      gradedCoboundaryOp X ip (n - 1) n ∘L
        ContinuousLinearMap.adjoint (gradedCoboundaryOp X ip (n - 1) n) := by
  rfl

/-- The `n`-dimensional Hodge Laplacian `L_n = L_n^up + L_n^down` built directly on
`ContinuousLinearMap.hodgeLaplacian` for an arbitrary degree-orthogonal inner product `ip`
(`def::Laplacian`). -/
noncomputable def gradedHodgeLaplacian (n : ℤ) :
    CochainSpace X ip n →L[ℝ] CochainSpace X ip n :=
  (gradedCoboundaryOp X ip (n - 1) n).hodgeLaplacian (gradedCoboundaryOp X ip n (n + 1))

theorem gradedHodgeLaplacian_def (n : ℤ) :
    gradedHodgeLaplacian X ip n =
      (gradedCoboundaryOp X ip (n - 1) n).hodgeLaplacian (gradedCoboundaryOp X ip n (n + 1)) := by
  rfl

/-- `L_n = L_n^up + L_n^down`. -/
theorem gradedHodgeLaplacian_eq_up_add_down (n : ℤ) :
    gradedHodgeLaplacian X ip n = gradedUpLaplacian X ip n + gradedDownLaplacian X ip n := by
  rw [gradedHodgeLaplacian_def, ContinuousLinearMap.hodgeLaplacian_def, gradedUpLaplacian_def,
    gradedDownLaplacian_def, add_comm]

@[simp]
theorem gradedHodgeLaplacian_apply (n : ℤ) (f : CochainSpace X ip n) :
    gradedHodgeLaplacian X ip n f =
      gradedUpLaplacian X ip n f + gradedDownLaplacian X ip n f := by
  rw [gradedHodgeLaplacian_eq_up_add_down]
  rfl

/-- Cast-free identification `L_{n+1}^down = δ_{n,n+1} ∘ δ_{n,n+1}^*`. -/
theorem gradedDownLaplacian_add_one (n : ℤ) :
    gradedDownLaplacian X ip (n + 1) =
      gradedCoboundaryOp X ip n (n + 1) ∘L
        ContinuousLinearMap.adjoint (gradedCoboundaryOp X ip n (n + 1)) := by
  have haux : ∀ {a b : ℤ}, a = b →
      gradedCoboundaryOp X ip a (n + 1) ∘L
        ContinuousLinearMap.adjoint (gradedCoboundaryOp X ip a (n + 1)) =
      gradedCoboundaryOp X ip b (n + 1) ∘L
        ContinuousLinearMap.adjoint (gradedCoboundaryOp X ip b (n + 1)) := by
    rintro a b rfl
    rfl
  exact haux (add_sub_cancel_right n 1)

/-- Cast-free identification `L_{n-1}^up = δ_{n-1,n}^* ∘ δ_{n-1,n}`. -/
theorem gradedUpLaplacian_sub_one (n : ℤ) :
    gradedUpLaplacian X ip (n - 1) =
      ContinuousLinearMap.adjoint (gradedCoboundaryOp X ip (n - 1) n) ∘L
        gradedCoboundaryOp X ip (n - 1) n := by
  have haux : ∀ {a b : ℤ}, a = b →
      ContinuousLinearMap.adjoint (gradedCoboundaryOp X ip (n - 1) a) ∘L
        gradedCoboundaryOp X ip (n - 1) a =
      ContinuousLinearMap.adjoint (gradedCoboundaryOp X ip (n - 1) b) ∘L
        gradedCoboundaryOp X ip (n - 1) b := by
    rintro a b rfl
    rfl
  exact haux (sub_add_cancel n 1)

/-- The coexact subspace `B^n_+ = im δ_n^*` of `C^n(X)` for an arbitrary inner product `ip`. -/
noncomputable def gradedBplus (n : ℤ) : Submodule ℝ (CochainSpace X ip n) :=
  LinearMap.range (ContinuousLinearMap.adjoint (gradedCoboundaryOp X ip n (n + 1))).toLinearMap

theorem gradedBplus_def (n : ℤ) :
    gradedBplus X ip n =
      LinearMap.range
        (ContinuousLinearMap.adjoint (gradedCoboundaryOp X ip n (n + 1))).toLinearMap := by
  rfl

/-- The exact subspace `B^n_- = im δ_{n-1}` of `C^n(X)` for an arbitrary inner product `ip`. -/
noncomputable def gradedBminus (n : ℤ) : Submodule ℝ (CochainSpace X ip n) :=
  LinearMap.range (gradedCoboundaryOp X ip (n - 1) n).toLinearMap

theorem gradedBminus_def (n : ℤ) :
    gradedBminus X ip n = LinearMap.range (gradedCoboundaryOp X ip (n - 1) n).toLinearMap := by
  rfl

end GradedLaplacian

/-! ### 5. Positive cell weights and diagonal weighted cochain spaces -/

public section

/-- A strictly positive real weight function `w : X → ℝ_{>0}` on an abstract cell complex `X`. -/
@[ext]
structure PositiveCellWeight (X : AbstractCellComplex.{u}) where
  /-- Real weight value on each cell. -/
  weight : X.Cell → ℝ
  /-- Every cell has strictly positive weight. -/
  pos : ∀ ξ : X.Cell, 0 < weight ξ

namespace PositiveCellWeight

/-- Rescaling a positive cell weight by a strictly positive constant `α > 0`. -/
def scale {X : AbstractCellComplex.{u}} (w : PositiveCellWeight X) (α : ℝ) (hα : 0 < α) :
    PositiveCellWeight X where
  weight ξ := α * w.weight ξ
  pos ξ := mul_pos hα (w.pos ξ)

@[simp]
theorem scale_weight {X : AbstractCellComplex.{u}} (w : PositiveCellWeight X)
    (α : ℝ) (hα : 0 < α) (ξ : X.Cell) :
    (w.scale α hα).weight ξ = α * w.weight ξ := by
  rfl

/-- The diagonal degree-orthogonal inner product on `C^*(X)` induced by a strictly positive cell
weight function `w`: `⟪f, g⟫_ℝ = ∑ ξ : X.CellAt n, w(ξ) f(ξ) g(ξ)`. -/
noncomputable def toGradedInnerProduct {X : AbstractCellComplex.{u}}
    (w : PositiveCellWeight X) : GradedInnerProduct X where
  core n :=
    { inner := fun f g ↦ ∑ ξ : X.CellAt n, w.weight ξ.val * f ξ * g ξ
      conj_inner_symm := fun f g ↦ by
        simp only [RCLike.conj_to_real]
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        ring
      re_inner_nonneg := fun f ↦ by
        simp only [RCLike.re_to_real]
        refine Finset.sum_nonneg fun ξ _ ↦ ?_
        have hw : 0 ≤ w.weight ξ.val := le_of_lt (w.pos ξ.val)
        have hsq : 0 ≤ f ξ * f ξ := mul_self_nonneg (f ξ)
        simpa [mul_assoc] using mul_nonneg hw hsq
      definite := fun f hf ↦ by
        ext ξ
        have hnonneg : ∀ c ∈ (Finset.univ : Finset (X.CellAt n)),
            0 ≤ w.weight c.val * f c * f c := fun c _ ↦ by
          have hw : 0 ≤ w.weight c.val := le_of_lt (w.pos c.val)
          have hsq : 0 ≤ f c * f c := mul_self_nonneg (f c)
          simpa [mul_assoc] using mul_nonneg hw hsq
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hf ξ (Finset.mem_univ ξ)
        have hwne : w.weight ξ.val ≠ 0 := ne_of_gt (w.pos ξ.val)
        rw [mul_assoc, mul_eq_zero] at hzero
        rcases hzero with h1 | h2
        · exact absurd h1 hwne
        · exact mul_self_eq_zero.mp h2
      add_left := fun f g h ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        change w.weight ξ.val * (f ξ + g ξ) * h ξ = _
        ring
      smul_left := fun f g c ↦ by
        simp only [RCLike.conj_to_real, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        change w.weight ξ.val * (c * f ξ) * g ξ = _
        ring }

theorem toGradedInnerProduct_inner {X : AbstractCellComplex.{u}} (w : PositiveCellWeight X)
    (n : ℤ) (f g : X.CellAt n → ℝ) :
    (w.toGradedInnerProduct.core n).inner f g =
      ∑ ξ : X.CellAt n, w.weight ξ.val * f ξ * g ξ := by
  rfl

end PositiveCellWeight

/-- The space `C^n(X)` of real `n`-cochains on `X` equipped with the diagonal weighted inner
product `⟪f, g⟫_ℝ = ∑ ξ : X.CellAt n, w.weight ξ.val * f ξ * g ξ`. -/
abbrev WeightedCochain (X : AbstractCellComplex.{u}) (w : PositiveCellWeight X) (n : ℤ) :
    Type u :=
  CochainSpace X w.toGradedInnerProduct n

end

namespace WeightedCochain

public section API

variable {X : AbstractCellComplex.{u}} {w : PositiveCellWeight X} {n : ℤ}

/-- Extensionality for weighted cochains in terms of function application. -/
theorem ext {f g : WeightedCochain X w n} (h : ∀ ξ, f ξ = g ξ) : f = g :=
  CochainSpace.ext h

theorem mk_apply (f : X.CellAt n → ℝ) (ξ : X.CellAt n) :
    (CochainSpace.mk f : WeightedCochain X w n) ξ = f ξ := by
  rfl

theorem toFun_eq_coe (f : WeightedCochain X w n) : f.toFun = ⇑f := by
  rfl

theorem zero_apply (ξ : X.CellAt n) : (0 : WeightedCochain X w n) ξ = 0 := by rfl
theorem add_apply (f g : WeightedCochain X w n) (ξ : X.CellAt n) :
    (f + g) ξ = f ξ + g ξ := by rfl
theorem neg_apply (f : WeightedCochain X w n) (ξ : X.CellAt n) :
    (-f) ξ = -f ξ := by rfl
theorem sub_apply (f g : WeightedCochain X w n) (ξ : X.CellAt n) :
    (f - g) ξ = f ξ - g ξ := by rfl
theorem smul_apply (c : ℝ) (f : WeightedCochain X w n) (ξ : X.CellAt n) :
    (c • f) ξ = c * f ξ := by rfl

theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → WeightedCochain X w n) (ξ : X.CellAt n) :
    (∑ i ∈ s, f i) ξ = ∑ i ∈ s, f i ξ :=
  CochainSpace.sum_apply s f ξ

/-- The linear equivalence forgetting the inner product on `WeightedCochain X w n`. -/
noncomputable abbrev toFunLinearEquiv (X : AbstractCellComplex.{u}) (w : PositiveCellWeight X)
    (n : ℤ) : WeightedCochain X w n ≃ₗ[ℝ] (X.CellAt n → ℝ) :=
  CochainSpace.toFunLinearEquiv X w.toGradedInnerProduct n

theorem toFunLinearEquiv_apply (f : WeightedCochain X w n) (ξ : X.CellAt n) :
    toFunLinearEquiv X w n f ξ = f ξ := by
  rfl

theorem toFunLinearEquiv_symm_apply (f : X.CellAt n → ℝ) (ξ : X.CellAt n) :
    (toFunLinearEquiv X w n).symm f ξ = f ξ := by
  rfl

/-- Formula for the weighted inner product on `WeightedCochain X w n`. -/
theorem inner_eq_sum (f g : WeightedCochain X w n) :
    ⟪f, g⟫_ℝ = ∑ ξ : X.CellAt n, w.weight ξ.val * f ξ * g ξ := by
  rw [CochainSpace.inner_eq, PositiveCellWeight.toGradedInnerProduct_inner]
  rfl

/-- The indicator basis cochain `e_σ ∈ C^n(X)` taking value `1` on `σ` and `0` elsewhere. -/
noncomputable def basisVec (σ : X.CellAt n) : WeightedCochain X w n :=
  ⟨fun τ ↦ by classical exact if σ = τ then 1 else 0⟩

theorem basisVec_def (σ : X.CellAt n) :
    basisVec (w := w) σ = ⟨fun τ ↦ by classical exact if σ = τ then 1 else 0⟩ := by
  rfl

@[simp]
theorem basisVec_apply_self (σ : X.CellAt n) :
    basisVec (w := w) σ σ = 1 := by
  classical
  simp [basisVec]

@[simp]
theorem basisVec_apply_of_ne {σ τ : X.CellAt n} (h : σ ≠ τ) :
    basisVec (w := w) σ τ = 0 := by
  classical
  simp [basisVec, h]

theorem basisVec_apply (σ τ : X.CellAt n) [Decidable (σ = τ)] :
    basisVec (w := w) σ τ = if σ = τ then 1 else 0 := by
  by_cases h : σ = τ
  · subst h; simp
  · simp [h]

/-- Every cochain expands in the indicator basis `{e_σ}`. -/
theorem eq_sum_smul_basisVec (f : WeightedCochain X w n) :
    f = ∑ σ : X.CellAt n, f σ • basisVec (w := w) σ := by
  classical
  ext τ
  simp [basisVec_apply]

/-- The indicator basis `{e_σ}` as a `Module.Basis` for `WeightedCochain X w n`. -/
noncomputable def cochainBasis (X : AbstractCellComplex.{u}) (w : PositiveCellWeight X) (n : ℤ) :
    Module.Basis (X.CellAt n) ℝ (WeightedCochain X w n) :=
  (Pi.basisFun ℝ (X.CellAt n)).map (toFunLinearEquiv X w n).symm

@[simp]
theorem cochainBasis_apply (σ : X.CellAt n) :
    cochainBasis X w n σ = basisVec (w := w) σ := by
  classical
  ext τ
  simp [cochainBasis, Pi.basisFun_apply, basisVec_apply, Pi.single_apply, eq_comm]

/-- Inner product of two basis cochains: `⟪e_σ, e_τ⟫ = w(σ)` if `σ = τ` and `0` otherwise. -/
theorem inner_basisVec_basisVec (σ τ : X.CellAt n) [Decidable (σ = τ)] :
    ⟪basisVec (w := w) σ, basisVec (w := w) τ⟫_ℝ = if σ = τ then w.weight σ.val else 0 := by
  rw [inner_eq_sum]
  by_cases h : σ = τ
  · subst h
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single σ]
    · simp
    · intro c _ hc
      simp [basisVec_apply_of_ne hc.symm]
    · intro hmem
      exact absurd (Finset.mem_univ σ) hmem
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hσ : σ = c
    · subst hσ
      simp [basisVec_apply_of_ne (Ne.symm h)]
    · simp [basisVec_apply_of_ne hσ]

theorem inner_basisVec_self (σ : X.CellAt n) :
    ⟪basisVec (w := w) σ, basisVec (w := w) σ⟫_ℝ = w.weight σ.val := by
  classical
  simpa using inner_basisVec_basisVec (w := w) σ σ

theorem inner_basisVec_of_ne {σ τ : X.CellAt n} (h : σ ≠ τ) :
    ⟪basisVec (w := w) σ, basisVec (w := w) τ⟫_ℝ = 0 := by
  classical
  simpa [h] using inner_basisVec_basisVec (w := w) σ τ

/-- Inner product of a basis cochain with an arbitrary cochain: `⟪e_σ, f⟫ = w(σ) f(σ)`. -/
@[simp]
theorem inner_basisVec_left (σ : X.CellAt n) (f : WeightedCochain X w n) :
    ⟪basisVec (w := w) σ, f⟫_ℝ = w.weight σ.val * f σ := by
  rw [inner_eq_sum, Finset.sum_eq_single σ]
  · simp
  · intro c _ hc
    simp [basisVec_apply_of_ne hc.symm]
  · intro hmem
    exact absurd (Finset.mem_univ σ) hmem

/-- Inner product of an arbitrary cochain with a basis cochain: `⟪f, e_σ⟫ = w(σ) f(σ)`. -/
@[simp]
theorem inner_basisVec_right (f : WeightedCochain X w n) (σ : X.CellAt n) :
    ⟪f, basisVec (w := w) σ⟫_ℝ = w.weight σ.val * f σ := by
  rw [real_inner_comm, inner_basisVec_left]

/-- Dimension of `WeightedCochain X w n` equals the cardinality of `X.CellAt n`. -/
theorem finrank_eq_card :
    Module.finrank ℝ (WeightedCochain X w n) = Fintype.card (X.CellAt n) :=
  Module.finrank_eq_card_basis (cochainBasis X w n)

/-- Coordinate-wise identity linear equivalence between cochain spaces with different positive
weights on the same complex and degree. -/
noncomputable abbrev changeWeightEquiv (X : AbstractCellComplex.{u}) (w w' : PositiveCellWeight X)
    (n : ℤ) : WeightedCochain X w n ≃ₗ[ℝ] WeightedCochain X w' n :=
  CochainSpace.changeInnerProductEquiv X w.toGradedInnerProduct w'.toGradedInnerProduct n

theorem changeWeightEquiv_apply (w w' : PositiveCellWeight X) (f : WeightedCochain X w n)
    (ξ : X.CellAt n) :
    changeWeightEquiv X w w' n f ξ = f ξ := by
  rfl

@[simp]
theorem changeWeightEquiv_basisVec (w w' : PositiveCellWeight X) (σ : X.CellAt n) :
    changeWeightEquiv X w w' n (basisVec (w := w) σ) = basisVec (w := w') σ := by
  classical
  ext τ
  simp [basisVec_apply]

end API

end WeightedCochain

/-! ### 6. Diagonal-weight coboundary operator and Hodge Laplacians -/

public section CoboundaryAndLaplacian

variable (X : AbstractCellComplex.{u}) (w : PositiveCellWeight X)

/-- The continuous coboundary operator `δ_{n,m} : C^n(X) →L[ℝ] C^m(X)` on weighted cochains. -/
noncomputable abbrev coboundaryOp (n m : ℤ) :
    WeightedCochain X w n →L[ℝ] WeightedCochain X w m :=
  gradedCoboundaryOp X w.toGradedInnerProduct n m

theorem coboundaryOp_def (n m : ℤ) :
    coboundaryOp X w n m =
      LinearMap.toContinuousLinearMap
        (((WeightedCochain.toFunLinearEquiv X w m).symm.toLinearMap.comp
          (rawCoboundary X n m)).comp
          (WeightedCochain.toFunLinearEquiv X w n).toLinearMap) := by
  rfl

theorem coboundaryOp_apply (n m : ℤ) (f : WeightedCochain X w n) (ξ : X.CellAt m) :
    coboundaryOp X w n m f ξ = ∑ ξ' : X.CellAt n, (X.kappa ξ.val ξ'.val : ℝ) * f ξ' := by
  rfl

/-- `coboundaryOp` intertwines `toFunLinearEquiv` with `rawCoboundary`. -/
theorem toFunLinearEquiv_coboundaryOp (n m : ℤ) (f : WeightedCochain X w n) :
    WeightedCochain.toFunLinearEquiv X w m (coboundaryOp X w n m f) =
      rawCoboundary X n m (WeightedCochain.toFunLinearEquiv X w n f) := by
  rfl

/-- Action of `δ_{n,m}` on a basis cochain `e_τ`: `δ e_τ = ∑ σ, κ(σ, τ) • e_σ`. -/
theorem coboundaryOp_basisVec (n m : ℤ) (τ : X.CellAt n) :
    coboundaryOp X w n m (WeightedCochain.basisVec (w := w) τ) =
      ∑ σ : X.CellAt m, (X.kappa σ.val τ.val : ℝ) • WeightedCochain.basisVec (w := w) σ := by
  classical
  ext ξ
  simp only [coboundaryOp_apply, WeightedCochain.sum_apply, WeightedCochain.smul_apply]
  rw [Finset.sum_eq_single τ, Finset.sum_eq_single ξ]
  · simp
  · intro σ _ hσ
    simp [WeightedCochain.basisVec_apply_of_ne hσ]
  · intro hmem
    exact absurd (Finset.mem_univ ξ) hmem
  · intro c _ hc
    simp [WeightedCochain.basisVec_apply_of_ne hc.symm]
  · intro hmem
    exact absurd (Finset.mem_univ τ) hmem

/-- `δ_{m,k} ∘ δ_{n,m} = 0` for all integer degrees `n, m, k`. -/
theorem coboundaryOp_comp_eq_zero (n m k : ℤ) :
    (coboundaryOp X w m k).comp (coboundaryOp X w n m) = 0 :=
  gradedCoboundaryOp_comp_eq_zero X w.toGradedInnerProduct n m k

/-- Action of the adjoint `δ_{n,m}^*` on a basis cochain `e_σ`:
`δ^* e_σ = ∑ τ, (w(σ) / w(τ)) κ(σ, τ) • e_τ`. -/
theorem coboundaryOp_adjoint_basisVec (n m : ℤ) (σ : X.CellAt m) :
    ContinuousLinearMap.adjoint (coboundaryOp X w n m) (WeightedCochain.basisVec (w := w) σ) =
      ∑ τ : X.CellAt n,
        ((w.weight σ.val / w.weight τ.val) * (X.kappa σ.val τ.val : ℝ)) •
          WeightedCochain.basisVec (w := w) τ := by
  ext η
  have hη_pos : w.weight η.val ≠ 0 := ne_of_gt (w.pos η.val)
  apply mul_left_cancel₀ hη_pos
  calc
    w.weight η.val *
        ContinuousLinearMap.adjoint (coboundaryOp X w n m)
          (WeightedCochain.basisVec (w := w) σ) η
      = ⟪ContinuousLinearMap.adjoint (coboundaryOp X w n m)
          (WeightedCochain.basisVec (w := w) σ),
          WeightedCochain.basisVec (w := w) η⟫_ℝ := by
        rw [WeightedCochain.inner_basisVec_right]
    _ = ⟪WeightedCochain.basisVec (w := w) σ,
          coboundaryOp X w n m (WeightedCochain.basisVec (w := w) η)⟫_ℝ := by
        rw [ContinuousLinearMap.adjoint_inner_left]
    _ = w.weight σ.val * (X.kappa σ.val η.val : ℝ) := by
        rw [WeightedCochain.inner_basisVec_left, coboundaryOp_apply, Finset.sum_eq_single η]
        · simp
        · intro c _ hc
          simp [WeightedCochain.basisVec_apply_of_ne hc.symm]
        · intro hmem
          exact absurd (Finset.mem_univ η) hmem
    _ = w.weight η.val *
          (∑ τ : X.CellAt n,
            ((w.weight σ.val / w.weight τ.val) * (X.kappa σ.val τ.val : ℝ)) •
              WeightedCochain.basisVec (w := w) τ) η := by
        rw [WeightedCochain.sum_apply, Finset.sum_eq_single η]
        · simp only [WeightedCochain.smul_apply, WeightedCochain.basisVec_apply_self, mul_one]
          field_simp
        · intro τ _ hτ
          simp [WeightedCochain.basisVec_apply_of_ne hτ]
        · intro hmem
          exact absurd (Finset.mem_univ η) hmem

/-- Evaluation of the adjoint `δ_{n,m}^*` on an arbitrary cochain `g`. -/
theorem coboundaryOp_adjoint_apply (n m : ℤ) (g : WeightedCochain X w m) (η : X.CellAt n) :
    ContinuousLinearMap.adjoint (coboundaryOp X w n m) g η =
      ∑ σ : X.CellAt m, (w.weight σ.val / w.weight η.val) * (X.kappa σ.val η.val : ℝ) * g σ := by
  conv_lhs => rw [WeightedCochain.eq_sum_smul_basisVec g]
  rw [map_sum, WeightedCochain.sum_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_smul, WeightedCochain.smul_apply, coboundaryOp_adjoint_basisVec,
    WeightedCochain.sum_apply, Finset.sum_eq_single η]
  · simp only [WeightedCochain.smul_apply, WeightedCochain.basisVec_apply_self, mul_one]
    ring
  · intro τ _ hτ
    simp [WeightedCochain.basisVec_apply_of_ne hτ]
  · intro hmem
    exact absurd (Finset.mem_univ η) hmem

/-- The up-Laplacian `L_n^up = δ_n^* δ_n : C^n(X) →L[ℝ] C^n(X)` (`def::Laplacian`). -/
noncomputable abbrev upLaplacian (n : ℤ) :
    WeightedCochain X w n →L[ℝ] WeightedCochain X w n :=
  gradedUpLaplacian X w.toGradedInnerProduct n

theorem upLaplacian_def (n : ℤ) :
    upLaplacian X w n =
      ContinuousLinearMap.adjoint (coboundaryOp X w n (n + 1)) ∘L coboundaryOp X w n (n + 1) := by
  rfl

/-- The down-Laplacian `L_n^down = δ_{n-1} δ_{n-1}^* : C^n(X) →L[ℝ] C^n(X)` (`def::Laplacian`). -/
noncomputable abbrev downLaplacian (n : ℤ) :
    WeightedCochain X w n →L[ℝ] WeightedCochain X w n :=
  gradedDownLaplacian X w.toGradedInnerProduct n

theorem downLaplacian_def (n : ℤ) :
    downLaplacian X w n =
      coboundaryOp X w (n - 1) n ∘L ContinuousLinearMap.adjoint (coboundaryOp X w (n - 1) n) := by
  rfl

/-- The `n`-dimensional Hodge Laplacian `L_n = L_n^up + L_n^down` built directly on
`ContinuousLinearMap.hodgeLaplacian` (`def::Laplacian`). -/
noncomputable abbrev hodgeLaplacian (n : ℤ) :
    WeightedCochain X w n →L[ℝ] WeightedCochain X w n :=
  gradedHodgeLaplacian X w.toGradedInnerProduct n

theorem hodgeLaplacian_def (n : ℤ) :
    hodgeLaplacian X w n =
      (coboundaryOp X w (n - 1) n).hodgeLaplacian (coboundaryOp X w n (n + 1)) := by
  rfl

/-- `L_n = L_n^up + L_n^down`. -/
theorem hodgeLaplacian_eq_up_add_down (n : ℤ) :
    hodgeLaplacian X w n = upLaplacian X w n + downLaplacian X w n :=
  gradedHodgeLaplacian_eq_up_add_down X w.toGradedInnerProduct n

theorem hodgeLaplacian_apply (n : ℤ) (f : WeightedCochain X w n) :
    hodgeLaplacian X w n f = upLaplacian X w n f + downLaplacian X w n f :=
  gradedHodgeLaplacian_apply X w.toGradedInnerProduct n f

/-- Cast-free identification `L_{n+1}^down = δ_{n,n+1} ∘ δ_{n,n+1}^*`. -/
theorem downLaplacian_add_one (n : ℤ) :
    downLaplacian X w (n + 1) =
      coboundaryOp X w n (n + 1) ∘L ContinuousLinearMap.adjoint (coboundaryOp X w n (n + 1)) :=
  gradedDownLaplacian_add_one X w.toGradedInnerProduct n

/-- Cast-free identification `L_{n-1}^up = δ_{n-1,n}^* ∘ δ_{n-1,n}`. -/
theorem upLaplacian_sub_one (n : ℤ) :
    upLaplacian X w (n - 1) =
      ContinuousLinearMap.adjoint (coboundaryOp X w (n - 1) n) ∘L coboundaryOp X w (n - 1) n :=
  gradedUpLaplacian_sub_one X w.toGradedInnerProduct n

/-- The coexact subspace `B^n_+ = im δ_n^*` of `C^n(X)`. -/
noncomputable abbrev Bplus (n : ℤ) : Submodule ℝ (WeightedCochain X w n) :=
  gradedBplus X w.toGradedInnerProduct n

theorem Bplus_def (n : ℤ) :
    Bplus X w n =
      LinearMap.range (ContinuousLinearMap.adjoint (coboundaryOp X w n (n + 1))).toLinearMap := by
  rfl

/-- The exact subspace `B^n_- = im δ_{n-1}` of `C^n(X)`. -/
noncomputable abbrev Bminus (n : ℤ) : Submodule ℝ (WeightedCochain X w n) :=
  gradedBminus X w.toGradedInnerProduct n

theorem Bminus_def (n : ℤ) :
    Bminus X w n = LinearMap.range (coboundaryOp X w (n - 1) n).toLinearMap := by
  rfl

/-! ### 7. Positive eigenvalue multiset (`\Spec_*`) -/

/-- The multiset `Spec_*(T)` of strictly positive eigenvalues of a continuous linear endomorphism
`T : E →L[ℝ] E` on a finite-dimensional real vector space, counted with algebraic multiplicity via
the roots of `T.toLinearMap.charpoly`. -/
noncomputable def posSpectrum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →L[ℝ] E) : Multiset ℝ :=
  T.toLinearMap.charpoly.roots.filter (0 < ·)

theorem posSpectrum_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →L[ℝ] E) :
    posSpectrum T = T.toLinearMap.charpoly.roots.filter (0 < ·) := by
  rfl

end CoboundaryAndLaplacian

end Papers.arxiv_2310_10969
