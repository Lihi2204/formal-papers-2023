module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gallup, "The Grothendieck Ring of
   Certain Non-Noetherian Group-Graded Algebras via $K$-Series", arXiv:2304.06932 (v1),
   https://arxiv.org/abs/2304.06932. Original paper copyright (c) 2023 Nathaniel Gallup, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.LinearAlgebra.Graded.LinearMap
public import TauCeti.LinearAlgebra.Graded.Shift
import TauCeti.Algebra.DirectSum.Internal

/-!
# Group-Graded Algebras, Graded Modules, and the Infinite-Column Cox Polynomial Ring

This file formalizes the graded-algebra and graded-module foundations from Section 2 (along with
the minor homogeneity computation used in Section 4) of Nathaniel Gallup, *The Grothendieck Ring of
Certain Non-Noetherian Group-Graded Algebras via $K$-Series* (`arXiv:2304.06932v1`), proved under
standard Lean axioms.

## Main definitions and results

* `degreeZeroSubalgebra`, `one_mem_degreeZero`, and `algebraMap_mem_degreeZero`: for an
  abelian-group-graded `k`-algebra `R = ⨁_{g ∈ Γ} 𝒜 g`, the degree-zero piece `𝒜 0` is a
  `k`-subalgebra of `R`, together with a direct-sum uniqueness proof
  (`one_mem_of_decomposition_of_gradedMul`) that `1 ∈ 𝒜 0` follows automatically from internal
  direct-sum decomposition and multiplicative grading.
* `GradedShift` and `shiftPieces`: the shifted `Γ`-graded `R`-module `M(g)` with homogeneous
  pieces `M(g)_h = M_{g + h}` (so `M(-g)_h = M_{h - g}`), equipped with canonical `R`-linear
  equivalence `GradedShift.equiv`, `DirectSum.Decomposition`, and `SetLike.GradedSMul` instances.
* `IsGradedSubmodule` and `submodulePieces`: homogeneous submodules of a `Γ`-graded `R`-module and
  the three-way equivalence (`isGradedSubmodule_tfae_equiv`) between generation by homogeneous
  elements, internal direct-sum decomposition into intersections `N ∩ M_g`, and closure under
  homogeneous projection.
* `quotientPieces` and `quotientPiecesEquiv`: the induced `Γ`-grading on `M ⧸ N` for a graded
  submodule `N` and the `k`-linear isomorphism `(M ⧸ N)_g ≃ₗ[k] M_g ⧸ (N ∩ M_g)`.
* `isGradedSubmodule_smul` and `isGradedSubmodule_ideal_smul_top`: stability of graded submodules
  under multiplication by a homogeneous ideal `I`, together with the homogeneous span description
  of `(I • L) ∩ M_g`.
* `isGradedSubmodule_ker`, `isGradedSubmodule_range`, `exists_mem_piece_of_mem_range`, and
  `exact_iff_exact_homogeneousPieceMap`: gradedness of kernels and images, homogeneous lifting
  along images, and degreewise exactness of degree-zero graded `R`-linear homomorphisms.
* `CoxVar`, `CoxPolyRing`, `coxColWeight`, `coxColGrading`, `coxMatrixEntry`, and `coxMinor`:
  the `ℤ^(ℕ)`-multigraded infinite-column Cox polynomial ring `k[x_{i, j}]_{i ≤ n_j}` and the
  homogeneity of its matrix entries and arbitrary `r × r` minors.
-/

public section

namespace Papers.arxiv_2304_06932

open scoped DirectSum Pointwise

private theorem coe_decompose_sum {k Γ M : Type*} [Semiring k] [DecidableEq Γ] [AddCommMonoid M]
    [Module k M] (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] {ι : Type*} (s : Finset ι)
    (f : ι → M) (g : Γ) :
    (DirectSum.decompose ℳ (∑ i ∈ s, f i) g : M) =
      ∑ i ∈ s, (DirectSum.decompose ℳ (f i) g : M) := by
  rw [DirectSum.decompose_sum, DirectSum.sum_apply]
  exact map_sum (AddSubmonoidClass.subtype (ℳ g)) _ _

/-! ### Graded Algebras and the Degree-Zero Subalgebra -/

section GradedRings

/-- A `ℤ`-indexed family of `k`-submodules of `R`, specializing `Γ`-gradings to `Γ = ℤ`. -/
abbrev IntGrading (k R : Type*) [CommSemiring k] [Semiring R] [Algebra k R] : Type _ :=
  ℤ → Submodule k R

/-- Specializing group gradings to `Γ = ℤ` recovers the standard internal direct-sum decomposition
and multiplicative compatibility of a `ℤ`-graded `k`-algebra. -/
theorem intGradedAlgebra_isInternal_and_mul_mem {k R : Type*} [CommRing k] [CommRing R]
    [Algebra k R] (𝒜 : IntGrading k R) [GradedAlgebra 𝒜] :
    DirectSum.IsInternal 𝒜 ∧ ∀ g h : ℤ, ∀ r ∈ 𝒜 g, ∀ s ∈ 𝒜 h, r * s ∈ 𝒜 (g + h) :=
  ⟨DirectSum.Decomposition.isInternal 𝒜, fun _ _ _ hr _ hs ↦ SetLike.GradedMul.mul_mem hr hs⟩

section GeneralGradedRings

variable {k Γ R : Type*} [CommRing k] [AddCommGroup Γ] [DecidableEq Γ] [CommRing R] [Algebra k R]

/-- In a commutative ring `R` decomposed internally as `⨁_{g ∈ Γ} 𝒜 g` over an abelian group `Γ`
with `𝒜 g * 𝒜 h ≤ 𝒜 (g + h)`, direct-sum uniqueness forces `1 ∈ 𝒜 0`. -/
theorem one_mem_of_decomposition_of_gradedMul (𝒜 : Γ → Submodule k R) [DirectSum.Decomposition 𝒜]
    [SetLike.GradedMul 𝒜] : (1 : R) ∈ 𝒜 0 := by
  classical
  let r : Γ → R := fun g ↦ (DirectSum.decompose 𝒜 (1 : R) g : R)
  have hr_mem : ∀ g : Γ, r g ∈ 𝒜 g := fun g ↦ (DirectSum.decompose 𝒜 (1 : R) g).2
  have hsum_one : ∑ g ∈ (DirectSum.decompose 𝒜 (1 : R)).support, r g = 1 :=
    DirectSum.sum_support_decompose 𝒜 1
  have hmul_zero : ∀ g : Γ, r 0 * r g = r g := by
    intro h
    have hprod_eq : r h = ∑ g ∈ (DirectSum.decompose 𝒜 (1 : R)).support, r h * r g := by
      rw [← Finset.mul_sum, hsum_one, mul_one]
    have hterm : ∀ g ∈ (DirectSum.decompose 𝒜 (1 : R)).support,
        (DirectSum.decompose 𝒜 (r h * r g) h : R) = if g = 0 then r h * r 0 else 0 := by
      intro g _
      have hmem : r h * r g ∈ 𝒜 (h + g) := SetLike.GradedMul.mul_mem (hr_mem h) (hr_mem g)
      split_ifs with hg
      · subst hg; rw [add_zero] at hmem; exact DirectSum.decompose_of_mem_same 𝒜 hmem
      · exact DirectSum.decompose_of_mem_ne 𝒜 hmem fun heq ↦
          hg (add_left_cancel (heq.trans (add_zero h).symm))
    have hcalc : r h =
        if (0 : Γ) ∈ (DirectSum.decompose 𝒜 (1 : R)).support then r h * r 0 else 0 := by
      calc
        r h = (DirectSum.decompose 𝒜 (r h) h : R) :=
          (DirectSum.decompose_of_mem_same 𝒜 (hr_mem h)).symm
        _ = (DirectSum.decompose 𝒜
            (∑ g ∈ (DirectSum.decompose 𝒜 (1 : R)).support, r h * r g) h : R) := by
          rw [← hprod_eq]
        _ = ∑ g ∈ (DirectSum.decompose 𝒜 (1 : R)).support,
            (DirectSum.decompose 𝒜 (r h * r g) h : R) := coe_decompose_sum 𝒜 _ _ h
        _ = ∑ g ∈ (DirectSum.decompose 𝒜 (1 : R)).support, if g = 0 then r h * r 0 else 0 :=
          Finset.sum_congr rfl hterm
        _ = if (0 : Γ) ∈ (DirectSum.decompose 𝒜 (1 : R)).support then r h * r 0 else 0 :=
          Finset.sum_ite_eq' _ _ _
    split_ifs at hcalc with h0
    · simpa [mul_comm] using hcalc.symm
    · have hz : DirectSum.decompose 𝒜 (1 : R) 0 = 0 := DFinsupp.notMem_support_iff.mp h0
      have hr0 : r 0 = 0 := congrArg Subtype.val hz
      rw [hr0, zero_mul, hcalc]
  have hr0_eq_one : r 0 = 1 := by
    calc
      r 0 = r 0 * ∑ g ∈ (DirectSum.decompose 𝒜 (1 : R)).support, r g := by rw [hsum_one, mul_one]
      _ = ∑ g ∈ (DirectSum.decompose 𝒜 (1 : R)).support, r 0 * r g := Finset.mul_sum _ _ _
      _ = ∑ g ∈ (DirectSum.decompose 𝒜 (1 : R)).support, r g :=
        Finset.sum_congr rfl fun g _ ↦ hmul_zero g
      _ = 1 := hsum_one
  exact hr0_eq_one ▸ hr_mem 0

/-- Constructing a `GradedAlgebra` structure from an internal decomposition and multiplicative
grading over an abelian group, deriving `1 ∈ 𝒜 0` automatically. -/
@[instance_reducible]
def gradedAlgebraOfDecompositionOfGradedMul (𝒜 : Γ → Submodule k R) [DirectSum.Decomposition 𝒜]
    [SetLike.GradedMul 𝒜] : GradedAlgebra 𝒜 where
  one_mem := one_mem_of_decomposition_of_gradedMul 𝒜
  mul_mem := SetLike.GradedMul.mul_mem
  decompose' := DirectSum.Decomposition.decompose'
  left_inv := DirectSum.Decomposition.left_inv
  right_inv := DirectSum.Decomposition.right_inv

/-- The degree-zero homogeneous component `𝒜 0` of a `Γ`-graded `k`-algebra `R`, viewed as a
`k`-subalgebra of `R`. -/
def degreeZeroSubalgebra (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] : Subalgebra k R :=
  SetLike.GradeZero.subalgebra 𝒜

theorem degreeZeroSubalgebra_def (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] :
    degreeZeroSubalgebra 𝒜 = SetLike.GradeZero.subalgebra 𝒜 := by rfl

@[simp] theorem mem_degreeZeroSubalgebra_iff (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] {r : R} :
    r ∈ degreeZeroSubalgebra 𝒜 ↔ r ∈ 𝒜 0 := by rfl

@[simp] theorem coe_degreeZeroSubalgebra (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] :
    (degreeZeroSubalgebra 𝒜 : Set R) = (𝒜 0 : Set R) := by rfl

@[simp] theorem toSubmodule_degreeZeroSubalgebra (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] :
    Subalgebra.toSubmodule (degreeZeroSubalgebra 𝒜) = 𝒜 0 := by ext; rfl

/-- The multiplicative identity of a `Γ`-graded `k`-algebra lies in degree `0`. -/
theorem one_mem_degreeZero (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] : (1 : R) ∈ 𝒜 0 :=
  SetLike.one_mem_graded 𝒜

/-- Every scalar from the base ring `k` maps into the degree-zero piece `𝒜 0`. -/
theorem algebraMap_mem_degreeZero (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] (c : k) :
    algebraMap k R c ∈ 𝒜 0 :=
  SetLike.algebraMap_mem_graded 𝒜 c

end GeneralGradedRings

end GradedRings

/-! ### Grading Shifts `M(g)_h = M_{g + h}` -/

section GradedShift

/-- Type wrapper representing a `Γ`-graded module `M` with grading shifted by `g : Γ`, where the
homogeneous piece of degree `h` consists of elements of degree `g + h` in `M`. -/
@[ext]
structure GradedShift {Γ : Type*} (g : Γ) (M : Type*) where
  /-- Wrap an element of `M` into `GradedShift g M`. -/
  of ::
  /-- Underlying element of `M`. -/
  val : M

@[simp] theorem GradedShift.of_val {Γ : Type*} {g : Γ} {M : Type*} (x : GradedShift g M) :
    GradedShift.of (g := g) x.val = x := rfl

instance instZeroGradedShift {Γ : Type*} (g : Γ) (M : Type*) [Zero M] : Zero (GradedShift g M) :=
  ⟨⟨0⟩⟩
instance instAddGradedShift {Γ : Type*} (g : Γ) (M : Type*) [Add M] : Add (GradedShift g M) :=
  ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNegGradedShift {Γ : Type*} (g : Γ) (M : Type*) [Neg M] : Neg (GradedShift g M) :=
  ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSubGradedShift {Γ : Type*} (g : Γ) (M : Type*) [Sub M] : Sub (GradedShift g M) :=
  ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMulGradedShift {Γ S : Type*} (g : Γ) (M : Type*) [SMul S M] :
    SMul S (GradedShift g M) := ⟨fun s x ↦ ⟨s • x.val⟩⟩

@[simp] theorem GradedShift.val_zero {Γ : Type*} {g : Γ} {M : Type*} [Zero M] :
    (0 : GradedShift g M).val = 0 := rfl
@[simp] theorem GradedShift.of_zero {Γ : Type*} {g : Γ} {M : Type*} [Zero M] :
    GradedShift.of (g := g) (0 : M) = 0 := rfl
@[simp] theorem GradedShift.val_add {Γ : Type*} {g : Γ} {M : Type*} [Add M]
    (x y : GradedShift g M) : (x + y).val = x.val + y.val := rfl
@[simp] theorem GradedShift.of_add {Γ : Type*} {g : Γ} {M : Type*} [Add M] (x y : M) :
    GradedShift.of (g := g) (x + y) = GradedShift.of x + GradedShift.of y := rfl
@[simp] theorem GradedShift.val_neg {Γ : Type*} {g : Γ} {M : Type*} [Neg M]
    (x : GradedShift g M) : (-x).val = -x.val := rfl
@[simp] theorem GradedShift.of_neg {Γ : Type*} {g : Γ} {M : Type*} [Neg M] (x : M) :
    GradedShift.of (g := g) (-x) = -GradedShift.of x := rfl
@[simp] theorem GradedShift.val_sub {Γ : Type*} {g : Γ} {M : Type*} [Sub M]
    (x y : GradedShift g M) : (x - y).val = x.val - y.val := rfl
@[simp] theorem GradedShift.of_sub {Γ : Type*} {g : Γ} {M : Type*} [Sub M] (x y : M) :
    GradedShift.of (g := g) (x - y) = GradedShift.of x - GradedShift.of y := rfl
@[simp] theorem GradedShift.val_smul {Γ S : Type*} {g : Γ} {M : Type*} [SMul S M]
    (s : S) (x : GradedShift g M) : (s • x).val = s • x.val := rfl
@[simp] theorem GradedShift.of_smul {Γ S : Type*} {g : Γ} {M : Type*} [SMul S M]
    (s : S) (x : M) : GradedShift.of (g := g) (s • x) = s • GradedShift.of x := rfl

instance instAddCommMonoidGradedShift {Γ : Type*} (g : Γ) (M : Type*) [AddCommMonoid M] :
    AddCommMonoid (GradedShift g M) where
  add_assoc x y z := GradedShift.ext (add_assoc x.val y.val z.val)
  zero_add x := GradedShift.ext (zero_add x.val)
  add_zero x := GradedShift.ext (add_zero x.val)
  nsmul n x := n • x
  nsmul_zero x := GradedShift.ext (zero_smul ℕ x.val)
  nsmul_succ n x := GradedShift.ext (succ_nsmul x.val n)
  add_comm x y := GradedShift.ext (add_comm x.val y.val)

instance instAddCommGroupGradedShift {Γ : Type*} (g : Γ) (M : Type*) [AddCommGroup M] :
    AddCommGroup (GradedShift g M) where
  sub_eq_add_neg x y := GradedShift.ext (sub_eq_add_neg x.val y.val)
  zsmul z x := z • x
  zsmul_zero' x := GradedShift.ext (zero_zsmul x.val)
  zsmul_succ' n x := GradedShift.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := GradedShift.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := GradedShift.ext (neg_add_cancel x.val)

instance instModuleGradedShift {Γ S : Type*} (g : Γ) (M : Type*) [Semiring S] [AddCommMonoid M]
    [Module S M] : Module S (GradedShift g M) where
  one_smul x := GradedShift.ext (one_smul S x.val)
  mul_smul r s x := GradedShift.ext (mul_smul r s x.val)
  smul_zero s := GradedShift.ext (smul_zero s)
  smul_add s x y := GradedShift.ext (smul_add s x.val y.val)
  add_smul r s x := GradedShift.ext (add_smul r s x.val)
  zero_smul x := GradedShift.ext (zero_smul S x.val)

instance instIsScalarTowerGradedShift {Γ S₁ S₂ : Type*} (g : Γ) (M : Type*) [SMul S₁ S₂]
    [SMul S₁ M] [SMul S₂ M] [IsScalarTower S₁ S₂ M] : IsScalarTower S₁ S₂ (GradedShift g M) where
  smul_assoc r s x := GradedShift.ext (smul_assoc r s x.val)

instance instSMulCommClassGradedShift {Γ S₁ S₂ : Type*} (g : Γ) (M : Type*) [SMul S₁ M]
    [SMul S₂ M] [SMulCommClass S₁ S₂ M] : SMulCommClass S₁ S₂ (GradedShift g M) where
  smul_comm r s x := GradedShift.ext (smul_comm r s x.val)

/-- The canonical `R`-linear equivalence identifying `M` with `GradedShift g M`. -/
def GradedShift.equiv {Γ : Type*} (g : Γ) (M : Type*) {R : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] : M ≃ₗ[R] GradedShift g M where
  toFun := GradedShift.of
  invFun := GradedShift.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem GradedShift.equiv_def {Γ : Type*} (g : Γ) (M : Type*) {R : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] :
    (GradedShift.equiv g M : M ≃ₗ[R] GradedShift g M) =
      { toFun := GradedShift.of, invFun := GradedShift.val, left_inv := fun _ ↦ rfl,
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := by
  rfl

@[simp] theorem GradedShift.equiv_apply {Γ : Type*} (g : Γ) (M : Type*) {R : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (m : M) :
    GradedShift.equiv g M (R := R) m = GradedShift.of m := by rfl

@[simp] theorem GradedShift.equiv_symm_apply {Γ : Type*} (g : Γ) (M : Type*) {R : Type*}
    [Semiring R] [AddCommMonoid M] [Module R M] (x : GradedShift g M) :
    (GradedShift.equiv g M (R := R)).symm x = x.val := by rfl

section ShiftPieces

variable {k Γ M : Type*} [Semiring k] [AddCommGroup Γ] [AddCommMonoid M] [Module k M]

/-- Homogeneous pieces of the shifted module `M(g)`, defined by `M(g)_h = M_{g + h}`. -/
def shiftPieces (ℳ : Γ → Submodule k M) (g : Γ) : Γ → Submodule k (GradedShift g M) :=
  fun h ↦ (ℳ (g + h)).comap (GradedShift.equiv g M (R := k)).symm.toLinearMap

theorem shiftPieces_def (ℳ : Γ → Submodule k M) (g : Γ) :
    shiftPieces ℳ g =
      fun h ↦ (ℳ (g + h)).comap (GradedShift.equiv g M (R := k)).symm.toLinearMap := by rfl

/-- Compatibility between `shiftPieces` (`M(g)_h = M_{g + h}`) and `TauCeti.Graded.shift`
(`h ↦ M_{h + g}`) over an abelian group `Γ`. -/
theorem shiftPieces_eq_comap_tauCetiShift (ℳ : Γ → Submodule k M) (g h : Γ) :
    shiftPieces ℳ g h =
      (TauCeti.Graded.shift ℳ g h).comap (GradedShift.equiv g M (R := k)).symm.toLinearMap := by
  rw [shiftPieces_def, TauCeti.Graded.shift_apply, add_comm]

@[simp] theorem mem_shiftPieces_iff (ℳ : Γ → Submodule k M) (g h : Γ) {x : GradedShift g M} :
    x ∈ shiftPieces ℳ g h ↔ x.val ∈ ℳ (g + h) := by rw [shiftPieces_def]; rfl

/-- For a negative shift `M(-g)`, the `h`-th homogeneous piece is `M_{h - g}`. -/
theorem mem_shiftPieces_neg_iff (ℳ : Γ → Submodule k M) (g h : Γ) {x : GradedShift (-g) M} :
    x ∈ shiftPieces ℳ (-g) h ↔ x.val ∈ ℳ (h - g) := by
  rw [mem_shiftPieces_iff, neg_add_eq_sub]

/-- `shiftPieces ℳ g` forms an internal direct-sum decomposition of `GradedShift g M`. -/
theorem isInternal_shiftPieces [DecidableEq Γ] (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] (g : Γ) : DirectSum.IsInternal (shiftPieces ℳ g) := by
  have hmap : DirectSum.IsInternal
      (fun p : Γ ↦ (ℳ p).map (GradedShift.equiv g M (R := k)).toLinearMap) :=
    (DirectSum.Decomposition.isInternal ℳ).map_linearEquiv (GradedShift.equiv g M (R := k))
  convert hmap.comp_equiv (Equiv.addLeft g) using 1
  ext h x
  dsimp [Equiv.addLeft]
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, GradedShift.equiv_apply, mem_shiftPieces_iff]
  exact ⟨fun hx ↦ ⟨x.val, hx, rfl⟩, fun ⟨m, hm, hm_eq⟩ ↦ hm_eq ▸ hm⟩

noncomputable instance instDecompositionShiftPieces [DecidableEq Γ] (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] (g : Γ) : DirectSum.Decomposition (shiftPieces ℳ g) :=
  (isInternal_shiftPieces ℳ g).chooseDecomposition

@[simp] theorem val_decompose_shiftPieces [DecidableEq Γ] (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] (g h : Γ) (x : GradedShift g M) :
    (DirectSum.decompose (shiftPieces ℳ g) x h : GradedShift g M).val =
      (DirectSum.decompose ℳ x.val (g + h) : M) :=
  DirectSum.map_decompose_shift (shiftPieces ℳ g) ℳ
    (GradedShift.equiv g M (R := k)).symm.toAddMonoidHom (fun p ↦ g + p)
    (add_right_injective g) (fun _ _ hx ↦ (mem_shiftPieces_iff ℳ g _).mp hx) h x

instance instGradedSMulShiftPieces {R : Type*} [Semiring R] [Module k R] [Module R M]
    (𝒜 : Γ → Submodule k R) (ℳ : Γ → Submodule k M) [SetLike.GradedSMul 𝒜 ℳ] (g : Γ) :
    SetLike.GradedSMul 𝒜 (shiftPieces ℳ g) where
  smul_mem p h r x hr hx := by
    rw [mem_shiftPieces_iff] at hx
    change r • x.val ∈ ℳ (g + (p + h))
    rw [← add_left_comm]
    exact SetLike.GradedSMul.smul_mem hr hx

/-- Wrapping `M` into `GradedShift g M` is a homogeneous `R`-linear map of degree `-g`. -/
theorem isHomogeneous_gradedShiftEquiv {R : Type*} [Semiring R] [Module R M]
    (ℳ : Γ → Submodule k M) (g : Γ) :
    TauCeti.LinearMap.IsHomogeneous (GradedShift.equiv g M (R := R)).toLinearMap
      ℳ (shiftPieces ℳ g) (-g) := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p m hm
  rw [mem_shiftPieces_iff]
  have heq : g + (p + -g) = p := by abel
  simpa [heq] using hm

/-- Unwrapping `GradedShift g M` back to `M` is a homogeneous `R`-linear map of degree `g`. -/
theorem isHomogeneous_gradedShiftEquiv_symm {R : Type*} [Semiring R] [Module R M]
    (ℳ : Γ → Submodule k M) (g : Γ) :
    TauCeti.LinearMap.IsHomogeneous (GradedShift.equiv g M (R := R)).symm.toLinearMap
      (shiftPieces ℳ g) ℳ g := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro h x hx
  rw [mem_shiftPieces_iff] at hx
  simpa [add_comm] using hx

end ShiftPieces

end GradedShift

/-! ### Graded Submodules, Quotients, and Ideal-Submodule Products -/

section GradedSubmodulesAndQuotients

/-- An `R`-submodule `N` of a `Γ`-graded module `M` is graded if all homogeneous components of
every element of `N` again belong to `N`. -/
def IsGradedSubmodule {k Γ R M : Type*} [CommRing k] [DecidableEq Γ] [CommRing R]
    [AddCommGroup M] [Module R M] [Module k M] (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] (N : Submodule R M) : Prop :=
  ∀ n ∈ N, ∀ g : Γ, (DirectSum.decompose ℳ n g : M) ∈ N

theorem isGradedSubmodule_def {k Γ R M : Type*} [CommRing k] [DecidableEq Γ] [CommRing R]
    [AddCommGroup M] [Module R M] [Module k M] (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] (N : Submodule R M) :
    IsGradedSubmodule ℳ N ↔ ∀ n ∈ N, ∀ g : Γ, (DirectSum.decompose ℳ n g : M) ∈ N := by rfl

@[simp] theorem isGradedSubmodule_iff {k Γ R M : Type*} [CommRing k] [DecidableEq Γ] [CommRing R]
    [AddCommGroup M] [Module R M] [Module k M] (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] (N : Submodule R M) :
    IsGradedSubmodule ℳ N ↔ DirectSum.SetLike.IsHomogeneous ℳ N := by
  rw [isGradedSubmodule_def]
  exact ⟨fun h g n hn ↦ h n hn g, fun h _ hn g ↦ h g hn⟩

theorem isGradedSubmodule_iff_submoduleIsHomogeneous {k Γ R M : Type*} [CommRing k]
    [DecidableEq Γ] [CommRing R] [AddCommGroup M] [Module R M] [Module k M]
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] (N : Submodule R M) :
    IsGradedSubmodule ℳ N ↔ N.IsHomogeneous ℳ :=
  isGradedSubmodule_iff ℳ N

/-- An ideal `I` of a `Γ`-graded `k`-algebra `R` is a graded `R`-submodule if and only if it is
homogeneous in the sense of `Ideal.IsHomogeneous`. -/
theorem isGradedSubmodule_ideal_iff {k Γ R : Type*} [CommRing k] [AddCommGroup Γ] [DecidableEq Γ]
    [CommRing R] [Algebra k R] (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] (I : Ideal R) :
    IsGradedSubmodule 𝒜 I ↔ I.IsHomogeneous 𝒜 :=
  isGradedSubmodule_iff 𝒜 I

/-- The top submodule `⊤ : Submodule R M` of any `Γ`-graded module `M` is graded. -/
theorem isGradedSubmodule_top {k Γ R M : Type*} [CommRing k] [DecidableEq Γ] [CommRing R]
    [AddCommGroup M] [Module R M] [Module k M] (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] : IsGradedSubmodule ℳ (⊤ : Submodule R M) := by
  rw [isGradedSubmodule_def]
  exact fun _ _ _ ↦ trivial

section UnindexedModuleTower

variable {k Γ R M : Type*} [CommRing k] [DecidableEq Γ] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

/-- Condition (2) ↔ Condition (3): the intersections `N ∩ M_g` (pulled back to `Submodule k N`)
form an internal direct sum of `N` if and only if `N` is a graded submodule. -/
theorem isInternal_comap_subtype_iff_isGradedSubmodule (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] (N : Submodule R M) :
    DirectSum.IsInternal (fun g : Γ ↦ (ℳ g).comap (N.subtype.restrictScalars k)) ↔
      IsGradedSubmodule ℳ N := by
  classical
  constructor
  · intro hInt
    rw [isGradedSubmodule_def]
    intro n hn g
    obtain ⟨y, hy⟩ := hInt.2 ⟨n, hn⟩
    have hny : ∑ i ∈ y.support, ((y i : (ℳ i).comap (N.subtype.restrictScalars k)) : M) = n := by
      have h1 : N.subtype (DirectSum.coeAddMonoidHom
          (fun i : Γ ↦ (ℳ i).comap (N.subtype.restrictScalars k)) y) = n :=
        congrArg N.subtype hy
      rw [← DirectSum.sum_support_of y, map_sum, map_sum N.subtype] at h1
      simpa using h1
    rw [← hny, coe_decompose_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hi_M : (((y i : (ℳ i).comap (N.subtype.restrictScalars k)) : N) : M) ∈ ℳ i := (y i).2
    have hi_N : (((y i : (ℳ i).comap (N.subtype.restrictScalars k)) : N) : M) ∈ N := (y i).1.2
    by_cases hig : i = g
    · subst hig; rw [DirectSum.decompose_of_mem_same ℳ hi_M]; exact hi_N
    · rw [DirectSum.decompose_of_mem_ne ℳ hi_M hig]; exact Submodule.zero_mem _
  · intro hN
    rw [isGradedSubmodule_def] at hN
    exact TauCeti.DirectSum.isInternal_comap ℳ
      (fun g : Γ ↦ (ℳ g).comap (N.subtype.restrictScalars k))
      (N.subtype.restrictScalars k) Subtype.val_injective (fun _ _ ↦ Iff.rfl)
      (fun g x ↦ ⟨⟨_, hN x.1 x.2 g⟩, rfl⟩)

/-- Ambient lattice formulation of Condition (2): the family `g ↦ (N ∩ M_g)` of `k`-submodules
of `M` is independent and has supremum equal to `N` if and only if `N` is a graded submodule. -/
theorem iSupIndep_and_iSup_inf_eq_iff_isGradedSubmodule (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] (N : Submodule R M) :
    (iSupIndep (fun g : Γ ↦ N.restrictScalars k ⊓ ℳ g) ∧
        (⨆ g : Γ, N.restrictScalars k ⊓ ℳ g) = N.restrictScalars k) ↔
      IsGradedSubmodule ℳ N := by
  classical
  have hindep : iSupIndep (fun g : Γ ↦ N.restrictScalars k ⊓ ℳ g) :=
    (DirectSum.Decomposition.isInternal ℳ).submodule_iSupIndep.mono fun _ ↦ inf_le_right
  rw [and_iff_right hindep]
  constructor
  · intro hsup
    rw [isGradedSubmodule_def]
    intro n hn
    have hn' : n ∈ ⨆ g : Γ, N.restrictScalars k ⊓ ℳ g := hsup.symm ▸ hn
    clear hn
    induction hn' using Submodule.iSup_induction' with
    | mem i x hx =>
      intro g
      by_cases hig : i = g
      · subst hig; rw [DirectSum.decompose_of_mem_same ℳ hx.2]; exact hx.1
      · rw [DirectSum.decompose_of_mem_ne ℳ hx.2 hig]; exact Submodule.zero_mem _
    | zero => simp
    | add x y _ _ ihx ihy =>
      intro g
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
      exact Submodule.add_mem _ (ihx g) (ihy g)
  · intro hN
    rw [isGradedSubmodule_def] at hN
    refine le_antisymm (iSup_le fun _ ↦ inf_le_left) fun n hn ↦ ?_
    rw [← DirectSum.sum_support_decompose ℳ n]
    exact Submodule.sum_mem _ fun g _ ↦
      Submodule.mem_iSup_of_mem g ⟨hN n hn g, (DirectSum.decompose ℳ n g).2⟩

private def submoduleProj (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] (N : Submodule R M)
    (hN : IsGradedSubmodule ℳ N) (g : Γ) : N →ₗ[k] N where
  toFun x := ⟨(DirectSum.decompose ℳ (x : M) g : M), isGradedSubmodule_def ℳ N |>.mp hN x.1 x.2 g⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [DirectSum.smul_apply]

/-- The induced `Γ`-grading on a graded submodule `N ⊆ M`, whose `g`-th piece consists of the
elements of `N` lying in `ℳ g`. -/
def submodulePieces (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] (N : Submodule R M)
    (hN : IsGradedSubmodule ℳ N) : Γ → Submodule k N :=
  fun g ↦ LinearMap.range (submoduleProj ℳ N hN g)

theorem submodulePieces_def (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) :
    submodulePieces ℳ N hN = fun g ↦ (ℳ g).comap (N.subtype.restrictScalars k) := by
  ext g x
  simp only [submodulePieces, LinearMap.mem_range, Submodule.mem_comap,
    LinearMap.restrictScalars_apply, Submodule.subtype_apply]
  refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ (DirectSum.decompose ℳ (y : M) g).2, fun hx ↦ ⟨x, ?_⟩⟩
  ext
  exact DirectSum.decompose_of_mem_same ℳ hx

@[simp] theorem mem_submodulePieces_iff (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) {g : Γ} {x : N} :
    x ∈ submodulePieces ℳ N hN g ↔ (x : M) ∈ ℳ g := by rw [submodulePieces_def]; rfl

theorem isInternal_submodulePieces (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) :
    DirectSum.IsInternal (submodulePieces ℳ N hN) := by
  rw [submodulePieces_def]
  exact (isInternal_comap_subtype_iff_isGradedSubmodule (k := k) ℳ N).mpr hN

noncomputable instance instDecompositionSubmodulePieces (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) :
    DirectSum.Decomposition (submodulePieces ℳ N hN) :=
  (isInternal_submodulePieces ℳ N hN).chooseDecomposition

@[simp] theorem coe_decompose_submodulePieces (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) (g : Γ) (x : N) :
    ((DirectSum.decompose (submodulePieces ℳ N hN) x g : N) : M) =
      (DirectSum.decompose ℳ (x : M) g : M) :=
  TauCeti.DirectSum.map_decompose_restrict ℳ (submodulePieces ℳ N hN)
    (N.subtype.restrictScalars k) (fun _ _ ↦ mem_submodulePieces_iff ℳ N hN) g x

private def quotientProj (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] (N : Submodule R M)
    (hN : IsGradedSubmodule ℳ N) (g : Γ) : (M ⧸ N) →ₗ[k] (M ⧸ N) :=
  Submodule.liftQ (N.restrictScalars k)
    ((N.mkQ.restrictScalars k).comp
      ((ℳ g).subtype.comp
        ((DirectSum.component k Γ (fun i ↦ ℳ i) g).comp
          (DirectSum.decomposeLinearEquiv ℳ).toLinearMap)))
    fun n hn ↦ by
      change Submodule.Quotient.mk (p := N) (DirectSum.decompose ℳ n g : M) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact isGradedSubmodule_def ℳ N |>.mp hN n hn g

/-- The induced `Γ`-grading on `M ⧸ N` for a graded submodule `N`, whose `g`-th piece is the image
`(M_g + N) / N` of `ℳ g` under `N.mkQ`. -/
def quotientPieces (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] (N : Submodule R M)
    (hN : IsGradedSubmodule ℳ N) : Γ → Submodule k (M ⧸ N) :=
  fun g ↦ LinearMap.range (quotientProj ℳ N hN g)

theorem quotientPieces_def (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) :
    quotientPieces ℳ N hN = fun g ↦ (ℳ g).map (N.mkQ.restrictScalars k) := by
  ext g y
  simp only [quotientPieces, LinearMap.mem_range, Submodule.mem_map,
    LinearMap.restrictScalars_apply, Submodule.mkQ_apply]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N z
    exact ⟨(DirectSum.decompose ℳ m g : M), (DirectSum.decompose ℳ m g).2, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    refine ⟨Submodule.Quotient.mk m, ?_⟩
    change Submodule.Quotient.mk (DirectSum.decompose ℳ m g : M) = Submodule.Quotient.mk m
    rw [DirectSum.decompose_of_mem_same ℳ hm]

@[simp] theorem mem_quotientPieces_iff (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) {g : Γ} {y : M ⧸ N} :
    y ∈ quotientPieces ℳ N hN g ↔ ∃ m ∈ ℳ g, Submodule.Quotient.mk m = y := by
  rw [quotientPieces_def]
  simp only [Submodule.mem_map, LinearMap.restrictScalars_apply, Submodule.mkQ_apply]

theorem mk_mem_quotientPieces (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) {g : Γ} {m : M} (hm : m ∈ ℳ g) :
    (Submodule.Quotient.mk m : M ⧸ N) ∈ quotientPieces ℳ N hN g :=
  (mem_quotientPieces_iff ℳ N hN).mpr ⟨m, hm, rfl⟩

/-- If `N ⊆ M` is a graded submodule, then `M ⧸ N` is the internal direct sum of the quotient
pieces `(M_g + N) / N`. -/
theorem isInternal_quotientPieces (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) :
    DirectSum.IsInternal (quotientPieces ℳ N hN) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hv0 g hg
    have hex : ∀ i : Γ, ∃ m : M, m ∈ ℳ i ∧
        (i ∈ s → Submodule.Quotient.mk m = v i) ∧ (i ∉ s → m = 0) := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨m, hm, hmk⟩ := (mem_quotientPieces_iff ℳ N hN).mp (hv i hi)
        exact ⟨m, hm, fun _ ↦ hmk, fun hnot ↦ absurd hi hnot⟩
      · exact ⟨0, Submodule.zero_mem _, fun hin ↦ absurd hin hi, fun _ ↦ rfl⟩
    choose m hm_deg hm_mk _ using hex
    have hsum_mem_N : ∑ i ∈ s, m i ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero (p := N), ← Submodule.mkQ_apply, map_sum]
      exact (Finset.sum_congr rfl fun i hi ↦ hm_mk i hi).trans hv0
    have hproj_mem_N : (DirectSum.decompose ℳ (∑ i ∈ s, m i) g : M) ∈ N :=
      isGradedSubmodule_def ℳ N |>.mp hN _ hsum_mem_N g
    have hproj_eq : (DirectSum.decompose ℳ (∑ i ∈ s, m i) g : M) = m g := by
      rw [coe_decompose_sum]
      have hterm : ∀ i ∈ s, (DirectSum.decompose ℳ (m i) g : M) = if i = g then m g else 0 := by
        intro i _
        split_ifs with hig
        · subst hig; exact DirectSum.decompose_of_mem_same ℳ (hm_deg i)
        · exact DirectSum.decompose_of_mem_ne ℳ (hm_deg i) hig
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s g,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hg hnot]
    rw [hproj_eq] at hproj_mem_N
    rw [← hm_mk g hg, Submodule.Quotient.mk_eq_zero]
    exact hproj_mem_N
  · rw [quotientPieces_def, ← Submodule.map_iSup,
      (DirectSum.Decomposition.isInternal ℳ).submodule_iSup_eq_top, Submodule.map_top,
      LinearMap.range_restrictScalars, Submodule.range_mkQ, Submodule.restrictScalars_top]

noncomputable instance instDecompositionQuotientPieces (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) :
    DirectSum.Decomposition (quotientPieces ℳ N hN) :=
  (isInternal_quotientPieces ℳ N hN).chooseDecomposition

@[simp] theorem decompose_quotientPieces_mk (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) (g : Γ) (m : M) :
    (DirectSum.decompose (quotientPieces ℳ N hN) (Submodule.Quotient.mk m) g : M ⧸ N) =
      Submodule.Quotient.mk (DirectSum.decompose ℳ m g : M) :=
  (DirectSum.map_decompose_shift ℳ (quotientPieces ℳ N hN) N.mkQ.toAddMonoidHom id
    Function.injective_id (fun _ _ hx ↦ mk_mem_quotientPieces ℳ N hN hx) g m).symm

/-- Canonical `k`-linear isomorphism `(M ⧸ N)_g ≃ₗ[k] M_g ⧸ (N ∩ M_g)` between the `g`-th graded
piece of `M ⧸ N` and the quotient of `ℳ g` by its intersection with `N`. -/
noncomputable def quotientPiecesEquiv (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) (g : Γ) :
    quotientPieces ℳ N hN g ≃ₗ[k] (ℳ g) ⧸ ((N.restrictScalars k).comap (ℳ g).subtype) := by
  let f : ℳ g →ₗ[k] M ⧸ N := (N.mkQ.restrictScalars k).comp (ℳ g).subtype
  have hker : (N.restrictScalars k).comap (ℳ g).subtype = LinearMap.ker f := by ext; simp [f]
  have hrange : LinearMap.range f = quotientPieces ℳ N hN g := by
    ext y
    simp only [f, LinearMap.mem_range, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.restrictScalars_apply, Submodule.mkQ_apply, mem_quotientPieces_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩, fun ⟨m, hm, hmk⟩ ↦ ⟨⟨m, hm⟩, hmk⟩⟩
  exact ((Submodule.quotEquivOfEq _ _ hker).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))).symm

@[simp] theorem coe_quotientPiecesEquiv_symm_mk (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) (g : Γ)
    (x : ℳ g) :
    ((quotientPiecesEquiv ℳ N hN g).symm (Submodule.Quotient.mk x) : M ⧸ N) =
      Submodule.Quotient.mk (x : M) := by rfl

@[simp] theorem quotientPiecesEquiv_mk (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) (g : Γ) (m : M) (hm : m ∈ ℳ g) :
    quotientPiecesEquiv ℳ N hN g ⟨Submodule.Quotient.mk m, mk_mem_quotientPieces ℳ N hN hm⟩ =
      Submodule.Quotient.mk ⟨m, hm⟩ := by
  apply (quotientPiecesEquiv ℳ N hN g).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  ext; rfl

/-- Canonical `k`-linear equivalence identifying the `g`-th piece of a graded submodule `N` with
`(N.restrictScalars k).comap (ℳ g).subtype` inside `ℳ g`. -/
def submodulePiecesEquivComap (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) (g : Γ) :
    submodulePieces ℳ N hN g ≃ₗ[k] (N.restrictScalars k).comap (ℳ g).subtype where
  toFun x := ⟨⟨x.1.1, (mem_submodulePieces_iff ℳ N hN).mp x.2⟩, x.1.2⟩
  invFun y := ⟨⟨y.1.1, y.2⟩, (mem_submodulePieces_iff ℳ N hN).mpr y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coe_submodulePiecesEquivComap_apply (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) (g : Γ)
    (x : submodulePieces ℳ N hN g) :
    (((submodulePiecesEquivComap ℳ N hN g x : (N.restrictScalars k).comap (ℳ g).subtype) :
      ℳ g) : M) = (x : M) := by rfl

end UnindexedModuleTower

section GroupGradedModuleTower

variable {k Γ R M : Type*} [CommRing k] [AddCommGroup Γ] [DecidableEq Γ] [CommRing R]
  [Algebra k R] [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

omit [IsScalarTower k R M] in
/-- Any `R`-submodule spanned by a set of homogeneous elements of `M` is a graded submodule. -/
theorem isGradedSubmodule_span (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] (S : Set M)
    (hS : ∀ s ∈ S, ∃ g : Γ, s ∈ ℳ g) : IsGradedSubmodule ℳ (Submodule.span R S) := by
  classical
  rw [isGradedSubmodule_def]
  intro n hn
  induction hn using Submodule.span_induction with
  | mem s hs =>
    intro g
    obtain ⟨h, hh⟩ := hS s hs
    by_cases hgh : h = g
    · subst hgh; rw [DirectSum.decompose_of_mem_same ℳ hh]; exact Submodule.subset_span hs
    · rw [DirectSum.decompose_of_mem_ne ℳ hh hgh]; exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ ihx ihy =>
    intro g
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact Submodule.add_mem _ (ihx g) (ihy g)
  | smul r x _ ihx =>
    intro g
    have hrx : r • x = ∑ p ∈ (DirectSum.decompose 𝒜 r).support,
        ∑ q ∈ (DirectSum.decompose ℳ x).support,
          (DirectSum.decompose 𝒜 r p : R) • (DirectSum.decompose ℳ x q : M) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 r, ← DirectSum.sum_support_decompose ℳ x]
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum
    rw [hrx, coe_decompose_sum]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rw [coe_decompose_sum]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    have hsmul_mem :
        (DirectSum.decompose 𝒜 r p : R) • (DirectSum.decompose ℳ x q : M) ∈ ℳ (p + q) :=
      SetLike.GradedSMul.smul_mem (DirectSum.decompose 𝒜 r p).2 (DirectSum.decompose ℳ x q).2
    by_cases hpq : p + q = g
    · subst hpq
      rw [DirectSum.decompose_of_mem_same ℳ hsmul_mem]
      exact Submodule.smul_mem _ _ (ihx q)
    · rw [DirectSum.decompose_of_mem_ne ℳ hsmul_mem hpq]; exact Submodule.zero_mem _

omit [IsScalarTower k R M] in
/-- Condition (1) ↔ Condition (3): an `R`-submodule `N` is generated over `R` by homogeneous
elements if and only if it is a graded submodule. -/
theorem exists_homogeneous_span_eq_iff_isGradedSubmodule (𝒜 : Γ → Submodule k R)
    [GradedAlgebra 𝒜] (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul 𝒜 ℳ] (N : Submodule R M) :
    (∃ S : Set M, (∀ s ∈ S, ∃ g : Γ, s ∈ ℳ g) ∧ Submodule.span R S = N) ↔
      IsGradedSubmodule ℳ N := by
  classical
  refine ⟨fun ⟨S, hS, hEq⟩ ↦ hEq ▸ isGradedSubmodule_span 𝒜 ℳ S hS, fun hN ↦ ?_⟩
  rw [isGradedSubmodule_def] at hN
  refine ⟨{m : M | m ∈ N ∧ ∃ g : Γ, m ∈ ℳ g}, fun _ hs ↦ hs.2, le_antisymm
    (Submodule.span_le.mpr fun _ hs ↦ hs.1) fun n hn ↦ ?_⟩
  rw [← DirectSum.sum_support_decompose ℳ n]
  exact Submodule.sum_mem _ fun g _ ↦
    Submodule.subset_span ⟨hN n hn g, g, (DirectSum.decompose ℳ n g).2⟩

/-- Combined three-way equivalence characterizing graded `R`-submodules `N ⊆ M`:
(1) generation by homogeneous elements,
(2) internal direct sum `N = ⨁_{g ∈ Γ} (N ∩ M_g)`, and
(3) membership of all homogeneous components in `N`. -/
theorem isGradedSubmodule_tfae_equiv (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (N : Submodule R M) :
    ((∃ S : Set M, (∀ s ∈ S, ∃ g : Γ, s ∈ ℳ g) ∧ Submodule.span R S = N) ↔
        DirectSum.IsInternal (fun g : Γ ↦ (ℳ g).comap (N.subtype.restrictScalars k))) ∧
      (DirectSum.IsInternal (fun g : Γ ↦ (ℳ g).comap (N.subtype.restrictScalars k)) ↔
        IsGradedSubmodule ℳ N) ∧
      ((∃ S : Set M, (∀ s ∈ S, ∃ g : Γ, s ∈ ℳ g) ∧ Submodule.span R S = N) ↔
        IsGradedSubmodule ℳ N) := by
  have h13 := exists_homogeneous_span_eq_iff_isGradedSubmodule 𝒜 ℳ N
  have h23 := isInternal_comap_subtype_iff_isGradedSubmodule (k := k) ℳ N
  exact ⟨h13.trans h23.symm, h23, h13⟩

instance instGradedSMulSubmodulePieces (𝒜 : Γ → Submodule k R) (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] (N : Submodule R M)
    (hN : IsGradedSubmodule ℳ N) : SetLike.GradedSMul 𝒜 (submodulePieces ℳ N hN) where
  smul_mem _ _ _ _ hr hx :=
    (mem_submodulePieces_iff ℳ N hN).mpr
      (SetLike.GradedSMul.smul_mem hr ((mem_submodulePieces_iff ℳ N hN).mp hx))

/-- The canonical inclusion `N.subtype : N →ₗ[R] M` of a graded submodule has degree `0`. -/
theorem isHomogeneous_submodule_subtype (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ]
    (N : Submodule R M) (hN : IsGradedSubmodule ℳ N) :
    TauCeti.LinearMap.IsHomogeneous N.subtype (submodulePieces ℳ N hN) ℳ 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro g x hx
  rw [mem_submodulePieces_iff] at hx
  simpa using hx

instance instGradedSMulQuotientPieces (𝒜 : Γ → Submodule k R) (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] (N : Submodule R M)
    (hN : IsGradedSubmodule ℳ N) : SetLike.GradedSMul 𝒜 (quotientPieces ℳ N hN) where
  smul_mem _ _ _ y hr hy := by
    obtain ⟨m, hm, rfl⟩ := (mem_quotientPieces_iff ℳ N hN).mp hy
    exact mk_mem_quotientPieces ℳ N hN (SetLike.GradedSMul.smul_mem hr hm)

/-- The canonical quotient projection `N.mkQ : M →ₗ[R] M ⧸ N` has degree `0`. -/
theorem isHomogeneous_mkQ (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] (N : Submodule R M)
    (hN : IsGradedSubmodule ℳ N) :
    TauCeti.LinearMap.IsHomogeneous N.mkQ ℳ (quotientPieces ℳ N hN) 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro g m hm
  simpa using mk_mem_quotientPieces ℳ N hN hm

omit [IsScalarTower k R M] in
private theorem decompose_smul_mem_span (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {I : Ideal R} (hI : I.IsHomogeneous 𝒜) {L : Submodule R M} (hL : IsGradedSubmodule ℳ L)
    {x : M} (hx : x ∈ I • L) (g : Γ) :
    (DirectSum.decompose ℳ x g : M) ∈
      Submodule.span k {y : M | ∃ (p q : Γ) (r : R) (m : M),
        p + q = g ∧ r ∈ I ∧ r ∈ 𝒜 p ∧ m ∈ L ∧ m ∈ ℳ q ∧ r • m = y} := by
  classical
  refine Submodule.smul_induction_on hx (fun r hr m hm ↦ ?_) (fun u v ihu ihv ↦ ?_)
  · have hrm : r • m = ∑ p ∈ (DirectSum.decompose 𝒜 r).support,
        ∑ q ∈ (DirectSum.decompose ℳ m).support,
          (DirectSum.decompose 𝒜 r p : R) • (DirectSum.decompose ℳ m q : M) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 r, ← DirectSum.sum_support_decompose ℳ m]
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum
    rw [hrm, coe_decompose_sum]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rw [coe_decompose_sum]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    have hsmul_deg :
        (DirectSum.decompose 𝒜 r p : R) • (DirectSum.decompose ℳ m q : M) ∈ ℳ (p + q) :=
      SetLike.GradedSMul.smul_mem (DirectSum.decompose 𝒜 r p).2 (DirectSum.decompose ℳ m q).2
    by_cases hpq : p + q = g
    · subst hpq
      rw [DirectSum.decompose_of_mem_same ℳ hsmul_deg]
      exact Submodule.subset_span ⟨p, q, _, _, rfl, hI p hr, (DirectSum.decompose 𝒜 r p).2,
        isGradedSubmodule_def ℳ L |>.mp hL m hm q, (DirectSum.decompose ℳ m q).2, rfl⟩
    · rw [DirectSum.decompose_of_mem_ne ℳ hsmul_deg hpq]
      exact Submodule.zero_mem _
  · rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact Submodule.add_mem _ ihu ihv

/-- If `I` is a homogeneous ideal of `R` and `L` is a graded `R`-submodule of `M`, then the `g`-th
homogeneous piece `(I • L) ∩ M_g` is spanned over `k` by products `r • m` with `r ∈ I ∩ 𝒜 p`,
`m ∈ L ∩ ℳ q`, and `p + q = g`. -/
theorem smul_inf_piece_eq_span (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] {I : Ideal R} (hI : I.IsHomogeneous 𝒜)
    {L : Submodule R M} (hL : IsGradedSubmodule ℳ L) (g : Γ) :
    (I • L).restrictScalars k ⊓ ℳ g =
      Submodule.span k {x : M | ∃ (p q : Γ) (r : R) (m : M),
        p + q = g ∧ r ∈ I ∧ r ∈ 𝒜 p ∧ m ∈ L ∧ m ∈ ℳ q ∧ r • m = x} := by
  apply le_antisymm
  · intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxIL, hxM⟩
    rw [← DirectSum.decompose_of_mem_same ℳ hxM]
    exact decompose_smul_mem_span 𝒜 ℳ hI hL hxIL g
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨p, q, r, m, rfl, hrI, hrA, hmL, hmM, rfl⟩
    exact Submodule.mem_inf.mpr
      ⟨Submodule.smul_mem_smul hrI hmL, SetLike.GradedSMul.smul_mem hrA hmM⟩

/-- The product `I • L` of a homogeneous ideal `I` and a graded submodule `L` is again a graded
submodule. -/
theorem isGradedSubmodule_smul (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜] (ℳ : Γ → Submodule k M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] {I : Ideal R} (hI : I.IsHomogeneous 𝒜)
    {L : Submodule R M} (hL : IsGradedSubmodule ℳ L) : IsGradedSubmodule ℳ (I • L) := by
  rw [isGradedSubmodule_def]
  intro x hx g
  have hmem := decompose_smul_mem_span 𝒜 ℳ hI hL hx g
  rw [← smul_inf_piece_eq_span 𝒜 ℳ hI hL g] at hmem
  exact hmem.1

/-- If `I ⊆ R` is a homogeneous ideal and `M` is a `Γ`-graded `R`-module, then `I • ⊤` (`IM`) is
a graded `R`-submodule of `M`. -/
theorem isGradedSubmodule_ideal_smul_top (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] {I : Ideal R}
    (hI : I.IsHomogeneous 𝒜) : IsGradedSubmodule ℳ (I • (⊤ : Submodule R M)) :=
  isGradedSubmodule_smul 𝒜 ℳ hI (isGradedSubmodule_top ℳ)

/-- Homogeneous piece description of `(I • ⊤) ∩ M_g` for a homogeneous ideal `I`. -/
theorem ideal_smul_top_inf_piece_eq_span (𝒜 : Γ → Submodule k R) [GradedAlgebra 𝒜]
    (ℳ : Γ → Submodule k M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] {I : Ideal R}
    (hI : I.IsHomogeneous 𝒜) (g : Γ) :
    (I • (⊤ : Submodule R M)).restrictScalars k ⊓ ℳ g =
      Submodule.span k {x : M | ∃ (p q : Γ) (r : R) (m : M),
        p + q = g ∧ r ∈ I ∧ r ∈ 𝒜 p ∧ m ∈ ℳ q ∧ r • m = x} := by
  rw [smul_inf_piece_eq_span 𝒜 ℳ hI (isGradedSubmodule_top ℳ) g]
  congr 1; ext; simp

end GroupGradedModuleTower

end GradedSubmodulesAndQuotients

/-! ### Graded Module Homomorphisms, Kernel, Image, and Degreewise Exactness -/

section GradedHomomorphisms

/-- An `R`-linear map `φ : M →ₗ[R] N` is homogeneous of degree `0` if and only if it maps `ℳ g`
into `𝒩 g` for every `g ∈ Γ`. -/
theorem isHomogeneous_zero_iff {k Γ R M N : Type*} [CommRing k] [AddCommGroup Γ] [CommRing R]
    [AddCommGroup M] [Module R M] [Module k M] [AddCommGroup N] [Module R N] [Module k N]
    {φ : M →ₗ[R] N} {ℳ : Γ → Submodule k M} {𝒩 : Γ → Submodule k N} :
    TauCeti.LinearMap.IsHomogeneous φ ℳ 𝒩 0 ↔ ∀ g : Γ, ∀ x ∈ ℳ g, φ x ∈ 𝒩 g := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  simp only [add_zero]

section HomomorphismPieces

variable {k Γ R L M N : Type*} [CommRing k] [AddCommGroup Γ] [CommRing R] [Algebra k R]
  [AddCommGroup L] [Module R L] [Module k L] [IsScalarTower k R L]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]

/-- Restriction of a degree-zero graded `R`-linear map `φ : M →ₗ[R] N` to the `g`-th `k`-linear
pieces `ℳ g →ₗ[k] 𝒩 g`. -/
def homogeneousPieceMap {ℳ : Γ → Submodule k M} {𝒩 : Γ → Submodule k N} (φ : M →ₗ[R] N)
    (hφ : TauCeti.LinearMap.IsHomogeneous φ ℳ 𝒩 0) (g : Γ) : ℳ g →ₗ[k] 𝒩 g :=
  ((φ.restrictScalars k).comp (ℳ g).subtype).codRestrict (𝒩 g) fun x ↦ by
    simpa using hφ.map_mem x.2

theorem homogeneousPieceMap_def {ℳ : Γ → Submodule k M} {𝒩 : Γ → Submodule k N} (φ : M →ₗ[R] N)
    (hφ : TauCeti.LinearMap.IsHomogeneous φ ℳ 𝒩 0) (g : Γ) :
    homogeneousPieceMap φ hφ g =
      ((φ.restrictScalars k).comp (ℳ g).subtype).codRestrict (𝒩 g) fun x ↦ by
        simpa using hφ.map_mem x.2 := by rfl

@[simp] theorem coe_homogeneousPieceMap_apply {ℳ : Γ → Submodule k M} {𝒩 : Γ → Submodule k N}
    (φ : M →ₗ[R] N) (hφ : TauCeti.LinearMap.IsHomogeneous φ ℳ 𝒩 0) (g : Γ) (x : ℳ g) :
    (homogeneousPieceMap φ hφ g x : N) = φ (x : M) := by rfl

section DecomposedHomomorphisms

variable [DecidableEq Γ]

omit [Algebra k R] [IsScalarTower k R M] [IsScalarTower k R N] in
/-- Degree-zero homogeneous linear maps commute with homogeneous decomposition projections. -/
theorem decompose_apply_of_isHomogeneous_zero {φ : M →ₗ[R] N} {ℳ : Γ → Submodule k M}
    [DirectSum.Decomposition ℳ] {𝒩 : Γ → Submodule k N} [DirectSum.Decomposition 𝒩]
    (hφ : TauCeti.LinearMap.IsHomogeneous φ ℳ 𝒩 0) (x : M) (g : Γ) :
    (DirectSum.decompose 𝒩 (φ x) g : N) = φ (DirectSum.decompose ℳ x g : M) :=
  (DirectSum.map_decompose_shift ℳ 𝒩 φ.toAddMonoidHom id Function.injective_id
    (fun _ _ hm ↦ by simpa using hφ.map_mem hm) g x).symm

omit [Algebra k R] [IsScalarTower k R M] [IsScalarTower k R N] in
/-- The kernel of a degree-zero graded `R`-linear homomorphism is a graded submodule. -/
theorem isGradedSubmodule_ker {φ : M →ₗ[R] N} {ℳ : Γ → Submodule k M} [DirectSum.Decomposition ℳ]
    {𝒩 : Γ → Submodule k N} [DirectSum.Decomposition 𝒩]
    (hφ : TauCeti.LinearMap.IsHomogeneous φ ℳ 𝒩 0) : IsGradedSubmodule ℳ (LinearMap.ker φ) := by
  rw [isGradedSubmodule_def]
  intro x hx g
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← decompose_apply_of_isHomogeneous_zero hφ x g, hx, DirectSum.decompose_zero,
    DirectSum.zero_apply, ZeroMemClass.coe_zero]

omit [Algebra k R] [IsScalarTower k R M] [IsScalarTower k R N] in
/-- The image (`LinearMap.range`) of a degree-zero graded `R`-linear homomorphism is a graded
submodule. -/
theorem isGradedSubmodule_range {φ : M →ₗ[R] N} {ℳ : Γ → Submodule k M}
    [DirectSum.Decomposition ℳ] {𝒩 : Γ → Submodule k N} [DirectSum.Decomposition 𝒩]
    (hφ : TauCeti.LinearMap.IsHomogeneous φ ℳ 𝒩 0) : IsGradedSubmodule 𝒩 (LinearMap.range φ) := by
  rw [isGradedSubmodule_def]
  rintro y ⟨x, rfl⟩ g
  rw [decompose_apply_of_isHomogeneous_zero hφ x g]
  exact LinearMap.mem_range_self φ (DirectSum.decompose ℳ x g : M)

omit [Algebra k R] [IsScalarTower k R M] [IsScalarTower k R N] in
/-- Homogeneous lifting along the image: every degree-`g` element in the image of a degree-zero
graded homomorphism `φ` lifts to a degree-`g` element of the source. -/
theorem exists_mem_piece_of_mem_range {φ : M →ₗ[R] N} {ℳ : Γ → Submodule k M}
    [DirectSum.Decomposition ℳ] {𝒩 : Γ → Submodule k N} [DirectSum.Decomposition 𝒩]
    (hφ : TauCeti.LinearMap.IsHomogeneous φ ℳ 𝒩 0) {g : Γ} {y : N}
    (hy_range : y ∈ LinearMap.range φ) (hy_deg : y ∈ 𝒩 g) : ∃ x ∈ ℳ g, φ x = y := by
  obtain ⟨x, rfl⟩ := hy_range
  refine ⟨(DirectSum.decompose ℳ x g : M), (DirectSum.decompose ℳ x g).2, ?_⟩
  rw [← decompose_apply_of_isHomogeneous_zero hφ x g, DirectSum.decompose_of_mem_same 𝒩 hy_deg]

/-- Composable degree-zero graded `R`-linear maps `φ : L →ₗ[R] M` and `ψ : M →ₗ[R] N` form an
exact sequence if and only if their restrictions `ℒ g →ₗ[k] ℳ g →ₗ[k] 𝒩 g` are exact in every
degree `g : Γ`. -/
theorem exact_iff_exact_homogeneousPieceMap {ℒ : Γ → Submodule k L} [DirectSum.Decomposition ℒ]
    {ℳ : Γ → Submodule k M} [DirectSum.Decomposition ℳ] {𝒩 : Γ → Submodule k N}
    [DirectSum.Decomposition 𝒩] {φ : L →ₗ[R] M} {ψ : M →ₗ[R] N}
    (hφ : TauCeti.LinearMap.IsHomogeneous φ ℒ ℳ 0)
    (hψ : TauCeti.LinearMap.IsHomogeneous ψ ℳ 𝒩 0) :
    Function.Exact φ ψ ↔
      ∀ g : Γ, Function.Exact (homogeneousPieceMap φ hφ g) (homogeneousPieceMap ψ hψ g) := by
  classical
  simp only [LinearMap.exact_iff, SetLike.ext_iff, LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hex g m
    refine ⟨fun hψm ↦ ?_,
      fun ⟨l, hl⟩ ↦ Subtype.ext ((hex (m : M)).mpr ⟨l.1, congrArg Subtype.val hl⟩)⟩
    have hm_range : (m : M) ∈ LinearMap.range φ :=
      (hex (m : M)).mp (by simpa using congrArg Subtype.val hψm)
    obtain ⟨l, hl_deg, hl_eq⟩ := exists_mem_piece_of_mem_range hφ hm_range m.2
    exact ⟨⟨l, hl_deg⟩, Subtype.ext hl_eq⟩
  · intro hpiece m
    constructor
    · intro hψm
      have hex_g : ∀ g : Γ, ∃ l : ℒ g,
          homogeneousPieceMap φ hφ g l = DirectSum.decompose ℳ m g := fun g ↦
        (hpiece g (DirectSum.decompose ℳ m g)).mp <| Subtype.ext <| by
          simp only [coe_homogeneousPieceMap_apply, ZeroMemClass.coe_zero]
          rw [← decompose_apply_of_isHomogeneous_zero hψ m g, hψm, DirectSum.decompose_zero,
            DirectSum.zero_apply, ZeroMemClass.coe_zero]
      choose l hl using hex_g
      refine ⟨∑ g ∈ (DirectSum.decompose ℳ m).support, (l g : L), ?_⟩
      rw [map_sum]
      exact (Finset.sum_congr rfl fun g _ ↦ congrArg Subtype.val (hl g)).trans
        (DirectSum.sum_support_decompose ℳ m)
    · rintro ⟨l, rfl⟩
      rw [← DirectSum.sum_support_decompose ℒ l, map_sum, map_sum]
      exact Finset.sum_eq_zero fun g _ ↦
        congrArg Subtype.val ((hpiece g _).mpr ⟨DirectSum.decompose ℒ l g, rfl⟩)

/-- A degree-zero graded `R`-linear map `φ : M →ₗ[R] N` is injective if and only if it is
injective on every homogeneous piece `ℳ g`. -/
theorem injective_iff_injective_homogeneousPieceMap {ℳ : Γ → Submodule k M}
    [DirectSum.Decomposition ℳ] {𝒩 : Γ → Submodule k N} [DirectSum.Decomposition 𝒩]
    {φ : M →ₗ[R] N} (hφ : TauCeti.LinearMap.IsHomogeneous φ ℳ 𝒩 0) :
    Function.Injective φ ↔ ∀ g : Γ, Function.Injective (homogeneousPieceMap φ hφ g) := by
  classical
  refine ⟨fun hinj g _ _ hxy ↦ Subtype.ext (hinj (by simpa using congrArg Subtype.val hxy)),
    fun hinj ↦ ?_⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  rw [← DirectSum.sum_support_decompose ℳ x]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  have hg : homogeneousPieceMap φ hφ g (DirectSum.decompose ℳ x g) = 0 := Subtype.ext <| by
    simp only [coe_homogeneousPieceMap_apply, ZeroMemClass.coe_zero]
    rw [← decompose_apply_of_isHomogeneous_zero hφ x g, hx, DirectSum.decompose_zero,
      DirectSum.zero_apply, ZeroMemClass.coe_zero]
  exact congrArg Subtype.val (hinj g (hg.trans (map_zero _).symm))

/-- A degree-zero graded `R`-linear map `φ : M →ₗ[R] N` is surjective if and only if it is
surjective on every homogeneous piece `ℳ g →ₗ[k] 𝒩 g`. -/
theorem surjective_iff_surjective_homogeneousPieceMap {ℳ : Γ → Submodule k M}
    [DirectSum.Decomposition ℳ] {𝒩 : Γ → Submodule k N} [DirectSum.Decomposition 𝒩]
    {φ : M →ₗ[R] N} (hφ : TauCeti.LinearMap.IsHomogeneous φ ℳ 𝒩 0) :
    Function.Surjective φ ↔ ∀ g : Γ, Function.Surjective (homogeneousPieceMap φ hφ g) := by
  classical
  constructor
  · intro hsurj g y
    obtain ⟨x, hx_deg, hx_eq⟩ := exists_mem_piece_of_mem_range hφ
      ⟨(hsurj y.1).choose, (hsurj y.1).choose_spec⟩ y.2
    exact ⟨⟨x, hx_deg⟩, Subtype.ext hx_eq⟩
  · intro hsurj y
    choose x hx using fun g ↦ hsurj g (DirectSum.decompose 𝒩 y g)
    refine ⟨∑ g ∈ (DirectSum.decompose 𝒩 y).support, (x g : M), ?_⟩
    rw [map_sum]
    exact (Finset.sum_congr rfl fun g _ ↦ congrArg Subtype.val (hx g)).trans
      (DirectSum.sum_support_decompose 𝒩 y)

end DecomposedHomomorphisms

end HomomorphismPieces

end GradedHomomorphisms

/-! ### Multigraded Infinite-Column Cox Polynomial Ring and Minor Homogeneity -/

section CoxPolynomialRing

/-- In any weighted polynomial ring `MvPolynomial σ k` with variable weights `w : σ → Γ`, every
monomial `monomial α c` is homogeneous of degree `Finsupp.weight w α`. -/
theorem monomial_mem_weightedHomogeneousSubmodule {k σ Γ : Type*} [CommSemiring k]
    [AddCommMonoid Γ] (w : σ → Γ) (α : σ →₀ ℕ) (c : k) :
    MvPolynomial.monomial α c ∈
      MvPolynomial.weightedHomogeneousSubmodule k w (Finsupp.weight w α) :=
  (MvPolynomial.mem_weightedHomogeneousSubmodule k w _ _).mpr
    (MvPolynomial.isWeightedHomogeneous_monomial w α c rfl)

/-- Index type of variables `x_{i, j}` in the infinite-column variable matrix with `1 ≤ i ≤ n_j`. -/
@[expose]
def CoxVar (n : ℕ → ℕ) : Type := {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ n p.2}

theorem coxVar_def (n : ℕ → ℕ) : CoxVar n = {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ n p.2} := rfl

instance instDecidableEqCoxVar (n : ℕ → ℕ) : DecidableEq (CoxVar n) := Subtype.instDecidableEq

/-- The polynomial ring `k[x_{i, j}]_{1 ≤ i ≤ n_j}` in infinitely many columns bounded by `n`. -/
abbrev CoxPolyRing (k : Type*) [CommSemiring k] (n : ℕ → ℕ) : Type _ :=
  MvPolynomial (CoxVar n) k

/-- Column multidegree weight assigning `e_j ∈ ℤ^(ℕ)` (`Finsupp.single j 1`) to `x_{i, j}`. -/
noncomputable def coxColWeight (n : ℕ → ℕ) : CoxVar n → (ℕ →₀ ℤ) :=
  fun v ↦ Finsupp.single v.1.2 1

theorem coxColWeight_def (n : ℕ → ℕ) : coxColWeight n = fun v ↦ Finsupp.single v.1.2 1 := by rfl

@[simp] theorem coxColWeight_apply (n : ℕ → ℕ) (v : CoxVar n) :
    coxColWeight n v = Finsupp.single v.1.2 1 := by rfl

/-- The `ℤ^(ℕ)`-multigrading on `CoxPolyRing k n` induced by `coxColWeight n`. -/
noncomputable def coxColGrading (k : Type*) [CommRing k] (n : ℕ → ℕ) :
    (ℕ →₀ ℤ) → Submodule k (CoxPolyRing k n) :=
  MvPolynomial.weightedHomogeneousSubmodule k (coxColWeight n)

theorem coxColGrading_def (k : Type*) [CommRing k] (n : ℕ → ℕ) :
    coxColGrading k n = MvPolynomial.weightedHomogeneousSubmodule k (coxColWeight n) := by rfl

@[simp] theorem mem_coxColGrading_iff {k : Type*} [CommRing k] {n : ℕ → ℕ} {d : ℕ →₀ ℤ}
    {f : CoxPolyRing k n} :
    f ∈ coxColGrading k n d ↔ f.IsWeightedHomogeneous (coxColWeight n) d := by
  rw [coxColGrading_def]
  exact MvPolynomial.mem_weightedHomogeneousSubmodule k (coxColWeight n) d f

noncomputable instance instDecompositionCoxColGrading (k : Type*) [CommRing k] (n : ℕ → ℕ) :
    DirectSum.Decomposition (coxColGrading k n) := by
  rw [coxColGrading_def]; exact MvPolynomial.weightedDecomposition k (coxColWeight n)

noncomputable instance instGradedAlgebraCoxColGrading (k : Type*) [CommRing k] (n : ℕ → ℕ) :
    GradedAlgebra (coxColGrading k n) := by
  rw [coxColGrading_def]; exact MvPolynomial.weightedGradedAlgebra k (coxColWeight n)

/-- Each variable `X v` of `CoxPolyRing k n` is homogeneous of column degree
`Finsupp.single v.1.2 1`. -/
theorem X_mem_coxColGrading (k : Type*) [CommRing k] (n : ℕ → ℕ) (v : CoxVar n) :
    MvPolynomial.X v ∈ coxColGrading k n (Finsupp.single v.1.2 1) := by
  rw [mem_coxColGrading_iff]
  simpa using MvPolynomial.isWeightedHomogeneous_X k (coxColWeight n) v

/-- Constants `C c` in `CoxPolyRing k n` are homogeneous of degree `0`. -/
theorem C_mem_coxColGrading (k : Type*) [CommRing k] (n : ℕ → ℕ) (c : k) :
    MvPolynomial.C c ∈ coxColGrading k n 0 := by
  rw [mem_coxColGrading_iff]
  exact MvPolynomial.isWeightedHomogeneous_C (coxColWeight n) c

/-- The `(i, j)` entry of the infinite variable matrix `X`, equal to `x_{i, j}` when
`1 ≤ i ≤ n j` and `0` beyond row `n j` (or for `i = 0`). -/
noncomputable def coxMatrixEntry (k : Type*) [CommSemiring k] (n : ℕ → ℕ) (i j : ℕ) :
    CoxPolyRing k n :=
  if h : 1 ≤ i ∧ i ≤ n j then MvPolynomial.X ⟨(i, j), h⟩ else 0

theorem coxMatrixEntry_def (k : Type*) [CommSemiring k] (n : ℕ → ℕ) (i j : ℕ) :
    coxMatrixEntry k n i j = if h : 1 ≤ i ∧ i ≤ n j then MvPolynomial.X ⟨(i, j), h⟩ else 0 := by
  rfl

@[simp] theorem coxMatrixEntry_of_bounds (k : Type*) [CommSemiring k] (n : ℕ → ℕ) {i j : ℕ}
    (h : 1 ≤ i ∧ i ≤ n j) : coxMatrixEntry k n i j = MvPolynomial.X ⟨(i, j), h⟩ := by
  simp [coxMatrixEntry_def, h]

@[simp] theorem coxMatrixEntry_of_not_bounds (k : Type*) [CommSemiring k] (n : ℕ → ℕ) {i j : ℕ}
    (h : ¬ (1 ≤ i ∧ i ≤ n j)) : coxMatrixEntry k n i j = 0 := by
  simp [coxMatrixEntry_def, h]

/-- Every matrix entry `coxMatrixEntry k n i j` (including zero entries outside `1 ≤ i ≤ n j`)
lies in `coxColGrading k n (Finsupp.single j 1)`. -/
theorem coxMatrixEntry_mem_coxColGrading (k : Type*) [CommRing k] (n : ℕ → ℕ) (i j : ℕ) :
    coxMatrixEntry k n i j ∈ coxColGrading k n (Finsupp.single j 1) := by
  by_cases h : 1 ≤ i ∧ i ≤ n j
  · rw [coxMatrixEntry_of_bounds k n h]; exact X_mem_coxColGrading k n ⟨(i, j), h⟩
  · rw [coxMatrixEntry_of_not_bounds k n h]; exact Submodule.zero_mem _

/-- The `r × r` minor of the Cox variable matrix `X` selected by row indices `rows : Fin r → ℕ`
and column indices `cols : Fin r → ℕ`. -/
noncomputable def coxMinor (k : Type*) [CommRing k] (n : ℕ → ℕ) {r : ℕ} (rows cols : Fin r → ℕ) :
    CoxPolyRing k n :=
  Matrix.det (Matrix.of fun a b : Fin r ↦ coxMatrixEntry k n (rows a) (cols b))

theorem coxMinor_def (k : Type*) [CommRing k] (n : ℕ → ℕ) {r : ℕ} (rows cols : Fin r → ℕ) :
    coxMinor k n rows cols =
      Matrix.det (Matrix.of fun a b : Fin r ↦ coxMatrixEntry k n (rows a) (cols b)) := by rfl

/-- Every `r × r` minor `coxMinor k n rows cols` is homogeneous of multidegree
`∑ b : Fin r, Finsupp.single (cols b) 1` in `coxColGrading k n`. -/
theorem coxMinor_mem_coxColGrading (k : Type*) [CommRing k] (n : ℕ → ℕ) {r : ℕ}
    (rows cols : Fin r → ℕ) :
    coxMinor k n rows cols ∈ coxColGrading k n (∑ b : Fin r, Finsupp.single (cols b) 1) := by
  rw [coxMinor_def, Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ ↦ ?_
  have hprod : (∏ b : Fin r, coxMatrixEntry k n (rows (σ b)) (cols b)) ∈
      coxColGrading k n (∑ b : Fin r, Finsupp.single (cols b) 1) := by
    rw [mem_coxColGrading_iff]
    refine MvPolynomial.IsWeightedHomogeneous.prod Finset.univ
      (fun b : Fin r ↦ coxMatrixEntry k n (rows (σ b)) (cols b))
      (fun b : Fin r ↦ Finsupp.single (cols b) 1) fun b _ ↦ ?_
    exact (mem_coxColGrading_iff).mp (coxMatrixEntry_mem_coxColGrading k n (rows (σ b)) (cols b))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
  · simpa [hsign] using hprod
  · simpa [hsign, Units.smul_def] using Submodule.neg_mem _ hprod

/-- When the selected column indices `cols : Fin r → ℕ` are distinct, every coordinate of the
multidegree of `coxMinor k n rows cols` lies in `{0, 1}`. -/
theorem coxMinor_degree_apply_eq_zero_or_one {r : ℕ} {cols : Fin r → ℕ}
    (hcols : Function.Injective cols) (j : ℕ) :
    (∑ b : Fin r, Finsupp.single (cols b) (1 : ℤ)) j = 0 ∨
      (∑ b : Fin r, Finsupp.single (cols b) (1 : ℤ)) j = 1 := by
  classical
  have hsum : (∑ b : Fin r, Finsupp.single (cols b) (1 : ℤ)) j =
      ∑ b : Fin r, Finsupp.single (cols b) (1 : ℤ) j :=
    map_sum (Finsupp.lapply (R := ℤ) (M := ℤ) j) _ _
  rw [hsum]
  by_cases hj : ∃ b : Fin r, cols b = j
  · obtain ⟨b₀, rfl⟩ := hj
    right
    have hterm : ∀ b ∈ (Finset.univ : Finset (Fin r)),
        Finsupp.single (cols b) (1 : ℤ) (cols b₀) = if b = b₀ then 1 else 0 := by
      intro b _
      split_ifs with hb
      · subst hb; simp
      · exact Finsupp.single_eq_of_ne (hcols.ne hb).symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Finset.univ b₀,
      ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_univ _) hnot]
  · left
    push Not at hj
    exact Finset.sum_eq_zero fun b _ ↦ Finsupp.single_eq_of_ne (hj b).symm

/-- Any ideal of `CoxPolyRing k n` generated by a set of minors of the variable matrix `X` is a
homogeneous (`ℤ^(ℕ)`-graded) ideal. -/
theorem isHomogeneous_span_coxMinor (k : Type*) [CommRing k] (n : ℕ → ℕ)
    (S : Set (CoxPolyRing k n))
    (hS : ∀ f ∈ S, ∃ (r : ℕ) (rows cols : Fin r → ℕ), f = coxMinor k n rows cols) :
    (Ideal.span S).IsHomogeneous (coxColGrading k n) := by
  refine Ideal.homogeneous_span (coxColGrading k n) S ?_
  intro f hf
  obtain ⟨r, rows, cols, rfl⟩ := hS f hf
  exact ⟨∑ b : Fin r, Finsupp.single (cols b) 1, coxMinor_mem_coxColGrading k n rows cols⟩

end CoxPolynomialRing

end Papers.arxiv_2304_06932
