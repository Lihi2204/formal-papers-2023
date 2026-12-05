module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Saiyu Wang, Hui Zhang, "The
   moment map for the variety of Leibniz algebras", arXiv:2301.13203,
   https://arxiv.org/abs/2301.13203, DOI: https://doi.org/10.1142/s0219199723500438. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.AlgebraVariety.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Metric Algebras, $\mathrm{GL}(n)$ Action, and Derivation Algebras

Formalization of the foundational carrier spaces and group/Lie-algebra actions from Section 3 of
Zhiqi Chen, Saiyu Wang, and Hui Zhang, *The moment map for the variety of Leibniz algebras*
(`arXiv:2301.13203v1`), proved in Lean with standard axioms.

## Main declarations

- `Cn`, `stdBasis`, `AlgSpace`, `algSpaceEquivBilin`, `algSpaceEquivAlgStruct`,
  `algSpaceEquivTensorHom`, `finrank_algSpace`, `leftMulOp`, `rightMulOp`:
  ambient space $\mathbb{C}^n$, space $V_n$ of bilinear algebra structures, structure-constant and
  tensor-hom equivalences, dimension $n^3$, and left/right multiplication operators
  $L_X^\mu, R_X^\mu$.
- `HermitianInnerProduct`, `stdHermitianInner`, `AreIsomorphic`, `AreIsometric`,
  `AreIsometricUpToScaling`: moduli space $\mathfrak{M}_n$ of Hermitian inner products on
  $\mathbb{C}^n$ and isomorphism, isometry, and isometry up to scaling of metric algebras.
- `instSMulGLAlgSpace`, `areIsomorphic_iff_exists_gl_smul`, `lieAct`, `IsAlgDerivation`,
  `derivationSubalgebra`, `lieAct_eq_zero_iff`:
  $\mathrm{GL}(n)$ and $\mathfrak{gl}(n)$ actions on $V_n$ and the derivation Lie subalgebra
  $\mathrm{Der}(\mu)$.

## Source correspondence

- `main.tex` (`\label{section3}`, lines 232--268):
  - `\label{isometryAndIsometryUpToScaling}`: `AreIsomorphic`, `AreIsometric`,
    `AreIsometricUpToScaling`.
  - `\label{Gaction}` and `\label{gaction}`: `gl_smul_algSpace_apply`,
    `areIsomorphic_iff_exists_gl_smul`, `lieAct`, `derivationSubalgebra`, `lieAct_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct

namespace Papers.arxiv_2301_13203

noncomputable section

/-! ### 1. Ambient Space, Algebra Structures, and Multiplication Operators -/

/-- The standard $n$-dimensional complex Hilbert space $\mathbb{C}^n$, modeled as
`EuclideanSpace ℂ (Fin n)`. -/
abbrev Cn (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

/-- Scoped Lie ring structure $[A, B] = AB - BA$ on $\mathfrak{gl}(n, \mathbb{C}) =
\mathrm{End}_{\mathbb{C}}(\mathbb{C}^n)$. -/
scoped instance instLieRingEndCn {n : ℕ} : LieRing (Module.End ℂ (Cn n)) :=
  LieRing.ofAssociativeRing

/-- Scoped $\mathbb{C}$-Lie algebra structure on $\mathfrak{gl}(n, \mathbb{C}) =
\mathrm{End}_{\mathbb{C}}(\mathbb{C}^n)$. -/
scoped instance instLieAlgebraEndCn {n : ℕ} : LieAlgebra ℂ (Module.End ℂ (Cn n)) :=
  LieAlgebra.ofAssociativeAlgebra

/-- The canonical orthonormal basis $\{e_1, \dots, e_n\}$ of $\mathbb{C}^n$. -/
def stdBasis (n : ℕ) : OrthonormalBasis (Fin n) ℂ (Cn n) :=
  EuclideanSpace.basisFun (Fin n) ℂ

/-- The complex vector space $V_n = (\mathbb{C}^n)^* \otimes (\mathbb{C}^n)^* \otimes \mathbb{C}^n$
of all $\mathbb{C}$-bilinear multiplications on $\mathbb{C}^n$. -/
structure AlgSpace (n : ℕ) where
  /-- The underlying $\mathbb{C}$-bilinear multiplication map $\mu : \mathbb{C}^n \times
  \mathbb{C}^n \to \mathbb{C}^n$. -/
  toBilin : Cn n →ₗ[ℂ] Cn n →ₗ[ℂ] Cn n

section AlgSpaceBasic

variable {n : ℕ}

/-- Coercion of an algebra structure $\mu \in V_n$ to a binary operation on $\mathbb{C}^n$. -/
instance instCoeFunAlgSpace : CoeFun (AlgSpace n) (fun _ ↦ Cn n → Cn n → Cn n) where
  coe μ x y := μ.toBilin x y

theorem AlgSpace.coe_apply (μ : AlgSpace n) (x y : Cn n) : μ x y = μ.toBilin x y := rfl

@[simp, grind =]
theorem AlgSpace.mk_apply (B : Cn n →ₗ[ℂ] Cn n →ₗ[ℂ] Cn n) (x y : Cn n) :
    (AlgSpace.mk B) x y = B x y := rfl

/-- Two algebra structures in $V_n$ are equal if and only if they agree on all pairs of vectors. -/
@[ext]
theorem AlgSpace.ext {μ ν : AlgSpace n} (h : ∀ x y : Cn n, μ x y = ν x y) : μ = ν := by
  cases μ; cases ν
  congr 1
  exact LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ h x y

/-- Zero algebra structure (trivial multiplication) on $\mathbb{C}^n$. -/
instance instZeroAlgSpace : Zero (AlgSpace n) := ⟨⟨0⟩⟩

/-- Pointwise addition of bilinear algebra structures on $\mathbb{C}^n$. -/
instance instAddAlgSpace : Add (AlgSpace n) := ⟨fun μ ν ↦ ⟨μ.toBilin + ν.toBilin⟩⟩

/-- Pointwise negation of bilinear algebra structures on $\mathbb{C}^n$. -/
instance instNegAlgSpace : Neg (AlgSpace n) := ⟨fun μ ↦ ⟨-μ.toBilin⟩⟩

/-- Pointwise subtraction of bilinear algebra structures on $\mathbb{C}^n$. -/
instance instSubAlgSpace : Sub (AlgSpace n) := ⟨fun μ ν ↦ ⟨μ.toBilin - ν.toBilin⟩⟩

/-- Natural-number scalar multiplication on $V_n$. -/
instance instNSMulAlgSpace : SMul ℕ (AlgSpace n) := ⟨fun k μ ↦ ⟨k • μ.toBilin⟩⟩

/-- Integer scalar multiplication on $V_n$. -/
instance instZSMulAlgSpace : SMul ℤ (AlgSpace n) := ⟨fun k μ ↦ ⟨k • μ.toBilin⟩⟩

/-- Complex scalar multiplication on $V_n$. -/
instance instSMulComplexAlgSpace : SMul ℂ (AlgSpace n) := ⟨fun c μ ↦ ⟨c • μ.toBilin⟩⟩

@[simp, grind =]
theorem AlgSpace.zero_apply (x y : Cn n) : (0 : AlgSpace n) x y = 0 := rfl

@[simp, grind =]
theorem AlgSpace.add_apply (μ ν : AlgSpace n) (x y : Cn n) : (μ + ν) x y = μ x y + ν x y := rfl

@[simp, grind =]
theorem AlgSpace.neg_apply (μ : AlgSpace n) (x y : Cn n) : (-μ) x y = -μ x y := rfl

@[simp, grind =]
theorem AlgSpace.sub_apply (μ ν : AlgSpace n) (x y : Cn n) : (μ - ν) x y = μ x y - ν x y := rfl

@[simp, grind =]
theorem AlgSpace.smul_complex_apply (c : ℂ) (μ : AlgSpace n) (x y : Cn n) :
    (c • μ) x y = c • μ x y := rfl

/-- Additive commutative group structure on $V_n$. -/
instance instAddCommGroupAlgSpace : AddCommGroup (AlgSpace n) :=
  Function.Injective.addCommGroup AlgSpace.toBilin
    (fun μ ν h ↦ by cases μ; cases ν; cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex vector space structure on $V_n$ (which automatically induces `Module ℝ (AlgSpace n)` and
`IsScalarTower ℝ ℂ (AlgSpace n)`). -/
instance instModuleComplexAlgSpace : Module ℂ (AlgSpace n) :=
  Function.Injective.module ℂ
    { toFun := AlgSpace.toBilin, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun μ ν h ↦ by cases μ; cases ν; cases h; rfl) (fun _ _ ↦ rfl)

@[simp, grind =]
theorem AlgSpace.smul_real_apply (r : ℝ) (μ : AlgSpace n) (x y : Cn n) :
    (r • μ) x y = r • μ x y := rfl

@[simp, grind =]
theorem AlgSpace.smul_units_apply (c : ℂˣ) (μ : AlgSpace n) (x y : Cn n) :
    (c • μ) x y = (c : ℂ) • μ x y := rfl

@[simp, grind =]
theorem AlgSpace.sum_apply {ι : Type*} (s : Finset ι) (f : ι → AlgSpace n) (x y : Cn n) :
    (∑ i ∈ s, f i) x y = ∑ i ∈ s, f i x y := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[grind =]
theorem AlgSpace.map_zero_left (μ : AlgSpace n) (y : Cn n) : μ 0 y = 0 :=
  congrArg (fun f : Cn n →ₗ[ℂ] Cn n ↦ f y) (map_zero μ.toBilin)

@[simp, grind =]
theorem AlgSpace.map_zero_right (μ : AlgSpace n) (x : Cn n) : μ x 0 = 0 :=
  map_zero (μ.toBilin x)

@[grind =]
theorem AlgSpace.map_add_left (μ : AlgSpace n) (x₁ x₂ y : Cn n) :
    μ (x₁ + x₂) y = μ x₁ y + μ x₂ y :=
  congrArg (fun f : Cn n →ₗ[ℂ] Cn n ↦ f y) (map_add μ.toBilin x₁ x₂)

@[simp, grind =]
theorem AlgSpace.map_add_right (μ : AlgSpace n) (x y₁ y₂ : Cn n) :
    μ x (y₁ + y₂) = μ x y₁ + μ x y₂ :=
  map_add (μ.toBilin x) y₁ y₂

@[grind =]
theorem AlgSpace.map_sub_left (μ : AlgSpace n) (x₁ x₂ y : Cn n) :
    μ (x₁ - x₂) y = μ x₁ y - μ x₂ y :=
  congrArg (fun f : Cn n →ₗ[ℂ] Cn n ↦ f y) (map_sub μ.toBilin x₁ x₂)

@[simp, grind =]
theorem AlgSpace.map_sub_right (μ : AlgSpace n) (x y₁ y₂ : Cn n) :
    μ x (y₁ - y₂) = μ x y₁ - μ x y₂ :=
  map_sub (μ.toBilin x) y₁ y₂

@[grind =]
theorem AlgSpace.map_neg_left (μ : AlgSpace n) (x y : Cn n) : μ (-x) y = -μ x y :=
  congrArg (fun f : Cn n →ₗ[ℂ] Cn n ↦ f y) (map_neg μ.toBilin x)

@[simp, grind =]
theorem AlgSpace.map_neg_right (μ : AlgSpace n) (x y : Cn n) : μ x (-y) = -μ x y :=
  map_neg (μ.toBilin x) y

@[grind =]
theorem AlgSpace.map_smul_left (μ : AlgSpace n) (c : ℂ) (x y : Cn n) :
    μ (c • x) y = c • μ x y :=
  congrArg (fun f : Cn n →ₗ[ℂ] Cn n ↦ f y) (map_smul μ.toBilin c x)

@[grind =]
theorem AlgSpace.map_smul_right (μ : AlgSpace n) (c : ℂ) (x y : Cn n) :
    μ x (c • y) = c • μ x y :=
  map_smul (μ.toBilin x) c y

variable (n) in
/-- Canonical $\mathbb{C}$-linear equivalence between `AlgSpace n` and $\mathbb{C}$-bilinear maps on
$\mathbb{C}^n$. -/
def algSpaceEquivBilin : AlgSpace n ≃ₗ[ℂ] (Cn n →ₗ[ℂ] Cn n →ₗ[ℂ] Cn n) where
  toFun := AlgSpace.toBilin
  invFun := AlgSpace.mk
  left_inv μ := by cases μ; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem algSpaceEquivBilin_apply (μ : AlgSpace n) :
    algSpaceEquivBilin n μ = μ.toBilin := rfl

@[simp, grind =]
theorem algSpaceEquivBilin_symm_apply (B : Cn n →ₗ[ℂ] Cn n →ₗ[ℂ] Cn n) :
    (algSpaceEquivBilin n).symm B = ⟨B⟩ := rfl

variable (n) in
/-- Canonical $\mathbb{C}$-linear equivalence between `AlgSpace n` and structure-constant tensors
`AlgebraVariety.AlgStruct ℂ n` via `WithLp.linearEquiv 2 ℂ (Fin n → ℂ)`. -/
def algSpaceEquivAlgStruct : AlgSpace n ≃ₗ[ℂ] AlgebraVariety.AlgStruct ℂ n :=
  let e : Cn n ≃ₗ[ℂ] (Fin n → ℂ) := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)
  (algSpaceEquivBilin n).trans
    ((e.arrowCongr (e.arrowCongr e)).trans (AlgebraVariety.algStructEquivBilinMap ℂ n).symm)

@[simp, grind =]
theorem algSpaceEquivAlgStruct_apply (μ : AlgSpace n) (p : Fin n × Fin n × Fin n) :
    algSpaceEquivAlgStruct n μ p =
      (μ (stdBasis n p.1) (stdBasis n p.2.1)).ofLp p.2.2 := by
  have he (i : Fin n) :
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm (Pi.single i (1 : ℂ)) = stdBasis n i := by
    ext j
    simp [stdBasis, EuclideanSpace.basisFun_apply, WithLp.linearEquiv_symm_apply]
  change ((μ.toBilin ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm (Pi.single p.1 1)))
      ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm (Pi.single p.2.1 1))).ofLp p.2.2 =
    (μ (stdBasis n p.1) (stdBasis n p.2.1)).ofLp p.2.2
  rw [he p.1, he p.2.1]

@[simp, grind =]
theorem algSpaceEquivAlgStruct_symm_apply (c : AlgebraVariety.AlgStruct ℂ n) (x y : Cn n)
    (k : Fin n) :
    ((algSpaceEquivAlgStruct n).symm c x y).ofLp k =
      ∑ i : Fin n, ∑ j : Fin n, x.ofLp i * y.ofLp j * c (i, j, k) :=
  rfl

variable (n) in
/-- Canonical $\mathbb{C}$-linear equivalence between `AlgSpace n` and
$(\mathbb{C}^n \otimes_{\mathbb{C}} \mathbb{C}^n) \to_{\mathbb{C}} \mathbb{C}^n$. -/
def algSpaceEquivTensorHom : AlgSpace n ≃ₗ[ℂ] ((Cn n ⊗[ℂ] Cn n) →ₗ[ℂ] Cn n) :=
  (algSpaceEquivBilin n).trans (TensorProduct.lift.equiv (RingHom.id ℂ) (Cn n) (Cn n) (Cn n))

@[simp, grind =]
theorem algSpaceEquivTensorHom_apply_tmul (μ : AlgSpace n) (x y : Cn n) :
    algSpaceEquivTensorHom n μ (x ⊗ₜ[ℂ] y) = μ x y := rfl

@[simp, grind =]
theorem algSpaceEquivTensorHom_symm_apply (f : (Cn n ⊗[ℂ] Cn n) →ₗ[ℂ] Cn n) (x y : Cn n) :
    (algSpaceEquivTensorHom n).symm f x y = f (x ⊗ₜ[ℂ] y) := rfl

/-- $V_n$ is finite-dimensional over $\mathbb{C}$. -/
instance instFiniteDimensionalComplexAlgSpace : FiniteDimensional ℂ (AlgSpace n) :=
  Module.Finite.equiv (algSpaceEquivAlgStruct n).symm

/-- $V_n$ is finite-dimensional over $\mathbb{R}$. -/
instance instFiniteDimensionalRealAlgSpace : FiniteDimensional ℝ (AlgSpace n) :=
  Module.Finite.trans ℂ (AlgSpace n)

/-- The complex dimension of $V_n$ is $n^3$. -/
theorem finrank_algSpace (n : ℕ) : Module.finrank ℂ (AlgSpace n) = n ^ 3 := by
  rw [(algSpaceEquivAlgStruct n).finrank_eq, AlgebraVariety.finrank_algStruct]

/-- The left multiplication operator $L_x^\mu : \mathbb{C}^n \to \mathbb{C}^n$,
$y \mapsto \mu(x,y)$. -/
def leftMulOp (μ : AlgSpace n) (x : Cn n) : Module.End ℂ (Cn n) :=
  μ.toBilin x

/-- The right multiplication operator $R_x^\mu : \mathbb{C}^n \to \mathbb{C}^n$,
$y \mapsto \mu(y,x)$. -/
def rightMulOp (μ : AlgSpace n) (x : Cn n) : Module.End ℂ (Cn n) :=
  μ.toBilin.flip x

@[simp, grind =]
theorem leftMulOp_apply (μ : AlgSpace n) (x y : Cn n) : leftMulOp μ x y = μ x y := rfl

@[simp, grind =]
theorem rightMulOp_apply (μ : AlgSpace n) (x y : Cn n) : rightMulOp μ x y = μ y x := rfl

/-- Left multiplication $x \mapsto L_x^\mu$ bundled as a $\mathbb{C}$-linear map in both $\mu$ and
$x$. -/
def leftMulBilin : AlgSpace n →ₗ[ℂ] Cn n →ₗ[ℂ] Module.End ℂ (Cn n) where
  toFun μ := μ.toBilin
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Right multiplication $x \mapsto R_x^\mu$ bundled as a $\mathbb{C}$-linear map in both $\mu$ and
$x$. -/
def rightMulBilin : AlgSpace n →ₗ[ℂ] Cn n →ₗ[ℂ] Module.End ℂ (Cn n) where
  toFun μ := μ.toBilin.flip
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem leftMulBilin_apply (μ : AlgSpace n) (x : Cn n) : leftMulBilin μ x = leftMulOp μ x := rfl

@[simp, grind =]
theorem rightMulBilin_apply (μ : AlgSpace n) (x : Cn n) : rightMulBilin μ x = rightMulOp μ x := rfl

@[simp, grind =]
theorem leftMulOp_zero_left (x : Cn n) : leftMulOp (0 : AlgSpace n) x = 0 := rfl

@[simp, grind =]
theorem rightMulOp_zero_left (x : Cn n) : rightMulOp (0 : AlgSpace n) x = 0 := rfl

@[simp, grind =]
theorem leftMulOp_zero_right (μ : AlgSpace n) : leftMulOp μ 0 = 0 := map_zero μ.toBilin

@[simp, grind =]
theorem rightMulOp_zero_right (μ : AlgSpace n) : rightMulOp μ 0 = 0 := map_zero μ.toBilin.flip

@[simp, grind =]
theorem leftMulOp_add_right (μ : AlgSpace n) (x y : Cn n) :
    leftMulOp μ (x + y) = leftMulOp μ x + leftMulOp μ y :=
  map_add μ.toBilin x y

@[simp, grind =]
theorem rightMulOp_add_right (μ : AlgSpace n) (x y : Cn n) :
    rightMulOp μ (x + y) = rightMulOp μ x + rightMulOp μ y :=
  map_add μ.toBilin.flip x y

@[simp, grind =]
theorem leftMulOp_smul_right (μ : AlgSpace n) (c : ℂ) (x : Cn n) :
    leftMulOp μ (c • x) = c • leftMulOp μ x :=
  map_smul μ.toBilin c x

@[simp, grind =]
theorem rightMulOp_smul_right (μ : AlgSpace n) (c : ℂ) (x : Cn n) :
    rightMulOp μ (c • x) = c • rightMulOp μ x :=
  map_smul μ.toBilin.flip c x

@[simp, grind =]
theorem leftMulOp_smul_left (c : ℂ) (μ : AlgSpace n) (x : Cn n) :
    leftMulOp (c • μ) x = c • leftMulOp μ x := rfl

@[simp, grind =]
theorem rightMulOp_smul_left (c : ℂ) (μ : AlgSpace n) (x : Cn n) :
    rightMulOp (c • μ) x = c • rightMulOp μ x := rfl

end AlgSpaceBasic

/-! ### 2. Metric Algebras, $\mathrm{GL}(n)$ and $\mathfrak{gl}(n)$ Actions, and Varying Metrics -/

/-- The moduli space $\mathfrak{M}_n$ of Hermitian inner products on $\mathbb{C}^n$, following the
sesquilinear convention conjugate-linear in the first argument and $\mathbb{C}$-linear in the second
argument. -/
structure HermitianInnerProduct (n : ℕ) where
  /-- Underlying sesquilinear form on $\mathbb{C}^n$. -/
  form : Cn n →ₗ⋆[ℂ] Cn n →ₗ[ℂ] ℂ
  /-- Conjugate symmetry $\overline{\langle x, y \rangle} = \langle y, x \rangle$. -/
  conj_symm : ∀ x y : Cn n, star (form x y) = form y x
  /-- Strict positive definiteness $\mathrm{Re}\,\langle x, x \rangle > 0$ for $x \neq 0$. -/
  pos_def : ∀ x : Cn n, x ≠ 0 → 0 < (form x x).re

section MetricAlgebrasAndActions

variable {n : ℕ}

/-- Two Hermitian inner products are equal iff their sesquilinear forms agree pointwise. -/
@[ext]
theorem HermitianInnerProduct.ext {h₁ h₂ : HermitianInnerProduct n}
    (H : ∀ x y : Cn n, h₁.form x y = h₂.form x y) : h₁ = h₂ := by
  cases h₁; cases h₂
  congr 1
  exact LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ H x y

/-- The standard Hermitian inner product $\langle x, y \rangle = \sum_i \overline{x_i} y_i$ on
$\mathbb{C}^n$. -/
def stdHermitianInner (n : ℕ) : HermitianInnerProduct n where
  form := innerₛₗ ℂ
  conj_symm x y := inner_conj_symm y x
  pos_def x hx := by
    have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rwa [← inner_self_eq_norm_sq (𝕜 := ℂ) x] at hpos

@[simp, grind =]
theorem stdHermitianInner_form_apply (x y : Cn n) :
    (stdHermitianInner n).form x y = ⟪x, y⟫_ℂ := rfl

/-- Two complex algebras $(\mathbb{C}^n, \mu_1)$ and $(\mathbb{C}^n, \mu_2)$ are isomorphic if there
exists a $\mathbb{C}$-linear isomorphism $\varphi : \mathbb{C}^n \simeq_{\mathbb{C}} \mathbb{C}^n$
satisfying $\varphi(\mu_1(x,y)) = \mu_2(\varphi(x), \varphi(y))$. -/
def AreIsomorphic (μ₁ μ₂ : AlgSpace n) : Prop :=
  ∃ φ : Cn n ≃ₗ[ℂ] Cn n, ∀ x y : Cn n, φ (μ₁ x y) = μ₂ (φ x) (φ y)

theorem areIsomorphic_def (μ₁ μ₂ : AlgSpace n) :
    AreIsomorphic μ₁ μ₂ ↔ ∃ φ : Cn n ≃ₗ[ℂ] Cn n, ∀ x y : Cn n, φ (μ₁ x y) = μ₂ (φ x) (φ y) :=
  Iff.rfl

/-- Two metric algebras $(\mu_1, h_1)$ and $(\mu_2, h_2)$ are isometric if there exists an algebra
isomorphism $\varphi : \mathbb{C}^n \simeq_{\mathbb{C}} \mathbb{C}^n$ from $\mu_1$ to $\mu_2$ such
that $h_1(x, y) = h_2(\varphi(x), \varphi(y))$ for all $x, y \in \mathbb{C}^n$. -/
def AreIsometric (μ₁ : AlgSpace n) (h₁ : HermitianInnerProduct n)
    (μ₂ : AlgSpace n) (h₂ : HermitianInnerProduct n) : Prop :=
  ∃ φ : Cn n ≃ₗ[ℂ] Cn n,
    (∀ x y : Cn n, φ (μ₁ x y) = μ₂ (φ x) (φ y)) ∧
      (∀ x y : Cn n, h₁.form x y = h₂.form (φ x) (φ y))

theorem areIsometric_def (μ₁ : AlgSpace n) (h₁ : HermitianInnerProduct n)
    (μ₂ : AlgSpace n) (h₂ : HermitianInnerProduct n) :
    AreIsometric μ₁ h₁ μ₂ h₂ ↔
      ∃ φ : Cn n ≃ₗ[ℂ] Cn n,
        (∀ x y : Cn n, φ (μ₁ x y) = μ₂ (φ x) (φ y)) ∧
          (∀ x y : Cn n, h₁.form x y = h₂.form (φ x) (φ y)) :=
  Iff.rfl

/-- Two metric algebras $(\mu_1, h_1)$ and $(\mu_2, h_2)$ are isometric up to scaling if there exist
an algebra isomorphism $\varphi$ from $\mu_1$ to $\mu_2$ and a scalar $c > 0$ such that
$h_1(x, y) = c\, h_2(\varphi(x), \varphi(y))$ for all $x, y \in \mathbb{C}^n$. -/
def AreIsometricUpToScaling (μ₁ : AlgSpace n) (h₁ : HermitianInnerProduct n)
    (μ₂ : AlgSpace n) (h₂ : HermitianInnerProduct n) : Prop :=
  ∃ (φ : Cn n ≃ₗ[ℂ] Cn n) (c : ℝ),
    0 < c ∧
      (∀ x y : Cn n, φ (μ₁ x y) = μ₂ (φ x) (φ y)) ∧
      (∀ x y : Cn n, h₁.form x y = (c : ℂ) * h₂.form (φ x) (φ y))

theorem areIsometricUpToScaling_def (μ₁ : AlgSpace n) (h₁ : HermitianInnerProduct n)
    (μ₂ : AlgSpace n) (h₂ : HermitianInnerProduct n) :
    AreIsometricUpToScaling μ₁ h₁ μ₂ h₂ ↔
      ∃ (φ : Cn n ≃ₗ[ℂ] Cn n) (c : ℝ),
        0 < c ∧
          (∀ x y : Cn n, φ (μ₁ x y) = μ₂ (φ x) (φ y)) ∧
          (∀ x y : Cn n, h₁.form x y = (c : ℂ) * h₂.form (φ x) (φ y)) :=
  Iff.rfl

theorem gl_inv_apply_apply (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) (x : Cn n) :
    g.toLinearEquiv.symm (g.toLinearEquiv x) = x :=
  g.toLinearEquiv.symm_apply_apply x

theorem gl_apply_inv_apply (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) (x : Cn n) :
    g.toLinearEquiv (g.toLinearEquiv.symm x) = x :=
  g.toLinearEquiv.apply_symm_apply x

/-- Natural change-of-basis action $(g \cdot \mu)(X, Y) = g(\mu(g^{-1}X, g^{-1}Y))$ of
$\mathrm{GL}(n, \mathbb{C})$ on $V_n$. -/
instance instSMulGLAlgSpace : SMul (LinearMap.GeneralLinearGroup ℂ (Cn n)) (AlgSpace n) where
  smul g μ :=
    ⟨LinearMap.mk₂ ℂ
      (fun x y ↦ g.toLinearEquiv (μ (g.toLinearEquiv.symm x) (g.toLinearEquiv.symm y)))
      (fun x₁ x₂ y ↦ by simp)
      (fun c x y ↦ by simp)
      (fun x y₁ y₂ ↦ by simp)
      (fun c x y ↦ by simp)⟩

@[simp, grind =]
theorem gl_smul_algSpace_apply (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) (μ : AlgSpace n)
    (x y : Cn n) :
    (g • μ) x y = g.toLinearEquiv (μ (g.toLinearEquiv.symm x) (g.toLinearEquiv.symm y)) :=
  rfl

/-- Multiplication action of $\mathrm{GL}(n, \mathbb{C})$ on $V_n$. -/
instance instMulActionGLAlgSpace :
    MulAction (LinearMap.GeneralLinearGroup ℂ (Cn n)) (AlgSpace n) where
  one_smul μ := AlgSpace.ext fun x y ↦ by
    change (1 : LinearMap.GeneralLinearGroup ℂ (Cn n)).toLinearEquiv
        (μ ((1 : LinearMap.GeneralLinearGroup ℂ (Cn n)).toLinearEquiv.symm x)
          ((1 : LinearMap.GeneralLinearGroup ℂ (Cn n)).toLinearEquiv.symm y)) = μ x y
    rfl
  mul_smul g₁ g₂ μ := AlgSpace.ext fun x y ↦ by
    change (g₁ * g₂).toLinearEquiv (μ ((g₁ * g₂).toLinearEquiv.symm x)
        ((g₁ * g₂).toLinearEquiv.symm y)) =
      g₁.toLinearEquiv (g₂.toLinearEquiv (μ (g₂.toLinearEquiv.symm (g₁.toLinearEquiv.symm x))
        (g₂.toLinearEquiv.symm (g₁.toLinearEquiv.symm y))))
    rfl

/-- Distributive linear action of $\mathrm{GL}(n, \mathbb{C})$ on $V_n$. -/
instance instDistribMulActionGLAlgSpace :
    DistribMulAction (LinearMap.GeneralLinearGroup ℂ (Cn n)) (AlgSpace n) where
  smul_zero g := AlgSpace.ext fun x y ↦ by simp
  smul_add g μ ν := AlgSpace.ext fun x y ↦ by simp

/-- The $\mathrm{GL}(n, \mathbb{C})$ action on $V_n$ commutes with complex scalar multiplication,
inducing the canonical projective action on $\mathbb{P}V_n$. -/
instance instSMulCommClassGLComplexAlgSpace :
    SMulCommClass (LinearMap.GeneralLinearGroup ℂ (Cn n)) ℂ (AlgSpace n) where
  smul_comm g c μ := AlgSpace.ext fun x y ↦ by simp

/-- The $\mathrm{GL}(n, \mathbb{C})$ action on $V_n$ commutes with real scalar multiplication. -/
instance instSMulCommClassGLRealAlgSpace :
    SMulCommClass (LinearMap.GeneralLinearGroup ℂ (Cn n)) ℝ (AlgSpace n) where
  smul_comm g r μ := AlgSpace.ext fun x y ↦ by
    change g.toLinearEquiv (((r : ℂ) • μ) (g.toLinearEquiv.symm x) (g.toLinearEquiv.symm y)) =
      (r : ℂ) • (g • μ) x y
    simp

/-- Two algebras $\mu, \nu \in V_n$ are isomorphic if and only if $\nu$ lies in the
$\mathrm{GL}(n, \mathbb{C})$-orbit of $\mu$. -/
theorem areIsomorphic_iff_exists_gl_smul {μ ν : AlgSpace n} :
    AreIsomorphic μ ν ↔ ∃ g : LinearMap.GeneralLinearGroup ℂ (Cn n), ν = g • μ := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv φ, AlgSpace.ext fun x y ↦ ?_⟩
    have h := (hφ (φ.symm x) (φ.symm y)).symm
    rwa [LinearEquiv.apply_symm_apply φ x, LinearEquiv.apply_symm_apply φ y] at h
  · rintro ⟨g, rfl⟩
    refine ⟨g.toLinearEquiv, fun x y ↦ ?_⟩
    rw [gl_smul_algSpace_apply, gl_inv_apply_apply, gl_inv_apply_apply]

/-- The infinitesimal $\mathfrak{gl}(n, \mathbb{C})$ action on $V_n$:
$(A \cdot \mu)(X, Y) = A(\mu(X, Y)) - \mu(AX, Y) - \mu(X, AY)$. -/
def lieAct (A : Module.End ℂ (Cn n)) (μ : AlgSpace n) : AlgSpace n where
  toBilin :=
    LinearMap.mk₂ ℂ (fun x y ↦ A (μ x y) - μ (A x) y - μ x (A y))
      (fun x₁ x₂ y ↦ by simp; abel)
      (fun c x y ↦ by simp [smul_sub])
      (fun x y₁ y₂ ↦ by simp; abel)
      (fun c x y ↦ by simp [smul_sub])

@[simp, grind =]
theorem lieAct_apply (A : Module.End ℂ (Cn n)) (μ : AlgSpace n) (x y : Cn n) :
    lieAct A μ x y = A (μ x y) - μ (A x) y - μ x (A y) := rfl

@[simp, grind =]
theorem lieAct_zero_left (μ : AlgSpace n) : lieAct 0 μ = 0 :=
  AlgSpace.ext fun x y ↦ by simp

@[simp, grind =]
theorem lieAct_zero_right (A : Module.End ℂ (Cn n)) : lieAct A 0 = 0 :=
  AlgSpace.ext fun x y ↦ by simp

@[simp, grind =]
theorem lieAct_add_left (A B : Module.End ℂ (Cn n)) (μ : AlgSpace n) :
    lieAct (A + B) μ = lieAct A μ + lieAct B μ :=
  AlgSpace.ext fun x y ↦ by simp; abel

@[simp, grind =]
theorem lieAct_add_right (A : Module.End ℂ (Cn n)) (μ ν : AlgSpace n) :
    lieAct A (μ + ν) = lieAct A μ + lieAct A ν :=
  AlgSpace.ext fun x y ↦ by simp; abel

@[simp, grind =]
theorem lieAct_smul_complex_left (c : ℂ) (A : Module.End ℂ (Cn n)) (μ : AlgSpace n) :
    lieAct (c • A) μ = c • lieAct A μ :=
  AlgSpace.ext fun x y ↦ by simp [smul_sub]

@[simp, grind =]
theorem lieAct_smul_real_left (r : ℝ) (A : Module.End ℂ (Cn n)) (μ : AlgSpace n) :
    lieAct (r • A) μ = r • lieAct A μ := by
  change lieAct ((r : ℂ) • A) μ = (r : ℂ) • lieAct A μ
  exact lieAct_smul_complex_left (r : ℂ) A μ

@[simp, grind =]
theorem lieAct_smul_right (c : ℂ) (A : Module.End ℂ (Cn n)) (μ : AlgSpace n) :
    lieAct A (c • μ) = c • lieAct A μ :=
  AlgSpace.ext fun x y ↦ by simp [smul_sub]

@[simp, grind =]
theorem lieAct_one (μ : AlgSpace n) : lieAct 1 μ = -μ :=
  AlgSpace.ext fun x y ↦ by simp [sub_eq_add_neg]

/-- `lieAct` respects the Lie bracket $[A, B] = AB - BA$ on $\mathfrak{gl}(n, \mathbb{C})$. -/
theorem lieAct_lie (A B : Module.End ℂ (Cn n)) (μ : AlgSpace n) :
    lieAct ⁅A, B⁆ μ = lieAct A (lieAct B μ) - lieAct B (lieAct A μ) :=
  AlgSpace.ext fun x y ↦ by
    simp [LieRing.of_associative_ring_bracket]
    abel

/-- An operator $A \in \mathfrak{gl}(n, \mathbb{C})$ is a derivation of $\mu \in V_n$ if
$A(\mu(x,y)) = \mu(Ax, y) + \mu(x, Ay)$ for all $x, y \in \mathbb{C}^n$. -/
def IsAlgDerivation (μ : AlgSpace n) (A : Module.End ℂ (Cn n)) : Prop :=
  ∀ x y : Cn n, A (μ x y) = μ (A x) y + μ x (A y)

theorem isAlgDerivation_def (μ : AlgSpace n) (A : Module.End ℂ (Cn n)) :
    IsAlgDerivation μ A ↔ ∀ x y : Cn n, A (μ x y) = μ (A x) y + μ x (A y) :=
  Iff.rfl

theorem isAlgDerivation_iff_lieAct_eq_zero {μ : AlgSpace n} {A : Module.End ℂ (Cn n)} :
    IsAlgDerivation μ A ↔ lieAct A μ = 0 := by
  rw [isAlgDerivation_def, AlgSpace.ext_iff]
  refine forall₂_congr fun x y ↦ ?_
  rw [lieAct_apply, AlgSpace.zero_apply, sub_sub, sub_eq_zero]

/-- The Lie subalgebra $\mathrm{Der}(\mu) \subseteq \mathfrak{gl}(n, \mathbb{C})$ of derivations of
$\mu \in V_n$. -/
def derivationSubalgebra (μ : AlgSpace n) : LieSubalgebra ℂ (Module.End ℂ (Cn n)) where
  carrier := { A | IsAlgDerivation μ A }
  add_mem' {A B} hA hB := by
    rw [Set.mem_ofPred_eq, isAlgDerivation_iff_lieAct_eq_zero] at hA hB ⊢
    simp [hA, hB]
  zero_mem' := by
    rw [Set.mem_ofPred_eq, isAlgDerivation_iff_lieAct_eq_zero, lieAct_zero_left]
  smul_mem' c {A} hA := by
    rw [Set.mem_ofPred_eq, isAlgDerivation_iff_lieAct_eq_zero] at hA ⊢
    simp [hA]
  lie_mem' {A B} hA hB := by
    rw [Set.mem_ofPred_eq, isAlgDerivation_iff_lieAct_eq_zero] at hA hB ⊢
    simp [lieAct_lie, hA, hB]

@[simp, grind =]
theorem mem_derivationSubalgebra_iff (μ : AlgSpace n) (A : Module.End ℂ (Cn n)) :
    A ∈ derivationSubalgebra μ ↔ IsAlgDerivation μ A :=
  Iff.rfl

/-- An endomorphism $A \in \mathfrak{gl}(n, \mathbb{C})$ annihilates $\mu$ under `lieAct` if and
only if $A \in \mathrm{Der}(\mu)$. -/
theorem lieAct_eq_zero_iff (A : Module.End ℂ (Cn n)) (μ : AlgSpace n) :
    lieAct A μ = 0 ↔ A ∈ derivationSubalgebra μ :=
  isAlgDerivation_iff_lieAct_eq_zero.symm

end MetricAlgebrasAndActions

end

end Papers.arxiv_2301_13203
