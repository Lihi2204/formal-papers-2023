module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Zhao, Senrong Xu, Yu Qiao, "Post
   Lie-Yamaguti algebras, relative Rota-Baxter operators of nonzero weights, and their
   deformations", arXiv:2304.06324v1, https://arxiv.org/abs/2304.06324v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06324.Cohomology
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Base Change and Truncated-Polynomial Infrastructure for RBO Deformations

This module provides the commutative-algebra and multilinear infrastructure for Section 5.2 of
Jia Zhao, Senrong Xu, and Yu Qiao, *"Post Lie-Yamaguti algebras, relative Rota-Baxter operators
of nonzero weights, and their deformations"* (`arXiv:2304.06324`), under standard Lean axioms:

- **Base change of Lie–Yamaguti algebras and actions (`BaseChangeYamaguti`)**:
  tensor base change `S ⊗[R] G` equipped with its `S`-Lie–Yamaguti algebra structure
  `BaseChangeYamaguti.baseChangeAlgebra S LYG` and induced action
  `BaseChangeYamaguti.baseChangeAction S act`.
- **Relative Rota–Baxter failure defects (`rboBinaryDefect`, `rboTernaryDefect`)**:
  bilinear and trilinear defect operators characterizing weight-`1` relative Rota–Baxter
  operators and their base-change extensions (`isRelativeRotaBaxterOp_baseChange_iff_inl`).
- **Truncated polynomial rings (`TruncPoly R n := R[X] / (X^(n+1))`)**:
  degree-wise coefficient extraction (`truncCoeff`, `polyCoeffVal`, `truncVal`), linear
  equivalence `truncPolyEquiv`, and Cauchy-convolution formulas for brackets and actions
  (`truncVal_bracket`, `truncVal_triple`, `truncVal_rho`, `truncVal_theta`, `truncVal_derivOp`).

Linear deformations (Section 5.2.1), higher-order deformations (Section 5.2.2), and formal
power-series deformations are formalized in `Papers/arxiv-2304.06324/LinearDeformations.lean`,
`Papers/arxiv-2304.06324/HigherDeformations.lean`, and
`Papers/arxiv-2304.06324/FormalDeformations.lean`.

## Source correspondence

- `main.tex` lines 1181–1307 (Section 5.2, base-change and
  truncated-polynomial foundations for Definitions 5.8–5.15 and Theorems 5.10, 5.14).

## Formalization notes

None (see `Papers/arxiv-2304.06324/LinearDeformations.lean`, `HigherDeformations.lean`, and
`Papers/arxiv-2304.06324/README.md` for the Section 5.2 source discrepancies).
-/

public section

namespace Papers.arxiv_2304_06324

universe u u' v w

open scoped Polynomial TensorProduct

/-! ### 1. Base Change of Lie–Yamaguti Algebras and Truncated Polynomial Rings -/

section BaseChange

/-- Base change `S ⊗[R] G` equipped with the extended `S`-Lie–Yamaguti algebra structure. -/
structure BaseChangeYamaguti (R : Type u) (S : Type u') (G : Type v)
    [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup G] [Module R G] :
    Type (max u u' v) where
  /-- Underlying tensor in `S ⊗[R] G`. -/
  val : S ⊗[R] G

namespace BaseChangeYamaguti

section ModuleInstances

variable {R : Type u} {S : Type u'} {G : Type v}
variable [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup G] [Module R G]

/-- Extensionality for `BaseChangeYamaguti R S G`. -/
@[ext] theorem ext {x y : BaseChangeYamaguti R S G} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Additive commutative group structure on `BaseChangeYamaguti R S G`. -/
instance instAddCommGroup : AddCommGroup (BaseChangeYamaguti R S G) :=
  ({ toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
    BaseChangeYamaguti R S G ≃ S ⊗[R] G).addCommGroup

/-- Inhabited instance on `BaseChangeYamaguti R S G`. -/
instance instInhabited : Inhabited (BaseChangeYamaguti R S G) := ⟨0⟩

/-- `S`-module structure on `BaseChangeYamaguti R S G` transported from `S ⊗[R] G`. -/
instance instModule : Module S (BaseChangeYamaguti R S G) :=
  ({ toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
     map_add' := fun _ _ ↦ rfl } : BaseChangeYamaguti R S G ≃+ S ⊗[R] G).module S

/-- Base `R`-module structure on `BaseChangeYamaguti R S G` transported from `S ⊗[R] G`. -/
instance instModuleBase : Module R (BaseChangeYamaguti R S G) :=
  ({ toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
     map_add' := fun _ _ ↦ rfl } : BaseChangeYamaguti R S G ≃+ S ⊗[R] G).module R

/-- Scalar-tower compatibility between `R` and `S` on `BaseChangeYamaguti R S G`. -/
instance instIsScalarTower : IsScalarTower R S (BaseChangeYamaguti R S G) where
  smul_assoc r s x := ext (smul_assoc r s x.val)

@[simp] theorem zero_val : (0 : BaseChangeYamaguti R S G).val = 0 := by rfl
@[simp] theorem add_val (x y : BaseChangeYamaguti R S G) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem neg_val (x : BaseChangeYamaguti R S G) : (-x).val = -x.val := by rfl
@[simp] theorem sub_val (x y : BaseChangeYamaguti R S G) : (x - y).val = x.val - y.val := by rfl
@[simp] theorem smul_val (s : S) (x : BaseChangeYamaguti R S G) :
    (s • x).val = s • x.val := by rfl
@[simp] theorem smul_base_val (r : R) (x : BaseChangeYamaguti R S G) :
    (r • x).val = r • x.val := by rfl

variable (R S G) in
/-- Canonical `S`-linear equivalence `BaseChangeYamaguti R S G ≃ₗ[S] S ⊗[R] G`. -/
def linearEquiv : BaseChangeYamaguti R S G ≃ₗ[S] S ⊗[R] G where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem linearEquiv_apply (x : BaseChangeYamaguti R S G) :
    linearEquiv R S G x = x.val := by rfl
@[simp] theorem linearEquiv_symm_apply (x : S ⊗[R] G) :
    (linearEquiv R S G).symm x = ⟨x⟩ := by rfl

/-- Pure-tensor element `s ⊗ₜ g` inside `BaseChangeYamaguti R S G`. -/
def tmul (s : S) (g : G) : BaseChangeYamaguti R S G := ⟨s ⊗ₜ[R] g⟩

/-- Canonical inclusion `g ↦ 1 ⊗ₜ g` into `BaseChangeYamaguti R S G`. -/
def inl (g : G) : BaseChangeYamaguti R S G := ⟨1 ⊗ₜ[R] g⟩

@[simp] theorem tmul_val (s : S) (g : G) : (tmul (R := R) s g).val = s ⊗ₜ[R] g := by rfl
@[simp] theorem inl_val (g : G) : (inl (R := R) (S := S) g).val = 1 ⊗ₜ[R] g := by rfl

theorem tmul_eq_smul_inl (s : S) (g : G) : tmul (R := R) s g = s • inl g := by
  apply ext; simp [TensorProduct.smul_tmul']

@[simp] theorem inl_zero : inl (R := R) (S := S) (0 : G) = 0 := by apply ext; simp
@[simp] theorem inl_add (x y : G) : inl (R := R) (S := S) (x + y) = inl x + inl y := by
  apply ext; simp [TensorProduct.tmul_add]
@[simp] theorem inl_neg (x : G) : inl (R := R) (S := S) (-x) = -inl x := by
  apply ext; simp [TensorProduct.tmul_neg]
@[simp] theorem inl_sub (x y : G) : inl (R := R) (S := S) (x - y) = inl x - inl y := by
  apply ext; simp [TensorProduct.tmul_sub]
theorem inl_smul (r : R) (x : G) :
    inl (R := R) (S := S) (r • x) = algebraMap R S r • inl x := by
  apply ext; simp [TensorProduct.tmul_smul, algebraMap_smul]

@[elab_as_elim]
theorem inductionOn {P : BaseChangeYamaguti R S G → Prop} (x : BaseChangeYamaguti R S G)
    (tmul_case : ∀ (s : S) (g : G), P (tmul s g))
    (add : ∀ a b, P a → P b → P (a + b)) : P x := by
  rcases x with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul s g => exact tmul_case s g
  | add a b ha hb => exact add ⟨a⟩ ⟨b⟩ ha hb

theorem eq_zero_of_add {M : Type*} [AddCommMonoid M]
    (x : BaseChangeYamaguti R S G) {P : BaseChangeYamaguti R S G → M}
    (hadd : ∀ a b, P (a + b) = P a + P b) (htmul : ∀ s g, P (tmul s g) = 0) : P x = 0 := by
  induction x using inductionOn with
  | tmul_case s g => exact htmul s g
  | add a b ha hb => rw [hadd, ha, hb, add_zero]

private theorem eq_zero_of_add₂ {M₁ M₂ N : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommMonoid N]
    (x₁ : BaseChangeYamaguti R S M₁) (x₂ : BaseChangeYamaguti R S M₂)
    (P : BaseChangeYamaguti R S M₁ → BaseChangeYamaguti R S M₂ → N)
    (h₁ : ∀ a b y, P (a + b) y = P a y + P b y) (h₂ : ∀ x a b, P x (a + b) = P x a + P x b)
    (ht : ∀ s₁ g₁ s₂ g₂, P (tmul s₁ g₁) (tmul s₂ g₂) = 0) : P x₁ x₂ = 0 :=
  eq_zero_of_add (P := fun x ↦ P x x₂) x₁ (fun a b ↦ h₁ a b x₂) fun s₁ g₁ ↦
    eq_zero_of_add (P := P (tmul s₁ g₁)) x₂ (h₂ _) (ht s₁ g₁)

private theorem eq_zero_of_add₃ {M₁ M₂ M₃ N : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [AddCommMonoid N]
    (x₁ : BaseChangeYamaguti R S M₁) (x₂ : BaseChangeYamaguti R S M₂)
    (x₃ : BaseChangeYamaguti R S M₃)
    (P : BaseChangeYamaguti R S M₁ → BaseChangeYamaguti R S M₂ → BaseChangeYamaguti R S M₃ → N)
    (h₁ : ∀ a b y z, P (a + b) y z = P a y z + P b y z)
    (h₂ : ∀ x a b z, P x (a + b) z = P x a z + P x b z)
    (h₃ : ∀ x y a b, P x y (a + b) = P x y a + P x y b)
    (ht : ∀ s₁ g₁ s₂ g₂ s₃ g₃, P (tmul s₁ g₁) (tmul s₂ g₂) (tmul s₃ g₃) = 0) :
    P x₁ x₂ x₃ = 0 :=
  eq_zero_of_add (P := fun x ↦ P x x₂ x₃) x₁ (fun a b ↦ h₁ a b x₂ x₃) fun s₁ g₁ ↦
    eq_zero_of_add₂ x₂ x₃ (P (tmul s₁ g₁)) (h₂ _) (h₃ _) (ht s₁ g₁)

private theorem eq_zero_of_add₄ {M₁ M₂ M₃ M₄ N : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [AddCommGroup M₄] [Module R M₄] [AddCommMonoid N]
    (x₁ : BaseChangeYamaguti R S M₁) (x₂ : BaseChangeYamaguti R S M₂)
    (x₃ : BaseChangeYamaguti R S M₃) (x₄ : BaseChangeYamaguti R S M₄)
    (P : BaseChangeYamaguti R S M₁ → BaseChangeYamaguti R S M₂ →
      BaseChangeYamaguti R S M₃ → BaseChangeYamaguti R S M₄ → N)
    (h₁ : ∀ a b y z w, P (a + b) y z w = P a y z w + P b y z w)
    (h₂ : ∀ x a b z w, P x (a + b) z w = P x a z w + P x b z w)
    (h₃ : ∀ x y a b w, P x y (a + b) w = P x y a w + P x y b w)
    (h₄ : ∀ x y z a b, P x y z (a + b) = P x y z a + P x y z b)
    (ht : ∀ s₁ g₁ s₂ g₂ s₃ g₃ s₄ g₄,
      P (tmul s₁ g₁) (tmul s₂ g₂) (tmul s₃ g₃) (tmul s₄ g₄) = 0) :
    P x₁ x₂ x₃ x₄ = 0 :=
  eq_zero_of_add (P := fun x ↦ P x x₂ x₃ x₄) x₁ (fun a b ↦ h₁ a b x₂ x₃ x₄) fun s₁ g₁ ↦
    eq_zero_of_add₃ x₂ x₃ x₄ (P (tmul s₁ g₁)) (h₂ _) (h₃ _) (h₄ _) (ht s₁ g₁)

private theorem eq_zero_of_add₅ {M₁ M₂ M₃ M₄ M₅ N : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [AddCommGroup M₄] [Module R M₄]
    [AddCommGroup M₅] [Module R M₅] [AddCommMonoid N]
    (x₁ : BaseChangeYamaguti R S M₁) (x₂ : BaseChangeYamaguti R S M₂)
    (x₃ : BaseChangeYamaguti R S M₃) (x₄ : BaseChangeYamaguti R S M₄)
    (x₅ : BaseChangeYamaguti R S M₅)
    (P : BaseChangeYamaguti R S M₁ → BaseChangeYamaguti R S M₂ →
      BaseChangeYamaguti R S M₃ → BaseChangeYamaguti R S M₄ → BaseChangeYamaguti R S M₅ → N)
    (h₁ : ∀ a b y z w t, P (a + b) y z w t = P a y z w t + P b y z w t)
    (h₂ : ∀ x a b z w t, P x (a + b) z w t = P x a z w t + P x b z w t)
    (h₃ : ∀ x y a b w t, P x y (a + b) w t = P x y a w t + P x y b w t)
    (h₄ : ∀ x y z a b t, P x y z (a + b) t = P x y z a t + P x y z b t)
    (h₅ : ∀ x y z w a b, P x y z w (a + b) = P x y z w a + P x y z w b)
    (ht : ∀ s₁ g₁ s₂ g₂ s₃ g₃ s₄ g₄ s₅ g₅,
      P (tmul s₁ g₁) (tmul s₂ g₂) (tmul s₃ g₃) (tmul s₄ g₄) (tmul s₅ g₅) = 0) :
    P x₁ x₂ x₃ x₄ x₅ = 0 :=
  eq_zero_of_add (P := fun x ↦ P x x₂ x₃ x₄ x₅) x₁ (fun a b ↦ h₁ a b x₂ x₃ x₄ x₅) fun s₁ g₁ ↦
    eq_zero_of_add₄ x₂ x₃ x₄ x₅ (P (tmul s₁ g₁)) (h₂ _) (h₃ _) (h₄ _) (h₅ _) (ht s₁ g₁)

end ModuleInstances

section LinearBaseChange

variable {R : Type u} {S : Type u'} {G : Type v} {H : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]

/-- Lift of an `R`-bilinear map to an `S`-bilinear map on base-changed tensor modules. -/
def liftBilinTensor {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) : (S ⊗[R] M₁) →ₗ[S] (S ⊗[R] M₂) →ₗ[S] (S ⊗[R] M₃) :=
  LinearMap.liftBaseChange S ((LinearMap.baseChangeHom R S M₂ M₃).comp B)

theorem liftBilinTensor_tmul {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (s₁ s₂ : S) (x : M₁) (y : M₂) :
    liftBilinTensor B (s₁ ⊗ₜ[R] x) (s₂ ⊗ₜ[R] y) = (s₁ * s₂) ⊗ₜ[R] B x y := by
  simp [liftBilinTensor, TensorProduct.smul_tmul']

/-- Lift of an `R`-trilinear map to an `S`-trilinear map on base-changed tensor modules. -/
def liftTrilinTensor {M₁ M₂ M₃ M₄ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup M₄] [Module R M₄] (T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] M₄) :
    (S ⊗[R] M₁) →ₗ[S] (S ⊗[R] M₂) →ₗ[S] (S ⊗[R] M₃) →ₗ[S] (S ⊗[R] M₄) :=
  LinearMap.liftBaseChange S
    { toFun := fun m₁ ↦ liftBilinTensor (T m₁)
      map_add' := fun a b ↦ TensorProduct.AlgebraTensorModule.ext fun _ _ ↦
        TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by
          simp [liftBilinTensor_tmul, TensorProduct.tmul_add]
      map_smul' := fun r a ↦ TensorProduct.AlgebraTensorModule.ext fun _ _ ↦
        TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by
          simp [liftBilinTensor_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul'] }

theorem liftTrilinTensor_tmul {M₁ M₂ M₃ M₄ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup M₄] [Module R M₄]
    (T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] M₄) (s₁ s₂ s₃ : S) (x : M₁) (y : M₂) (z : M₃) :
    liftTrilinTensor T (s₁ ⊗ₜ[R] x) (s₂ ⊗ₜ[R] y) (s₃ ⊗ₜ[R] z) =
      (s₁ * s₂ * s₃) ⊗ₜ[R] T x y z := by
  simp [liftTrilinTensor, liftBilinTensor_tmul, TensorProduct.smul_tmul', mul_assoc]

/-- Base-changed bilinear operator on `BaseChangeYamaguti` modules. -/
def bcBilin {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) :
    BaseChangeYamaguti R S M₁ →ₗ[S] BaseChangeYamaguti R S M₂ →ₗ[S] BaseChangeYamaguti R S M₃ where
  toFun x := (linearEquiv R S M₃).symm.toLinearMap ∘ₗ
    liftBilinTensor B x.val ∘ₗ (linearEquiv R S M₂).toLinearMap
  map_add' _ _ := LinearMap.ext fun _ ↦ ext (by simp)
  map_smul' _ _ := LinearMap.ext fun _ ↦ ext (by simp)

@[simp] theorem bcBilin_tmul {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (s₁ s₂ : S) (x : M₁) (y : M₂) :
    bcBilin (S := S) B (tmul s₁ x) (tmul s₂ y) = tmul (s₁ * s₂) (B x y) :=
  ext (liftBilinTensor_tmul B s₁ s₂ x y)

/-- Base-changed trilinear operator on `BaseChangeYamaguti` modules. -/
def bcTrilin {M₁ M₂ M₃ M₄ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup M₄] [Module R M₄] (T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] M₄) :
    BaseChangeYamaguti R S M₁ →ₗ[S] BaseChangeYamaguti R S M₂ →ₗ[S]
      BaseChangeYamaguti R S M₃ →ₗ[S] BaseChangeYamaguti R S M₄ where
  toFun x :=
    { toFun := fun y ↦ (linearEquiv R S M₄).symm.toLinearMap ∘ₗ
        liftTrilinTensor T x.val y.val ∘ₗ (linearEquiv R S M₃).toLinearMap
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ ext (by simp)
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ ext (by simp) }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ ext (by simp)
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ ext (by simp)

@[simp] theorem bcTrilin_tmul {M₁ M₂ M₃ M₄ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup M₄] [Module R M₄] (T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] M₄)
    (s₁ s₂ s₃ : S) (x : M₁) (y : M₂) (z : M₃) :
    bcTrilin (S := S) T (tmul s₁ x) (tmul s₂ y) (tmul s₃ z) =
      tmul (s₁ * s₂ * s₃) (T x y z) :=
  ext (liftTrilinTensor_tmul T s₁ s₂ s₃ x y z)

/-- Base change `BaseChangeYamaguti R S H →ₗ[S] BaseChangeYamaguti R S G` of `f : H →ₗ[R] G`. -/
def baseChangeLinear (f : H →ₗ[R] G) :
    BaseChangeYamaguti R S H →ₗ[S] BaseChangeYamaguti R S G :=
  (linearEquiv R S G).symm.toLinearMap ∘ₗ f.baseChange S ∘ₗ (linearEquiv R S H).toLinearMap

@[simp] theorem baseChangeLinear_tmul (f : H →ₗ[R] G) (s : S) (u : H) :
    baseChangeLinear (S := S) f (tmul s u) = tmul s (f u) := by rfl
@[simp] theorem baseChangeLinear_inl (f : H →ₗ[R] G) (u : H) :
    baseChangeLinear (S := S) f (inl u) = inl (f u) := by rfl
@[simp] theorem baseChangeLinear_zero :
    baseChangeLinear (R := R) (S := S) (0 : H →ₗ[R] G) = 0 := by ext x; simp [baseChangeLinear]
@[simp] theorem baseChangeLinear_add (f₁ f₂ : H →ₗ[R] G) :
    baseChangeLinear (S := S) (f₁ + f₂) =
      baseChangeLinear (S := S) f₁ + baseChangeLinear (S := S) f₂ := by
  ext x; simp [baseChangeLinear, LinearMap.baseChange_add]
@[simp] theorem baseChangeLinear_smul (r : R) (f : H →ₗ[R] G) :
    baseChangeLinear (S := S) (r • f) = algebraMap R S r • baseChangeLinear (S := S) f := by
  ext x
  change ((r • f).baseChange S) x.val = (algebraMap R S r • f.baseChange S x.val)
  rw [LinearMap.baseChange_smul, LinearMap.smul_apply, algebraMap_smul]

end LinearBaseChange

section BaseChangeAlgebra

variable {R : Type u} {S : Type u'} {G : Type v}
variable [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup G] [Module R G]

private theorem bcBracket_add_swap (LYG : LieYamaguti.Algebra R G)
    (x y : BaseChangeYamaguti R S G) :
    bcBilin (S := S) LYG.bracket x y + bcBilin LYG.bracket y x = 0 :=
  eq_zero_of_add₂ x y (fun x y ↦ bcBilin (S := S) LYG.bracket x y + bcBilin LYG.bracket y x)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel) fun s₁ g₁ s₂ g₂ ↦ by
      rw [bcBilin_tmul, bcBilin_tmul, tmul_eq_smul_inl, tmul_eq_smul_inl, mul_comm s₂ s₁,
        ← smul_add, ← inl_add, LYG.bracket_add_swap g₁ g₂, inl_zero, smul_zero]

private theorem bcTriple_add_swap (LYG : LieYamaguti.Algebra R G)
    (x y z : BaseChangeYamaguti R S G) :
    bcTrilin (S := S) LYG.triple x y z + bcTrilin LYG.triple y x z = 0 :=
  eq_zero_of_add₃ x y z (fun x y z ↦ bcTrilin (S := S) LYG.triple x y z + bcTrilin LYG.triple y x z)
    (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ ↦ by simp only [map_add]; abel) fun s₁ g₁ s₂ g₂ s₃ g₃ ↦ by
      rw [bcTrilin_tmul, bcTrilin_tmul, tmul_eq_smul_inl, tmul_eq_smul_inl,
        show s₂ * s₁ * s₃ = s₁ * s₂ * s₃ by ring, ← smul_add, ← inl_add,
        LYG.triple_add_swap g₁ g₂ g₃, inl_zero, smul_zero]

private theorem bc_jacobi_add_triple (LYG : LieYamaguti.Algebra R G)
    (x y z : BaseChangeYamaguti R S G) :
    bcBilin (S := S) LYG.bracket (bcBilin LYG.bracket x y) z +
      bcBilin LYG.bracket (bcBilin LYG.bracket y z) x +
      bcBilin LYG.bracket (bcBilin LYG.bracket z x) y +
      (bcTrilin LYG.triple x y z + bcTrilin LYG.triple y z x + bcTrilin LYG.triple z x y) = 0 :=
  eq_zero_of_add₃ x y z (fun x y z ↦
      bcBilin (S := S) LYG.bracket (bcBilin LYG.bracket x y) z +
        bcBilin LYG.bracket (bcBilin LYG.bracket y z) x +
        bcBilin LYG.bracket (bcBilin LYG.bracket z x) y +
        (bcTrilin LYG.triple x y z + bcTrilin LYG.triple y z x + bcTrilin LYG.triple z x y))
    (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel) fun s₁ g₁ s₂ g₂ s₃ g₃ ↦ by
      simp only [bcBilin_tmul, bcTrilin_tmul]; simp only [tmul_eq_smul_inl]
      rw [show s₁ * s₂ * s₃ = s₁ * (s₂ * s₃) by ring, show s₂ * s₃ * s₁ = s₁ * (s₂ * s₃) by ring,
        show s₃ * s₁ * s₂ = s₁ * (s₂ * s₃) by ring]
      simp only [← smul_add, ← inl_add, LYG.jacobi_add_triple g₁ g₂ g₃, inl_zero, smul_zero]

private theorem bc_triple_bracket_cycle (LYG : LieYamaguti.Algebra R G)
    (x y z w : BaseChangeYamaguti R S G) :
    bcTrilin (S := S) LYG.triple (bcBilin LYG.bracket x y) z w +
      bcTrilin LYG.triple (bcBilin LYG.bracket y z) x w +
      bcTrilin LYG.triple (bcBilin LYG.bracket z x) y w = 0 :=
  eq_zero_of_add₄ x y z w (fun x y z w ↦
      bcTrilin (S := S) LYG.triple (bcBilin LYG.bracket x y) z w +
        bcTrilin LYG.triple (bcBilin LYG.bracket y z) x w +
        bcTrilin LYG.triple (bcBilin LYG.bracket z x) y w)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ ↦ by simp only [map_add]; abel) fun s₁ g₁ s₂ g₂ s₃ g₃ s₄ g₄ ↦ by
      simp only [bcBilin_tmul, bcTrilin_tmul]; simp only [tmul_eq_smul_inl]
      rw [show s₂ * s₃ * s₁ * s₄ = s₁ * s₂ * s₃ * s₄ by ring,
        show s₃ * s₁ * s₂ * s₄ = s₁ * s₂ * s₃ * s₄ by ring]
      simp only [← smul_add, ← inl_add, LYG.triple_bracket_cycle g₁ g₂ g₃ g₄, inl_zero, smul_zero]

private theorem bc_triple_bracket_right (LYG : LieYamaguti.Algebra R G)
    (x y u v : BaseChangeYamaguti R S G) :
    bcTrilin (S := S) LYG.triple x y (bcBilin LYG.bracket u v) =
      bcBilin LYG.bracket (bcTrilin LYG.triple x y u) v +
        bcBilin LYG.bracket u (bcTrilin LYG.triple x y v) :=
  eq_of_sub_eq_zero <| eq_zero_of_add₄ x y u v (fun x y u v ↦
      bcTrilin (S := S) LYG.triple x y (bcBilin LYG.bracket u v) -
        (bcBilin LYG.bracket (bcTrilin LYG.triple x y u) v +
          bcBilin LYG.bracket u (bcTrilin LYG.triple x y v)))
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ ↦ by simp only [map_add]; abel) fun s₁ g₁ s₂ g₂ s₃ g₃ s₄ g₄ ↦ by
      simp only [bcBilin_tmul, bcTrilin_tmul]; simp only [tmul_eq_smul_inl]
      rw [show s₁ * s₂ * (s₃ * s₄) = s₁ * s₂ * s₃ * s₄ by ring,
        show s₃ * (s₁ * s₂ * s₄) = s₁ * s₂ * s₃ * s₄ by ring]
      simp only [← smul_add, ← inl_add, LYG.triple_bracket_right g₁ g₂ g₃ g₄, sub_self]

private theorem bc_triple_triple (LYG : LieYamaguti.Algebra R G)
    (u v x y z : BaseChangeYamaguti R S G) :
    bcTrilin (S := S) LYG.triple u v (bcTrilin LYG.triple x y z) =
      bcTrilin LYG.triple (bcTrilin LYG.triple u v x) y z +
        bcTrilin LYG.triple x (bcTrilin LYG.triple u v y) z +
        bcTrilin LYG.triple x y (bcTrilin LYG.triple u v z) :=
  eq_of_sub_eq_zero <| eq_zero_of_add₅ u v x y z (fun u v x y z ↦
      bcTrilin (S := S) LYG.triple u v (bcTrilin LYG.triple x y z) -
        (bcTrilin LYG.triple (bcTrilin LYG.triple u v x) y z +
          bcTrilin LYG.triple x (bcTrilin LYG.triple u v y) z +
          bcTrilin LYG.triple x y (bcTrilin LYG.triple u v z)))
    (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by simp only [map_add]; abel) fun s₁ g₁ s₂ g₂ s₃ g₃ s₄ g₄ s₅ g₅ ↦ by
      simp only [bcTrilin_tmul]; simp only [tmul_eq_smul_inl]
      rw [show s₁ * s₂ * (s₃ * s₄ * s₅) = s₁ * s₂ * s₃ * s₄ * s₅ by ring,
        show s₃ * (s₁ * s₂ * s₄) * s₅ = s₁ * s₂ * s₃ * s₄ * s₅ by ring,
        show s₃ * s₄ * (s₁ * s₂ * s₅) = s₁ * s₂ * s₃ * s₄ * s₅ by ring]
      simp only [← smul_add, ← inl_add, LYG.triple_triple g₁ g₂ g₃ g₄ g₅, sub_self]

end BaseChangeAlgebra

section BaseChangeAlgebraDef

variable {R : Type u} {G : Type v} [CommRing R] [AddCommGroup G] [Module R G]

/-- Bundled `S`-Lie–Yamaguti algebra structure on `BaseChangeYamaguti R S G` induced by
`LYG : LieYamaguti.Algebra R G`. -/
noncomputable def baseChangeAlgebra (S : Type u') [CommRing S] [Algebra R S]
    (LYG : LieYamaguti.Algebra R G) :
    LieYamaguti.Algebra S (BaseChangeYamaguti R S G) where
  bracket := bcBilin LYG.bracket
  triple := bcTrilin LYG.triple
  bracket_skew x y := eq_neg_of_add_eq_zero_left (bcBracket_add_swap LYG x y)
  triple_skew_left x y z := eq_neg_of_add_eq_zero_left (bcTriple_add_swap LYG x y z)
  jacobi_add_triple := bc_jacobi_add_triple LYG
  triple_bracket_cycle := bc_triple_bracket_cycle LYG
  triple_bracket_right := bc_triple_bracket_right LYG
  triple_triple := bc_triple_triple LYG

variable {S : Type u'} [CommRing S] [Algebra R S]

/-- Definitional equality for the binary bracket of `baseChangeAlgebra S LYG`. -/
theorem baseChangeAlgebra_bracket (LYG : LieYamaguti.Algebra R G) :
    (baseChangeAlgebra S LYG).bracket = bcBilin LYG.bracket := by rfl

/-- Definitional equality for the ternary bracket of `baseChangeAlgebra S LYG`. -/
theorem baseChangeAlgebra_triple (LYG : LieYamaguti.Algebra R G) :
    (baseChangeAlgebra S LYG).triple = bcTrilin LYG.triple := by rfl

/-- Binary bracket of `baseChangeAlgebra S LYG` on pure tensors. -/
@[simp] theorem baseChangeAlgebra_bracket_tmul (LYG : LieYamaguti.Algebra R G)
    (s₁ s₂ : S) (x y : G) :
    (baseChangeAlgebra S LYG).bracket (tmul s₁ x) (tmul s₂ y) =
      tmul (s₁ * s₂) (LYG.bracket x y) :=
  bcBilin_tmul _ s₁ s₂ x y

/-- Ternary bracket of `baseChangeAlgebra S LYG` on pure tensors. -/
@[simp] theorem baseChangeAlgebra_triple_tmul (LYG : LieYamaguti.Algebra R G)
    (s₁ s₂ s₃ : S) (x y z : G) :
    (baseChangeAlgebra S LYG).triple (tmul s₁ x) (tmul s₂ y) (tmul s₃ z) =
      tmul (s₁ * s₂ * s₃) (LYG.triple x y z) :=
  bcTrilin_tmul _ s₁ s₂ s₃ x y z

/-- Binary bracket of `baseChangeAlgebra S LYG` on canonical inclusions `inl x` and `inl y`. -/
@[simp] theorem baseChangeAlgebra_bracket_inl (LYG : LieYamaguti.Algebra R G) (x y : G) :
    (baseChangeAlgebra S LYG).bracket (inl x) (inl y) = inl (LYG.bracket x y) := by
  have h := baseChangeAlgebra_bracket_tmul (S := S) LYG 1 1 x y
  rwa [one_mul] at h

/-- Ternary bracket of `baseChangeAlgebra S LYG` on canonical inclusions `inl`. -/
@[simp] theorem baseChangeAlgebra_triple_inl (LYG : LieYamaguti.Algebra R G) (x y z : G) :
    (baseChangeAlgebra S LYG).triple (inl x) (inl y) (inl z) = inl (LYG.triple x y z) := by
  have h := baseChangeAlgebra_triple_tmul (S := S) LYG 1 1 1 x y z
  rwa [one_mul, one_mul] at h

end BaseChangeAlgebraDef

section ActionBaseChange

variable {R : Type u} {G : Type v} {H : Type w}
variable [CommRing R] [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}

/-- Base-changed Lie–Yamaguti action `baseChangeAction S act` of `baseChangeAlgebra S LYG` on
`baseChangeAlgebra S LYH` over `S`. -/
noncomputable def baseChangeAction (S : Type u') [CommRing S] [Algebra R S]
    (act : LieYamaguti.Action LYG LYH) :
    LieYamaguti.Action (baseChangeAlgebra S LYG) (baseChangeAlgebra S LYH) where
  rho := bcBilin act.rho
  theta := bcTrilin act.theta
  derivOp := bcTrilin act.derivOp
  r1 x y := LinearMap.ext fun u ↦ eq_zero_of_add₃ x y u
    (fun x y u ↦ (bcTrilin act.derivOp x y - bcTrilin act.theta y x + bcTrilin act.theta x y +
      bcBilin act.rho ((baseChangeAlgebra S LYG).bracket x y) -
      (bcBilin act.rho x ∘ₗ bcBilin act.rho y - bcBilin act.rho y ∘ₗ bcBilin act.rho x)) u)
    (fun _ _ _ _ ↦ by
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add]; abel)
    (fun _ _ _ _ ↦ by
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add]; abel)
    (fun _ _ _ _ ↦ by simp only [map_add])
    fun s₁ g₁ s₂ g₂ s₃ h₃ ↦ by
      have hact := congrArg (fun f : Module.End R H ↦ f h₃) (act.r1 g₁ g₂)
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.zero_apply] at hact
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        bcTrilin_tmul, bcBilin_tmul, baseChangeAlgebra_bracket_tmul]
      simp only [tmul_eq_smul_inl]
      rw [show s₂ * s₁ * s₃ = s₁ * s₂ * s₃ by ring, show s₁ * (s₂ * s₃) = s₁ * s₂ * s₃ by ring,
        show s₂ * (s₁ * s₃) = s₁ * s₂ * s₃ by ring]
      simp only [← smul_add, ← smul_sub, ← inl_add, ← inl_sub, hact, inl_zero, smul_zero]
  r2 x y z := LinearMap.ext fun u ↦ eq_zero_of_add₄ x y z u
    (fun x y z u ↦ (bcTrilin act.derivOp ((baseChangeAlgebra S LYG).bracket x y) z +
      bcTrilin act.derivOp ((baseChangeAlgebra S LYG).bracket y z) x +
      bcTrilin act.derivOp ((baseChangeAlgebra S LYG).bracket z x) y) u)
    (fun _ _ _ _ _ ↦ by simp only [LinearMap.add_apply, map_add]; abel)
    (fun _ _ _ _ _ ↦ by simp only [LinearMap.add_apply, map_add]; abel)
    (fun _ _ _ _ _ ↦ by simp only [LinearMap.add_apply, map_add]; abel)
    (fun _ _ _ _ _ ↦ by simp only [map_add])
    fun s₁ g₁ s₂ g₂ s₃ g₃ s₄ h₄ ↦ by
      have hact := congrArg (fun f : Module.End R H ↦ f h₄) (act.r2 g₁ g₂ g₃)
      simp only [LinearMap.add_apply, LinearMap.zero_apply] at hact
      simp only [LinearMap.add_apply, bcTrilin_tmul, baseChangeAlgebra_bracket_tmul]
      simp only [tmul_eq_smul_inl]
      rw [show s₂ * s₃ * s₁ * s₄ = s₁ * s₂ * s₃ * s₄ by ring,
        show s₃ * s₁ * s₂ * s₄ = s₁ * s₂ * s₃ * s₄ by ring]
      simp only [← smul_add, ← inl_add, hact, inl_zero, smul_zero]
  r3 x y z := LinearMap.ext fun u ↦ eq_of_sub_eq_zero <| eq_zero_of_add₄ x y z u
    (fun x y z u ↦ bcTrilin act.theta ((baseChangeAlgebra S LYG).bracket x y) z u -
      (bcTrilin act.theta x z (bcBilin act.rho y u) -
        bcTrilin act.theta y z (bcBilin act.rho x u)))
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ ↦ by simp only [map_add]; abel) fun s₁ g₁ s₂ g₂ s₃ g₃ s₄ h₄ ↦ by
      have hact := congrArg (fun f : Module.End R H ↦ f h₄) (act.r3 g₁ g₂ g₃)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hact
      simp only [baseChangeAlgebra_bracket_tmul, bcTrilin_tmul, bcBilin_tmul]
      simp only [tmul_eq_smul_inl]
      rw [show s₁ * s₃ * (s₂ * s₄) = s₁ * s₂ * s₃ * s₄ by ring,
        show s₂ * s₃ * (s₁ * s₄) = s₁ * s₂ * s₃ * s₄ by ring]
      simp only [← smul_sub, ← inl_sub, hact, sub_self]
  r4 x y z := LinearMap.ext fun u ↦ eq_of_sub_eq_zero <| eq_zero_of_add₄ x y z u
    (fun x y z u ↦ (bcTrilin act.derivOp x y (bcBilin act.rho z u) -
        bcBilin act.rho z (bcTrilin act.derivOp x y u)) -
      bcBilin act.rho ((baseChangeAlgebra S LYG).triple x y z) u)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ ↦ by simp only [map_add]; abel) fun s₁ g₁ s₂ g₂ s₃ g₃ s₄ h₄ ↦ by
      have hact := congrArg (fun f : Module.End R H ↦ f h₄) (act.r4 g₁ g₂ g₃)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hact
      simp only [baseChangeAlgebra_triple_tmul, bcBilin_tmul, bcTrilin_tmul]
      simp only [tmul_eq_smul_inl]
      rw [show s₁ * s₂ * (s₃ * s₄) = s₁ * s₂ * s₃ * s₄ by ring,
        show s₃ * (s₁ * s₂ * s₄) = s₁ * s₂ * s₃ * s₄ by ring]
      simp only [← smul_sub, ← inl_sub, hact, sub_self]
  r5 x y z := LinearMap.ext fun u ↦ eq_of_sub_eq_zero <| eq_zero_of_add₄ x y z u
    (fun x y z u ↦ bcTrilin act.theta x ((baseChangeAlgebra S LYG).bracket y z) u -
      (bcBilin act.rho y (bcTrilin act.theta x z u) -
        bcBilin act.rho z (bcTrilin act.theta x y u)))
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ ↦ by simp only [map_add]; abel) fun s₁ g₁ s₂ g₂ s₃ g₃ s₄ h₄ ↦ by
      have hact := congrArg (fun f : Module.End R H ↦ f h₄) (act.r5 g₁ g₂ g₃)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hact
      simp only [baseChangeAlgebra_bracket_tmul, bcTrilin_tmul, bcBilin_tmul]
      simp only [tmul_eq_smul_inl]
      rw [show s₁ * (s₂ * s₃) * s₄ = s₁ * s₂ * s₃ * s₄ by ring,
        show s₂ * (s₁ * s₃ * s₄) = s₁ * s₂ * s₃ * s₄ by ring,
        show s₃ * (s₁ * s₂ * s₄) = s₁ * s₂ * s₃ * s₄ by ring]
      simp only [← smul_sub, ← inl_sub, hact, sub_self]
  r6 u v x y := LinearMap.ext fun w ↦ eq_of_sub_eq_zero <| eq_zero_of_add₅ u v x y w
    (fun u v x y w ↦ (bcTrilin act.derivOp u v (bcTrilin act.theta x y w) -
        bcTrilin act.theta x y (bcTrilin act.derivOp u v w)) -
      (bcTrilin act.theta ((baseChangeAlgebra S LYG).triple u v x) y w +
        bcTrilin act.theta x ((baseChangeAlgebra S LYG).triple u v y) w))
    (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by simp only [map_add]; abel) fun s₁ g₁ s₂ g₂ s₃ g₃ s₄ g₄ s₅ h₅ ↦ by
      have hact := congrArg (fun f : Module.End R H ↦ f h₅) (act.r6 g₁ g₂ g₃ g₄)
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at hact
      simp only [baseChangeAlgebra_triple_tmul, bcTrilin_tmul]
      simp only [tmul_eq_smul_inl]
      rw [show s₁ * s₂ * (s₃ * s₄ * s₅) = s₁ * s₂ * s₃ * s₄ * s₅ by ring,
        show s₃ * s₄ * (s₁ * s₂ * s₅) = s₁ * s₂ * s₃ * s₄ * s₅ by ring,
        show s₃ * (s₁ * s₂ * s₄) * s₅ = s₁ * s₂ * s₃ * s₄ * s₅ by ring]
      simp only [← smul_add, ← smul_sub, ← inl_add, ← inl_sub, hact, sub_self]
  r7 u x y z := LinearMap.ext fun w ↦ eq_of_sub_eq_zero <| eq_zero_of_add₅ u x y z w
    (fun u x y z w ↦ bcTrilin act.theta u ((baseChangeAlgebra S LYG).triple x y z) w -
      (bcTrilin act.theta y z (bcTrilin act.theta u x w) -
        bcTrilin act.theta x z (bcTrilin act.theta u y w) +
        bcTrilin act.derivOp x y (bcTrilin act.theta u z w)))
    (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ _ _ ↦ by simp only [map_add]; abel) fun s₁ g₁ s₂ g₂ s₃ g₃ s₄ g₄ s₅ h₅ ↦ by
      have hact := congrArg (fun f : Module.End R H ↦ f h₅) (act.r7 g₁ g₂ g₃ g₄)
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at hact
      simp only [baseChangeAlgebra_triple_tmul, bcTrilin_tmul]
      simp only [tmul_eq_smul_inl]
      rw [show s₁ * (s₂ * s₃ * s₄) * s₅ = s₁ * s₂ * s₃ * s₄ * s₅ by ring,
        show s₃ * s₄ * (s₁ * s₂ * s₅) = s₁ * s₂ * s₃ * s₄ * s₅ by ring,
        show s₂ * s₄ * (s₁ * s₃ * s₅) = s₁ * s₂ * s₃ * s₄ * s₅ by ring,
        show s₂ * s₃ * (s₁ * s₄ * s₅) = s₁ * s₂ * s₃ * s₄ * s₅ by ring]
      simp only [← smul_add, ← smul_sub, ← inl_add, ← inl_sub, hact, sub_self]
  rho_mem_center' x u := (baseChangeAlgebra S LYH).mem_center_iff.mpr
    ⟨fun v ↦ eq_zero_of_add₃ x u v
        (fun x u v ↦ (baseChangeAlgebra S LYH).bracket (bcBilin act.rho x u) v)
        (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ _ ↦ by simp only [map_add]) fun s₁ g₁ s₂ h₁ s₃ h₂ ↦ by
          rw [bcBilin_tmul, baseChangeAlgebra_bracket_tmul, act.bracket_rho_left,
            tmul_eq_smul_inl, inl_zero, smul_zero],
     fun v w ↦ eq_zero_of_add₄ x u v w
        (fun x u v w ↦ (baseChangeAlgebra S LYH).triple (bcBilin act.rho x u) v w)
        (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ _ _ ↦ by simp only [map_add]) fun s₁ g₁ s₂ h₁ s₃ h₂ s₄ h₃ ↦ by
          rw [bcBilin_tmul, baseChangeAlgebra_triple_tmul, act.triple_rho_left,
            tmul_eq_smul_inl, inl_zero, smul_zero],
     fun v w ↦ eq_zero_of_add₄ x u v w
        (fun x u v w ↦ (baseChangeAlgebra S LYH).triple v w (bcBilin act.rho x u))
        (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ _ _ ↦ by simp only [map_add])
        (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        fun s₁ g₁ s₂ h₁ s₃ h₂ s₄ h₃ ↦ by
          rw [bcBilin_tmul, baseChangeAlgebra_triple_tmul, act.triple_rho_right,
            tmul_eq_smul_inl, inl_zero, smul_zero]⟩
  theta_mem_center' x y u := (baseChangeAlgebra S LYH).mem_center_iff.mpr
    ⟨fun v ↦ eq_zero_of_add₄ x y u v
        (fun x y u v ↦ (baseChangeAlgebra S LYH).bracket (bcTrilin act.theta x y u) v)
        (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ _ _ ↦ by simp only [map_add]) fun s₁ g₁ s₂ g₂ s₃ h₁ s₄ h₂ ↦ by
          rw [bcTrilin_tmul, baseChangeAlgebra_bracket_tmul, act.bracket_theta_left,
            tmul_eq_smul_inl, inl_zero, smul_zero],
     fun v w ↦ eq_zero_of_add₅ x y u v w
        (fun x y u v w ↦ (baseChangeAlgebra S LYH).triple (bcTrilin act.theta x y u) v w)
        (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ _ _ _ ↦ by simp only [map_add]) fun s₁ g₁ s₂ g₂ s₃ h₁ s₄ h₂ s₅ h₃ ↦ by
          rw [bcTrilin_tmul, baseChangeAlgebra_triple_tmul, act.triple_theta_left,
            tmul_eq_smul_inl, inl_zero, smul_zero],
     fun v w ↦ eq_zero_of_add₅ x y u v w
        (fun x y u v w ↦ (baseChangeAlgebra S LYH).triple v w (bcTrilin act.theta x y u))
        (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ _ _ _ ↦ by simp only [map_add])
        (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        fun s₁ g₁ s₂ g₂ s₃ h₁ s₄ h₂ s₅ h₃ ↦ by
          rw [bcTrilin_tmul, baseChangeAlgebra_triple_tmul, act.triple_theta_right,
            tmul_eq_smul_inl, inl_zero, smul_zero]⟩
  rho_bracket_eq_zero' x u v :=
    eq_zero_of_add₃ x u v (fun x u v ↦ bcBilin act.rho x ((baseChangeAlgebra S LYH).bracket u v))
      (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ _ ↦ by simp only [map_add]) fun s₁ g₁ s₂ h₁ s₃ h₂ ↦ by
        rw [baseChangeAlgebra_bracket_tmul, bcBilin_tmul, act.rho_bracket_eq_zero,
          tmul_eq_smul_inl, inl_zero, smul_zero]
  theta_bracket_eq_zero' x y u v :=
    eq_zero_of_add₄ x y u v
      (fun x y u v ↦ bcTrilin act.theta x y ((baseChangeAlgebra S LYH).bracket u v))
      (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ _ _ ↦ by simp only [map_add]) fun s₁ g₁ s₂ g₂ s₃ h₁ s₄ h₂ ↦ by
        rw [baseChangeAlgebra_bracket_tmul, bcTrilin_tmul, act.theta_bracket_eq_zero,
          tmul_eq_smul_inl, inl_zero, smul_zero]
  rho_triple_eq_zero' x u v w :=
    eq_zero_of_add₄ x u v w
      (fun x u v w ↦ bcBilin act.rho x ((baseChangeAlgebra S LYH).triple u v w))
      (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ _ _ ↦ by simp only [map_add]) fun s₁ g₁ s₂ h₁ s₃ h₂ s₄ h₃ ↦ by
        rw [baseChangeAlgebra_triple_tmul, bcBilin_tmul, act.rho_triple_eq_zero,
          tmul_eq_smul_inl, inl_zero, smul_zero]
  theta_triple_eq_zero' x y u v w :=
    eq_zero_of_add₅ x y u v w
      (fun x y u v w ↦ bcTrilin act.theta x y ((baseChangeAlgebra S LYH).triple u v w))
      (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ _ _ _ ↦ by simp only [map_add]) fun s₁ g₁ s₂ g₂ s₃ h₁ s₄ h₂ s₅ h₃ ↦ by
        rw [baseChangeAlgebra_triple_tmul, bcTrilin_tmul, act.theta_triple_eq_zero,
          tmul_eq_smul_inl, inl_zero, smul_zero]

section ActionBaseChangeAPI

variable {S : Type u'} [CommRing S] [Algebra R S]

/-- Definitional equality for `(baseChangeAction S act).rho`. -/
theorem baseChangeAction_rho (act : LieYamaguti.Action LYG LYH) :
    (baseChangeAction S act).rho = bcBilin act.rho := by rfl

/-- Definitional equality for `(baseChangeAction S act).theta`. -/
theorem baseChangeAction_theta (act : LieYamaguti.Action LYG LYH) :
    (baseChangeAction S act).theta = bcTrilin act.theta := by rfl

/-- Definitional equality for `(baseChangeAction S act).derivOp`. -/
theorem baseChangeAction_derivOp (act : LieYamaguti.Action LYG LYH) :
    (baseChangeAction S act).derivOp = bcTrilin act.derivOp := by rfl

/-- Action `rho` of `baseChangeAction S act` on pure tensors. -/
@[simp] theorem baseChangeAction_rho_tmul (act : LieYamaguti.Action LYG LYH)
    (s₁ s₂ : S) (x : G) (u : H) :
    (baseChangeAction S act).rho (tmul s₁ x) (tmul s₂ u) = tmul (s₁ * s₂) (act.rho x u) :=
  bcBilin_tmul _ s₁ s₂ x u

/-- Action `theta` of `baseChangeAction S act` on pure tensors. -/
@[simp] theorem baseChangeAction_theta_tmul (act : LieYamaguti.Action LYG LYH)
    (s₁ s₂ s₃ : S) (x y : G) (u : H) :
    (baseChangeAction S act).theta (tmul s₁ x) (tmul s₂ y) (tmul s₃ u) =
      tmul (s₁ * s₂ * s₃) (act.theta x y u) :=
  bcTrilin_tmul _ s₁ s₂ s₃ x y u

/-- Action `derivOp` of `baseChangeAction S act` on pure tensors. -/
@[simp] theorem baseChangeAction_derivOp_tmul (act : LieYamaguti.Action LYG LYH)
    (s₁ s₂ s₃ : S) (x y : G) (u : H) :
    (baseChangeAction S act).derivOp (tmul s₁ x) (tmul s₂ y) (tmul s₃ u) =
      tmul (s₁ * s₂ * s₃) (act.derivOp x y u) :=
  bcTrilin_tmul _ s₁ s₂ s₃ x y u

/-- Action `rho` of `baseChangeAction S act` on canonical inclusions `inl`. -/
@[simp] theorem baseChangeAction_rho_inl (act : LieYamaguti.Action LYG LYH)
    (x : G) (u : H) :
    (baseChangeAction S act).rho (inl x) (inl u) = inl (act.rho x u) := by
  have h := baseChangeAction_rho_tmul (S := S) act 1 1 x u
  rwa [one_mul] at h

/-- Action `theta` of `baseChangeAction S act` on canonical inclusions `inl`. -/
@[simp] theorem baseChangeAction_theta_inl (act : LieYamaguti.Action LYG LYH)
    (x y : G) (u : H) :
    (baseChangeAction S act).theta (inl x) (inl y) (inl u) = inl (act.theta x y u) := by
  have h := baseChangeAction_theta_tmul (S := S) act 1 1 1 x y u
  rwa [one_mul, one_mul] at h

/-- Action `derivOp` of `baseChangeAction S act` on canonical inclusions `inl`. -/
@[simp] theorem baseChangeAction_derivOp_inl (act : LieYamaguti.Action LYG LYH)
    (x y : G) (u : H) :
    (baseChangeAction S act).derivOp (inl x) (inl y) (inl u) = inl (act.derivOp x y u) := by
  have h := baseChangeAction_derivOp_tmul (S := S) act 1 1 1 x y u
  rwa [one_mul, one_mul] at h

end ActionBaseChangeAPI

end ActionBaseChange

end BaseChangeYamaguti

end BaseChange

section RBOFailureDefects

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}

/-- Binary weight-`1` relative Rota–Baxter defect
`[T x, T y]_G - T (ρ(T x) y - ρ(T y) x + [x, y]_H)`. -/
def rboBinaryDefect (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) :
    H →ₗ[R] H →ₗ[R] G :=
  LinearMap.mk₂ R
    (fun x y ↦ LYG.bracket (T x) (T y) - T (act.rho (T x) y - act.rho (T y) x + LYH.bracket x y))
    (fun _ _ _ ↦ by simp only [map_add, map_sub, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply]
      rw [← smul_sub, ← smul_add, map_smul, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, map_sub, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply]
      rw [← smul_sub, ← smul_add, map_smul, smul_sub])

/-- Ternary weight-`1` relative Rota–Baxter defect packaged as an `R`-trilinear map. -/
def rboTernaryDefect (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) :
    H →ₗ[R] H →ₗ[R] H →ₗ[R] G where
  toFun x := LinearMap.mk₂ R
    (fun y z ↦ LYG.triple (T x) (T y) (T z) -
      T (act.derivOp (T x) (T y) z + act.theta (T y) (T z) x -
        act.theta (T x) (T z) y + LYH.triple x y z))
    (fun _ _ _ ↦ by simp only [map_add, map_sub, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply]
      rw [← smul_add, ← smul_sub, ← smul_add, map_smul, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, map_sub, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by
      simp only [map_smul, LinearMap.smul_apply]
      rw [← smul_add, ← smul_sub, ← smul_add, map_smul, smul_sub])
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, map_add, map_sub]; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, RingHom.id_apply, map_smul]
    rw [← smul_add, ← smul_sub, ← smul_add, map_smul, smul_sub]

/-- Definitional formula for `rboBinaryDefect`. -/
theorem rboBinaryDefect_def (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) (x y : H) :
    rboBinaryDefect act T x y =
      LYG.bracket (T x) (T y) - T (act.rho (T x) y - act.rho (T y) x + LYH.bracket x y) := by
  rfl

/-- Pointwise evaluation of `rboBinaryDefect`. -/
@[simp] theorem rboBinaryDefect_apply (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (x y : H) :
    rboBinaryDefect act T x y =
      LYG.bracket (T x) (T y) - T (act.rho (T x) y - act.rho (T y) x + LYH.bracket x y) := by
  rfl

/-- Definitional formula for `rboTernaryDefect`. -/
theorem rboTernaryDefect_def (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) (x y z : H) :
    rboTernaryDefect act T x y z = LYG.triple (T x) (T y) (T z) -
      T (act.derivOp (T x) (T y) z + act.theta (T y) (T z) x -
        act.theta (T x) (T z) y + LYH.triple x y z) := by
  rfl

/-- Pointwise evaluation of `rboTernaryDefect`. -/
@[simp] theorem rboTernaryDefect_apply (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (x y z : H) :
    rboTernaryDefect act T x y z = LYG.triple (T x) (T y) (T z) -
      T (act.derivOp (T x) (T y) z + act.theta (T y) (T z) x -
        act.theta (T x) (T z) y + LYH.triple x y z) := by
  rfl

/-- Double diagonal `2 • rboBinaryDefect act T x x = 0` over any commutative ring `R`. -/
theorem two_nsmul_rboBinaryDefect_self (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (x : H) : 2 • rboBinaryDefect act T x x = 0 := by
  have hG := LYG.two_nsmul_bracket_self (T x)
  have hH := LYH.two_nsmul_bracket_self x
  rw [two_nsmul] at hG hH ⊢
  simp only [rboBinaryDefect_apply, sub_self, zero_add]
  calc (LYG.bracket (T x) (T x) - T (LYH.bracket x x)) +
        (LYG.bracket (T x) (T x) - T (LYH.bracket x x))
      = (LYG.bracket (T x) (T x) + LYG.bracket (T x) (T x)) -
          T (LYH.bracket x x + LYH.bracket x x) := by rw [map_add]; abel
    _ = 0 := by rw [hG, hH, map_zero, sub_self]

/-- Double diagonal `2 • rboTernaryDefect act T x x z = 0` over any commutative ring `R`. -/
theorem two_nsmul_rboTernaryDefect_self (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (x z : H) : 2 • rboTernaryDefect act T x x z = 0 := by
  have hG := LYG.two_nsmul_triple_self_left (T x) (T z)
  have hD := congrArg (fun f : Module.End R H ↦ f z) (act.two_nsmul_derivOp_self (T x))
  have hH := LYH.two_nsmul_triple_self_left x z
  rw [two_nsmul] at hG hH ⊢
  rw [two_nsmul, LinearMap.add_apply, LinearMap.zero_apply] at hD
  simp only [rboTernaryDefect_apply, add_sub_cancel_right]
  calc (LYG.triple (T x) (T x) (T z) - T (act.derivOp (T x) (T x) z + LYH.triple x x z)) +
        (LYG.triple (T x) (T x) (T z) - T (act.derivOp (T x) (T x) z + LYH.triple x x z))
      = (LYG.triple (T x) (T x) (T z) + LYG.triple (T x) (T x) (T z)) -
          T ((act.derivOp (T x) (T x) z + act.derivOp (T x) (T x) z) +
            (LYH.triple x x z + LYH.triple x x z)) := by
        simp only [map_add]; abel
    _ = 0 := by rw [hG, hD, hH, zero_add, map_zero, sub_self]

/-- Diagonal vanishing `rboBinaryDefect act T x x = 0` when `2` is invertible in `R`. -/
theorem rboBinaryDefect_self [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (x : H) : rboBinaryDefect act T x x = 0 := by
  simp [LYG.bracket_self, LYH.bracket_self]

/-- Diagonal vanishing `rboTernaryDefect act T x x z = 0` when `2` is invertible in `R`. -/
theorem rboTernaryDefect_self [Invertible (2 : R)] (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) (x z : H) : rboTernaryDefect act T x x z = 0 := by
  simp [LYG.triple_self_left, act.derivOp_self, LYH.triple_self_left]

/-- Diagonal vanishing `rboBinaryDefect act T x x = 0` when `G` is additively torsion-free. -/
theorem rboBinaryDefect_self_of_isAddTorsionFree [IsAddTorsionFree G]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) (x : H) :
    rboBinaryDefect act T x x = 0 :=
  two_nsmul_eq_zero.mp (two_nsmul_rboBinaryDefect_self act T x)

/-- Diagonal vanishing `rboTernaryDefect act T x x z = 0` when `G` is additively torsion-free. -/
theorem rboTernaryDefect_self_of_isAddTorsionFree [IsAddTorsionFree G]
    (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G) (x z : H) :
    rboTernaryDefect act T x x z = 0 :=
  two_nsmul_eq_zero.mp (two_nsmul_rboTernaryDefect_self act T x z)

/-- Weight-`1` relative Rota–Baxter characterization via vanishing of `rboBinaryDefect` and
`rboTernaryDefect`. -/
theorem isRelativeRotaBaxterOp_one_iff_defect (act : LieYamaguti.Action LYG LYH)
    (T : H →ₗ[R] G) :
    LieYamaguti.IsRelativeRotaBaxterOp act 1 T ↔
      (∀ u v : H, rboBinaryDefect act T u v = 0) ∧
      (∀ u v w : H, rboTernaryDefect act T u v w = 0) := by
  rw [LieYamaguti.isRelativeRotaBaxterOp_iff]
  simp only [one_smul, one_mul, rboBinaryDefect_apply, rboTernaryDefect_apply, sub_eq_zero]

/-- A `BaseChangeYamaguti` linear map `T_S` is a weight-`1` relative Rota–Baxter operator iff its
defects vanish on all embedded elements `inl u, inl v, inl w`. -/
theorem isRelativeRotaBaxterOp_baseChange_iff_inl {S : Type u'} [CommRing S] [Algebra R S]
    (act : LieYamaguti.Action LYG LYH)
    (T_S : BaseChangeYamaguti R S H →ₗ[S] BaseChangeYamaguti R S G) :
    LieYamaguti.IsRelativeRotaBaxterOp (BaseChangeYamaguti.baseChangeAction S act) 1 T_S ↔
      (∀ u v : H, rboBinaryDefect (BaseChangeYamaguti.baseChangeAction S act) T_S
        (BaseChangeYamaguti.inl u) (BaseChangeYamaguti.inl v) = 0) ∧
      (∀ u v w : H, rboTernaryDefect (BaseChangeYamaguti.baseChangeAction S act) T_S
        (BaseChangeYamaguti.inl u) (BaseChangeYamaguti.inl v) (BaseChangeYamaguti.inl w) = 0) := by
  rw [isRelativeRotaBaxterOp_one_iff_defect]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun u v ↦ h1 _ _, fun u v w ↦ h2 _ _ _⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · intro x y
    refine BaseChangeYamaguti.eq_zero_of_add₂ x y
      (fun a b ↦ rboBinaryDefect (BaseChangeYamaguti.baseChangeAction S act) T_S a b)
      (fun a b y ↦ map_add (rboBinaryDefect _ T_S) a b ▸ LinearMap.add_apply _ _ y)
      (fun x a b ↦ map_add (rboBinaryDefect _ T_S x) a b) fun s₁ u s₂ v ↦ ?_
    simp [BaseChangeYamaguti.tmul_eq_smul_inl, h1 u v]
  · intro x y z
    refine BaseChangeYamaguti.eq_zero_of_add₃ x y z
      (fun a b c ↦ rboTernaryDefect (BaseChangeYamaguti.baseChangeAction S act) T_S a b c)
      (fun a b y z ↦ by rw [map_add, LinearMap.add_apply, LinearMap.add_apply])
      (fun x a b z ↦ by rw [map_add, LinearMap.add_apply])
      (fun x y a b ↦ map_add (rboTernaryDefect _ T_S x y) a b) fun s₁ u s₂ v s₃ w ↦ ?_
    simp [BaseChangeYamaguti.tmul_eq_smul_inl, h2 u v w]

end RBOFailureDefects

section PolyAndTruncatedPolynomials

variable (R : Type u) [CommRing R]

/-- Truncated polynomial ring `R[t] / (t^(n+1))`. -/
abbrev TruncPoly (n : ℕ) : Type u :=
  R[X] ⧸ Ideal.span {(Polynomial.X : R[X]) ^ (n + 1)}

/-- Indeterminate `t = X mod (X^(n+1))` in `TruncPoly R n`. -/
noncomputable def truncX (n : ℕ) : TruncPoly R n :=
  Ideal.Quotient.mk _ Polynomial.X

@[simp] theorem truncX_pow_succ_eq_zero (n : ℕ) : truncX R n ^ (n + 1) = 0 := by
  rw [truncX, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl

variable {R} in
theorem truncX_pow_eq_zero_of_lt {n k : ℕ} (hk : n < k) : truncX R n ^ k = 0 := by
  rw [show k = (n + 1) + (k - (n + 1)) by omega, pow_add, truncX_pow_succ_eq_zero, zero_mul]

/-- `R`-linear coefficient extraction `TruncPoly R n →ₗ[R] R` at degree `k` (zero for `k > n`).
-/
noncomputable def truncCoeff (n k : ℕ) : TruncPoly R n →ₗ[R] R :=
  if hk : k ≤ n then
    (Ideal.span {(Polynomial.X : R[X]) ^ (n + 1)}).restrictScalars R |>.liftQ
      (Polynomial.lcoeff R k) fun p hp ↦ by
        change p ∈ Ideal.span {(Polynomial.X : R[X]) ^ (n + 1)} at hp
        rw [Ideal.mem_span_singleton] at hp; rcases hp with ⟨q, rfl⟩
        rw [LinearMap.mem_ker, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow_mul']
        simp [show ¬ n < k by omega]
  else 0

section CoeffOps

variable {R} {M : Type v} [AddCommGroup M] [Module R M]

/-- Coefficient extraction on `BaseChangeYamaguti R R[X] M` at degree `k`. -/
noncomputable def polyCoeffVal (k : ℕ) (x : BaseChangeYamaguti R R[X] M) : M :=
  TensorProduct.lid R M ((Polynomial.lcoeff R k).rTensor M x.val)

@[simp] theorem polyCoeffVal_zero (k : ℕ) :
    polyCoeffVal k (0 : BaseChangeYamaguti R R[X] M) = 0 := by simp [polyCoeffVal]
@[simp] theorem polyCoeffVal_add (k : ℕ) (x y : BaseChangeYamaguti R R[X] M) :
    polyCoeffVal k (x + y) = polyCoeffVal k x + polyCoeffVal k y := by simp [polyCoeffVal]
@[simp] theorem polyCoeffVal_sub (k : ℕ) (x y : BaseChangeYamaguti R R[X] M) :
    polyCoeffVal k (x - y) = polyCoeffVal k x - polyCoeffVal k y := by simp [polyCoeffVal]
@[simp] theorem polyCoeffVal_neg (k : ℕ) (x : BaseChangeYamaguti R R[X] M) :
    polyCoeffVal k (-x) = -polyCoeffVal k x := by simp [polyCoeffVal]
@[simp] theorem polyCoeffVal_tmul (k : ℕ) (p : R[X]) (m : M) :
    polyCoeffVal k (BaseChangeYamaguti.tmul (R := R) p m) = p.coeff k • m := by simp [polyCoeffVal]
@[simp] theorem polyCoeffVal_inl (k : ℕ) (m : M) :
    polyCoeffVal k (BaseChangeYamaguti.inl (R := R) (S := R[X]) m) = if k = 0 then m else 0 := by
  change polyCoeffVal k (BaseChangeYamaguti.tmul (R := R) 1 m) = _
  rw [polyCoeffVal_tmul, Polynomial.coeff_one]; split_ifs <;> simp
@[simp] theorem polyCoeffVal_X_pow_smul_inl (k d : ℕ) (m : M) :
    polyCoeffVal k ((Polynomial.X : R[X]) ^ d •
      BaseChangeYamaguti.inl (R := R) (S := R[X]) m) = if d = k then m else 0 := by
  rw [← BaseChangeYamaguti.tmul_eq_smul_inl, polyCoeffVal_tmul, Polynomial.coeff_X_pow]
  by_cases h : k = d
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim,
      ite_eq_right_iff.mpr fun hc ↦ (h hc.symm).elim, zero_smul]

theorem truncCoeff_of_lt {n k : ℕ} (hk : n < k) : truncCoeff R n k = 0 := by
  have hkn : ¬ k ≤ n := Nat.not_le.mpr hk; simp [truncCoeff, hkn]

theorem truncCoeff_mk {n k : ℕ} (hk : k ≤ n) (p : R[X]) :
    truncCoeff R n k (Ideal.Quotient.mk _ p) = p.coeff k := by
  simp [truncCoeff, hk]; rfl

@[simp] theorem truncCoeff_one {n k : ℕ} (hk : k ≤ n) :
    truncCoeff R n k 1 = if k = 0 then 1 else 0 := by
  simpa [Polynomial.coeff_one] using truncCoeff_mk hk (1 : R[X])

@[simp] theorem truncCoeff_X_pow {n k : ℕ} (hk : k ≤ n) (j : ℕ) :
    truncCoeff R n k (truncX R n ^ j) = if j = k then 1 else 0 := by
  rw [show truncX R n ^ j = Ideal.Quotient.mk _ ((Polynomial.X : R[X]) ^ j) from
      by rw [truncX, ← map_pow],
    truncCoeff_mk hk, Polynomial.coeff_X_pow]
  by_cases hjk : k = j
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]

theorem truncCoeff_mul {n k : ℕ} (hk : k ≤ n) (a b : TruncPoly R n) :
    truncCoeff R n k (a * b) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
      truncCoeff R n ij.1 a * truncCoeff R n ij.2 b := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, truncCoeff_mk hk, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [truncCoeff_mk (by omega), truncCoeff_mk (by omega)]

private theorem truncCoeff_mul3 {n s : ℕ} (hs : s ≤ n) (s₁ s₂ s₃ : TruncPoly R n) :
    truncCoeff R n s (s₁ * s₂ * s₃) =
      ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal s,
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
          truncCoeff R n ij.1 s₁ * truncCoeff R n ij.2 s₂ * truncCoeff R n pq.2 s₃ := by
  rw [truncCoeff_mul hs]; refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  have hmem := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
  rw [truncCoeff_mul (by omega), Finset.sum_mul]

theorem trunc_eq_sum {n : ℕ} (x : TruncPoly R n) :
    x = ∑ k : Fin (n + 1), truncCoeff R n k.val x • truncX R n ^ k.val := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  set N := max (p.natDegree + 1) (n + 1)
  have h1 : (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : R[X]) ^ (n + 1)}) p : TruncPoly R n) =
      ∑ i ∈ Finset.range N, p.coeff i • truncX R n ^ i := by
    have hp := congrArg (Ideal.Quotient.mkₐ R (Ideal.span {(Polynomial.X : R[X]) ^ (n + 1)}))
      p.as_sum_range_C_mul_X_pow
    simp only [map_sum, map_mul, map_pow, Ideal.Quotient.mkₐ_eq_mk] at hp
    have hp' : (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : R[X]) ^ (n + 1)}) p :
        TruncPoly R n) = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • truncX R n ^ i :=
      hp.trans (Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def]; rfl)
    rw [hp']
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi2 ↦ ?_
    rw [Finset.mem_range] at hi2
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_smul]
  have h2 : ∑ k : Fin (n + 1), truncCoeff R n k.val (Ideal.Quotient.mk _ p) • truncX R n ^ k.val =
      ∑ i ∈ Finset.range N, p.coeff i • truncX R n ^ i := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ truncCoeff R n k _ • truncX R n ^ k) (n + 1)]
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
      (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi2 ↦ ?_)
    · rw [Finset.mem_range] at hk; rw [truncCoeff_mk (by omega)]
    · rw [Finset.mem_range] at hi2; rw [truncX_pow_eq_zero_of_lt (by omega), smul_zero]
  exact h1.trans h2.symm

/-- Degree-`k` coefficient extraction `BaseChangeYamaguti R (TruncPoly R n) M → M`. -/
noncomputable def truncVal (n k : ℕ) (x : BaseChangeYamaguti R (TruncPoly R n) M) : M :=
  TensorProduct.lid R M ((truncCoeff R n k).rTensor M x.val)

@[simp] theorem truncVal_zero (n k : ℕ) :
    truncVal n k (0 : BaseChangeYamaguti R (TruncPoly R n) M) = 0 := by simp [truncVal]
@[simp] theorem truncVal_add (n k : ℕ) (x y : BaseChangeYamaguti R (TruncPoly R n) M) :
    truncVal n k (x + y) = truncVal n k x + truncVal n k y := by simp [truncVal]
@[simp] theorem truncVal_sub (n k : ℕ) (x y : BaseChangeYamaguti R (TruncPoly R n) M) :
    truncVal n k (x - y) = truncVal n k x - truncVal n k y := by simp [truncVal]
@[simp] theorem truncVal_neg (n k : ℕ) (x : BaseChangeYamaguti R (TruncPoly R n) M) :
    truncVal n k (-x) = -truncVal n k x := by simp [truncVal]
@[simp] theorem truncVal_sum {ι : Type*} (s : Finset ι) (n k : ℕ)
    (f : ι → BaseChangeYamaguti R (TruncPoly R n) M) :
    truncVal n k (∑ i ∈ s, f i) = ∑ i ∈ s, truncVal n k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

@[simp] theorem truncVal_tmul (n k : ℕ) (s : TruncPoly R n) (m : M) :
    truncVal n k (BaseChangeYamaguti.tmul (R := R) s m) = truncCoeff R n k s • m := by
  simp [truncVal]

@[simp] theorem truncVal_inl {n k : ℕ} (hk : k ≤ n) (m : M) :
    truncVal n k (BaseChangeYamaguti.inl (R := R) (S := TruncPoly R n) m) =
      if k = 0 then m else 0 := by
  change truncVal n k (BaseChangeYamaguti.tmul (R := R) (1 : TruncPoly R n) m) = _
  rw [truncVal_tmul, truncCoeff_one hk]; split_ifs <;> simp

@[simp] theorem truncVal_X_pow_smul_inl {n k : ℕ} (hk : k ≤ n) (d : ℕ) (m : M) :
    truncVal n k (truncX R n ^ d • BaseChangeYamaguti.inl (R := R) (S := TruncPoly R n) m) =
      if d = k then m else 0 := by
  rw [← BaseChangeYamaguti.tmul_eq_smul_inl, truncVal_tmul, truncCoeff_X_pow hk]
  split_ifs <;> simp

theorem baseChange_truncPoly_eq_sum {n : ℕ} (x : BaseChangeYamaguti R (TruncPoly R n) M) :
    x = ∑ k : Fin (n + 1),
      truncX R n ^ k.val • BaseChangeYamaguti.inl (R := R) (truncVal n k.val x) := by
  induction x using BaseChangeYamaguti.inductionOn with
  | tmul_case s m =>
    simp_rw [truncVal_tmul]
    conv_lhs => rw [trunc_eq_sum s, BaseChangeYamaguti.tmul_eq_smul_inl, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [BaseChangeYamaguti.inl_smul, ← mul_smul, Algebra.smul_def, mul_comm]
  | add a b ha hb =>
    simp only [truncVal_add, BaseChangeYamaguti.inl_add, smul_add, Finset.sum_add_distrib]
    rw [← ha, ← hb]

theorem baseChange_truncPoly_ext {n : ℕ} {x y : BaseChangeYamaguti R (TruncPoly R n) M} :
    x = y ↔ ∀ k : ℕ, k ≤ n → truncVal n k x = truncVal n k y := by
  refine ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  rw [baseChange_truncPoly_eq_sum x, baseChange_truncPoly_eq_sum y]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [h k.val (Nat.le_of_lt_succ k.isLt)]

variable (R M) in
/-- Canonical `R`-linear equivalence `BaseChangeYamaguti R (TruncPoly R n) M ≃ₗ[R] (Fin (n+1) → M)`.
-/
noncomputable def truncPolyEquiv (n : ℕ) :
    BaseChangeYamaguti R (TruncPoly R n) M ≃ₗ[R] (Fin (n + 1) → M) where
  toFun x k := truncVal n k.val x
  map_add' _ _ := funext fun _ ↦ truncVal_add _ _ _ _
  map_smul' r x := funext fun k ↦ by
    change truncVal n k.val (r • x) = r • truncVal n k.val x
    rw [← algebraMap_smul (TruncPoly R n) r x]
    induction x using BaseChangeYamaguti.inductionOn with
    | tmul_case s m =>
      have hm : (algebraMap R (TruncPoly R n) r • BaseChangeYamaguti.tmul (R := R) s m) =
          BaseChangeYamaguti.tmul (R := R) (algebraMap R (TruncPoly R n) r * s) m := by
        rw [BaseChangeYamaguti.tmul_eq_smul_inl, BaseChangeYamaguti.tmul_eq_smul_inl, ← mul_smul]
      rw [hm, truncVal_tmul, truncVal_tmul, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_smul]
    | add a b ha hb => simp only [smul_add, truncVal_add, ha, hb]
  invFun f := ∑ k : Fin (n + 1), truncX R n ^ k.val • BaseChangeYamaguti.inl (R := R) (f k)
  left_inv x := (baseChange_truncPoly_eq_sum x).symm
  right_inv f := funext fun j ↦ by
    simp only [truncVal_sum, truncVal_X_pow_smul_inl (Nat.le_of_lt_succ j.isLt)]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Fin.val_inj.not.mpr hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim

@[simp] theorem truncPolyEquiv_apply (n : ℕ) (x : BaseChangeYamaguti R (TruncPoly R n) M)
    (k : Fin (n + 1)) :
    truncPolyEquiv R M n x k = truncVal n k.val x := by rfl

@[simp] theorem truncPolyEquiv_symm_apply (n : ℕ) (f : Fin (n + 1) → M) :
    (truncPolyEquiv R M n).symm f =
      ∑ k : Fin (n + 1), truncX R n ^ k.val • BaseChangeYamaguti.inl (R := R) (f k) := by rfl

end CoeffOps

end PolyAndTruncatedPolynomials

section TruncPolyOperations

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]

private theorem truncVal_bilin {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    {n s : ℕ} (hs : s ≤ n) (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (BS : BaseChangeYamaguti R (TruncPoly R n) M₁ →ₗ[TruncPoly R n]
      BaseChangeYamaguti R (TruncPoly R n) M₂ →ₗ[TruncPoly R n]
      BaseChangeYamaguti R (TruncPoly R n) M₃)
    (htmul : ∀ (s₁ s₂ : TruncPoly R n) (a : M₁) (b : M₂),
      BS (BaseChangeYamaguti.tmul s₁ a) (BaseChangeYamaguti.tmul s₂ b) =
        BaseChangeYamaguti.tmul (s₁ * s₂) (B a b))
    (x : BaseChangeYamaguti R (TruncPoly R n) M₁)
    (y : BaseChangeYamaguti R (TruncPoly R n) M₂) :
    truncVal n s (BS x y) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s,
      B (truncVal n ij.1 x) (truncVal n ij.2 y) := by
  apply eq_of_sub_eq_zero
  refine BaseChangeYamaguti.eq_zero_of_add₂ x y
    (fun x y ↦ truncVal n s (BS x y) -
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s, B (truncVal n ij.1 x) (truncVal n ij.2 y))
    (fun _ _ _ ↦ by
      simp only [map_add, LinearMap.add_apply, truncVal_add, Finset.sum_add_distrib]; abel)
    (fun _ _ _ ↦ by simp only [map_add, truncVal_add, Finset.sum_add_distrib]; abel)
    fun s₁ g₁ s₂ g₂ ↦ by
      simp only [htmul, truncVal_tmul, truncCoeff_mul hs, Finset.sum_smul, map_smul,
        LinearMap.smul_apply, smul_smul]
      have hcm : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal s,
          (truncCoeff R n x.1 s₁ * truncCoeff R n x.2 s₂) • B g₁ g₂) =
          ∑ x ∈ Finset.HasAntidiagonal.antidiagonal s,
            (truncCoeff R n x.2 s₂ * truncCoeff R n x.1 s₁) • B g₁ g₂ :=
        Finset.sum_congr rfl fun ij _ ↦ by rw [mul_comm]
      rw [hcm, sub_self]

private theorem truncVal_trilin {M₁ M₂ M₃ M₄ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup M₄] [Module R M₄]
    {n s : ℕ} (hs : s ≤ n) (T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] M₄)
    (TS : BaseChangeYamaguti R (TruncPoly R n) M₁ →ₗ[TruncPoly R n]
      BaseChangeYamaguti R (TruncPoly R n) M₂ →ₗ[TruncPoly R n]
      BaseChangeYamaguti R (TruncPoly R n) M₃ →ₗ[TruncPoly R n]
      BaseChangeYamaguti R (TruncPoly R n) M₄)
    (htmul : ∀ (s₁ s₂ s₃ : TruncPoly R n) (a : M₁) (b : M₂) (c : M₃),
      TS (BaseChangeYamaguti.tmul s₁ a) (BaseChangeYamaguti.tmul s₂ b)
        (BaseChangeYamaguti.tmul s₃ c) = BaseChangeYamaguti.tmul (s₁ * s₂ * s₃) (T a b c))
    (x : BaseChangeYamaguti R (TruncPoly R n) M₁)
    (y : BaseChangeYamaguti R (TruncPoly R n) M₂)
    (z : BaseChangeYamaguti R (TruncPoly R n) M₃) :
    truncVal n s (TS x y z) = ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal s,
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
        T (truncVal n ij.1 x) (truncVal n ij.2 y) (truncVal n pq.2 z) := by
  apply eq_of_sub_eq_zero
  refine BaseChangeYamaguti.eq_zero_of_add₃ x y z
    (fun x y z ↦ truncVal n s (TS x y z) -
      ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal s,
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
          T (truncVal n ij.1 x) (truncVal n ij.2 y) (truncVal n pq.2 z))
    (fun _ _ _ _ ↦ by
      simp only [map_add, LinearMap.add_apply, truncVal_add, Finset.sum_add_distrib]; abel)
    (fun _ _ _ _ ↦ by
      simp only [map_add, LinearMap.add_apply, truncVal_add, Finset.sum_add_distrib]; abel)
    (fun _ _ _ _ ↦ by simp only [map_add, truncVal_add, Finset.sum_add_distrib]; abel)
    fun s₁ g₁ s₂ g₂ s₃ g₃ ↦ by
      simp only [htmul, truncVal_tmul, truncCoeff_mul3 hs, Finset.sum_smul, map_smul,
        LinearMap.smul_apply, smul_smul]
      have hswap : ∀ pq : ℕ × ℕ,
          (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
            (truncCoeff R n pq.2 s₃ * (truncCoeff R n ij.2 s₂ * truncCoeff R n ij.1 s₁)) •
              T g₁ g₂ g₃) =
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
            (truncCoeff R n ij.1 s₁ * truncCoeff R n ij.2 s₂ * truncCoeff R n pq.2 s₃) •
              T g₁ g₂ g₃ := fun pq ↦
        Finset.sum_congr rfl fun ij _ ↦ by
          rw [mul_comm (truncCoeff R n ij.2 s₂), mul_comm (truncCoeff R n pq.2 s₃)]
      simp_rw [hswap, sub_self]

/-- Degree-`s` Cauchy convolution formula for the base-changed binary bracket. -/
theorem truncVal_bracket {n s : ℕ} (hs : s ≤ n) (LYG : LieYamaguti.Algebra R G)
    (x y : BaseChangeYamaguti R (TruncPoly R n) G) :
    truncVal n s ((BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R n) LYG).bracket x y) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s,
        LYG.bracket (truncVal n ij.1 x) (truncVal n ij.2 y) :=
  truncVal_bilin hs LYG.bracket
    (BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R n) LYG).bracket
    (fun s₁ s₂ a b ↦ BaseChangeYamaguti.baseChangeAlgebra_bracket_tmul LYG s₁ s₂ a b) x y

/-- Degree-`s` Cauchy convolution formula for the base-changed ternary bracket. -/
theorem truncVal_triple {n s : ℕ} (hs : s ≤ n) (LYG : LieYamaguti.Algebra R G)
    (x y z : BaseChangeYamaguti R (TruncPoly R n) G) :
    truncVal n s ((BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R n) LYG).triple x y z) =
      ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal s,
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
          LYG.triple (truncVal n ij.1 x) (truncVal n ij.2 y) (truncVal n pq.2 z) :=
  truncVal_trilin hs LYG.triple
    (BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R n) LYG).triple
    (fun s₁ s₂ s₃ a b c ↦ BaseChangeYamaguti.baseChangeAlgebra_triple_tmul LYG s₁ s₂ s₃ a b c)
    x y z

/-- Degree-`s` Cauchy convolution formula for `(baseChangeAction (TruncPoly R n) act).rho`. -/
theorem truncVal_rho {n s : ℕ} (hs : s ≤ n) {LYG : LieYamaguti.Algebra R G}
    {LYH : LieYamaguti.Algebra R H} (act : LieYamaguti.Action LYG LYH)
    (x : BaseChangeYamaguti R (TruncPoly R n) G) (u : BaseChangeYamaguti R (TruncPoly R n) H) :
    truncVal n s ((BaseChangeYamaguti.baseChangeAction (TruncPoly R n) act).rho x u) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s,
        act.rho (truncVal n ij.1 x) (truncVal n ij.2 u) :=
  truncVal_bilin hs act.rho (BaseChangeYamaguti.baseChangeAction (TruncPoly R n) act).rho
    (fun s₁ s₂ a b ↦ BaseChangeYamaguti.baseChangeAction_rho_tmul act s₁ s₂ a b) x u

/-- Degree-`s` Cauchy convolution formula for `(baseChangeAction (TruncPoly R n) act).theta`. -/
theorem truncVal_theta {n s : ℕ} (hs : s ≤ n) {LYG : LieYamaguti.Algebra R G}
    {LYH : LieYamaguti.Algebra R H} (act : LieYamaguti.Action LYG LYH)
    (x y : BaseChangeYamaguti R (TruncPoly R n) G) (u : BaseChangeYamaguti R (TruncPoly R n) H) :
    truncVal n s ((BaseChangeYamaguti.baseChangeAction (TruncPoly R n) act).theta x y u) =
      ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal s,
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
          act.theta (truncVal n ij.1 x) (truncVal n ij.2 y) (truncVal n pq.2 u) :=
  truncVal_trilin hs act.theta (BaseChangeYamaguti.baseChangeAction (TruncPoly R n) act).theta
    (fun s₁ s₂ s₃ a b c ↦ BaseChangeYamaguti.baseChangeAction_theta_tmul act s₁ s₂ s₃ a b c) x y u

/-- Degree-`s` Cauchy convolution formula for `(baseChangeAction (TruncPoly R n) act).derivOp`. -/
theorem truncVal_derivOp {n s : ℕ} (hs : s ≤ n) {LYG : LieYamaguti.Algebra R G}
    {LYH : LieYamaguti.Algebra R H} (act : LieYamaguti.Action LYG LYH)
    (x y : BaseChangeYamaguti R (TruncPoly R n) G) (u : BaseChangeYamaguti R (TruncPoly R n) H) :
    truncVal n s ((BaseChangeYamaguti.baseChangeAction (TruncPoly R n) act).derivOp x y u) =
      ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal s,
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
          act.derivOp (truncVal n ij.1 x) (truncVal n ij.2 y) (truncVal n pq.2 u) :=
  truncVal_trilin hs act.derivOp (BaseChangeYamaguti.baseChangeAction (TruncPoly R n) act).derivOp
    (fun s₁ s₂ s₃ a b c ↦ BaseChangeYamaguti.baseChangeAction_derivOp_tmul act s₁ s₂ s₃ a b c)
    x y u

end TruncPolyOperations

end Papers.arxiv_2304_06324
