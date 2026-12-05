module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. V. Dedania, J. G. Patel, "Uniqueness of
   Norm and Faithfulness of some Product Banach Algebras", arXiv:2301.03948 (v1),
   https://arxiv.org/abs/2301.03948v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03948.Foundations
public import Mathlib.Algebra.Module.Opposite
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Module Product Algebras: Faithfulness and Uniqueness of Norm

This module formalizes Section 2.3 of H. V. Dedania and J. G. Patel, *Uniqueness of Norm and
Faithfulness of some Product Banach Algebras* (`arXiv:2301.03948v1`), establishing the module
product algebra $\mathcal{A} \times_m \mathcal{X}$, its closed ideal $\{0\} \times \mathcal{X}$
and quotient $\mathcal{A}$, faithfulness, sufficiency of uniqueness of algebra norm, boundedness of
algebra norms (and uniqueness of complete algebra norm) on $\mathcal{A}$ when
$\mathcal{A} \times_m \mathcal{X}$ has a unique algebra norm, and the full equivalence when the
bimodule action vanishes.

## Main declarations

- `Papers.arxiv_2301_03948.NonUnitalModule`: additive module action over a possibly non-unital
  ring `A` (automatically instantiated from `Module A X` when `A` is unital).
- `Papers.arxiv_2301_03948.ModuleProd`: the module product algebra
  $\mathcal{A} \times_m \mathcal{X}$ of a complex algebra `A` and an `A`-bimodule `X` with product
  `(a, x) * (b, y) = (a * b, a • y + MulOpposite.op b • x)` and Banach algebra norm
  `ModuleProd.normOne A X (a, x) = ‖a‖ + ‖x‖`.
- `Papers.arxiv_2301_03948.ZeroMulAlgebra`: a complex vector space `X` equipped with zero
  multiplication `x * y = 0` (`ZeroMulAlgebra.equiv : X ≃ₗ[ℂ] ZeroMulAlgebra X`).
- `Papers.arxiv_2301_03948.ModuleProd.rightIdeal`,
  `Papers.arxiv_2301_03948.ModuleProd.rightIdealAlgEquiv`, and
  `Papers.arxiv_2301_03948.ModuleProd.quotientRightIdealAlgEquiv`: the closed two-sided algebra
  ideal $\{0\} \times \mathcal{X} \cong \mathcal{X}$ and the quotient isomorphism
  $(\mathcal{A} \times_m \mathcal{X}) / (\{0\} \times \mathcal{X}) \cong \mathcal{A}$.
- `Papers.arxiv_2301_03948.IsRightFaithfulModule` and
  `Papers.arxiv_2301_03948.isFaithfulAlgebra_moduleProd_of_faithful`: right faithfulness of a
  bimodule and faithfulness of $\mathcal{A} \times_m \mathcal{X}$ when $\mathcal{A}$ is faithful
  and $\mathcal{X}$ is right $\mathcal{A}$-faithful.
- `Papers.arxiv_2301_03948.hasUniqueAlgebraNorm_moduleProd_of_unique`,
  `Papers.arxiv_2301_03948.algebraNorm_le_const_mul_norm_of_hasUniqueAlgebraNorm_moduleProd`,
  `completeAlgebraNormClasses_eq_singleton_of_hasUniqueAlgebraNorm_moduleProd`,
  and `Papers.arxiv_2301_03948.hasUniqueAlgebraNorm_moduleProd_iff_of_zero_action`: sufficiency
  and partial-necessity uniqueness results for `ModuleProd A X`, and the full equivalence when
  the bimodule action is trivial.

## Source correspondence

- `Article_JGP_.tex`, Definition 2.11 (,
  lines 142–144): `ModuleProd`, `ModuleProd.normOne`, `ModuleProd.normOne_isComplete`.
- `Article_JGP_.tex`, Remark 2.12 (lines 146–149):
  `ModuleProd.rightIdeal`, `ModuleProd.instIsAlgebraIdealRightIdeal`,
  `ModuleProd.instIsClosedRightIdeal`, `ModuleProd.rightIdealAlgEquiv`,
  `ModuleProd.quotientRightIdealAlgEquiv`.
- `Article_JGP_.tex`, Definition 2.13 (lines 151–153):
  `IsRightFaithfulModule`.
- `Article_JGP_.tex`, Lemma 2.14
  (, lines 155–161):
  `isFaithfulAlgebra_moduleProd_of_faithful`.
- `Article_JGP_.tex`, Theorem 2.15 (lines 163–169):
  `hasUniqueAlgebraNorm_moduleProd_of_unique`,
  `algebraNorm_le_const_mul_norm_of_hasUniqueAlgebraNorm_moduleProd`,
  `completeAlgebraNormClasses_eq_singleton_of_hasUniqueAlgebraNorm_moduleProd`,
  `hasUniqueAlgebraNorm_moduleProd_iff_of_zero_action`.

## Formalization notes

- In `Article_JGP_.tex`, Theorem 2.15 (`arXiv:2301.03948v1`,
  lines 163–169) states that for a Banach algebra $\mathcal{A}$ and a Banach $\mathcal{A}$-bimodule
  $\mathcal{X}$, $N(\mathcal{A} \times_m \mathcal{X})$ is a singleton if and only if
  $N(\mathcal{A})$ and $N(\mathcal{X})$ are singletons. While sufficiency holds unconditionally
  (`hasUniqueAlgebraNorm_moduleProd_of_unique`) and the equivalence holds when the bimodule action
  vanishes (`hasUniqueAlgebraNorm_moduleProd_iff_of_zero_action`), the necessity direction fails for
  general Banach bimodules (formalized in
  `Papers.arxiv_2301_03948.ModuleProductCounterexample`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2301_03948

/-! ### 1. Non-unital bimodules, `ZeroMulAlgebra`, and `ModuleProd` -/

/-- Additive scalar action of a possibly non-unital semiring `A` on an additive commutative monoid
`X`, distributing over both additions without requiring a multiplicative unit on `A`. -/
class NonUnitalModule (A X : Type*) [NonUnitalNonAssocSemiring A] [AddCommMonoid X]
    extends DistribSMul A X where
  /-- Scalar multiplication distributes over addition in `A`. -/
  add_smul : ∀ (a b : A) (x : X), (a + b) • x = a • x + b • x
  /-- Scalar multiplication by `0 : A` vanishes. -/
  zero_smul : ∀ x : X, (0 : A) • x = 0

instance (priority := 100) instNonUnitalModuleOfModule {A X : Type*} [Semiring A]
    [AddCommMonoid X] [Module A X] : NonUnitalModule A X where
  add_smul := Module.add_smul
  zero_smul := Module.zero_smul

section NonUnitalModuleLemmas

variable {A X : Type*} [NonUnitalNonAssocSemiring A] [AddCommMonoid X] [NonUnitalModule A X]

private theorem add_smul_nu (a b : A) (x : X) : (a + b) • x = a • x + b • x :=
  NonUnitalModule.add_smul a b x

private theorem zero_smul_nu (x : X) : (0 : A) • x = 0 :=
  NonUnitalModule.zero_smul x

end NonUnitalModuleLemmas

/-- Wrapper equipping a complex vector space `X` with zero multiplication `x * y = 0`. -/
@[ext]
structure ZeroMulAlgebra (X : Type*) where
  /-- Underlying vector in `X`. -/
  val : X

namespace ZeroMulAlgebra

section Algebraic

variable {X : Type*}

instance [Zero X] : Zero (ZeroMulAlgebra X) where zero := ⟨0⟩
instance [Add X] : Add (ZeroMulAlgebra X) where add x y := ⟨x.val + y.val⟩
instance [Neg X] : Neg (ZeroMulAlgebra X) where neg x := ⟨-x.val⟩
instance [Sub X] : Sub (ZeroMulAlgebra X) where sub x y := ⟨x.val - y.val⟩
instance [SMul ℕ X] : SMul ℕ (ZeroMulAlgebra X) where smul n x := ⟨n • x.val⟩
instance [SMul ℤ X] : SMul ℤ (ZeroMulAlgebra X) where smul n x := ⟨n • x.val⟩
instance [SMul ℂ X] : SMul ℂ (ZeroMulAlgebra X) where smul c x := ⟨c • x.val⟩
instance [Zero X] : Mul (ZeroMulAlgebra X) where mul _ _ := ⟨0⟩

@[simp, grind =] theorem val_zero [Zero X] : (0 : ZeroMulAlgebra X).val = 0 := rfl
@[simp, grind =]
theorem val_add [Add X] (x y : ZeroMulAlgebra X) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg [Neg X] (x : ZeroMulAlgebra X) : (-x).val = -x.val := rfl
@[simp, grind =]
theorem val_sub [Sub X] (x y : ZeroMulAlgebra X) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_smul [SMul ℂ X] (c : ℂ) (x : ZeroMulAlgebra X) :
    (c • x).val = c • x.val := rfl
@[simp, grind =] theorem val_mul [Zero X] (x y : ZeroMulAlgebra X) : (x * y).val = 0 := rfl

/-- Zero multiplication identity `x * y = 0` in `ZeroMulAlgebra X`. -/
@[simp, grind =] theorem mul_eq_zero [Zero X] (x y : ZeroMulAlgebra X) : x * y = 0 := rfl

instance instAddCommGroup [AddCommGroup X] : AddCommGroup (ZeroMulAlgebra X) :=
  Function.Injective.addCommGroup ZeroMulAlgebra.val (fun _ _ h ↦ ZeroMulAlgebra.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instNonUnitalRing [AddCommGroup X] : NonUnitalRing (ZeroMulAlgebra X) where
  left_distrib _ _ _ := ZeroMulAlgebra.ext (add_zero 0).symm
  right_distrib _ _ _ := ZeroMulAlgebra.ext (add_zero 0).symm
  zero_mul _ := rfl
  mul_zero _ := rfl
  mul_assoc _ _ _ := rfl

instance instModule [AddCommGroup X] [Module ℂ X] : Module ℂ (ZeroMulAlgebra X) where
  one_smul x := ZeroMulAlgebra.ext (one_smul ℂ x.val)
  mul_smul c d x := ZeroMulAlgebra.ext (mul_smul c d x.val)
  smul_zero c := ZeroMulAlgebra.ext (smul_zero c)
  smul_add c x y := ZeroMulAlgebra.ext (smul_add c x.val y.val)
  add_smul c d x := ZeroMulAlgebra.ext (add_smul c d x.val)
  zero_smul x := ZeroMulAlgebra.ext (zero_smul ℂ x.val)

instance instIsScalarTower [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℂ (ZeroMulAlgebra X) (ZeroMulAlgebra X) where
  smul_assoc c _ _ := ZeroMulAlgebra.ext (smul_zero c).symm

instance instSMulCommClass [AddCommGroup X] [Module ℂ X] :
    SMulCommClass ℂ (ZeroMulAlgebra X) (ZeroMulAlgebra X) where
  smul_comm c _ _ := ZeroMulAlgebra.ext (smul_zero c)

variable (X) in
/-- Canonical `ℂ`-linear equivalence between `X` and `ZeroMulAlgebra X`. -/
def equiv [AddCommGroup X] [Module ℂ X] : X ≃ₗ[ℂ] ZeroMulAlgebra X where
  toFun x := ⟨x⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem equiv_apply [AddCommGroup X] [Module ℂ X] (x : X) : equiv X x = ⟨x⟩ := rfl

@[simp, grind =]
theorem equiv_symm_apply [AddCommGroup X] [Module ℂ X] (x : ZeroMulAlgebra X) :
    (equiv X).symm x = x.val := rfl

end Algebraic

section Normed

variable {X : Type*} [NormedAddCommGroup X]

instance instNorm : Norm (ZeroMulAlgebra X) where
  norm x := ‖x.val‖

@[simp, grind =]
theorem norm_def (x : ZeroMulAlgebra X) : ‖x‖ = ‖x.val‖ := rfl

instance instNonUnitalNormedRing : NonUnitalNormedRing (ZeroMulAlgebra X) :=
  { instNonUnitalRing, instNorm with
    dist := fun x y ↦ ‖-x.val + y.val‖
    dist_self := fun x ↦ by simp
    dist_comm := fun x y ↦ by
      have h : -x.val + y.val = -(-y.val + x.val) := by abel
      rw [h, norm_neg]
    dist_triangle := fun x y z ↦ by
      have h : -x.val + z.val = (-x.val + y.val) + (-y.val + z.val) := by abel
      rw [h]
      exact norm_add_le _ _
    eq_of_dist_eq_zero := fun h ↦
      ZeroMulAlgebra.ext (neg_add_eq_zero.mp (norm_eq_zero.mp h))
    dist_eq := fun _ _ ↦ rfl
    norm_mul_le := fun x y ↦ by
      rw [norm_def, val_mul, norm_zero]
      exact mul_nonneg (norm_nonneg x.val) (norm_nonneg y.val) }

instance instNormedSpace [NormedSpace ℂ X] : NormedSpace ℂ (ZeroMulAlgebra X) where
  norm_smul_le c x := norm_smul_le c x.val

instance instCompleteSpace [CompleteSpace X] : CompleteSpace (ZeroMulAlgebra X) := by
  let iso : ZeroMulAlgebra X ≃ᵢ X :=
    { toFun := ZeroMulAlgebra.val
      invFun := fun x ↦ ⟨x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, norm_def, val_sub] }
  exact (IsometryEquiv.completeSpace_iff iso).mpr inferInstance

end Normed

end ZeroMulAlgebra

/-- The module product algebra `A ×_m X` of a complex algebra `A` and an `A`-bimodule `X`,
with coordinatewise linear operations and multiplication
`(a, x) * (b, y) = (a * b, a • y + MulOpposite.op b • x)`. -/
@[ext]
structure ModuleProd (A X : Type*) where
  /-- First coordinate in the algebra `A`. -/
  fst : A
  /-- Second coordinate in the bimodule `X`. -/
  snd : X

namespace ModuleProd

section Algebraic

variable {A X : Type*}

instance [Zero A] [Zero X] : Zero (ModuleProd A X) := ⟨⟨0, 0⟩⟩
instance [Add A] [Add X] : Add (ModuleProd A X) := ⟨fun z w ↦ ⟨z.fst + w.fst, z.snd + w.snd⟩⟩
instance [Neg A] [Neg X] : Neg (ModuleProd A X) := ⟨fun z ↦ ⟨-z.fst, -z.snd⟩⟩
instance [Sub A] [Sub X] : Sub (ModuleProd A X) := ⟨fun z w ↦ ⟨z.fst - w.fst, z.snd - w.snd⟩⟩
instance [SMul ℕ A] [SMul ℕ X] : SMul ℕ (ModuleProd A X) := ⟨fun n z ↦ ⟨n • z.fst, n • z.snd⟩⟩
instance [SMul ℤ A] [SMul ℤ X] : SMul ℤ (ModuleProd A X) := ⟨fun n z ↦ ⟨n • z.fst, n • z.snd⟩⟩
instance [SMul ℂ A] [SMul ℂ X] : SMul ℂ (ModuleProd A X) := ⟨fun c z ↦ ⟨c • z.fst, c • z.snd⟩⟩

instance [Mul A] [Add X] [SMul A X] [SMul Aᵐᵒᵖ X] : Mul (ModuleProd A X) where
  mul z w := ⟨z.fst * w.fst, z.fst • w.snd + MulOpposite.op w.fst • z.snd⟩

@[simp, grind =]
theorem fst_zero [Zero A] [Zero X] : (0 : ModuleProd A X).fst = 0 := rfl

@[simp, grind =]
theorem snd_zero [Zero A] [Zero X] : (0 : ModuleProd A X).snd = 0 := rfl

@[simp, grind =]
theorem fst_add [Add A] [Add X] (z w : ModuleProd A X) : (z + w).fst = z.fst + w.fst := rfl

@[simp, grind =]
theorem snd_add [Add A] [Add X] (z w : ModuleProd A X) : (z + w).snd = z.snd + w.snd := rfl

@[simp, grind =]
theorem fst_neg [Neg A] [Neg X] (z : ModuleProd A X) : (-z).fst = -z.fst := rfl

@[simp, grind =]
theorem snd_neg [Neg A] [Neg X] (z : ModuleProd A X) : (-z).snd = -z.snd := rfl

@[simp, grind =]
theorem fst_sub [Sub A] [Sub X] (z w : ModuleProd A X) : (z - w).fst = z.fst - w.fst := rfl

@[simp, grind =]
theorem snd_sub [Sub A] [Sub X] (z w : ModuleProd A X) : (z - w).snd = z.snd - w.snd := rfl

@[simp, grind =]
theorem fst_smul [SMul ℂ A] [SMul ℂ X] (c : ℂ) (z : ModuleProd A X) :
    (c • z).fst = c • z.fst := rfl

@[simp, grind =]
theorem snd_smul [SMul ℂ A] [SMul ℂ X] (c : ℂ) (z : ModuleProd A X) :
    (c • z).snd = c • z.snd := rfl

@[simp, grind =]
theorem fst_mul [Mul A] [Add X] [SMul A X] [SMul Aᵐᵒᵖ X] (z w : ModuleProd A X) :
    (z * w).fst = z.fst * w.fst := rfl

@[simp, grind =]
theorem snd_mul [Mul A] [Add X] [SMul A X] [SMul Aᵐᵒᵖ X] (z w : ModuleProd A X) :
    (z * w).snd = z.fst • w.snd + MulOpposite.op w.fst • z.snd := rfl

instance instAddCommGroup [AddCommGroup A] [AddCommGroup X] : AddCommGroup (ModuleProd A X) :=
  Function.Injective.addCommGroup (fun z : ModuleProd A X ↦ (z.fst, z.snd))
    (fun {_ _} h ↦ ModuleProd.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instNonUnitalRing [NonUnitalRing A] [AddCommGroup X]
    [NonUnitalModule A X] [NonUnitalModule Aᵐᵒᵖ X]
    [IsScalarTower A A X] [IsScalarTower Aᵐᵒᵖ Aᵐᵒᵖ X] [SMulCommClass A Aᵐᵒᵖ X] :
    NonUnitalRing (ModuleProd A X) where
  left_distrib a b c := by
    ext
    · exact left_distrib a.fst b.fst c.fst
    · simp only [snd_mul, fst_add, snd_add, smul_add, MulOpposite.op_add, add_smul_nu]
      abel
  right_distrib a b c := by
    ext
    · exact right_distrib a.fst b.fst c.fst
    · simp only [snd_mul, fst_add, snd_add, add_smul_nu, smul_add]
      abel
  zero_mul a := by
    ext
    · exact zero_mul a.fst
    · simp [zero_smul_nu]
  mul_zero a := by
    ext
    · exact mul_zero a.fst
    · simp [zero_smul_nu]
  mul_assoc a b c := by
    ext
    · exact mul_assoc a.fst b.fst c.fst
    · simp only [snd_mul, fst_mul, smul_add, MulOpposite.op_mul,
        smul_comm a.fst (MulOpposite.op c.fst) b.snd]
      rw [← smul_eq_mul a.fst b.fst,
        ← smul_eq_mul (MulOpposite.op c.fst) (MulOpposite.op b.fst), smul_assoc, smul_assoc]
      abel

instance instModule [AddCommGroup A] [Module ℂ A] [AddCommGroup X] [Module ℂ X] :
    Module ℂ (ModuleProd A X) where
  one_smul z := ModuleProd.ext (one_smul ℂ z.fst) (one_smul ℂ z.snd)
  mul_smul c d z := ModuleProd.ext (mul_smul c d z.fst) (mul_smul c d z.snd)
  smul_zero c := ModuleProd.ext (smul_zero c) (smul_zero c)
  smul_add c z w := ModuleProd.ext (smul_add c z.fst w.fst) (smul_add c z.snd w.snd)
  add_smul c d z := ModuleProd.ext (add_smul c d z.fst) (add_smul c d z.snd)
  zero_smul z := ModuleProd.ext (zero_smul ℂ z.fst) (zero_smul ℂ z.snd)

instance instIsScalarTower [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [AddCommGroup X] [Module ℂ X] [NonUnitalModule A X] [NonUnitalModule Aᵐᵒᵖ X]
    [IsScalarTower ℂ A X] [SMulCommClass ℂ Aᵐᵒᵖ X] :
    IsScalarTower ℂ (ModuleProd A X) (ModuleProd A X) where
  smul_assoc c z w := by
    ext
    · exact smul_assoc c z.fst w.fst
    · simp only [smul_eq_mul, snd_smul, snd_mul, fst_smul, smul_add, smul_assoc,
        smul_comm c (MulOpposite.op w.fst) z.snd]

instance instSMulCommClass [NonUnitalRing A] [Module ℂ A] [SMulCommClass ℂ A A]
    [AddCommGroup X] [Module ℂ X] [NonUnitalModule A X] [NonUnitalModule Aᵐᵒᵖ X]
    [SMulCommClass ℂ A X] [IsScalarTower ℂ Aᵐᵒᵖ X] :
    SMulCommClass ℂ (ModuleProd A X) (ModuleProd A X) where
  smul_comm c z w := by
    ext
    · exact smul_comm c z.fst w.fst
    · simp only [smul_eq_mul, snd_smul, snd_mul, fst_smul, smul_add, smul_comm c z.fst w.snd,
        MulOpposite.op_smul, smul_assoc]

end Algebraic

section NormDef

variable {A X : Type*} [Norm A] [Norm X]

instance instNorm : Norm (ModuleProd A X) where
  norm z := ‖z.fst‖ + ‖z.snd‖

@[simp, grind =]
theorem norm_def (z : ModuleProd A X) : ‖z‖ = ‖z.fst‖ + ‖z.snd‖ := rfl

end NormDef

section Normed

variable {A X : Type*} [NonUnitalNormedRing A] [NormedAddCommGroup X]
  [NonUnitalModule A X] [NonUnitalModule Aᵐᵒᵖ X]
  [IsScalarTower A A X] [IsScalarTower Aᵐᵒᵖ Aᵐᵒᵖ X] [SMulCommClass A Aᵐᵒᵖ X]
  [IsBoundedSMul A X] [IsBoundedSMul Aᵐᵒᵖ X]

instance instNonUnitalNormedRing : NonUnitalNormedRing (ModuleProd A X) :=
  { instNonUnitalRing, instNorm with
    dist := fun z w ↦ ‖-z.fst + w.fst‖ + ‖-z.snd + w.snd‖
    dist_self := fun z ↦ by simp
    dist_comm := fun z w ↦ by
      have h1 : -z.fst + w.fst = -(-w.fst + z.fst) := by abel
      have h2 : -z.snd + w.snd = -(-w.snd + z.snd) := by abel
      rw [h1, h2, norm_neg, norm_neg]
    dist_triangle := fun z w u ↦ by
      have h1 : -z.fst + u.fst = (-z.fst + w.fst) + (-w.fst + u.fst) := by abel
      have h2 : -z.snd + u.snd = (-z.snd + w.snd) + (-w.snd + u.snd) := by abel
      rw [h1, h2]
      linarith [norm_add_le (-z.fst + w.fst) (-w.fst + u.fst),
        norm_add_le (-z.snd + w.snd) (-w.snd + u.snd)]
    eq_of_dist_eq_zero := fun {z w} h ↦ by
      have hfst : ‖-z.fst + w.fst‖ = 0 := by
        linarith [norm_nonneg (-z.fst + w.fst), norm_nonneg (-z.snd + w.snd)]
      have hsnd : ‖-z.snd + w.snd‖ = 0 := by
        linarith [norm_nonneg (-z.fst + w.fst), norm_nonneg (-z.snd + w.snd)]
      exact ModuleProd.ext (neg_add_eq_zero.mp (norm_eq_zero.mp hfst))
        (neg_add_eq_zero.mp (norm_eq_zero.mp hsnd))
    dist_eq := fun _ _ ↦ rfl
    norm_mul_le := fun z w ↦ by
      simp only [norm_def, fst_mul, snd_mul]
      have h1 : ‖z.fst * w.fst‖ ≤ ‖z.fst‖ * ‖w.fst‖ := norm_mul_le z.fst w.fst
      have h2 : ‖z.fst • w.snd‖ ≤ ‖z.fst‖ * ‖w.snd‖ := norm_smul_le z.fst w.snd
      have h3 : ‖MulOpposite.op w.fst • z.snd‖ ≤ ‖w.fst‖ * ‖z.snd‖ :=
        (norm_smul_le (MulOpposite.op w.fst) z.snd).trans_eq (by rw [MulOpposite.norm_op])
      have htri : ‖z.fst • w.snd + MulOpposite.op w.fst • z.snd‖ ≤
          ‖z.fst • w.snd‖ + ‖MulOpposite.op w.fst • z.snd‖ := norm_add_le _ _
      nlinarith [norm_nonneg z.snd, norm_nonneg w.snd] }

instance instNormedSpace [NormedSpace ℂ A] [NormedSpace ℂ X] :
    NormedSpace ℂ (ModuleProd A X) where
  norm_smul_le c z := by
    simp only [norm_def, fst_smul, snd_smul, norm_smul]
    linarith

instance instCompleteSpace [CompleteSpace A] [CompleteSpace X] :
    CompleteSpace (ModuleProd A X) := by
  let φ : ModuleProd A X → A × X := fun z ↦ (z.fst, z.snd)
  have hLip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun z w ↦ by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Prod.norm_def, fst_sub, snd_sub, norm_def, φ]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hAnti : AntilipschitzWith 2 φ := AntilipschitzWith.of_le_mul_dist fun z w ↦ by
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm, Prod.norm_def, ModuleProd.norm_def]
    have h1 : ‖(z - w).fst‖ ≤ max ‖(φ z - φ w).1‖ ‖(φ z - φ w).2‖ := le_max_left _ _
    have h2 : ‖(z - w).snd‖ ≤ max ‖(φ z - φ w).1‖ ‖(φ z - φ w).2‖ := le_max_right _ _
    linarith
  have hsurj : Function.Surjective φ := fun p ↦ ⟨⟨p.1, p.2⟩, rfl⟩
  exact ((hAnti.isUniformEmbedding hLip.uniformContinuous).isUniformInducing.completeSpace_congr
    hsurj).mpr inferInstance

variable (A X) in
/-- The $\ell^1$-sum Banach algebra norm `‖(a, x)‖₁ = ‖a‖ + ‖x‖` on `ModuleProd A X`. -/
def normOne [NormedSpace ℂ A] [NormedSpace ℂ X] : NonUnitalAlgebraNorm (ModuleProd A X) :=
  NonUnitalAlgebraNorm.ofNorm (ModuleProd A X)

/-- Definitional unfolding of `ModuleProd.normOne`. -/
theorem normOne_def [NormedSpace ℂ A] [NormedSpace ℂ X] (z : ModuleProd A X) :
    normOne A X z = ‖z.fst‖ + ‖z.snd‖ := rfl

/-- Pointwise evaluation of `ModuleProd.normOne`. -/
@[simp, grind =]
theorem normOne_apply [NormedSpace ℂ A] [NormedSpace ℂ X] (z : ModuleProd A X) :
    normOne A X z = ‖z.fst‖ + ‖z.snd‖ := rfl

/-- When `A` and `X` are complete, `ModuleProd.normOne A X` is a complete algebra norm. -/
theorem normOne_isComplete [NormedSpace ℂ A] [NormedSpace ℂ X]
    [CompleteSpace A] [CompleteSpace X] : (normOne A X).IsComplete :=
  NonUnitalAlgebraNorm.ofNorm_isComplete (ModuleProd A X)

end Normed

/-! ### 2. The ideal `{0} × X`, quotient isomorphism, and faithfulness -/

section IdealAndQuotient

variable (A X : Type*) [NonUnitalRing A] [Module ℂ A]
  [AddCommGroup X] [Module ℂ X] [NonUnitalModule A X] [NonUnitalModule Aᵐᵒᵖ X]
  [IsScalarTower A A X] [IsScalarTower Aᵐᵒᵖ Aᵐᵒᵖ X] [SMulCommClass A Aᵐᵒᵖ X]

/-- The submodule `{0} × X` inside `ModuleProd A X`. -/
def rightIdeal : Submodule ℂ (ModuleProd A X) where
  carrier := { z | z.fst = 0 }
  add_mem' {_ _} (ha : _ = 0) (hb : _ = 0) := by simp [ha, hb]
  zero_mem' := rfl
  smul_mem' c {_} (ha : _ = 0) := by simp [ha]

variable {A X}

/-- Membership in `ModuleProd.rightIdeal A X` is `z.fst = 0`. -/
@[simp, grind =]
theorem mem_rightIdeal_iff {z : ModuleProd A X} : z ∈ rightIdeal A X ↔ z.fst = 0 := Iff.rfl

/-- `{0} × X` is a two-sided algebra ideal in `ModuleProd A X`. -/
instance instIsAlgebraIdealRightIdeal : IsAlgebraIdeal (rightIdeal A X) where
  mul_mem_left a {_} (hx : _ = 0) := by simp [mem_rightIdeal_iff, hx]
  mul_mem_right a {_} (hx : _ = 0) := by simp [mem_rightIdeal_iff, hx]

variable (A X) in
/-- First-coordinate projection `ModuleProd A X →ₙₐ[ℂ] A` as a non-unital `ℂ`-algebra
homomorphism. -/
def fstAlgHom : ModuleProd A X →ₙₐ[ℂ] A where
  toFun z := z.fst
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem fstAlgHom_apply (z : ModuleProd A X) : fstAlgHom A X z = z.fst := rfl

variable (A X) in
/-- Non-unital `ℂ`-algebra isomorphism `ModuleProd.rightIdeal A X ≃ₙₐ[ℂ] ZeroMulAlgebra X`. -/
def rightIdealAlgEquiv : rightIdeal A X ≃ₙₐ[ℂ] ZeroMulAlgebra X where
  toFun z := ⟨z.1.snd⟩
  invFun x := ⟨⟨0, x.val⟩, rfl⟩
  left_inv z := Subtype.ext (ModuleProd.ext z.2.symm rfl)
  right_inv _ := rfl
  map_mul' z w := ZeroMulAlgebra.ext (by
    simp [mem_rightIdeal_iff.mp z.2, mem_rightIdeal_iff.mp w.2, zero_smul_nu])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem rightIdealAlgEquiv_apply (z : rightIdeal A X) :
    rightIdealAlgEquiv A X z = ⟨z.1.snd⟩ := rfl

@[simp, grind =]
theorem rightIdealAlgEquiv_symm_apply (x : ZeroMulAlgebra X) :
    (rightIdealAlgEquiv A X).symm x = ⟨⟨0, x.val⟩, rfl⟩ := rfl

variable (A X) in
/-- Non-unital `ℂ`-algebra isomorphism
`(ModuleProd A X ⧸ ModuleProd.rightIdeal A X) ≃ₙₐ[ℂ] A`. -/
def quotientRightIdealAlgEquiv : (ModuleProd A X ⧸ rightIdeal A X) ≃ₙₐ[ℂ] A :=
  quotientKerAlgEquivOfSurjective (fstAlgHom A X) fun a ↦ ⟨⟨a, 0⟩, rfl⟩

@[simp, grind =]
theorem quotientRightIdealAlgEquiv_apply_mk (z : ModuleProd A X) :
    quotientRightIdealAlgEquiv A X (Submodule.Quotient.mk z) = z.fst := rfl

@[simp, grind =]
theorem quotientRightIdealAlgEquiv_symm_apply (a : A) :
    (quotientRightIdealAlgEquiv A X).symm a = Submodule.Quotient.mk ⟨a, 0⟩ :=
  (quotientRightIdealAlgEquiv A X).injective (by simp)

end IdealAndQuotient

section IdealClosed

variable {A X : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NonUnitalModule A X] [NonUnitalModule Aᵐᵒᵖ X]
  [IsScalarTower A A X] [IsScalarTower Aᵐᵒᵖ Aᵐᵒᵖ X] [SMulCommClass A Aᵐᵒᵖ X]
  [IsBoundedSMul A X] [IsBoundedSMul Aᵐᵒᵖ X]

/-- `{0} × X` is a closed ideal in `ModuleProd A X`. -/
instance instIsClosedRightIdeal : IsClosed (rightIdeal A X : Set (ModuleProd A X)) := by
  have hcont : Continuous (fun z : ModuleProd A X ↦ z.fst) :=
    (LipschitzWith.of_dist_le_mul fun z w ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, norm_def, fst_sub]
      exact le_add_of_nonneg_right (norm_nonneg (z.snd - w.snd))).continuous
  exact isClosed_singleton.preimage hcont

end IdealClosed

end ModuleProd

/-- A right `A`-module `X` (encoded via `SMul Aᵐᵒᵖ X`) is right `A`-faithful if
`MulOpposite.op a • x = 0` for all `a : A` implies `x = 0`. -/
def IsRightFaithfulModule (A X : Type*) [AddCommMonoid X] [SMul Aᵐᵒᵖ X] : Prop :=
  ∀ x : X, (∀ a : A, MulOpposite.op a • x = 0) → x = 0

/-- Definitional unfolding of `IsRightFaithfulModule`. -/
theorem isRightFaithfulModule_def (A X : Type*) [AddCommMonoid X] [SMul Aᵐᵒᵖ X] :
    IsRightFaithfulModule A X ↔ ∀ x : X, (∀ a : A, MulOpposite.op a • x = 0) → x = 0 := Iff.rfl

/-- Grind characterization of `IsRightFaithfulModule`. -/
@[grind =]
theorem isRightFaithfulModule_iff {A X : Type*} [AddCommMonoid X] [SMul Aᵐᵒᵖ X] :
    IsRightFaithfulModule A X ↔ ∀ x : X, (∀ a : A, MulOpposite.op a • x = 0) → x = 0 := Iff.rfl

/-- If `A` is a faithful algebra and `X` is a right `A`-faithful bimodule, then `ModuleProd A X`
is a faithful algebra. -/
theorem isFaithfulAlgebra_moduleProd_of_faithful {A X : Type*} [NonUnitalRing A] [AddCommGroup X]
    [NonUnitalModule A X] [NonUnitalModule Aᵐᵒᵖ X]
    [IsScalarTower A A X] [IsScalarTower Aᵐᵒᵖ Aᵐᵒᵖ X] [SMulCommClass A Aᵐᵒᵖ X]
    (hA : IsFaithfulAlgebra A) (hX : IsRightFaithfulModule A X) :
    IsFaithfulAlgebra (ModuleProd A X) := by
  rw [isFaithfulAlgebra_iff] at hA ⊢
  rw [isRightFaithfulModule_iff] at hX
  intro z hz
  have hfst : z.fst = 0 := hA z.fst fun b ↦ congrArg ModuleProd.fst (hz ⟨b, 0⟩)
  have hsnd : z.snd = 0 := hX z.snd fun b ↦ by
    simpa [hfst] using congrArg ModuleProd.snd (hz ⟨b, 0⟩)
  exact ModuleProd.ext hfst hsnd

/-! ### 3. Uniqueness of algebra norm on `ModuleProd A X` -/

section PartialNecessity

variable {A X : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NonUnitalModule A X] [NonUnitalModule Aᵐᵒᵖ X]
  [IsScalarTower A A X] [IsScalarTower Aᵐᵒᵖ Aᵐᵒᵖ X] [SMulCommClass A Aᵐᵒᵖ X]
  [IsBoundedSMul A X] [IsBoundedSMul Aᵐᵒᵖ X]

private def liftBaseNormWithAmbient (p : NonUnitalAlgebraNorm A) :
    NonUnitalAlgebraNorm (ModuleProd A X) where
  toFun z := p z.fst + ‖z.fst‖ + ‖z.snd‖
  map_zero' := by simp
  add_le' z w := by
    simp only [ModuleProd.fst_add, ModuleProd.snd_add]
    linarith [map_add_le_add p z.fst w.fst, norm_add_le z.fst w.fst, norm_add_le z.snd w.snd]
  neg' z := by simp
  mul_le' z w := by
    simp only [ModuleProd.fst_mul, ModuleProd.snd_mul]
    have hmul : p (z.fst * w.fst) ≤ p z.fst * p w.fst := p.map_mul_le_mul z.fst w.fst
    have hn : ‖z.fst * w.fst‖ ≤ ‖z.fst‖ * ‖w.fst‖ := norm_mul_le z.fst w.fst
    have hact1 : ‖z.fst • w.snd‖ ≤ ‖z.fst‖ * ‖w.snd‖ := norm_smul_le z.fst w.snd
    have hact2 : ‖MulOpposite.op w.fst • z.snd‖ ≤ ‖w.fst‖ * ‖z.snd‖ :=
      (norm_smul_le (MulOpposite.op w.fst) z.snd).trans_eq (by rw [MulOpposite.norm_op])
    have htri : ‖z.fst • w.snd + MulOpposite.op w.fst • z.snd‖ ≤
        ‖z.fst • w.snd‖ + ‖MulOpposite.op w.fst • z.snd‖ := norm_add_le _ _
    nlinarith [p.apply_nonneg z.fst, p.apply_nonneg w.fst,
      norm_nonneg z.fst, norm_nonneg w.fst, norm_nonneg z.snd, norm_nonneg w.snd]
  eq_zero_of_map_eq_zero' z hz := by
    have hfst : z.fst = 0 := norm_eq_zero.mp (by
      linarith [p.apply_nonneg z.fst, norm_nonneg z.fst, norm_nonneg z.snd])
    have hsnd : z.snd = 0 := norm_eq_zero.mp (by
      linarith [p.apply_nonneg z.fst, norm_nonneg z.fst, norm_nonneg z.snd])
    exact ModuleProd.ext hfst hsnd
  smul' c z := by
    simp only [ModuleProd.fst_smul, ModuleProd.snd_smul, p.map_smul_eq_mul, norm_smul]
    ring

/-- If `ModuleProd A X` has a unique algebra norm, then every complex algebra norm `p` on `A` is
bounded above by a constant multiple of the ambient norm on `A`. -/
theorem algebraNorm_le_const_mul_norm_of_hasUniqueAlgebraNorm_moduleProd
    (hProd : HasUniqueAlgebraNorm (ModuleProd A X)) (p : NonUnitalAlgebraNorm A) :
    ∃ C > 0, ∀ a : A, p a ≤ C * ‖a‖ := by
  rw [hasUniqueAlgebraNorm_iff, hasUniqueAlgebraNorm_iff_forall_equiv_ofNorm] at hProd
  obtain ⟨C₁, hC₁, _, _, hbnd⟩ := hProd (liftBaseNormWithAmbient p)
  refine ⟨C₁, hC₁, fun a ↦ ?_⟩
  have ha := (hbnd ⟨a, 0⟩).1
  change p a + ‖a‖ + ‖(0 : X)‖ ≤ C₁ * (‖a‖ + ‖(0 : X)‖) at ha
  simp only [norm_zero, add_zero] at ha
  linarith [norm_nonneg a]

/-- If `A` is a complex Banach algebra and `ModuleProd A X` has a unique algebra norm, then `A`
has a unique complete algebra norm (`completeAlgebraNormClasses A` is a singleton). -/
theorem completeAlgebraNormClasses_eq_singleton_of_hasUniqueAlgebraNorm_moduleProd
    [CompleteSpace A] (hProd : HasUniqueAlgebraNorm (ModuleProd A X)) :
    ∃ c, completeAlgebraNormClasses A = {c} := by
  refine ⟨(NonUnitalAlgebraNorm.ofNorm A).toClass, Set.ext fun c ↦ ?_⟩
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hc ↦ ?_, fun h ↦ h ▸ mem_completeAlgebraNormClasses_iff.mpr
    (NonUnitalAlgebraNorm.ofNorm_isComplete A)⟩
  rcases hc with ⟨p, rfl, hp_comp⟩
  rw [NonUnitalAlgebraNorm.toClass_eq_iff]
  obtain ⟨C₁, hC₁, hupper⟩ :=
    algebraNorm_le_const_mul_norm_of_hasUniqueAlgebraNorm_moduleProd hProd p
  have _ : CompleteSpace p.Copy := (NonUnitalAlgebraNorm.isComplete_iff p).mp hp_comp
  let eLin : A ≃ₗ[ℂ] p.Copy :=
    { toFun := p.toCopy
      invFun := p.toCopy.symm
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := map_add p.toCopy
      map_smul' := map_smul p.toCopy }
  have heCont : Continuous eLin :=
    AddMonoidHomClass.continuous_of_bound eLin.toLinearMap.toAddMonoidHom C₁ fun a ↦ by
      simpa [eLin] using hupper a
  let eCLE : A ≃L[ℂ] p.Copy := eLin.toContinuousLinearEquivOfContinuous heCont
  refine ⟨C₁, hC₁, ‖(eCLE.symm : p.Copy →L[ℂ] A)‖ + 1, by positivity, fun a ↦ ⟨hupper a, ?_⟩⟩
  have h1 := (eCLE.symm : p.Copy →L[ℂ] A).le_opNorm (eCLE a)
  rw [ContinuousLinearEquiv.coe_coe, eCLE.symm_apply_apply] at h1
  have h2 : ‖a‖ ≤ ‖(eCLE.symm : p.Copy →L[ℂ] A)‖ * p a := h1
  change ‖a‖ ≤ (‖(eCLE.symm : p.Copy →L[ℂ] A)‖ + 1) * p a
  nlinarith [p.apply_nonneg a]

end PartialNecessity

section UniqueNormModuleProd

variable {A X : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NonUnitalModule A X] [NonUnitalModule Aᵐᵒᵖ X]
  [IsScalarTower A A X] [IsScalarTower Aᵐᵒᵖ Aᵐᵒᵖ X] [SMulCommClass A Aᵐᵒᵖ X]
  [IsBoundedSMul A X] [IsBoundedSMul Aᵐᵒᵖ X]

/-- If `A` and `ZeroMulAlgebra X` both have unique algebra norms, then `ModuleProd A X` has a
unique algebra norm. -/
theorem hasUniqueAlgebraNorm_moduleProd_of_unique
    (hA : HasUniqueAlgebraNorm A) (hX : HasUniqueAlgebraNorm (ZeroMulAlgebra X)) :
    HasUniqueAlgebraNorm (ModuleProd A X) := by
  have hQuot : HasUniqueAlgebraNorm (ModuleProd A X ⧸ ModuleProd.rightIdeal A X) :=
    (exists_algebraNormClasses_eq_singleton_congr
      (ModuleProd.quotientRightIdealAlgEquiv A X)).mpr hA
  have hIdeal : HasUniqueAlgebraNorm (ModuleProd.rightIdeal A X) :=
    (exists_algebraNormClasses_eq_singleton_congr (ModuleProd.rightIdealAlgEquiv A X)).mpr hX
  exact unique_algebraNorm_of_ideal_and_quotient (ModuleProd.rightIdeal A X) hQuot hIdeal

/-- Sum algebra norm `(a, x) ↦ p a + r ⟨x⟩` on `ModuleProd A X` when the `A`-bimodule action on
`X` vanishes. -/
private def sumNormOfZeroAction
    (hzero : ∀ (a : A) (x : X), a • x = 0 ∧ MulOpposite.op a • x = 0)
    (p : NonUnitalAlgebraNorm A) (r : NonUnitalAlgebraNorm (ZeroMulAlgebra X)) :
    NonUnitalAlgebraNorm (ModuleProd A X) where
  toFun z := p z.fst + r ⟨z.snd⟩
  map_zero' := by
    change p 0 + r (0 : ZeroMulAlgebra X) = 0
    simp
  add_le' z w := by
    simp only [ModuleProd.fst_add, ModuleProd.snd_add]
    have hadd : r ⟨z.snd + w.snd⟩ ≤ r ⟨z.snd⟩ + r ⟨w.snd⟩ :=
      map_add_le_add r ⟨z.snd⟩ ⟨w.snd⟩
    linarith [map_add_le_add p z.fst w.fst]
  neg' z := by
    have hneg : r ⟨-z.snd⟩ = r ⟨z.snd⟩ := map_neg_eq_map r ⟨z.snd⟩
    simp [hneg]
  mul_le' z w := by
    simp only [ModuleProd.fst_mul, ModuleProd.snd_mul, (hzero z.fst w.snd).1,
      (hzero w.fst z.snd).2, add_zero]
    have hr0 : r ⟨(0 : X)⟩ = 0 := map_zero r
    rw [hr0, add_zero]
    nlinarith [p.map_mul_le_mul z.fst w.fst, p.apply_nonneg z.fst, p.apply_nonneg w.fst,
      r.apply_nonneg ⟨z.snd⟩, r.apply_nonneg ⟨w.snd⟩]
  eq_zero_of_map_eq_zero' z hz := by
    have hp0 : p z.fst = 0 := by linarith [p.apply_nonneg z.fst, r.apply_nonneg ⟨z.snd⟩]
    have hr0 : r ⟨z.snd⟩ = 0 := by linarith [p.apply_nonneg z.fst, r.apply_nonneg ⟨z.snd⟩]
    have hval0 : (⟨z.snd⟩ : ZeroMulAlgebra X) = 0 := (r.eq_zero_iff).mp hr0
    exact ModuleProd.ext ((p.eq_zero_iff).mp hp0) (congrArg ZeroMulAlgebra.val hval0)
  smul' c z := by
    have hsmul : r ⟨c • z.snd⟩ = ‖c‖ * r ⟨z.snd⟩ := r.map_smul_eq_mul c ⟨z.snd⟩
    simp only [ModuleProd.fst_smul, ModuleProd.snd_smul, p.map_smul_eq_mul, hsmul]
    ring

/-- When the `A`-bimodule action on `X` vanishes, `ModuleProd A X` has a unique algebra norm if
and only if both `A` and `ZeroMulAlgebra X` have unique algebra norms. -/
theorem hasUniqueAlgebraNorm_moduleProd_iff_of_zero_action
    (hzero : ∀ (a : A) (x : X), a • x = 0 ∧ MulOpposite.op a • x = 0) :
    HasUniqueAlgebraNorm (ModuleProd A X) ↔
      HasUniqueAlgebraNorm A ∧ HasUniqueAlgebraNorm (ZeroMulAlgebra X) := by
  refine ⟨fun hProd ↦ ⟨?_, ?_⟩, fun ⟨hA, hX⟩ ↦ hasUniqueAlgebraNorm_moduleProd_of_unique hA hX⟩
  · rw [hasUniqueAlgebraNorm_iff, hasUniqueAlgebraNorm_iff_forall_equiv_ofNorm] at hProd ⊢
    intro p
    obtain ⟨C₁, hC₁, C₂, hC₂, hq⟩ :=
      hProd (sumNormOfZeroAction hzero p (NonUnitalAlgebraNorm.ofNorm (ZeroMulAlgebra X)))
    refine ⟨C₁, hC₁, C₂, hC₂, fun a ↦ ?_⟩
    have ha := hq ⟨a, 0⟩
    change p a + ‖(⟨0⟩ : ZeroMulAlgebra X)‖ ≤ C₁ * (‖a‖ + ‖(0 : X)‖) ∧
      ‖a‖ + ‖(0 : X)‖ ≤ C₂ * (p a + ‖(⟨0⟩ : ZeroMulAlgebra X)‖) at ha
    simpa using ha
  · rw [hasUniqueAlgebraNorm_iff, hasUniqueAlgebraNorm_iff_forall_equiv_ofNorm] at hProd ⊢
    intro r
    obtain ⟨C₁, hC₁, C₂, hC₂, hq⟩ :=
      hProd (sumNormOfZeroAction hzero (NonUnitalAlgebraNorm.ofNorm A) r)
    refine ⟨C₁, hC₁, C₂, hC₂, fun x ↦ ?_⟩
    have hx := hq ⟨0, x.val⟩
    change ‖(0 : A)‖ + r x ≤ C₁ * (‖(0 : A)‖ + ‖x‖) ∧
      ‖(0 : A)‖ + ‖x‖ ≤ C₂ * (‖(0 : A)‖ + r x) at hx
    simpa using hx

end UniqueNormModuleProd

end Papers.arxiv_2301_03948
