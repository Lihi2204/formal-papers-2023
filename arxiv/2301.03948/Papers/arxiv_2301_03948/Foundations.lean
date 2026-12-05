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

public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundations: Non-Unital Algebra Norms, Faithfulness, Algebra Ideals, and Quotient Norms

This module establishes the foundational definitions, normed algebra quotient structures, and the
ideal-tower uniqueness criterion for complex (not necessarily unital) algebras and Banach algebras
in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2301_03948.NonUnitalAlgebraNorm`: submultiplicative complex vector-space norms on
  a possibly non-unital complex algebra `A`, together with `ofNorm`, `add`, `comapOfInjective`,
  `congr`, the normed copy `Copy`, norm equivalence `Equiv`, and completeness `IsComplete`.
- `Papers.arxiv_2301_03948.AlgebraNormClassQuot`, `algebraNormClasses`,
  `completeAlgebraNormClasses`, `HasUniqueAlgebraNorm`: equivalence classes of algebra norms
  $N(\mathcal{A})$ and complete algebra norms $N_c(\mathcal{A})$, invariance under non-unital
  algebra equivalences, and uniqueness on zero-multiplication finite-dimensional algebras and on
  $\mathbb{C}$.
- `Papers.arxiv_2301_03948.IsFaithfulOver`, `IsFaithfulAlgebra`: faithfulness over a subset/ideal
  and faithfulness of an algebra.
- `Papers.arxiv_2301_03948.IsAlgebraIdeal`: two-sided $\mathbb{C}$-algebra ideals
  `I : Submodule ℂ A`, their induced non-unital normed ring structures on `I` and `A ⧸ I`
  (compatible without diamonds with Mathlib's `Submodule` and `Submodule.Quotient` normed group and
  normed space instances), `quotientMkAlg`, and the first isomorphism theorem
  `quotientKerAlgEquivOfSurjective`.
- `Papers.arxiv_2301_03948.unique_algebraNorm_of_ideal_and_quotient`,
  `Papers.arxiv_2301_03948.unique_algebraNorm_quotient_of_tower`, and
  `Papers.arxiv_2301_03948.unique_algebraNorm_quotient_of_tower_of_dim_le_one`: uniqueness of
  algebra norm for extensions and towers of closed two-sided ideals in a complex Banach algebra.

## Source correspondence

- `Article_JGP_.tex`, Section 1 (line 67): `NonUnitalAlgebraNorm`,
  `algebraNormClasses`, `completeAlgebraNormClasses`, `HasUniqueAlgebraNorm`, `IsFaithfulOver`,
  `IsFaithfulAlgebra`.
- `Article_JGP_.tex`, Proposition 2.1 (, lines 73–75):
  `unique_algebraNorm_of_ideal_and_quotient`, `unique_algebraNorm_quotient_of_tower`,
  `unique_algebraNorm_quotient_of_tower_of_dim_le_one`.

## Formalization notes

None in the material formalized in this file.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal NonUnitalAlgEquiv

namespace Papers.arxiv_2301_03948

/-! ### 1. Non-unital complex algebra norms, $N(\mathcal{A})$, and $N_c(\mathcal{A})$ -/

/-- A complex algebra norm on a (possibly non-unital) $\mathbb{C}$-algebra `A`: a ring norm on `A`
that is simultaneously a $\mathbb{C}$-seminorm (`p (c • a) = ‖c‖ * p a`). -/
structure NonUnitalAlgebraNorm (A : Type*) [NonUnitalRing A] [Module ℂ A]
    extends RingNorm A, Seminorm ℂ A

/-- Reinterpret a `NonUnitalAlgebraNorm` as a `RingNorm` by forgetting complex homogeneity. -/
add_decl_doc NonUnitalAlgebraNorm.toRingNorm

/-- Reinterpret a `NonUnitalAlgebraNorm` as a complex `Seminorm` by forgetting
submultiplicativity. -/
add_decl_doc NonUnitalAlgebraNorm.toSeminorm

namespace NonUnitalAlgebraNorm

section Algebraic

variable {A B : Type*} [NonUnitalRing A] [Module ℂ A] [NonUnitalRing B] [Module ℂ B]

/-- Coercion of a `NonUnitalAlgebraNorm` to a real-valued function on `A`. -/
@[macro_inline]
instance instFunLike : FunLike (NonUnitalAlgebraNorm A) A ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; ext a; exact congrFun h a

/-- `NonUnitalAlgebraNorm A` satisfies `RingNormClass`. -/
instance instRingNormClass : RingNormClass (NonUnitalAlgebraNorm A) A ℝ where
  map_zero f := f.map_zero'
  map_add_le_add f := f.add_le'
  map_mul_le_mul f := f.mul_le'
  map_neg_eq_map f := f.neg'
  eq_zero_of_map_eq_zero f := f.eq_zero_of_map_eq_zero' _

/-- `NonUnitalAlgebraNorm A` satisfies `SeminormClass` over `ℂ`. -/
instance instSeminormClass : SeminormClass (NonUnitalAlgebraNorm A) ℂ A where
  map_zero f := f.map_zero'
  map_add_le_add f := f.add_le'
  map_neg_eq_map f := f.neg'
  map_smul_eq_mul f := f.smul'

/-- Two complex algebra norms are equal if and only if they agree on every element. -/
@[ext]
theorem ext {p q : NonUnitalAlgebraNorm A} (h : ∀ a : A, p a = q a) : p = q := DFunLike.ext p q h

/-- Evaluating `p.toRingNorm` agrees with evaluating `p`. -/
@[simp, grind =]
theorem toRingNorm_apply (p : NonUnitalAlgebraNorm A) (a : A) : p.toRingNorm a = p a := rfl

/-- Evaluating `p.toSeminorm` agrees with evaluating `p`. -/
@[simp, grind =]
theorem toSeminorm_apply (p : NonUnitalAlgebraNorm A) (a : A) : p.toSeminorm a = p a := rfl

/-- Submultiplicativity `p (a * b) ≤ p a * p b` of a complex algebra norm. -/
theorem map_mul_le_mul (p : NonUnitalAlgebraNorm A) (a b : A) : p (a * b) ≤ p a * p b :=
  p.mul_le' a b

/-- Complex homogeneity `p (c • a) = ‖c‖ * p a` of a complex algebra norm. -/
@[simp, grind =]
theorem map_smul_eq_mul (p : NonUnitalAlgebraNorm A) (c : ℂ) (a : A) : p (c • a) = ‖c‖ * p a :=
  p.smul' c a

/-- Nonnegativity `0 ≤ p a` of a complex algebra norm. -/
theorem apply_nonneg (p : NonUnitalAlgebraNorm A) (a : A) : 0 ≤ p a :=
  NonnegHomClass.apply_nonneg p a

/-- Definiteness `p a = 0 ↔ a = 0` of a complex algebra norm. -/
@[simp, grind =]
theorem eq_zero_iff (p : NonUnitalAlgebraNorm A) {a : A} : p a = 0 ↔ a = 0 :=
  map_eq_zero_iff_eq_zero p

/-- The sum of two complex algebra norms on `A` is again a complex algebra norm on `A`. -/
def add (p q : NonUnitalAlgebraNorm A) : NonUnitalAlgebraNorm A where
  toFun a := p a + q a
  map_zero' := by simp
  add_le' a b := (add_le_add (map_add_le_add p a b) (map_add_le_add q a b)).trans_eq (by ring)
  neg' a := by simp
  mul_le' a b := (add_le_add (p.map_mul_le_mul a b) (q.map_mul_le_mul a b)).trans
    (by nlinarith [p.apply_nonneg a, p.apply_nonneg b, q.apply_nonneg a, q.apply_nonneg b])
  eq_zero_of_map_eq_zero' a ha :=
    (p.eq_zero_iff).mp (by linarith [p.apply_nonneg a, q.apply_nonneg a])
  smul' c a := by simp only [p.map_smul_eq_mul, q.map_smul_eq_mul, mul_add]

/-- Definitional unfolding of `NonUnitalAlgebraNorm.add`. -/
theorem add_def (p q : NonUnitalAlgebraNorm A) (a : A) : p.add q a = p a + q a := rfl

/-- Addition on `NonUnitalAlgebraNorm A` given by pointwise sum. -/
instance instAdd : Add (NonUnitalAlgebraNorm A) := ⟨add⟩

/-- Pointwise evaluation of the sum of two complex algebra norms. -/
@[simp, grind =]
theorem add_apply (p q : NonUnitalAlgebraNorm A) (a : A) : (p + q) a = p a + q a := rfl

/-- Pullback of a complex algebra norm along an injective `f : B →ₙₐ[ℂ] A`. -/
def comapOfInjective (f : B →ₙₐ[ℂ] A) (hf : Function.Injective f)
    (p : NonUnitalAlgebraNorm A) : NonUnitalAlgebraNorm B where
  toFun b := p (f b)
  map_zero' := by simp
  add_le' x y := by simpa only [map_add] using map_add_le_add p (f x) (f y)
  neg' x := by simp [map_neg]
  mul_le' x y := by simpa only [map_mul] using p.map_mul_le_mul (f x) (f y)
  eq_zero_of_map_eq_zero' x hx := hf (by simpa using (p.eq_zero_iff).mp hx)
  smul' c x := by simp [map_smul]

/-- Definitional characterization of `comapOfInjective`. -/
theorem comapOfInjective_def (f : B →ₙₐ[ℂ] A) (hf : Function.Injective f)
    (p : NonUnitalAlgebraNorm A) (b : B) : p.comapOfInjective f hf b = p (f b) := rfl

/-- Pointwise evaluation of `comapOfInjective`. -/
@[simp, grind =]
theorem comapOfInjective_apply (f : B →ₙₐ[ℂ] A) (hf : Function.Injective f)
    (p : NonUnitalAlgebraNorm A) (b : B) : p.comapOfInjective f hf b = p (f b) := rfl

/-- Bijection between complex algebra norms induced by `e : A ≃ₙₐ[ℂ] B` (`p ↦ b ↦ p (e.symm b)`). -/
def congr (e : A ≃ₙₐ[ℂ] B) : NonUnitalAlgebraNorm A ≃ NonUnitalAlgebraNorm B where
  toFun p := p.comapOfInjective e.symm.toNonUnitalAlgHom e.symm.injective
  invFun q := q.comapOfInjective e.toNonUnitalAlgHom e.injective
  left_inv p := by ext a; exact congrArg p (e.symm_apply_apply a)
  right_inv q := by ext b; exact congrArg q (e.apply_symm_apply b)

/-- Definitional characterization of `NonUnitalAlgebraNorm.congr`. -/
theorem congr_def (e : A ≃ₙₐ[ℂ] B) (p : NonUnitalAlgebraNorm A) (b : B) :
    congr e p b = p (e.symm b) := rfl

/-- Pointwise evaluation of `NonUnitalAlgebraNorm.congr`. -/
@[simp, grind =]
theorem congr_apply (e : A ≃ₙₐ[ℂ] B) (p : NonUnitalAlgebraNorm A) (b : B) :
    congr e p b = p (e.symm b) := rfl

/-- Pointwise evaluation of `(NonUnitalAlgebraNorm.congr e).symm`. -/
@[simp, grind =]
theorem congr_symm_apply (e : A ≃ₙₐ[ℂ] B) (q : NonUnitalAlgebraNorm B) (a : A) :
    (congr e).symm q a = q (e a) := rfl

/-- Wrapper type of `A` endowed with the `NonUnitalNormedRing` and `NormedSpace ℂ` structure
induced by `p : NonUnitalAlgebraNorm A`. -/
structure Copy (_p : NonUnitalAlgebraNorm A) where
  /-- Underlying element of `A`. -/
  val : A

/-- Extensionality for `NonUnitalAlgebraNorm.Copy`. -/
@[ext]
theorem Copy.ext {p : NonUnitalAlgebraNorm A} {x y : p.Copy} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Non-unital ring structure on `p.Copy`. -/
instance instCopyNonUnitalRing (p : NonUnitalAlgebraNorm A) : NonUnitalRing p.Copy where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  mul x y := ⟨x.val * y.val⟩
  add_assoc x y z := Copy.ext (add_assoc x.val y.val z.val)
  zero_add x := Copy.ext (zero_add x.val)
  add_zero x := Copy.ext (add_zero x.val)
  nsmul_zero x := Copy.ext (zero_nsmul x.val)
  nsmul_succ n x := Copy.ext (succ_nsmul x.val n)
  sub_eq_add_neg x y := Copy.ext (sub_eq_add_neg x.val y.val)
  zsmul_zero' x := Copy.ext (zero_zsmul x.val)
  zsmul_succ' n x := Copy.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := Copy.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := Copy.ext (neg_add_cancel x.val)
  add_comm x y := Copy.ext (add_comm x.val y.val)
  left_distrib x y z := Copy.ext (left_distrib x.val y.val z.val)
  right_distrib x y z := Copy.ext (right_distrib x.val y.val z.val)
  zero_mul x := Copy.ext (zero_mul x.val)
  mul_zero x := Copy.ext (mul_zero x.val)
  mul_assoc x y z := Copy.ext (mul_assoc x.val y.val z.val)

/-- Norm on `p.Copy` given by `p x.val`. -/
instance instCopyNorm (p : NonUnitalAlgebraNorm A) : Norm p.Copy where
  norm x := p x.val

/-- Non-unital normed ring structure on `p.Copy` with norm `p`. -/
instance instCopyNonUnitalNormedRing (p : NonUnitalAlgebraNorm A) :
    NonUnitalNormedRing p.Copy :=
  { instCopyNonUnitalRing p, instCopyNorm p with
    dist := fun x y => p (-x.val + y.val)
    dist_self := fun x => by simp
    dist_comm := fun x y => by
      have h : -x.val + y.val = -(-y.val + x.val) := by abel
      rw [h, map_neg_eq_map]
    dist_triangle := fun x y z => by
      have h : -x.val + z.val = (-x.val + y.val) + (-y.val + z.val) := by abel
      rw [h]
      exact map_add_le_add p _ _
    eq_of_dist_eq_zero := fun {x y} h => by
      have h0 : -x.val + y.val = 0 := (p.eq_zero_iff).mp h
      exact Copy.ext (neg_add_eq_zero.mp h0)
    dist_eq := fun _ _ => rfl
    norm_mul_le := fun x y => p.map_mul_le_mul x.val y.val }

/-- Complex normed vector space structure on `p.Copy`. -/
instance instCopyNormedSpace (p : NonUnitalAlgebraNorm A) : NormedSpace ℂ p.Copy where
  smul c x := ⟨c • x.val⟩
  one_smul x := Copy.ext (one_smul ℂ x.val)
  mul_smul c d x := Copy.ext (mul_smul c d x.val)
  smul_zero c := Copy.ext (smul_zero c)
  smul_add c x y := Copy.ext (smul_add c x.val y.val)
  add_smul c d x := Copy.ext (add_smul c d x.val)
  zero_smul x := Copy.ext (zero_smul ℂ x.val)
  norm_smul_le c x := (p.map_smul_eq_mul c x.val).le

/-- Scalar tower compatibility on `p.Copy`. -/
instance instCopyIsScalarTower [IsScalarTower ℂ A A] (p : NonUnitalAlgebraNorm A) :
    IsScalarTower ℂ p.Copy p.Copy where
  smul_assoc c x y := Copy.ext (smul_assoc c x.val y.val)

/-- Scalar commutativity compatibility on `p.Copy`. -/
instance instCopySMulCommClass [SMulCommClass ℂ A A] (p : NonUnitalAlgebraNorm A) :
    SMulCommClass ℂ p.Copy p.Copy where
  smul_comm c x y := Copy.ext (smul_comm c x.val y.val)

/-- The canonical non-unital $\mathbb{C}$-algebra equivalence `A ≃ₙₐ[ℂ] p.Copy`. -/
def toCopy (p : NonUnitalAlgebraNorm A) : A ≃ₙₐ[ℂ] p.Copy where
  toFun a := ⟨a⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := Copy.ext rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `(p.toCopy a).val` returns `a`. -/
theorem toCopy_def (p : NonUnitalAlgebraNorm A) (a : A) : (p.toCopy a).val = a := rfl

/-- The norm of `p.toCopy a` in `p.Copy` is `p a`. -/
@[simp, grind =]
theorem norm_toCopy (p : NonUnitalAlgebraNorm A) (a : A) : ‖p.toCopy a‖ = p a := rfl

/-- Evaluating `p` on `p.toCopy.symm x` gives `‖x‖` in `p.Copy`. -/
@[simp, grind =]
theorem apply_toCopy_symm (p : NonUnitalAlgebraNorm A) (x : p.Copy) :
    p (p.toCopy.symm x) = ‖x‖ := rfl

/-- Distance in `p.Copy` between `p.toCopy a` and `p.toCopy b` equals `p (a - b)`. -/
theorem dist_toCopy (p : NonUnitalAlgebraNorm A) (a b : A) :
    dist (p.toCopy a) (p.toCopy b) = p (a - b) := by
  rw [dist_eq_norm, ← map_sub, norm_toCopy]

/-- Distance in `p.Copy` between `x` and `y` equals `p (p.toCopy.symm x - p.toCopy.symm y)`. -/
theorem dist_copy (p : NonUnitalAlgebraNorm A) (x y : p.Copy) :
    dist x y = p (p.toCopy.symm x - p.toCopy.symm y) := by
  rw [dist_eq_norm, ← p.apply_toCopy_symm (x - y), map_sub]

/-- Two complex algebra norms `p` and `q` on `A` are equivalent if each dominates the other up to a
positive constant. -/
def Equiv (p q : NonUnitalAlgebraNorm A) : Prop :=
  ∃ C₁ > 0, ∃ C₂ > 0, ∀ a : A, p a ≤ C₁ * q a ∧ q a ≤ C₂ * p a

/-- Definitional unfolding of `NonUnitalAlgebraNorm.Equiv`. -/
theorem equiv_def (p q : NonUnitalAlgebraNorm A) :
    p.Equiv q ↔ ∃ C₁ > 0, ∃ C₂ > 0, ∀ a : A, p a ≤ C₁ * q a ∧ q a ≤ C₂ * p a := Iff.rfl

/-- Grind characterization of `NonUnitalAlgebraNorm.Equiv`. -/
@[grind =]
theorem equiv_iff (p q : NonUnitalAlgebraNorm A) :
    p.Equiv q ↔ ∃ C₁ > 0, ∃ C₂ > 0, ∀ a : A, p a ≤ C₁ * q a ∧ q a ≤ C₂ * p a := Iff.rfl

/-- Equivalence of complex algebra norms is reflexive. -/
theorem Equiv.refl (p : NonUnitalAlgebraNorm A) : p.Equiv p :=
  ⟨1, one_pos, 1, one_pos, fun _ => by simp⟩

/-- Equivalence of complex algebra norms is symmetric. -/
theorem Equiv.symm {p q : NonUnitalAlgebraNorm A} (h : p.Equiv q) : q.Equiv p :=
  let ⟨C₁, hC₁, C₂, hC₂, h⟩ := h; ⟨C₂, hC₂, C₁, hC₁, fun a => ⟨(h a).2, (h a).1⟩⟩

/-- Equivalence of complex algebra norms is transitive. -/
theorem Equiv.trans {p q r : NonUnitalAlgebraNorm A} (hpq : p.Equiv q) (hqr : q.Equiv r) :
    p.Equiv r := by
  rcases hpq with ⟨C₁, hC₁, C₂, hC₂, hpq⟩; rcases hqr with ⟨D₁, hD₁, D₂, hD₂, hqr⟩
  exact ⟨C₁ * D₁, mul_pos hC₁ hD₁, D₂ * C₂, mul_pos hD₂ hC₂, fun a =>
    ⟨(hpq a).1.trans ((mul_le_mul_of_nonneg_left (hqr a).1 hC₁.le).trans_eq (mul_assoc _ _ _).symm),
     (hqr a).2.trans ((mul_le_mul_of_nonneg_left (hpq a).2 hD₂.le).trans_eq
       (mul_assoc _ _ _).symm)⟩⟩

/-- `NonUnitalAlgebraNorm.congr e` preserves norm equivalence. -/
@[simp, grind =]
theorem congr_equiv_iff (e : A ≃ₙₐ[ℂ] B) {p q : NonUnitalAlgebraNorm A} :
    (congr e p).Equiv (congr e q) ↔ p.Equiv q := by
  simp only [equiv_iff, congr_apply]
  exact ⟨fun ⟨C₁, hC₁, C₂, hC₂, h⟩ => ⟨C₁, hC₁, C₂, hC₂, fun a => by simpa using h (e a)⟩,
    fun ⟨C₁, hC₁, C₂, hC₂, h⟩ => ⟨C₁, hC₁, C₂, hC₂, fun b => h (e.symm b)⟩⟩

variable (A) in
/-- Setoid of complex algebra norms on `A` modulo norm equivalence. -/
def equivSetoid : Setoid (NonUnitalAlgebraNorm A) where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- A complex algebra norm `p` on `A` is complete if `p.Copy` is a complete metric space. -/
def IsComplete (p : NonUnitalAlgebraNorm A) : Prop := CompleteSpace p.Copy

/-- Definitional unfolding of `NonUnitalAlgebraNorm.IsComplete`. -/
theorem isComplete_def (p : NonUnitalAlgebraNorm A) :
    p.IsComplete ↔ CompleteSpace p.Copy := Iff.rfl

/-- Grind characterization of `NonUnitalAlgebraNorm.IsComplete`. -/
@[grind =]
theorem isComplete_iff (p : NonUnitalAlgebraNorm A) :
    p.IsComplete ↔ CompleteSpace p.Copy := Iff.rfl

/-- Equivalent complex algebra norms induce uniform-equivalent metrics on their `Copy` spaces. -/
private theorem isUniformEmbedding_copy_of_equiv {p q : NonUnitalAlgebraNorm A} (h : p.Equiv q) :
    IsUniformEmbedding (fun x : p.Copy => q.toCopy (p.toCopy.symm x)) := by
  rcases h with ⟨C₁, hC₁, C₂, hC₂, h⟩
  have hLip : LipschitzWith ⟨C₂, hC₂.le⟩ (fun x : p.Copy => q.toCopy (p.toCopy.symm x)) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [q.dist_toCopy, p.dist_copy]; exact (h _).2
  have hAnti : AntilipschitzWith ⟨C₁, hC₁.le⟩ (fun x : p.Copy => q.toCopy (p.toCopy.symm x)) :=
    AntilipschitzWith.of_le_mul_dist fun x y => by
      rw [q.dist_toCopy, p.dist_copy]; exact (h _).1
  exact hAnti.isUniformEmbedding hLip.uniformContinuous

/-- Completeness is invariant under equivalence of complex algebra norms. -/
theorem Equiv.isComplete_iff {p q : NonUnitalAlgebraNorm A} (h : p.Equiv q) :
    p.IsComplete ↔ q.IsComplete := by
  rw [NonUnitalAlgebraNorm.isComplete_iff, NonUnitalAlgebraNorm.isComplete_iff]
  have hu := isUniformEmbedding_copy_of_equiv h
  have hsurj : Function.Surjective (fun x : p.Copy => q.toCopy (p.toCopy.symm x)) := fun y =>
    ⟨p.toCopy (q.toCopy.symm y), by simp⟩
  exact hu.isUniformInducing.completeSpace_congr hsurj

/-- Transport along `e : A ≃ₙₐ[ℂ] B` preserves completeness of complex algebra norms. -/
@[simp, grind =]
theorem congr_isComplete_iff (e : A ≃ₙₐ[ℂ] B) (p : NonUnitalAlgebraNorm A) :
    (congr e p).IsComplete ↔ p.IsComplete := by
  rw [isComplete_iff, isComplete_iff]
  let iso : (congr e p).Copy ≃ᵢ p.Copy :=
    { toFun := fun b => p.toCopy (e.symm ((congr e p).toCopy.symm b))
      invFun := fun a => (congr e p).toCopy (e (p.toCopy.symm a))
      left_inv := fun b => by simp
      right_inv := fun a => by simp
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        rw [p.dist_toCopy, (congr e p).dist_copy, ← map_sub, congr_apply] }
  exact IsometryEquiv.completeSpace_iff iso

end Algebraic

section Normed

variable (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A]

/-- The ambient norm on a complex normed non-unital ring `A` as a `NonUnitalAlgebraNorm A`. -/
def ofNorm : NonUnitalAlgebraNorm A where
  toFun := norm
  map_zero' := norm_zero
  add_le' := norm_add_le
  neg' := norm_neg
  mul_le' := norm_mul_le
  eq_zero_of_map_eq_zero' _ := norm_eq_zero.mp
  smul' := norm_smul

/-- Definitional characterization of `NonUnitalAlgebraNorm.ofNorm`. -/
theorem ofNorm_def (a : A) : ofNorm A a = ‖a‖ := rfl

/-- Pointwise evaluation of `NonUnitalAlgebraNorm.ofNorm`. -/
@[simp, grind =]
theorem ofNorm_apply (a : A) : ofNorm A a = ‖a‖ := rfl

/-- When `A` is complete under its ambient norm, `ofNorm A` is a complete algebra norm. -/
theorem ofNorm_isComplete [CompleteSpace A] : (ofNorm A).IsComplete := by
  rw [isComplete_iff]
  let iso : A ≃ᵢ (ofNorm A).Copy :=
    { toFun := (ofNorm A).toCopy
      invFun := (ofNorm A).toCopy.symm
      left_inv := fun _ => by simp
      right_inv := fun _ => by simp
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        rw [(ofNorm A).dist_toCopy, dist_eq_norm, ofNorm_apply] }
  exact (IsometryEquiv.completeSpace_iff iso).mp inferInstance

end Normed

end NonUnitalAlgebraNorm

/-! ### Equivalence-class quotient $N(\mathcal{A})$, $N_c(\mathcal{A})$, and uniqueness -/

section NormClassesAlgebraic

variable (A B : Type*) [NonUnitalRing A] [Module ℂ A] [NonUnitalRing B] [Module ℂ B]

/-- Equivalence classes of complex algebra norms on `A` up to norm equivalence. -/
def AlgebraNormClassQuot : Type _ := Quotient (NonUnitalAlgebraNorm.equivSetoid A)

variable {A B}

/-- The equivalence class in `AlgebraNormClassQuot A` of an algebra norm `p`. -/
def NonUnitalAlgebraNorm.toClass (p : NonUnitalAlgebraNorm A) : AlgebraNormClassQuot A :=
  Quotient.mk (NonUnitalAlgebraNorm.equivSetoid A) p

/-- Definitional unfolding of `NonUnitalAlgebraNorm.toClass`. -/
theorem NonUnitalAlgebraNorm.toClass_def (p : NonUnitalAlgebraNorm A) :
    p.toClass = Quotient.mk (NonUnitalAlgebraNorm.equivSetoid A) p := rfl

/-- Two algebra norms represent the same class iff they are equivalent. -/
@[simp, grind =]
theorem NonUnitalAlgebraNorm.toClass_eq_iff {p q : NonUnitalAlgebraNorm A} :
    p.toClass = q.toClass ↔ p.Equiv q :=
  Quotient.eq (r := NonUnitalAlgebraNorm.equivSetoid A)

/-- Every element of `AlgebraNormClassQuot A` is `p.toClass` for some `p`. -/
theorem AlgebraNormClassQuot.exists_rep (c : AlgebraNormClassQuot A) :
    ∃ p : NonUnitalAlgebraNorm A, p.toClass = c := Quotient.exists_rep c

variable (A) in
/-- The set $N(\mathcal{A})$ of all equivalence classes of complex algebra norms on `A`. -/
def algebraNormClasses : Set (AlgebraNormClassQuot A) := Set.univ

/-- Definitional unfolding of `algebraNormClasses`. -/
theorem algebraNormClasses_def :
    algebraNormClasses A = (Set.univ : Set (AlgebraNormClassQuot A)) := rfl

/-- Every equivalence class belongs to `algebraNormClasses A`. -/
@[simp]
theorem mem_algebraNormClasses (c : AlgebraNormClassQuot A) : c ∈ algebraNormClasses A := trivial

variable (A) in
/-- The set $N_c(\mathcal{A})$ of equivalence classes of complete (Banach) algebra norms on `A`. -/
def completeAlgebraNormClasses : Set (AlgebraNormClassQuot A) :=
  { c | ∃ p : NonUnitalAlgebraNorm A, p.toClass = c ∧ p.IsComplete }

/-- Definitional unfolding of `completeAlgebraNormClasses`. -/
theorem completeAlgebraNormClasses_def :
    completeAlgebraNormClasses A =
      { c | ∃ p : NonUnitalAlgebraNorm A, p.toClass = c ∧ p.IsComplete } := rfl

/-- A norm class `p.toClass` belongs to $N_c(\mathcal{A})$ iff `p` is complete. -/
@[simp, grind =]
theorem mem_completeAlgebraNormClasses_iff {p : NonUnitalAlgebraNorm A} :
    p.toClass ∈ completeAlgebraNormClasses A ↔ p.IsComplete :=
  ⟨fun ⟨_, hq, hqc⟩ => (NonUnitalAlgebraNorm.toClass_eq_iff.mp hq).isComplete_iff.mp hqc,
   fun hp => ⟨p, rfl, hp⟩⟩

variable (A) in
/-- Predicate stating that $N(\mathcal{A})$ is a singleton. -/
def HasUniqueAlgebraNorm : Prop := ∃ c, algebraNormClasses A = {c}

/-- Definitional unfolding of `HasUniqueAlgebraNorm`. -/
theorem hasUniqueAlgebraNorm_def :
    HasUniqueAlgebraNorm A ↔ ∃ c, algebraNormClasses A = {c} := Iff.rfl

/-- Simp/grind characterization of `HasUniqueAlgebraNorm`. -/
@[simp, grind =]
theorem hasUniqueAlgebraNorm_iff :
    HasUniqueAlgebraNorm A ↔ ∃ c, algebraNormClasses A = {c} := Iff.rfl

/-- `algebraNormClasses A` is a singleton iff `NonUnitalAlgebraNorm A` is nonempty and any two
algebra norms on `A` are equivalent. -/
theorem exists_algebraNormClasses_eq_singleton_iff :
    (∃ c, algebraNormClasses A = {c}) ↔
      Nonempty (NonUnitalAlgebraNorm A) ∧ ∀ p q : NonUnitalAlgebraNorm A, p.Equiv q := by
  constructor
  · rintro ⟨c, hc⟩; obtain ⟨p₀, rfl⟩ := AlgebraNormClassQuot.exists_rep c
    refine ⟨⟨p₀⟩, fun p q => ?_⟩
    have hp : p.toClass = p₀.toClass := Set.mem_singleton_iff.mp (hc ▸ mem_algebraNormClasses _)
    have hq : q.toClass = p₀.toClass := Set.mem_singleton_iff.mp (hc ▸ mem_algebraNormClasses _)
    exact NonUnitalAlgebraNorm.toClass_eq_iff.mp (hp.trans hq.symm)
  · rintro ⟨⟨p₀⟩, hall⟩
    refine ⟨p₀.toClass, Set.ext fun c => ?_⟩
    obtain ⟨p, rfl⟩ := AlgebraNormClassQuot.exists_rep c
    simpa using hall p p₀

/-- Bijection between equivalence-class quotients of algebra norms induced by `e : A ≃ₙₐ[ℂ] B`. -/
def AlgebraNormClassQuot.congr (e : A ≃ₙₐ[ℂ] B) :
    AlgebraNormClassQuot A ≃ AlgebraNormClassQuot B where
  toFun := Quotient.map' (NonUnitalAlgebraNorm.congr e) fun _ _ h =>
    (NonUnitalAlgebraNorm.congr_equiv_iff e).mpr h
  invFun := Quotient.map' (NonUnitalAlgebraNorm.congr e.symm) fun _ _ h =>
    (NonUnitalAlgebraNorm.congr_equiv_iff e.symm).mpr h
  left_inv c := by
    obtain ⟨p, rfl⟩ := AlgebraNormClassQuot.exists_rep c
    change (NonUnitalAlgebraNorm.congr e.symm (NonUnitalAlgebraNorm.congr e p)).toClass = p.toClass
    congr 1; ext a; simp
  right_inv d := by
    obtain ⟨q, rfl⟩ := AlgebraNormClassQuot.exists_rep d
    change (NonUnitalAlgebraNorm.congr e (NonUnitalAlgebraNorm.congr e.symm q)).toClass = q.toClass
    congr 1; ext b; simp

/-- Evaluation of `AlgebraNormClassQuot.congr e` on a class `p.toClass`. -/
@[simp, grind =]
theorem AlgebraNormClassQuot.congr_toClass (e : A ≃ₙₐ[ℂ] B) (p : NonUnitalAlgebraNorm A) :
    AlgebraNormClassQuot.congr e p.toClass = (NonUnitalAlgebraNorm.congr e p).toClass := rfl

/-- Evaluation of `(AlgebraNormClassQuot.congr e).symm` on a class `q.toClass`. -/
@[simp, grind =]
theorem AlgebraNormClassQuot.congr_symm_toClass (e : A ≃ₙₐ[ℂ] B) (q : NonUnitalAlgebraNorm B) :
    (AlgebraNormClassQuot.congr e).symm q.toClass =
      (NonUnitalAlgebraNorm.congr e.symm q).toClass := rfl

/-- Membership in `completeAlgebraNormClasses` is preserved by `AlgebraNormClassQuot.congr e`. -/
@[simp, grind =]
theorem AlgebraNormClassQuot.mem_completeAlgebraNormClasses_congr_iff (e : A ≃ₙₐ[ℂ] B)
    {c : AlgebraNormClassQuot A} :
    AlgebraNormClassQuot.congr e c ∈ completeAlgebraNormClasses B ↔
      c ∈ completeAlgebraNormClasses A := by
  obtain ⟨p, rfl⟩ := AlgebraNormClassQuot.exists_rep c
  simp only [congr_toClass, mem_completeAlgebraNormClasses_iff,
    NonUnitalAlgebraNorm.congr_isComplete_iff]

/-- Image of `algebraNormClasses A` under `AlgebraNormClassQuot.congr e`. -/
theorem AlgebraNormClassQuot.image_algebraNormClasses (e : A ≃ₙₐ[ℂ] B) :
    AlgebraNormClassQuot.congr e '' algebraNormClasses A = algebraNormClasses B := by
  rw [algebraNormClasses_def, algebraNormClasses_def, Set.image_univ,
    (AlgebraNormClassQuot.congr e).surjective.range_eq]

/-- Image of `completeAlgebraNormClasses A` under `AlgebraNormClassQuot.congr e`. -/
theorem AlgebraNormClassQuot.image_completeAlgebraNormClasses (e : A ≃ₙₐ[ℂ] B) :
    AlgebraNormClassQuot.congr e '' completeAlgebraNormClasses A =
      completeAlgebraNormClasses B := by
  ext d
  refine ⟨fun ⟨c, hc, hcd⟩ => hcd ▸ (mem_completeAlgebraNormClasses_congr_iff e).mpr hc, fun hd =>
    ⟨(AlgebraNormClassQuot.congr e).symm d, ?_,
      (AlgebraNormClassQuot.congr e).apply_symm_apply d⟩⟩
  rw [← (AlgebraNormClassQuot.congr e).apply_symm_apply d] at hd
  exact (mem_completeAlgebraNormClasses_congr_iff e).mp hd

/-- Uniqueness of algebra norm is invariant under non-unital $\mathbb{C}$-algebra isomorphism. -/
theorem exists_algebraNormClasses_eq_singleton_congr (e : A ≃ₙₐ[ℂ] B) :
    (∃ c, algebraNormClasses A = {c}) ↔ (∃ c, algebraNormClasses B = {c}) := by
  refine ⟨fun ⟨c, hc⟩ => ⟨AlgebraNormClassQuot.congr e c, ?_⟩,
    fun ⟨d, hd⟩ => ⟨(AlgebraNormClassQuot.congr e).symm d, ?_⟩⟩
  · rw [← AlgebraNormClassQuot.image_algebraNormClasses e, hc, Set.image_singleton]
  · rw [← AlgebraNormClassQuot.image_algebraNormClasses e.symm, hd, Set.image_singleton]; rfl

/-- Infinitude of $N(\mathcal{A})$ is invariant under non-unital $\mathbb{C}$-algebra
isomorphism. -/
theorem infinite_algebraNormClasses_congr (e : A ≃ₙₐ[ℂ] B) :
    (algebraNormClasses A).Infinite ↔ (algebraNormClasses B).Infinite := by
  rw [← AlgebraNormClassQuot.image_algebraNormClasses e]
  exact (Set.infinite_image_iff (AlgebraNormClassQuot.congr e).injective.injOn).symm

/-- Nonemptiness of $N_c(\mathcal{A})$ is invariant under non-unital $\mathbb{C}$-algebra
isomorphism. -/
theorem nonempty_completeAlgebraNormClasses_congr (e : A ≃ₙₐ[ℂ] B) :
    (completeAlgebraNormClasses A).Nonempty ↔ (completeAlgebraNormClasses B).Nonempty := by
  rw [← AlgebraNormClassQuot.image_completeAlgebraNormClasses e, Set.image_nonempty]

/-- Infinitude of $N_c(\mathcal{A})$ is invariant under non-unital $\mathbb{C}$-algebra
isomorphism. -/
theorem infinite_completeAlgebraNormClasses_congr (e : A ≃ₙₐ[ℂ] B) :
    (completeAlgebraNormClasses A).Infinite ↔ (completeAlgebraNormClasses B).Infinite := by
  rw [← AlgebraNormClassQuot.image_completeAlgebraNormClasses e]
  exact (Set.infinite_image_iff (AlgebraNormClassQuot.congr e).injective.injOn).symm

/-- Uniqueness of complete algebra norm ($N_c(\mathcal{A})$ singleton) is invariant under
non-unital $\mathbb{C}$-algebra isomorphism. -/
theorem exists_completeAlgebraNormClasses_eq_singleton_congr (e : A ≃ₙₐ[ℂ] B) :
    (∃ c, completeAlgebraNormClasses A = {c}) ↔ (∃ c, completeAlgebraNormClasses B = {c}) := by
  refine ⟨fun ⟨c, hc⟩ => ⟨AlgebraNormClassQuot.congr e c, ?_⟩,
    fun ⟨d, hd⟩ => ⟨(AlgebraNormClassQuot.congr e).symm d, ?_⟩⟩
  · rw [← AlgebraNormClassQuot.image_completeAlgebraNormClasses e, hc, Set.image_singleton]
  · rw [← AlgebraNormClassQuot.image_completeAlgebraNormClasses e.symm, hd, Set.image_singleton]
    rfl

/-- Every subsingleton complex algebra has a unique algebra norm (namely the zero norm). -/
theorem unique_algebraNorm_of_subsingleton [Subsingleton A] :
    ∃ c, algebraNormClasses A = {c} := by
  rw [exists_algebraNormClasses_eq_singleton_iff]
  let p₀ : NonUnitalAlgebraNorm A :=
    { toFun := fun _ => 0, map_zero' := rfl, add_le' := fun _ _ => by simp, neg' := fun _ => rfl,
      mul_le' := fun _ _ => by simp, eq_zero_of_map_eq_zero' := fun _ _ => Subsingleton.elim _ _,
      smul' := fun _ _ => by simp }
  exact ⟨⟨p₀⟩, fun p q => ⟨1, one_pos, 1, one_pos, fun a => by rw [Subsingleton.elim a 0]; simp⟩⟩

/-- Underlying `ℂ`-linear equivalence of a `NonUnitalAlgEquiv`. -/
private def algEquivToLinearEquiv (e : A ≃ₙₐ[ℂ] B) : A ≃ₗ[ℂ] B where
  toFun := e
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply
  map_add' := map_add e
  map_smul' := map_smul e

/-- Any finite-dimensional complex algebra that already admits at least one algebra norm has a
unique algebra norm up to equivalence (all norms on a finite-dimensional complex vector space are
equivalent). -/
theorem unique_algebraNorm_of_finiteDimensional_of_nonempty [FiniteDimensional ℂ A]
    (hne : Nonempty (NonUnitalAlgebraNorm A)) :
    ∃ c, algebraNormClasses A = {c} := by
  rw [exists_algebraNormClasses_eq_singleton_iff]
  refine ⟨hne, fun p q => ?_⟩
  have _ : FiniteDimensional ℂ p.Copy :=
    LinearEquiv.finiteDimensional (algEquivToLinearEquiv p.toCopy)
  let eLin : p.Copy ≃ₗ[ℂ] q.Copy :=
    (algEquivToLinearEquiv p.toCopy).symm.trans (algEquivToLinearEquiv q.toCopy)
  let eCLM : p.Copy ≃L[ℂ] q.Copy := eLin.toContinuousLinearEquiv
  refine ⟨‖(eCLM.symm : q.Copy →L[ℂ] p.Copy)‖ + 1, by positivity,
    ‖(eCLM : p.Copy →L[ℂ] q.Copy)‖ + 1, by positivity, fun a => ⟨?_, ?_⟩⟩
  · have h1 := (eCLM.symm : q.Copy →L[ℂ] p.Copy).le_opNorm (q.toCopy a)
    have h2 : p a ≤ ‖(eCLM.symm : q.Copy →L[ℂ] p.Copy)‖ * q a := by
      simpa [eCLM, eLin, algEquivToLinearEquiv] using h1
    nlinarith [q.apply_nonneg a]
  · have h1 := (eCLM : p.Copy →L[ℂ] q.Copy).le_opNorm (p.toCopy a)
    have h2 : q a ≤ ‖(eCLM : p.Copy →L[ℂ] q.Copy)‖ * p a := by
      simpa [eCLM, eLin, algEquivToLinearEquiv] using h1
    nlinarith [p.apply_nonneg a]

/-- Any finite-dimensional complex algebra with zero multiplication admits a unique algebra norm up
to equivalence. -/
theorem unique_algebraNorm_of_finiteDimensional_of_mul_eq_zero [FiniteDimensional ℂ A]
    (hmul : ∀ x y : A, x * y = 0) :
    ∃ c, algebraNormClasses A = {c} := by
  apply unique_algebraNorm_of_finiteDimensional_of_nonempty
  let b := Module.Basis.ofVectorSpace ℂ A
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex ℂ A) := Fintype.ofFinite _
  exact ⟨{
    toFun := fun a => ‖b.equivFun a‖, map_zero' := by simp,
    add_le' := fun x y => by simpa [map_add] using norm_add_le (b.equivFun x) (b.equivFun y),
    neg' := fun x => by simp [map_neg],
    mul_le' := fun x y => by rw [hmul x y, map_zero, norm_zero]; positivity,
    eq_zero_of_map_eq_zero' := fun x hx =>
      b.equivFun.injective (by simpa using norm_eq_zero.mp hx),
    smul' := fun c x => by simpa [map_smul] using norm_smul c (b.equivFun x) }⟩

/-- The complex field `ℂ` has a unique algebra norm up to equivalence. -/
theorem unique_algebraNorm_complex : ∃ c, algebraNormClasses ℂ = {c} :=
  unique_algebraNorm_of_finiteDimensional_of_nonempty ⟨NonUnitalAlgebraNorm.ofNorm ℂ⟩

/-- Any finite-dimensional complex algebra `A` of dimension at most `1` admits a unique algebra
norm up to equivalence. -/
theorem unique_algebraNorm_of_dim_le_one [FiniteDimensional ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] (hdim : Module.finrank ℂ A ≤ 1) :
    ∃ c, algebraNormClasses A = {c} := by
  apply unique_algebraNorm_of_finiteDimensional_of_nonempty
  interval_cases hfr : Module.finrank ℂ A
  · have _ : Subsingleton A := (Module.finrank_eq_zero_iff_of_free ℂ A).mp hfr
    exact (exists_algebraNormClasses_eq_singleton_iff.mp (unique_algebraNorm_of_subsingleton)).1
  · let b : Module.Basis (Fin 1) ℂ A := Module.finBasisOfFinrankEq ℂ A hfr
    let μ : ℂ := b.repr (b 0 * b 0) 0
    let M : ℝ := max ‖μ‖ 1
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hM_ge : ‖μ‖ ≤ M := le_max_left _ _
    have hmul_b : ∀ x y : A, x * y = (b.repr x 0 * b.repr y 0 * μ) • b 0 := fun x y => by
      have hx : x = (b.repr x 0) • b 0 := by simpa [Finset.univ_unique] using (b.sum_repr x).symm
      have hy : y = (b.repr y 0) • b 0 := by simpa [Finset.univ_unique] using (b.sum_repr y).symm
      have hb0 : b 0 * b 0 = μ • b 0 := by
        simpa [μ, Finset.univ_unique] using (b.sum_repr (b 0 * b 0)).symm
      calc
        x * y = ((b.repr x 0) • b 0) * ((b.repr y 0) • b 0) := congrArg₂ (· * ·) hx hy
        _ = (b.repr x 0 * b.repr y 0) • (b 0 * b 0) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = (b.repr x 0 * b.repr y 0 * μ) • b 0 := by rw [hb0, smul_smul]
    exact ⟨{
      toFun := fun x => M * ‖b.repr x 0‖, map_zero' := by simp,
      add_le' := fun x y => by
        simp only [map_add, Finsupp.add_apply, ← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hM_pos.le,
      neg' := fun x => by simp,
      mul_le' := fun x y => by
        rw [hmul_b x y]
        simp only [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
          Finsupp.single_eq_same, norm_mul]
        exact (by gcongr : M * (‖b.repr x 0‖ * ‖b.repr y 0‖ * ‖μ‖) ≤
          M * (‖b.repr x 0‖ * ‖b.repr y 0‖ * M)).trans_eq (by ring),
      eq_zero_of_map_eq_zero' := fun x hx => by
        have hx0 : b.repr x 0 = 0 :=
          (mul_eq_zero.mp hx).elim (fun h => by linarith) norm_eq_zero.mp
        refine b.repr.injective (Finsupp.ext fun i => ?_)
        fin_cases i
        simpa using hx0,
      smul' := fun c x => by simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]; ring
    }⟩

end NormClassesAlgebraic

section NormClassesNormed

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]

/-- On a complex normed non-unital ring `A`, `algebraNormClasses A` is a singleton iff every
complex algebra norm on `A` is equivalent to `ofNorm A`. -/
theorem hasUniqueAlgebraNorm_iff_forall_equiv_ofNorm :
    (∃ c, algebraNormClasses A = {c}) ↔
      ∀ p : NonUnitalAlgebraNorm A, p.Equiv (NonUnitalAlgebraNorm.ofNorm A) := by
  rw [exists_algebraNormClasses_eq_singleton_iff]
  exact ⟨fun ⟨_, hall⟩ p => hall p (NonUnitalAlgebraNorm.ofNorm A),
    fun hall => ⟨⟨NonUnitalAlgebraNorm.ofNorm A⟩, fun p q => (hall p).trans (hall q).symm⟩⟩

/-- On a complex Banach algebra `A`, `completeAlgebraNormClasses A` is nonempty. -/
theorem completeAlgebraNormClasses_nonempty [CompleteSpace A] :
    (completeAlgebraNormClasses A).Nonempty :=
  ⟨(NonUnitalAlgebraNorm.ofNorm A).toClass,
    mem_completeAlgebraNormClasses_iff.mpr (NonUnitalAlgebraNorm.ofNorm_isComplete A)⟩

end NormClassesNormed

/-! ### 2. Faithfulness over an ideal and faithfulness of an algebra -/

section Faithfulness

/-- `A` is faithful over `I` if `a * b = 0` for all `b ∈ I` implies `a = 0`. -/
def IsFaithfulOver (A : Type*) [Mul A] [Zero A] {S : Type*} [SetLike S A] (I : S) : Prop :=
  ∀ a : A, (∀ b ∈ I, a * b = 0) → a = 0

/-- Definitional unfolding of `IsFaithfulOver`. -/
theorem isFaithfulOver_def (A : Type*) [Mul A] [Zero A] {S : Type*} [SetLike S A] (I : S) :
    IsFaithfulOver A I ↔ ∀ a : A, (∀ b ∈ I, a * b = 0) → a = 0 := Iff.rfl

/-- Grind characterization of `IsFaithfulOver`. -/
@[grind =]
theorem isFaithfulOver_iff {A : Type*} [Mul A] [Zero A] {S : Type*} [SetLike S A] {I : S} :
    IsFaithfulOver A I ↔ ∀ a : A, (∀ b ∈ I, a * b = 0) → a = 0 := Iff.rfl

/-- A possibly non-unital ring/algebra `A` is faithful if `a * b = 0` for all `b : A` implies
`a = 0` (i.e., `A` is faithful over itself). -/
def IsFaithfulAlgebra (A : Type*) [NonUnitalRing A] : Prop :=
  ∀ a : A, (∀ b : A, a * b = 0) → a = 0

/-- Definitional unfolding of `IsFaithfulAlgebra`. -/
theorem isFaithfulAlgebra_def (A : Type*) [NonUnitalRing A] :
    IsFaithfulAlgebra A ↔ ∀ a : A, (∀ b : A, a * b = 0) → a = 0 := Iff.rfl

/-- Grind characterization of `IsFaithfulAlgebra`. -/
@[grind =]
theorem isFaithfulAlgebra_iff {A : Type*} [NonUnitalRing A] :
    IsFaithfulAlgebra A ↔ ∀ a : A, (∀ b : A, a * b = 0) → a = 0 := Iff.rfl

/-- A complex algebra `A` is faithful over `(⊤ : Submodule ℂ A)` iff `A` is faithful. -/
@[simp, grind =]
theorem isFaithfulOver_top_iff {A : Type*} [NonUnitalRing A] [Module ℂ A] :
    IsFaithfulOver A (⊤ : Submodule ℂ A) ↔ IsFaithfulAlgebra A := by
  simp [IsFaithfulOver, IsFaithfulAlgebra]

/-- Faithfulness of a complex algebra is invariant under `e : A ≃ₙₐ[ℂ] B`. -/
theorem isFaithfulAlgebra_congr {A B : Type*} [NonUnitalRing A] [Module ℂ A]
    [NonUnitalRing B] [Module ℂ B] (e : A ≃ₙₐ[ℂ] B) :
    IsFaithfulAlgebra A ↔ IsFaithfulAlgebra B := by
  simp only [isFaithfulAlgebra_iff]
  constructor
  · intro hA b hb
    have ha : e.symm b = 0 := hA (e.symm b) fun a => e.injective (by
      calc
        e (e.symm b * a) = e (e.symm b) * e a := map_mul e _ _
        _ = b * e a := by rw [e.apply_symm_apply]
        _ = 0 := hb (e a)
        _ = e 0 := (map_zero e).symm)
    simpa using congrArg e ha
  · intro hB a ha
    have hb : e a = 0 := hB (e a) fun b => by
      calc
        e a * b = e a * e (e.symm b) := by rw [e.apply_symm_apply]
        _ = e (a * e.symm b) := (map_mul e _ _).symm
        _ = e 0 := by rw [ha (e.symm b)]
        _ = 0 := map_zero e
    exact e.injective (by simpa using hb)

/-- Alias for faithfulness invariance under `e : A ≃ₙₐ[ℂ] B`. -/
theorem NonUnitalAlgEquiv.isFaithfulAlgebra_iff {A B : Type*} [NonUnitalRing A] [Module ℂ A]
    [NonUnitalRing B] [Module ℂ B] (e : A ≃ₙₐ[ℂ] B) :
    IsFaithfulAlgebra A ↔ IsFaithfulAlgebra B := isFaithfulAlgebra_congr e

end Faithfulness

/-! ### 3. Two-sided algebra ideals `IsAlgebraIdeal` and quotient Banach algebras -/

section AlgebraIdealsAlgebraic

/-- A $\mathbb{C}$-submodule `I : Submodule ℂ A` of a (possibly non-unital) complex algebra `A` is
a two-sided algebra ideal if it absorbs multiplication on both the left and the right. -/
class IsAlgebraIdeal {A : Type*} [NonUnitalRing A] [Module ℂ A] (I : Submodule ℂ A) : Prop where
  /-- Left multiplication absorption: `x ∈ I → a * x ∈ I`. -/
  mul_mem_left : ∀ (a : A) {x : A}, x ∈ I → a * x ∈ I
  /-- Right multiplication absorption: `x ∈ I → x * a ∈ I`. -/
  mul_mem_right : ∀ (a : A) {x : A}, x ∈ I → x * a ∈ I

variable {A B : Type*} [NonUnitalRing A] [Module ℂ A] [NonUnitalRing B] [Module ℂ B]

/-- Underlying `ℂ`-linear map of `f : A →ₙₐ[ℂ] B`. -/
def algHomToLinearMap (f : A →ₙₐ[ℂ] B) : A →ₗ[ℂ] B where
  toFun := f
  map_add' := map_add f
  map_smul' := map_smul f

/-- Definitional unfolding of `algHomToLinearMap`. -/
theorem algHomToLinearMap_def (f : A →ₙₐ[ℂ] B) (a : A) : algHomToLinearMap f a = f a := rfl

/-- Pointwise evaluation of `algHomToLinearMap`. -/
@[simp, grind =]
theorem algHomToLinearMap_apply (f : A →ₙₐ[ℂ] B) (a : A) : algHomToLinearMap f a = f a := rfl

/-- The zero submodule `⊥` is a two-sided algebra ideal. -/
instance instIsAlgebraIdealBot : IsAlgebraIdeal (⊥ : Submodule ℂ A) where
  mul_mem_left a _ hx := by rw [Submodule.mem_bot] at hx ⊢; rw [hx, mul_zero]
  mul_mem_right a _ hx := by rw [Submodule.mem_bot] at hx ⊢; rw [hx, zero_mul]

/-- The whole algebra `⊤` is a two-sided algebra ideal. -/
instance instIsAlgebraIdealTop : IsAlgebraIdeal (⊤ : Submodule ℂ A) where
  mul_mem_left _ _ _ := Submodule.mem_top
  mul_mem_right _ _ _ := Submodule.mem_top

/-- The kernel of `f : A →ₙₐ[ℂ] B` as a $\mathbb{C}$-submodule of `A`. -/
def kerSubmodule (f : A →ₙₐ[ℂ] B) : Submodule ℂ A := LinearMap.ker (algHomToLinearMap f)

/-- Definitional unfolding of `kerSubmodule`. -/
theorem kerSubmodule_def (f : A →ₙₐ[ℂ] B) :
    kerSubmodule f = LinearMap.ker (algHomToLinearMap f) := rfl

/-- Membership in `kerSubmodule f` is `f a = 0`. -/
@[simp, grind =]
theorem mem_kerSubmodule_iff {f : A →ₙₐ[ℂ] B} {a : A} : a ∈ kerSubmodule f ↔ f a = 0 := Iff.rfl

/-- The kernel `kerSubmodule f` of `f : A →ₙₐ[ℂ] B` is a two-sided algebra ideal. -/
instance instIsAlgebraIdealKerSubmodule (f : A →ₙₐ[ℂ] B) : IsAlgebraIdeal (kerSubmodule f) where
  mul_mem_left a {_} hx := by rw [mem_kerSubmodule_iff] at hx ⊢; rw [map_mul, hx, mul_zero]
  mul_mem_right a {_} hx := by rw [mem_kerSubmodule_iff] at hx ⊢; rw [map_mul, hx, zero_mul]

/-- Direct `IsAlgebraIdeal` instance for `LinearMap.ker (algHomToLinearMap f)`. -/
instance instIsAlgebraIdealLinearMapKer (f : A →ₙₐ[ℂ] B) :
    IsAlgebraIdeal (LinearMap.ker (algHomToLinearMap f)) := instIsAlgebraIdealKerSubmodule f

/-- A two-sided algebra ideal `I` packaged as a `NonUnitalSubalgebra ℂ A`. -/
def Submodule.toNonUnitalSubalgebra (I : Submodule ℂ A) [IsAlgebraIdeal I] :
    NonUnitalSubalgebra ℂ A :=
  { I with mul_mem' := fun {_ y} hx _ => IsAlgebraIdeal.mul_mem_right y hx }

/-- Membership in `Submodule.toNonUnitalSubalgebra I` coincides with membership in `I`. -/
@[simp, grind =]
theorem Submodule.mem_toNonUnitalSubalgebra {I : Submodule ℂ A} [IsAlgebraIdeal I] {x : A} :
    x ∈ Submodule.toNonUnitalSubalgebra I ↔ x ∈ I := Iff.rfl

/-- Multiplication on the subtype `I` of a two-sided algebra ideal. -/
instance instAlgebraIdealMul (I : Submodule ℂ A) [IsAlgebraIdeal I] : Mul I where
  mul x y := ⟨x.1 * y.1, IsAlgebraIdeal.mul_mem_right y.1 x.2⟩

/-- Coercion of a product in `I` equals the product in `A`. -/
@[simp, norm_cast, grind =]
theorem AlgebraIdeal.coe_mul {I : Submodule ℂ A} [IsAlgebraIdeal I] (x y : I) :
    ((x * y : I) : A) = (x : A) * (y : A) := rfl

/-- Non-unital ring structure on the subtype `I` of a two-sided algebra ideal, extending `I`'s
existing `AddCommGroup` structure without diamonds. -/
instance instAlgebraIdealNonUnitalRing (I : Submodule ℂ A) [IsAlgebraIdeal I] :
    NonUnitalRing I :=
  { I.addCommGroup, instAlgebraIdealMul I with
    left_distrib := fun a b c => Subtype.ext (left_distrib a.1 b.1 c.1)
    right_distrib := fun a b c => Subtype.ext (right_distrib a.1 b.1 c.1)
    zero_mul := fun a => Subtype.ext (zero_mul a.1)
    mul_zero := fun a => Subtype.ext (mul_zero a.1)
    mul_assoc := fun a b c => Subtype.ext (mul_assoc a.1 b.1 c.1) }

/-- Scalar tower compatibility on a two-sided algebra ideal `I`. -/
instance instAlgebraIdealIsScalarTower [IsScalarTower ℂ A A] (I : Submodule ℂ A)
    [IsAlgebraIdeal I] : IsScalarTower ℂ I I where
  smul_assoc c x y := Subtype.ext (smul_assoc c x.1 y.1)

/-- Scalar commutativity compatibility on a two-sided algebra ideal `I`. -/
instance instAlgebraIdealSMulCommClass [SMulCommClass ℂ A A] (I : Submodule ℂ A)
    [IsAlgebraIdeal I] : SMulCommClass ℂ I I where
  smul_comm c x y := Subtype.ext (smul_comm c x.1 y.1)

/-- The canonical inclusion `I →ₙₐ[ℂ] A` of a two-sided algebra ideal. -/
def Submodule.algebraSubtype (I : Submodule ℂ A) [IsAlgebraIdeal I] : I →ₙₐ[ℂ] A where
  toFun x := x.1; map_smul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; map_mul' _ _ := rfl

/-- Definitional characterization of `Submodule.algebraSubtype`. -/
theorem Submodule.algebraSubtype_def (I : Submodule ℂ A) [IsAlgebraIdeal I] (x : I) :
    Submodule.algebraSubtype I x = (x : A) := rfl

/-- Pointwise evaluation of `Submodule.algebraSubtype`. -/
@[simp, grind =]
theorem Submodule.algebraSubtype_apply (I : Submodule ℂ A) [IsAlgebraIdeal I] (x : I) :
    Submodule.algebraSubtype I x = (x : A) := rfl

/-- `Submodule.algebraSubtype I` is injective. -/
theorem Submodule.algebraSubtype_injective (I : Submodule ℂ A) [IsAlgebraIdeal I] :
    Function.Injective (Submodule.algebraSubtype I) := Subtype.coe_injective

/-- Preimage of a two-sided algebra ideal along `f : B →ₙₐ[ℂ] A` is a two-sided algebra ideal. -/
instance instIsAlgebraIdealComapAlgHom (I₁ : Submodule ℂ A) [IsAlgebraIdeal I₁]
    (f : B →ₙₐ[ℂ] A) : IsAlgebraIdeal (I₁.comap (algHomToLinearMap f)) where
  mul_mem_left b {x} hx := by
    rw [Submodule.mem_comap] at hx ⊢
    change f (b * x) ∈ I₁; rw [map_mul]; exact IsAlgebraIdeal.mul_mem_left (f b) hx
  mul_mem_right b {x} hx := by
    rw [Submodule.mem_comap] at hx ⊢
    change f (x * b) ∈ I₁; rw [map_mul]; exact IsAlgebraIdeal.mul_mem_right (f b) hx

/-- Preimage of a two-sided algebra ideal `I₁` in a non-unital subalgebra `S`. -/
instance instIsAlgebraIdealComapNonUnitalSubalgebra (I₁ : Submodule ℂ A) [IsAlgebraIdeal I₁]
    (S : NonUnitalSubalgebra ℂ A) :
    IsAlgebraIdeal (I₁.comap (algHomToLinearMap (NonUnitalSubalgebraClass.subtype S))) :=
  inferInstance

/-- Preimage of a two-sided algebra ideal `I₁` in another two-sided algebra ideal `I₂`. -/
instance instIsAlgebraIdealComapSubtype (I₁ I₂ : Submodule ℂ A) [IsAlgebraIdeal I₁]
    [IsAlgebraIdeal I₂] : IsAlgebraIdeal (I₁.comap I₂.subtype) where
  mul_mem_left b {_} hx := IsAlgebraIdeal.mul_mem_left b.1 hx
  mul_mem_right b {_} hx := IsAlgebraIdeal.mul_mem_right b.1 hx

/-- Ring congruence on `A` extending `QuotientAddGroup.con I.toAddSubgroup`, so its quotient is
definitionally `A ⧸ I` with the same `AddCommGroup`. -/
def algebraIdealRingCon (I : Submodule ℂ A) [IsAlgebraIdeal I] : RingCon A where
  __ := QuotientAddGroup.con I.toAddSubgroup
  mul' {a₁ b₁ a₂ b₂} h₁ h₂ := by
    change I.quotientRel (a₁ * a₂) (b₁ * b₂)
    change I.quotientRel a₁ b₁ at h₁
    change I.quotientRel a₂ b₂ at h₂
    rw [Submodule.quotientRel_def] at h₁ h₂ ⊢
    have hm1 : (a₁ - b₁) * a₂ ∈ I := IsAlgebraIdeal.mul_mem_right a₂ h₁
    have hm2 : b₁ * (a₂ - b₂) ∈ I := IsAlgebraIdeal.mul_mem_left b₁ h₂
    convert I.add_mem hm1 hm2 using 1
    noncomm_ring

/-- Non-unital ring structure on `A ⧸ I` when `I` is a two-sided algebra ideal, transferred from
`(algebraIdealRingCon I).Quotient` so that `toAddCommGroup` matches
`Submodule.Quotient.addCommGroup I` definitionally without diamonds. -/
instance instQuotientNonUnitalRing (I : Submodule ℂ A) [IsAlgebraIdeal I] :
    NonUnitalRing (A ⧸ I) :=
  inferInstanceAs <| NonUnitalRing (algebraIdealRingCon I).Quotient

-- Sanity check: zero diamonds on `AddCommGroup (A ⧸ I)`.
example (I : Submodule ℂ A) [IsAlgebraIdeal I] :
    (instQuotientNonUnitalRing I).toAddCommGroup = Submodule.Quotient.addCommGroup I := by
  with_reducible_and_instances rfl

/-- `Submodule.Quotient.mk` preserves multiplication when `I` is an algebra ideal. -/
@[simp, grind =]
theorem quotient_mk_mul (I : Submodule ℂ A) [IsAlgebraIdeal I] (a b : A) :
    (Submodule.Quotient.mk (a * b) : A ⧸ I) =
      (Submodule.Quotient.mk a : A ⧸ I) * (Submodule.Quotient.mk b : A ⧸ I) := rfl

/-- `I.mkQ` preserves multiplication when `I` is an algebra ideal. -/
@[simp, grind =]
theorem mkQ_mul (I : Submodule ℂ A) [IsAlgebraIdeal I] (a b : A) :
    I.mkQ (a * b) = I.mkQ a * I.mkQ b := rfl

/-- Scalar tower compatibility on `A ⧸ I`. -/
instance instQuotientIsScalarTower [IsScalarTower ℂ A A] (I : Submodule ℂ A)
    [IsAlgebraIdeal I] : IsScalarTower ℂ (A ⧸ I) (A ⧸ I) where
  smul_assoc c x y := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I y
    exact congrArg Submodule.Quotient.mk (smul_assoc c a b)

/-- Scalar commutativity compatibility on `A ⧸ I`. -/
instance instQuotientSMulCommClass [SMulCommClass ℂ A A] (I : Submodule ℂ A)
    [IsAlgebraIdeal I] : SMulCommClass ℂ (A ⧸ I) (A ⧸ I) where
  smul_comm c x y := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I y
    exact congrArg Submodule.Quotient.mk (smul_comm c a b)

/-- The canonical quotient projection `A →ₙₐ[ℂ] A ⧸ I` as a non-unital $\mathbb{C}$-algebra
homomorphism. -/
def quotientMkAlg (I : Submodule ℂ A) [IsAlgebraIdeal I] : A →ₙₐ[ℂ] A ⧸ I where
  toFun := Submodule.Quotient.mk; map_smul' _ _ := rfl; map_zero' := rfl
  map_add' _ _ := rfl; map_mul' _ _ := rfl

/-- Definitional characterization of `quotientMkAlg`. -/
theorem quotientMkAlg_def (I : Submodule ℂ A) [IsAlgebraIdeal I] (a : A) :
    quotientMkAlg I a = (Submodule.Quotient.mk a : A ⧸ I) := rfl

/-- Pointwise evaluation of `quotientMkAlg`. -/
@[simp, grind =]
theorem quotientMkAlg_apply (I : Submodule ℂ A) [IsAlgebraIdeal I] (a : A) :
    quotientMkAlg I a = (Submodule.Quotient.mk a : A ⧸ I) := rfl

/-- `quotientMkAlg I` is surjective. -/
theorem quotientMkAlg_surjective (I : Submodule ℂ A) [IsAlgebraIdeal I] :
    Function.Surjective (quotientMkAlg I) := Submodule.Quotient.mk_surjective I

/-- Pushing forward `I₂` along `I₁.mkQ` gives a two-sided algebra ideal of `A ⧸ I₁`. -/
instance instIsAlgebraIdealMapMkQ (I₁ I₂ : Submodule ℂ A) [IsAlgebraIdeal I₁]
    [IsAlgebraIdeal I₂] : IsAlgebraIdeal (I₂.map I₁.mkQ) where
  mul_mem_left q {_} hx := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I₁ q
    rcases Submodule.mem_map.mp hx with ⟨b, hb, rfl⟩
    exact Submodule.mem_map.mpr ⟨a * b, IsAlgebraIdeal.mul_mem_left a hb, rfl⟩
  mul_mem_right q {_} hx := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I₁ q
    rcases Submodule.mem_map.mp hx with ⟨b, hb, rfl⟩
    exact Submodule.mem_map.mpr ⟨b * a, IsAlgebraIdeal.mul_mem_right a hb, rfl⟩

/-- First isomorphism theorem for surjective non-unital $\mathbb{C}$-algebra homomorphisms. -/
def quotientKerAlgEquivOfSurjective (f : A →ₙₐ[ℂ] B) (hf : Function.Surjective f) :
    (A ⧸ kerSubmodule f) ≃ₙₐ[ℂ] B :=
  let e : (A ⧸ kerSubmodule f) ≃ₗ[ℂ] B := (algHomToLinearMap f).quotKerEquivOfSurjective hf
  { e.toAddEquiv with
    map_mul' := fun x y => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (kerSubmodule f) x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (kerSubmodule f) y
      exact map_mul f a b
    map_smul' := e.map_smul' }

/-- Pointwise evaluation of `quotientKerAlgEquivOfSurjective` on a quotient class. -/
@[simp, grind =]
theorem quotientKerAlgEquivOfSurjective_apply_mk (f : A →ₙₐ[ℂ] B) (hf : Function.Surjective f)
    (a : A) : quotientKerAlgEquivOfSurjective f hf (Submodule.Quotient.mk a) = f a := rfl

/-- Evaluation of `(quotientKerAlgEquivOfSurjective f hf).symm` on `f a`. -/
@[simp, grind =]
theorem quotientKerAlgEquivOfSurjective_symm_apply (f : A →ₙₐ[ℂ] B) (hf : Function.Surjective f)
    (a : A) :
    (quotientKerAlgEquivOfSurjective f hf).symm (f a) = Submodule.Quotient.mk a :=
  (quotientKerAlgEquivOfSurjective f hf).injective (by simp)

variable (A) in
/-- Quotient by `⊥` is canonically isomorphic as a non-unital $\mathbb{C}$-algebra to `A`. -/
def quotientBotAlgEquiv : (A ⧸ (⊥ : Submodule ℂ A)) ≃ₙₐ[ℂ] A where
  toFun := (⊥ : Submodule ℂ A).liftQ LinearMap.id (by simp)
  invFun := Submodule.Quotient.mk
  left_inv x := by obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl
  right_inv _ := rfl
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
  map_add' := map_add _
  map_smul' := map_smul _

/-- Pointwise evaluation of `quotientBotAlgEquiv` on a quotient class. -/
@[simp, grind =]
theorem quotientBotAlgEquiv_apply_mk (a : A) :
    quotientBotAlgEquiv A (Submodule.Quotient.mk a) = a := rfl

/-- Evaluation of `(quotientBotAlgEquiv A).symm`. -/
@[simp, grind =]
theorem quotientBotAlgEquiv_symm_apply (a : A) :
    (quotientBotAlgEquiv A).symm a = Submodule.Quotient.mk a := rfl

/-- Third isomorphism theorem for two-sided algebra ideals `I₁ ≤ I₂` of `A`. -/
def quotientQuotientAlgEquivQuotient {I₁ I₂ : Submodule ℂ A} [IsAlgebraIdeal I₁]
    [IsAlgebraIdeal I₂] (h : I₁ ≤ I₂) : ((A ⧸ I₁) ⧸ I₂.map I₁.mkQ) ≃ₙₐ[ℂ] A ⧸ I₂ :=
  let e := Submodule.quotientQuotientEquivQuotient I₁ I₂ h
  { e.toAddEquiv with
    map_mul' := fun x y => by
      obtain ⟨qx, rfl⟩ := Submodule.Quotient.mk_surjective (I₂.map I₁.mkQ) x
      obtain ⟨qy, rfl⟩ := Submodule.Quotient.mk_surjective (I₂.map I₁.mkQ) y
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I₁ qx
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I₁ qy; rfl
    map_smul' := e.map_smul' }

/-- Pointwise evaluation of `quotientQuotientAlgEquivQuotient`. -/
@[simp, grind =]
theorem quotientQuotientAlgEquivQuotient_apply_mk {I₁ I₂ : Submodule ℂ A} [IsAlgebraIdeal I₁]
    [IsAlgebraIdeal I₂] (h : I₁ ≤ I₂) (a : A) :
    quotientQuotientAlgEquivQuotient h
      (Submodule.Quotient.mk (Submodule.Quotient.mk a : A ⧸ I₁)) =
      (Submodule.Quotient.mk a : A ⧸ I₂) := rfl

/-- Non-unital $\mathbb{C}$-algebra isomorphism `(I₂ ⧸ I₁.comap I₂.subtype) ≃ₙₐ[ℂ] I₂.map I₁.mkQ`
for two-sided algebra ideals `I₁, I₂` of `A`. -/
def idealQuotientComapAlgEquivMapMkQ (I₁ I₂ : Submodule ℂ A) [IsAlgebraIdeal I₁]
    [IsAlgebraIdeal I₂] : (I₂ ⧸ I₁.comap I₂.subtype) ≃ₙₐ[ℂ] I₂.map I₁.mkQ := by
  let f : I₂ →ₙₐ[ℂ] I₂.map I₁.mkQ :=
    { toFun := fun x => ⟨I₁.mkQ x.1, Submodule.mem_map_of_mem x.2⟩
      map_smul' := fun c x => Subtype.ext (map_smul I₁.mkQ c x.1)
      map_zero' := Subtype.ext (map_zero I₁.mkQ)
      map_add' := fun x y => Subtype.ext (map_add I₁.mkQ x.1 y.1)
      map_mul' := fun x y => Subtype.ext (mkQ_mul I₁ x.1 y.1) }
  have hf_surj : Function.Surjective f := fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨x, hx⟩, rfl⟩
  have hker : I₁.comap I₂.subtype = kerSubmodule f := by
    ext x; simp [f, Subtype.ext_iff, Submodule.Quotient.mk_eq_zero]
  let eKer : (I₂ ⧸ I₁.comap I₂.subtype) ≃ₙₐ[ℂ] (I₂ ⧸ kerSubmodule f) :=
    { (Submodule.quotEquivOfEq _ _ hker).toAddEquiv with
      map_mul' := fun x y => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
      map_smul' := (Submodule.quotEquivOfEq _ _ hker).map_smul' }
  exact eKer.trans (quotientKerAlgEquivOfSurjective f hf_surj)

end AlgebraIdealsAlgebraic

section AlgebraIdealsNormed

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]

/-- Non-unital normed ring structure on a two-sided algebra ideal `I : Submodule ℂ A`, reusing
`Submodule.normedAddCommGroup I` without diamonds. -/
instance instAlgebraIdealNonUnitalNormedRing (I : Submodule ℂ A) [IsAlgebraIdeal I] :
    NonUnitalNormedRing I :=
  { Submodule.normedAddCommGroup I, instAlgebraIdealNonUnitalRing I with
    norm_mul_le := fun x y => norm_mul_le x.1 y.1 }

-- Sanity check: zero diamonds on `NormedAddCommGroup I`.
example (I : Submodule ℂ A) [IsAlgebraIdeal I] :
    (Submodule.normedAddCommGroup I : NormedAddCommGroup I) =
      NonUnitalNormedRing.toNormedAddCommGroup := rfl

/-- Non-unital seminormed ring structure on `A ⧸ I` when `I` is a two-sided algebra ideal, reusing
Mathlib's `Submodule.Quotient.seminormedAddCommGroup I` without diamonds. -/
instance instQuotientNonUnitalSeminormedRing (I : Submodule ℂ A) [IsAlgebraIdeal I] :
    NonUnitalSeminormedRing (A ⧸ I) :=
  { Submodule.Quotient.seminormedAddCommGroup I, instQuotientNonUnitalRing I with
    norm_mul_le := fun x y => le_of_forall_pos_le_add fun ε hε => by
      have hcont := ((nhds_basis_ball.prod_nhds nhds_basis_ball).tendsto_iff nhds_basis_ball).mp
        (continuous_mul.tendsto (‖x‖, ‖y‖)) ε hε
      simp only [Set.mem_prod, mem_ball, and_imp, Prod.forall, Prod.exists] at hcont
      rcases hcont with ⟨ε₁, ε₂, ⟨h₁, h₂⟩, h⟩
      obtain ⟨a, rfl, ha⟩ := Submodule.Quotient.norm_mk_lt x h₁
      obtain ⟨b, rfl, hb⟩ := Submodule.Quotient.norm_mk_lt y h₂
      simp only [dist, abs_sub_lt_iff] at h
      specialize h ‖a‖ ‖b‖ ⟨by linarith, by linarith [Submodule.Quotient.norm_mk_le I a]⟩
        ⟨by linarith, by linarith [Submodule.Quotient.norm_mk_le I b]⟩
      exact ((Submodule.Quotient.norm_mk_le I (a * b)).trans (norm_mul_le a b)).trans
        (sub_lt_iff_lt_add'.mp h.1).le }

/-- Non-unital normed ring structure on `A ⧸ I` when `I` is a closed two-sided algebra ideal,
reusing Mathlib's `Submodule.Quotient.normedAddCommGroup I` without diamonds. -/
instance instQuotientNonUnitalNormedRing (I : Submodule ℂ A) [IsAlgebraIdeal I]
    [IsClosed (I : Set A)] : NonUnitalNormedRing (A ⧸ I) :=
  { instQuotientNonUnitalSeminormedRing I, Submodule.Quotient.normedAddCommGroup I with }

-- Sanity checks: zero diamonds on `SeminormedAddCommGroup` and `NormedAddCommGroup` of `A ⧸ I`.
example (I : Submodule ℂ A) [IsAlgebraIdeal I] :
    (Submodule.Quotient.seminormedAddCommGroup I : SeminormedAddCommGroup (A ⧸ I)) =
      NonUnitalSeminormedRing.toSeminormedAddCommGroup := by
  with_reducible_and_instances rfl

example (I : Submodule ℂ A) [IsAlgebraIdeal I] [IsClosed (I : Set A)] :
    (Submodule.Quotient.normedAddCommGroup I : NormedAddCommGroup (A ⧸ I)) =
      NonUnitalNormedRing.toNormedAddCommGroup := by
  with_reducible_and_instances rfl

end AlgebraIdealsNormed

/-! ### 4. Ideal extensions and towers for uniqueness of algebra norm -/

section TowerUniqueness

/-- Transport of a two-sided algebra ideal `J` of `B` into `v.Copy`. -/
private def copyIdeal {B : Type*} [NonUnitalRing B] [Module ℂ B] (J : Submodule ℂ B)
    (v : NonUnitalAlgebraNorm B) : Submodule ℂ v.Copy :=
  J.map (algHomToLinearMap v.toCopy.toNonUnitalAlgHom)

private theorem mem_copyIdeal_iff {B : Type*} [NonUnitalRing B] [Module ℂ B] (J : Submodule ℂ B)
    (v : NonUnitalAlgebraNorm B) (y : v.Copy) :
    y ∈ copyIdeal J v ↔ v.toCopy.symm y ∈ J := by
  simp only [copyIdeal, Submodule.mem_map, algHomToLinearMap_apply,
    NonUnitalAlgEquiv.toNonUnitalAlgHom_apply]
  exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy, v.toCopy.symm_apply_apply]; exact hx,
    fun hy => ⟨v.toCopy.symm y, hy, v.toCopy.apply_symm_apply y⟩⟩

private instance instIsAlgebraIdealCopyIdeal {B : Type*} [NonUnitalRing B] [Module ℂ B]
    (J : Submodule ℂ B) [IsAlgebraIdeal J] (v : NonUnitalAlgebraNorm B) :
    IsAlgebraIdeal (copyIdeal J v) where
  mul_mem_left a {_} hx := by
    rw [mem_copyIdeal_iff] at hx ⊢; rw [map_mul]; exact IsAlgebraIdeal.mul_mem_left _ hx
  mul_mem_right a {_} hx := by
    rw [mem_copyIdeal_iff] at hx ⊢; rw [map_mul]; exact IsAlgebraIdeal.mul_mem_right _ hx

/-- Non-unital $\mathbb{C}$-algebra isomorphism `(v.Copy ⧸ copyIdeal J v) ≃ₙₐ[ℂ] (B ⧸ J)`. -/
private def copyQuotientAlgEquiv {B : Type*} [NonUnitalRing B] [Module ℂ B] (J : Submodule ℂ B)
    [IsAlgebraIdeal J] (v : NonUnitalAlgebraNorm B) :
    (v.Copy ⧸ copyIdeal J v) ≃ₙₐ[ℂ] (B ⧸ J) := by
  let f : v.Copy →ₙₐ[ℂ] B ⧸ J := (quotientMkAlg J).comp v.toCopy.symm.toNonUnitalAlgHom
  have hf_surj : Function.Surjective f :=
    (quotientMkAlg_surjective J).comp v.toCopy.symm.surjective
  have hker : copyIdeal J v = kerSubmodule f := by
    ext y
    simp [mem_copyIdeal_iff, mem_kerSubmodule_iff, f, Submodule.Quotient.mk_eq_zero]
  let eKer : (v.Copy ⧸ copyIdeal J v) ≃ₙₐ[ℂ] (v.Copy ⧸ kerSubmodule f) :=
    { (Submodule.quotEquivOfEq _ _ hker).toAddEquiv with
      map_mul' := fun x y => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
      map_smul' := (Submodule.quotEquivOfEq _ _ hker).map_smul' }
  exact eKer.trans (quotientKerAlgEquivOfSurjective f hf_surj)

/-- Given a complex algebra norm `v` on `B` whose restriction to a two-sided algebra ideal `J` is
complete, `(copyIdeal J v : Set v.Copy)` is closed in `v.Copy`, inducing a complex algebra norm on
`B ⧸ J`. -/
private def quotientAlgebraNormOfCompleteIdeal {B : Type*} [NonUnitalRing B] [Module ℂ B]
    (J : Submodule ℂ B) [IsAlgebraIdeal J] (v : NonUnitalAlgebraNorm B)
    (hJcomp : (v.comapOfInjective (Submodule.algebraSubtype J)
      (Submodule.algebraSubtype_injective J)).IsComplete) :
    NonUnitalAlgebraNorm (B ⧸ J) := by
  let vJ := v.comapOfInjective (Submodule.algebraSubtype J) (Submodule.algebraSubtype_injective J)
  let iso : vJ.Copy ≃ᵢ copyIdeal J v :=
    { toFun := fun x => ⟨v.toCopy (vJ.toCopy.symm x).1,
        (mem_copyIdeal_iff J v _).mpr (by simp)⟩
      invFun := fun y => vJ.toCopy ⟨v.toCopy.symm y.1, (mem_copyIdeal_iff J v y.1).mp y.2⟩
      left_inv := fun x => by simp
      right_inv := fun y => by ext; simp
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        rw [Subtype.dist_eq, v.dist_toCopy, vJ.dist_copy]; rfl }
  have hcomp_sub : CompleteSpace (copyIdeal J v) :=
    (IsometryEquiv.completeSpace_iff iso).mp (vJ.isComplete_iff.mp hJcomp)
  have _ : IsClosed ((copyIdeal J v : Submodule ℂ v.Copy) : Set v.Copy) :=
    (completeSpace_coe_iff_isComplete.mp hcomp_sub).isClosed
  exact NonUnitalAlgebraNorm.congr (copyQuotientAlgEquiv J v)
    (NonUnitalAlgebraNorm.ofNorm (v.Copy ⧸ copyIdeal J v))

/-- Characterization of `quotientAlgebraNormOfCompleteIdeal`: bounded above by `v x`, and realized
as an infimum over coset representatives `x + j` (`j ∈ J`). -/
private theorem quotientAlgebraNormOfCompleteIdeal_spec {B : Type*} [NonUnitalRing B] [Module ℂ B]
    (J : Submodule ℂ B) [IsAlgebraIdeal J] (v : NonUnitalAlgebraNorm B)
    (hJcomp : (v.comapOfInjective (Submodule.algebraSubtype J)
      (Submodule.algebraSubtype_injective J)).IsComplete) (x : B) :
    quotientAlgebraNormOfCompleteIdeal J v hJcomp (quotientMkAlg J x) ≤ v x ∧
      ∀ ε > 0, ∃ j ∈ J,
        v (x + j) < quotientAlgebraNormOfCompleteIdeal J v hJcomp (quotientMkAlg J x) + ε := by
  let vJ := v.comapOfInjective (Submodule.algebraSubtype J) (Submodule.algebraSubtype_injective J)
  let iso : vJ.Copy ≃ᵢ copyIdeal J v :=
    { toFun := fun x => ⟨v.toCopy (vJ.toCopy.symm x).1,
        (mem_copyIdeal_iff J v _).mpr (by simp)⟩
      invFun := fun y => vJ.toCopy ⟨v.toCopy.symm y.1, (mem_copyIdeal_iff J v y.1).mp y.2⟩
      left_inv := fun x => by simp
      right_inv := fun y => by ext; simp
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        rw [Subtype.dist_eq, v.dist_toCopy, vJ.dist_copy]; rfl }
  have hcomp_sub : CompleteSpace (copyIdeal J v) :=
    (IsometryEquiv.completeSpace_iff iso).mp (vJ.isComplete_iff.mp hJcomp)
  have _ : IsClosed ((copyIdeal J v : Submodule ℂ v.Copy) : Set v.Copy) :=
    (completeSpace_coe_iff_isComplete.mp hcomp_sub).isClosed
  have hsymm : (copyQuotientAlgEquiv J v).symm (quotientMkAlg J x) =
      (Submodule.Quotient.mk (v.toCopy x) : v.Copy ⧸ copyIdeal J v) := by
    apply (copyQuotientAlgEquiv J v).injective
    change copyQuotientAlgEquiv J v ((copyQuotientAlgEquiv J v).symm (quotientMkAlg J x)) =
      copyQuotientAlgEquiv J v (Submodule.Quotient.mk (v.toCopy x))
    rw [NonUnitalAlgEquiv.apply_symm_apply]
    rfl
  have hval : quotientAlgebraNormOfCompleteIdeal J v hJcomp (quotientMkAlg J x) =
      ‖(Submodule.Quotient.mk (v.toCopy x) : v.Copy ⧸ copyIdeal J v)‖ := by
    change ‖(copyQuotientAlgEquiv J v).symm (quotientMkAlg J x)‖ = _
    rw [hsymm]
  rw [hval]
  refine ⟨(Submodule.Quotient.norm_mk_le (copyIdeal J v) (v.toCopy x)).trans_eq
    (v.norm_toCopy x), fun ε hε => ?_⟩
  obtain ⟨y, hy, hlt⟩ := Submodule.Quotient.norm_mk_lt
    (Submodule.Quotient.mk (v.toCopy x) : v.Copy ⧸ copyIdeal J v) hε
  have hyJ : v.toCopy.symm y - x ∈ J := by
    have hmem : y - v.toCopy x ∈ copyIdeal J v :=
      (Submodule.Quotient.mk_eq_zero (copyIdeal J v)).mp (by
        rw [Submodule.Quotient.mk_sub, hy, sub_self])
    have hm := (mem_copyIdeal_iff J v (y - v.toCopy x)).mp hmem
    rwa [map_sub, v.toCopy.symm_apply_apply] at hm
  refine ⟨v.toCopy.symm y - x, hyJ, ?_⟩
  rwa [add_sub_cancel, v.apply_toCopy_symm]

/-- Short-exact-sequence uniqueness of algebra norm: if `J` is a closed two-sided algebra ideal of
a complex Banach algebra `B` such that both `B ⧸ J` and `J` have unique algebra norms, then `B` has
a unique algebra norm. -/
theorem unique_algebraNorm_of_ideal_and_quotient {B : Type*} [NonUnitalNormedRing B]
    [NormedSpace ℂ B] [CompleteSpace B]
    (J : Submodule ℂ B) [IsAlgebraIdeal J] [IsClosed (J : Set B)]
    (hQuot : ∃ c₁, algebraNormClasses (B ⧸ J) = {c₁})
    (hIdeal : ∃ c₂, algebraNormClasses J = {c₂}) :
    ∃ c, algebraNormClasses B = {c} := by
  rw [hasUniqueAlgebraNorm_iff_forall_equiv_ofNorm]; intro q
  let r : NonUnitalAlgebraNorm B := NonUnitalAlgebraNorm.ofNorm B + q
  let qJ := q.comapOfInjective (Submodule.algebraSubtype J) (Submodule.algebraSubtype_injective J)
  let rJ := r.comapOfInjective (Submodule.algebraSubtype J) (Submodule.algebraSubtype_injective J)
  have hIdealAll := (hasUniqueAlgebraNorm_iff_forall_equiv_ofNorm (A := J)).mp hIdeal
  have hqJ_equiv : qJ.Equiv (NonUnitalAlgebraNorm.ofNorm J) := hIdealAll qJ
  have hrJ_equiv : rJ.Equiv (NonUnitalAlgebraNorm.ofNorm J) := hIdealAll rJ
  have _ : CompleteSpace J :=
    completeSpace_coe_iff_isComplete.mpr (‹IsClosed (J : Set B)›.isComplete)
  have hpJ_comp : (NonUnitalAlgebraNorm.ofNorm J).IsComplete :=
    NonUnitalAlgebraNorm.ofNorm_isComplete J
  have hqJ_comp : qJ.IsComplete := hqJ_equiv.isComplete_iff.mpr hpJ_comp
  have hrJ_comp : rJ.IsComplete := hrJ_equiv.isComplete_iff.mpr hpJ_comp
  let qQ := quotientAlgebraNormOfCompleteIdeal J q hqJ_comp
  let rQ := quotientAlgebraNormOfCompleteIdeal J r hrJ_comp
  have hqQ_spec := quotientAlgebraNormOfCompleteIdeal_spec J q hqJ_comp
  have hrQ_spec := quotientAlgebraNormOfCompleteIdeal_spec J r hrJ_comp
  have hQuotAll := (hasUniqueAlgebraNorm_iff_forall_equiv_ofNorm (A := B ⧸ J)).mp hQuot
  have hrQ_pQ : rQ.Equiv (NonUnitalAlgebraNorm.ofNorm (B ⧸ J)) := hQuotAll rQ
  have hrQ_qQ : rQ.Equiv qQ := hrQ_pQ.trans (hQuotAll qQ).symm
  rcases hqJ_equiv with ⟨M₁, hM₁, m₁_inv, hm₁_inv, hqJ_bounds⟩
  rcases hrQ_pQ with ⟨K, hK, _, _, hrQ_pQ_bounds⟩
  rcases hrQ_qQ with ⟨K', hK', _, _, hrQ_qQ_bounds⟩
  refine ⟨K + M₁ * (K + 1), by positivity, K' + m₁_inv * (K' + 1), by positivity, fun x => ⟨?_, ?_⟩⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨j, hjJ, hj_lt⟩ := (hrQ_spec x).2 (ε / (1 + M₁)) (div_pos hε (by positivity))
    have hrQ_le : rQ (quotientMkAlg J x) ≤ K * ‖x‖ :=
      (hrQ_pQ_bounds (quotientMkAlg J x)).1.trans
        (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le J x) hK.le)
    have hxj_lt : ‖x + j‖ + q (x + j) < K * ‖x‖ + ε / (1 + M₁) := by
      change r (x + j) < _
      linarith
    have hnorm_j : ‖j‖ ≤ (K + 1) * ‖x‖ + ε / (1 + M₁) := by
      have hj_eq : j = (x + j) - x := by abel
      exact (congrArg norm hj_eq).le.trans ((norm_sub_le (x + j) x).trans
        (by linarith [q.apply_nonneg (x + j)]))
    have hqj : q j ≤ M₁ * ((K + 1) * ‖x‖ + ε / (1 + M₁)) :=
      (hqJ_bounds ⟨j, hjJ⟩).1.trans (mul_le_mul_of_nonneg_left hnorm_j hM₁.le)
    have hqx : q x ≤ q (x + j) + q j := by
      have hx_eq : x = (x + j) + (-j) := by abel
      exact (congrArg q hx_eq).le.trans ((map_add_le_add q (x + j) (-j)).trans_eq
        (by rw [map_neg_eq_map]))
    calc
      q x ≤ q (x + j) + q j := hqx
      _ ≤ (K * ‖x‖ + ε / (1 + M₁)) + M₁ * ((K + 1) * ‖x‖ + ε / (1 + M₁)) := by
        linarith [norm_nonneg (x + j)]
      _ = (K + M₁ * (K + 1)) * ‖x‖ + (1 + M₁) * (ε / (1 + M₁)) := by ring
      _ = (K + M₁ * (K + 1)) * ‖x‖ + ε := by rw [mul_div_cancel₀ ε (by positivity)]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨j, hjJ, hj_lt⟩ := (hrQ_spec x).2 (ε / (1 + m₁_inv)) (div_pos hε (by positivity))
    have hrQ_le : rQ (quotientMkAlg J x) ≤ K' * q x :=
      (hrQ_qQ_bounds (quotientMkAlg J x)).1.trans
        (mul_le_mul_of_nonneg_left (hqQ_spec x).1 hK'.le)
    have hxj_lt : ‖x + j‖ + q (x + j) < K' * q x + ε / (1 + m₁_inv) := by
      change r (x + j) < _
      linarith
    have hq_j : q j ≤ (K' + 1) * q x + ε / (1 + m₁_inv) := by
      have hj_eq : j = (x + j) + (-x) := by abel
      exact (congrArg q hj_eq).le.trans ((map_add_le_add q (x + j) (-x)).trans
        (by rw [map_neg_eq_map]; linarith [norm_nonneg (x + j)]))
    have hnorm_j : ‖j‖ ≤ m₁_inv * ((K' + 1) * q x + ε / (1 + m₁_inv)) :=
      (hqJ_bounds ⟨j, hjJ⟩).2.trans (mul_le_mul_of_nonneg_left hq_j hm₁_inv.le)
    have hnorm_x : ‖x‖ ≤ ‖x + j‖ + ‖j‖ := by
      have hx_eq : x = (x + j) - j := by abel
      exact (congrArg norm hx_eq).le.trans (norm_sub_le (x + j) j)
    calc
      ‖x‖ ≤ ‖x + j‖ + ‖j‖ := hnorm_x
      _ ≤ (K' * q x + ε / (1 + m₁_inv)) + m₁_inv * ((K' + 1) * q x + ε / (1 + m₁_inv)) := by
        linarith [q.apply_nonneg (x + j)]
      _ = (K' + m₁_inv * (K' + 1)) * q x + (1 + m₁_inv) * (ε / (1 + m₁_inv)) := by ring
      _ = (K' + m₁_inv * (K' + 1)) * q x + ε := by rw [mul_div_cancel₀ ε (by positivity)]

/-- Uniqueness of algebra norm for a tower of closed two-sided ideals `I₁ ≤ I₂` in a complex
Banach algebra `A`: if both `A ⧸ I₂` and `I₂ ⧸ (I₁.comap I₂.subtype)` have unique algebra norms,
then `A ⧸ I₁` has a unique algebra norm. -/
theorem unique_algebraNorm_quotient_of_tower {A : Type*} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [CompleteSpace A]
    {I₁ I₂ : Submodule ℂ A} [IsAlgebraIdeal I₁] [IsAlgebraIdeal I₂]
    [IsClosed (I₁ : Set A)] [IsClosed (SetLike.coe I₂)] (hI : I₁ ≤ I₂)
    (hQuot₂ : ∃ c₁, algebraNormClasses (A ⧸ I₂) = {c₁})
    (hSubquot : ∃ c₂, algebraNormClasses (I₂ ⧸ I₁.comap I₂.subtype) = {c₂}) :
    ∃ c, algebraNormClasses (A ⧸ I₁) = {c} := by
  let J : Submodule ℂ (A ⧸ I₁) := I₂.map I₁.mkQ
  have hpre : (I₁.mkQ : A → A ⧸ I₁) ⁻¹' (J : Set (A ⧸ I₁)) = (I₂ : Set A) := by
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe, J, Submodule.mem_map]
    refine ⟨fun ⟨y, hy, hyx⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
    have hsub : x - y ∈ I₁ := (Submodule.Quotient.mk_eq_zero I₁).mp (by
      change I₁.mkQ (x - y) = 0; rw [map_sub, hyx, sub_self])
    simpa using I₂.add_mem (hI hsub) hy
  have _ : IsClosed (J : Set (A ⧸ I₁)) := by
    rw [← (Submodule.isOpenQuotientMap_mkQ I₁).isQuotientMap.isClosed_preimage, hpre]
    exact ‹IsClosed (SetLike.coe I₂)›
  have hQuotJ : ∃ c₁, algebraNormClasses ((A ⧸ I₁) ⧸ J) = {c₁} :=
    (exists_algebraNormClasses_eq_singleton_congr (quotientQuotientAlgEquivQuotient hI)).mpr hQuot₂
  have hIdealJ : ∃ c₂, algebraNormClasses J = {c₂} :=
    (exists_algebraNormClasses_eq_singleton_congr (idealQuotientComapAlgEquivMapMkQ I₁ I₂)).mp
      hSubquot
  exact unique_algebraNorm_of_ideal_and_quotient J hQuotJ hIdealJ

/-- Uniqueness of algebra norm for a tower of closed two-sided ideals `I₁ ≤ I₂` in a complex
Banach algebra `A` when `A ⧸ I₂` has a unique algebra norm and `I₂ ⧸ (I₁.comap I₂.subtype)` has
dimension at most `1`: then `A ⧸ I₁` has a unique algebra norm. -/
theorem unique_algebraNorm_quotient_of_tower_of_dim_le_one {A : Type*} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
    {I₁ I₂ : Submodule ℂ A} [IsAlgebraIdeal I₁] [IsAlgebraIdeal I₂]
    [IsClosed (I₁ : Set A)] [IsClosed (SetLike.coe I₂)] (hI : I₁ ≤ I₂)
    (hQuot₂ : ∃ c₁, algebraNormClasses (A ⧸ I₂) = {c₁})
    [FiniteDimensional ℂ (I₂ ⧸ I₁.comap I₂.subtype)]
    (hdim : Module.finrank ℂ (I₂ ⧸ I₁.comap I₂.subtype) ≤ 1) :
    ∃ c, algebraNormClasses (A ⧸ I₁) = {c} :=
  unique_algebraNorm_quotient_of_tower hI hQuot₂ (unique_algebraNorm_of_dim_le_one hdim)

end TowerUniqueness

end Papers.arxiv_2301_03948
