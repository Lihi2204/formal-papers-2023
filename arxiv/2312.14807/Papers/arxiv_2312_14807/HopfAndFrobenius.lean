module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ercolessi, R. Fioresi, T. Weber, "The
   Geometry of Quantum Computing", arXiv:2312.14807 (v1), https://arxiv.org/abs/2312.14807, DOI:
   https://doi.org/10.1142/S0219887824400115. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Papers.arxiv_2312_14807.Defs

/-!
# Unnormalized Hopf Algebras, Normalization, and $F$-Algebras (`arXiv:2312.14807v1`)

This module formalizes the general algebraic theory of Appendix A (`QU-comp.tex`, ll. 1579–1874)
of *The Geometry of Quantum Computing* (the group-algebra examples are in
`Papers.arxiv-2312.14807.GroupFHopf`):

1. **Bidirectional Mathlib bridges** (`algCoalgDataOfMathlib`, `unnormalizedHopfAlgebraOfMathlib`,
   `WithAlgCoalg`, `isFAlgebra_iff_mathlib_isFrobenius`): equivalence between normalized
   ($\lozenge = 1$) `AlgCoalgData`, `UnnormalizedHopfAlgebra`, and `IsFAlgebra` structures and
   Mathlib's `Ring`, `Algebra`, `Coalgebra`, `Bialgebra`, `HopfAlgebra`, and `Coalgebra.IsFrobenius`
   typeclasses.
2. **Normalization, rescaling, and triviality** (`UnnormalizedHopfAlgebra.normalize`,
   `unnormalizedHopfAlgebra_normalize`, `antipode_inv_sq_rescaling_ne`,
   `antipode_inv_sq_rescaling_counterexample`, `IsFAlgebra.rescale_comul_counit`,
   `isFAlgebra_unit_bijective_of_isUnnormalizedBialgebra`,
   `IsUnnormalizedFHopfAlgebra.rescaleRed_isFHopfAlgebra`): rescaling $(\Delta, \varepsilon)$ to
   $(\lozenge \Delta, \lozenge^{-1} \varepsilon)$ with unchanged antipode $S' = S$, refutation of
   $S' = \lozenge^{-2} S$ when $\lozenge^2 \neq 1$, normalization of unnormalized $F$-Hopf
   algebras over any field, and proof that any simultaneous $F$-algebra and unnormalized bialgebra
   has bijective unit $\eta : k \xrightarrow{\sim} A$.

## Main declarations

* `Papers.«arxiv-2312.14807».algCoalgDataOfMathlib`, `unnormalizedHopfAlgebraOfMathlib`
* `Papers.«arxiv-2312.14807».WithAlgCoalg`, `WithAlgCoalg.hopfAlgebraOfAntipode`,
  `isFAlgebra_iff_mathlib_isFrobenius`
* `Papers.«arxiv-2312.14807».UnnormalizedHopfAlgebra.normalize`,
  `unnormalizedHopfAlgebra_normalize`, `antipode_inv_sq_rescaling_ne`,
  `antipode_inv_sq_rescaling_counterexample`
* `Papers.«arxiv-2312.14807».AlgCoalgData.rescale`, `IsFAlgebra.rescale_comul_counit`,
  `isFAlgebra_unit_bijective_of_isUnnormalizedBialgebra`,
  `IsUnnormalizedFHopfAlgebra.rescaleRed_isFHopfAlgebra`

## Source correspondence

* `QU-comp.tex` (`arXiv:2312.14807v1`), Appendix A.1
  (`\label{apendixA}`, eq. `\label{antipode}`, ll. 1587–1785), Appendix A.2
  (`\label{appFHopf}`, `\label{defFAlg}`, ll. 1788–1840), and §4.2 (l. 1459). See
  `README.md#formalization-notes` for the antipode normalization discussion.
-/

public section

namespace Papers.arxiv_2312_14807

open scoped TensorProduct BigOperators

/-- Extensionality lemma for `AlgCoalgData`. -/
lemma algCoalgData_ext {k A : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]
    {D₁ D₂ : AlgCoalgData k A} (hmul : D₁.mul = D₂.mul) (hunit : D₁.unit = D₂.unit)
    (hcomul : D₁.comul = D₂.comul) (hcounit : D₁.counit = D₂.counit) : D₁ = D₂ := by
  cases D₁
  cases D₂
  simp_all

/-! ### Appendix A.1: Bridges Between `AlgCoalgData` / `UnnormalizedHopfAlgebra` and Mathlib -/

section MathlibToUnnormalized

/-- Canonical `AlgCoalgData k A` extracted from Mathlib `Algebra k A` and `Coalgebra k A`. -/
def algCoalgDataOfMathlib (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]
    [Coalgebra k A] : AlgCoalgData k A where
  mul := LinearMap.mul' k A
  unit := Algebra.linearMap k A
  comul := Coalgebra.comul
  counit := Coalgebra.counit

@[simp]
lemma algCoalgDataOfMathlib_mul (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]
    [Coalgebra k A] : (algCoalgDataOfMathlib k A).mul = LinearMap.mul' k A := by rfl

@[simp]
lemma algCoalgDataOfMathlib_unit (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]
    [Coalgebra k A] : (algCoalgDataOfMathlib k A).unit = Algebra.linearMap k A := by rfl

@[simp]
lemma algCoalgDataOfMathlib_comul (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]
    [Coalgebra k A] : (algCoalgDataOfMathlib k A).comul = Coalgebra.comul := by rfl

@[simp]
lemma algCoalgDataOfMathlib_counit (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]
    [Coalgebra k A] : (algCoalgDataOfMathlib k A).counit = Coalgebra.counit := by rfl

/-- Multiplication and unit of any Mathlib `Algebra k A` satisfy `IsAssocUnitalAlg`. -/
theorem isAssocUnitalAlg_of_algebra (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A] :
    IsAssocUnitalAlg (LinearMap.mul' k A) (Algebra.linearMap k A) where
  mul_assoc x y z := by simp [_root_.mul_assoc]
  one_mul x := by simp
  mul_one x := by simp

/-- Comultiplication and counit of any Mathlib `Coalgebra k A` satisfy `IsCoassocCounitalCoalg`. -/
theorem isCoassocCounitalCoalg_of_coalgebra (k A : Type*) [CommSemiring k] [AddCommMonoid A]
    [Module k A] [Coalgebra k A] :
    IsCoassocCounitalCoalg (Coalgebra.comul (R := k) (A := A)) Coalgebra.counit where
  coassoc := Coalgebra.coassoc
  counit_left := Coalgebra.rTensor_counit_comp_comul
  counit_right := Coalgebra.lTensor_counit_comp_comul

private lemma tprod_mul_eq_map_mul_comm {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    (u v : A ⊗[k] A) :
    u * v =
      TensorProduct.map (LinearMap.mul' k A) (LinearMap.mul' k A)
        (TensorProduct.tensorTensorTensorComm k A A A A (u ⊗ₜ[k] v)) := by
  induction u using TensorProduct.inductionOn with
  | tmul a₁ b₁ =>
    induction v using TensorProduct.inductionOn with
    | tmul a₂ b₂ => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add x y hx hy => rw [mul_add, TensorProduct.tmul_add, map_add, map_add, hx, hy]
  | add x y hx hy => rw [add_mul, TensorProduct.add_tmul, map_add, map_add, hx, hy]

/-- Every Mathlib `Bialgebra k A` over a nontrivial base semiring `k` yields an unnormalized
bialgebra with normalization constant $\lozenge = 1$. -/
theorem isUnnormalizedBialgebra_of_bialgebra (k A : Type*) [CommSemiring k] [Nontrivial k]
    [Semiring A] [Bialgebra k A] :
    IsUnnormalizedBialgebra (algCoalgDataOfMathlib k A) 1 where
  diamond_ne_zero := one_ne_zero
  isAlg := isAssocUnitalAlg_of_algebra k A
  isCoalg := isCoassocCounitalCoalg_of_coalgebra k A
  comul_unit := by simp [Algebra.TensorProduct.one_def]
  comul_mul x y := by simp [Bialgebra.comul_mul, tprod_mul_eq_map_mul_comm]
  counit_unit := by simp
  counit_mul x y := by simp

/-- Every Mathlib `HopfAlgebra k A` over a nontrivial base semiring `k` yields an
`UnnormalizedHopfAlgebra k A` with $\lozenge = 1$ and antipode `HopfAlgebra.antipode k`. -/
def unnormalizedHopfAlgebraOfMathlib (k A : Type*) [CommSemiring k] [Nontrivial k] [Semiring A]
    [HopfAlgebra k A] : UnnormalizedHopfAlgebra k A where
  toAlgCoalgData := algCoalgDataOfMathlib k A
  diamond := 1
  antipode := HopfAlgebra.antipode k
  isUnnormalizedBialg := isUnnormalizedBialgebra_of_bialgebra k A
  antipode_left x := by simp
  antipode_right x := by simp

@[simp]
lemma unnormalizedHopfAlgebraOfMathlib_toAlgCoalgData (k A : Type*) [CommSemiring k] [Nontrivial k]
    [Semiring A] [HopfAlgebra k A] :
    (unnormalizedHopfAlgebraOfMathlib k A).toAlgCoalgData = algCoalgDataOfMathlib k A := by rfl

@[simp]
lemma unnormalizedHopfAlgebraOfMathlib_diamond (k A : Type*) [CommSemiring k] [Nontrivial k]
    [Semiring A] [HopfAlgebra k A] : (unnormalizedHopfAlgebraOfMathlib k A).diamond = 1 := by rfl

@[simp]
lemma unnormalizedHopfAlgebraOfMathlib_antipode (k A : Type*) [CommSemiring k] [Nontrivial k]
    [Semiring A] [HopfAlgebra k A] :
    (unnormalizedHopfAlgebraOfMathlib k A).antipode = HopfAlgebra.antipode k := by rfl

end MathlibToUnnormalized

section UnnormalizedToMathlib

/-- Type wrapper equipping an underlying $k$-module $A$ with Mathlib `Ring`, `Algebra`,
`Coalgebra`, `Bialgebra`, and `HopfAlgebra` instances from a bundled `D : AlgCoalgData k A`. -/
@[ext]
structure WithAlgCoalg {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    (D : AlgCoalgData k A) where
  /-- Wrap an element of `A` into `WithAlgCoalg D`. -/
  ofAlgCoalg ::
  /-- Underlying element of `A`. -/
  toAlgCoalg : A

namespace WithAlgCoalg

variable {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A] (D : AlgCoalgData k A)

@[simp] lemma toAlgCoalg_ofAlgCoalg (a : A) : (ofAlgCoalg (D := D) a).toAlgCoalg = a := by rfl
@[simp] lemma ofAlgCoalg_toAlgCoalg (x : WithAlgCoalg D) : ofAlgCoalg x.toAlgCoalg = x := by rfl

instance instAddCommGroup : AddCommGroup (WithAlgCoalg D) where
  zero := ofAlgCoalg 0
  add x y := ofAlgCoalg (x.toAlgCoalg + y.toAlgCoalg)
  neg x := ofAlgCoalg (-x.toAlgCoalg)
  sub x y := ofAlgCoalg (x.toAlgCoalg - y.toAlgCoalg)
  nsmul n x := ofAlgCoalg (n • x.toAlgCoalg)
  zsmul z x := ofAlgCoalg (z • x.toAlgCoalg)
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul_zero x := by ext; exact zero_smul ℕ _
  nsmul_succ n x := by ext; exact succ_nsmul _ n
  zsmul_zero' x := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel x := by ext; exact neg_add_cancel _
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _
  add_comm x y := by ext; exact add_comm _ _

instance instModule : Module k (WithAlgCoalg D) where
  smul r x := ofAlgCoalg (r • x.toAlgCoalg)
  one_smul x := by ext; exact one_smul k _
  mul_smul r s x := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r x y := by ext; exact smul_add r _ _
  add_smul r s x := by ext; exact add_smul r s _
  zero_smul x := by ext; exact zero_smul k _

@[simp] lemma toAlgCoalg_zero : (0 : WithAlgCoalg D).toAlgCoalg = 0 := by rfl
@[simp] lemma ofAlgCoalg_zero : ofAlgCoalg (D := D) 0 = 0 := by rfl
@[simp] lemma toAlgCoalg_add (x y : WithAlgCoalg D) :
    (x + y).toAlgCoalg = x.toAlgCoalg + y.toAlgCoalg := by rfl
@[simp] lemma ofAlgCoalg_add (a b : A) :
    ofAlgCoalg (D := D) (a + b) = ofAlgCoalg a + ofAlgCoalg b := by rfl
@[simp] lemma toAlgCoalg_neg (x : WithAlgCoalg D) : (-x).toAlgCoalg = -x.toAlgCoalg := by rfl
@[simp] lemma toAlgCoalg_smul (r : k) (x : WithAlgCoalg D) :
    (r • x).toAlgCoalg = r • x.toAlgCoalg := by rfl

/-- Canonical $k$-linear equivalence between `WithAlgCoalg D` and $A$. -/
@[expose]
def linearEquiv : WithAlgCoalg D ≃ₗ[k] A where
  toFun := toAlgCoalg
  invFun := ofAlgCoalg
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma linearEquiv_apply (x : WithAlgCoalg D) : linearEquiv D x = x.toAlgCoalg := by rfl
@[simp] lemma linearEquiv_symm_apply (a : A) : (linearEquiv D).symm a = ofAlgCoalg a := by rfl

/-- `Ring` structure on `WithAlgCoalg D` induced by `IsAssocUnitalAlg D.mul D.unit`. -/
instance instRing [h : Fact (IsAssocUnitalAlg D.mul D.unit)] : Ring (WithAlgCoalg D) where
  __ := instAddCommGroup D
  one := ofAlgCoalg (D.unit 1)
  mul x y := ofAlgCoalg (D.mul (x.toAlgCoalg ⊗ₜ[k] y.toAlgCoalg))
  left_distrib x y z := by
    ext
    change D.mul (x.toAlgCoalg ⊗ₜ[k] (y.toAlgCoalg + z.toAlgCoalg)) =
      D.mul (x.toAlgCoalg ⊗ₜ[k] y.toAlgCoalg) + D.mul (x.toAlgCoalg ⊗ₜ[k] z.toAlgCoalg)
    rw [TensorProduct.tmul_add, map_add]
  right_distrib x y z := by
    ext
    change D.mul ((x.toAlgCoalg + y.toAlgCoalg) ⊗ₜ[k] z.toAlgCoalg) =
      D.mul (x.toAlgCoalg ⊗ₜ[k] z.toAlgCoalg) + D.mul (y.toAlgCoalg ⊗ₜ[k] z.toAlgCoalg)
    rw [TensorProduct.add_tmul, map_add]
  zero_mul x := by ext; change D.mul (0 ⊗ₜ[k] x.toAlgCoalg) = 0; simp
  mul_zero x := by ext; change D.mul (x.toAlgCoalg ⊗ₜ[k] 0) = 0; simp
  mul_assoc x y z := by ext; exact h.out.mul_assoc _ _ _
  one_mul x := by ext; exact h.out.one_mul _
  mul_one x := by ext; exact h.out.mul_one _
  natCast n := ofAlgCoalg (D.unit n)
  natCast_zero := by ext; change D.unit (0 : ℕ) = 0; simp
  natCast_succ n := by ext; change D.unit ((n + 1 : ℕ) : k) = D.unit n + D.unit 1; simp [map_add]
  intCast z := ofAlgCoalg (D.unit z)
  intCast_ofNat n := by ext; change D.unit ((n : ℤ) : k) = D.unit n; simp
  intCast_negSucc n := by
    ext
    change D.unit (Int.negSucc n : k) = -D.unit ((n + 1 : ℕ) : k)
    simp [Int.negSucc_eq, map_neg, map_add]

@[simp] lemma toAlgCoalg_one [Fact (IsAssocUnitalAlg D.mul D.unit)] :
    (1 : WithAlgCoalg D).toAlgCoalg = D.unit 1 := by rfl

@[simp] lemma ofAlgCoalg_unit_one [Fact (IsAssocUnitalAlg D.mul D.unit)] :
    ofAlgCoalg (D := D) (D.unit 1) = 1 := by rfl

@[simp] lemma toAlgCoalg_mul [Fact (IsAssocUnitalAlg D.mul D.unit)] (x y : WithAlgCoalg D) :
    (x * y).toAlgCoalg = D.mul (x.toAlgCoalg ⊗ₜ[k] y.toAlgCoalg) := by rfl

/-- `Algebra k` structure on `WithAlgCoalg D` induced by `IsAssocUnitalAlg D.mul D.unit`. -/
instance instAlgebra [h : Fact (IsAssocUnitalAlg D.mul D.unit)] : Algebra k (WithAlgCoalg D) where
  algebraMap :=
    { toFun := fun r ↦ ofAlgCoalg (D.unit r)
      map_one' := rfl
      map_mul' := fun r s ↦ by
        ext
        have hr : D.unit r = r • D.unit 1 := by rw [← map_smul, smul_eq_mul, mul_one]
        have hs : D.unit s = s • D.unit 1 := by rw [← map_smul, smul_eq_mul, mul_one]
        have hrs : D.unit (r * s) = (r * s) • D.unit 1 := by rw [← map_smul, smul_eq_mul, mul_one]
        simp only [toAlgCoalg_mul, hr, hs, hrs, ← TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, map_smul, smul_smul, h.out.one_mul, mul_comm s r]
      map_zero' := by ext; simp
      map_add' := fun r s ↦ by ext; simp [map_add] }
  commutes' r x := by
    ext
    have hr : D.unit r = r • D.unit 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, toAlgCoalg_mul, hr,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, h.out.one_mul, h.out.mul_one]
  smul_def' r x := by
    ext
    have hr : D.unit r = r • D.unit 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, toAlgCoalg_mul, toAlgCoalg_smul,
      hr, ← TensorProduct.smul_tmul', map_smul, h.out.one_mul]

@[simp] lemma algebraMap_apply [Fact (IsAssocUnitalAlg D.mul D.unit)] (r : k) :
    algebraMap k (WithAlgCoalg D) r = ofAlgCoalg (D.unit r) := by rfl

/-- `CoalgebraStruct` on `WithAlgCoalg D` induced by `(D.comul, D.counit)`. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct k (WithAlgCoalg D) where
  comul :=
    TensorProduct.map (linearEquiv D).symm.toLinearMap (linearEquiv D).symm.toLinearMap ∘ₗ
      D.comul ∘ₗ (linearEquiv D).toLinearMap
  counit := D.counit ∘ₗ (linearEquiv D).toLinearMap

@[simp] lemma counit_apply (x : WithAlgCoalg D) :
    Coalgebra.counit (R := k) x = D.counit x.toAlgCoalg := by rfl

@[simp] lemma comul_apply (x : WithAlgCoalg D) :
    Coalgebra.comul (R := k) x =
      TensorProduct.map (linearEquiv D).symm.toLinearMap (linearEquiv D).symm.toLinearMap
        (D.comul x.toAlgCoalg) := by rfl

private lemma assoc_map_three {M N : Type*} [AddCommMonoid M] [Module k M] [AddCommMonoid N]
    [Module k N] (f : M →ₗ[k] N) (t : (M ⊗[k] M) ⊗[k] M) :
    TensorProduct.assoc k N N N (TensorProduct.map (TensorProduct.map f f) f t) =
      TensorProduct.map f (TensorProduct.map f f) (TensorProduct.assoc k M M M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul u z =>
    induction u using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add p q hp hq =>
      rw [TensorProduct.add_tmul, map_add, map_add, hp, hq, ← map_add, ← map_add]
  | add p q hp hq => rw [map_add, map_add, hp, hq, ← map_add, ← map_add]

private lemma rTensor_comul_eq (t : A ⊗[k] A) :
    let f := (linearEquiv D).symm.toLinearMap
    (Coalgebra.comul (R := k) (A := WithAlgCoalg D)).rTensor (WithAlgCoalg D)
        (TensorProduct.map f f t) =
      TensorProduct.map (TensorProduct.map f f) f (D.comul.rTensor A t) := by
  intro f
  induction t using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, ← map_add, ← map_add]

private lemma lTensor_comul_eq (t : A ⊗[k] A) :
    let f := (linearEquiv D).symm.toLinearMap
    (Coalgebra.comul (R := k) (A := WithAlgCoalg D)).lTensor (WithAlgCoalg D)
        (TensorProduct.map f f t) =
      TensorProduct.map f (TensorProduct.map f f) (D.comul.lTensor A t) := by
  intro f
  induction t using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, ← map_add, ← map_add]

private lemma rTensor_counit_eq (t : A ⊗[k] A) :
    let f := (linearEquiv D).symm.toLinearMap
    (Coalgebra.counit (R := k) (A := WithAlgCoalg D)).rTensor (WithAlgCoalg D)
        (TensorProduct.map f f t) =
      f.lTensor k (D.counit.rTensor A t) := by
  intro f
  induction t using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, ← map_add, ← map_add]

private lemma lTensor_counit_eq (t : A ⊗[k] A) :
    let f := (linearEquiv D).symm.toLinearMap
    (Coalgebra.counit (R := k) (A := WithAlgCoalg D)).lTensor (WithAlgCoalg D)
        (TensorProduct.map f f t) =
      f.rTensor k (D.counit.lTensor A t) := by
  intro f
  induction t using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, ← map_add, ← map_add]

/-- `Coalgebra k` structure on `WithAlgCoalg D` induced by `IsCoassocCounitalCoalg`. -/
noncomputable instance instCoalgebra [h : Fact (IsCoassocCounitalCoalg D.comul D.counit)] :
    Coalgebra k (WithAlgCoalg D) where
  coassoc := by
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, comul_apply, rTensor_comul_eq,
      lTensor_comul_eq, LinearEquiv.coe_coe, assoc_map_three]
    have hc := congr($(h.out.coassoc) x.toAlgCoalg)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at hc
    rw [hc]
  rTensor_counit_comp_comul := by
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, comul_apply, rTensor_counit_eq]
    have hl := congr($(h.out.counit_left) x.toAlgCoalg)
    simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply] at hl ⊢
    rw [hl, LinearMap.lTensor_tmul]
    rfl
  lTensor_counit_comp_comul := by
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, comul_apply, lTensor_counit_eq]
    have hr := congr($(h.out.counit_right) x.toAlgCoalg)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply] at hr ⊢
    rw [hr, LinearMap.rTensor_tmul]
    rfl

private lemma map_f_mul_map_f [Fact (IsAssocUnitalAlg D.mul D.unit)] (u v : A ⊗[k] A) :
    let f := (linearEquiv D).symm.toLinearMap
    TensorProduct.map f f u * TensorProduct.map f f v =
      TensorProduct.map f f
        (TensorProduct.map D.mul D.mul
          (TensorProduct.tensorTensorTensorComm k A A A A (u ⊗ₜ[k] v))) := by
  intro f
  induction u using TensorProduct.inductionOn with
  | tmul a₁ b₁ =>
    induction v using TensorProduct.inductionOn with
    | tmul a₂ b₂ =>
      simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        TensorProduct.tensorTensorTensorComm_tmul]
      rfl
    | add p q hp hq =>
      rw [map_add, mul_add, hp, hq, TensorProduct.tmul_add, map_add, map_add, map_add]
  | add p q hp hq =>
    rw [map_add, add_mul, hp, hq, TensorProduct.add_tmul, map_add, map_add, map_add]

/-- Automatic `Fact (IsAssocUnitalAlg ...)` extracted from `Fact (IsUnnormalizedBialgebra D 1)`. -/
instance factAlg_of_bialg [h : Fact (IsUnnormalizedBialgebra D 1)] :
    Fact (IsAssocUnitalAlg D.mul D.unit) := ⟨h.out.isAlg⟩

/-- Automatic `Fact (IsCoassocCounitalCoalg ...)` extracted from
`Fact (IsUnnormalizedBialgebra D 1)`. -/
instance factCoalg_of_bialg [h : Fact (IsUnnormalizedBialgebra D 1)] :
    Fact (IsCoassocCounitalCoalg D.comul D.counit) := ⟨h.out.isCoalg⟩

/-- `Bialgebra k` structure on `WithAlgCoalg D` induced by `IsUnnormalizedBialgebra D 1`. -/
noncomputable instance instBialgebra [h : Fact (IsUnnormalizedBialgebra D 1)] :
    Bialgebra k (WithAlgCoalg D) :=
  Bialgebra.mk' k (WithAlgCoalg D)
    (by simpa using h.out.counit_unit)
    (fun {x y} ↦ by simpa using h.out.counit_mul x.toAlgCoalg y.toAlgCoalg)
    (by
      have hu := h.out.comul_unit
      rw [one_smul] at hu
      simp [Algebra.TensorProduct.one_def, hu])
    (fun {x y} ↦ by
      have hm := h.out.comul_mul x.toAlgCoalg y.toAlgCoalg
      rw [one_smul] at hm
      simp only [comul_apply, toAlgCoalg_mul, hm, map_f_mul_map_f])

private lemma mul_map_antipode_rTensor [Fact (IsAssocUnitalAlg D.mul D.unit)] (S : A →ₗ[k] A)
    (t : A ⊗[k] A) :
    let e := linearEquiv D
    let S' := e.symm.toLinearMap ∘ₗ S ∘ₗ e.toLinearMap
    LinearMap.mul' k (WithAlgCoalg D)
        (S'.rTensor (WithAlgCoalg D) (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap t)) =
      ofAlgCoalg (D.mul (S.rTensor A t)) := by
  intro e S'
  induction t using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, ← ofAlgCoalg_add, ← map_add, ← map_add]

private lemma mul_map_antipode_lTensor [Fact (IsAssocUnitalAlg D.mul D.unit)] (S : A →ₗ[k] A)
    (t : A ⊗[k] A) :
    let e := linearEquiv D
    let S' := e.symm.toLinearMap ∘ₗ S ∘ₗ e.toLinearMap
    LinearMap.mul' k (WithAlgCoalg D)
        (S'.lTensor (WithAlgCoalg D) (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap t)) =
      ofAlgCoalg (D.mul (S.lTensor A t)) := by
  intro e S'
  induction t using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, ← ofAlgCoalg_add, ← map_add, ← map_add]

/-- Construct a Mathlib `HopfAlgebra k (WithAlgCoalg D)` from a normalized bialgebra `D` and an
antipode `S : A →ₗ[k] A` satisfying the left and right antipode laws. -/
@[expose, instance_reducible]
noncomputable def hopfAlgebraOfAntipode [Fact (IsUnnormalizedBialgebra D 1)] (S : A →ₗ[k] A)
    (hleft : ∀ x : A, D.mul (S.rTensor A (D.comul x)) = D.unit (D.counit x))
    (hright : ∀ x : A, D.mul (S.lTensor A (D.comul x)) = D.unit (D.counit x)) :
    HopfAlgebra k (WithAlgCoalg D) where
  antipode := (linearEquiv D).symm.toLinearMap ∘ₗ S ∘ₗ (linearEquiv D).toLinearMap
  mul_antipode_rTensor_comul := by
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, comul_apply, mul_map_antipode_rTensor,
      hleft, Algebra.linearMap_apply, algebraMap_apply, counit_apply, toAlgCoalg_ofAlgCoalg]
  mul_antipode_lTensor_comul := by
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, comul_apply, mul_map_antipode_lTensor,
      hright, Algebra.linearMap_apply, algebraMap_apply, counit_apply, toAlgCoalg_ofAlgCoalg]

end WithAlgCoalg

/-- Any `UnnormalizedHopfAlgebra k A` with normalization constant $\lozenge = 1$ equips
`WithAlgCoalg H.toAlgCoalgData` with a Mathlib `HopfAlgebra k` structure. -/
@[instance_reducible]
noncomputable def UnnormalizedHopfAlgebra.toMathlibHopfAlgebra {k A : Type*} [CommRing k]
    [AddCommGroup A] [Module k A] (H : UnnormalizedHopfAlgebra k A) (hd : H.diamond = 1) :
    let _ : Fact (IsUnnormalizedBialgebra H.toAlgCoalgData 1) := ⟨hd ▸ H.isUnnormalizedBialg⟩
    HopfAlgebra k (WithAlgCoalg H.toAlgCoalgData) := by
  let _ : Fact (IsUnnormalizedBialgebra H.toAlgCoalgData 1) := ⟨hd ▸ H.isUnnormalizedBialg⟩
  refine WithAlgCoalg.hopfAlgebraOfAntipode H.toAlgCoalgData H.antipode (fun x ↦ ?_) (fun x ↦ ?_)
  · simpa [hd] using H.antipode_left x
  · simpa [hd] using H.antipode_right x

private lemma withAlgCoalg_left_tmul {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    (D : AlgCoalgData k A) [Fact (IsAssocUnitalAlg D.mul D.unit)] (t : A ⊗[k] A)
    (y : WithAlgCoalg D) :
    let f := (WithAlgCoalg.linearEquiv D).symm.toLinearMap
    (LinearMap.mul' k (WithAlgCoalg D)).lTensor (WithAlgCoalg D)
        (TensorProduct.assoc k (WithAlgCoalg D) (WithAlgCoalg D) (WithAlgCoalg D)
          (TensorProduct.map f f t ⊗ₜ[k] y)) =
      TensorProduct.map f f
        (D.mul.lTensor A (TensorProduct.assoc k A A A (t ⊗ₜ[k] y.toAlgCoalg))) := by
  intro f
  induction t using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add p q hp hq =>
    rw [map_add, TensorProduct.add_tmul, map_add, map_add, hp, hq,
      TensorProduct.add_tmul, map_add, map_add, map_add]

private lemma withAlgCoalg_right_tmul {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]
    (D : AlgCoalgData k A) [Fact (IsAssocUnitalAlg D.mul D.unit)] (x : WithAlgCoalg D)
    (t : A ⊗[k] A) :
    let f := (WithAlgCoalg.linearEquiv D).symm.toLinearMap
    (LinearMap.mul' k (WithAlgCoalg D)).rTensor (WithAlgCoalg D)
        ((TensorProduct.assoc k (WithAlgCoalg D) (WithAlgCoalg D) (WithAlgCoalg D)).symm
          (x ⊗ₜ[k] TensorProduct.map f f t)) =
      TensorProduct.map f f
        (D.mul.rTensor A ((TensorProduct.assoc k A A A).symm (x.toAlgCoalg ⊗ₜ[k] t))) := by
  intro f
  induction t using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add p q hp hq =>
    rw [map_add, TensorProduct.tmul_add, map_add, map_add, hp, hq,
      TensorProduct.tmul_add, map_add, map_add, map_add]

private lemma map_linearEquiv_symm_cancel {k A : Type*} [CommRing k] [AddCommGroup A]
    [Module k A] (D : AlgCoalgData k A) (t : A ⊗[k] A) :
    let e := WithAlgCoalg.linearEquiv D
    TensorProduct.map e.toLinearMap e.toLinearMap
        (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap t) = t := by
  intro e
  induction t using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq]

/-- Under associative unital algebra and coassociative counital coalgebra axioms on `D`,
`IsFAlgebra D` holds if and only if `WithAlgCoalg D` satisfies Mathlib's `Coalgebra.IsFrobenius`
typeclass. -/
theorem isFAlgebra_iff_mathlib_isFrobenius {k A : Type*} [CommRing k] [AddCommGroup A]
    [Module k A] (D : AlgCoalgData k A) [hAlg : Fact (IsAssocUnitalAlg D.mul D.unit)]
    [hCoalg : Fact (IsCoassocCounitalCoalg D.comul D.counit)] :
    IsFAlgebra D ↔ Coalgebra.IsFrobenius k (WithAlgCoalg D) := by
  let e := WithAlgCoalg.linearEquiv D
  let f := e.symm.toLinearMap
  let g := e.toLinearMap
  constructor
  · intro hF
    refine ⟨TensorProduct.ext' fun x y ↦ ?_⟩
    have hl :
        Coalgebra.IsFrobenius.left k (WithAlgCoalg D) (x ⊗ₜ[k] y) =
          TensorProduct.map f f
            ((D.mul.lTensor A ∘ₗ TensorProduct.assoc k A A A ∘ₗ D.comul.rTensor A)
              (x.toAlgCoalg ⊗ₜ[k] y.toAlgCoalg)) := by
      rw [Coalgebra.IsFrobenius.left_def]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul,
        WithAlgCoalg.comul_apply, LinearEquiv.coe_coe]
      exact withAlgCoalg_left_tmul D (D.comul x.toAlgCoalg) y
    have hr :
        Coalgebra.IsFrobenius.right k (WithAlgCoalg D) (x ⊗ₜ[k] y) =
          TensorProduct.map f f
            ((D.mul.rTensor A ∘ₗ (TensorProduct.assoc k A A A).symm ∘ₗ D.comul.lTensor A)
              (x.toAlgCoalg ⊗ₜ[k] y.toAlgCoalg)) := by
      rw [Coalgebra.IsFrobenius.right_def]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.lTensor_tmul,
        WithAlgCoalg.comul_apply, LinearEquiv.coe_coe]
      exact withAlgCoalg_right_tmul D x (D.comul y.toAlgCoalg)
    rw [hl, hr, hF.frobenius_left, hF.frobenius_right]
  · intro hFrob
    let _ : Coalgebra.IsFrobenius k (WithAlgCoalg D) := hFrob
    refine
      { isAlg := hAlg.out
        isCoalg := hCoalg.out
        frobenius_left := TensorProduct.ext' fun a b ↦ ?_
        frobenius_right := TensorProduct.ext' fun a b ↦ ?_ }
    · have hl := congr($(Coalgebra.IsFrobenius.left_eq_comul_comp_mul' (R := k)
        (A := WithAlgCoalg D)) (WithAlgCoalg.ofAlgCoalg a ⊗ₜ[k] WithAlgCoalg.ofAlgCoalg b))
      rw [Coalgebra.IsFrobenius.left_def] at hl
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul,
        WithAlgCoalg.comul_apply, LinearEquiv.coe_coe] at hl
      have hl' :
          TensorProduct.map f f
              ((D.mul.lTensor A ∘ₗ TensorProduct.assoc k A A A ∘ₗ D.comul.rTensor A)
                (a ⊗ₜ[k] b)) =
            TensorProduct.map f f ((D.comul ∘ₗ D.mul) (a ⊗ₜ[k] b)) := by
        simpa [withAlgCoalg_left_tmul] using hl
      have hmap := congrArg (TensorProduct.map g g) hl'
      simpa only [g, f, e, map_linearEquiv_symm_cancel] using hmap
    · have hr := congr($(Coalgebra.IsFrobenius.right_eq_comul_comp_mul' (R := k)
        (A := WithAlgCoalg D)) (WithAlgCoalg.ofAlgCoalg a ⊗ₜ[k] WithAlgCoalg.ofAlgCoalg b))
      rw [Coalgebra.IsFrobenius.right_def] at hr
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.lTensor_tmul,
        WithAlgCoalg.comul_apply, LinearEquiv.coe_coe] at hr
      have hr' :
          TensorProduct.map f f
              ((D.mul.rTensor A ∘ₗ (TensorProduct.assoc k A A A).symm ∘ₗ D.comul.lTensor A)
                (a ⊗ₜ[k] b)) =
            TensorProduct.map f f ((D.comul ∘ₗ D.mul) (a ⊗ₜ[k] b)) := by
        simpa [withAlgCoalg_right_tmul] using hr
      have hmap := congrArg (TensorProduct.map g g) hr'
      simpa only [g, f, e, map_linearEquiv_symm_cancel] using hmap

end UnnormalizedToMathlib

/-! ### Appendix A.1 & A.2: Normalization Theorems and $\lozenge^{-2} S$ Counterexample -/

section Normalization

/-- Normalized `AlgCoalgData` obtained from an `UnnormalizedHopfAlgebra` over a field $k$ by
rescaling $\Delta' := \lozenge \Delta$ and $\varepsilon' := \lozenge^{-1} \varepsilon$ while
leaving $(m, \eta)$ unchanged. -/
def UnnormalizedHopfAlgebra.normalize {k A : Type*} [Field k] [AddCommMonoid A] [Module k A]
    (H : UnnormalizedHopfAlgebra k A) : AlgCoalgData k A where
  mul := H.mul
  unit := H.unit
  comul := H.diamond • H.comul
  counit := H.diamond⁻¹ • H.counit

@[simp]
lemma UnnormalizedHopfAlgebra.normalize_mul {k A : Type*} [Field k] [AddCommMonoid A] [Module k A]
    (H : UnnormalizedHopfAlgebra k A) : H.normalize.mul = H.mul := by rfl

@[simp]
lemma UnnormalizedHopfAlgebra.normalize_unit {k A : Type*} [Field k] [AddCommMonoid A] [Module k A]
    (H : UnnormalizedHopfAlgebra k A) : H.normalize.unit = H.unit := by rfl

@[simp]
lemma UnnormalizedHopfAlgebra.normalize_comul {k A : Type*} [Field k] [AddCommMonoid A] [Module k A]
    (H : UnnormalizedHopfAlgebra k A) : H.normalize.comul = H.diamond • H.comul := by rfl

@[simp]
lemma UnnormalizedHopfAlgebra.normalize_counit {k A : Type*} [Field k] [AddCommMonoid A]
    [Module k A] (H : UnnormalizedHopfAlgebra k A) :
    H.normalize.counit = H.diamond⁻¹ • H.counit := by rfl

/-- Rescaling $(\Delta, \varepsilon) \mapsto (\lozenge \Delta, \lozenge^{-1} \varepsilon)$ turns
any `IsUnnormalizedBialgebra D d` over a field $k$ into a normalized bialgebra ($\lozenge = 1$). -/
theorem IsUnnormalizedBialgebra.normalize_comul_counit {k A : Type*} [Field k] [AddCommMonoid A]
    [Module k A] {D : AlgCoalgData k A} {d : k} (hB : IsUnnormalizedBialgebra D d) :
    IsUnnormalizedBialgebra
      { mul := D.mul, unit := D.unit, comul := d • D.comul, counit := d⁻¹ • D.counit } 1 := by
  have hd : d ≠ 0 := hB.diamond_ne_zero
  refine
    { diamond_ne_zero := one_ne_zero
      isAlg := hB.isAlg
      isCoalg :=
        { coassoc := ?_
          counit_left := ?_
          counit_right := ?_ }
      comul_unit := by simpa using hB.comul_unit
      comul_mul := fun x y ↦ ?_
      counit_unit := by simp [hB.counit_unit, inv_mul_cancel₀ hd]
      counit_mul := fun x y ↦ ?_ }
  · ext x
    have hc := congr($(hB.isCoalg.coassoc) x)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_smul,
      LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul, smul_smul] at hc ⊢
    rw [hc]
  · ext x
    have hl := congr($(hB.isCoalg.counit_left) x)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_smul,
      LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hd, one_smul] at hl ⊢
    exact hl
  · ext x
    have hr := congr($(hB.isCoalg.counit_right) x)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.lTensor_smul,
      LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hd, one_smul] at hr ⊢
    exact hr
  · simp only [LinearMap.smul_apply, hB.comul_mul x y, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_smul, smul_smul, one_mul]
  · have hm := hB.counit_mul x y
    calc
      1 * (d⁻¹ * D.counit (D.mul (x ⊗ₜ[k] y))) =
          d⁻¹ * (d⁻¹ * d) * D.counit (D.mul (x ⊗ₜ[k] y)) := by
        rw [inv_mul_cancel₀ hd, mul_one, one_mul]
      _ = d⁻¹ * d⁻¹ * (d * D.counit (D.mul (x ⊗ₜ[k] y))) := by ring
      _ = d⁻¹ * D.counit x * (d⁻¹ * D.counit y) := by rw [hm]; ring

/-- Repaired normalization of an `UnnormalizedHopfAlgebra` over a field $k$: setting
$\Delta' := \lozenge \Delta$, $\varepsilon' := \lozenge^{-1} \varepsilon$, and keeping the antipode
unchanged ($S' := S$) produces a normalized ($\lozenge = 1$) Hopf algebra. -/
def unnormalizedHopfAlgebra_normalize {k A : Type*} [Field k] [AddCommMonoid A] [Module k A]
    (H : UnnormalizedHopfAlgebra k A) : UnnormalizedHopfAlgebra k A where
  toAlgCoalgData := H.normalize
  diamond := 1
  antipode := H.antipode
  isUnnormalizedBialg := H.isUnnormalizedBialg.normalize_comul_counit
  antipode_left x := by
    have hd : H.diamond ≠ 0 := H.isUnnormalizedBialg.diamond_ne_zero
    have hl := congr(H.diamond⁻¹ • $(H.antipode_left x))
    simp only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hd, one_mul] at hl
    simp only [UnnormalizedHopfAlgebra.normalize, one_smul, LinearMap.smul_apply, map_smul, hl,
      ← smul_eq_mul]
  antipode_right x := by
    have hd : H.diamond ≠ 0 := H.isUnnormalizedBialg.diamond_ne_zero
    have hr := congr(H.diamond⁻¹ • $(H.antipode_right x))
    simp only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hd, one_mul] at hr
    simp only [UnnormalizedHopfAlgebra.normalize, one_smul, LinearMap.smul_apply, map_smul, hr,
      ← smul_eq_mul]

@[simp]
lemma unnormalizedHopfAlgebra_normalize_toAlgCoalgData {k A : Type*} [Field k] [AddCommMonoid A]
    [Module k A] (H : UnnormalizedHopfAlgebra k A) :
    (unnormalizedHopfAlgebra_normalize H).toAlgCoalgData = H.normalize := by rfl

@[simp]
lemma unnormalizedHopfAlgebra_normalize_diamond {k A : Type*} [Field k] [AddCommMonoid A]
    [Module k A] (H : UnnormalizedHopfAlgebra k A) :
    (unnormalizedHopfAlgebra_normalize H).diamond = 1 := by rfl

@[simp]
lemma unnormalizedHopfAlgebra_normalize_antipode {k A : Type*} [Field k] [AddCommMonoid A]
    [Module k A] (H : UnnormalizedHopfAlgebra k A) :
    (unnormalizedHopfAlgebra_normalize H).antipode = H.antipode := by rfl

/-- `Fact` witness that `H.normalize` is a normalized bialgebra. -/
instance instFactNormalizedBialg {k A : Type*} [Field k] [AddCommMonoid A] [Module k A]
    (H : UnnormalizedHopfAlgebra k A) : Fact (IsUnnormalizedBialgebra H.normalize 1) :=
  ⟨(unnormalizedHopfAlgebra_normalize H).isUnnormalizedBialg⟩

/-- Automatic Mathlib `HopfAlgebra k` instance on `WithAlgCoalg H.normalize` for any
`UnnormalizedHopfAlgebra k A` over a field $k$. -/
noncomputable instance instHopfAlgebraNormalize {k A : Type*} [Field k] [AddCommGroup A]
    [Module k A] (H : UnnormalizedHopfAlgebra k A) : HopfAlgebra k (WithAlgCoalg H.normalize) :=
  WithAlgCoalg.hopfAlgebraOfAntipode H.normalize H.antipode
    (fun x ↦ by simpa using (unnormalizedHopfAlgebra_normalize H).antipode_left x)
    (fun x ↦ by simpa using (unnormalizedHopfAlgebra_normalize H).antipode_right x)

/-- General refutation of the rescaled antipode formula $S' := \lozenge^{-2} S$: whenever
$\lozenge^2 \neq 1$ and $\eta(1) \neq 0$, replacing $S$ by $\lozenge^{-2} S$ violates the
normalized left antipode axiom at $x = \eta(1)$. -/
theorem antipode_inv_sq_rescaling_ne {k A : Type*} [Field k] [AddCommGroup A] [Module k A]
    (H : UnnormalizedHopfAlgebra k A) (hd2 : H.diamond ^ 2 ≠ 1) (hu : H.unit 1 ≠ 0) :
    H.normalize.mul ((((H.diamond ^ 2)⁻¹ • H.antipode).rTensor A) (H.normalize.comul (H.unit 1))) ≠
      H.normalize.unit (H.normalize.counit (H.unit 1)) := by
  have hd : H.diamond ≠ 0 := H.isUnnormalizedBialg.diamond_ne_zero
  have hnorm := (unnormalizedHopfAlgebra_normalize H).antipode_left (H.unit 1)
  simp only [unnormalizedHopfAlgebra_normalize_diamond, mul_one, one_smul,
    unnormalizedHopfAlgebra_normalize_toAlgCoalgData,
    unnormalizedHopfAlgebra_normalize_antipode] at hnorm
  have hcounit : H.normalize.counit (H.unit 1) = 1 := by
    simp [H.isUnnormalizedBialg.counit_unit, inv_mul_cancel₀ hd]
  intro hEq
  rw [LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, hnorm, hcounit,
    UnnormalizedHopfAlgebra.normalize_unit] at hEq
  have hsub : ((H.diamond ^ 2)⁻¹ - 1) • H.unit 1 = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact hEq
  rcases smul_eq_zero.mp hsub with hscalar | hzero
  · exact hd2 (inv_eq_one.mp (sub_eq_zero.mp hscalar))
  · exact hu hzero

/-- Explicit 1-dimensional `UnnormalizedHopfAlgebra k k` with prescribed nonzero normalization
constant $\lozenge = d$. -/
def scalarUnnormalizedHopf {k : Type*} [Field k] (d : k) (hd : d ≠ 0) :
    UnnormalizedHopfAlgebra k k where
  mul := LinearMap.mul' k k
  unit := LinearMap.id
  comul := d⁻¹ • TensorProduct.mk k k k 1
  counit := d • LinearMap.id
  diamond := d
  antipode := LinearMap.id
  isUnnormalizedBialg :=
    { diamond_ne_zero := hd
      isAlg :=
        { mul_assoc := fun x y z ↦ by simp [_root_.mul_assoc]
          one_mul := fun x ↦ by simp
          mul_one := fun x ↦ by simp }
      isCoalg :=
        { coassoc := by ext; simp [smul_smul]
          counit_left := by
            ext
            simp [LinearMap.rTensor_smul, TensorProduct.smul_tmul', mul_inv_cancel₀ hd]
          counit_right := by
            ext
            simp [LinearMap.lTensor_smul, smul_smul, mul_inv_cancel₀ hd] }
      comul_unit := by simp [smul_smul, mul_inv_cancel₀ hd]
      comul_mul := fun x y ↦ by
        simp only [LinearMap.mul'_apply, LinearMap.smul_apply, TensorProduct.mk_apply,
          ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul,
          TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, one_mul, smul_smul]
        congr 1
        calc
          d⁻¹ = d * d⁻¹ * d⁻¹ := by rw [mul_inv_cancel₀ hd, one_mul]
          _ = d * (d⁻¹ * d⁻¹) := by ring
      counit_unit := by simp
      counit_mul := fun x y ↦ by simp; ring }
  antipode_left x := by
    simp only [LinearMap.smul_apply, TensorProduct.mk_apply, map_smul, LinearMap.rTensor_tmul,
      LinearMap.id_apply, LinearMap.mul'_apply, one_mul, smul_eq_mul]
    calc
      d * d * (d⁻¹ * x) = d * (d * d⁻¹) * x := by ring
      _ = d * x := by rw [mul_inv_cancel₀ hd, mul_one]
  antipode_right x := by
    simp only [LinearMap.smul_apply, TensorProduct.mk_apply, map_smul, LinearMap.lTensor_tmul,
      LinearMap.id_apply, LinearMap.mul'_apply, one_mul, smul_eq_mul]
    calc
      d * d * (d⁻¹ * x) = d * (d * d⁻¹) * x := by ring
      _ = d * x := by rw [mul_inv_cancel₀ hd, mul_one]

/-- Concrete $\mathbb{C}$-counterexample with $\lozenge = \sqrt{2}$ (`zxDiamond`) refuting the
rescaled antipode formula $S' := \lozenge^{-2} S$. -/
theorem antipode_inv_sq_rescaling_counterexample :
    ∃ H : UnnormalizedHopfAlgebra ℂ ℂ,
      H.diamond = zxDiamond ∧
        H.normalize.mul
            ((((H.diamond ^ 2)⁻¹ • H.antipode).rTensor ℂ) (H.normalize.comul (H.unit 1))) ≠
          H.normalize.unit (H.normalize.counit (H.unit 1)) := by
  have hsqrt2 : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hd : zxDiamond ≠ 0 := by
    rw [zxDiamond_def]
    exact Complex.ofReal_ne_zero.mpr hsqrt2
  refine ⟨scalarUnnormalizedHopf zxDiamond hd, rfl, ?_⟩
  refine antipode_inv_sq_rescaling_ne _ ?_ one_ne_zero
  change zxDiamond ^ 2 ≠ 1
  rw [zxDiamond_def, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Rescaling of an `AlgCoalgData k A` structure by a scalar $d \in k$:
$(m, \eta, \Delta, \varepsilon) \mapsto (d m, d^{-1} \eta, d \Delta, d^{-1} \varepsilon)$. -/
def AlgCoalgData.rescale {k A : Type*} [Field k] [AddCommMonoid A] [Module k A]
    (D : AlgCoalgData k A) (d : k) : AlgCoalgData k A where
  mul := d • D.mul
  unit := d⁻¹ • D.unit
  comul := d • D.comul
  counit := d⁻¹ • D.counit

@[simp]
lemma AlgCoalgData.rescale_mul {k A : Type*} [Field k] [AddCommMonoid A] [Module k A]
    (D : AlgCoalgData k A) (d : k) : (D.rescale d).mul = d • D.mul := by rfl

@[simp]
lemma AlgCoalgData.rescale_unit {k A : Type*} [Field k] [AddCommMonoid A] [Module k A]
    (D : AlgCoalgData k A) (d : k) : (D.rescale d).unit = d⁻¹ • D.unit := by rfl

@[simp]
lemma AlgCoalgData.rescale_comul {k A : Type*} [Field k] [AddCommMonoid A] [Module k A]
    (D : AlgCoalgData k A) (d : k) : (D.rescale d).comul = d • D.comul := by rfl

@[simp]
lemma AlgCoalgData.rescale_counit {k A : Type*} [Field k] [AddCommMonoid A] [Module k A]
    (D : AlgCoalgData k A) (d : k) : (D.rescale d).counit = d⁻¹ • D.counit := by rfl

/-- Rescaling an $F$-algebra by any nonzero scalar $d \in k^\times$ preserves the $F$-algebra
axioms. -/
theorem IsFAlgebra.rescale {k A : Type*} [Field k] [AddCommMonoid A] [Module k A]
    {D : AlgCoalgData k A} (hF : IsFAlgebra D) {d : k} (hd : d ≠ 0) :
    IsFAlgebra (D.rescale d) where
  isAlg :=
    { mul_assoc := fun x y z ↦ by
        simp only [AlgCoalgData.rescale_mul, LinearMap.smul_apply, ← TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, map_smul, smul_smul, hF.isAlg.mul_assoc]
      one_mul := fun x ↦ by
        simp only [AlgCoalgData.rescale_mul, AlgCoalgData.rescale_unit, LinearMap.smul_apply,
          ← TensorProduct.smul_tmul', map_smul, smul_smul, inv_mul_cancel₀ hd, one_smul,
          hF.isAlg.one_mul]
      mul_one := fun x ↦ by
        simp only [AlgCoalgData.rescale_mul, AlgCoalgData.rescale_unit, LinearMap.smul_apply,
          TensorProduct.tmul_smul, map_smul, smul_smul, inv_mul_cancel₀ hd, one_smul,
          hF.isAlg.mul_one] }
  isCoalg :=
    { coassoc := by
        ext x
        have hc := congr($(hF.isCoalg.coassoc) x)
        simp only [AlgCoalgData.rescale_comul, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.rTensor_smul, LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul,
          smul_smul] at hc ⊢
        rw [hc]
      counit_left := by
        ext x
        have hl := congr($(hF.isCoalg.counit_left) x)
        simp only [AlgCoalgData.rescale_counit, AlgCoalgData.rescale_comul, LinearMap.coe_comp,
          Function.comp_apply, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, smul_smul,
          mul_inv_cancel₀ hd, one_smul] at hl ⊢
        exact hl
      counit_right := by
        ext x
        have hr := congr($(hF.isCoalg.counit_right) x)
        simp only [AlgCoalgData.rescale_counit, AlgCoalgData.rescale_comul, LinearMap.coe_comp,
          Function.comp_apply, LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul, smul_smul,
          mul_inv_cancel₀ hd, one_smul] at hr ⊢
        exact hr }
  frobenius_left := TensorProduct.ext' fun x y ↦ by
    have hfl := congr($(hF.frobenius_left) (x ⊗ₜ[k] y))
    simp only [AlgCoalgData.rescale_mul, AlgCoalgData.rescale_comul, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_smul, LinearMap.smul_apply,
      ← TensorProduct.smul_tmul', map_smul, smul_smul] at hfl ⊢
    rw [hfl]
  frobenius_right := TensorProduct.ext' fun x y ↦ by
    have hfr := congr($(hF.frobenius_right) (x ⊗ₜ[k] y))
    simp only [AlgCoalgData.rescale_mul, AlgCoalgData.rescale_comul, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_smul, LinearMap.smul_apply,
      TensorProduct.tmul_smul, map_smul, smul_smul] at hfr ⊢
    rw [hfr]

/-- Rescaling only the coalgebra part $(\Delta, \varepsilon) \mapsto (d\Delta, d^{-1}\varepsilon)$
by a nonzero scalar $d \in k^\times$ preserves the $F$-algebra axioms. -/
theorem IsFAlgebra.rescale_comul_counit {k A : Type*} [Field k] [AddCommMonoid A] [Module k A]
    {D : AlgCoalgData k A} (hF : IsFAlgebra D) {d : k} (hd : d ≠ 0) :
    IsFAlgebra
      { mul := D.mul, unit := D.unit, comul := d • D.comul, counit := d⁻¹ • D.counit } where
  isAlg := hF.isAlg
  isCoalg :=
    { coassoc := by
        ext x
        have hc := congr($(hF.isCoalg.coassoc) x)
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_smul,
          LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul, smul_smul] at hc ⊢
        rw [hc]
      counit_left := by
        ext x
        have hl := congr($(hF.isCoalg.counit_left) x)
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_smul,
          LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hd, one_smul] at hl ⊢
        exact hl
      counit_right := by
        ext x
        have hr := congr($(hF.isCoalg.counit_right) x)
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.lTensor_smul,
          LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hd, one_smul] at hr ⊢
        exact hr }
  frobenius_left := TensorProduct.ext' fun x y ↦ by
    have hfl := congr($(hF.frobenius_left) (x ⊗ₜ[k] y))
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul,
      LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul] at hfl ⊢
    rw [hfl]
  frobenius_right := TensorProduct.ext' fun x y ↦ by
    have hfr := congr($(hF.frobenius_right) (x ⊗ₜ[k] y))
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.lTensor_tmul,
      LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul] at hfr ⊢
    rw [hfr]

/-- If an `AlgCoalgData k A` over a field $k$ is simultaneously an $F$-algebra and an
unnormalized bialgebra (same-color compatibility, cf. `QU-comp.tex` §4.2, l. 1459), then its unit
$\eta : k \to A$ is bijective (so $A$ is isomorphic to $k$). -/
theorem isFAlgebra_unit_bijective_of_isUnnormalizedBialgebra {k A : Type*} [Field k]
    [AddCommGroup A] [Module k A] {D : AlgCoalgData k A} {d : k} (hF : IsFAlgebra D)
    (hB : IsUnnormalizedBialgebra D d) : Function.Bijective D.unit := by
  let D' : AlgCoalgData k A :=
    { mul := D.mul, unit := D.unit, comul := d • D.comul, counit := d⁻¹ • D.counit }
  have hF' : IsFAlgebra D' := hF.rescale_comul_counit hB.diamond_ne_zero
  have hB' : IsUnnormalizedBialgebra D' 1 := hB.normalize_comul_counit
  let _ : Fact (IsUnnormalizedBialgebra D' 1) := ⟨hB'⟩
  let _ : Fact (IsAssocUnitalAlg D'.mul D'.unit) := ⟨hF'.isAlg⟩
  let _ : Fact (IsCoassocCounitalCoalg D'.comul D'.counit) := ⟨hF'.isCoalg⟩
  have hFrob : Coalgebra.IsFrobenius k (WithAlgCoalg D') :=
    (isFAlgebra_iff_mathlib_isFrobenius D').mp hF'
  let _ : Coalgebra.IsFrobenius k (WithAlgCoalg D') := hFrob
  have hbij : Function.Bijective (algebraMap k (WithAlgCoalg D')) :=
    Bialgebra.algebraMap_bijective_of_isFrobenius
  have hcomp :
      (D.unit : k → A) = (WithAlgCoalg.linearEquiv D') ∘ algebraMap k (WithAlgCoalg D') :=
    funext fun r ↦ by simp [D']
  rw [hcomp]
  exact (WithAlgCoalg.linearEquiv D').bijective.comp hbij

private lemma map_smul_smul {k A B C D : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]
    [AddCommMonoid B] [Module k B] [AddCommMonoid C] [Module k C] [AddCommMonoid D] [Module k D]
    (d : k) (f : A →ₗ[k] C) (g : B →ₗ[k] D) (t : A ⊗[k] B) :
    TensorProduct.map (d • f) (d • g) t = (d * d) • TensorProduct.map f g t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  | add p q hp hq => rw [map_add, map_add, hp, hq, smul_add]

/-- Every unnormalized $F$-Hopf algebra `(red, green)` with scalar $\lozenge = d$ over a field $k$
normalizes to a genuine ($\lozenge = 1$) $F$-Hopf algebra `(red.rescale d, green)` with unchanged
antipodes $(S_1, S_2)$. -/
theorem IsUnnormalizedFHopfAlgebra.rescaleRed_isFHopfAlgebra {k A : Type*} [Field k]
    [AddCommMonoid A] [Module k A] {red green : AlgCoalgData k A} {d : k} {S₁ S₂ : A →ₗ[k] A}
    (h : IsUnnormalizedFHopfAlgebra red green d S₁ S₂) :
    IsFHopfAlgebra (red.rescale d) green S₁ S₂ := by
  have hd : d ≠ 0 := h.redGreen_isBialg.diamond_ne_zero
  have hRedFAlg : IsFAlgebra (red.rescale d) := h.red_isFAlg.rescale hd
  have hMixEq :
      ({ mul := (mixAlgCoalg green red).mul
         unit := (mixAlgCoalg green red).unit
         comul := d • (mixAlgCoalg green red).comul
         counit := d⁻¹ • (mixAlgCoalg green red).counit } : AlgCoalgData k A) =
        mixAlgCoalg green (red.rescale d) :=
    algCoalgData_ext (by simp) (by simp) (by simp) (by simp)
  refine
    { red_isFAlg := hRedFAlg
      green_isFAlg := h.green_isFAlg
      redGreen_isBialg :=
        { diamond_ne_zero := one_ne_zero
          isAlg := by simpa using hRedFAlg.isAlg
          isCoalg := by simpa using h.green_isFAlg.isCoalg
          comul_unit := by
            have hu : d • green.comul (red.unit 1) = red.unit 1 ⊗ₜ[k] red.unit 1 := by
              simpa using h.redGreen_isBialg.comul_unit
            have hu' := congr((d⁻¹ * d⁻¹) • $hu)
            rw [smul_smul, mul_assoc, inv_mul_cancel₀ hd, mul_one] at hu'
            simp only [mixAlgCoalg_comul, mixAlgCoalg_unit, AlgCoalgData.rescale_unit,
              LinearMap.smul_apply, map_smul, one_smul, hu', TensorProduct.smul_tmul',
              TensorProduct.tmul_smul, smul_smul]
          comul_mul := fun x y ↦ by
            have hm :
                green.comul (red.mul (x ⊗ₜ[k] y)) =
                  d • TensorProduct.map red.mul red.mul
                    (TensorProduct.tensorTensorTensorComm k A A A A
                      (green.comul x ⊗ₜ[k] green.comul y)) := by
              simpa using h.redGreen_isBialg.comul_mul x y
            simp only [mixAlgCoalg_comul, mixAlgCoalg_mul, AlgCoalgData.rescale_mul,
              LinearMap.smul_apply, map_smul, hm, smul_smul, map_smul_smul, one_mul]
          counit_unit := by
            have hc : green.counit (red.unit 1) = d := by
              simpa using h.redGreen_isBialg.counit_unit
            simp [hc, inv_mul_cancel₀ hd]
          counit_mul := fun x y ↦ by simpa using h.redGreen_isBialg.counit_mul x y }
      greenRed_isBialg := hMixEq ▸ h.greenRed_isBialg.normalize_comul_counit
      redGreen_antipode_left := fun x ↦ by
        have hl := congr(d⁻¹ • $(h.redGreen_antipode_left x))
        simp only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hd, one_mul] at hl
        simpa using hl
      redGreen_antipode_right := fun x ↦ by
        have hr := congr(d⁻¹ • $(h.redGreen_antipode_right x))
        simp only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hd, one_mul] at hr
        simpa using hr
      greenRed_antipode_left := fun x ↦ by
        have hl := congr(d⁻¹ • $(h.greenRed_antipode_left x))
        simp only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hd, one_mul] at hl
        simp only [AlgCoalgData.rescale_comul, AlgCoalgData.rescale_counit, LinearMap.smul_apply,
          map_smul]
        exact hl
      greenRed_antipode_right := fun x ↦ by
        have hr := congr(d⁻¹ • $(h.greenRed_antipode_right x))
        simp only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hd, one_mul] at hr
        simp only [AlgCoalgData.rescale_comul, AlgCoalgData.rescale_counit, LinearMap.smul_apply,
          map_smul]
        exact hr }

end Normalization

end Papers.arxiv_2312_14807

end
