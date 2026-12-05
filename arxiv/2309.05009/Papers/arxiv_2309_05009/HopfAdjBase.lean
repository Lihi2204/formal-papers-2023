module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "Dual of the Hopf Algebra
   Consisting of the Adjacency Matrices", arXiv:2309.05009 (v1),
   https://arxiv.org/abs/2309.05009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05009/README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Papers.arxiv_2309_05009.QuotientRefinement

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Adjacency-Matrix Hopf Algebra Carriers, Bases, and Retraction Maps

Provides the base `ℂ`-algebra carriers `HAdj` (`ℋ_adj`, wrapping `MonoidAlgebra ℂ AdjClass`)
and `HAdjExt` (`ℋ_{adj(e)}`, wrapping `MonoidAlgebra ℂ ExtAdjClass`), their basis and universal
property APIs, finite enumeration of admissible partial partitions `SymMat.admFinset`, matrix-level
coproduct sums `SymMat.comulSum` and `ExtSymMat.comulSum`, and the retraction pair `toExtAlgHom` /
`forgetExtAlgHom` used in `HopfAdj.lean`.
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators TensorProduct Pointwise

/-! ### Algebras `HAdj` and `HAdjExt` and connected-generator extensionality -/

/-- The `ℂ`-algebra `ℋ_adj = Span_ℂ(M_adj(+∞, ℕ))` (`main.tex` Eq. (2.13), line 1637), realized as
a wrapper around `MonoidAlgebra ℂ AdjClass` (multiplication is direct sum `⊕`, unit `1` is `{0}`)
to avoid typeclass diamonds with `MonoidAlgebra.instCoalgebra`. -/
@[ext]
structure HAdj : Type where
  /-- Underlying element of `MonoidAlgebra ℂ AdjClass`. -/
  toMonoidAlgebra : MonoidAlgebra ℂ AdjClass

/-- The extended `ℂ`-algebra `ℋ_{adj(e)} = Span_ℂ(M_adj(+∞, ℕ)_{(e)})` (`main.tex` line 1878),
wrapped around `MonoidAlgebra ℂ ExtAdjClass`. -/
@[ext]
structure HAdjExt : Type where
  /-- Underlying element of `MonoidAlgebra ℂ ExtAdjClass`. -/
  toMonoidAlgebra : MonoidAlgebra ℂ ExtAdjClass

private def hadjEquiv : HAdj ≃ MonoidAlgebra ℂ AdjClass where
  toFun := HAdj.toMonoidAlgebra
  invFun := HAdj.mk
  left_inv _ := rfl
  right_inv _ := rfl

private def hadjExtEquiv : HAdjExt ≃ MonoidAlgebra ℂ ExtAdjClass where
  toFun := HAdjExt.toMonoidAlgebra
  invFun := HAdjExt.mk
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instNontrivialHAdj : Nontrivial HAdj := hadjEquiv.nontrivial

noncomputable instance instNontrivialHAdjExt : Nontrivial HAdjExt := hadjExtEquiv.nontrivial

noncomputable instance instCommRingHAdj : CommRing HAdj where
  zero := ⟨0⟩
  add a b := ⟨a.toMonoidAlgebra + b.toMonoidAlgebra⟩
  neg a := ⟨-a.toMonoidAlgebra⟩
  sub a b := ⟨a.toMonoidAlgebra - b.toMonoidAlgebra⟩
  nsmul n a := ⟨n • a.toMonoidAlgebra⟩
  zsmul z a := ⟨z • a.toMonoidAlgebra⟩
  add_assoc _ _ _ := HAdj.ext (add_assoc _ _ _)
  zero_add _ := HAdj.ext (zero_add _)
  add_zero _ := HAdj.ext (add_zero _)
  nsmul_zero _ := HAdj.ext (zero_nsmul _)
  nsmul_succ _ _ := HAdj.ext (succ_nsmul _ _)
  add_comm _ _ := HAdj.ext (add_comm _ _)
  sub_eq_add_neg _ _ := HAdj.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := HAdj.ext (zero_zsmul _)
  zsmul_succ' _ _ := HAdj.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := HAdj.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := HAdj.ext (neg_add_cancel _)
  one := ⟨1⟩
  mul a b := ⟨a.toMonoidAlgebra * b.toMonoidAlgebra⟩
  npow n a := ⟨a.toMonoidAlgebra ^ n⟩
  natCast n := ⟨n⟩
  intCast z := ⟨z⟩
  natCast_zero := HAdj.ext Nat.cast_zero
  natCast_succ n := HAdj.ext (Nat.cast_succ n)
  intCast_ofNat n := HAdj.ext (Int.cast_natCast n)
  intCast_negSucc n := HAdj.ext (Int.cast_negSucc n)
  mul_assoc _ _ _ := HAdj.ext (mul_assoc _ _ _)
  one_mul _ := HAdj.ext (one_mul _)
  mul_one _ := HAdj.ext (mul_one _)
  zero_mul _ := HAdj.ext (zero_mul _)
  mul_zero _ := HAdj.ext (mul_zero _)
  left_distrib _ _ _ := HAdj.ext (mul_add _ _ _)
  right_distrib _ _ _ := HAdj.ext (add_mul _ _ _)
  npow_zero _ := HAdj.ext (pow_zero _)
  npow_succ _ _ := HAdj.ext (pow_succ _ _)
  mul_comm _ _ := HAdj.ext (mul_comm _ _)

noncomputable instance instAlgebraHAdj : Algebra ℂ HAdj where
  smul r a := ⟨r • a.toMonoidAlgebra⟩
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap ℂ (MonoidAlgebra ℂ AdjClass) r⟩
      map_one' := HAdj.ext (map_one _)
      map_mul' := fun x y ↦ HAdj.ext (map_mul (algebraMap ℂ (MonoidAlgebra ℂ AdjClass)) x y)
      map_zero' := HAdj.ext (map_zero _)
      map_add' := fun x y ↦ HAdj.ext (map_add (algebraMap ℂ (MonoidAlgebra ℂ AdjClass)) x y) }
  commutes' _ _ := HAdj.ext (Algebra.commutes _ _)
  smul_def' _ _ := HAdj.ext (Algebra.smul_def _ _)

noncomputable instance instCommRingHAdjExt : CommRing HAdjExt where
  zero := ⟨0⟩
  add a b := ⟨a.toMonoidAlgebra + b.toMonoidAlgebra⟩
  neg a := ⟨-a.toMonoidAlgebra⟩
  sub a b := ⟨a.toMonoidAlgebra - b.toMonoidAlgebra⟩
  nsmul n a := ⟨n • a.toMonoidAlgebra⟩
  zsmul z a := ⟨z • a.toMonoidAlgebra⟩
  add_assoc _ _ _ := HAdjExt.ext (add_assoc _ _ _)
  zero_add _ := HAdjExt.ext (zero_add _)
  add_zero _ := HAdjExt.ext (add_zero _)
  nsmul_zero _ := HAdjExt.ext (zero_nsmul _)
  nsmul_succ _ _ := HAdjExt.ext (succ_nsmul _ _)
  add_comm _ _ := HAdjExt.ext (add_comm _ _)
  sub_eq_add_neg _ _ := HAdjExt.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := HAdjExt.ext (zero_zsmul _)
  zsmul_succ' _ _ := HAdjExt.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := HAdjExt.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := HAdjExt.ext (neg_add_cancel _)
  one := ⟨1⟩
  mul a b := ⟨a.toMonoidAlgebra * b.toMonoidAlgebra⟩
  npow n a := ⟨a.toMonoidAlgebra ^ n⟩
  natCast n := ⟨n⟩
  intCast z := ⟨z⟩
  natCast_zero := HAdjExt.ext Nat.cast_zero
  natCast_succ n := HAdjExt.ext (Nat.cast_succ n)
  intCast_ofNat n := HAdjExt.ext (Int.cast_natCast n)
  intCast_negSucc n := HAdjExt.ext (Int.cast_negSucc n)
  mul_assoc _ _ _ := HAdjExt.ext (mul_assoc _ _ _)
  one_mul _ := HAdjExt.ext (one_mul _)
  mul_one _ := HAdjExt.ext (mul_one _)
  zero_mul _ := HAdjExt.ext (zero_mul _)
  mul_zero _ := HAdjExt.ext (mul_zero _)
  left_distrib _ _ _ := HAdjExt.ext (mul_add _ _ _)
  right_distrib _ _ _ := HAdjExt.ext (add_mul _ _ _)
  npow_zero _ := HAdjExt.ext (pow_zero _)
  npow_succ _ _ := HAdjExt.ext (pow_succ _ _)
  mul_comm _ _ := HAdjExt.ext (mul_comm _ _)

noncomputable instance instAlgebraHAdjExt : Algebra ℂ HAdjExt where
  smul r a := ⟨r • a.toMonoidAlgebra⟩
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap ℂ (MonoidAlgebra ℂ ExtAdjClass) r⟩
      map_one' := HAdjExt.ext (map_one _)
      map_mul' := fun x y ↦ HAdjExt.ext (map_mul (algebraMap ℂ (MonoidAlgebra ℂ ExtAdjClass)) x y)
      map_zero' := HAdjExt.ext (map_zero _)
      map_add' := fun x y ↦ HAdjExt.ext (map_add (algebraMap ℂ (MonoidAlgebra ℂ ExtAdjClass)) x y) }
  commutes' _ _ := HAdjExt.ext (Algebra.commutes _ _)
  smul_def' _ _ := HAdjExt.ext (Algebra.smul_def _ _)

/-- Canonical `ℂ`-algebra isomorphism `HAdj ≃ₐ[ℂ] MonoidAlgebra ℂ AdjClass`. -/
@[expose]
noncomputable def HAdj.algEquivMonoidAlgebra : HAdj ≃ₐ[ℂ] MonoidAlgebra ℂ AdjClass where
  toFun := HAdj.toMonoidAlgebra
  invFun := HAdj.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Canonical `ℂ`-algebra isomorphism `HAdjExt ≃ₐ[ℂ] MonoidAlgebra ℂ ExtAdjClass`. -/
@[expose]
noncomputable def HAdjExt.algEquivMonoidAlgebra : HAdjExt ≃ₐ[ℂ] MonoidAlgebra ℂ ExtAdjClass where
  toFun := HAdjExt.toMonoidAlgebra
  invFun := HAdjExt.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
lemma HAdj.toMonoidAlgebra_zero : (0 : HAdj).toMonoidAlgebra = 0 := by rfl

@[simp]
lemma HAdj.toMonoidAlgebra_one : (1 : HAdj).toMonoidAlgebra = 1 := by rfl

@[simp]
lemma HAdj.toMonoidAlgebra_add (a b : HAdj) :
    (a + b).toMonoidAlgebra = a.toMonoidAlgebra + b.toMonoidAlgebra := by rfl

@[simp]
lemma HAdj.toMonoidAlgebra_mul (a b : HAdj) :
    (a * b).toMonoidAlgebra = a.toMonoidAlgebra * b.toMonoidAlgebra := by rfl

@[simp]
lemma HAdj.toMonoidAlgebra_smul (r : ℂ) (a : HAdj) :
    (r • a).toMonoidAlgebra = r • a.toMonoidAlgebra := by rfl

@[simp]
lemma HAdj.algEquivMonoidAlgebra_apply (a : HAdj) :
    HAdj.algEquivMonoidAlgebra a = a.toMonoidAlgebra := by rfl

@[simp]
lemma HAdj.algEquivMonoidAlgebra_symm_apply (a : MonoidAlgebra ℂ AdjClass) :
    HAdj.algEquivMonoidAlgebra.symm a = ⟨a⟩ := by rfl

@[simp]
lemma HAdjExt.toMonoidAlgebra_zero : (0 : HAdjExt).toMonoidAlgebra = 0 := by rfl

@[simp]
lemma HAdjExt.toMonoidAlgebra_one : (1 : HAdjExt).toMonoidAlgebra = 1 := by rfl

@[simp]
lemma HAdjExt.toMonoidAlgebra_add (a b : HAdjExt) :
    (a + b).toMonoidAlgebra = a.toMonoidAlgebra + b.toMonoidAlgebra := by rfl

@[simp]
lemma HAdjExt.toMonoidAlgebra_mul (a b : HAdjExt) :
    (a * b).toMonoidAlgebra = a.toMonoidAlgebra * b.toMonoidAlgebra := by rfl

@[simp]
lemma HAdjExt.toMonoidAlgebra_smul (r : ℂ) (a : HAdjExt) :
    (r • a).toMonoidAlgebra = r • a.toMonoidAlgebra := by rfl

@[simp]
lemma HAdjExt.algEquivMonoidAlgebra_apply (a : HAdjExt) :
    HAdjExt.algEquivMonoidAlgebra a = a.toMonoidAlgebra := by rfl

@[simp]
lemma HAdjExt.algEquivMonoidAlgebra_symm_apply (a : MonoidAlgebra ℂ ExtAdjClass) :
    HAdjExt.algEquivMonoidAlgebra.symm a = ⟨a⟩ := by rfl

/-- Singleton basis element `c • {x}` in `HAdj`. -/
@[expose]
noncomputable def HAdj.single (x : AdjClass) (c : ℂ) : HAdj :=
  ⟨MonoidAlgebra.single x c⟩

/-- Coefficient function `AdjClass →₀ ℂ` of an element of `HAdj`. -/
@[expose]
noncomputable def HAdj.coeff (y : HAdj) : AdjClass →₀ ℂ :=
  y.toMonoidAlgebra.coeff

/-- Finite support of `y : HAdj` in `AdjClass`. -/
@[expose]
noncomputable def HAdj.support (y : HAdj) : Finset AdjClass :=
  y.coeff.support

/-- `HAdj.coeff` as a `ℂ`-linear equivalence `HAdj ≃ₗ[ℂ] (AdjClass →₀ ℂ)`. -/
@[expose]
noncomputable def HAdj.coeffLinearEquiv : HAdj ≃ₗ[ℂ] (AdjClass →₀ ℂ) :=
  HAdj.algEquivMonoidAlgebra.toLinearEquiv.trans (MonoidAlgebra.coeffLinearEquiv ℂ)

@[simp]
lemma HAdj.coeffLinearEquiv_apply (y : HAdj) : HAdj.coeffLinearEquiv y = y.coeff := by rfl

@[simp]
lemma HAdj.toMonoidAlgebra_single (x : AdjClass) (c : ℂ) :
    (HAdj.single x c).toMonoidAlgebra = MonoidAlgebra.single x c := by rfl

@[simp]
lemma HAdj.coeff_single (x : AdjClass) (c : ℂ) :
    (HAdj.single x c).coeff = Finsupp.single x c := by rfl

@[simp]
lemma HAdj.coeff_zero : (0 : HAdj).coeff = 0 := by rfl

@[simp]
lemma HAdj.coeff_add (a b : HAdj) : (a + b).coeff = a.coeff + b.coeff := by rfl

@[simp]
lemma HAdj.coeff_smul (r : ℂ) (a : HAdj) : (r • a).coeff = r • a.coeff := by rfl

@[simp]
lemma HAdj.coeff_sum {ι : Type*} (s : Finset ι) (f : ι → HAdj) :
    (∑ i ∈ s, f i).coeff = ∑ i ∈ s, (f i).coeff :=
  map_sum HAdj.coeffLinearEquiv f s

lemma HAdj.coeff_injective : Function.Injective HAdj.coeff :=
  fun _ _ h ↦ HAdj.ext (MonoidAlgebra.coeff_injective h)

lemma HAdj.coeff_ext {y₁ y₂ : HAdj} (h : ∀ x : AdjClass, y₁.coeff x = y₂.coeff x) : y₁ = y₂ :=
  HAdj.coeff_injective (Finsupp.ext h)

lemma HAdj.one_def : (1 : HAdj) = HAdj.single (1 : AdjClass) (1 : ℂ) :=
  HAdj.ext MonoidAlgebra.one_def

@[simp]
lemma HAdj.single_one_one : HAdj.single (1 : AdjClass) (1 : ℂ) = 1 :=
  HAdj.one_def.symm

@[simp]
lemma HAdj.single_zero (x : AdjClass) : HAdj.single x 0 = 0 :=
  HAdj.ext (MonoidAlgebra.single_zero x)

@[simp]
lemma HAdj.single_add (x : AdjClass) (c₁ c₂ : ℂ) :
    HAdj.single x (c₁ + c₂) = HAdj.single x c₁ + HAdj.single x c₂ :=
  HAdj.ext (MonoidAlgebra.single_add x c₁ c₂)

@[simp]
lemma HAdj.smul_single (r c : ℂ) (x : AdjClass) :
    r • HAdj.single x c = HAdj.single x (r * c) :=
  HAdj.ext ((MonoidAlgebra.smul_single r x c).trans (by rw [smul_eq_mul]; rfl))

@[simp]
lemma HAdj.single_mul_single (x y : AdjClass) (c₁ c₂ : ℂ) :
    HAdj.single x c₁ * HAdj.single y c₂ = HAdj.single (x * y) (c₁ * c₂) :=
  HAdj.ext (MonoidAlgebra.single_mul_single x y c₁ c₂)

lemma HAdj.support_single_subset {x : AdjClass} {c : ℂ} : (HAdj.single x c).support ⊆ {x} :=
  Finsupp.support_single_subset

lemma HAdj.sum_single (y : HAdj) : (∑ x ∈ y.support, y.coeff x • HAdj.single x 1) = y := by
  apply HAdj.coeff_ext
  intro z
  rw [HAdj.coeff_sum]
  change (∑ x ∈ y.coeff.support, y.coeff x • Finsupp.single x (1 : ℂ)) z = y.coeff z
  have hsing : ∀ x : AdjClass, y.coeff x • Finsupp.single x (1 : ℂ) =
      Finsupp.single x (y.coeff x) := fun x ↦ by ext w; simp
  simp_rw [hsing]
  exact congrArg (fun f : AdjClass →₀ ℂ ↦ f z) (Finsupp.sum_single y.coeff)

/-- Universal property of `HAdj`: lifting a monoid hom `AdjClass →* B` to `HAdj →ₐ[ℂ] B`. -/
@[expose]
noncomputable def HAdj.lift (B : Type*) [Semiring B] [Algebra ℂ B] :
    (AdjClass →* B) ≃ (HAdj →ₐ[ℂ] B) where
  toFun f := (MonoidAlgebra.lift ℂ B AdjClass f).comp HAdj.algEquivMonoidAlgebra.toAlgHom
  invFun φ := (MonoidAlgebra.lift ℂ B AdjClass).symm
    (φ.comp HAdj.algEquivMonoidAlgebra.symm.toAlgHom)
  left_inv f := by ext x; simp
  right_inv φ := AlgHom.ext fun y ↦ by
    exact AlgHom.congr_fun ((MonoidAlgebra.lift ℂ B AdjClass).apply_symm_apply
      (φ.comp HAdj.algEquivMonoidAlgebra.symm.toAlgHom)) y.toMonoidAlgebra

@[simp]
lemma HAdj.lift_single {B : Type*} [Semiring B] [Algebra ℂ B] (f : AdjClass →* B)
    (x : AdjClass) (c : ℂ) : HAdj.lift B f (HAdj.single x c) = c • f x := by
  simp [HAdj.lift]

@[simp]
lemma HAdj.lift_symm_apply {B : Type*} [Semiring B] [Algebra ℂ B] (φ : HAdj →ₐ[ℂ] B)
    (x : AdjClass) : (HAdj.lift B).symm φ x = φ (HAdj.single x 1) := by
  simp [HAdj.lift, HAdj.single]

lemma HAdj.algHom_ext {B : Type*} [Semiring B] [Algebra ℂ B] {φ₁ φ₂ : HAdj →ₐ[ℂ] B}
    (h : ∀ x : AdjClass, φ₁ (HAdj.single x 1) = φ₂ (HAdj.single x 1)) : φ₁ = φ₂ :=
  (HAdj.lift B).symm.injective (MonoidHom.ext fun x ↦ by simpa using h x)

/-- Singleton basis element `c • {(x)}` in `HAdjExt`. -/
@[expose]
noncomputable def HAdjExt.single (x : ExtAdjClass) (c : ℂ) : HAdjExt :=
  ⟨MonoidAlgebra.single x c⟩

/-- Coefficient function `ExtAdjClass →₀ ℂ` of an element of `HAdjExt`. -/
@[expose]
noncomputable def HAdjExt.coeff (y : HAdjExt) : ExtAdjClass →₀ ℂ :=
  y.toMonoidAlgebra.coeff

/-- Finite support of `y : HAdjExt` in `ExtAdjClass`. -/
@[expose]
noncomputable def HAdjExt.support (y : HAdjExt) : Finset ExtAdjClass :=
  y.coeff.support

/-- `HAdjExt.coeff` as a `ℂ`-linear equivalence `HAdjExt ≃ₗ[ℂ] (ExtAdjClass →₀ ℂ)`. -/
@[expose]
noncomputable def HAdjExt.coeffLinearEquiv : HAdjExt ≃ₗ[ℂ] (ExtAdjClass →₀ ℂ) :=
  HAdjExt.algEquivMonoidAlgebra.toLinearEquiv.trans (MonoidAlgebra.coeffLinearEquiv ℂ)

@[simp]
lemma HAdjExt.coeffLinearEquiv_apply (y : HAdjExt) : HAdjExt.coeffLinearEquiv y = y.coeff := by rfl

@[simp]
lemma HAdjExt.toMonoidAlgebra_single (x : ExtAdjClass) (c : ℂ) :
    (HAdjExt.single x c).toMonoidAlgebra = MonoidAlgebra.single x c := by rfl

@[simp]
lemma HAdjExt.coeff_single (x : ExtAdjClass) (c : ℂ) :
    (HAdjExt.single x c).coeff = Finsupp.single x c := by rfl

@[simp]
lemma HAdjExt.coeff_zero : (0 : HAdjExt).coeff = 0 := by rfl

@[simp]
lemma HAdjExt.coeff_add (a b : HAdjExt) : (a + b).coeff = a.coeff + b.coeff := by rfl

@[simp]
lemma HAdjExt.coeff_smul (r : ℂ) (a : HAdjExt) : (r • a).coeff = r • a.coeff := by rfl

@[simp]
lemma HAdjExt.coeff_sum {ι : Type*} (s : Finset ι) (f : ι → HAdjExt) :
    (∑ i ∈ s, f i).coeff = ∑ i ∈ s, (f i).coeff :=
  map_sum HAdjExt.coeffLinearEquiv f s

lemma HAdjExt.coeff_injective : Function.Injective HAdjExt.coeff :=
  fun _ _ h ↦ HAdjExt.ext (MonoidAlgebra.coeff_injective h)

lemma HAdjExt.coeff_ext {y₁ y₂ : HAdjExt} (h : ∀ x : ExtAdjClass, y₁.coeff x = y₂.coeff x) :
    y₁ = y₂ :=
  HAdjExt.coeff_injective (Finsupp.ext h)

lemma HAdjExt.one_def : (1 : HAdjExt) = HAdjExt.single (1 : ExtAdjClass) (1 : ℂ) :=
  HAdjExt.ext MonoidAlgebra.one_def

@[simp]
lemma HAdjExt.single_one_one : HAdjExt.single (1 : ExtAdjClass) (1 : ℂ) = 1 :=
  HAdjExt.one_def.symm

@[simp]
lemma HAdjExt.single_zero (x : ExtAdjClass) : HAdjExt.single x 0 = 0 :=
  HAdjExt.ext (MonoidAlgebra.single_zero x)

@[simp]
lemma HAdjExt.single_add (x : ExtAdjClass) (c₁ c₂ : ℂ) :
    HAdjExt.single x (c₁ + c₂) = HAdjExt.single x c₁ + HAdjExt.single x c₂ :=
  HAdjExt.ext (MonoidAlgebra.single_add x c₁ c₂)

@[simp]
lemma HAdjExt.smul_single (r c : ℂ) (x : ExtAdjClass) :
    r • HAdjExt.single x c = HAdjExt.single x (r * c) :=
  HAdjExt.ext ((MonoidAlgebra.smul_single r x c).trans (by rw [smul_eq_mul]; rfl))

@[simp]
lemma HAdjExt.single_mul_single (x y : ExtAdjClass) (c₁ c₂ : ℂ) :
    HAdjExt.single x c₁ * HAdjExt.single y c₂ = HAdjExt.single (x * y) (c₁ * c₂) :=
  HAdjExt.ext (MonoidAlgebra.single_mul_single x y c₁ c₂)

lemma HAdjExt.support_single_subset {x : ExtAdjClass} {c : ℂ} :
    (HAdjExt.single x c).support ⊆ {x} :=
  Finsupp.support_single_subset

lemma HAdjExt.sum_single (y : HAdjExt) :
    (∑ x ∈ y.support, y.coeff x • HAdjExt.single x 1) = y := by
  apply HAdjExt.coeff_ext
  intro z
  rw [HAdjExt.coeff_sum]
  change (∑ x ∈ y.coeff.support, y.coeff x • Finsupp.single x (1 : ℂ)) z = y.coeff z
  have hsing : ∀ x : ExtAdjClass, y.coeff x • Finsupp.single x (1 : ℂ) =
      Finsupp.single x (y.coeff x) := fun x ↦ by ext w; simp
  simp_rw [hsing]
  exact congrArg (fun f : ExtAdjClass →₀ ℂ ↦ f z) (Finsupp.sum_single y.coeff)

/-- Universal property of `HAdjExt`: lifting a monoid hom `ExtAdjClass →* B` to
`HAdjExt →ₐ[ℂ] B`. -/
@[expose]
noncomputable def HAdjExt.lift (B : Type*) [Semiring B] [Algebra ℂ B] :
    (ExtAdjClass →* B) ≃ (HAdjExt →ₐ[ℂ] B) where
  toFun f := (MonoidAlgebra.lift ℂ B ExtAdjClass f).comp HAdjExt.algEquivMonoidAlgebra.toAlgHom
  invFun φ := (MonoidAlgebra.lift ℂ B ExtAdjClass).symm
    (φ.comp HAdjExt.algEquivMonoidAlgebra.symm.toAlgHom)
  left_inv f := by ext x; simp
  right_inv φ := AlgHom.ext fun y ↦ by
    exact AlgHom.congr_fun ((MonoidAlgebra.lift ℂ B ExtAdjClass).apply_symm_apply
      (φ.comp HAdjExt.algEquivMonoidAlgebra.symm.toAlgHom)) y.toMonoidAlgebra

@[simp]
lemma HAdjExt.lift_single {B : Type*} [Semiring B] [Algebra ℂ B] (f : ExtAdjClass →* B)
    (x : ExtAdjClass) (c : ℂ) : HAdjExt.lift B f (HAdjExt.single x c) = c • f x := by
  simp [HAdjExt.lift]

@[simp]
lemma HAdjExt.lift_symm_apply {B : Type*} [Semiring B] [Algebra ℂ B] (φ : HAdjExt →ₐ[ℂ] B)
    (x : ExtAdjClass) : (HAdjExt.lift B).symm φ x = φ (HAdjExt.single x 1) := by
  simp [HAdjExt.lift, HAdjExt.single]

lemma HAdjExt.algHom_ext {B : Type*} [Semiring B] [Algebra ℂ B] {φ₁ φ₂ : HAdjExt →ₐ[ℂ] B}
    (h : ∀ x : ExtAdjClass, φ₁ (HAdjExt.single x 1) = φ₂ (HAdjExt.single x 1)) : φ₁ = φ₂ :=
  (HAdjExt.lift B).symm.injective (MonoidHom.ext fun x ↦ by simpa using h x)

/-- Canonical `ℂ`-linear basis `{M}` of `HAdj` indexed by `AdjClass`. -/
noncomputable def hadjBasis : Module.Basis AdjClass ℂ HAdj :=
  (MonoidAlgebra.basis AdjClass ℂ).map HAdj.algEquivMonoidAlgebra.symm.toLinearEquiv

@[simp]
lemma hadjBasis_apply (x : AdjClass) : hadjBasis x = HAdj.single x 1 := by
  simp [hadjBasis, HAdj.single]

/-- Two `ℂ`-linear maps out of `HAdj` agree if they agree on all basis elements `{x}`. -/
lemma hadj_linearMap_ext {M : Type*} [AddCommMonoid M] [Module ℂ M] {f g : HAdj →ₗ[ℂ] M}
    (h : ∀ x : AdjClass, f (HAdj.single x 1) = g (HAdj.single x 1)) : f = g :=
  hadjBasis.ext fun x ↦ by simpa [hadjBasis_apply] using h x

/-- Canonical `ℂ`-linear basis `{(M, b)}` of `HAdjExt` indexed by `ExtAdjClass`. -/
noncomputable def hadjExtBasis : Module.Basis ExtAdjClass ℂ HAdjExt :=
  (MonoidAlgebra.basis ExtAdjClass ℂ).map HAdjExt.algEquivMonoidAlgebra.symm.toLinearEquiv

@[simp]
lemma hadjExtBasis_apply (x : ExtAdjClass) : hadjExtBasis x = HAdjExt.single x 1 := by
  simp [hadjExtBasis, HAdjExt.single]

/-- Two `ℂ`-linear maps out of `HAdjExt` agree if they agree on all basis elements `{x}`. -/
lemma hadjExt_linearMap_ext {M : Type*} [AddCommMonoid M] [Module ℂ M] {f g : HAdjExt →ₗ[ℂ] M}
    (h : ∀ x : ExtAdjClass, f (HAdjExt.single x 1) = g (HAdjExt.single x 1)) : f = g :=
  hadjExtBasis.ext fun x ↦ by simpa [hadjExtBasis_apply] using h x

/-- Two monoid homomorphisms out of `AdjClass` agree if they agree on all connected classes. -/
lemma adjClass_monoidHom_ext_of_isConn {M : Type*} [Monoid M] {f g : AdjClass →* M}
    (h : ∀ x : AdjClass, x.IsConn → f x = g x) : f = g := by
  let S : Submonoid AdjClass :=
    { carrier := {x | f x = g x}
      one_mem' := f.map_one.trans g.map_one.symm
      mul_mem' := fun ha hb ↦ by change f _ = g _; rw [map_mul, map_mul, ha, hb] }
  have hle : (⊤ : Submonoid AdjClass) ≤ S := by
    rw [← cor_2_2_closure_connClass, Submonoid.closure_le]; exact fun x hx ↦ h x hx
  ext x; exact hle trivial

/-- Two `ℂ`-algebra homomorphisms out of `HAdj` agree if they agree on connected basis classes. -/
lemma hadj_algHom_ext_of_isConn {B : Type*} [Semiring B] [Algebra ℂ B] {φ₁ φ₂ : HAdj →ₐ[ℂ] B}
    (h : ∀ x : AdjClass, x.IsConn →
      φ₁ (HAdj.single x 1) = φ₂ (HAdj.single x 1)) : φ₁ = φ₂ :=
  (HAdj.lift B).symm.injective
    (adjClass_monoidHom_ext_of_isConn fun x hx ↦ by simpa using h x hx)

/-- Two monoid homomorphisms out of `ExtAdjClass` agree if they agree on connected classes. -/
lemma extAdjClass_monoidHom_ext_of_isConn {M : Type*} [Monoid M] {f g : ExtAdjClass →* M}
    (h : ∀ x : ExtAdjClass, x.IsConn → f x = g x) : f = g := by
  let S : Submonoid ExtAdjClass :=
    { carrier := {x | f x = g x}
      one_mem' := f.map_one.trans g.map_one.symm
      mul_mem' := fun ha hb ↦ by change f _ = g _; rw [map_mul, map_mul, ha, hb] }
  have hle : (⊤ : Submonoid ExtAdjClass) ≤ S := by
    rw [← cor_2_2_ext_closure_isConn, Submonoid.closure_le]; exact fun x hx ↦ h x hx
  ext x; exact hle trivial

/-- Two `ℂ`-algebra homomorphisms out of `HAdjExt` agree if they agree on connected classes. -/
lemma hadjExt_algHom_ext_of_isConn {B : Type*} [Semiring B] [Algebra ℂ B]
    {φ₁ φ₂ : HAdjExt →ₐ[ℂ] B}
    (h : ∀ x : ExtAdjClass, x.IsConn →
      φ₁ (HAdjExt.single x 1) = φ₂ (HAdjExt.single x 1)) : φ₁ = φ₂ :=
  (HAdjExt.lift B).symm.injective
    (extAdjClass_monoidHom_ext_of_isConn fun x hx ↦ by simpa using h x hx)

/-! ### Finite enumeration of `PartialPartition` and admissible families `admFinset` -/

/-- The empty partial partition `∅ ∈ part(I)` with no blocks. -/
def PartialPartition.empty {V : Type*} [DecidableEq V] (I : Finset V) : PartialPartition I where
  parts := ∅
  subset_base _ h := (Finset.notMem_empty _ h).elim
  nonempty_of_mem _ h := (Finset.notMem_empty _ h).elim
  pairwiseDisjoint _ h := (Finset.notMem_empty _ h).elim

@[simp]
lemma PartialPartition.empty_parts {V : Type*} [DecidableEq V] (I : Finset V) :
    (PartialPartition.empty I).parts = ∅ := by rfl

@[simp]
lemma PartialPartition.empty_support {V : Type*} [DecidableEq V] (I : Finset V) :
    (PartialPartition.empty I).support = ∅ := by
  ext x; simp [PartialPartition.mem_support_iff]

instance PartialPartition.instDecidableEq {V : Type*} [DecidableEq V] {I : Finset V} :
    DecidableEq (PartialPartition I) := fun P Q ↦
  decidable_of_iff (P.parts = Q.parts) PartialPartition.ext_iff.symm

/-- Complete `Finset` of all partial partitions of `I : Finset V`. -/
def PartialPartition.allFinset {V : Type*} [DecidableEq V] (I : Finset V) :
    Finset (PartialPartition I) :=
  (I.powerset.powerset.filter fun ps ↦
      (∀ B ∈ ps, B ⊆ I) ∧ (∀ B ∈ ps, B.Nonempty) ∧
        ∀ B₁ ∈ ps, ∀ B₂ ∈ ps, B₁ ≠ B₂ → Disjoint B₁ B₂).attach.image
    fun ps ↦
      let h := (Finset.mem_filter.mp ps.2).2
      ⟨ps.1, h.1, h.2.1, fun _ h₁ _ h₂ hne ↦ h.2.2 _ h₁ _ h₂ hne⟩

@[simp]
lemma PartialPartition.mem_allFinset {V : Type*} [DecidableEq V] (I : Finset V)
    (P : PartialPartition I) : P ∈ PartialPartition.allFinset I := by
  rw [PartialPartition.allFinset, Finset.mem_image]
  exact ⟨⟨P.parts, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun B hB ↦
      Finset.mem_powerset.mpr (P.subset_base B hB), P.subset_base, P.nonempty_of_mem,
      fun B₁ h₁ B₂ h₂ hne ↦ P.pairwiseDisjoint h₁ h₂ hne⟩⟩,
    Finset.mem_attach _ _, PartialPartition.ext rfl⟩

instance PartialPartition.instFintype {V : Type*} [DecidableEq V] (I : Finset V) :
    Fintype (PartialPartition I) :=
  ⟨PartialPartition.allFinset I, PartialPartition.mem_allFinset I⟩

/-- Finite set `Adm(M)` of admissible partial partitions of `V` whose blocks induce connected
submatrices of `M` (`main.tex` Def. 2.4). -/
noncomputable def SymMat.admFinset {V : Type*} [Fintype V] [DecidableEq V] (M : SymMat V) :
    Finset (PartialPartition (Finset.univ : Finset V)) :=
  @Finset.filter _ M.IsAdm (Classical.decPred M.IsAdm) (PartialPartition.allFinset Finset.univ)

@[simp]
lemma SymMat.mem_admFinset_iff {V : Type*} [Fintype V] [DecidableEq V] {M : SymMat V}
    {P : PartialPartition (Finset.univ : Finset V)} : P ∈ M.admFinset ↔ M.IsAdm P := by
  unfold SymMat.admFinset; rw [@Finset.mem_filter _ M.IsAdm (Classical.decPred M.IsAdm)]; simp

/-! ### Admissible block products and contractions on `SymMat` and `ExtSymMat` -/

private lemma contractAdm_eq_submat {V : Type*} [Fintype V] [DecidableEq V] (M : SymMat V)
    (P : PartialPartition (Finset.univ : Finset V)) :
    M.contractAdm P = (M.contractBlocks P).submat (M.activeVerts P) := by
  ext z w; exact M.contractAdm_mat P z w

lemma ExtSymMat.contractBlocks_submat_activeVerts_noIsolated {V : Type*} [Fintype V]
    [DecidableEq V] (E : ExtSymMat V) (P : PartialPartition (Finset.univ : Finset V)) :
    ((E.contractBlocks P).submat (E.mat.activeVerts P)).mat.NoIsolated := by
  change ((E.contractBlocks P).mat.submat (E.mat.activeVerts P)).NoIsolated
  rw [ExtSymMat.contractBlocks_mat, ← contractAdm_eq_submat]; exact E.mat.contractAdm_noIsolated P

/-- Class of `(M, b) // P` in `ExtAdjClass` obtained by restricting `(M, b) / P` to active
vertices. -/
noncomputable def ExtSymMat.contractAdmClass {V : Type*} [Fintype V] [DecidableEq V]
    (E : ExtSymMat V) (P : PartialPartition (Finset.univ : Finset V)) : ExtAdjClass :=
  ExtAdjClass.ofExtSymMat ((E.contractBlocks P).submat (E.mat.activeVerts P))
    (E.contractBlocks_submat_activeVerts_noIsolated P)

lemma ExtSymMat.contractAdmClass_def {V : Type*} [Fintype V] [DecidableEq V]
    (E : ExtSymMat V) (P : PartialPartition (Finset.univ : Finset V)) :
    E.contractAdmClass P =
      ExtAdjClass.ofExtSymMat ((E.contractBlocks P).submat (E.mat.activeVerts P))
        (E.contractBlocks_submat_activeVerts_noIsolated P) := by rfl

/-- Product of extended block classes `∏_{B ∈ P} {(M_B, b_B)}` in `ExtAdjClass`. -/
noncomputable def ExtSymMat.admBlocksClass {V : Type*} [Fintype V] [DecidableEq V]
    (E : ExtSymMat V) (P : PartialPartition (Finset.univ : Finset V)) (hP : E.mat.IsAdm P) :
    ExtAdjClass :=
  ∏ B : P.parts,
    ExtAdjClass.ofExtSymMat (E.submat B.1) ((SymMat.isAdm_iff E.mat P).mp hP B.1 B.2).noIsolated

lemma ExtSymMat.admBlocksClass_def {V : Type*} [Fintype V] [DecidableEq V]
    (E : ExtSymMat V) (P : PartialPartition (Finset.univ : Finset V)) (hP : E.mat.IsAdm P) :
    E.admBlocksClass P hP =
      ∏ B : P.parts, ExtAdjClass.ofExtSymMat (E.submat B.1)
        ((SymMat.isAdm_iff E.mat P).mp hP B.1 B.2).noIsolated := by rfl

/-- Matrix-level admissible-block coproduct sum in `HAdjExt ⊗[ℂ] HAdjExt`. -/
noncomputable def ExtSymMat.comulSum {V : Type*} [Fintype V] [DecidableEq V]
    (E : ExtSymMat V) : HAdjExt ⊗[ℂ] HAdjExt :=
  ∑ P ∈ E.mat.admFinset.attach,
    HAdjExt.single (E.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2)) 1 ⊗ₜ[ℂ]
      HAdjExt.single (E.contractAdmClass P.1) 1

lemma ExtSymMat.comulSum_def {V : Type*} [Fintype V] [DecidableEq V] (E : ExtSymMat V) :
    E.comulSum =
      ∑ P ∈ E.mat.admFinset.attach,
        HAdjExt.single (E.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2)) 1 ⊗ₜ[ℂ]
          HAdjExt.single (E.contractAdmClass P.1) 1 := by rfl

/-- Class of `M // P` in `AdjClass`. -/
noncomputable def SymMat.admQuotClass {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V)) : AdjClass :=
  AdjClass.ofSymMat (M.contractAdm P) (M.contractAdm_noIsolated P)

lemma SymMat.admQuotClass_def {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V)) :
    M.admQuotClass P = AdjClass.ofSymMat (M.contractAdm P) (M.contractAdm_noIsolated P) := by rfl

/-- Product of block classes `∏_{B ∈ P} {M_B}` in `AdjClass`. -/
noncomputable def SymMat.admBlocksClass {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V)) (hP : M.IsAdm P) : AdjClass :=
  ∏ B : P.parts, AdjClass.ofSymMat (M.submat B.1) ((SymMat.isAdm_iff M P).mp hP B.1 B.2).noIsolated

lemma SymMat.admBlocksClass_def {V : Type*} [Fintype V] [DecidableEq V]
    (M : SymMat V) (P : PartialPartition (Finset.univ : Finset V)) (hP : M.IsAdm P) :
    M.admBlocksClass P hP =
      ∏ B : P.parts,
        AdjClass.ofSymMat (M.submat B.1) ((SymMat.isAdm_iff M P).mp hP B.1 B.2).noIsolated := by rfl

/-- Matrix-level admissible-block coproduct sum in `HAdj ⊗[ℂ] HAdj` (`main.tex` Def. 2.4). -/
noncomputable def SymMat.comulSum {V : Type*} [Fintype V] [DecidableEq V] (M : SymMat V) :
    HAdj ⊗[ℂ] HAdj :=
  ∑ P ∈ M.admFinset.attach,
    HAdj.single (M.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2)) 1 ⊗ₜ[ℂ]
      HAdj.single (M.admQuotClass P.1) 1

lemma SymMat.comulSum_def {V : Type*} [Fintype V] [DecidableEq V] (M : SymMat V) :
    M.comulSum =
      ∑ P ∈ M.admFinset.attach,
        HAdj.single (M.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2)) 1 ⊗ₜ[ℂ]
          HAdj.single (M.admQuotClass P.1) 1 := by rfl

/-! ### Retraction between `AdjClass` / `HAdj` and `ExtAdjClass` / `HAdjExt` -/

/-- Zero-external-vector embedding `M ↦ (M, 0)` from `SymMat V` to `ExtSymMat V`. -/
abbrev SymMat.toZeroExt {V : Type*} (M : SymMat V) : ExtSymMat V :=
  ⟨M, fun _ ↦ 0⟩

private noncomputable def toExtFn (x : AdjClass) : ExtAdjClass :=
  let h := AdjClass.exists_rep x
  ExtAdjClass.ofExtSymMat h.choose_spec.choose.toZeroExt h.choose_spec.choose_spec.choose

private lemma toExtFn_ofSymMat {V : Type*} [Fintype V] (M : SymMat V) (hM : M.NoIsolated) :
    toExtFn (AdjClass.ofSymMat M hM) = ExtAdjClass.ofExtSymMat M.toZeroExt hM := by
  let h := AdjClass.exists_rep (AdjClass.ofSymMat M hM)
  obtain ⟨e⟩ := AdjClass.ofSymMat_eq_iff.mp h.choose_spec.choose_spec.choose_spec.symm
  exact ExtAdjClass.ofExtSymMat_eq_iff.mpr ⟨{ toMatrixIso := e, map_extVec := fun _ ↦ rfl }⟩

/-- Monoid embedding `AdjClass →* ExtAdjClass` equipping `{M}` with zero external lines. -/
noncomputable def AdjClass.toExtMonoidHom : AdjClass →* ExtAdjClass where
  toFun := toExtFn
  map_one' := by
    rw [AdjClass.one_eq_ofSymMat_zero, toExtFn_ofSymMat]; exact ExtAdjClass.ofExtSymMat_empty _ _
  map_mul' a b := by
    obtain ⟨_, M₁, h₁, rfl⟩ := AdjClass.exists_rep a
    obtain ⟨_, M₂, h₂, rfl⟩ := AdjClass.exists_rep b
    rw [← AdjClass.ofSymMat_sum, toExtFn_ofSymMat, toExtFn_ofSymMat, toExtFn_ofSymMat,
      ← ExtAdjClass.ofExtSymMat_sum, ExtAdjClass.ofExtSymMat_eq_iff]
    exact ⟨{ toMatrixIso := MatrixIso.refl (M₁.sum M₂)
             map_extVec := fun z ↦ by cases z <;> simp }⟩

@[simp]
lemma AdjClass.toExtMonoidHom_ofSymMat {V : Type*} [Fintype V] (M : SymMat V)
    (hM : M.NoIsolated) :
    AdjClass.toExtMonoidHom (AdjClass.ofSymMat M hM) = ExtAdjClass.ofExtSymMat M.toZeroExt hM :=
  toExtFn_ofSymMat M hM

private noncomputable def forgetExtFn (x : ExtAdjClass) : AdjClass :=
  let h := ExtAdjClass.exists_rep x
  AdjClass.ofSymMat h.choose_spec.choose.mat h.choose_spec.choose_spec.choose

private lemma forgetExtFn_ofExtSymMat {V : Type*} [Fintype V] (E : ExtSymMat V)
    (hE : E.mat.NoIsolated) :
    forgetExtFn (ExtAdjClass.ofExtSymMat E hE) = AdjClass.ofSymMat E.mat hE := by
  let h := ExtAdjClass.exists_rep (ExtAdjClass.ofExtSymMat E hE)
  obtain ⟨e⟩ := ExtAdjClass.ofExtSymMat_eq_iff.mp h.choose_spec.choose_spec.choose_spec.symm
  exact AdjClass.ofSymMat_eq_iff.mpr ⟨e.toMatrixIso⟩

/-- Monoid projection `ExtAdjClass →* AdjClass` forgetting external lines `{(M, b)} ↦ {M}`. -/
noncomputable def ExtAdjClass.forgetExtMonoidHom : ExtAdjClass →* AdjClass where
  toFun := forgetExtFn
  map_one' := by
    rw [ExtAdjClass.one_eq_ofExtSymMat_empty, forgetExtFn_ofExtSymMat]
    exact AdjClass.ofSymMat_empty _ _
  map_mul' a b := by
    obtain ⟨_, E₁, h₁, rfl⟩ := ExtAdjClass.exists_rep a
    obtain ⟨_, E₂, h₂, rfl⟩ := ExtAdjClass.exists_rep b
    rw [← ExtAdjClass.ofExtSymMat_sum, forgetExtFn_ofExtSymMat, forgetExtFn_ofExtSymMat,
      forgetExtFn_ofExtSymMat, ← AdjClass.ofSymMat_sum]
    exact AdjClass.ofSymMat_eq_iff.mpr ⟨MatrixIso.refl _⟩

@[simp]
lemma ExtAdjClass.forgetExtMonoidHom_ofExtSymMat {V : Type*} [Fintype V] (E : ExtSymMat V)
    (hE : E.mat.NoIsolated) :
    ExtAdjClass.forgetExtMonoidHom (ExtAdjClass.ofExtSymMat E hE) = AdjClass.ofSymMat E.mat hE :=
  forgetExtFn_ofExtSymMat E hE

@[simp]
lemma ExtAdjClass.forgetExtMonoidHom_comp_toExt :
    ExtAdjClass.forgetExtMonoidHom.comp AdjClass.toExtMonoidHom = MonoidHom.id AdjClass := by
  ext x; obtain ⟨_, M, hM, rfl⟩ := AdjClass.exists_rep x; simp

/-- `ℂ`-algebra embedding `HAdj →ₐ[ℂ] HAdjExt` equipping `{M}` with zero external lines. -/
noncomputable def toExtAlgHom : HAdj →ₐ[ℂ] HAdjExt :=
  HAdjExt.algEquivMonoidAlgebra.symm.toAlgHom.comp
    ((MonoidAlgebra.mapDomainAlgHom ℂ ℂ AdjClass.toExtMonoidHom).comp
      HAdj.algEquivMonoidAlgebra.toAlgHom)

/-- `ℂ`-algebra projection `HAdjExt →ₐ[ℂ] HAdj` forgetting external lines. -/
noncomputable def forgetExtAlgHom : HAdjExt →ₐ[ℂ] HAdj :=
  HAdj.algEquivMonoidAlgebra.symm.toAlgHom.comp
    ((MonoidAlgebra.mapDomainAlgHom ℂ ℂ ExtAdjClass.forgetExtMonoidHom).comp
      HAdjExt.algEquivMonoidAlgebra.toAlgHom)

@[simp]
lemma toExtAlgHom_single (x : AdjClass) (c : ℂ) :
    toExtAlgHom (HAdj.single x c) = HAdjExt.single (AdjClass.toExtMonoidHom x) c := by
  simp [toExtAlgHom, HAdj.single, HAdjExt.single]

@[simp]
lemma forgetExtAlgHom_single (x : ExtAdjClass) (c : ℂ) :
    forgetExtAlgHom (HAdjExt.single x c) =
      HAdj.single (ExtAdjClass.forgetExtMonoidHom x) c := by
  simp [forgetExtAlgHom, HAdj.single, HAdjExt.single]

@[simp]
lemma forgetExtAlgHom_comp_toExtAlgHom :
    forgetExtAlgHom.comp toExtAlgHom = AlgHom.id ℂ HAdj := by
  apply HAdj.algHom_ext; intro x
  simp only [AlgHom.comp_apply, toExtAlgHom_single, forgetExtAlgHom_single, AlgHom.id_apply]
  rw [← MonoidHom.comp_apply, ExtAdjClass.forgetExtMonoidHom_comp_toExt, MonoidHom.id_apply]

/-- Forgetting external lines intertwines `ExtSymMat.comulSum` and `SymMat.comulSum`. -/
lemma forgetExt_comulSum {V : Type*} [Fintype V] [DecidableEq V] (E : ExtSymMat V) :
    (Algebra.TensorProduct.map forgetExtAlgHom forgetExtAlgHom) E.comulSum =
      E.mat.comulSum := by
  rw [ExtSymMat.comulSum_def, SymMat.comulSum_def, map_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Algebra.TensorProduct.map_tmul, forgetExtAlgHom_single, forgetExtAlgHom_single]
  congr 2
  · rw [ExtSymMat.admBlocksClass_def, SymMat.admBlocksClass_def, map_prod]
    exact Finset.prod_congr rfl fun B _ ↦ ExtAdjClass.forgetExtMonoidHom_ofExtSymMat _ _
  · rw [ExtSymMat.contractAdmClass_def, SymMat.admQuotClass_def,
      ExtAdjClass.forgetExtMonoidHom_ofExtSymMat, AdjClass.ofSymMat_eq_iff]
    exact ⟨{ toEquiv := Equiv.refl _
             map_mat := fun z w ↦ by
               change (E.contractBlocks P.1).mat.mat z.1 w.1 = (E.mat.contractAdm P.1).mat z w
               rw [ExtSymMat.contractBlocks_mat, E.mat.contractAdm_mat] }⟩

/-- Zero-external-vector embedding intertwines `SymMat.comulSum` and `ExtSymMat.comulSum`. -/
lemma toExt_comulSum {V : Type*} [Fintype V] [DecidableEq V] (M : SymMat V) :
    (Algebra.TensorProduct.map toExtAlgHom toExtAlgHom) M.comulSum =
      M.toZeroExt.comulSum := by
  rw [SymMat.comulSum_def, ExtSymMat.comulSum_def, map_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Algebra.TensorProduct.map_tmul, toExtAlgHom_single, toExtAlgHom_single]
  congr 2
  · rw [SymMat.admBlocksClass_def, ExtSymMat.admBlocksClass_def, map_prod]
    exact Finset.prod_congr rfl fun B _ ↦ AdjClass.toExtMonoidHom_ofSymMat _ _
  · rw [SymMat.admQuotClass_def, ExtSymMat.contractAdmClass_def,
      AdjClass.toExtMonoidHom_ofSymMat, ExtAdjClass.ofExtSymMat_eq_iff]
    exact ⟨{ toMatrixIso :=
               { toEquiv := Equiv.refl _
                 map_mat := fun z w ↦ by
                   change (M.contractAdm P.1).mat z w =
                     (M.toZeroExt.contractBlocks P.1).mat.mat z.1 w.1
                   rw [ExtSymMat.contractBlocks_mat, M.contractAdm_mat] }
             map_extVec := fun z ↦ by
               change 0 = (M.toZeroExt.contractBlocks P.1).extVec z.1; simp }⟩

end Papers.arxiv_2309_05009
