module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilham Ait Brik, Mohamed Boucetta, "On the
   Existence and Properties of Left Invariant $k$-Symplectic Structures on Lie Groups with
   Bi-Invariant Pseudo-Riemannian Metric", arXiv:2302.09660 (v1),
   https://arxiv.org/abs/2302.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09660.Defs
public import TauCeti.Algebra.Lie.Dual
public import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Canonical Quadratic Constructions ($T^*$-Extensions, Double Extensions) and Examples

This module constructs the $T^*$-extension $T^*\mathfrak{g}$, the Medina--Revoy double extension
$\delta_A(\mathfrak{g})$, and Examples 1(1), 1(2), and 2 from Section 2 of Ait Brik and Boucetta
(`arXiv:2302.09660v1`).

## Main declarations

* `Papers.arxiv_2302_09660.CotangentLieAlgebra`: the $T^*$-extension $T^*\mathfrak{g} =
  \mathfrak{g} \oplus \mathfrak{g}^*$ equipped with its quadratic metric.
* `Papers.arxiv_2302_09660.DoubleExt`: the Medina--Revoy double extension
  $\delta_A(\mathfrak{g}) = K e \oplus \mathfrak{g} \oplus K \bar e$ equipped with its quadratic
  metric.
* `Papers.arxiv_2302_09660.abelianKSymplecticStructure`: Example 1(1), $k$-symplectic structure
  on any abelian Lie algebra of dimension $n(k+1)$.
* `Papers.arxiv_2302_09660.exampleSixDimKSymplectic`: Example 1(2), 2-symplectic structure on the
  6-dimensional 3-parameter family of Lie algebras.
* `Papers.arxiv_2302_09660.sl2ExampleTwoSymplectic`: Example 2, 2-symplectic structure on
  $\mathfrak{sl}(2, \mathbb{R})$.

## Source correspondence

* Quadratic Lie algebra classes $(b)$ (eqs. (2)--(3), `main.tex:348-355`) and $(c)$
  (`main.tex:357-360`).
* Example 1 (`main.tex:313-331`) and Example 2 (`main.tex:379-384`).

## Formalization Notes

* In Example 2 (`main.tex:383`), the isotropic subalgebra is printed as $\mathrm{span}\{h, g\}$
  from an alternative basis naming; in the declared basis $(e_1, e_2, e_3)$ of
  $\mathfrak{sl}(2, \mathbb{R})$, the unique 2-dimensional subalgebra isotropic for
  $e_3^* \wedge e_2^* + b e_1^* \wedge e_2^*$ and $e_1^* \wedge e_2^*$ is
  $\mathrm{span}\{e_1, e_3\}$, formalized in `sl2ExampleTwoSymplectic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09660

open LieAlgebra Module

/-! ### Class $(b)$: The $T^*$-extension $T^*\mathfrak{g}$ -/

section Cotangent

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The $T^*$-extension (cotangent Lie algebra) `T*L = L ⊕ L*` of a Lie algebra `L` over `K`,
realized via `PaperLib`'s `LieAlgebra.Cotangent K L`. -/
abbrev CotangentLieAlgebra (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] : Type _ :=
  LieAlgebra.Cotangent K L

namespace CotangentLieAlgebra

section CommRing

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- Construct `(u, α) ∈ T*L` from `u : L` and `α : Dual K L`. -/
@[expose] def mk (u : L) (α : Module.Dual K L) : CotangentLieAlgebra K L :=
  ⟨α, PUnit.unit, u⟩

@[simp] lemma act_mk (u : L) (α : Module.Dual K L) : (mk u α).act = u := rfl
@[simp] lemma dual_mk (u : L) (α : Module.Dual K L) : (mk u α).dual = α := rfl

lemma ext {x y : CotangentLieAlgebra K L} (h₁ : x.act = y.act) (h₂ : x.dual = y.dual) :
    x = y :=
  LieAlgebra.DoubleExtension.ext h₂ rfl h₁

/-- Underlying linear equivalence `T*L ≃ₗ[K] L × L*`. -/
def prodLinearEquiv : CotangentLieAlgebra K L ≃ₗ[K] L × Module.Dual K L where
  toFun x := (x.act, x.dual)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  invFun p := ⟨p.2, PUnit.unit, p.1⟩
  left_inv _ := CotangentLieAlgebra.ext rfl rfl
  right_inv _ := rfl

lemma dual_lie (x y : CotangentLieAlgebra K L) :
    ⁅x, y⁆.dual = ⁅x.act, y.dual⁆ - ⁅y.act, x.dual⁆ := by
  ext w
  simp [sub_eq_add_neg]

lemma dual_lie_apply (x y : CotangentLieAlgebra K L) (w : L) :
    ⁅x, y⁆.dual w = -y.dual ⁅x.act, w⁆ + x.dual ⁅y.act, w⁆ := by
  simp [sub_eq_add_neg]

/-- Canonical Lie embedding `L →ₗ⁅K⁆ T*L`. -/
@[expose] def inl : L →ₗ⁅K⁆ CotangentLieAlgebra K L where
  toFun u := ⟨0, PUnit.unit, u⟩
  map_add' _ _ := CotangentLieAlgebra.ext (by simp) (by simp)
  map_smul' _ _ := CotangentLieAlgebra.ext (by simp) (by simp)
  map_lie' {u v} := CotangentLieAlgebra.ext (by simp) (by ext w; simp)

/-- Linear embedding `L* →ₗ[K] T*L` onto the abelian coadjoint ideal. -/
@[expose] def inr : Module.Dual K L →ₗ[K] CotangentLieAlgebra K L where
  toFun α := ⟨α, PUnit.unit, 0⟩
  map_add' _ _ := CotangentLieAlgebra.ext (by simp) (by simp)
  map_smul' _ _ := CotangentLieAlgebra.ext (by simp) (by simp)

@[simp] lemma act_inl (u : L) : (inl (K := K) u).act = u := rfl
@[simp] lemma dual_inl (u : L) : (inl (K := K) u).dual = 0 := rfl
@[simp] lemma act_inr (α : Module.Dual K L) : (inr α).act = 0 := rfl
@[simp] lemma dual_inr (α : Module.Dual K L) : (inr α).dual = α := rfl

variable (K L) in
/-- Canonical invariant symmetric pairing on `T*L`: `⟨u + α, v + β⟩ = α(v) + β(u)`. -/
abbrev metric : LinearMap.BilinForm K (CotangentLieAlgebra K L) :=
  LieAlgebra.Cotangent.bilinForm K L

lemma metric_apply (x y : CotangentLieAlgebra K L) :
    metric K L x y = x.dual y.act + y.dual x.act :=
  LieAlgebra.Cotangent.bilinForm_apply x y

end CommRing

section Field

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]

instance : FiniteDimensional F (CotangentLieAlgebra F L) :=
  Module.Finite.equiv (prodLinearEquiv (K := F) (L := L)).symm

lemma finrank_eq :
    Module.finrank F (CotangentLieAlgebra F L) = 2 * Module.finrank F L := by
  rw [(prodLinearEquiv (K := F) (L := L)).finrank_eq, Module.finrank_prod,
    Subspace.dual_finrank_eq, two_mul]

/-- On any finite-dimensional Lie algebra `L` over a field `F`, `CotangentLieAlgebra F L` endowed
with `metric F L` is a quadratic Lie algebra. -/
instance instIsQuadraticLieFormMetric :
    IsQuadraticLieForm (metric F L) where
  isSymm := LieAlgebra.DoubleExtension.isSymm_bilinForm _ _
  nondegenerate := LieAlgebra.Cotangent.nondegenerate_bilinForm
  lieInvariant := LieAlgebra.DoubleExtension.lieInvariant_bilinForm _ _

end Field

end CotangentLieAlgebra

end Cotangent

/-! ### Class $(c)$: Medina--Revoy double extension $\delta_A(\mathfrak{g})$ -/

section DoubleExtension

attribute [local instance 100] LieRing.ofAssociativeRing

/-- On an abelian Lie algebra `(L, B)`, any `B`-skew-symmetric linear endomorphism `A : L →ₗ[K] L`
is automatically a `B`-skew-symmetric Lie derivation. -/
@[expose] def skewDerivationOfAbelian {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [IsLieAbelian L] (B : LinearMap.BilinForm K L) (A : L →ₗ[K] L)
    (hAskew : ∀ u v : L, B (A u) v + B u (A v) = 0) :
    skewDerivations B :=
  ⟨⟨A, fun u v ↦ by simp [trivial_lie_zero]⟩, mem_skewDerivations_iff.mpr hAskew⟩

@[simp]
lemma coe_skewDerivationOfAbelian_apply {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [IsLieAbelian L] (B : LinearMap.BilinForm K L) (A : L →ₗ[K] L)
    (hAskew : ∀ u v : L, B (A u) v + B u (A v) = 0) (u : L) :
    (skewDerivationOfAbelian B A hAskew).1 u = A u := rfl

/-- Package a quadratic metric `B` as a `TauCeti.LieModule.invariantForms K L L`. -/
@[expose] def doubleExtInvariantForm {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (B : LinearMap.BilinForm K L) [hB : IsQuadraticLieForm B] :
    TauCeti.LieModule.invariantForms K L L :=
  ⟨B, TauCeti.LieModule.mem_invariantForms_iff.mpr ⟨hB.lieInvariant, hB.isSymm⟩⟩

@[simp]
lemma coe_doubleExtInvariantForm {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (B : LinearMap.BilinForm K L) [IsQuadraticLieForm B] :
    (doubleExtInvariantForm B).1 = B := rfl

/-- Canonical 1-dimensional Lie action `K →ₗ⁅K⁆ Der_alt(L, B)` sending `r` to `r • A`. -/
@[expose] def doubleExtAction {K L : Type*} [Field K] [NeZero (2 : K)] [LieRing L] [LieAlgebra K L]
    (B : LinearMap.BilinForm K L) [hB : IsQuadraticLieForm B] (A : skewDerivations B) :
    K →ₗ⁅K⁆ LieDerivation.altBilinSkewSubalgebra (doubleExtInvariantForm B).1
      (TauCeti.LieModule.mem_invariantForms_iff.mp (doubleExtInvariantForm B).2).2 where
  toLinearMap := LinearMap.toSpanSingleton K _
    ⟨A.1, LieDerivation.mem_altBilinSkewSubalgebra.mpr
      (LieDerivation.isAltBilinSkew_iff.mpr fun x ↦ by
        rw [coe_doubleExtInvariantForm]
        have hAlt : A.1.IsAltBilinSkew B :=
          (LieDerivation.mem_bilinSkewSubalgebra.mp A.2).isAltBilinSkew hB.isSymm fun r hr ↦ by
            have h2 : (2 : K) * r = 0 := by simpa [nsmul_eq_mul] using hr
            exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : K))
        exact LieDerivation.isAltBilinSkew_iff.mp hAlt x)⟩
  map_lie' {r s} := by
    have hrs : (⁅r, s⁆ : K) = 0 := by simp [Ring.lie_def, mul_comm]
    apply Subtype.ext
    ext x
    change (⁅r, s⁆ • A.1) x = r • A.1 (s • A.1 x) - s • A.1 (r • A.1 x)
    simp [hrs, smul_smul, mul_comm, sub_self]

lemma doubleExtAction_apply {K L : Type*} [Field K] [NeZero (2 : K)] [LieRing L] [LieAlgebra K L]
    (B : LinearMap.BilinForm K L) [IsQuadraticLieForm B] (A : skewDerivations B)
    (r : K) (u : L) :
    ((doubleExtAction B A r : LieDerivation K L L) u) = r • A.1 u := rfl

/-- The Medina--Revoy double extension `δ_A(L) = K e ⊕ L ⊕ K ē` of a quadratic Lie algebra `(L, B)`
by a skew-symmetric derivation `A ∈ Der(L) ∩ 𝔰𝔬(L, B)`, realized via `PaperLib`'s
`LieAlgebra.DoubleExtension`. -/
abbrev DoubleExt {K L : Type*} [Field K] [NeZero (2 : K)] [LieRing L] [LieAlgebra K L]
    (B : LinearMap.BilinForm K L) [IsQuadraticLieForm B] (A : skewDerivations B) : Type _ :=
  LieAlgebra.DoubleExtension (doubleExtInvariantForm B) (doubleExtAction B A)

namespace DoubleExt

variable {K L : Type*} [Field K] [NeZero (2 : K)] [LieRing L] [LieAlgebra K L]
  {B : LinearMap.BilinForm K L} [hB : IsQuadraticLieForm B] {A : skewDerivations B}

/-- Central coordinate `x` along `e`. -/
@[expose] def coordE (z : DoubleExt B A) : K := z.dual 1

/-- Coordinate `x̄` along `ē`. -/
@[expose] def coordBar (z : DoubleExt B A) : K := z.act

/-- Construct `(x, u, x̄) ∈ DoubleExt B A`. -/
@[expose] def mk (x : K) (u : L) (xb : K) : DoubleExt B A := ⟨x • LinearMap.id, u, xb⟩

lemma ext {z w : DoubleExt B A} (he : coordE z = coordE w) (hm : z.mid = w.mid)
    (hb : coordBar z = coordBar w) : z = w := by
  refine LieAlgebra.DoubleExtension.ext ?_ hm hb
  refine LinearMap.ext fun r ↦ ?_
  calc
    z.dual r = z.dual (r • (1 : K)) := by simp
    _ = r • z.dual 1 := map_smul z.dual r 1
    _ = r • w.dual 1 := by rw [show z.dual 1 = w.dual 1 from he]
    _ = w.dual (r • (1 : K)) := (map_smul w.dual r 1).symm
    _ = w.dual r := by simp

/-- The canonical central basis element `e = (1, 0, 0)`. -/
@[expose] def eVec : DoubleExt B A := ⟨LinearMap.id, 0, 0⟩

/-- The canonical derivation basis element `ē = (0, 0, 1)`. -/
@[expose] def barVec : DoubleExt B A := ⟨0, 0, 1⟩

@[simp] lemma coordE_mk (x : K) (u : L) (xb : K) : coordE (mk (B := B) (A := A) x u xb) = x := by
  simp [coordE, mk]
@[simp] lemma mid_mk (x : K) (u : L) (xb : K) : (mk (B := B) (A := A) x u xb).mid = u := rfl
@[simp] lemma coordBar_mk (x : K) (u : L) (xb : K) :
    coordBar (mk (B := B) (A := A) x u xb) = xb := rfl

@[simp] lemma coordE_zero : coordE (0 : DoubleExt B A) = 0 := by simp [coordE]
@[simp] lemma coordBar_zero : coordBar (0 : DoubleExt B A) = 0 := by simp [coordBar]
@[simp] lemma coordE_add (z w : DoubleExt B A) : coordE (z + w) = coordE z + coordE w := by
  simp [coordE]
@[simp] lemma coordBar_add (z w : DoubleExt B A) :
    coordBar (z + w) = coordBar z + coordBar w := by simp [coordBar]
@[simp] lemma coordE_sub (z w : DoubleExt B A) : coordE (z - w) = coordE z - coordE w := by
  simp [coordE]
@[simp] lemma coordBar_sub (z w : DoubleExt B A) :
    coordBar (z - w) = coordBar z - coordBar w := by simp [coordBar]
@[simp] lemma coordE_neg (z : DoubleExt B A) : coordE (-z) = -coordE z := by simp [coordE]
@[simp] lemma coordBar_neg (z : DoubleExt B A) : coordBar (-z) = -coordBar z := by simp [coordBar]
@[simp] lemma coordE_smul (c : K) (z : DoubleExt B A) : coordE (c • z) = c • coordE z := by
  simp [coordE]
@[simp] lemma coordBar_smul (c : K) (z : DoubleExt B A) :
    coordBar (c • z) = c • coordBar z := by simp [coordBar]

lemma mid_zero : (0 : DoubleExt B A).mid = 0 := by simp
lemma mid_add (z w : DoubleExt B A) : (z + w).mid = z.mid + w.mid := by simp
lemma mid_sub (z w : DoubleExt B A) : (z - w).mid = z.mid - w.mid := by simp
lemma mid_neg (z : DoubleExt B A) : (-z).mid = -z.mid := by simp
lemma mid_smul (c : K) (z : DoubleExt B A) : (c • z).mid = c • z.mid := by simp

@[simp] lemma coordE_eVec : coordE (eVec : DoubleExt B A) = 1 := rfl
@[simp] lemma mid_eVec : (eVec : DoubleExt B A).mid = 0 := rfl
@[simp] lemma coordBar_eVec : coordBar (eVec : DoubleExt B A) = 0 := rfl
@[simp] lemma coordE_barVec : coordE (barVec : DoubleExt B A) = 0 := rfl
@[simp] lemma mid_barVec : (barVec : DoubleExt B A).mid = 0 := rfl
@[simp] lemma coordBar_barVec : coordBar (barVec : DoubleExt B A) = 1 := rfl

/-- Linear embedding `u ↦ (0, u, 0)` of `L` into `DoubleExt B A`. -/
@[expose] def ofMid : L →ₗ[K] DoubleExt B A where
  toFun u := ⟨0, u, 0⟩
  map_add' _ _ := LieAlgebra.DoubleExtension.ext (by simp) (by simp) (by simp)
  map_smul' _ _ := LieAlgebra.DoubleExtension.ext (by simp) (by simp) (by simp)

@[simp] lemma coordE_ofMid (u : L) : coordE (ofMid (B := B) (A := A) u) = 0 := rfl
@[simp] lemma mid_ofMid (u : L) : (ofMid (B := B) (A := A) u).mid = u := rfl
@[simp] lemma coordBar_ofMid (u : L) : coordBar (ofMid (B := B) (A := A) u) = 0 := rfl

lemma decomp (z : DoubleExt B A) :
    z = coordE z • eVec + ofMid z.mid + coordBar z • barVec :=
  DoubleExt.ext (by simp) (by simp) (by simp)

/-- Underlying linear equivalence `DoubleExt B A ≃ₗ[K] K × L × K`. -/
def linearEquivProd : DoubleExt B A ≃ₗ[K] K × L × K where
  toFun z := (coordE z, z.mid, coordBar z)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  invFun p := mk p.1 p.2.1 p.2.2
  left_inv z := DoubleExt.ext (by simp) (by simp) (by simp)
  right_inv p := by ext <;> simp

instance [FiniteDimensional K L] : FiniteDimensional K (DoubleExt B A) :=
  Module.Finite.equiv (linearEquivProd (B := B) (A := A)).symm

lemma finrank_eq [FiniteDimensional K L] :
    Module.finrank K (DoubleExt B A) = Module.finrank K L + 2 := by
  rw [(linearEquivProd (B := B) (A := A)).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_self]
  omega

@[simp]
lemma coordE_lie (z w : DoubleExt B A) :
    coordE ⁅z, w⁆ = B (A.1 z.mid) w.mid := by
  have h1 : (⁅z.act, w.dual⁆ : Module.Dual K K) 1 = 0 := by
    rw [Module.Dual.lie_apply]
    have hbr : (⁅z.act, (1 : K)⁆ : K) = 0 := by simp [Ring.lie_def]
    simp [hbr]
  have h2 : (⁅w.act, z.dual⁆ : Module.Dual K K) 1 = 0 := by
    rw [Module.Dual.lie_apply]
    have hbr : (⁅w.act, (1 : K)⁆ : K) = 0 := by simp [Ring.lie_def]
    simp [hbr]
  simp only [coordE, LieAlgebra.DoubleExtension.lie_dual, LinearMap.add_apply,
    LinearMap.sub_apply, h1, h2, sub_self, zero_add, LieAlgebra.DoubleExtension.derivCocycle_apply]
  rw [doubleExtAction_apply, one_smul, coe_doubleExtInvariantForm]

lemma mid_lie (z w : DoubleExt B A) :
    ⁅z, w⁆.mid = ⁅z.mid, w.mid⁆ + coordBar z • A.1 w.mid - coordBar w • A.1 z.mid := by
  rw [LieAlgebra.DoubleExtension.lie_mid]
  have h1 : ((doubleExtAction B A z.act : LieDerivation K L L) w.mid) = coordBar z • A.1 w.mid :=
    doubleExtAction_apply B A z.act w.mid
  have h2 : ((doubleExtAction B A w.act : LieDerivation K L L) z.mid) = coordBar w • A.1 z.mid :=
    doubleExtAction_apply B A w.act z.mid
  rw [h1, h2]

@[simp]
lemma coordBar_lie (z w : DoubleExt B A) : coordBar ⁅z, w⁆ = 0 := by
  simp [coordBar, Ring.lie_def, mul_comm]

variable (B A) in
/-- Quadratic metric on `δ_A(L)` polarized from `⟨x e + u + x̄ ē, x e + u + x̄ ē⟩ = 2 x x̄ + B u u`:
`metric (x, u, x̄) (y, v, ȳ) = x * ȳ + x̄ * y + B u v`. -/
abbrev metric : LinearMap.BilinForm K (DoubleExt B A) :=
  LieAlgebra.DoubleExtension.bilinForm (doubleExtInvariantForm B) (doubleExtAction B A)

lemma metric_apply (z w : DoubleExt B A) :
    metric B A z w = coordE z * coordBar w + coordBar z * coordE w + B z.mid w.mid := by
  have h1 : z.dual w.act = coordE z * coordBar w := by
    calc
      z.dual w.act = z.dual (w.act • (1 : K)) := by simp
      _ = w.act • z.dual 1 := map_smul z.dual w.act 1
      _ = coordE z * coordBar w := by rw [smul_eq_mul, mul_comm]; rfl
  have h2 : w.dual z.act = coordBar z * coordE w := by
    calc
      w.dual z.act = w.dual (z.act • (1 : K)) := by simp
      _ = z.act • w.dual 1 := map_smul w.dual z.act 1
      _ = coordBar z * coordE w := by rw [smul_eq_mul]; rfl
  simp [LieAlgebra.DoubleExtension.bilinForm_apply, h1, h2]

lemma metric_self (z : DoubleExt B A) :
    metric B A z z = 2 * coordE z * coordBar z + B z.mid z.mid := by
  rw [metric_apply]
  ring

/-- The double extension `(DoubleExt B A, metric B A)` is a quadratic Lie algebra. -/
instance instIsQuadraticLieFormMetric :
    IsQuadraticLieForm (metric B A) where
  isSymm := LieAlgebra.DoubleExtension.isSymm_bilinForm _ _
  nondegenerate := LieAlgebra.DoubleExtension.nondegenerate_bilinForm _ _ hB.separatingLeft
  lieInvariant := LieAlgebra.DoubleExtension.lieInvariant_bilinForm _ _

end DoubleExt

end DoubleExtension

/-! ### Example 1(1), Example 1(2), and Example 2 -/

section Examples

/-- Every finite-dimensional abelian real Lie algebra `L` of dimension `n * (k + 1)`
(`0 < k`, `0 < n`) carries an explicit $k$-symplectic structure built from any basis of `L`. -/
def abelianKSymplecticStructure {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (L : Type*) [LieRing L] [LieAlgebra ℝ L] [IsLieAbelian L] [FiniteDimensional ℝ L]
    (hdim : Module.finrank ℝ L = n * (k + 1)) :
    KSymplecticStructure k L := by
  have hcard : Fintype.card ((Fin k × Fin n) ⊕ Fin n) = Module.finrank ℝ L := by
    simp [hdim, Fintype.card_sum, Fintype.card_prod]
    ring
  let b : Module.Basis ((Fin k × Fin n) ⊕ Fin n) ℝ L :=
    (Module.finBasis ℝ L).reindex (Fintype.equivFinOfCardEq hcard).symm
  let ωpi : Fin k → Fin n → Module.Dual ℝ L := fun p i ↦ b.coord (Sum.inl (p, i))
  let ωi : Fin n → Module.Dual ℝ L := fun i ↦ b.coord (Sum.inr i)
  let hSub : Submodule ℝ L := ⨅ i : Fin n, LinearMap.ker (ωi i)
  let hLie : LieSubalgebra ℝ L :=
    { hSub with
      lie_mem' {u v} _ _ := by rw [trivial_lie_zero]; exact hSub.zero_mem }
  let eSub : (Fin k × Fin n → ℝ) ≃ₗ[ℝ] hSub :=
    { toFun f := ⟨∑ pi : Fin k × Fin n, f pi • b (Sum.inl pi), by
        rw [Submodule.mem_iInf]
        intro i
        rw [LinearMap.mem_ker, map_sum]
        refine Finset.sum_eq_zero fun pi _ ↦ ?_
        simp [ωi, b.coord_apply, b.repr_self]⟩
      map_add' f g := by
        apply Subtype.ext
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' c f := by
        apply Subtype.ext
        simp [Finset.smul_sum, mul_smul]
      invFun x pi := b.repr x.1 (Sum.inl pi)
      left_inv f := by
        ext pi
        change (b.coord (Sum.inl pi)) (∑ q : Fin k × Fin n, f q • b (Sum.inl q)) = f pi
        rw [map_sum]
        simp [b.coord_apply, b.repr_self, Finsupp.single_apply]
      right_inv x := by
        apply Subtype.ext
        have hrepr := b.sum_repr x.1
        rw [Fintype.sum_sum_type] at hrepr
        have hinr : ∑ i : Fin n, b.repr x.1 (Sum.inr i) • b (Sum.inr i) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hmem : x.1 ∈ ⨅ j : Fin n, LinearMap.ker (ωi j) := x.2
          rw [Submodule.mem_iInf] at hmem
          have hxi := LinearMap.mem_ker.mp (hmem i)
          change b.repr x.1 (Sum.inr i) = 0 at hxi
          rw [hxi, zero_smul]
        simpa [hinr] using hrepr }
  refine
    { rankFactor := n
      hk := hk
      hrankFactor := hn
      finrank_eq := hdim
      subalg := hLie
      finrank_subalg := by
        change Module.finrank ℝ hSub = n * k
        rw [← eSub.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, mul_comm]
      forms := fun α ↦ ∑ i : Fin n, wedgeDual (ωpi α i) (ωi i)
      isCocycle := fun α ↦
        { isAlt u := by simp [LinearMap.sum_apply, isAlt_wedgeDual _ _ u]
          cocycle_cyclic := LinearMap.BilinForm.isLieTwoCocycle_iff.mpr fun u v w ↦ by
            simp [trivial_lie_zero] }
      iInf_ker_eq_bot := by
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_iInf] at hx
        apply b.repr.injective
        rw [map_zero]
        ext idx₀
        rcases idx₀ with ⟨α, j⟩ | j
        · have hxα := LinearMap.congr_fun (LinearMap.mem_ker.mp (hx α)) (b (Sum.inr j))
          simpa [ωpi, ωi, b.coord_apply, b.repr_self, Finsupp.single_apply] using hxα
        · let α₀ : Fin k := ⟨0, hk⟩
          have hx0 := LinearMap.congr_fun (LinearMap.mem_ker.mp (hx α₀)) (b (Sum.inl (α₀, j)))
          simpa [ωpi, ωi, b.coord_apply, b.repr_self, Finsupp.single_apply] using hx0
      isotropic := fun α {u v} hu hv ↦ by
        simp only [LinearMap.sum_apply, wedgeDual_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hu' : u ∈ ⨅ j : Fin n, LinearMap.ker (ωi j) := hu
        have hv' : v ∈ ⨅ j : Fin n, LinearMap.ker (ωi j) := hv
        rw [Submodule.mem_iInf] at hu' hv'
        have hui : ωi i u = 0 := LinearMap.mem_ker.mp (hu' i)
        have hvi : ωi i v = 0 := LinearMap.mem_ker.mp (hv' i)
        simp [hui, hvi] }

/-- Carrier of the 6-dimensional 3-parameter non-abelian Lie algebra with basis
`(e₁, e₂, f₁, f₂, f₃, f₄)` indexed by `Fin 6`. -/
@[ext]
structure ExampleSixLie (a b c : ℝ) where
  /-- Coordinate tuple along `(e₁, e₂, f₁, f₂, f₃, f₄)`. -/
  vec : Fin 6 → ℝ

namespace ExampleSixLie

variable {a b c : ℝ}

instance : Zero (ExampleSixLie a b c) := ⟨⟨0⟩⟩
instance : Add (ExampleSixLie a b c) := ⟨fun x y ↦ ⟨x.vec + y.vec⟩⟩
instance : Neg (ExampleSixLie a b c) := ⟨fun x ↦ ⟨-x.vec⟩⟩
instance : Sub (ExampleSixLie a b c) := ⟨fun x y ↦ ⟨x.vec - y.vec⟩⟩
instance {S : Type*} [SMul S ℝ] : SMul S (ExampleSixLie a b c) := ⟨fun r x ↦ ⟨r • x.vec⟩⟩

@[simp] lemma vec_zero : (0 : ExampleSixLie a b c).vec = 0 := (rfl)
@[simp] lemma vec_add (x y : ExampleSixLie a b c) : (x + y).vec = x.vec + y.vec := (rfl)
@[simp] lemma vec_neg (x : ExampleSixLie a b c) : (-x).vec = -x.vec := (rfl)
@[simp] lemma vec_sub (x y : ExampleSixLie a b c) : (x - y).vec = x.vec - y.vec := (rfl)
@[simp] lemma vec_smul {S : Type*} [SMul S ℝ] (r : S) (x : ExampleSixLie a b c) :
    (r • x).vec = r • x.vec := (rfl)

instance : AddCommGroup (ExampleSixLie a b c) where
  add_assoc _ _ _ := ExampleSixLie.ext (add_assoc _ _ _)
  zero_add _ := ExampleSixLie.ext (zero_add _)
  add_zero _ := ExampleSixLie.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ExampleSixLie.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ExampleSixLie.ext (sub_eq_add_neg _ _)
  add_comm _ _ := ExampleSixLie.ext (add_comm _ _)

instance : Module ℝ (ExampleSixLie a b c) where
  one_smul x := ExampleSixLie.ext (one_smul ℝ x.vec)
  mul_smul r s x := ExampleSixLie.ext (mul_smul r s x.vec)
  smul_zero r := ExampleSixLie.ext (smul_zero r)
  smul_add r x y := ExampleSixLie.ext (smul_add r x.vec y.vec)
  add_smul r s x := ExampleSixLie.ext (add_smul r s x.vec)
  zero_smul x := ExampleSixLie.ext (zero_smul ℝ x.vec)

/-- Linear equivalence `ExampleSixLie a b c ≃ₗ[ℝ] (Fin 6 → ℝ)`. -/
def equivFun : ExampleSixLie a b c ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun x := x.vec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : FiniteDimensional ℝ (ExampleSixLie a b c) :=
  Module.Finite.equiv (equivFun (a := a) (b := b) (c := c)).symm

/-- Explicit 3-parameter Lie bracket on `(e₁, e₂, f₁, f₂, f₃, f₄)`. -/
instance : Bracket (ExampleSixLie a b c) (ExampleSixLie a b c) where
  bracket x y := ⟨![
    -(x.vec 3 * y.vec 0 - x.vec 0 * y.vec 3) - a * (x.vec 5 * y.vec 0 - x.vec 0 * y.vec 5),
    0,
    -(x.vec 2 * y.vec 3 - x.vec 3 * y.vec 2) - a * (x.vec 2 * y.vec 5 - x.vec 5 * y.vec 2),
    -c * a * (x.vec 3 * y.vec 1 - x.vec 1 * y.vec 3) -
      b * a * (x.vec 5 * y.vec 1 - x.vec 1 * y.vec 5),
    (x.vec 3 * y.vec 4 - x.vec 4 * y.vec 3) - a * (x.vec 4 * y.vec 5 - x.vec 5 * y.vec 4),
    c * (x.vec 3 * y.vec 1 - x.vec 1 * y.vec 3) +
      b * (x.vec 5 * y.vec 1 - x.vec 1 * y.vec 5) ]⟩

instance : LieRing (ExampleSixLie a b c) where
  add_lie x y z := by
    ext i; fin_cases i <;> simp [Bracket.bracket] <;> ring
  lie_add x y z := by
    ext i; fin_cases i <;> simp [Bracket.bracket] <;> ring
  lie_self x := by
    ext i; fin_cases i <;> simp [Bracket.bracket] <;> ring
  leibniz_lie x y z := by
    ext i; fin_cases i <;> simp [Bracket.bracket] <;> ring

instance : LieAlgebra ℝ (ExampleSixLie a b c) where
  lie_smul r x y := by
    ext i; fin_cases i <;> simp [Bracket.bracket, Pi.smul_apply] <;> ring

/-- Coordinate linear functional `i` on `ExampleSixLie a b c`. -/
def coord (i : Fin 6) : Module.Dual ℝ (ExampleSixLie a b c) :=
  (LinearMap.proj i).comp equivFun.toLinearMap

@[simp]
lemma coord_apply (i : Fin 6) (x : ExampleSixLie a b c) : coord i x = x.vec i := (rfl)

end ExampleSixLie

/-- For all `a b c : ℝ`, `ExampleSixLie a b c` carries the explicit 2-symplectic structure
`(span{f₁, f₂, f₃, f₄}, f₁* ∧ e₁* + f₂* ∧ e₂*, f₃* ∧ e₁* + f₄* ∧ e₂*)`. -/
def exampleSixDimKSymplectic (a b c : ℝ) :
    KSymplecticStructure 2 (ExampleSixLie a b c) := by
  let hSub : Submodule ℝ (ExampleSixLie a b c) :=
    LinearMap.ker (ExampleSixLie.coord 0) ⊓ LinearMap.ker (ExampleSixLie.coord 1)
  let hLie : LieSubalgebra ℝ (ExampleSixLie a b c) :=
    { hSub with
      lie_mem' {x y} hx hy := by
        have hx0 : x.vec 0 = 0 := LinearMap.mem_ker.mp hx.1
        have hy0 : y.vec 0 = 0 := LinearMap.mem_ker.mp hy.1
        exact ⟨LinearMap.mem_ker.mpr (by simp [Bracket.bracket, hx0, hy0]),
          LinearMap.mem_ker.mpr (by simp [Bracket.bracket])⟩ }
  let eSub : (Fin 4 → ℝ) ≃ₗ[ℝ] hSub :=
    { toFun v := ⟨⟨![0, 0, v 0, v 1, v 2, v 3]⟩,
        ⟨LinearMap.mem_ker.mpr (by simp), LinearMap.mem_ker.mpr (by simp)⟩⟩
      map_add' v w := by
        apply Subtype.ext; ext i; fin_cases i <;> simp
      map_smul' r v := by
        apply Subtype.ext; ext i; fin_cases i <;> simp
      invFun x := ![x.1.vec 2, x.1.vec 3, x.1.vec 4, x.1.vec 5]
      left_inv v := by funext i; fin_cases i <;> rfl
      right_inv x := by
        apply Subtype.ext
        have hx0 : x.1.vec 0 = 0 := LinearMap.mem_ker.mp x.2.1
        have hx1 : x.1.vec 1 = 0 := LinearMap.mem_ker.mp x.2.2
        ext i; fin_cases i <;> simp [hx0, hx1] }
  let θ₁ : LinearMap.BilinForm ℝ (ExampleSixLie a b c) :=
    wedgeDual (ExampleSixLie.coord 2) (ExampleSixLie.coord 0) +
      wedgeDual (ExampleSixLie.coord 3) (ExampleSixLie.coord 1)
  let θ₂ : LinearMap.BilinForm ℝ (ExampleSixLie a b c) :=
    wedgeDual (ExampleSixLie.coord 4) (ExampleSixLie.coord 0) +
      wedgeDual (ExampleSixLie.coord 5) (ExampleSixLie.coord 1)
  refine
    { rankFactor := 2
      hk := by decide
      hrankFactor := by decide
      finrank_eq := by
        rw [(ExampleSixLie.equivFun (a := a) (b := b) (c := c)).finrank_eq, Module.finrank_fin_fun]
      subalg := hLie
      finrank_subalg := by
        change Module.finrank ℝ hSub = 2 * 2
        rw [← eSub.finrank_eq, Module.finrank_fin_fun]
      forms := ![θ₁, θ₂]
      isCocycle := fun i ↦ by
        fin_cases i
        · refine ⟨fun u ↦ by simp [θ₁],
            LinearMap.BilinForm.isLieTwoCocycle_iff.mpr fun u v w ↦ ?_⟩
          simp only [Fin.zero_eta, Matrix.cons_val_zero, θ₁, LinearMap.add_apply, wedgeDual_apply,
            ExampleSixLie.coord_apply, Bracket.bracket, Matrix.cons_val]
          ring
        · refine ⟨fun u ↦ by simp [θ₂],
            LinearMap.BilinForm.isLieTwoCocycle_iff.mpr fun u v w ↦ ?_⟩
          simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, θ₂,
            LinearMap.add_apply, wedgeDual_apply, ExampleSixLie.coord_apply, Bracket.bracket,
            Matrix.cons_val]
          ring
      iInf_ker_eq_bot := by
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_iInf] at hx
        have h0 := LinearMap.mem_ker.mp (hx 0)
        have h1 := LinearMap.mem_ker.mp (hx 1)
        have hx2 : x.vec 2 = 0 := by
          simpa [θ₁] using LinearMap.congr_fun h0 ⟨![1, 0, 0, 0, 0, 0]⟩
        have hx3 : x.vec 3 = 0 := by
          simpa [θ₁] using LinearMap.congr_fun h0 ⟨![0, 1, 0, 0, 0, 0]⟩
        have hx0 : x.vec 0 = 0 := by
          have := LinearMap.congr_fun h0 ⟨![0, 0, 1, 0, 0, 0]⟩
          have hneg : -(x.vec 0) = 0 := by simpa [θ₁] using this
          exact neg_eq_zero.mp hneg
        have hx1 : x.vec 1 = 0 := by
          have := LinearMap.congr_fun h0 ⟨![0, 0, 0, 1, 0, 0]⟩
          have hneg : -(x.vec 1) = 0 := by simpa [θ₁] using this
          exact neg_eq_zero.mp hneg
        have hx4 : x.vec 4 = 0 := by
          simpa [θ₂] using LinearMap.congr_fun h1 ⟨![1, 0, 0, 0, 0, 0]⟩
        have hx5 : x.vec 5 = 0 := by
          simpa [θ₂] using LinearMap.congr_fun h1 ⟨![0, 1, 0, 0, 0, 0]⟩
        ext j; fin_cases j <;> simpa using (by assumption)
      isotropic := fun i {u v} hu hv ↦ by
        have hu0 : u.vec 0 = 0 := LinearMap.mem_ker.mp hu.1
        have hu1 : u.vec 1 = 0 := LinearMap.mem_ker.mp hu.2
        have hv0 : v.vec 0 = 0 := LinearMap.mem_ker.mp hv.1
        have hv1 : v.vec 1 = 0 := LinearMap.mem_ker.mp hv.2
        fin_cases i <;> simp [θ₁, θ₂, hu0, hu1, hv0, hv1] }

/-- For any `b : ℝ`, `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ` carries the explicit 2-symplectic
structure `(span{e₁, e₃}, e₃* ∧ e₂* + b (e₁* ∧ e₂*), e₁* ∧ e₂*)`. -/
def sl2ExampleTwoSymplectic (b : ℝ) :
    KSymplecticStructure 2 (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) := by
  let B₀ := TauCeti.slFinTwoBasis ℝ
  let ω : Fin 3 → Module.Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) := B₀.coord
  let hSub : Submodule ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) := LinearMap.ker (ω 1)
  have hB0_mem : B₀ 0 ∈ hSub := by
    rw [LinearMap.mem_ker]
    simp only [ω, B₀.coord_apply, B₀.repr_self, Finsupp.single_apply]
    norm_num
  have hB2_mem : B₀ 2 ∈ hSub := by
    rw [LinearMap.mem_ker]
    simp only [ω, B₀.coord_apply, B₀.repr_self, Finsupp.single_apply]
    norm_num
  have hl01 : ⁅B₀ 0, B₀ 1⁆ = B₀ 2 := TauCeti.lie_slFinTwoBasis_zero_one ℝ
  have hl10 : ⁅B₀ 1, B₀ 0⁆ = -B₀ 2 := by rw [← lie_skew (B₀ 1) (B₀ 0), hl01]
  have hl20 : ⁅B₀ 2, B₀ 0⁆ = (2 : ℝ) • B₀ 0 := TauCeti.lie_slFinTwoBasis_two_zero ℝ
  have hl02 : ⁅B₀ 0, B₀ 2⁆ = -((2 : ℝ) • B₀ 0) := by rw [← lie_skew (B₀ 0) (B₀ 2), hl20]
  have hl21 : ⁅B₀ 2, B₀ 1⁆ = -((2 : ℝ) • B₀ 1) := TauCeti.lie_slFinTwoBasis_two_one ℝ
  have hl12 : ⁅B₀ 1, B₀ 2⁆ = (2 : ℝ) • B₀ 1 := by rw [← lie_skew (B₀ 1) (B₀ 2), hl21, neg_neg]
  let hLie : LieSubalgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
    { hSub with
      lie_mem' {u v} hu hv := by
        have hu1 : B₀.repr u 1 = 0 := LinearMap.mem_ker.mp hu
        have hv1 : B₀.repr v 1 = 0 := LinearMap.mem_ker.mp hv
        have hu' : u = B₀.repr u 0 • B₀ 0 + B₀.repr u 2 • B₀ 2 := by
          have hr := B₀.sum_repr u
          rw [Fin.sum_univ_three, hu1, zero_smul, add_zero] at hr
          exact hr.symm
        have hv' : v = B₀.repr v 0 • B₀ 0 + B₀.repr v 2 • B₀ 2 := by
          have hr := B₀.sum_repr v
          rw [Fin.sum_univ_three, hv1, zero_smul, add_zero] at hr
          exact hr.symm
        change ⁅u, v⁆ ∈ hSub
        rw [hu', hv', add_lie, lie_add, lie_add, smul_lie, smul_lie, smul_lie, smul_lie,
          lie_smul, lie_smul, lie_smul, lie_smul, lie_self, lie_self, hl02, hl20]
        simp only [smul_zero, add_zero, zero_add, smul_neg]
        exact add_mem (neg_mem (hSub.smul_mem _ (hSub.smul_mem _ (hSub.smul_mem _ hB0_mem))))
          (hSub.smul_mem _ (hSub.smul_mem _ (hSub.smul_mem _ hB0_mem))) }
  let eSub : (Fin 2 → ℝ) ≃ₗ[ℝ] hSub :=
    { toFun c := ⟨c 0 • B₀ 0 + c 1 • B₀ 2, add_mem (hSub.smul_mem _ hB0_mem)
        (hSub.smul_mem _ hB2_mem)⟩
      map_add' c₁ c₂ := by apply Subtype.ext; simp [add_smul]; abel
      map_smul' r c := by apply Subtype.ext; simp [smul_add, mul_smul]
      invFun x := ![B₀.repr x.1 0, B₀.repr x.1 2]
      left_inv c := by
        funext i
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_add, map_smul, B₀.repr_self,
            Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
          norm_num
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_smul,
            B₀.repr_self, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
          norm_num
      right_inv x := by
        apply Subtype.ext
        have hx1 : B₀.repr x.1 1 = 0 := LinearMap.mem_ker.mp x.2
        have hr := B₀.sum_repr x.1
        rw [Fin.sum_univ_three, hx1, zero_smul, add_zero] at hr
        exact hr }
  let θ₁ := wedgeDual (ω 2) (ω 1) + b • wedgeDual (ω 0) (ω 1)
  let θ₂ := wedgeDual (ω 0) (ω 1)
  have hθ₂_eq : θ₂ = exactBilinForm (-ω 2) := by
    refine B₀.ext fun i ↦ B₀.ext fun j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, θ₂, exactBilinForm_apply,
        wedgeDual_apply, LinearMap.neg_apply, lie_self, hl01, hl10, hl20, hl02, hl21, hl12,
        map_zero, map_neg, map_smul, ω, B₀.coord_apply, B₀.repr_self, Finsupp.single_apply,
        smul_eq_mul] <;> norm_num
  have hθ₁_eq : θ₁ = exactBilinForm ((1 / 2 : ℝ) • ω 1 - b • ω 2) := by
    refine B₀.ext fun i ↦ B₀.ext fun j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, θ₁, exactBilinForm_apply,
        wedgeDual_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        lie_self, hl01, hl10, hl20, hl02, hl21, hl12, map_zero, map_neg, map_smul, ω,
        B₀.coord_apply, B₀.repr_self, Finsupp.single_apply, smul_eq_mul] <;> norm_num
  have hdim_sl2 : Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) = 3 := by
    rw [Module.finrank_eq_card_basis B₀, Fintype.card_fin]
  refine
    { rankFactor := 1
      hk := by decide
      hrankFactor := by decide
      finrank_eq := hdim_sl2
      subalg := hLie
      finrank_subalg := by
        change Module.finrank ℝ hSub = 1 * 2
        rw [← eSub.finrank_eq, Module.finrank_fin_fun]
      forms := ![θ₁, θ₂]
      isCocycle := fun i ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, hθ₁_eq]
          exact isLieTwoCocycle_exactBilinForm _
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hθ₂_eq]
          exact isLieTwoCocycle_exactBilinForm _
      iInf_ker_eq_bot := by
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_iInf] at hx
        have h0 := LinearMap.mem_ker.mp (hx 0)
        have h1 := LinearMap.mem_ker.mp (hx 1)
        apply B₀.repr.injective
        rw [map_zero]
        ext j
        rw [Finsupp.zero_apply]
        fin_cases j
        · have := LinearMap.congr_fun h1 (B₀ 1)
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, θ₂, wedgeDual_apply,
            LinearMap.zero_apply, ω, B₀.coord_apply, B₀.repr_self, Finsupp.single_apply] at this
          norm_num at this
          exact this
        · have := LinearMap.congr_fun h1 (B₀ 0)
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, θ₂, wedgeDual_apply,
            LinearMap.zero_apply, ω, B₀.coord_apply, B₀.repr_self, Finsupp.single_apply] at this
          norm_num at this
          exact this
        · have hx0_eq := LinearMap.congr_fun h1 (B₀ 1)
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, θ₂, wedgeDual_apply,
            LinearMap.zero_apply, ω, B₀.coord_apply, B₀.repr_self, Finsupp.single_apply] at hx0_eq
          norm_num at hx0_eq
          have := LinearMap.congr_fun h0 (B₀ 1)
          simp only [Matrix.cons_val_zero, θ₁, LinearMap.add_apply, LinearMap.smul_apply,
            wedgeDual_apply, LinearMap.zero_apply, ω, B₀.coord_apply, B₀.repr_self,
            Finsupp.single_apply, smul_eq_mul] at this
          norm_num [hx0_eq] at this
          exact this
      isotropic := fun i {u v} hu hv ↦ by
        have hu1 : ω 1 u = 0 := LinearMap.mem_ker.mp hu
        have hv1 : ω 1 v = 0 := LinearMap.mem_ker.mp hv
        fin_cases i <;> simp [θ₁, θ₂, hu1, hv1] }

end Examples

end Papers.arxiv_2302_09660

end
