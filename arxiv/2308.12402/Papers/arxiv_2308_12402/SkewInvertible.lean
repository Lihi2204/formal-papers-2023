module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masood Aryapoor, "Skew-convex function
   rings and evaluation of skew rational functions", arXiv:2308.12402,
   https://arxiv.org/abs/2308.12402, DOI: https://doi.org/10.1080/00927872.2024.2324307.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Papers.arxiv_2308_12402.SkewConvexRing

/-!
# Structure of Skew-Convex Function Rings and Skew-Invertible Functions

For a division ring `K` and types `X, Y` equipped with left actions of `Kˣ`, this module
establishes the structural decomposition and endomorphism-ring classification of skew-convex
function rings, followed by the theory of skew-invertible functions with respect to the left skew
product `SkewConvex.leftSkewProd`.

## Main declarations

- `SkewConvex.IsSkewConvex.comp_of_equivariant`, `SkewConvex.pullbackRingHom`,
  `SkewConvex.pullbackRingEquiv`: pullback of skew-convex functions along `Kˣ`-equivariant maps is
  a ring homomorphism (and a ring isomorphism for equivariant bijections).
- `SkewConvex.orbitProdRingEquiv`: ring isomorphism decomposing `SkewConvexRing K X` as the direct
  product `∀ ω : MulAction.orbitRel.Quotient Kˣ X, SkewConvexRing K ω.orbit` over all `Kˣ`-orbits.
- `SkewConvex.IsRightGLinear`, `SkewConvex.RightGLinearEndSubring`, `SkewConvex.RightGLinearEnd`:
  right `G`-linear operators `K → K` for a subgroup `G : Subgroup Kˣ`, forming a subring of
  `AddMonoid.End K`.
- `SkewConvex.isSkewConvex_quotient_iff`, `SkewConvex.isSkewConvex_quotient_iff_exists`:
  characterization of skew-convex functions `Kˣ ⧸ G → K` via unique right `G`-linear operators.
- `SkewConvex.skewConvexRingQuotientEquivEnd`, `SkewConvex.skewConvexRingOrbitEquivEnd`,
  `SkewConvex.skewConvexRingEquivEndOfIsPretransitive`:
  ring isomorphisms `SkewConvexRing K (Kˣ ⧸ G) ≃+* RightGLinearEndSubring K G`,
  `SkewConvexRing K (MulAction.orbit Kˣ x₀) ≃+*`
  `RightGLinearEndSubring K (MulAction.stabilizer Kˣ x₀)`, and
  `SkewConvexRing K X ≃+* RightGLinearEndSubring K (MulAction.stabilizer Kˣ x₀)` for pretransitive
  `Kˣ`-actions.
- `SkewConvex.IsSkewInvertible`, `SkewConvex.skewInv`: two-sided invertibility and inverse
  `f^{\langle -1 \rangle}` with respect to `leftSkewProd`.
- `SkewConvex.IsSkewConvex.skewInv`, `SkewConvex.isUnit_skewConvexRing_iff`: closure of
  skew-convexity under taking skew inverses, identifying units of `SkewConvexRing K X` with
  skew-invertible elements.
- `SkewConvex.exists_leftSkewProd_eq_one_right_iff`,
  `SkewConvex.exists_leftSkewProd_eq_one_left_iff`, `SkewConvex.isSkewInvertible_iff`:
  pointwise and dynamical (`x ↦ f(x) • x`) characterizations of right, left, and two-sided skew
  invertibility.
- `SkewConvex.IsSkewConvex.isSkewInvertible_iff`: a skew-convex function `f : X → K` is skew
  invertible if and only if it is nowhere zero and admits an orbit-wise right inverse witness at
  every point.

## Source correspondence

- `SkewConvexFunctionRings.tex`:
  - Proposition `\label{(P)actionpreserving}` (lines 157–164):
    `SkewConvex.IsSkewConvex.comp_of_equivariant`, `SkewConvex.pullbackRingHom`.
  - Proposition `\label{(P)structure}` (lines 166–171):
    `SkewConvex.orbitProdRingEquiv`.
  - Right `G`-linear operator definition (line 174):
    `SkewConvex.IsRightGLinear`, `SkewConvex.RightGLinearEndSubring`.
  - Proposition `\label{(P)transitive}` (lines 175–190):
    `SkewConvex.isSkewConvex_quotient_iff`, `SkewConvex.isSkewConvex_quotient_iff_exists`,
    `SkewConvex.skewConvexRingQuotientEquivEnd`, `SkewConvex.skewConvexRingOrbitEquivEnd`,
    `SkewConvex.skewConvexRingEquivEndOfIsPretransitive`.
  - Skew-invertible function and skew-inverse definitions (line 206):
    `SkewConvex.IsSkewInvertible`, `SkewConvex.isSkewInvertible_iff_isUnit_skewFuncMonoid`,
    `SkewConvex.skewInv`.
  - Lemma `\label{(L)Inverseofc-invariant}` (lines 207–216):
    `SkewConvex.IsSkewConvex.skewInv`, `SkewConvex.isUnit_skewConvexRing_iff`.
  - Lemma `\label{(L)Invertibility}` (lines 218–233):
    `SkewConvex.exists_leftSkewProd_eq_one_right_iff`,
    `SkewConvex.exists_leftSkewProd_eq_one_left_iff`,
    `SkewConvex.isSkewInvertible_iff`.
  - Proposition `\label{(P)inverserightinverse}` (lines 238–250):
    `SkewConvex.IsSkewConvex.isSkewInvertible_iff`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_12402

namespace SkewConvex

section EquivariantPullback

variable {K : Type*} [DivisionRing K] {X Y : Type*} [MulAction Kˣ X] [MulAction Kˣ Y]

/-- Pulling back two functions along a `Kˣ`-equivariant map `φ : X → Y` commutes with
`leftSkewProd`. -/
lemma leftSkewProd_comp_of_equivariant (f g : Y → K) {φ : X → Y}
    (hφ : ∀ (a : Kˣ) (x : X), φ (a • x) = a • φ x) :
    leftSkewProd (f ∘ φ) (g ∘ φ) = leftSkewProd f g ∘ φ := by
  ext x
  by_cases hg : g (φ x) = 0
  · simp [Function.comp_apply, leftSkewProd_apply, hg]
  · simp [Function.comp_apply, leftSkewProd_apply, hg, hφ]

lemma leftSkewProd_comp_const_of_equivariant (f : Y → K) (a : K) {φ : X → Y}
    (hφ : ∀ (u : Kˣ) (x : X), φ (u • x) = u • φ x) :
    leftSkewProd (f ∘ φ) (Function.const X a) = leftSkewProd f (Function.const Y a) ∘ φ :=
  leftSkewProd_comp_of_equivariant f (Function.const Y a) hφ

/-- Precomposition with a `Kˣ`-equivariant map `φ : X → Y` preserves skew-convexity. -/
theorem IsSkewConvex.comp_of_equivariant {f : Y → K} (hf : IsSkewConvex f) {φ : X → Y}
    (hφ : ∀ (a : Kˣ) (x : X), φ (a • x) = a • φ x) :
    IsSkewConvex (f ∘ φ) := by
  rw [isSkewConvex_def] at hf ⊢
  intro a b
  rw [leftSkewProd_comp_const_of_equivariant f (a + b) hφ,
    leftSkewProd_comp_const_of_equivariant f a hφ,
    leftSkewProd_comp_const_of_equivariant f b hφ, hf a b]
  rfl

/-- Pullback ring homomorphism `SkewConvexRing K Y →+* SkewConvexRing K X` induced by a
`Kˣ`-equivariant map `φ : X → Y`. -/
def pullbackRingHom (φ : X → Y) (hφ : ∀ (a : Kˣ) (x : X), φ (a • x) = a • φ x) :
    SkewConvexRing K Y →+* SkewConvexRing K X where
  toFun f := ⟨f ∘ φ, f.isSkewConvex.comp_of_equivariant hφ⟩
  map_one' := SkewConvexRing.ext fun _ ↦ rfl
  map_mul' f g := SkewConvexRing.ext fun x ↦
    (congrFun (leftSkewProd_comp_of_equivariant f g hφ) x).symm
  map_zero' := SkewConvexRing.ext fun _ ↦ rfl
  map_add' _ _ := SkewConvexRing.ext fun _ ↦ rfl

@[simp, grind =]
lemma pullbackRingHom_apply (φ : X → Y) (hφ : ∀ (a : Kˣ) (x : X), φ (a • x) = a • φ x)
    (f : SkewConvexRing K Y) (x : X) :
    pullbackRingHom φ hφ f x = f (φ x) :=
  rfl

/-- Pullback ring isomorphism `SkewConvexRing K Y ≃+* SkewConvexRing K X` induced by a
`Kˣ`-equivariant bijection `e : X ≃ Y`. -/
def pullbackRingEquiv (e : X ≃ Y) (he : ∀ (a : Kˣ) (x : X), e (a • x) = a • e x) :
    SkewConvexRing K Y ≃+* SkewConvexRing K X where
  toFun := pullbackRingHom e he
  invFun := pullbackRingHom e.symm fun a y ↦
    e.injective <| by rw [e.apply_symm_apply, he, e.apply_symm_apply]
  left_inv f := SkewConvexRing.ext fun y ↦ by simp
  right_inv f := SkewConvexRing.ext fun x ↦ by simp
  map_mul' f g := map_mul (pullbackRingHom e he) f g
  map_add' f g := map_add (pullbackRingHom e he) f g

@[simp, grind =]
lemma pullbackRingEquiv_apply (e : X ≃ Y) (he : ∀ (a : Kˣ) (x : X), e (a • x) = a • e x)
    (f : SkewConvexRing K Y) (x : X) :
    pullbackRingEquiv e he f x = f (e x) :=
  rfl

@[simp, grind =]
lemma pullbackRingEquiv_symm_apply (e : X ≃ Y) (he : ∀ (a : Kˣ) (x : X), e (a • x) = a • e x)
    (f : SkewConvexRing K X) (y : Y) :
    (pullbackRingEquiv e he).symm f y = f (e.symm y) :=
  rfl

end EquivariantPullback

section OrbitDecomposition

variable {K : Type*} [DivisionRing K] {X : Type*} [MulAction Kˣ X]

/-- Ring isomorphism between `SkewConvexRing K X` and the direct product of the skew-convex
function rings `SkewConvexRing K ω.orbit` over all `Kˣ`-orbits `ω` in `X`. -/
def orbitProdRingEquiv :
    SkewConvexRing K X ≃+* ∀ ω : MulAction.orbitRel.Quotient Kˣ X, SkewConvexRing K ω.orbit where
  toFun f ω := pullbackRingHom (Subtype.val : ω.orbit → X) (fun _ _ ↦ rfl) f
  invFun F :=
    ⟨fun x ↦ F (Quotient.mk'' x) ⟨x, MulAction.orbitRel.Quotient.mem_orbit.mpr rfl⟩, by
      let glue : X → K := fun x ↦
        F (Quotient.mk'' x) ⟨x, MulAction.orbitRel.Quotient.mem_orbit.mpr rfl⟩
      have hcoe : ∀ (ω : MulAction.orbitRel.Quotient Kˣ X) (y : ω.orbit), glue y = F ω y := by
        rintro ω ⟨x, hx⟩
        obtain rfl := MulAction.orbitRel.Quotient.mem_orbit.mp hx
        rfl
      rw [isSkewConvex_def]
      intro a b
      ext x
      let ω : MulAction.orbitRel.Quotient Kˣ X := Quotient.mk'' x
      let y : ω.orbit := ⟨x, MulAction.orbitRel.Quotient.mem_orbit.mpr rfl⟩
      have hcomp : glue ∘ (Subtype.val : ω.orbit → X) = F ω := funext (hcoe ω)
      have heval : ∀ c : K,
          leftSkewProd glue (Function.const X c) x =
            leftSkewProd (F ω) (Function.const ω.orbit c) y := by
        intro c
        have h1 := congrFun
          (leftSkewProd_comp_const_of_equivariant glue c
            (φ := (Subtype.val : ω.orbit → X)) (fun _ _ ↦ rfl)) y
        rw [hcomp] at h1
        exact h1.symm
      change leftSkewProd glue (Function.const X (a + b)) x =
        leftSkewProd glue (Function.const X a) x + leftSkewProd glue (Function.const X b) x
      rw [heval (a + b), heval a, heval b]
      exact congrFun ((isSkewConvex_def (F ω)).mp (F ω).isSkewConvex a b) y⟩
  left_inv f := SkewConvexRing.ext fun _ ↦ rfl
  right_inv F := funext fun ω ↦ SkewConvexRing.ext fun ⟨x, hx⟩ ↦ by
    obtain rfl := MulAction.orbitRel.Quotient.mem_orbit.mp hx
    rfl
  map_mul' f g := funext fun ω ↦
    map_mul (pullbackRingHom (Subtype.val : ω.orbit → X) fun _ _ ↦ rfl) f g
  map_add' f g := funext fun ω ↦
    map_add (pullbackRingHom (Subtype.val : ω.orbit → X) fun _ _ ↦ rfl) f g

@[simp, grind =]
lemma orbitProdRingEquiv_apply (f : SkewConvexRing K X)
    (ω : MulAction.orbitRel.Quotient Kˣ X) (y : ω.orbit) :
    orbitProdRingEquiv f ω y = f y :=
  rfl

lemma orbitProdRingEquiv_symm_apply_coe
    (F : ∀ ω : MulAction.orbitRel.Quotient Kˣ X, SkewConvexRing K ω.orbit)
    (ω : MulAction.orbitRel.Quotient Kˣ X) (y : ω.orbit) :
    orbitProdRingEquiv.symm F y = F ω y := by
  rcases y with ⟨x, hx⟩
  obtain rfl := MulAction.orbitRel.Quotient.mem_orbit.mp hx
  rfl

@[simp, grind =]
lemma orbitProdRingEquiv_symm_apply
    (F : ∀ ω : MulAction.orbitRel.Quotient Kˣ X, SkewConvexRing K ω.orbit) (x : X) :
    orbitProdRingEquiv.symm F x =
      F (Quotient.mk'' x) ⟨x, MulAction.orbitRel.Quotient.mem_orbit.mpr rfl⟩ :=
  rfl

end OrbitDecomposition

section RightGLinearDefs

variable {K : Type*} [DivisionRing K]

/-- A map `φ : K → K` is right `G`-linear for a subgroup `G : Subgroup Kˣ` if
`φ (a - b) = φ a - φ b` for all `a, b : K` and `φ (a * c) = φ a * c` for all `a : K` and
`c ∈ G`. -/
def IsRightGLinear (G : Subgroup Kˣ) (φ : K → K) : Prop :=
  (∀ a b : K, φ (a - b) = φ a - φ b) ∧
    ∀ (a : K) (c : Kˣ), c ∈ G → φ (a * (c : K)) = φ a * (c : K)

lemma isRightGLinear_def (G : Subgroup Kˣ) (φ : K → K) :
    IsRightGLinear G φ ↔
      (∀ a b : K, φ (a - b) = φ a - φ b) ∧
        ∀ (a : K) (c : Kˣ), c ∈ G → φ (a * (c : K)) = φ a * (c : K) :=
  Iff.rfl

lemma IsRightGLinear.map_sub {G : Subgroup Kˣ} {φ : K → K} (hφ : IsRightGLinear G φ) (a b : K) :
    φ (a - b) = φ a - φ b :=
  hφ.1 a b

lemma IsRightGLinear.map_zero {G : Subgroup Kˣ} {φ : K → K} (hφ : IsRightGLinear G φ) :
    φ 0 = 0 := by
  have h := hφ.1 0 0
  rwa [sub_self, sub_self] at h

lemma IsRightGLinear.map_neg {G : Subgroup Kˣ} {φ : K → K} (hφ : IsRightGLinear G φ) (a : K) :
    φ (-a) = -φ a := by
  rw [← zero_sub, hφ.map_sub, hφ.map_zero, zero_sub]

lemma IsRightGLinear.map_add {G : Subgroup Kˣ} {φ : K → K} (hφ : IsRightGLinear G φ) (a b : K) :
    φ (a + b) = φ a + φ b := by
  rw [← sub_neg_eq_add, hφ.map_sub, hφ.map_neg, sub_neg_eq_add]

lemma IsRightGLinear.map_mul_mem {G : Subgroup Kˣ} {φ : K → K} (hφ : IsRightGLinear G φ)
    (a : K) {c : Kˣ} (hc : c ∈ G) :
    φ (a * (c : K)) = φ a * (c : K) :=
  hφ.2 a c hc

end RightGLinearDefs

/-- Subring of `AddMonoid.End K` consisting of all right `G`-linear additive endomorphisms of `K`
for a subgroup `G : Subgroup Kˣ`. -/
def RightGLinearEndSubring (K : Type*) [DivisionRing K] (G : Subgroup Kˣ) :
    Subring (AddMonoid.End K) where
  carrier := {φ : AddMonoid.End K | IsRightGLinear G φ}
  mul_mem' {φ ψ} hφ hψ := ⟨fun a b ↦ map_sub (φ * ψ) a b, fun a c hc ↦ by
    change φ (ψ (a * (c : K))) = φ (ψ a) * (c : K)
    rw [hψ.map_mul_mem a hc, hφ.map_mul_mem (ψ a) hc]⟩
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  add_mem' {φ ψ} hφ hψ := ⟨fun a b ↦ map_sub (φ + ψ) a b, fun a c hc ↦ by
    change φ (a * (c : K)) + ψ (a * (c : K)) = (φ a + ψ a) * (c : K)
    rw [hφ.map_mul_mem a hc, hψ.map_mul_mem a hc, add_mul]⟩
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  neg_mem' {φ} hφ := ⟨fun a b ↦ map_sub (-φ) a b, fun a c hc ↦ by
    change -φ (a * (c : K)) = (-φ a) * (c : K)
    rw [hφ.map_mul_mem a hc, neg_mul]⟩

/-- Type of right `G`-linear operators `K →+ K`, equipped with its canonical ring structure as a
subring of `AddMonoid.End K`. -/
abbrev RightGLinearEnd (K : Type*) [DivisionRing K] (G : Subgroup Kˣ) : Type _ :=
  RightGLinearEndSubring K G

section TransitiveQuotient

variable {K : Type*} [DivisionRing K]

@[simp, grind =]
lemma mem_rightGLinearEndSubring_iff (G : Subgroup Kˣ) (φ : AddMonoid.End K) :
    φ ∈ RightGLinearEndSubring K G ↔ IsRightGLinear G φ :=
  Iff.rfl

/-- Auxiliary map `K → K` associated to `f : Kˣ ⧸ G → K`, sending `0` to `0` and `a ≠ 0` to
`f (Units.mk0 a ha : Kˣ ⧸ G) * a`. -/
private def quotientAssocFun (G : Subgroup Kˣ) (f : Kˣ ⧸ G → K) (a : K) : K :=
  @dite _ (a = 0) (Classical.propDecidable _) (fun _ ↦ 0)
    (fun ha ↦ f (Units.mk0 a ha : Kˣ ⧸ G) * a)

private lemma quotientAssocFun_zero (G : Subgroup Kˣ) (f : Kˣ ⧸ G → K) :
    quotientAssocFun G f 0 = 0 := by
  simp [quotientAssocFun]

private lemma quotientAssocFun_coe_unit (G : Subgroup Kˣ) (f : Kˣ ⧸ G → K) (x : Kˣ) :
    quotientAssocFun G f (x : K) = f (x : Kˣ ⧸ G) * (x : K) := by
  have hx : (x : K) ≠ 0 := x.ne_zero
  have hu : Units.mk0 (x : K) hx = x := by ext; rfl
  simp [quotientAssocFun, hu]

private lemma quotientAssocFun_mul_mem (G : Subgroup Kˣ) (f : Kˣ ⧸ G → K) (a : K) {c : Kˣ}
    (hc : c ∈ G) :
    quotientAssocFun G f (a * (c : K)) = quotientAssocFun G f a * (c : K) := by
  by_cases ha : a = 0
  · simp [ha, quotientAssocFun_zero]
  · let u : Kˣ := Units.mk0 a ha
    have hu : (u : K) = a := rfl
    have huc_coe : ((u * c : Kˣ) : K) = a * (c : K) := rfl
    have hcoset : ((u * c : Kˣ) : Kˣ ⧸ G) = (u : Kˣ ⧸ G) := by
      symm
      rw [QuotientGroup.eq, inv_mul_cancel_left]
      exact hc
    rw [← huc_coe, quotientAssocFun_coe_unit, hcoset, huc_coe, ← hu, quotientAssocFun_coe_unit,
      mul_assoc]

private lemma leftSkewProd_const_quotient_apply (G : Subgroup Kˣ) (f : Kˣ ⧸ G → K) (a : K)
    (x : Kˣ) :
    leftSkewProd f (Function.const (Kˣ ⧸ G) a) (x : Kˣ ⧸ G) =
      quotientAssocFun G f (a * (x : K)) * (↑x⁻¹ : K) := by
  by_cases ha : a = 0
  · simp [leftSkewProd_apply, ha, quotientAssocFun_zero]
  · have hca : Function.const (Kˣ ⧸ G) a (x : Kˣ ⧸ G) ≠ 0 := ha
    rw [leftSkewProd_of_ne_zero hca]
    let u : Kˣ := Units.mk0 a ha
    have hu_mk : Units.mk0 (Function.const (Kˣ ⧸ G) a (x : Kˣ ⧸ G)) hca = u := by ext; rfl
    have hsmul : u • (x : Kˣ ⧸ G) = ((u * x : Kˣ) : Kˣ ⧸ G) := rfl
    have hcoe : ((u * x : Kˣ) : K) = a * (x : K) := rfl
    rw [hu_mk, hsmul, ← hcoe, quotientAssocFun_coe_unit]
    simp [Function.const_apply, hcoe, mul_assoc]

private lemma leftSkewProd_const_quotient_one (G : Subgroup Kˣ) (f : Kˣ ⧸ G → K) (a : K) :
    leftSkewProd f (Function.const (Kˣ ⧸ G) a) ((1 : Kˣ) : Kˣ ⧸ G) = quotientAssocFun G f a := by
  simpa using leftSkewProd_const_quotient_apply G f a 1

private lemma quotientAssocFun_eq_of_spec (G : Subgroup Kˣ) (f : Kˣ ⧸ G → K) {φ : K → K}
    (hφ0 : φ 0 = 0) (hfφ : ∀ x : Kˣ, f (x : Kˣ ⧸ G) = φ (x : K) * (↑x⁻¹ : K)) (a : K) :
    quotientAssocFun G f a = φ a := by
  by_cases ha : a = 0
  · rw [ha, quotientAssocFun_zero, hφ0]
  · let x : Kˣ := Units.mk0 a ha
    have hx : (x : K) = a := rfl
    rw [← hx, quotientAssocFun_coe_unit, hfφ x, mul_assoc, Units.inv_mul, mul_one]

/-- For a right `G`-linear map `φ : K → K`, the expression `φ (x : K) * (↑x⁻¹ : K)` is constant on
each left coset of `G` in `Kˣ`. -/
lemma IsRightGLinear.mul_inv_eq_of_leftRel {G : Subgroup Kˣ} {φ : K → K}
    (hφ : IsRightGLinear G φ) {x₁ x₂ : Kˣ} (hrel : QuotientGroup.leftRel G x₁ x₂) :
    φ (x₁ : K) * (↑x₁⁻¹ : K) = φ (x₂ : K) * (↑x₂⁻¹ : K) := by
  have hc : x₁⁻¹ * x₂ ∈ G := QuotientGroup.leftRel_apply.mp hrel
  set c : Kˣ := x₁⁻¹ * x₂
  have hx₂ : x₂ = x₁ * c := by simp [c]
  have hx₂_coe : (x₂ : K) = (x₁ : K) * (c : K) := by rw [hx₂, Units.val_mul]
  have hx₂_inv : (↑x₂⁻¹ : K) = (↑c⁻¹ : K) * (↑x₁⁻¹ : K) := by
    rw [hx₂, mul_inv_rev, Units.val_mul]
  symm
  calc
    φ (x₂ : K) * (↑x₂⁻¹ : K)
        = φ ((x₁ : K) * (c : K)) * ((↑c⁻¹ : K) * (↑x₁⁻¹ : K)) := by rw [hx₂_coe, hx₂_inv]
    _ = φ (x₁ : K) * (c : K) * ((↑c⁻¹ : K) * (↑x₁⁻¹ : K)) := by
          rw [hφ.map_mul_mem (x₁ : K) hc]
    _ = φ (x₁ : K) * ((c : K) * (↑c⁻¹ : K)) * (↑x₁⁻¹ : K) := by simp only [mul_assoc]
    _ = φ (x₁ : K) * (↑x₁⁻¹ : K) := by rw [Units.mul_inv, mul_one]

/-- Under the left action of `Kˣ` on the left-coset space `Kˣ ⧸ G`, a function `f : Kˣ ⧸ G → K` is
skew-convex if and only if there exists a unique right `G`-linear map `φ : K → K` satisfying
`f (x : Kˣ ⧸ G) = φ (x : K) * (↑x⁻¹ : K)` for all `x : Kˣ`. -/
theorem isSkewConvex_quotient_iff (G : Subgroup Kˣ) (f : Kˣ ⧸ G → K) :
    IsSkewConvex f ↔
      ∃! φ : K → K, IsRightGLinear G φ ∧ ∀ x : Kˣ, f (x : Kˣ ⧸ G) = φ (x : K) * (↑x⁻¹ : K) := by
  constructor
  · intro hf
    have hadd : ∀ a b : K,
        quotientAssocFun G f (a + b) = quotientAssocFun G f a + quotientAssocFun G f b := by
      intro a b
      rw [← leftSkewProd_const_quotient_one, ← leftSkewProd_const_quotient_one,
        ← leftSkewProd_const_quotient_one]
      exact congrFun ((isSkewConvex_def f).mp hf a b) ((1 : Kˣ) : Kˣ ⧸ G)
    let φ_hom : K →+ K := AddMonoidHom.mk' (quotientAssocFun G f) hadd
    have hlin : IsRightGLinear G (quotientAssocFun G f) :=
      ⟨fun a b ↦ map_sub φ_hom a b, fun a c hc ↦ quotientAssocFun_mul_mem G f a hc⟩
    refine ⟨quotientAssocFun G f, ⟨hlin, fun x ↦ ?_⟩, fun ψ ⟨hψ_lin, hψ_eq⟩ ↦ ?_⟩
    · rw [quotientAssocFun_coe_unit, mul_assoc, Units.mul_inv, mul_one]
    · ext a
      exact (quotientAssocFun_eq_of_spec G f hψ_lin.map_zero hψ_eq a).symm
  · rintro ⟨φ, ⟨hφ_lin, hφ_eq⟩, -⟩
    have hφ_assoc : ∀ a : K, quotientAssocFun G f a = φ a :=
      quotientAssocFun_eq_of_spec G f hφ_lin.map_zero hφ_eq
    rw [isSkewConvex_def]
    intro a b
    ext q
    induction q using Quotient.inductionOn' with | _ x =>
    change leftSkewProd f (Function.const (Kˣ ⧸ G) (a + b)) (x : Kˣ ⧸ G) =
      leftSkewProd f (Function.const (Kˣ ⧸ G) a) (x : Kˣ ⧸ G) +
        leftSkewProd f (Function.const (Kˣ ⧸ G) b) (x : Kˣ ⧸ G)
    simp only [leftSkewProd_const_quotient_apply, hφ_assoc, add_mul, hφ_lin.map_add]

/-- Existential form of `isSkewConvex_quotient_iff`: `f : Kˣ ⧸ G → K` is skew-convex if and only if
there exists a right `G`-linear map `φ : K → K` satisfying
`f (x : Kˣ ⧸ G) = φ (x : K) * (↑x⁻¹ : K)` for all `x : Kˣ`. -/
theorem isSkewConvex_quotient_iff_exists (G : Subgroup Kˣ) (f : Kˣ ⧸ G → K) :
    IsSkewConvex f ↔
      ∃ φ : K → K, IsRightGLinear G φ ∧ ∀ x : Kˣ, f (x : Kˣ ⧸ G) = φ (x : K) * (↑x⁻¹ : K) := by
  constructor
  · intro hf
    obtain ⟨φ, hφ, -⟩ := (isSkewConvex_quotient_iff G f).mp hf
    exact ⟨φ, hφ⟩
  · rintro ⟨φ, hφ⟩
    exact (isSkewConvex_quotient_iff G f).mpr <| by
      have hf : IsSkewConvex f := by
        have hφ_assoc : ∀ a : K, quotientAssocFun G f a = φ a :=
          quotientAssocFun_eq_of_spec G f hφ.1.map_zero hφ.2
        rw [isSkewConvex_def]
        intro a b
        ext q
        induction q using Quotient.inductionOn' with | _ x =>
        change leftSkewProd f (Function.const (Kˣ ⧸ G) (a + b)) (x : Kˣ ⧸ G) =
          leftSkewProd f (Function.const (Kˣ ⧸ G) a) (x : Kˣ ⧸ G) +
            leftSkewProd f (Function.const (Kˣ ⧸ G) b) (x : Kˣ ⧸ G)
        simp only [leftSkewProd_const_quotient_apply, hφ_assoc, add_mul, hφ.1.map_add]
      exact (isSkewConvex_quotient_iff G f).mp hf

/-- Ring isomorphism between `SkewConvexRing K (Kˣ ⧸ G)` and the subring
`RightGLinearEndSubring K G` of right `G`-linear additive endomorphisms of `K`. -/
def skewConvexRingQuotientEquivEnd (G : Subgroup Kˣ) :
    SkewConvexRing K (Kˣ ⧸ G) ≃+* RightGLinearEndSubring K G where
  toFun f :=
    let φ_hom : AddMonoid.End K :=
      AddMonoidHom.mk'
        (fun a ↦ leftSkewProd f (Function.const (Kˣ ⧸ G) a) ((1 : Kˣ) : Kˣ ⧸ G))
        fun a b ↦ congrFun ((isSkewConvex_def f).mp f.isSkewConvex a b) ((1 : Kˣ) : Kˣ ⧸ G)
    ⟨φ_hom, ⟨fun a b ↦ map_sub φ_hom a b, fun a c hc ↦ by
      change leftSkewProd f (Function.const (Kˣ ⧸ G) (a * (c : K))) ((1 : Kˣ) : Kˣ ⧸ G) =
        leftSkewProd f (Function.const (Kˣ ⧸ G) a) ((1 : Kˣ) : Kˣ ⧸ G) * (c : K)
      rw [leftSkewProd_const_quotient_one, leftSkewProd_const_quotient_one,
        quotientAssocFun_mul_mem G f a hc]⟩⟩
  invFun φ :=
    ⟨fun q : Kˣ ⧸ G ↦ Quotient.liftOn' q (fun x : Kˣ ↦ φ.1 (x : K) * (↑x⁻¹ : K))
        fun _ _ hrel ↦ φ.2.mul_inv_eq_of_leftRel hrel,
      (isSkewConvex_quotient_iff_exists G _).mpr ⟨φ.1, φ.2, fun _ ↦ rfl⟩⟩
  left_inv f := by
    ext q
    induction q using Quotient.inductionOn' with | _ x =>
    change leftSkewProd f (Function.const (Kˣ ⧸ G) (x : K)) ((1 : Kˣ) : Kˣ ⧸ G) * (↑x⁻¹ : K) =
      f (x : Kˣ ⧸ G)
    rw [leftSkewProd_const_quotient_one, quotientAssocFun_coe_unit, mul_assoc, Units.mul_inv,
      mul_one]
  right_inv φ := by
    ext a
    change leftSkewProd
      (fun q : Kˣ ⧸ G ↦ Quotient.liftOn' q (fun x : Kˣ ↦ φ.1 (x : K) * (↑x⁻¹ : K))
        fun _ _ hrel ↦ φ.2.mul_inv_eq_of_leftRel hrel)
      (Function.const (Kˣ ⧸ G) a) ((1 : Kˣ) : Kˣ ⧸ G) = φ.1 a
    rw [leftSkewProd_const_quotient_one]
    exact quotientAssocFun_eq_of_spec G _ φ.2.map_zero (fun _ ↦ rfl) a
  map_mul' f g := by
    ext a
    change leftSkewProd (leftSkewProd f g) (Function.const (Kˣ ⧸ G) a) ((1 : Kˣ) : Kˣ ⧸ G) =
      leftSkewProd f
        (Function.const (Kˣ ⧸ G)
          (leftSkewProd g (Function.const (Kˣ ⧸ G) a) ((1 : Kˣ) : Kˣ ⧸ G)))
        ((1 : Kˣ) : Kˣ ⧸ G)
    rw [leftSkewProd_assoc, leftSkewProd_apply_eq_const]
  map_add' f g := by
    ext a
    exact congrFun (leftSkewProd_add_left f g (Function.const (Kˣ ⧸ G) a)) ((1 : Kˣ) : Kˣ ⧸ G)

@[simp, grind =]
lemma skewConvexRingQuotientEquivEnd_apply_coe_unit (G : Subgroup Kˣ)
    (f : SkewConvexRing K (Kˣ ⧸ G)) (x : Kˣ) :
    (skewConvexRingQuotientEquivEnd G f : AddMonoid.End K) (x : K) =
      f (x : Kˣ ⧸ G) * (x : K) :=
  (leftSkewProd_const_quotient_one G f (x : K)).trans (quotientAssocFun_coe_unit G f x)

@[simp, grind =]
lemma skewConvexRingQuotientEquivEnd_symm_apply_coe_unit (G : Subgroup Kˣ)
    (φ : RightGLinearEndSubring K G) (x : Kˣ) :
    (skewConvexRingQuotientEquivEnd G).symm φ (x : Kˣ ⧸ G) = φ.1 (x : K) * (↑x⁻¹ : K) :=
  rfl

section OrbitEquivEnd

variable {X : Type*} [MulAction Kˣ X]

/-- Ring isomorphism between the skew-convex function ring
`SkewConvexRing K (MulAction.orbit Kˣ x₀)` on the `Kˣ`-orbit of `x₀ : X` and the right
`stabilizer Kˣ x₀`-linear endomorphism ring
`RightGLinearEndSubring K (MulAction.stabilizer Kˣ x₀)`. -/
def skewConvexRingOrbitEquivEnd (x₀ : X) :
    SkewConvexRing K (MulAction.orbit Kˣ x₀) ≃+*
      RightGLinearEndSubring K (MulAction.stabilizer Kˣ x₀) :=
  let e : Kˣ ⧸ MulAction.stabilizer Kˣ x₀ ≃ MulAction.orbit Kˣ x₀ :=
    (MulAction.orbitEquivQuotientStabilizer Kˣ x₀).symm
  have he : ∀ (a : Kˣ) (q : Kˣ ⧸ MulAction.stabilizer Kˣ x₀), e (a • q) = a • e q := fun a q ↦ by
    induction q using Quotient.inductionOn' with | _ b =>
    ext
    exact mul_smul a b x₀
  (pullbackRingEquiv e he).trans (skewConvexRingQuotientEquivEnd (MulAction.stabilizer Kˣ x₀))

/-- When `Kˣ` acts pretransitively on `X`, choosing any basepoint `x₀ : X` yields a canonical ring
isomorphism between `SkewConvexRing K X` and the right `stabilizer Kˣ x₀`-linear endomorphism ring
`RightGLinearEndSubring K (MulAction.stabilizer Kˣ x₀)`. -/
def skewConvexRingEquivEndOfIsPretransitive [MulAction.IsPretransitive Kˣ X] (x₀ : X) :
    SkewConvexRing K X ≃+* RightGLinearEndSubring K (MulAction.stabilizer Kˣ x₀) :=
  let e : MulAction.orbit Kˣ x₀ ≃ X :=
    Equiv.subtypeUnivEquiv fun x ↦ MulAction.exists_smul_eq Kˣ x₀ x
  (pullbackRingEquiv e fun _ _ ↦ rfl).trans (skewConvexRingOrbitEquivEnd x₀)

@[simp, grind =]
lemma skewConvexRingEquivEndOfIsPretransitive_apply_coe_unit [MulAction.IsPretransitive Kˣ X]
    (x₀ : X) (f : SkewConvexRing K X) (x : Kˣ) :
    (skewConvexRingEquivEndOfIsPretransitive x₀ f : AddMonoid.End K) (x : K) =
      f (x • x₀) * (x : K) := by
  let eQ : Kˣ ⧸ MulAction.stabilizer Kˣ x₀ ≃ MulAction.orbit Kˣ x₀ :=
    (MulAction.orbitEquivQuotientStabilizer Kˣ x₀).symm
  have heQ : ∀ (c : Kˣ) (q : Kˣ ⧸ MulAction.stabilizer Kˣ x₀), eQ (c • q) = c • eQ q :=
    fun c q ↦ by
      induction q using Quotient.inductionOn' with | _ b =>
      exact Subtype.ext (mul_smul c b x₀)
  let eX : MulAction.orbit Kˣ x₀ ≃ X :=
    Equiv.subtypeUnivEquiv fun y ↦ MulAction.exists_smul_eq Kˣ x₀ y
  have h : skewConvexRingEquivEndOfIsPretransitive x₀ f =
      skewConvexRingQuotientEquivEnd (MulAction.stabilizer Kˣ x₀)
        (pullbackRingEquiv eQ heQ (pullbackRingEquiv eX (fun _ _ ↦ rfl) f)) := rfl
  rw [h, skewConvexRingQuotientEquivEnd_apply_coe_unit, pullbackRingEquiv_apply]
  rfl

@[simp, grind =]
lemma skewConvexRingEquivEndOfIsPretransitive_symm_apply_smul [MulAction.IsPretransitive Kˣ X]
    (x₀ : X) (φ : RightGLinearEndSubring K (MulAction.stabilizer Kˣ x₀)) (x : Kˣ) :
    (skewConvexRingEquivEndOfIsPretransitive x₀).symm φ (x • x₀) =
      φ.1 (x : K) * (↑x⁻¹ : K) := by
  let eQ : Kˣ ⧸ MulAction.stabilizer Kˣ x₀ ≃ MulAction.orbit Kˣ x₀ :=
    (MulAction.orbitEquivQuotientStabilizer Kˣ x₀).symm
  have heQ : ∀ (c : Kˣ) (q : Kˣ ⧸ MulAction.stabilizer Kˣ x₀), eQ (c • q) = c • eQ q :=
    fun c q ↦ by
      induction q using Quotient.inductionOn' with | _ b =>
      exact Subtype.ext (mul_smul c b x₀)
  let eX : MulAction.orbit Kˣ x₀ ≃ X :=
    Equiv.subtypeUnivEquiv fun y ↦ MulAction.exists_smul_eq Kˣ x₀ y
  change ((pullbackRingEquiv eQ heQ).symm
      ((skewConvexRingQuotientEquivEnd (MulAction.stabilizer Kˣ x₀)).symm φ))
        (eX.symm (x • x₀)) = φ.1 (x : K) * (↑x⁻¹ : K)
  rw [pullbackRingEquiv_symm_apply]
  have he : eQ.symm (eX.symm (x • x₀)) = (x : Kˣ ⧸ MulAction.stabilizer Kˣ x₀) := by
    apply eQ.injective
    rw [eQ.apply_symm_apply]
    exact Subtype.ext rfl
  rw [he, skewConvexRingQuotientEquivEnd_symm_apply_coe_unit]

end OrbitEquivEnd

end TransitiveQuotient

section SkewInvertible

variable {K : Type*} [DivisionRing K] {X : Type*} [MulAction Kˣ X]

/-- A function `f : X → K` is skew-invertible if it admits a two-sided inverse with respect to
`leftSkewProd`. -/
def IsSkewInvertible (f : X → K) : Prop :=
  ∃ g : X → K, leftSkewProd f g = 1 ∧ leftSkewProd g f = 1

lemma isSkewInvertible_def (f : X → K) :
    IsSkewInvertible f ↔ ∃ g : X → K, leftSkewProd f g = 1 ∧ leftSkewProd g f = 1 :=
  Iff.rfl

/-- Skew-invertibility of `f : X → K` is equivalent to `SkewFuncMonoid.ofFun f` being a unit in
`SkewFuncMonoid K X`. -/
lemma isSkewInvertible_iff_isUnit_skewFuncMonoid (f : X → K) :
    IsSkewInvertible f ↔ IsUnit (SkewFuncMonoid.ofFun f) := by
  constructor
  · rintro ⟨g, hfg, hgf⟩
    exact ⟨⟨⟨f⟩, ⟨g⟩, SkewFuncMonoid.ext hfg, SkewFuncMonoid.ext hgf⟩, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨(↑u⁻¹ : SkewFuncMonoid K X).toFun, ?_, ?_⟩
    · have h := congrArg SkewFuncMonoid.toFun u.val_inv
      rwa [hu, SkewFuncMonoid.toFun_mul, SkewFuncMonoid.toFun_one] at h
    · have h := congrArg SkewFuncMonoid.toFun u.inv_val
      rwa [hu, SkewFuncMonoid.toFun_mul, SkewFuncMonoid.toFun_one] at h

/-- Left-right inverse coincidence for `leftSkewProd`: if `g₁ ⋄ f = 1` and `f ⋄ g₂ = 1`, then
`g₁ = g₂`. -/
lemma eq_of_leftSkewProd_eq_one_left_right {f g₁ g₂ : X → K}
    (hg₁ : leftSkewProd g₁ f = 1) (hg₂ : leftSkewProd f g₂ = 1) :
    g₁ = g₂ := by
  calc
    g₁ = leftSkewProd g₁ 1 := (leftSkewProd_one_right g₁).symm
    _ = leftSkewProd g₁ (leftSkewProd f g₂) := by rw [hg₂]
    _ = leftSkewProd (leftSkewProd g₁ f) g₂ := (leftSkewProd_assoc g₁ f g₂).symm
    _ = leftSkewProd 1 g₂ := by rw [hg₁]
    _ = g₂ := leftSkewProd_one_left g₂

/-- The skew inverse `f^{\langle -1 \rangle}` of `f : X → K` with respect to `leftSkewProd` when
`f` is skew-invertible, and `0` otherwise. -/
def skewInv (f : X → K) : X → K :=
  @dite _ (IsSkewInvertible f) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

lemma leftSkewProd_self_skewInv {f : X → K} (hinv : IsSkewInvertible f) :
    leftSkewProd f (skewInv f) = 1 := by
  have hdef : skewInv f = Classical.choose hinv := by simp [skewInv, hinv]
  rw [hdef]
  exact (Classical.choose_spec hinv).1

lemma leftSkewProd_skewInv_self {f : X → K} (hinv : IsSkewInvertible f) :
    leftSkewProd (skewInv f) f = 1 := by
  have hdef : skewInv f = Classical.choose hinv := by simp [skewInv, hinv]
  rw [hdef]
  exact (Classical.choose_spec hinv).2

lemma eq_skewInv_of_leftSkewProd_eq_one_right {f g : X → K} (hinv : IsSkewInvertible f)
    (hfg : leftSkewProd f g = 1) :
    g = skewInv f :=
  (eq_of_leftSkewProd_eq_one_left_right (leftSkewProd_skewInv_self hinv) hfg).symm

lemma eq_skewInv_of_leftSkewProd_eq_one_left {f g : X → K} (hinv : IsSkewInvertible f)
    (hgf : leftSkewProd g f = 1) :
    g = skewInv f :=
  eq_of_leftSkewProd_eq_one_left_right hgf (leftSkewProd_self_skewInv hinv)

/-- Uniqueness of the skew inverse: if `f` is skew-invertible and either `f ⋄ g = 1` or
`g ⋄ f = 1`, then `g = skewInv f`. -/
lemma eq_skewInv_of_leftSkewProd_eq_one {f g : X → K} (hinv : IsSkewInvertible f)
    (h : leftSkewProd f g = 1 ∨ leftSkewProd g f = 1) :
    g = skewInv f :=
  h.elim (eq_skewInv_of_leftSkewProd_eq_one_right hinv)
    (eq_skewInv_of_leftSkewProd_eq_one_left hinv)

lemma IsSkewInvertible.skewInv {f : X → K} (hinv : IsSkewInvertible f) :
    IsSkewInvertible (SkewConvex.skewInv f) :=
  ⟨f, leftSkewProd_skewInv_self hinv, leftSkewProd_self_skewInv hinv⟩

@[simp]
lemma isSkewInvertible_one : IsSkewInvertible (1 : X → K) :=
  ⟨1, leftSkewProd_one_left 1, leftSkewProd_one_left 1⟩

@[simp]
lemma skewInv_one : skewInv (1 : X → K) = 1 :=
  (eq_skewInv_of_leftSkewProd_eq_one_right isSkewInvertible_one (leftSkewProd_one_left 1)).symm

/-- If a skew-convex function `f : X → K` is skew-invertible, then its skew inverse `skewInv f` is
also skew-convex. -/
theorem IsSkewConvex.skewInv {f : X → K} (hf : IsSkewConvex f) (hinv : IsSkewInvertible f) :
    IsSkewConvex (SkewConvex.skewInv f) := by
  rw [← leftSkewProd_add_right_iff_isSkewConvex]
  intro h₁ h₂
  have hfg : SkewConvex.leftSkewProd f (SkewConvex.skewInv f) = 1 :=
    leftSkewProd_self_skewInv hinv
  have hgf : SkewConvex.leftSkewProd (SkewConvex.skewInv f) f = 1 :=
    leftSkewProd_skewInv_self hinv
  have hmul_f :
      SkewConvex.leftSkewProd f (SkewConvex.leftSkewProd (SkewConvex.skewInv f) h₁ +
        SkewConvex.leftSkewProd (SkewConvex.skewInv f) h₂) = h₁ + h₂ := by
    rw [hf.leftSkewProd_add_right, ← leftSkewProd_assoc, ← leftSkewProd_assoc, hfg,
      leftSkewProd_one_left, leftSkewProd_one_left]
  calc
    SkewConvex.leftSkewProd (SkewConvex.skewInv f) (h₁ + h₂)
        = SkewConvex.leftSkewProd (SkewConvex.skewInv f)
            (SkewConvex.leftSkewProd f (SkewConvex.leftSkewProd (SkewConvex.skewInv f) h₁ +
              SkewConvex.leftSkewProd (SkewConvex.skewInv f) h₂)) := by rw [hmul_f]
    _ = SkewConvex.leftSkewProd (SkewConvex.leftSkewProd (SkewConvex.skewInv f) f)
          (SkewConvex.leftSkewProd (SkewConvex.skewInv f) h₁ +
            SkewConvex.leftSkewProd (SkewConvex.skewInv f) h₂) := (leftSkewProd_assoc _ _ _).symm
    _ = SkewConvex.leftSkewProd (SkewConvex.skewInv f) h₁ +
          SkewConvex.leftSkewProd (SkewConvex.skewInv f) h₂ := by rw [hgf, leftSkewProd_one_left]

/-- An element `f : SkewConvexRing K X` is a unit in the ring `SkewConvexRing K X` if and only if
its underlying function `(f : X → K)` is skew-invertible. -/
theorem isUnit_skewConvexRing_iff (f : SkewConvexRing K X) :
    IsUnit f ↔ IsSkewInvertible (f : X → K) := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨(↑u⁻¹ : SkewConvexRing K X), ?_, ?_⟩
    · ext x
      have hx := DFunLike.congr_fun u.val_inv x
      rwa [SkewConvexRing.mul_apply, SkewConvexRing.one_apply] at hx
    · ext x
      have hx := DFunLike.congr_fun u.inv_val x
      rwa [SkewConvexRing.mul_apply, SkewConvexRing.one_apply] at hx
  · intro hinv
    let g : SkewConvexRing K X := ⟨skewInv f, f.isSkewConvex.skewInv hinv⟩
    refine ⟨⟨f, g, ?_, ?_⟩, rfl⟩
    · exact SkewConvexRing.ext (congrFun (leftSkewProd_self_skewInv hinv))
    · exact SkewConvexRing.ext (congrFun (leftSkewProd_skewInv_self hinv))

/-- For `f : X → K`, there exists `g : X → K` satisfying `f ⋄ g = 1` if and only if for every
`x : X` there exists `a : Kˣ` such that `f (a • x) = (↑a⁻¹ : K)`. -/
theorem exists_leftSkewProd_eq_one_right_iff (f : X → K) :
    (∃ g : X → K, leftSkewProd f g = 1) ↔ ∀ x : X, ∃ a : Kˣ, f (a • x) = (↑a⁻¹ : K) := by
  constructor
  · rintro ⟨g, hfg⟩ x
    have hx : leftSkewProd f g x = 1 := congrFun hfg x
    have hg : g x ≠ 0 := by
      intro hg0
      rw [leftSkewProd_of_eq_zero hg0] at hx
      exact one_ne_zero hx.symm
    let a : Kˣ := Units.mk0 (g x) hg
    refine ⟨a, ?_⟩
    rw [leftSkewProd_of_ne_zero hg] at hx
    change f (a • x) * (a : K) = 1 at hx
    calc
      f (a • x) = f (a • x) * (a : K) * (↑a⁻¹ : K) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (↑a⁻¹ : K) := by rw [hx, one_mul]
  · intro h
    let g : X → K := fun x ↦ ((Classical.choose (h x) : Kˣ) : K)
    refine ⟨g, ?_⟩
    ext x
    let a : Kˣ := Classical.choose (h x)
    have ha : f (a • x) = (↑a⁻¹ : K) := Classical.choose_spec (h x)
    have hgx : g x ≠ 0 := a.ne_zero
    have hu : Units.mk0 (g x) hgx = a := by ext; rfl
    change leftSkewProd f g x = 1
    rw [leftSkewProd_of_ne_zero hgx, hu, ha]
    exact Units.inv_mul a

/-- For `g : X → K`, there exists `f : X → K` satisfying `f ⋄ g = 1` if and only if `g` is nowhere
zero on `X` and the self-map `x ↦ Units.mk0 (g x) (hnz x) • x` is injective. -/
theorem exists_leftSkewProd_eq_one_left_iff (g : X → K) :
    (∃ f : X → K, leftSkewProd f g = 1) ↔
      ∃ hnz : ∀ x : X, g x ≠ 0, Function.Injective (fun x : X ↦ Units.mk0 (g x) (hnz x) • x) := by
  constructor
  · rintro ⟨f, hfg⟩
    have hnz : ∀ x : X, g x ≠ 0 := fun x hg0 ↦ by
      have hx : leftSkewProd f g x = 1 := congrFun hfg x
      rw [leftSkewProd_of_eq_zero hg0] at hx
      exact one_ne_zero hx.symm
    refine ⟨hnz, fun x₁ x₂ h_eq ↦ ?_⟩
    dsimp only at h_eq
    set u₁ : Kˣ := Units.mk0 (g x₁) (hnz x₁)
    set u₂ : Kˣ := Units.mk0 (g x₂) (hnz x₂)
    have eq₁ : f (u₁ • x₁) * (u₁ : K) = 1 := by
      have hx₁ := congrFun hfg x₁
      rwa [leftSkewProd_of_ne_zero (hnz x₁)] at hx₁
    have eq₂ : f (u₂ • x₂) * (u₂ : K) = 1 := by
      have hx₂ := congrFun hfg x₂
      rwa [leftSkewProd_of_ne_zero (hnz x₂)] at hx₂
    rw [h_eq] at eq₁
    have hfy_ne : f (u₂ • x₂) ≠ 0 := left_ne_zero_of_mul_eq_one eq₂
    have hu_val : (u₁ : K) = (u₂ : K) := mul_left_cancel₀ hfy_ne (eq₁.trans eq₂.symm)
    have hu : u₁ = u₂ := Units.ext hu_val
    rw [hu] at h_eq
    exact MulAction.injective u₂ h_eq
  · rintro ⟨hnz, hinj⟩
    let Φ : X → X := fun x ↦ Units.mk0 (g x) (hnz x) • x
    let f : X → K := fun y ↦
      @dite _ (∃ x : X, Φ x = y) (Classical.propDecidable _)
        (fun hy ↦ (g (Classical.choose hy))⁻¹) (fun _ ↦ 0)
    refine ⟨f, ?_⟩
    ext x
    rw [leftSkewProd_of_ne_zero (hnz x), Pi.one_apply]
    change f (Φ x) * g x = 1
    have hex : ∃ x' : X, Φ x' = Φ x := ⟨x, rfl⟩
    have hf_val : f (Φ x) = (g (Classical.choose hex))⁻¹ := by simp [f, hex]
    have hchoose : Classical.choose hex = x := hinj (Classical.choose_spec hex)
    rw [hf_val, hchoose, inv_mul_cancel₀ (hnz x)]

/-- A function `f : X → K` is skew-invertible if and only if `f` is nowhere zero on `X` and the
self-map `x ↦ Units.mk0 (f x) (hnz x) • x` is bijective. -/
theorem isSkewInvertible_iff (f : X → K) :
    IsSkewInvertible f ↔
      ∃ hnz : ∀ x : X, f x ≠ 0, Function.Bijective (fun x : X ↦ Units.mk0 (f x) (hnz x) • x) := by
  constructor
  · rintro ⟨g, hfg, hgf⟩
    obtain ⟨hnz, hinj⟩ := (exists_leftSkewProd_eq_one_left_iff f).mp ⟨g, hgf⟩
    obtain ⟨hnz_g, -⟩ := (exists_leftSkewProd_eq_one_left_iff g).mp ⟨f, hfg⟩
    refine ⟨hnz, hinj, fun y ↦ ?_⟩
    let ug : Kˣ := Units.mk0 (g y) (hnz_g y)
    let x : X := ug • y
    have hy : f x * g y = 1 := by
      have h1 := congrFun hfg y
      rwa [leftSkewProd_of_ne_zero (hnz_g y)] at h1
    have hmul_u : Units.mk0 (f x) (hnz x) * ug = 1 := by
      ext
      exact hy
    refine ⟨x, ?_⟩
    dsimp only
    change Units.mk0 (f x) (hnz x) • (ug • y) = y
    rw [← mul_smul, hmul_u, one_smul]
  · rintro ⟨hnz, hinj, hsurj⟩
    obtain ⟨g, hgf⟩ := (exists_leftSkewProd_eq_one_left_iff f).mpr ⟨hnz, hinj⟩
    refine ⟨g, ?_, hgf⟩
    ext x
    obtain ⟨y, hy⟩ := hsurj x
    dsimp only at hy
    set uf : Kˣ := Units.mk0 (f y) (hnz y)
    have hgfy : g x * f y = 1 := by
      have h1 := congrFun hgf y
      rw [leftSkewProd_of_ne_zero (hnz y), Pi.one_apply] at h1
      rwa [hy] at h1
    have hgx : g x ≠ 0 := left_ne_zero_of_mul_eq_one hgfy
    set ug : Kˣ := Units.mk0 (g x) hgx
    have hug_uf : ug * uf = 1 := by
      ext
      exact hgfy
    have huf_ug : uf * ug = 1 := by
      rw [mul_eq_one_iff_eq_inv.mp hug_uf, mul_inv_cancel]
    have hug_x : ug • x = y := by
      rw [← hy, ← mul_smul, hug_uf, one_smul]
    rw [leftSkewProd_of_ne_zero hgx, Pi.one_apply]
    change f (ug • x) * g x = 1
    rw [hug_x]
    exact congrArg Units.val huf_ug

/-- For any nowhere-zero skew-convex function `f : X → K`, the induced map
`x ↦ Units.mk0 (f x) (hnz x) • x` is automatically injective. -/
lemma IsSkewConvex.injective_smul_of_ne_zero {f : X → K} (hf : IsSkewConvex f)
    (hnz : ∀ x : X, f x ≠ 0) :
    Function.Injective (fun x : X ↦ Units.mk0 (f x) (hnz x) • x) := by
  intro x y hxy
  dsimp only at hxy
  set ux : Kˣ := Units.mk0 (f x) (hnz x)
  set uy : Kˣ := Units.mk0 (f y) (hnz y)
  let a : Kˣ := uy⁻¹ * ux
  have hy_eq : y = a • x := by
    change y = (uy⁻¹ * ux) • x
    rw [mul_smul, hxy, inv_smul_smul]
  have hfa_mul : f (a • x) * (a : K) = f x := by
    rw [← hy_eq]
    change (uy : K) * ((uy⁻¹ * ux : Kˣ) : K) = (ux : K)
    rw [Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
  have h1_val : SkewConvex.leftSkewProd f (Function.const X (1 : K)) x = f x := by
    have h1 : (1 : X → K) = Function.const X 1 := rfl
    rw [← h1, leftSkewProd_one_right]
  have hneg_a : SkewConvex.leftSkewProd f (Function.const X (-(a : K))) x = -f x := by
    have hconst_neg : Function.const X (-(a : K)) = -Function.const X (a : K) := rfl
    rw [hconst_neg, hf.leftSkewProd_neg_right, Pi.neg_apply,
      leftSkewProd_of_ne_zero (show Function.const X (a : K) x ≠ 0 from a.ne_zero)]
    have hua : Units.mk0 (Function.const X (a : K) x) a.ne_zero = a := by ext; rfl
    rw [hua, Function.const_apply, hfa_mul]
  have hdiff_zero : SkewConvex.leftSkewProd f (Function.const X (1 - (a : K))) x = 0 := by
    have hsub : (1 : K) - (a : K) = 1 + -(a : K) := sub_eq_add_neg 1 (a : K)
    rw [hsub, (isSkewConvex_def f).mp hf 1 (-(a : K)), Pi.add_apply, h1_val, hneg_a,
      add_neg_cancel]
  have hsub_eq_zero : (1 : K) - (a : K) = 0 := by
    by_contra hne
    have hc : Function.const X ((1 : K) - (a : K)) x ≠ 0 := hne
    rw [leftSkewProd_of_ne_zero hc] at hdiff_zero
    exact mul_ne_zero (hnz _) hc hdiff_zero
  have ha_one : a = 1 := Units.ext (sub_eq_zero.mp hsub_eq_zero).symm
  rw [hy_eq, ha_one, one_smul]

/-- A skew-convex function `f : X → K` is skew-invertible if and only if `f x ≠ 0` for all `x : X`
and for every `x : X` there exists `a : Kˣ` such that `f (a • x) = (↑a⁻¹ : K)`. -/
theorem IsSkewConvex.isSkewInvertible_iff {f : X → K} (hf : IsSkewConvex f) :
    IsSkewInvertible f ↔
      (∀ x : X, f x ≠ 0) ∧ ∀ x : X, ∃ a : Kˣ, f (a • x) = (↑a⁻¹ : K) := by
  constructor
  · intro hinv
    obtain ⟨hnz, -⟩ := (SkewConvex.isSkewInvertible_iff f).mp hinv
    obtain ⟨g, hfg, -⟩ := hinv
    exact ⟨hnz, (exists_leftSkewProd_eq_one_right_iff f).mp ⟨g, hfg⟩⟩
  · rintro ⟨hnz, hr⟩
    obtain ⟨g, hgf⟩ :=
      (exists_leftSkewProd_eq_one_left_iff f).mpr ⟨hnz, hf.injective_smul_of_ne_zero hnz⟩
    obtain ⟨h, hfh⟩ := (exists_leftSkewProd_eq_one_right_iff f).mpr hr
    have hgh : g = h := eq_of_leftSkewProd_eq_one_left_right hgf hfh
    exact ⟨g, hgh ▸ hfh, hgf⟩

/-- On a nonempty space `X`, a constant function `Function.const X a` is skew-invertible if and
only if `a ≠ 0`. -/
lemma isSkewInvertible_const_iff [Nonempty X] (a : K) :
    IsSkewInvertible (Function.const X a) ↔ a ≠ 0 := by
  constructor
  · intro hinv
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨hnz, -⟩ := (isSkewInvertible_iff (Function.const X a)).mp hinv
    exact hnz x
  · intro ha
    refine ⟨Function.const X a⁻¹, ?_, ?_⟩
    · rw [leftSkewProd_const_const, mul_inv_cancel₀ ha]
      rfl
    · rw [leftSkewProd_const_const, inv_mul_cancel₀ ha]
      rfl

lemma skewInv_const {a : K} (ha : a ≠ 0) :
    skewInv (Function.const X a) = Function.const X a⁻¹ := by
  have hinv : IsSkewInvertible (Function.const X a) :=
    ⟨Function.const X a⁻¹, by rw [leftSkewProd_const_const, mul_inv_cancel₀ ha]; rfl,
      by rw [leftSkewProd_const_const, inv_mul_cancel₀ ha]; rfl⟩
  exact (eq_skewInv_of_leftSkewProd_eq_one_right hinv
    (by rw [leftSkewProd_const_const, mul_inv_cancel₀ ha]; rfl)).symm

end SkewInvertible

end SkewConvex

end Papers.arxiv_2308_12402

end
