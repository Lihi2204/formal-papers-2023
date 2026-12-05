module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guram Samsonadze, Dali Zangurashvili,
   "Descent in the dual category of ternary rings", arXiv:2308.04747 (v1),
   https://arxiv.org/abs/2308.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Ring.Constructions
public import Papers.arxiv_2308_04747.Codescent
public import Papers.arxiv_2308_04747.PureRingExtension

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Over

/-!
# The Joyal–Tierney Theorem, Grothendieck Descent, and Counterexamples in `CommRingCat`

This module formalizes the categorical descent characterization in the category `CommRingCat` of
commutative associative unital rings (equivalently, effective descent in `CommRingCatᵒᵖ`),
Grothendieck's faithfully flat descent theorem, the ideal-extension converses over principal ideal
domains and projective extensions, and the categorical counterexamples showing that ideal extension
does not suffice in general and that `CommRingCat` fails the amalgamation property.

1. **Pure morphisms in `CommRingCat` and the Joyal–Tierney Theorem**:
   A morphism `p : R ⟶ S` in `CommRingCat.{u}` is pure (`IsPureCommRingHom p`) if it makes
   `Algebra.linearMap R S : R →ₗ[R] S` a pure monomorphism of `R`-modules. Combining the
   Janelidze–Tholen characterization of codescent morphisms (`IsCouniversalRegularMono`) with
   pushout computations along trivial square-zero extensions yields necessity
   (`IsCodescentMorphism.isPureCommRingHom`). Conversely, combining Mesablishvili's kernel-purity
   and image-purity duality (`exact_rTensor_of_split_rTensor`) and base-change conservativity
   (`bijective_of_rTensor_bijective`) with Beck's comonadicity criterion yields effective codescent
   (`IsPureCommRingHom.isEffectiveCodescentMorphism`). Thus codescent, effective codescent, and
   module purity coincide in `CommRingCat.{u}`.
2. **Grothendieck's faithfully flat theorem and ideal-extension converses**:
   Faithfully flat ring homomorphisms, as well as morphisms satisfying `HasRingIdealExtension`
   over a principal ideal domain or with flat (in particular, projective) codomain module, are
   effective codescent morphisms in `CommRingCat.{u}`.
3. **Categorical counterexamples in `CommRingCat.{0}`**:
   The diagonal finite extension `counterexampleCommRingHom : CounterexampleR ⟶ CounterexampleS`
   is a monomorphism in `CommRingCat.{0}` satisfying `HasRingIdealExtension` that is neither a
   codescent morphism nor an effective codescent morphism; and the amalgamation span
   `ℤ →+* AmalgamationSpanA₁` and `ℤ →+* ℚ` yields monomorphisms `m₁, m₂` in `CommRingCat.{0}`
   whose pushout injection `Limits.pushout.inl m₁ m₂` fails to be a monomorphism.

## Main declarations

All declarations below are in namespace `Papers.«arxiv-2308.04747»`:
- `IsPureCommRingHom`, `isPureCommRingHom_def`, `isPureCommRingHom_iff`, `isPureCommRingHom_ofHom`:
  purity predicate for morphisms in `CommRingCat.{u}` and basic unfolding lemmas.
- `IsCodescentMorphism.isPureCommRingHom`, `IsPureCommRingHom.isEffectiveCodescentMorphism`:
  necessity of purity from codescent and sufficiency for effective codescent in `CommRingCat.{u}`.
- `isEffectiveCodescentMorphism_commRingCat_iff`, `isCodescentMorphism_commRingCat_iff`,
  `isEffectiveCodescentMorphism_commRingCat_iff_isCodescentMorphism`: the Joyal–Tierney
  equivalence in `CommRingCat.{u}`.
- `isEffectiveCodescentMorphism_commRingCat_of_faithfullyFlat`,
  `isEffectiveCodescentMorphism_commRingCat_of_hasRingIdealExtension_of_pid`,
  `isEffectiveCodescentMorphism_commRingCat_of_hasRingIdealExtension_of_flat`,
  `isEffectiveCodescentMorphism_commRingCat_of_hasRingIdealExtension_of_projective`:
  Grothendieck's faithfully flat descent theorem and the PID, flat, and projective ideal-extension
  corollaries.
- `counterexampleCommRingHom`, `mono_counterexampleCommRingHom`,
  `not_isCodescentMorphism_counterexampleCommRingHom`,
  `not_isEffectiveCodescentMorphism_counterexampleCommRingHom`,
  `exists_commRingCat_pushout_not_mono`: categorical counterexamples in `CommRingCat.{0}`.

## Source correspondence

References `main.tex` (arXiv:2308.04747v1):
- Lines 107–108 (Grothendieck's faithfully flat descent theorem and the Joyal–Tierney theorem
  characterizing effective codescent morphisms in commutative rings as pure module monomorphisms) ↔
  `IsCodescentMorphism.isPureCommRingHom`, `IsPureCommRingHom.isEffectiveCodescentMorphism`,
  `isEffectiveCodescentMorphism_commRingCat_iff`, `isCodescentMorphism_commRingCat_iff`,
  `isEffectiveCodescentMorphism_commRingCat_iff_isCodescentMorphism`,
  `isEffectiveCodescentMorphism_commRingCat_of_faithfullyFlat`.
- Lines 110 and 275–276 (failure of the amalgamation property in commutative rings) ↔
  `exists_commRingCat_pushout_not_mono`.
- Lines 292–300 (ideal extension property vs module purity and effective codescent, general
  counterexample, and PID / projective converses) ↔
  `IsPureCommRingHom.hasRingIdealExtension`, `IsEffectiveCodescentMorphism.hasRingIdealExtension`,
  `isEffectiveCodescentMorphism_commRingCat_of_hasRingIdealExtension_of_pid`,
  `isEffectiveCodescentMorphism_commRingCat_of_hasRingIdealExtension_of_projective`,
  `counterexampleCommRingHom`, `mono_counterexampleCommRingHom`,
  `not_isCodescentMorphism_counterexampleCommRingHom`,
  `not_isEffectiveCodescentMorphism_counterexampleCommRingHom`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits TensorProduct

namespace Papers.arxiv_2308_04747

/-! ### 1. Pure morphisms in `CommRingCat` -/

section PureCommRingHom

universe u

/-- A morphism `p : R ⟶ S` in `CommRingCat.{u}` is pure if, when equipping `S` with the `R`-algebra
structure induced by `p.hom`, the canonical `R`-linear map `Algebra.linearMap R S : R →ₗ[R] S`
is a pure monomorphism of `R`-modules. -/
def IsPureCommRingHom {R S : CommRingCat.{u}} (p : R ⟶ S) : Prop :=
  let _ : Algebra R S := p.hom.toAlgebra
  (Algebra.linearMap R S).IsPureMono

/-- Definitional expansion of `IsPureCommRingHom`. -/
theorem isPureCommRingHom_def {R S : CommRingCat.{u}} (p : R ⟶ S) :
    IsPureCommRingHom p =
      (let _ : Algebra R S := p.hom.toAlgebra; (Algebra.linearMap R S).IsPureMono) :=
  rfl

/-- Logical equivalence characterization of `IsPureCommRingHom`. -/
@[simp, grind =]
theorem isPureCommRingHom_iff {R S : CommRingCat.{u}} (p : R ⟶ S) :
    IsPureCommRingHom p ↔
      (let _ : Algebra R S := p.hom.toAlgebra; (Algebra.linearMap R S).IsPureMono) :=
  Iff.rfl

/-- Unfolding `IsPureCommRingHom` on an `ofHom` morphism associated to an existing `R`-algebra
structure. -/
theorem isPureCommRingHom_ofHom {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    IsPureCommRingHom (CommRingCat.ofHom f) ↔
      (let _ : Algebra R S := f.toAlgebra; (Algebra.linearMap R S).IsPureMono) :=
  Iff.rfl

/-- Every pure morphism in `CommRingCat.{u}` has an injective underlying ring homomorphism. -/
theorem IsPureCommRingHom.injective {R S : CommRingCat.{u}} {p : R ⟶ S}
    (hp : IsPureCommRingHom p) : Function.Injective p.hom := by
  let _ : Algebra R S := p.hom.toAlgebra
  exact hp.1

/-- Every pure morphism in `CommRingCat.{u}` is a categorical monomorphism. -/
theorem IsPureCommRingHom.mono {R S : CommRingCat.{u}} {p : R ⟶ S}
    (hp : IsPureCommRingHom p) : Mono p :=
  ConcreteCategory.mono_of_injective p hp.injective

/-- Every pure morphism in `CommRingCat.{u}` satisfies `HasRingIdealExtension`. -/
theorem IsPureCommRingHom.hasRingIdealExtension {R S : CommRingCat.{u}} {p : R ⟶ S}
    (hp : IsPureCommRingHom p) : HasRingIdealExtension p.hom := by
  let _ : Algebra R S := p.hom.toAlgebra
  exact hasRingIdealExtension_of_isPureMono hp

/-- Faithfully flat ring homomorphisms in `CommRingCat.{u}` satisfy `IsPureCommRingHom`. -/
theorem IsPureCommRingHom.of_faithfullyFlat {R S : CommRingCat.{u}} {p : R ⟶ S}
    (hf : p.hom.FaithfullyFlat) : IsPureCommRingHom p :=
  isPureMono_of_ringHom_faithfullyFlat hf

/-- Over a principal ideal domain `R : CommRingCat.{u}`, any morphism `p : R ⟶ S` satisfying
`HasRingIdealExtension p.hom` satisfies `IsPureCommRingHom p`. -/
theorem IsPureCommRingHom.of_hasRingIdealExtension_of_pid {R S : CommRingCat.{u}} {p : R ⟶ S}
    [IsDomain R] [IsPrincipalIdealRing R] (hExt : HasRingIdealExtension p.hom) :
    IsPureCommRingHom p := by
  let _ : Algebra R S := p.hom.toAlgebra
  exact isPureMono_of_hasRingIdealExtension_of_pid hExt

/-- If `p : R ⟶ S` in `CommRingCat.{u}` makes `S` a flat `R`-module and satisfies
`HasRingIdealExtension p.hom`, then `IsPureCommRingHom p` holds. -/
theorem IsPureCommRingHom.of_hasRingIdealExtension_of_flat {R S : CommRingCat.{u}} {p : R ⟶ S}
    (hFlat : let _ : Algebra R S := p.hom.toAlgebra; Module.Flat R S)
    (hExt : HasRingIdealExtension p.hom) : IsPureCommRingHom p := by
  let _ : Algebra R S := p.hom.toAlgebra
  have _ : Module.Flat R S := hFlat
  exact isPureMono_of_hasRingIdealExtension_of_flat hExt

/-- If `p : R ⟶ S` in `CommRingCat.{u}` makes `S` a projective `R`-module and satisfies
`HasRingIdealExtension p.hom`, then `IsPureCommRingHom p` holds. -/
theorem IsPureCommRingHom.of_hasRingIdealExtension_of_projective {R S : CommRingCat.{u}} {p : R ⟶ S}
    (hProj : let _ : Algebra R S := p.hom.toAlgebra; Module.Projective R S)
    (hExt : HasRingIdealExtension p.hom) : IsPureCommRingHom p := by
  let _ : Algebra R S := p.hom.toAlgebra
  have _ : Module.Projective R S := hProj
  exact isPureMono_of_hasRingIdealExtension_of_projective hExt

end PureCommRingHom

/-! ### 2. Tensor-product pushouts and Beck comonadicity in `CommRingCat` -/

section JoyalTierneyProof

universe u

private lemma isPushout_tensor_of_algebraMap_eq {R S : CommRingCat.{u}} (p : R ⟶ S) [Algebra R S]
    (halg : algebraMap R S = p.hom) (X : Under R) [Algebra R X.right]
    (hX : algebraMap R X.right = X.hom.hom) :
    IsPushout X.hom p
      (CommRingCat.ofHom (S := X.right ⊗[R] S) Algebra.TensorProduct.includeLeftRingHom)
      (CommRingCat.ofHom (S := X.right ⊗[R] S) Algebra.TensorProduct.includeRight.toRingHom) := by
  have hsq := CommRingCat.isPushout_tensorProduct R X.right S
  have hX' : CommRingCat.ofHom (algebraMap R X.right) = X.hom := by
    rw [hX, CommRingCat.ofHom_hom]
  have halg' : CommRingCat.ofHom (algebraMap R S) = p := by
    rw [halg, CommRingCat.ofHom_hom]
  rwa [hX', halg'] at hsq

private noncomputable def underPushoutObjIsoTensor {R S : CommRingCat.{u}} (p : R ⟶ S)
    [Algebra R S] (halg : algebraMap R S = p.hom) (X : Under R) [Algebra R X.right]
    (hX : algebraMap R X.right = X.hom.hom) :
    Limits.pushout X.hom p ≅ CommRingCat.of (X.right ⊗[R] S) :=
  (isPushout_tensor_of_algebraMap_eq p halg X hX).isoPushout.symm

private lemma inl_underPushoutObjIsoTensor_hom {R S : CommRingCat.{u}} (p : R ⟶ S) [Algebra R S]
    (halg : algebraMap R S = p.hom) (X : Under R) [Algebra R X.right]
    (hX : algebraMap R X.right = X.hom.hom) :
    Limits.pushout.inl X.hom p ≫ (underPushoutObjIsoTensor p halg X hX).hom =
      CommRingCat.ofHom (S := X.right ⊗[R] S) Algebra.TensorProduct.includeLeftRingHom :=
  (isPushout_tensor_of_algebraMap_eq p halg X hX).inl_isoPushout_inv

private lemma inr_underPushoutObjIsoTensor_hom {R S : CommRingCat.{u}} (p : R ⟶ S) [Algebra R S]
    (halg : algebraMap R S = p.hom) (X : Under R) [Algebra R X.right]
    (hX : algebraMap R X.right = X.hom.hom) :
    Limits.pushout.inr X.hom p ≫ (underPushoutObjIsoTensor p halg X hX).hom =
      CommRingCat.ofHom (S := X.right ⊗[R] S) Algebra.TensorProduct.includeRight.toRingHom :=
  (isPushout_tensor_of_algebraMap_eq p halg X hX).inr_isoPushout_inv

private lemma includeLeft_underPushoutObjIsoTensor_inv {R S : CommRingCat.{u}} (p : R ⟶ S)
    [Algebra R S] (halg : algebraMap R S = p.hom) (X : Under R) [Algebra R X.right]
    (hX : algebraMap R X.right = X.hom.hom) :
    CommRingCat.ofHom (S := X.right ⊗[R] S) Algebra.TensorProduct.includeLeftRingHom ≫
        (underPushoutObjIsoTensor p halg X hX).inv =
      Limits.pushout.inl X.hom p :=
  (isPushout_tensor_of_algebraMap_eq p halg X hX).inl_isoPushout_hom

private lemma includeRight_underPushoutObjIsoTensor_inv {R S : CommRingCat.{u}} (p : R ⟶ S)
    [Algebra R S] (halg : algebraMap R S = p.hom) (X : Under R) [Algebra R X.right]
    (hX : algebraMap R X.right = X.hom.hom) :
    CommRingCat.ofHom (S := X.right ⊗[R] S) Algebra.TensorProduct.includeRight.toRingHom ≫
        (underPushoutObjIsoTensor p halg X hX).inv =
      Limits.pushout.inr X.hom p :=
  (isPushout_tensor_of_algebraMap_eq p halg X hX).inr_isoPushout_hom

private def underHomToAlgHom {R : CommRingCat.{u}} {X Y : Under R} (u : X ⟶ Y)
    [Algebra R X.right] (hX : algebraMap R X.right = X.hom.hom)
    [Algebra R Y.right] (hY : algebraMap R Y.right = Y.hom.hom) :
    X.right →ₐ[R] Y.right where
  toRingHom := u.right.hom
  commutes' r := by
    rw [hX, hY]
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Under.w u)) r

private lemma underPushout_map_conj_apply_eq_rTensor {R S : CommRingCat.{u}} (p : R ⟶ S)
    [Algebra R S] (halg : algebraMap R S = p.hom) {X Y : Under R} (u : X ⟶ Y)
    [Algebra R X.right] (hX : algebraMap R X.right = X.hom.hom)
    [Algebra R Y.right] (hY : algebraMap R Y.right = Y.hom.hom)
    (z : X.right ⊗[R] S) :
    ((underPushoutObjIsoTensor p halg X hX).inv ≫ ((Under.pushout p).map u).right ≫
        (underPushoutObjIsoTensor p halg Y hY).hom) z =
      ((underHomToAlgHom u hX hY).toLinearMap.rTensor S) z := by
  let uP : Limits.pushout X.hom p ⟶ Limits.pushout Y.hom p := ((Under.pushout p).map u).right
  change (underPushoutObjIsoTensor p halg Y hY).hom
      (uP ((underPushoutObjIsoTensor p halg X hX).inv z)) =
    ((underHomToAlgHom u hX hY).toLinearMap.rTensor S) z
  induction z using TensorProduct.inductionOn with
  | tmul x s =>
    have hL₁ : (underPushoutObjIsoTensor p halg X hX).inv (x ⊗ₜ[R] (1 : S)) =
        Limits.pushout.inl X.hom p x :=
      RingHom.congr_fun
        (congrArg CommRingCat.Hom.hom (includeLeft_underPushoutObjIsoTensor_inv p halg X hX)) x
    have hR₁ : (underPushoutObjIsoTensor p halg X hX).inv ((1 : X.right) ⊗ₜ[R] s) =
        Limits.pushout.inr X.hom p s :=
      RingHom.congr_fun
        (congrArg CommRingCat.Hom.hom (includeRight_underPushoutObjIsoTensor_inv p halg X hX)) s
    have hL₂ : uP (Limits.pushout.inl X.hom p x) = Limits.pushout.inl Y.hom p (u.right x) :=
      RingHom.congr_fun
        (congrArg CommRingCat.Hom.hom
          (Limits.pushout.inl_desc (u.right ≫ Limits.pushout.inl Y.hom p)
            (Limits.pushout.inr Y.hom p) _)) x
    have hR₂ : uP (Limits.pushout.inr X.hom p s) = Limits.pushout.inr Y.hom p s :=
      RingHom.congr_fun
        (congrArg CommRingCat.Hom.hom
          (Limits.pushout.inr_desc (u.right ≫ Limits.pushout.inl Y.hom p)
            (Limits.pushout.inr Y.hom p) _)) s
    have hL₃ : (underPushoutObjIsoTensor p halg Y hY).hom (Limits.pushout.inl Y.hom p (u.right x)) =
        (u.right x) ⊗ₜ[R] (1 : S) :=
      RingHom.congr_fun
        (congrArg CommRingCat.Hom.hom (inl_underPushoutObjIsoTensor_hom p halg Y hY)) (u.right x)
    have hR₃ : (underPushoutObjIsoTensor p halg Y hY).hom (Limits.pushout.inr Y.hom p s) =
        (1 : Y.right) ⊗ₜ[R] s :=
      RingHom.congr_fun
        (congrArg CommRingCat.Hom.hom (inr_underPushoutObjIsoTensor_hom p halg Y hY)) s
    have hxMul : x ⊗ₜ[R] s = (x ⊗ₜ[R] (1 : S)) * ((1 : X.right) ⊗ₜ[R] s) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    calc
      (underPushoutObjIsoTensor p halg Y hY).hom (uP ((underPushoutObjIsoTensor p halg X hX).inv
          (x ⊗ₜ[R] s)))
        = (underPushoutObjIsoTensor p halg Y hY).hom (uP ((underPushoutObjIsoTensor p halg X hX).inv
            ((x ⊗ₜ[R] (1 : S)) * ((1 : X.right) ⊗ₜ[R] s)))) := by
          rw [← hxMul]
      _ = (underPushoutObjIsoTensor p halg Y hY).hom (uP
            (Limits.pushout.inl X.hom p x * Limits.pushout.inr X.hom p s)) := by
          rw [map_mul, hL₁, hR₁]
      _ = ((u.right x) ⊗ₜ[R] (1 : S)) * ((1 : Y.right) ⊗ₜ[R] s) := by
          rw [map_mul, hL₂, hR₂, map_mul, hL₃, hR₃]
      _ = ((underHomToAlgHom u hX hY).toLinearMap.rTensor S) (x ⊗ₜ[R] s) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]; rfl
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- Forward implication of the Joyal–Tierney theorem: every codescent morphism in `CommRingCat.{u}`
is a pure monomorphism of `R`-modules. -/
theorem IsCodescentMorphism.isPureCommRingHom {R S : CommRingCat.{u}} {p : R ⟶ S}
    (hp : IsCodescentMorphism p) : IsPureCommRingHom p := by
  let _ : Algebra R S := p.hom.toAlgebra
  have hReg : IsCouniversalRegularMono p :=
    (isCodescentMorphism_iff_isCouniversalRegularMono p).mp hp
  refine isPureMono_of_forall_includeLeft_injective fun T _ _ ↦ ?_
  let φ : R ⟶ CommRingCat.of T := CommRingCat.ofHom (algebraMap R T)
  have hMonoInl : Mono (Limits.pushout.inl φ p) := (hReg φ).regularMono.some.mono
  have hInjInl : Function.Injective (Limits.pushout.inl φ p) :=
    (ConcreteCategory.mono_iff_injective_of_preservesPullback _).mp hMonoInl
  have hsq : IsPushout φ p
      (CommRingCat.ofHom (S := T ⊗[R] S) Algebra.TensorProduct.includeLeftRingHom)
      (CommRingCat.ofHom (S := T ⊗[R] S) Algebra.TensorProduct.includeRight.toRingHom) :=
    CommRingCat.isPushout_tensorProduct R T S
  have hInjIso : Function.Injective (Limits.pushout.inl φ p ≫ hsq.isoPushout.inv) :=
    (ConcreteCategory.isIso_iff_bijective hsq.isoPushout.inv).mp inferInstance |>.1.comp hInjInl
  have hEq : Limits.pushout.inl φ p ≫ hsq.isoPushout.inv =
      CommRingCat.ofHom (S := T ⊗[R] S) Algebra.TensorProduct.includeLeftRingHom :=
    hsq.inl_isoPushout_inv
  rw [hEq] at hInjIso
  exact hInjIso

private theorem reflectsIsomorphisms_underPushout_of_isPure {R S : CommRingCat.{u}} {p : R ⟶ S}
    (hp : IsPureCommRingHom p) : (Under.pushout p).ReflectsIsomorphisms := by
  let _ : Algebra R S := p.hom.toAlgebra
  refine ⟨fun {X Y} u hu ↦ ?_⟩
  let _ : Algebra R X.right := X.hom.hom.toAlgebra
  let _ : Algebra R Y.right := Y.hom.hom.toAlgebra
  let isoX := underPushoutObjIsoTensor p rfl X rfl
  let isoY := underPushoutObjIsoTensor p rfl Y rfl
  let uP : Limits.pushout X.hom p ⟶ Limits.pushout Y.hom p := ((Under.pushout p).map u).right
  have : IsIso uP :=
    inferInstanceAs (IsIso ((Under.forget S).map ((Under.pushout p).map u)))
  have hIsoConj : IsIso (isoX.inv ≫ uP ≫ isoY.hom) := inferInstance
  have hBijConj : Function.Bijective (isoX.inv ≫ uP ≫ isoY.hom) :=
    (ConcreteCategory.isIso_iff_bijective _).mp hIsoConj
  have hFunEq : ⇑(isoX.inv ≫ uP ≫ isoY.hom) =
      ⇑((underHomToAlgHom u rfl rfl).toLinearMap.rTensor S) :=
    funext (underPushout_map_conj_apply_eq_rTensor p rfl u rfl rfl)
  rw [hFunEq] at hBijConj
  have hBijU : Function.Bijective (underHomToAlgHom u rfl rfl).toLinearMap :=
    bijective_of_rTensor_bijective hp hBijConj
  have : IsIso ((Under.forget R).map u) :=
    (ConcreteCategory.isIso_iff_bijective u.right).mpr hBijU
  exact isIso_of_reflects_iso u (Under.forget R)

private theorem preservesCosplitEqualizer_underPushout_of_isPure {R S : CommRingCat.{u}}
    {p : R ⟶ S} (hp : IsPureCommRingHom p) {X Y : Under R} (f g : X ⟶ Y)
    [(Under.pushout p).IsCosplitPair f g] :
    PreservesLimit (parallelPair f g) (Under.pushout p) := by
  let _ : Algebra R S := p.hom.toAlgebra
  let _ : Algebra R X.right := X.hom.hom.toAlgebra
  let _ : Algebra R Y.right := Y.hom.hom.toAlgebra
  let fAlg : X.right →ₐ[R] Y.right := underHomToAlgHom f rfl rfl
  let gAlg : X.right →ₐ[R] Y.right := underHomToAlgHom g rfl rfl
  let eqAlg : Subalgebra R X.right := AlgHom.equalizer fAlg gAlg
  let E_R : Under R := Under.mk (CommRingCat.ofHom (algebraMap R eqAlg))
  let ι_R : E_R ⟶ X :=
    Under.homMk (CommRingCat.ofHom eqAlg.val.toRingHom) (by ext r; exact eqAlg.val.commutes r)
  have hw_R : ι_R ≫ f = ι_R ≫ g := by
    ext x
    exact x.2
  let forkR : Fork f g := Fork.ofι ι_R hw_R
  have hLimForkR : IsLimit forkR := by
    refine isLimitOfIsLimitForkMap (Under.forget R) hw_R ?_
    refine Fork.IsLimit.mk _
      (fun s ↦ CommRingCat.ofHom (s.ι.hom.codRestrict eqAlg.toSubring fun x ↦
        RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) x))
      (fun _ ↦ CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
      (fun _ _ hm ↦ CommRingCat.hom_ext (RingHom.ext fun x ↦ Subtype.ext
        (RingHom.congr_fun (congrArg CommRingCat.Hom.hom hm) x)))
  refine preservesLimit_of_preserves_limit_cone hLimForkR ?_
  refine (isLimitMapConeForkEquiv (Under.pushout p) hw_R).symm ?_
  let W : Under S :=
    HasSplitEqualizer.equalizerOfSplit ((Under.pushout p).map f) ((Under.pushout p).map g)
  let ι₀ : W ⟶ (Under.pushout p).obj X :=
    HasSplitEqualizer.equalizerι ((Under.pushout p).map f) ((Under.pushout p).map g)
  let sq : IsSplitEqualizer ((Under.pushout p).map f) ((Under.pushout p).map g) ι₀ :=
    HasSplitEqualizer.isSplitEqualizer _ _
  let E_S : Type u := W.right
  let _ : Algebra R E_S := (p ≫ W.hom).hom.toAlgebra
  let _ : Algebra R E_R.right := E_R.hom.hom.toAlgebra
  let ι₀R : W.right ⟶ Limits.pushout X.hom p := ι₀.right
  let lRet : Limits.pushout X.hom p ⟶ W.right := sq.leftRetraction.right
  let rRet : Limits.pushout Y.hom p ⟶ Limits.pushout X.hom p := sq.rightRetraction.right
  let fP : Limits.pushout X.hom p ⟶ Limits.pushout Y.hom p := ((Under.pushout p).map f).right
  let gP : Limits.pushout X.hom p ⟶ Limits.pushout Y.hom p := ((Under.pushout p).map g).right
  let ιRP : Limits.pushout E_R.hom p ⟶ Limits.pushout X.hom p :=
    ((Under.pushout p).map ι_R).right
  have hw_ι₀ : W.hom ≫ ι₀R = Limits.pushout.inr X.hom p := Under.w ι₀
  have hw_lRet : Limits.pushout.inr X.hom p ≫ lRet = W.hom := Under.w sq.leftRetraction
  have hw_rRet : Limits.pushout.inr Y.hom p ≫ rRet = Limits.pushout.inr X.hom p :=
    Under.w sq.rightRetraction
  let isoE := underPushoutObjIsoTensor p rfl E_R rfl
  let isoX := underPushoutObjIsoTensor p rfl X rfl
  let isoY := underPushoutObjIsoTensor p rfl Y rfl
  let eAlg : E_S →ₐ[R] X.right ⊗[R] S :=
    { toRingHom := (ι₀R ≫ isoX.hom).hom
      commutes' := fun r ↦ by
        have hComm : (p ≫ W.hom) ≫ ι₀R ≫ isoX.hom =
            X.hom ≫ CommRingCat.ofHom
              (S := X.right ⊗[R] S) Algebra.TensorProduct.includeLeftRingHom := by
          rw [assoc, ← assoc W.hom, hw_ι₀, ← assoc p, ← Limits.pushout.condition, assoc,
            inl_underPushoutObjIsoTensor_hom]
        exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hComm) r }
  let rAlg : X.right ⊗[R] S →ₐ[R] E_S :=
    { toRingHom := (isoX.inv ≫ lRet).hom
      commutes' := fun r ↦ by
        have hComm : (X.hom ≫ CommRingCat.ofHom
              (S := X.right ⊗[R] S) Algebra.TensorProduct.includeLeftRingHom) ≫
            isoX.inv ≫ lRet = p ≫ W.hom := by
          rw [assoc, ← assoc (CommRingCat.ofHom _), includeLeft_underPushoutObjIsoTensor_inv,
            ← assoc X.hom, Limits.pushout.condition, assoc, hw_lRet]
        exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hComm) r }
  let tAlg : Y.right ⊗[R] S →ₐ[R] X.right ⊗[R] S :=
    { toRingHom := (isoY.inv ≫ rRet ≫ isoX.hom).hom
      commutes' := fun r ↦ by
        have hComm : (Y.hom ≫ CommRingCat.ofHom
              (S := Y.right ⊗[R] S) Algebra.TensorProduct.includeLeftRingHom) ≫
            isoY.inv ≫ rRet ≫ isoX.hom =
            X.hom ≫ CommRingCat.ofHom
              (S := X.right ⊗[R] S) Algebra.TensorProduct.includeLeftRingHom := by
          rw [assoc, ← assoc (CommRingCat.ofHom _), includeLeft_underPushoutObjIsoTensor_inv,
            ← assoc Y.hom, Limits.pushout.condition, assoc, ← assoc (Limits.pushout.inr Y.hom p),
            hw_rRet, ← assoc p, ← Limits.pushout.condition, assoc, inl_underPushoutObjIsoTensor_hom]
        exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hComm) r }
  let d : X.right →ₗ[R] Y.right := gAlg.toLinearMap - fAlg.toLinearMap
  let e : E_S →ₗ[R] X.right ⊗[R] S := eAlg.toLinearMap
  let r : X.right ⊗[R] S →ₗ[R] E_S := rAlg.toLinearMap
  let t : Y.right ⊗[R] S →ₗ[R] X.right ⊗[R] S := tAlg.toLinearMap
  have hd_apply : ∀ w : X.right ⊗[R] S,
      (d.rTensor S) w =
        (isoX.inv ≫ gP ≫ isoY.hom) w - (isoX.inv ≫ fP ≫ isoY.hom) w := fun w ↦ by
    change (d.rTensor S) w =
      (isoX.inv ≫ ((Under.pushout p).map g).right ≫ isoY.hom) w -
        (isoX.inv ≫ ((Under.pushout p).map f).right ≫ isoY.hom) w
    rw [underPushout_map_conj_apply_eq_rTensor p rfl g rfl rfl w,
      underPushout_map_conj_apply_eq_rTensor p rfl f rfl rfl w]
    induction w using TensorProduct.inductionOn with
    | tmul x s => simp [d, fAlg, gAlg]
    | add a b ha hb =>
      rw [map_add, map_add, map_add, ha, hb]
      abel
  have hre : r.comp e = LinearMap.id := LinearMap.ext fun z ↦ by
    change lRet (isoX.inv (isoX.hom (ι₀R z))) = z
    have hId : (ι₀R ≫ isoX.hom ≫ isoX.inv ≫ lRet) z = z := by
      rw [Iso.hom_inv_id_assoc]
      exact congrArg (fun φ : W ⟶ W ↦ φ.right z) sq.ι_leftRetraction
    simpa [CommRingCat.comp_apply] using hId
  have hde : (d.rTensor S).comp e = 0 := LinearMap.ext fun z ↦ by
    change (d.rTensor S) (isoX.hom (ι₀R z)) = 0
    rw [hd_apply]
    have hCond : (ι₀R ≫ gP) z = (ι₀R ≫ fP) z :=
      congrArg (fun φ : W ⟶ (Under.pushout p).obj Y ↦ φ.right z) sq.condition.symm
    have hEq : (isoX.inv ≫ gP ≫ isoY.hom) (isoX.hom (ι₀R z)) =
        (isoX.inv ≫ fP ≫ isoY.hom) (isoX.hom (ι₀R z)) := by
      change isoY.hom (gP (isoX.inv (isoX.hom (ι₀R z)))) =
        isoY.hom (fP (isoX.inv (isoX.hom (ι₀R z))))
      rw [CommRingCat.inv_hom_apply]
      exact congrArg isoY.hom hCond
    exact sub_eq_zero.mpr hEq
  have ht : t.comp (d.rTensor S) + e.comp r = LinearMap.id := LinearMap.ext fun w ↦ by
    change tAlg ((d.rTensor S) w) + e (r w) = w
    rw [hd_apply, map_sub]
    have hBot : tAlg ((isoX.inv ≫ gP ≫ isoY.hom) w) = w := by
      have hB : isoX.inv ≫ gP ≫ isoY.hom ≫ isoY.inv ≫ rRet ≫ isoX.hom =
          𝟙 (CommRingCat.of (X.right ⊗[R] S)) := by
        rw [Iso.hom_inv_id_assoc]
        have hbg : gP ≫ rRet = 𝟙 (Limits.pushout X.hom p) :=
          congrArg CommaMorphism.right sq.bottom_rightRetraction
        rw [← assoc gP, hbg, id_comp, Iso.inv_hom_id]
      exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hB) w
    have hTop : tAlg ((isoX.inv ≫ fP ≫ isoY.hom) w) = e (r w) := by
      have hT : isoX.inv ≫ fP ≫ isoY.hom ≫ isoY.inv ≫ rRet ≫ isoX.hom =
          isoX.inv ≫ lRet ≫ ι₀R ≫ isoX.hom := by
        rw [Iso.hom_inv_id_assoc]
        have htf : fP ≫ rRet = lRet ≫ ι₀R :=
          congrArg CommaMorphism.right sq.top_rightRetraction
        rw [← assoc fP, htf, assoc]
      exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hT) w
    rw [hBot, hTop, sub_add_cancel]
  have hBijExact := (exact_rTensor_of_split_rTensor hp hre hde ht).2.2
  let eKer : E_R.right ≃ₗ[R] LinearMap.ker d :=
    { toFun := fun x ↦ ⟨x.1, sub_eq_zero.mpr x.2.symm⟩
      invFun := fun x ↦ ⟨x.1, (sub_eq_zero.mp x.2).symm⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r₀ x ↦ Subtype.ext (by
        change eqAlg.val (algebraMap R eqAlg r₀) * x.1 = r₀ • x.1
        rw [eqAlg.val.commutes r₀, Algebra.smul_def]) }
  have hValKer : (underHomToAlgHom ι_R rfl rfl).toLinearMap =
      (LinearMap.ker d).subtype.comp eKer.toLinearMap := by
    ext x
    rfl
  let φ : Limits.pushout E_R.hom p ⟶ W.right := ιRP ≫ lRet
  have hBijPhi : Function.Bijective (isoE.inv ≫ φ) := by
    have hEqFun : ⇑(isoE.inv ≫ φ) =
        ⇑((r.comp ((LinearMap.ker d).subtype.rTensor S)).comp
          (eKer.rTensor S).toLinearMap) := by
      funext z
      have hConj : (isoE.inv ≫ ιRP ≫ isoX.hom) z =
          ((underHomToAlgHom ι_R rfl rfl).toLinearMap.rTensor S) z :=
        underPushout_map_conj_apply_eq_rTensor p rfl ι_R rfl rfl z
      change lRet (ιRP (isoE.inv z)) =
        r (((LinearMap.ker d).subtype.rTensor S) ((eKer.rTensor S) z))
      have hCancel :
          rAlg ((isoE.inv ≫ ιRP ≫ isoX.hom) z) = lRet (ιRP (isoE.inv z)) := by
        change lRet (isoX.inv (isoX.hom (ιRP (isoE.inv z)))) = _
        rw [CommRingCat.inv_hom_apply]
      rw [← hCancel, hConj, hValKer, LinearMap.rTensor_comp]
      rfl
    rw [hEqFun]
    exact hBijExact.comp (eKer.rTensor S).bijective
  have : IsIso (isoE.inv ≫ φ) := (ConcreteCategory.isIso_iff_bijective _).mpr hBijPhi
  have hIsoPhi : IsIso φ := IsIso.of_isIso_comp_left isoE.inv φ
  have hForkTri : φ ≫ ι₀R = ιRP := by
    dsimp only [φ]
    rw [assoc]
    have hTop : lRet ≫ ι₀R = fP ≫ rRet :=
      (congrArg CommaMorphism.right sq.top_rightRetraction).symm
    have hFG_under : (Under.pushout p).map ι_R ≫ (Under.pushout p).map f =
        (Under.pushout p).map ι_R ≫ (Under.pushout p).map g := by
      rw [← Functor.map_comp, ← Functor.map_comp, hw_R]
    have hFG : ιRP ≫ fP = ιRP ≫ gP := congrArg CommaMorphism.right hFG_under
    have hBot : gP ≫ rRet = 𝟙 (Limits.pushout X.hom p) :=
      congrArg CommaMorphism.right sq.bottom_rightRetraction
    rw [hTop, ← assoc, hFG, assoc, hBot, comp_id]
  have hLimForget :
      IsLimit (Fork.ofι ((Under.forget S).map ((Under.pushout p).map ι_R))
        (by simp only [← Functor.map_comp, hw_R]) :
        Fork ((Under.forget S).map ((Under.pushout p).map f))
          ((Under.forget S).map ((Under.pushout p).map g))) :=
    (IsLimit.equivIsoLimit
      (Fork.ext (@asIso _ _ _ _ φ hIsoPhi) hForkTri)).symm
      (sq.map (Under.forget S)).isEqualizer
  exact isLimitOfIsLimitForkMap (Under.forget S) _ hLimForget

/-- Backward implication of the Joyal–Tierney theorem: every pure morphism in `CommRingCat.{u}`
is an effective codescent morphism. -/
theorem IsPureCommRingHom.isEffectiveCodescentMorphism {R S : CommRingCat.{u}} {p : R ⟶ S}
    (hp : IsPureCommRingHom p) : IsEffectiveCodescentMorphism p := by
  have _ : (Under.pushout p).ReflectsIsomorphisms :=
    reflectsIsomorphisms_underPushout_of_isPure hp
  exact isEffectiveCodescentMorphism_of_reflectsIsomorphisms_of_preservesCosplitEqualizers p
    fun _ _ f g _ ↦ preservesCosplitEqualizer_underPushout_of_isPure hp f g

/-- **Joyal–Tierney Theorem (Effective Codescent)**: a morphism `p : R ⟶ S` in `CommRingCat.{u}`
is an effective codescent morphism if and only if `p` is a pure monomorphism of `R`-modules. -/
theorem isEffectiveCodescentMorphism_commRingCat_iff {R S : CommRingCat.{u}} (p : R ⟶ S) :
    IsEffectiveCodescentMorphism p ↔ IsPureCommRingHom p :=
  ⟨fun hp ↦ hp.isCodescentMorphism.isPureCommRingHom, fun hp ↦ hp.isEffectiveCodescentMorphism⟩

/-- **Joyal–Tierney Theorem (Codescent)**: a morphism `p : R ⟶ S` in `CommRingCat.{u}` is a
codescent morphism if and only if `p` is a pure monomorphism of `R`-modules. -/
theorem isCodescentMorphism_commRingCat_iff {R S : CommRingCat.{u}} (p : R ⟶ S) :
    IsCodescentMorphism p ↔ IsPureCommRingHom p :=
  ⟨fun hp ↦ hp.isPureCommRingHom, fun hp ↦ hp.isEffectiveCodescentMorphism.isCodescentMorphism⟩

/-- In `CommRingCat.{u}`, every codescent morphism is an effective codescent morphism. -/
theorem isEffectiveCodescentMorphism_commRingCat_iff_isCodescentMorphism {R S : CommRingCat.{u}}
    (p : R ⟶ S) : IsEffectiveCodescentMorphism p ↔ IsCodescentMorphism p :=
  (isEffectiveCodescentMorphism_commRingCat_iff p).trans
    (isCodescentMorphism_commRingCat_iff p).symm

/-- Every codescent morphism in `CommRingCat.{u}` is an effective codescent morphism. -/
theorem IsCodescentMorphism.isEffectiveCodescentMorphism_commRingCat {R S : CommRingCat.{u}}
    {p : R ⟶ S} (hp : IsCodescentMorphism p) : IsEffectiveCodescentMorphism p :=
  (isEffectiveCodescentMorphism_commRingCat_iff_isCodescentMorphism p).mpr hp

/-- Every effective codescent morphism in `CommRingCat.{u}` satisfies `HasRingIdealExtension`. -/
theorem IsEffectiveCodescentMorphism.hasRingIdealExtension {R S : CommRingCat.{u}} {p : R ⟶ S}
    (hp : IsEffectiveCodescentMorphism p) : HasRingIdealExtension p.hom :=
  ((isEffectiveCodescentMorphism_commRingCat_iff p).mp hp).hasRingIdealExtension

end JoyalTierneyProof

/-! ### 3. Grothendieck's faithfully flat theorem and ideal-extension converses -/

section GrothendieckAndIdealExtensionCorollaries

universe u

/-- **Grothendieck's Faithfully Flat Descent Theorem**: any morphism `p : R ⟶ S` in
`CommRingCat.{u}` whose underlying ring homomorphism is faithfully flat is an effective codescent
morphism. -/
theorem isEffectiveCodescentMorphism_commRingCat_of_faithfullyFlat {R S : CommRingCat.{u}}
    (p : R ⟶ S) (hf : p.hom.FaithfullyFlat) : IsEffectiveCodescentMorphism p :=
  (IsPureCommRingHom.of_faithfullyFlat hf).isEffectiveCodescentMorphism

/-- Over a principal ideal domain `R : CommRingCat.{u}`, every morphism `p : R ⟶ S` satisfying
`HasRingIdealExtension p.hom` is an effective codescent morphism. -/
theorem isEffectiveCodescentMorphism_commRingCat_of_hasRingIdealExtension_of_pid
    {R S : CommRingCat.{u}} (p : R ⟶ S) [IsDomain R] [IsPrincipalIdealRing R]
    (hExt : HasRingIdealExtension p.hom) : IsEffectiveCodescentMorphism p :=
  (IsPureCommRingHom.of_hasRingIdealExtension_of_pid hExt).isEffectiveCodescentMorphism

/-- If `p : R ⟶ S` in `CommRingCat.{u}` makes `S` a flat `R`-module and satisfies
`HasRingIdealExtension p.hom`, then `p` is an effective codescent morphism. -/
theorem isEffectiveCodescentMorphism_commRingCat_of_hasRingIdealExtension_of_flat
    {R S : CommRingCat.{u}} (p : R ⟶ S)
    (hFlat : let _ : Algebra R S := p.hom.toAlgebra; Module.Flat R S)
    (hExt : HasRingIdealExtension p.hom) : IsEffectiveCodescentMorphism p :=
  (IsPureCommRingHom.of_hasRingIdealExtension_of_flat hFlat hExt).isEffectiveCodescentMorphism

/-- Fieldhouse's projective converse in `CommRingCat.{u}`: if `p : R ⟶ S` makes `S` a projective
`R`-module and satisfies `HasRingIdealExtension p.hom`, then `p` is an effective codescent
morphism. -/
theorem isEffectiveCodescentMorphism_commRingCat_of_hasRingIdealExtension_of_projective
    {R S : CommRingCat.{u}} (p : R ⟶ S)
    (hProj : let _ : Algebra R S := p.hom.toAlgebra; Module.Projective R S)
    (hExt : HasRingIdealExtension p.hom) : IsEffectiveCodescentMorphism p :=
  (IsPureCommRingHom.of_hasRingIdealExtension_of_projective hProj hExt).isEffectiveCodescentMorphism

end GrothendieckAndIdealExtensionCorollaries

/-! ### 4. Categorical counterexamples in `CommRingCat.{0}` -/

section CategoricalCounterexamples

/-- The diagonal finite extension `counterexampleHom : CounterexampleR →+* CounterexampleS` viewed
as a morphism in `CommRingCat.{0}`. -/
def counterexampleCommRingHom :
    CommRingCat.of CounterexampleR ⟶ CommRingCat.of CounterexampleS :=
  CommRingCat.ofHom counterexampleHom

/-- `counterexampleCommRingHom` satisfies the ring-theoretic ideal extension property. -/
theorem hasRingIdealExtension_counterexampleCommRingHom :
    HasRingIdealExtension counterexampleCommRingHom.hom :=
  hasRingIdealExtension_counterexampleHom

/-- `counterexampleCommRingHom` is a monomorphism in `CommRingCat.{0}`. -/
theorem mono_counterexampleCommRingHom : Mono counterexampleCommRingHom :=
  ConcreteCategory.mono_of_injective counterexampleCommRingHom counterexampleHom_injective

private def linearMapTransferAlgebra.{u} {R Q S : Type u} [CommRing R] [AddCommGroup Q]
    [Module R Q] [CommRing S] (alg₁ : Algebra R S) [Algebra R S]
    (halg : @algebraMap R S _ _ alg₁ = algebraMap R S) (h : Q →ₗ[R] S) :
    @LinearMap R R _ _ (RingHom.id R) Q S _ _ _ alg₁.toModule :=
  @LinearMap.mk R R _ _ (RingHom.id R) Q S _ _ _ alg₁.toModule
    { toFun := h, map_add' := h.map_add }
    (fun r q ↦ by
      have hm := h.map_smul r q
      rw [@Algebra.smul_def R S _ _ _ r (h q), ← halg, ← @Algebra.smul_def R S _ _ alg₁] at hm
      exact hm)

private theorem isPureMono_algebraLinearMap_of_algebraMap_eq.{u} {R S : Type u} [CommRing R]
    [CommRing S] (alg₁ : Algebra R S) [Algebra R S]
    (halg : @algebraMap R S _ _ alg₁ = algebraMap R S)
    (hp : let _ := alg₁; (Algebra.linearMap R S).IsPureMono) :
    (Algebra.linearMap R S).IsPureMono := by
  refine ⟨fun x₁ x₂ hx ↦ hp.1 (by simpa [halg] using hx), ?_⟩
  intro P Q _ _ _ _ _ _ f g ⟨h, hfg⟩
  refine hp.2 f g ⟨linearMapTransferAlgebra alg₁ halg h, ?_⟩
  refine @LinearMap.ext R R P S _ _ _ _ _ alg₁.toModule (RingHom.id R) _ _ fun p ↦ ?_
  have hp' := LinearMap.congr_fun hfg p
  change h (f p) = algebraMap R S (g p) at hp'
  change h (f p) = @algebraMap R S _ _ alg₁ (g p)
  rw [halg]
  exact hp'

/-- Although `counterexampleCommRingHom` is a monomorphism in `CommRingCat.{0}` satisfying
`HasRingIdealExtension`, it is not a pure morphism in `CommRingCat.{0}`. -/
theorem not_isPureCommRingHom_counterexampleCommRingHom :
    ¬ IsPureCommRingHom counterexampleCommRingHom := by
  intro hp
  have hpStd : (Algebra.linearMap CounterexampleR CounterexampleS).IsPureMono :=
    isPureMono_algebraLinearMap_of_algebraMap_eq counterexampleHom.toAlgebra rfl hp
  exact not_isPureMono_counterexample hpStd

/-- `counterexampleCommRingHom` is a monomorphism in `CommRingCat.{0}` with the ideal extension
property that is not a codescent morphism. -/
theorem not_isCodescentMorphism_counterexampleCommRingHom :
    ¬ IsCodescentMorphism counterexampleCommRingHom :=
  fun hc ↦ not_isPureCommRingHom_counterexampleCommRingHom hc.isPureCommRingHom

/-- `counterexampleCommRingHom` is a monomorphism in `CommRingCat.{0}` with the ideal extension
property that is not an effective codescent morphism. -/
theorem not_isEffectiveCodescentMorphism_counterexampleCommRingHom :
    ¬ IsEffectiveCodescentMorphism counterexampleCommRingHom :=
  fun he ↦ not_isCodescentMorphism_counterexampleCommRingHom he.isCodescentMorphism

private theorem mono_amalgamationInl₁_commRingCat :
    Mono (CommRingCat.ofHom amalgamationInl₁) :=
  ConcreteCategory.mono_of_injective (CommRingCat.ofHom amalgamationInl₁)
    TrivSqZeroExt.inl_injective

private theorem mono_amalgamationInl₂_commRingCat :
    Mono (CommRingCat.ofHom amalgamationInl₂) :=
  ConcreteCategory.mono_of_injective (CommRingCat.ofHom amalgamationInl₂) Int.cast_injective

/-- Along the amalgamation span `amalgamationInl₁` and `amalgamationInl₂` in `CommRingCat.{0}`,
the left pushout injection fails to be a monomorphism. -/
theorem not_mono_pushout_inl_amalgamation :
    ¬ Mono (Limits.pushout.inl (CommRingCat.ofHom amalgamationInl₁)
      (CommRingCat.ofHom amalgamationInl₂)) := by
  intro hMono
  let m₁ := CommRingCat.ofHom amalgamationInl₁
  let m₂ := CommRingCat.ofHom amalgamationInl₂
  have hInj : Function.Injective (Limits.pushout.inl m₁ m₂).hom :=
    (ConcreteCategory.mono_iff_injective_of_preservesPullback (Limits.pushout.inl m₁ m₂)).mp hMono
  have hComm : (Limits.pushout.inl m₁ m₂).hom.comp amalgamationInl₁ =
      (Limits.pushout.inr m₁ m₂).hom.comp amalgamationInl₂ :=
    congrArg CommRingCat.Hom.hom (Limits.pushout.condition (f := m₁) (g := m₂))
  exact not_injective_of_commutes_amalgamationSpan
    (Limits.pushout.inl m₁ m₂).hom (Limits.pushout.inr m₁ m₂).hom hComm hInj

/-- The embedding `amalgamationInl₂ : ℤ →+* ℚ` is a monomorphism in `CommRingCat.{0}` that fails
to be a codescent morphism (its pushout along `amalgamationInl₁` is not a monomorphism). -/
theorem not_isCodescentMorphism_amalgamationInl₂ :
    ¬ IsCodescentMorphism (CommRingCat.ofHom amalgamationInl₂) := by
  intro hc
  have hReg : IsRegularMono (Limits.pushout.inl (CommRingCat.ofHom amalgamationInl₁)
      (CommRingCat.ofHom amalgamationInl₂)) :=
    (isCodescentMorphism_iff_isCouniversalRegularMono _).mp hc
      (CommRingCat.ofHom amalgamationInl₁)
  exact not_mono_pushout_inl_amalgamation hReg.regularMono.some.mono

/-- The embedding `amalgamationInl₂ : ℤ →+* ℚ` fails to be an effective codescent morphism in
`CommRingCat.{0}`. -/
theorem not_isEffectiveCodescentMorphism_amalgamationInl₂ :
    ¬ IsEffectiveCodescentMorphism (CommRingCat.ofHom amalgamationInl₂) :=
  fun he ↦ not_isCodescentMorphism_amalgamationInl₂ he.isCodescentMorphism

/-- Failure of the amalgamation property in `CommRingCat.{0}`: there exist commutative rings
`B, A₁, A₂` and monomorphisms `m₁ : B ⟶ A₁`, `m₂ : B ⟶ A₂` in `CommRingCat.{0}` such that the
pushout injection `Limits.pushout.inl m₁ m₂` is not a monomorphism. -/
theorem exists_commRingCat_pushout_not_mono :
    ∃ (B A₁ A₂ : CommRingCat.{0}) (m₁ : B ⟶ A₁) (m₂ : B ⟶ A₂),
      Mono m₁ ∧ Mono m₂ ∧ ¬ Mono (Limits.pushout.inl m₁ m₂) :=
  ⟨CommRingCat.of ℤ, CommRingCat.of AmalgamationSpanA₁, CommRingCat.of ℚ,
    CommRingCat.ofHom amalgamationInl₁, CommRingCat.ofHom amalgamationInl₂,
    mono_amalgamationInl₁_commRingCat, mono_amalgamationInl₂_commRingCat,
    not_mono_pushout_inl_amalgamation⟩

end CategoricalCounterexamples

end Papers.arxiv_2308_04747
