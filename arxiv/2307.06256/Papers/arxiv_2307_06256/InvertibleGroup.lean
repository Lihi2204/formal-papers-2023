module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel S. Gevorgyan, "Groups of Binary
   Operations and Binary $G$-Spaces", arXiv:2307.06256v1, https://arxiv.org/abs/2307.06256v1, DOI:
   https://doi.org/10.1016/j.topol.2015.12.024. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Bool
public import Papers.arxiv_2307_06256.BinaryOperations

import PaperLib.Topology.CompactOpen.MappingSpace.Group

/-!
# Topological-Group Structure and Mapping-Space Isomorphism for Invertible Binary Operations

This module formalizes the second half of Section 2 (together with the complete two-point and
three-point group computations of Example 1) of Pavel S. Gevorgyan, *Groups of Binary Operations
and Binary $G$-Spaces*, `arXiv:2307.06256v1`, under standard Lean axioms.

For any topological space `X`, sending a self-homeomorphism `f : Homeomorph.WithForwardCompactOpen
X X` to the first-coordinate-independent invertible binary operation `(t, x) ↦ f.ofTopology x`
defines an injective group homomorphism `InvertibleBinaryOp.ofHomeomorph` that is also a
topological embedding (`InvertibleBinaryOp.isEmbedding_ofHomeomorph`), identifying `H(X)` as a
topological group with the subgroup `(InvertibleBinaryOp.ofHomeomorph (X := X)).range` of
`InvertibleBinaryOp X` (`H_2(X)`).

When `X` is locally compact, locally connected, and regular (in particular, Hausdorff), currying
and slicewise homeomorphicity assemble into the topological-group isomorphism
`InvertibleBinaryOp.continuousMapHomeomorphMulEquiv :
C(X, Homeomorph.WithForwardCompactOpen X X) ≃ₜ* InvertibleBinaryOp X` (and its bilateral
counterpart `InvertibleBinaryOp.continuousMapBilateralHomeomorphMulEquiv :
C(X, X ≃ₜ X) ≃ₜ* InvertibleBinaryOp X`). Transporting the topological-group structure of
`C(X, Homeomorph.WithForwardCompactOpen X X)` makes `InvertibleBinaryOp X` a topological group, and
on any finite Hausdorff (or `T₁`) space of cardinality `n` yields the cardinality formula
`Nat.card (InvertibleBinaryOp X) = n ! ^ n` (giving `(3!)^3 = 216` on `Fin 3`). On the two-point
discrete space `Bool`, we also construct the cyclic isomorphism
`Equiv.Perm.boolMulEquivZMod2 : Equiv.Perm Bool ≃* Multiplicative (ZMod 2)`, the explicit
generators `boolPhi1`, `boolPhi2`, and `boolPhi3` of `InvertibleBinaryOp Bool`, their complete
Cayley multiplication table, two-generator subgroup closure, and the Klein four-group isomorphism
`InvertibleBinaryOp.boolMulEquivKleinFour :
InvertibleBinaryOp Bool ≃* Multiplicative (ZMod 2 × ZMod 2)`.

## Main declarations

- `InvertibleBinaryOp.ofHomeomorph`, `InvertibleBinaryOp.isEmbedding_ofHomeomorph`,
  `InvertibleBinaryOp.ofHomeomorphRangeContinuousMulEquiv`,
  `InvertibleBinaryOp.exists_subgroup_continuousMulEquiv_homeomorph`:
  canonical topological-group embedding of `H(X)` onto a subgroup of `H_2(X)` for arbitrary `X`.
- `InvertibleBinaryOp.continuousMapHomeomorphMulEquiv`,
  `InvertibleBinaryOp.continuousMapBilateralHomeomorphMulEquiv`,
  `InvertibleBinaryOp.preimage_subbaseSet_continuousMapHomeomorphMulEquiv`,
  `InvertibleBinaryOp.exists_continuousMulEquiv_invertibleBinaryOp`:
  topological-group isomorphism `C(X, H(X)) ≃ₜ* H_2(X)` and compact-open subbase preimage identity
  on locally compact, locally connected, regular or Hausdorff spaces.
- `InvertibleBinaryOp.instIsTopologicalGroupOfLocallyConnected`,
  `InvertibleBinaryOp.isTopologicalGroup_of_locallyConnected`:
  topological-group structure on `H_2(X)` for locally compact, locally connected spaces.
- `Homeomorph.WithForwardCompactOpen.permMulEquivOfDiscrete`,
  `InvertibleBinaryOp.natCard_eq_factorial_pow_of_t1Space`,
  `InvertibleBinaryOp.natCard_eq_factorial_pow`, `InvertibleBinaryOp.natCard_fin_three`:
  discrete identification `H(X) ≃* Equiv.Perm X` and finite order formula `|H_2(X)| = (n!)^n`.
- `Equiv.Perm.boolMulEquivZMod2`, `InvertibleBinaryOp.boolPhi1`, `InvertibleBinaryOp.boolPhi2`,
  `InvertibleBinaryOp.boolPhi3`, `InvertibleBinaryOp.closure_boolPhi1_boolPhi2`,
  `InvertibleBinaryOp.boolMulEquivKleinFour`:
  complete Cayley table, two-generator presentation, and Klein four-group isomorphism on `Bool`.

## Source correspondence

Formalizes Section 2, Example 1 and Section 2, second half of `arXiv:2307.06256v1` (compiled
equation numbers):

- Section 2, Proposition 2:
  `InvertibleBinaryOp.ofHomeomorph`, `InvertibleBinaryOp.isEmbedding_ofHomeomorph`,
  `InvertibleBinaryOp.ofHomeomorphRangeContinuousMulEquiv`,
  `InvertibleBinaryOp.exists_subgroup_continuousMulEquiv_homeomorph`.
- Section 2, Theorem 6 (Eq. (10)):
  `InvertibleBinaryOp.continuousMapHomeomorphMulEquiv`,
  `InvertibleBinaryOp.continuousMapBilateralHomeomorphMulEquiv`,
  `InvertibleBinaryOp.preimage_subbaseSet_continuousMapHomeomorphMulEquiv`,
  `InvertibleBinaryOp.exists_continuousMulEquiv_invertibleBinaryOp`.
- Section 2, Corollary 1:
  `InvertibleBinaryOp.instIsTopologicalGroupOfLocallyConnected`,
  `InvertibleBinaryOp.isTopologicalGroup_of_locallyConnected`.
- Section 2, Corollary 2:
  `Homeomorph.WithForwardCompactOpen.permMulEquivOfDiscrete`,
  `InvertibleBinaryOp.natCard_eq_factorial_pow_of_t1Space`,
  `InvertibleBinaryOp.natCard_eq_factorial_pow`.
- Section 2, Example 1:
  `Equiv.Perm.boolMulEquivZMod2`, `InvertibleBinaryOp.boolPhi1`, `InvertibleBinaryOp.boolPhi2`,
  `InvertibleBinaryOp.boolPhi3`, `InvertibleBinaryOp.boolPhi1_mul_self`,
  `InvertibleBinaryOp.boolPhi2_mul_self`, `InvertibleBinaryOp.boolPhi3_mul_self`,
  `InvertibleBinaryOp.boolPhi1_mul_boolPhi2`, `InvertibleBinaryOp.boolPhi2_mul_boolPhi1`,
  `InvertibleBinaryOp.boolPhi1_mul_boolPhi3`, `InvertibleBinaryOp.boolPhi3_mul_boolPhi1`,
  `InvertibleBinaryOp.boolPhi2_mul_boolPhi3`, `InvertibleBinaryOp.boolPhi3_mul_boolPhi2`,
  `InvertibleBinaryOp.closure_boolPhi1_boolPhi2`, `InvertibleBinaryOp.boolMulEquivKleinFour`,
  `InvertibleBinaryOp.natCard_fin_three`.
-/

public section

open Set Topology

namespace Papers.arxiv_2307_06256

/-! ### 1. Embedding `H(X)` into `H_2(X)` on arbitrary topological spaces -/

namespace Homeomorph.WithForwardCompactOpen

section ForgetToContinuousMap
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Forgetful continuous map sending `h : Homeomorph.WithForwardCompactOpen X Y` to its underlying
forward continuous map in `C(X, Y)`. -/
def toContinuousMapHom : C(Homeomorph.WithForwardCompactOpen X Y, C(X, Y)) where
  toFun h := h.ofTopology.toContinuousMap
  continuous_toFun := by
    let _ : TopologicalSpace (X ≃ₜ Y) := Homeomorph.forwardCompactOpen
    exact Homeomorph.isEmbedding_toContinuousMap_forwardCompactOpen.continuous.comp
      (WithTopology.continuous_ofTopology Homeomorph.forwardCompactOpen)

/-- Definitional formula for `Homeomorph.WithForwardCompactOpen.toContinuousMapHom`. -/
theorem toContinuousMapHom_def :
    (toContinuousMapHom : Homeomorph.WithForwardCompactOpen X Y → C(X, Y)) =
      fun h ↦ h.ofTopology.toContinuousMap := by
  rfl

@[simp, grind =]
theorem toContinuousMapHom_apply (h : Homeomorph.WithForwardCompactOpen X Y) :
    toContinuousMapHom h = h.ofTopology.toContinuousMap := by
  rfl

/-- `Homeomorph.WithForwardCompactOpen.toContinuousMapHom` is a topological embedding into
`C(X, Y)`. -/
theorem isEmbedding_toContinuousMapHom :
    IsEmbedding (toContinuousMapHom : Homeomorph.WithForwardCompactOpen X Y → C(X, Y)) := by
  let _ : TopologicalSpace (X ≃ₜ Y) := Homeomorph.forwardCompactOpen
  have heq : (toContinuousMapHom : Homeomorph.WithForwardCompactOpen X Y → C(X, Y)) =
      Homeomorph.toContinuousMap ∘ WithTopology.ofTopology := rfl
  rw [heq]
  exact Homeomorph.isEmbedding_toContinuousMap_forwardCompactOpen.comp
    (Function.LeftInverse.isEmbedding
      (WithTopology.toTopology_ofTopology Homeomorph.forwardCompactOpen)
      (WithTopology.continuous_toTopology Homeomorph.forwardCompactOpen)
      (WithTopology.continuous_ofTopology Homeomorph.forwardCompactOpen))

end ForgetToContinuousMap

section DiscretePerm
variable (X : Type*) [TopologicalSpace X] [DiscreteTopology X]

/-- On a discrete space `X`, the self-homeomorphism group `Homeomorph.WithForwardCompactOpen X X`
is canonically isomorphic as a group to the symmetric group `Equiv.Perm X`. -/
def permMulEquivOfDiscrete : Homeomorph.WithForwardCompactOpen X X ≃* Equiv.Perm X where
  toFun h := h.ofTopology.toEquiv
  invFun σ := WithTopology.toTopology Homeomorph.forwardCompactOpen σ.toHomeomorphOfDiscrete
  left_inv _ := WithTopology.ofTopology_injective _ (Homeomorph.ext fun _ ↦ rfl)
  right_inv _ := Equiv.ext fun _ ↦ rfl
  map_mul' _ _ := rfl

/-- Underlying-function formula for `Homeomorph.WithForwardCompactOpen.permMulEquivOfDiscrete`. -/
theorem permMulEquivOfDiscrete_def :
    (permMulEquivOfDiscrete X : Homeomorph.WithForwardCompactOpen X X → Equiv.Perm X) =
      fun h ↦ h.ofTopology.toEquiv := by
  rfl

@[simp, grind =]
theorem permMulEquivOfDiscrete_apply (h : Homeomorph.WithForwardCompactOpen X X) :
    permMulEquivOfDiscrete X h = h.ofTopology.toEquiv := by
  rfl

@[simp, grind =]
theorem permMulEquivOfDiscrete_symm_apply (σ : Equiv.Perm X) :
    (permMulEquivOfDiscrete X).symm σ =
      WithTopology.toTopology Homeomorph.forwardCompactOpen σ.toHomeomorphOfDiscrete := by
  rfl

end DiscretePerm

end Homeomorph.WithForwardCompactOpen

namespace InvertibleBinaryOp

section OfHomeomorph
variable {X : Type*} [TopologicalSpace X]

/-- Group homomorphism embedding `Homeomorph.WithForwardCompactOpen X X` into
`InvertibleBinaryOp X` by `(t, x) ↦ f.ofTopology x`. -/
def ofHomeomorph : Homeomorph.WithForwardCompactOpen X X →* InvertibleBinaryOp X where
  toFun f :=
    { toBinaryOp := ⟨f.ofTopology.toContinuousMap.comp ContinuousMap.snd⟩
      invBinaryOp := ⟨f.ofTopology.symm.toContinuousMap.comp ContinuousMap.snd⟩
      mul_inv := by
        ext t x
        simp
      inv_mul := by
        ext t x
        simp }
  map_one' := toBinaryOp_injective (by ext t x; simp)
  map_mul' f g := toBinaryOp_injective (by ext t x; simp)

/-- Underlying `ContinuousBinaryOp` formula for `InvertibleBinaryOp.ofHomeomorph`. -/
theorem ofHomeomorph_def (f : Homeomorph.WithForwardCompactOpen X X) :
    (ofHomeomorph f).toBinaryOp = ⟨f.ofTopology.toContinuousMap.comp ContinuousMap.snd⟩ := by
  rfl

@[simp, grind =]
theorem toBinaryOp_ofHomeomorph (f : Homeomorph.WithForwardCompactOpen X X) :
    (ofHomeomorph f).toBinaryOp = ⟨f.ofTopology.toContinuousMap.comp ContinuousMap.snd⟩ := by
  rfl

@[simp, grind =]
theorem ofHomeomorph_apply (f : Homeomorph.WithForwardCompactOpen X X) (t x : X) :
    ofHomeomorph f (t, x) = f.ofTopology x := by
  change (ofHomeomorph f).toBinaryOp (t, x) = f.ofTopology x
  rw [toBinaryOp_ofHomeomorph]
  simp

@[simp, grind =]
theorem sliceHomeomorph_ofHomeomorph (f : Homeomorph.WithForwardCompactOpen X X) (t : X) :
    (ofHomeomorph f).sliceHomeomorph t = f.ofTopology := by
  ext x
  simp

/-- `InvertibleBinaryOp.ofHomeomorph` is injective on every topological space `X`. -/
theorem ofHomeomorph_injective : Function.Injective (ofHomeomorph (X := X)) := by
  intro f₁ f₂ h
  apply WithTopology.ofTopology_injective Homeomorph.forwardCompactOpen
  ext x
  simpa using congrArg (fun φ : InvertibleBinaryOp X ↦ φ (x, x)) h

/-- `InvertibleBinaryOp.ofHomeomorph` is continuous on every topological space `X`. -/
@[fun_prop]
theorem continuous_ofHomeomorph : Continuous (ofHomeomorph (X := X)) := by
  rw [isInducing_toBinaryOp.continuous_iff,
    ContinuousBinaryOp.isInducing_toContinuousMap.continuous_iff]
  exact (ContinuousMap.continuous_precomp ContinuousMap.snd).comp
    Homeomorph.WithForwardCompactOpen.toContinuousMapHom.continuous

/-- `InvertibleBinaryOp.ofHomeomorph` is a topological embedding for every topological space `X`. -/
theorem isEmbedding_ofHomeomorph : IsEmbedding (ofHomeomorph (X := X)) := by
  rcases isEmpty_or_nonempty X with hX | hne
  · have : Subsingleton (X ≃ₜ X) := ⟨fun h₁ h₂ ↦ Homeomorph.ext fun x ↦ hX.elim x⟩
    exact .of_subsingleton _
  · obtain ⟨t₀⟩ := hne
    let sliceAt : InvertibleBinaryOp X → C(X, X) :=
      fun φ ↦ φ.toBinaryOp.toContinuousMap.comp (ContinuousMap.coev X X t₀)
    have hslice_cont : Continuous sliceAt :=
      (ContinuousMap.continuous_precomp (ContinuousMap.coev X X t₀)).comp
        (ContinuousBinaryOp.isInducing_toContinuousMap.continuous.comp continuous_toBinaryOp)
    have hcomp : sliceAt ∘ (ofHomeomorph (X := X)) =
        Homeomorph.WithForwardCompactOpen.toContinuousMapHom := by
      ext f x
      simp [sliceAt]
    refine .of_comp continuous_ofHomeomorph hslice_cont ?_
    rw [hcomp]
    exact Homeomorph.WithForwardCompactOpen.isEmbedding_toContinuousMapHom

variable (X) in
/-- Topological-group isomorphism between `Homeomorph.WithForwardCompactOpen X X` (`H(X)`) and its
image subgroup `(ofHomeomorph (X := X)).range` inside `InvertibleBinaryOp X` (`H_2(X)`). -/
noncomputable def ofHomeomorphRangeContinuousMulEquiv :
    Homeomorph.WithForwardCompactOpen X X ≃ₜ* (ofHomeomorph (X := X)).range :=
  let e := MonoidHom.ofInjective (ofHomeomorph_injective (X := X))
  have he : IsInducing e :=
    (IsInducing.of_comp_iff IsInducing.subtypeVal).mp isEmbedding_ofHomeomorph.isInducing
  ContinuousMulEquiv.mk' (e.toEquiv.toHomeomorphOfIsInducing he) e.map_mul

/-- Underlying-function formula for `InvertibleBinaryOp.ofHomeomorphRangeContinuousMulEquiv`. -/
theorem ofHomeomorphRangeContinuousMulEquiv_def (f : Homeomorph.WithForwardCompactOpen X X) :
    (ofHomeomorphRangeContinuousMulEquiv X f : InvertibleBinaryOp X) = ofHomeomorph f := by
  rfl

@[simp, grind =]
theorem val_ofHomeomorphRangeContinuousMulEquiv (f : Homeomorph.WithForwardCompactOpen X X) :
    (ofHomeomorphRangeContinuousMulEquiv X f : InvertibleBinaryOp X) = ofHomeomorph f := by
  rfl

@[simp, grind =]
theorem ofHomeomorph_ofHomeomorphRangeContinuousMulEquiv_symm
    (g : (ofHomeomorph (X := X)).range) :
    ofHomeomorph ((ofHomeomorphRangeContinuousMulEquiv X).symm g) = g :=
  MonoidHom.apply_ofInjective_symm ofHomeomorph_injective g

variable (X) in
/-- For any topological space `X`, the self-homeomorphism group
`Homeomorph.WithForwardCompactOpen X X` is algebraically and topologically isomorphic to a subgroup
of `InvertibleBinaryOp X`. -/
theorem exists_subgroup_continuousMulEquiv_homeomorph :
    ∃ H : Subgroup (InvertibleBinaryOp X),
      Nonempty (Homeomorph.WithForwardCompactOpen X X ≃ₜ* H) :=
  ⟨(ofHomeomorph (X := X)).range, ⟨ofHomeomorphRangeContinuousMulEquiv X⟩⟩

/-- For any invertible binary operation `φ : InvertibleBinaryOp X`, sending `t : X` to the slice
homeomorphism `φ.sliceHomeomorph t` defines a continuous map into
`Homeomorph.WithForwardCompactOpen X X`. -/
def sliceForwardContinuousMap (φ : InvertibleBinaryOp X) :
    C(X, Homeomorph.WithForwardCompactOpen X X) where
  toFun t := WithTopology.toTopology Homeomorph.forwardCompactOpen (φ.sliceHomeomorph t)
  continuous_toFun := by
    rw [Homeomorph.WithForwardCompactOpen.isEmbedding_toContinuousMapHom.continuous_iff]
    have heq : Homeomorph.WithForwardCompactOpen.toContinuousMapHom ∘
        (fun t : X ↦ WithTopology.toTopology Homeomorph.forwardCompactOpen (φ.sliceHomeomorph t)) =
        φ.toBinaryOp.slice := by
      ext t x
      simp
    rw [heq]
    exact φ.toBinaryOp.continuous_slice

/-- Definitional formula for `InvertibleBinaryOp.sliceForwardContinuousMap`. -/
theorem sliceForwardContinuousMap_def (φ : InvertibleBinaryOp X) (t : X) :
    φ.sliceForwardContinuousMap t =
      WithTopology.toTopology Homeomorph.forwardCompactOpen (φ.sliceHomeomorph t) := by
  rfl

@[simp, grind =]
theorem sliceForwardContinuousMap_apply (φ : InvertibleBinaryOp X) (t : X) :
    φ.sliceForwardContinuousMap t =
      WithTopology.toTopology Homeomorph.forwardCompactOpen (φ.sliceHomeomorph t) := by
  rfl

end OfHomeomorph

/-! ### 2. Topological-group isomorphism `C(X, H(X)) ≃ₜ* H_2(X)` and consequences -/

section UncurrySliceHelper
variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]

private theorem isHomeomorph_slice_uncurry_postcomp
    (f : C(X, Homeomorph.WithForwardCompactOpen X X)) (t : X) :
    IsHomeomorph
      ((⟨ContinuousMap.uncurry
        (Homeomorph.WithForwardCompactOpen.toContinuousMapHom.comp f)⟩ :
          ContinuousBinaryOp X).slice t) := by
  have heq :
      (⟨ContinuousMap.uncurry
        (Homeomorph.WithForwardCompactOpen.toContinuousMapHom.comp f)⟩ :
          ContinuousBinaryOp X).slice t =
        (f t).ofTopology.toContinuousMap := by
    ext x
    simp
  rw [heq, Homeomorph.coe_toContinuousMap]
  exact (f t).ofTopology.isHomeomorph

end UncurrySliceHelper

section LocallyConnectedRegular
variable {X : Type*} [TopologicalSpace X] [RegularSpace X] [LocallyCompactSpace X]
  [LocallyConnectedSpace X]

/-- On a locally compact, locally connected, regular space `X`, `C(X, H(X))` (with `H(X)` carrying
the compact-open topology `Homeomorph.WithForwardCompactOpen X X`) and `InvertibleBinaryOp X` are
isomorphic as topological groups via `p(f)(t, x) = (f t).ofTopology x`. -/
noncomputable def continuousMapHomeomorphMulEquiv :
    C(X, Homeomorph.WithForwardCompactOpen X X) ≃ₜ* InvertibleBinaryOp X where
  toFun f :=
    ofForallIsHomeomorphSlice
      ⟨ContinuousMap.uncurry (Homeomorph.WithForwardCompactOpen.toContinuousMapHom.comp f)⟩
      (isHomeomorph_slice_uncurry_postcomp f)
  invFun := sliceForwardContinuousMap
  left_inv f := by
    ext t : 1
    apply WithTopology.ofTopology_injective Homeomorph.forwardCompactOpen
    ext x
    simp
  right_inv φ := by
    ext t x
    simp
  map_mul' f g := by
    ext t x
    simp
  continuous_toFun := by
    rw [isInducing_toBinaryOp.continuous_iff,
      ContinuousBinaryOp.isInducing_toContinuousMap.continuous_iff]
    have heq :
        (ContinuousBinaryOp.toContinuousMap ∘ toBinaryOp ∘
          fun f : C(X, Homeomorph.WithForwardCompactOpen X X) ↦
            ofForallIsHomeomorphSlice
              ⟨ContinuousMap.uncurry
                (Homeomorph.WithForwardCompactOpen.toContinuousMapHom.comp f)⟩
              (isHomeomorph_slice_uncurry_postcomp f)) =
          ContinuousMap.uncurry ∘ Homeomorph.WithForwardCompactOpen.toContinuousMapHom.comp := by
      ext f ⟨t, x⟩
      simp
    rw [heq]
    exact ContinuousMap.continuous_uncurry.comp
      (ContinuousMap.continuous_postcomp Homeomorph.WithForwardCompactOpen.toContinuousMapHom)
  continuous_invFun := by
    rw [(ContinuousMap.isEmbedding_postcomp
      Homeomorph.WithForwardCompactOpen.toContinuousMapHom
      Homeomorph.WithForwardCompactOpen.isEmbedding_toContinuousMapHom).continuous_iff]
    have heq :
        (Homeomorph.WithForwardCompactOpen.toContinuousMapHom.comp ∘
          (sliceForwardContinuousMap :
            InvertibleBinaryOp X → C(X, Homeomorph.WithForwardCompactOpen X X))) =
          ContinuousMap.curry ∘ ContinuousBinaryOp.toContinuousMap ∘ toBinaryOp := by
      ext φ t x
      simp
    rw [heq]
    exact ContinuousMap.continuous_curry.comp
      (ContinuousBinaryOp.isInducing_toContinuousMap.continuous.comp continuous_toBinaryOp)

/-- Underlying `ContinuousBinaryOp` formula for
`InvertibleBinaryOp.continuousMapHomeomorphMulEquiv`. -/
theorem continuousMapHomeomorphMulEquiv_def
    (f : C(X, Homeomorph.WithForwardCompactOpen X X)) :
    (continuousMapHomeomorphMulEquiv f).toBinaryOp =
      ⟨ContinuousMap.uncurry (Homeomorph.WithForwardCompactOpen.toContinuousMapHom.comp f)⟩ :=
  toBinaryOp_ofForallIsHomeomorphSlice _ _

@[simp, grind =]
theorem continuousMapHomeomorphMulEquiv_apply
    (f : C(X, Homeomorph.WithForwardCompactOpen X X)) (t x : X) :
    continuousMapHomeomorphMulEquiv f (t, x) = (f t).ofTopology x := by
  change (continuousMapHomeomorphMulEquiv f).toBinaryOp (t, x) = (f t).ofTopology x
  rw [continuousMapHomeomorphMulEquiv_def]
  simp

@[simp, grind =]
theorem continuousMapHomeomorphMulEquiv_symm_apply (φ : InvertibleBinaryOp X) (t : X) :
    (continuousMapHomeomorphMulEquiv (X := X)).symm φ t =
      WithTopology.toTopology Homeomorph.forwardCompactOpen (φ.sliceHomeomorph t) := by
  rfl

@[simp, grind =]
theorem sliceHomeomorph_continuousMapHomeomorphMulEquiv
    (f : C(X, Homeomorph.WithForwardCompactOpen X X)) (t : X) :
    (continuousMapHomeomorphMulEquiv f).sliceHomeomorph t = (f t).ofTopology := by
  ext x
  simp

/-- Explicit compact-open subbasic preimage identity for
`InvertibleBinaryOp.continuousMapHomeomorphMulEquiv`: the preimage of `W(K × K', U)` in `H_2(X)` is
`W(K, W(K', U))` in `C(X, H(X))`. -/
theorem preimage_subbaseSet_continuousMapHomeomorphMulEquiv (K K' U : Set X) :
    (continuousMapHomeomorphMulEquiv (X := X)) ⁻¹'
        {φ : InvertibleBinaryOp X | MapsTo φ (K ×ˢ K') U} =
      {f : C(X, Homeomorph.WithForwardCompactOpen X X) |
        MapsTo f K {h | MapsTo h.ofTopology K' U}} := by
  ext f
  simp only [mem_preimage, mem_ofPred_eq, MapsTo, Prod.forall, mem_prod, and_imp,
    continuousMapHomeomorphMulEquiv_apply]
  exact ⟨fun h t ht x hx ↦ h t x ht hx, fun h t x ht hx ↦ h ht hx⟩

/-- Topological-group isomorphism `C(X, X ≃ₜ X) ≃ₜ* InvertibleBinaryOp X` (using Arens's bilateral
compact-open topology on `X ≃ₜ X`) on a locally compact, locally connected, regular space `X`. -/
noncomputable def continuousMapBilateralHomeomorphMulEquiv :
    C(X, X ≃ₜ X) ≃ₜ* InvertibleBinaryOp X :=
  let post : C(X, X ≃ₜ X) ≃ₜ* C(X, Homeomorph.WithForwardCompactOpen X X) :=
    { toFun := ((Homeomorph.WithForwardCompactOpen.continuousMulEquiv X).symm :
        C(X ≃ₜ X, Homeomorph.WithForwardCompactOpen X X)).comp
      invFun := (Homeomorph.WithForwardCompactOpen.continuousMulEquiv X :
        C(Homeomorph.WithForwardCompactOpen X X, X ≃ₜ X)).comp
      left_inv := fun f ↦ by ext t; simp
      right_inv := fun f ↦ by ext t; simp
      map_mul' := fun f g ↦ by ext t; simp
      continuous_toFun := ContinuousMap.continuous_postcomp _
      continuous_invFun := ContinuousMap.continuous_postcomp _ }
  post.trans continuousMapHomeomorphMulEquiv

/-- Underlying-function formula for
`InvertibleBinaryOp.continuousMapBilateralHomeomorphMulEquiv`. -/
theorem continuousMapBilateralHomeomorphMulEquiv_def (f : C(X, X ≃ₜ X)) :
    continuousMapBilateralHomeomorphMulEquiv f =
      continuousMapHomeomorphMulEquiv
        (((Homeomorph.WithForwardCompactOpen.continuousMulEquiv X).symm :
          C(X ≃ₜ X, Homeomorph.WithForwardCompactOpen X X)).comp f) := by
  rfl

@[simp, grind =]
theorem continuousMapBilateralHomeomorphMulEquiv_apply (f : C(X, X ≃ₜ X)) (t x : X) :
    continuousMapBilateralHomeomorphMulEquiv f (t, x) = f t x := by
  simp [continuousMapBilateralHomeomorphMulEquiv_def]

@[simp, grind =]
theorem continuousMapBilateralHomeomorphMulEquiv_symm_apply
    (φ : InvertibleBinaryOp X) (t : X) :
    (continuousMapBilateralHomeomorphMulEquiv (X := X)).symm φ t = φ.sliceHomeomorph t := by
  change ((Homeomorph.WithForwardCompactOpen.continuousMulEquiv X :
    C(Homeomorph.WithForwardCompactOpen X X, X ≃ₜ X)).comp
      ((continuousMapHomeomorphMulEquiv (X := X)).symm φ)) t = φ.sliceHomeomorph t
  simp

/-- Whenever `X` is locally compact, locally connected, and regular, `InvertibleBinaryOp X` is a
topological group, transported along `continuousMapHomeomorphMulEquiv` from the topological group
`C(X, Homeomorph.WithForwardCompactOpen X X)`. -/
instance instIsTopologicalGroupOfLocallyConnected :
    IsTopologicalGroup (InvertibleBinaryOp X) := by
  let e := (continuousMapHomeomorphMulEquiv (X := X)).symm
  have hmul_map :
      Continuous
        (fun p : C(X, Homeomorph.WithForwardCompactOpen X X) ×
            C(X, Homeomorph.WithForwardCompactOpen X X) ↦ p.1 * p.2) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h1 :
        Continuous
          (fun q : (C(X, Homeomorph.WithForwardCompactOpen X X) ×
              C(X, Homeomorph.WithForwardCompactOpen X X)) × X ↦ q.1.1) :=
      continuous_fst.comp continuous_fst
    have h2 :
        Continuous
          (fun q : (C(X, Homeomorph.WithForwardCompactOpen X X) ×
              C(X, Homeomorph.WithForwardCompactOpen X X)) × X ↦ q.1.2) :=
      continuous_snd.comp continuous_fst
    exact (h1.eval continuous_snd).mul (h2.eval continuous_snd)
  have hinv_map :
      Continuous (fun f : C(X, Homeomorph.WithForwardCompactOpen X X) ↦ f⁻¹) := by
    have heq : (fun f : C(X, Homeomorph.WithForwardCompactOpen X X) ↦ f⁻¹) =
        (⟨fun g : Homeomorph.WithForwardCompactOpen X X ↦ g⁻¹, continuous_inv⟩ :
          C(Homeomorph.WithForwardCompactOpen X X,
            Homeomorph.WithForwardCompactOpen X X)).comp := by
      ext f x
      rfl
    rw [heq]
    exact ContinuousMap.continuous_postcomp _
  refine
    { continuous_mul := ?_
      continuous_inv := ?_ }
  · rw [e.toHomeomorph.isInducing.continuous_iff]
    change Continuous (fun p : InvertibleBinaryOp X × InvertibleBinaryOp X ↦ e (p.1 * p.2))
    have heq : (fun p : InvertibleBinaryOp X × InvertibleBinaryOp X ↦ e (p.1 * p.2)) =
        fun p ↦ e p.1 * e p.2 := by
      funext p
      exact map_mul e p.1 p.2
    rw [heq]
    exact hmul_map.comp
      ((e.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd))
  · rw [e.toHomeomorph.isInducing.continuous_iff]
    change Continuous (fun φ : InvertibleBinaryOp X ↦ e φ⁻¹)
    have heq : (fun φ : InvertibleBinaryOp X ↦ e φ⁻¹) = fun φ ↦ (e φ)⁻¹ := by
      funext φ
      exact map_inv e φ
    rw [heq]
    exact hinv_map.comp e.continuous

end LocallyConnectedRegular

section LocallyConnectedHausdorff
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [LocallyConnectedSpace X]

/-- On a locally compact, locally connected, Hausdorff space `X`, there exists a topological-group
isomorphism `p : C(X, Homeomorph.WithForwardCompactOpen X X) ≃ₜ* InvertibleBinaryOp X` acting by
`p f (t, x) = (f t).ofTopology x`. -/
theorem exists_continuousMulEquiv_invertibleBinaryOp :
    ∃ p : C(X, Homeomorph.WithForwardCompactOpen X X) ≃ₜ* InvertibleBinaryOp X,
      ∀ (f : C(X, Homeomorph.WithForwardCompactOpen X X)) (t x : X),
        p f (t, x) = (f t).ofTopology x :=
  ⟨continuousMapHomeomorphMulEquiv, continuousMapHomeomorphMulEquiv_apply⟩

/-- On a locally compact, locally connected, Hausdorff space `X`, `InvertibleBinaryOp X` (`H_2(X)`)
is a topological group. -/
theorem isTopologicalGroup_of_locallyConnected :
    IsTopologicalGroup (InvertibleBinaryOp X) :=
  inferInstance

end LocallyConnectedHausdorff

/-! ### 3. Order of `H_2(X)` on finite spaces -/

section FiniteCard

/-- For any finite `T₁` space `X` of cardinality `n`, `InvertibleBinaryOp X` has cardinality
`n ! ^ n`. -/
theorem natCard_eq_factorial_pow_of_t1Space {X : Type*} [TopologicalSpace X] [T1Space X]
    [Finite X] {n : ℕ} (hn : Nat.card X = n) :
    Nat.card (InvertibleBinaryOp X) = n.factorial ^ n := by
  rw [Nat.card_congr (continuousMapHomeomorphMulEquiv (X := X)).symm.toEquiv,
    Nat.card_congr ContinuousMap.equivFnOfDiscrete, Nat.card_fun,
    Nat.card_congr (Homeomorph.WithForwardCompactOpen.permMulEquivOfDiscrete X).toEquiv,
    Equiv.Perm.natCard_eq_factorial hn, hn]

/-- For any finite Hausdorff space `X` of cardinality `n`, `InvertibleBinaryOp X` has cardinality
`n ! ^ n`. -/
theorem natCard_eq_factorial_pow {X : Type*} [TopologicalSpace X] [T2Space X] [Finite X]
    {n : ℕ} (hn : Nat.card X = n) :
    Nat.card (InvertibleBinaryOp X) = n.factorial ^ n :=
  natCard_eq_factorial_pow_of_t1Space hn

/-- On a three-point discrete space `Fin 3`, the group `InvertibleBinaryOp (Fin 3)` has order
`(3!)^3 = 216`. -/
theorem natCard_fin_three : Nat.card (InvertibleBinaryOp (Fin 3)) = 216 := by
  rw [natCard_eq_factorial_pow (Nat.card_fin 3)]
  rfl

end FiniteCard

end InvertibleBinaryOp

/-! ### 4. Complete Example 1 computations on a two-point discrete space -/

namespace Equiv.Perm

/-- Every permutation of `Bool` is either the identity `1` or boolean negation `Equiv.boolNot`. -/
theorem eq_one_or_boolNot (σ : Equiv.Perm Bool) :
    σ = 1 ∨ σ = Equiv.boolNot := by
  cases h0 : σ false <;> cases h1 : σ true
  · exact absurd (σ.injective (h0.trans h1.symm)) Bool.false_ne_true
  · exact Or.inl (Equiv.ext fun b ↦ by cases b <;> assumption)
  · exact Or.inr (Equiv.ext fun b ↦ by cases b <;> assumption)
  · exact absurd (σ.injective (h0.trans h1.symm)) Bool.false_ne_true

/-- The symmetric group `Equiv.Perm Bool` on a two-point set is isomorphic to the cyclic group of
order `2`, `Multiplicative (ZMod 2)`, sending `1` to `ofAdd 0` and `Equiv.boolNot` to `ofAdd 1`. -/
def boolMulEquivZMod2 : Equiv.Perm Bool ≃* Multiplicative (ZMod 2) where
  toFun σ := Multiplicative.ofAdd (if σ false then (1 : ZMod 2) else 0)
  invFun z := if z.toAdd = 0 then 1 else Equiv.boolNot
  left_inv σ := by
    rcases eq_one_or_boolNot σ with rfl | rfl <;> rfl
  right_inv z := by
    rcases z with ⟨_ | _ | n, hn⟩
    · rfl
    · rfl
    · exact False.elim (Nat.not_lt_zero n
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hn)))
  map_mul' σ τ := by
    rcases eq_one_or_boolNot σ with rfl | rfl <;>
      rcases eq_one_or_boolNot τ with rfl | rfl <;> rfl

/-- Underlying-function formula for `Equiv.Perm.boolMulEquivZMod2`. -/
theorem boolMulEquivZMod2_def (σ : Equiv.Perm Bool) :
    boolMulEquivZMod2 σ = Multiplicative.ofAdd (if σ false then (1 : ZMod 2) else 0) := by
  rfl

@[simp, grind =]
theorem toAdd_boolMulEquivZMod2 (σ : Equiv.Perm Bool) :
    (boolMulEquivZMod2 σ).toAdd = if σ false then (1 : ZMod 2) else 0 := by
  rfl

@[simp, grind =]
theorem boolMulEquivZMod2_boolNot :
    boolMulEquivZMod2 Equiv.boolNot = Multiplicative.ofAdd (1 : ZMod 2) := by
  rfl

@[simp, grind =]
theorem boolMulEquivZMod2_symm_apply (z : Multiplicative (ZMod 2)) :
    boolMulEquivZMod2.symm z = if z.toAdd = 0 then 1 else Equiv.boolNot := by
  rfl

end Equiv.Perm

namespace InvertibleBinaryOp

section BoolGenerators

/-- First generator `φ₁` of `InvertibleBinaryOp Bool` (`H_2({a, b})`), acting by `(t, x) ↦ !x`
(swapping `false` and `true` in every slice). -/
def boolPhi1 : InvertibleBinaryOp Bool where
  toBinaryOp := ⟨⟨fun p ↦ !p.2, continuous_of_discreteTopology⟩⟩
  invBinaryOp := ⟨⟨fun p ↦ !p.2, continuous_of_discreteTopology⟩⟩
  mul_inv := by ext t x; simp
  inv_mul := by ext t x; simp

/-- Definitional formula for `InvertibleBinaryOp.boolPhi1`. -/
theorem boolPhi1_def :
    boolPhi1.toBinaryOp = ⟨⟨fun p ↦ !p.2, continuous_of_discreteTopology⟩⟩ := by
  rfl

@[simp, grind =]
theorem boolPhi1_apply (t x : Bool) : boolPhi1 (t, x) = !x := by
  rfl

/-- Second generator `φ₂` of `InvertibleBinaryOp Bool` (`H_2({a, b})`), acting as the identity on
the `false`-slice and boolean negation on the `true`-slice (`(t, x) ↦ if t then !x else x`). -/
def boolPhi2 : InvertibleBinaryOp Bool where
  toBinaryOp := ⟨⟨fun p ↦ if p.1 then !p.2 else p.2, continuous_of_discreteTopology⟩⟩
  invBinaryOp := ⟨⟨fun p ↦ if p.1 then !p.2 else p.2, continuous_of_discreteTopology⟩⟩
  mul_inv := by ext t x; cases t <;> simp
  inv_mul := by ext t x; cases t <;> simp

/-- Definitional formula for `InvertibleBinaryOp.boolPhi2`. -/
theorem boolPhi2_def :
    boolPhi2.toBinaryOp =
      ⟨⟨fun p ↦ if p.1 then !p.2 else p.2, continuous_of_discreteTopology⟩⟩ := by
  rfl

@[simp, grind =]
theorem boolPhi2_apply (t x : Bool) : boolPhi2 (t, x) = if t then !x else x := by
  rfl

/-- Value of `boolPhi2` on the `false`-slice (`φ₂(a, x) = x`). -/
theorem boolPhi2_false (x : Bool) : boolPhi2 (false, x) = x := by
  rfl

/-- Value of `boolPhi2` on the `true`-slice (`φ₂(b, x) = !x`). -/
theorem boolPhi2_true (x : Bool) : boolPhi2 (true, x) = !x := by
  rfl

/-- Third non-identity element `φ₃ = φ₁ * φ₂` of `InvertibleBinaryOp Bool` (`H_2({a, b})`), acting
as boolean negation on the `false`-slice and the identity on the `true`-slice. -/
def boolPhi3 : InvertibleBinaryOp Bool where
  toBinaryOp := ⟨⟨fun p ↦ if p.1 then p.2 else !p.2, continuous_of_discreteTopology⟩⟩
  invBinaryOp := ⟨⟨fun p ↦ if p.1 then p.2 else !p.2, continuous_of_discreteTopology⟩⟩
  mul_inv := by ext t x; cases t <;> simp
  inv_mul := by ext t x; cases t <;> simp

/-- Definitional formula for `InvertibleBinaryOp.boolPhi3`. -/
theorem boolPhi3_def :
    boolPhi3.toBinaryOp =
      ⟨⟨fun p ↦ if p.1 then p.2 else !p.2, continuous_of_discreteTopology⟩⟩ := by
  rfl

@[simp, grind =]
theorem boolPhi3_apply (t x : Bool) : boolPhi3 (t, x) = if t then x else !x := by
  rfl

/-- Value of `boolPhi3` on the `false`-slice (`φ₃(a, x) = !x`). -/
theorem boolPhi3_false (x : Bool) : boolPhi3 (false, x) = !x := by
  rfl

/-- Value of `boolPhi3` on the `true`-slice (`φ₃(b, x) = x`). -/
theorem boolPhi3_true (x : Bool) : boolPhi3 (true, x) = x := by
  rfl

/-- `φ₁ * φ₁ = 1` in `InvertibleBinaryOp Bool`. -/
@[simp, grind =]
theorem boolPhi1_mul_self : boolPhi1 * boolPhi1 = 1 := by
  ext t x
  cases x <;> rfl

/-- `φ₂ * φ₂ = 1` in `InvertibleBinaryOp Bool`. -/
@[simp, grind =]
theorem boolPhi2_mul_self : boolPhi2 * boolPhi2 = 1 := by
  ext t x
  cases t <;> cases x <;> rfl

/-- `φ₃ * φ₃ = 1` in `InvertibleBinaryOp Bool`. -/
@[simp, grind =]
theorem boolPhi3_mul_self : boolPhi3 * boolPhi3 = 1 := by
  ext t x
  cases t <;> cases x <;> rfl

/-- `φ₁ * φ₂ = φ₃` in `InvertibleBinaryOp Bool`. -/
@[simp, grind =]
theorem boolPhi1_mul_boolPhi2 : boolPhi1 * boolPhi2 = boolPhi3 := by
  ext t x
  cases t <;> cases x <;> rfl

/-- `φ₂ * φ₁ = φ₃` in `InvertibleBinaryOp Bool`. -/
@[simp, grind =]
theorem boolPhi2_mul_boolPhi1 : boolPhi2 * boolPhi1 = boolPhi3 := by
  ext t x
  cases t <;> cases x <;> rfl

/-- `φ₁ * φ₃ = φ₂` in `InvertibleBinaryOp Bool`. -/
@[simp, grind =]
theorem boolPhi1_mul_boolPhi3 : boolPhi1 * boolPhi3 = boolPhi2 := by
  ext t x
  cases t <;> cases x <;> rfl

/-- `φ₃ * φ₁ = φ₂` in `InvertibleBinaryOp Bool`. -/
@[simp, grind =]
theorem boolPhi3_mul_boolPhi1 : boolPhi3 * boolPhi1 = boolPhi2 := by
  ext t x
  cases t <;> cases x <;> rfl

/-- `φ₂ * φ₃ = φ₁` in `InvertibleBinaryOp Bool`. -/
@[simp, grind =]
theorem boolPhi2_mul_boolPhi3 : boolPhi2 * boolPhi3 = boolPhi1 := by
  ext t x
  cases t <;> cases x <;> rfl

/-- `φ₃ * φ₂ = φ₁` in `InvertibleBinaryOp Bool`. -/
@[simp, grind =]
theorem boolPhi3_mul_boolPhi2 : boolPhi3 * boolPhi2 = boolPhi1 := by
  ext t x
  cases t <;> cases x <;> rfl

/-- `boolPhi1` is distinct from `1`. -/
theorem boolPhi1_ne_one : boolPhi1 ≠ 1 :=
  fun h ↦ Bool.false_ne_true
    (congrArg (fun φ : InvertibleBinaryOp Bool ↦ φ (false, false)) h).symm

/-- `boolPhi2` is distinct from `1`. -/
theorem boolPhi2_ne_one : boolPhi2 ≠ 1 :=
  fun h ↦ Bool.false_ne_true
    (congrArg (fun φ : InvertibleBinaryOp Bool ↦ φ (true, false)) h).symm

/-- `boolPhi3` is distinct from `1`. -/
theorem boolPhi3_ne_one : boolPhi3 ≠ 1 :=
  fun h ↦ Bool.false_ne_true
    (congrArg (fun φ : InvertibleBinaryOp Bool ↦ φ (false, false)) h).symm

/-- `boolPhi1` and `boolPhi2` are distinct. -/
theorem boolPhi1_ne_boolPhi2 : boolPhi1 ≠ boolPhi2 :=
  fun h ↦ Bool.false_ne_true
    (congrArg (fun φ : InvertibleBinaryOp Bool ↦ φ (false, false)) h).symm

/-- `boolPhi1` and `boolPhi3` are distinct. -/
theorem boolPhi1_ne_boolPhi3 : boolPhi1 ≠ boolPhi3 :=
  fun h ↦ Bool.false_ne_true
    (congrArg (fun φ : InvertibleBinaryOp Bool ↦ φ (true, false)) h).symm

/-- `boolPhi2` and `boolPhi3` are distinct. -/
theorem boolPhi2_ne_boolPhi3 : boolPhi2 ≠ boolPhi3 :=
  fun h ↦ Bool.false_ne_true
    (congrArg (fun φ : InvertibleBinaryOp Bool ↦ φ (false, false)) h)

@[simp, grind =]
theorem boolMulEquiv_boolPhi1 :
    boolMulEquiv boolPhi1 = (Equiv.boolNot, Equiv.boolNot) := by
  ext x <;> simp

@[simp, grind =]
theorem boolMulEquiv_boolPhi2 :
    boolMulEquiv boolPhi2 = (1, Equiv.boolNot) := by
  ext x <;> simp

@[simp, grind =]
theorem boolMulEquiv_boolPhi3 :
    boolMulEquiv boolPhi3 = (Equiv.boolNot, 1) := by
  ext x <;> simp

/-- Every element of `InvertibleBinaryOp Bool` is one of `1`, `boolPhi1`, `boolPhi2`, or
`boolPhi3`. -/
theorem eq_one_or_boolPhi (f : InvertibleBinaryOp Bool) :
    f = 1 ∨ f = boolPhi1 ∨ f = boolPhi2 ∨ f = boolPhi3 := by
  rcases Equiv.Perm.eq_one_or_boolNot (boolMulEquiv f).1 with h1 | h1 <;>
    rcases Equiv.Perm.eq_one_or_boolNot (boolMulEquiv f).2 with h2 | h2
  · exact Or.inl (boolMulEquiv.injective
      ((Prod.ext h1 h2).trans (map_one boolMulEquiv).symm))
  · exact Or.inr (Or.inr (Or.inl (boolMulEquiv.injective
      ((Prod.ext h1 h2).trans boolMulEquiv_boolPhi2.symm))))
  · exact Or.inr (Or.inr (Or.inr (boolMulEquiv.injective
      ((Prod.ext h1 h2).trans boolMulEquiv_boolPhi3.symm))))
  · exact Or.inr (Or.inl (boolMulEquiv.injective
      ((Prod.ext h1 h2).trans boolMulEquiv_boolPhi1.symm)))

/-- The two elements `boolPhi1` and `boolPhi2` generate the entire group
`InvertibleBinaryOp Bool`. -/
theorem closure_boolPhi1_boolPhi2 :
    Subgroup.closure ({boolPhi1, boolPhi2} : Set (InvertibleBinaryOp Bool)) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro f
  rcases eq_one_or_boolPhi f with rfl | rfl | rfl | rfl
  · exact one_mem _
  · exact Subgroup.subset_closure (mem_insert boolPhi1 {boolPhi2})
  · exact Subgroup.subset_closure (mem_insert_of_mem boolPhi1 (mem_singleton boolPhi2))
  · rw [← boolPhi1_mul_boolPhi2]
    exact mul_mem (Subgroup.subset_closure (mem_insert boolPhi1 {boolPhi2}))
      (Subgroup.subset_closure (mem_insert_of_mem boolPhi1 (mem_singleton boolPhi2)))

/-- Group isomorphism identifying `InvertibleBinaryOp Bool` with the Klein four-group
`Multiplicative (ZMod 2 × ZMod 2)`. -/
def boolMulEquivKleinFour :
    InvertibleBinaryOp Bool ≃* Multiplicative (ZMod 2 × ZMod 2) where
  toFun f :=
    Multiplicative.ofAdd
      ((Equiv.Perm.boolMulEquivZMod2 (boolMulEquiv f).1).toAdd,
        (Equiv.Perm.boolMulEquivZMod2 (boolMulEquiv f).2).toAdd)
  invFun z :=
    boolMulEquiv.symm
      (Equiv.Perm.boolMulEquivZMod2.symm (Multiplicative.ofAdd z.toAdd.1),
        Equiv.Perm.boolMulEquivZMod2.symm (Multiplicative.ofAdd z.toAdd.2))
  left_inv f := by
    apply boolMulEquiv.injective
    dsimp only
    rw [MulEquiv.apply_symm_apply]
    exact Prod.ext
      (Equiv.Perm.boolMulEquivZMod2.symm_apply_apply (boolMulEquiv f).1)
      (Equiv.Perm.boolMulEquivZMod2.symm_apply_apply (boolMulEquiv f).2)
  right_inv z := by
    apply Multiplicative.toAdd.injective
    dsimp only
    rw [MulEquiv.apply_symm_apply]
    exact Prod.ext
      (congrArg Multiplicative.toAdd
        (Equiv.Perm.boolMulEquivZMod2.apply_symm_apply (Multiplicative.ofAdd z.toAdd.1)))
      (congrArg Multiplicative.toAdd
        (Equiv.Perm.boolMulEquivZMod2.apply_symm_apply (Multiplicative.ofAdd z.toAdd.2)))
  map_mul' f g := by
    ext <;> simp

/-- Underlying-function formula for `InvertibleBinaryOp.boolMulEquivKleinFour`. -/
theorem boolMulEquivKleinFour_def (f : InvertibleBinaryOp Bool) :
    boolMulEquivKleinFour f =
      Multiplicative.ofAdd
        ((Equiv.Perm.boolMulEquivZMod2 (boolMulEquiv f).1).toAdd,
          (Equiv.Perm.boolMulEquivZMod2 (boolMulEquiv f).2).toAdd) := by
  rfl

@[simp, grind =]
theorem boolMulEquivKleinFour_boolPhi1 :
    boolMulEquivKleinFour boolPhi1 = Multiplicative.ofAdd (1, 1) := by
  simp [boolMulEquivKleinFour_def]

@[simp, grind =]
theorem boolMulEquivKleinFour_boolPhi2 :
    boolMulEquivKleinFour boolPhi2 = Multiplicative.ofAdd (0, 1) := by
  simp [boolMulEquivKleinFour_def]

@[simp, grind =]
theorem boolMulEquivKleinFour_boolPhi3 :
    boolMulEquivKleinFour boolPhi3 = Multiplicative.ofAdd (1, 0) := by
  simp [boolMulEquivKleinFour_def]

end BoolGenerators

end InvertibleBinaryOp

end Papers.arxiv_2307_06256
