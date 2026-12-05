module
/- Source paper attribution (adapted work):
   Adapted from: Pavel S. Gevorgyan, "Groups of Invertible Binary Operations of a
   Topological Space", arXiv:2307.16539v1, https://arxiv.org/abs/2307.16539v1
   (Journal of Contemporary Mathematical Analysis 53:1, 16-20, 2018,
   DOI: 10.3103/S106836231801003X). Copyright (c) 2018, 2023 Pavel S. Gevorgyan.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source text; no endorsement by the original
   author is implied. -/

public import Papers.arxiv_2307_16539.Invertibility

import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Classification of Groups of Invertible Continuous Binary Operations

This module formalizes Section 3 of Pavel S. Gevorgyan, *Groups of Invertible Binary Operations of
a Topological Space* (`arXiv:2307.16539v1`), establishing the relationship between the
homeomorphism group `H(X)` (`HomeomorphGroup X`) and the group `H_2(X)` (`InvertibleBinOp X`) of
invertible continuous binary operations in the compact-open topology:

1. **Embedding of `H(X)` into `H_2(X)`**:
   - For any topological space `X` (without separation or local compactness assumptions), sending a
     self-homeomorphism `f : HomeomorphGroup X` to the right-dependent binary operation
     `(t, x) ↦ f x` defines an injective continuous group homomorphism and topological embedding
     `InvertibleBinOp.ofHomeomorphGroupHom : HomeomorphGroup X →* InvertibleBinOp X`.
   - Restricting to its range subgroup yields an explicit topological group isomorphism
     `HomeomorphGroup.continuousMulEquivRange : HomeomorphGroup X ≃ₜ* range ofHomeomorphGroupHom`,
     so `HomeomorphGroup X` is algebraically and topologically isomorphic to a subgroup of
     `InvertibleBinOp X` (`HomeomorphGroup.exists_subgroup_continuousMulEquiv`).

2. **Classification of `H_2(X)` on locally compact, locally connected Hausdorff spaces**:
   - When `X` is Hausdorff, locally compact, and locally connected, uncurrying
     `InvertibleBinOp.ofContinuousSlice` (`p(f)(t, x) = f(t)(x)`) and slice currying
     `InvertibleBinOp.sliceContinuousMap` (`p⁻¹(φ)(t) = φ_t`) are mutually inverse topological
     group isomorphisms (`InvertibleBinOp.ofContinuousSliceContinuousMulEquiv`,
     `InvertibleBinOp.continuousMulEquivContinuousMap`,
     `InvertibleBinOp.continuousMulEquivContinuousMapHomeomorph`).

3. **Topological group structure, sharpness, and non-discrete connected witnesses**:
   - Consequently, `InvertibleBinOp X` is a topological group whenever `X` is Hausdorff, locally
     compact, and locally connected (`InvertibleBinOp.instIsTopologicalGroup`,
     `InvertibleBinOp.isTopologicalGroup_of_locallyCompact_locallyConnected`).
   - Without local connectedness, `InvertibleBinOp X` need not be a topological group even on
     locally compact metric spaces (`InvertibleBinOp.not_isTopologicalGroup_dijkstraSet`,
     `InvertibleBinOp.isEmpty_continuousMulEquiv_dijkstraSet`).
   - On the connected non-discrete manifold `ℝ`, `InvertibleBinOp ℝ` is a topological group in
     which `InvertibleBinOp.realAdd` (`(t, x) ↦ x + t`) witnesses that `HomeomorphGroup ℝ` embeds
     as a proper subgroup (`InvertibleBinOp.range_ofHomeomorphGroupHom_lt_top_real`).

4. **Finite cardinality formula**:
   - For any finite Hausdorff space `X` of cardinality `n`, `InvertibleBinOp X` has cardinality
     `(n!)^n` (`InvertibleBinOp.card_eq_factorial_pow`,
     `InvertibleBinOp.card_eq_factorial_pow_of_card_eq`,
     `InvertibleBinOp.natCard_eq_factorial_pow`), deduced from the classification isomorphism
     `InvertibleBinOp X ≃ₜ* C(X, HomeomorphGroup X)` and `|HomeomorphGroup X| = n!`.

## Main declarations

- `InvertibleBinOp.ofHomeomorphGroupHom`, `InvertibleBinOp.ofHomeomorphGroupHom_injective`,
  `InvertibleBinOp.continuous_ofHomeomorphGroupHom`,
  `InvertibleBinOp.isEmbedding_ofHomeomorphGroupHom`
- `HomeomorphGroup.continuousMulEquivRange`,
  `HomeomorphGroup.exists_subgroup_continuousMulEquiv`
- `InvertibleBinOp.preimage_sliceContinuousMap_setOf_mapsTo`,
  `InvertibleBinOp.continuous_sliceContinuousMap`,
  `InvertibleBinOp.isEmbedding_sliceContinuousMap`,
  `InvertibleBinOp.continuous_ofContinuousSlice`,
  `InvertibleBinOp.preimage_ofContinuousSlice_setOf_mapsTo_prod`,
  `InvertibleBinOp.ofContinuousSliceContinuousMulEquiv`,
  `InvertibleBinOp.continuousMulEquivContinuousMap`,
  `InvertibleBinOp.nonempty_continuousMulEquiv_continuousMap`,
  `InvertibleBinOp.continuousMulEquivContinuousMapHomeomorph`
- `InvertibleBinOp.instIsTopologicalGroup`,
  `InvertibleBinOp.isTopologicalGroup_of_locallyCompact_locallyConnected`,
  `InvertibleBinOp.not_isTopologicalGroup_dijkstraSet`,
  `InvertibleBinOp.isEmpty_continuousMulEquiv_dijkstraSet`,
  `InvertibleBinOp.realAdd`, `InvertibleBinOp.range_ofHomeomorphGroupHom_lt_top_real`,
  `InvertibleBinOp.isTopologicalGroup_real`
- `InvertibleBinOp.continuousMulEquivPiOfDiscrete`,
  `InvertibleBinOp.card_eq_factorial_pow_of_discrete`,
  `InvertibleBinOp.card_eq_factorial_pow`,
  `InvertibleBinOp.card_eq_factorial_pow_of_card_eq`,
  `InvertibleBinOp.natCard_eq_factorial_pow`

## Source correspondence

- `main.tex` (Section 3, lines 229–305):
  - `\label{prop-1}` (Section 3, lines 233–239):
    `InvertibleBinOp.ofHomeomorphGroupHom`, `InvertibleBinOp.ofHomeomorphGroupHom_injective`,
    `InvertibleBinOp.continuous_ofHomeomorphGroupHom`,
    `InvertibleBinOp.isEmbedding_ofHomeomorphGroupHom`,
    `HomeomorphGroup.continuousMulEquivRange`,
    `HomeomorphGroup.exists_subgroup_continuousMulEquiv`.
  - `\label{th1}` (Section 3, lines 243–286):
    `InvertibleBinOp.preimage_sliceContinuousMap_setOf_mapsTo`,
    `InvertibleBinOp.continuous_sliceContinuousMap`,
    `InvertibleBinOp.isEmbedding_sliceContinuousMap`,
    `InvertibleBinOp.continuous_ofContinuousSlice`,
    `InvertibleBinOp.preimage_ofContinuousSlice_setOf_mapsTo_prod`,
    `InvertibleBinOp.ofContinuousSliceContinuousMulEquiv`,
    `InvertibleBinOp.continuousMulEquivContinuousMap`,
    `InvertibleBinOp.nonempty_continuousMulEquiv_continuousMap`,
    `InvertibleBinOp.continuousMulEquivContinuousMapHomeomorph`.
  - Remark on `H_2(X)` not generally being a topological group and unlabelled Corollary on locally
    compact, locally connected spaces (Section 3, lines 288–296):
    `InvertibleBinOp.instIsTopologicalGroup`,
    `InvertibleBinOp.isTopologicalGroup_of_locallyCompact_locallyConnected`,
    `InvertibleBinOp.not_isTopologicalGroup_dijkstraSet`,
    `InvertibleBinOp.isEmpty_continuousMulEquiv_dijkstraSet`,
    `InvertibleBinOp.realAdd`, `InvertibleBinOp.range_ofHomeomorphGroupHom_lt_top_real`,
    `InvertibleBinOp.isTopologicalGroup_real`.
  - `\label{cor2}` (Section 3, lines 298–304):
    `InvertibleBinOp.continuousMulEquivPiOfDiscrete`,
    `InvertibleBinOp.card_eq_factorial_pow_of_discrete`,
    `InvertibleBinOp.card_eq_factorial_pow`,
    `InvertibleBinOp.card_eq_factorial_pow_of_card_eq`,
    `InvertibleBinOp.natCard_eq_factorial_pow`.
-/

public section

open Filter Function Set TopologicalSpace Topology

namespace Papers.arxiv_2307_16539

open scoped Papers.arxiv_2307_16539.ContinuousMap

/-! ### 1. Embedding of `HomeomorphGroup X` into `InvertibleBinOp X` -/

namespace InvertibleBinOp

section HomeomorphEmbedding
variable {X : Type*} [TopologicalSpace X]

/-- Canonical monoid homomorphism `HomeomorphGroup X →* InvertibleBinOp X` associating to each
self-homeomorphism `f` the invertible continuous binary operation `(t, x) ↦ f x` with inverse
`(t, x) ↦ f⁻¹ x`. -/
def ofHomeomorphGroupHom : HomeomorphGroup X →* InvertibleBinOp X where
  toFun f :=
    { toContinuousBinOp := ⟨f.toContinuousMap.comp ContinuousMap.snd⟩
      invContinuousBinOp := ⟨(f⁻¹).toContinuousMap.comp ContinuousMap.snd⟩
      mul_inv := by ext ⟨t, x⟩; simp
      inv_mul := by ext ⟨t, x⟩; simp }
  map_one' := by ext ⟨t, x⟩; simp
  map_mul' f g := by ext ⟨t, x⟩; simp

/-- Underlying continuous map of `InvertibleBinOp.ofHomeomorphGroupHom f`. -/
theorem ofHomeomorphGroupHom_def (f : HomeomorphGroup X) :
    (ofHomeomorphGroupHom f).toContinuousMap = f.toContinuousMap.comp ContinuousMap.snd := by
  ext ⟨t, x⟩
  simp [ofHomeomorphGroupHom]

@[simp, grind =] theorem ofHomeomorphGroupHom_apply (f : HomeomorphGroup X) (p : X × X) :
    ofHomeomorphGroupHom f p = f p.2 := by
  simp [ofHomeomorphGroupHom]

@[simp, grind =] theorem ofHomeomorphGroupHom_inv_apply (f : HomeomorphGroup X) (t x : X) :
    (ofHomeomorphGroupHom f)⁻¹ (t, x) = f⁻¹ x := by
  rw [← map_inv, ofHomeomorphGroupHom_apply]

@[simp] theorem sliceHomeomorph_ofHomeomorphGroupHom (f : HomeomorphGroup X) (t : X) :
    (ofHomeomorphGroupHom f).sliceHomeomorph t = f := by
  ext x
  simp

@[simp] theorem sliceContinuousMap_ofHomeomorphGroupHom (f : HomeomorphGroup X) :
    (ofHomeomorphGroupHom f).sliceContinuousMap = ContinuousMap.const X f := by
  ext t x
  simp

/-- Under `sliceContinuousMap`, the preimage of the compact-open subbasic set
`{F : C(X, HomeomorphGroup X) | MapsTo F K {h : HomeomorphGroup X | MapsTo h K' U}}` is the
product compact-open subbasic set `{φ : InvertibleBinOp X | MapsTo φ (K ×ˢ K') U}`. -/
theorem preimage_sliceContinuousMap_setOf_mapsTo (K K' U : Set X) :
    sliceContinuousMap ⁻¹'
      {F : C(X, HomeomorphGroup X) | MapsTo F K {h : HomeomorphGroup X | MapsTo h K' U}} =
      {φ : InvertibleBinOp X | MapsTo φ (K ×ˢ K') U} := by
  ext φ
  simp only [mem_preimage, mem_ofPred_eq, MapsTo, mem_prod, Prod.forall, and_imp,
    sliceContinuousMap_apply, sliceHomeomorph_apply]
  exact ⟨fun h a b ha hb ↦ h ha hb, fun h a ha b hb ↦ h a b ha hb⟩

/-- `InvertibleBinOp.ofHomeomorphGroupHom` is injective for every topological space `X`. -/
theorem ofHomeomorphGroupHom_injective :
    Function.Injective (ofHomeomorphGroupHom (X := X)) := by
  intro f g h
  ext x
  simpa using congrArg (fun φ : InvertibleBinOp X ↦ φ (x, x)) h

@[simp] theorem ofHomeomorphGroupHom_inj {f g : HomeomorphGroup X} :
    ofHomeomorphGroupHom f = ofHomeomorphGroupHom g ↔ f = g :=
  ofHomeomorphGroupHom_injective.eq_iff

/-- `InvertibleBinOp.ofHomeomorphGroupHom` is continuous for the compact-open topologies on
`HomeomorphGroup X` and `InvertibleBinOp X`. -/
@[fun_prop] theorem continuous_ofHomeomorphGroupHom :
    Continuous (ofHomeomorphGroupHom (X := X)) := by
  rw [isInducing_toContinuousMap.continuous_iff]
  have heq : toContinuousMap ∘ (ofHomeomorphGroupHom (X := X)) =
      (fun g : C(X, X) ↦ g.comp ContinuousMap.snd) ∘ HomeomorphGroup.toContinuousMap := by
    funext f
    exact ofHomeomorphGroupHom_def f
  rw [heq]
  exact (ContinuousMap.continuous_precomp ContinuousMap.snd).comp
    HomeomorphGroup.continuous_toContinuousMap

/-- Evaluating the slice homeomorphism `φ ↦ φ.sliceHomeomorph t` at any fixed index `t : X` is
continuous from `InvertibleBinOp X` to `HomeomorphGroup X`. -/
@[fun_prop] theorem continuous_sliceHomeomorph_const (t : X) :
    Continuous (fun φ : InvertibleBinOp X ↦ φ.sliceHomeomorph t) := by
  rw [HomeomorphGroup.isInducing_toContinuousMap.continuous_iff]
  let ι : C(X, X × X) := (ContinuousMap.const X t).prodMk (ContinuousMap.id X)
  have heq : HomeomorphGroup.toContinuousMap ∘ (fun φ : InvertibleBinOp X ↦ φ.sliceHomeomorph t) =
      (fun ψ : C(X × X, X) ↦ ψ.comp ι) ∘ toContinuousMap := by
    funext φ; ext x; simp [ι]
  rw [heq]
  exact (ContinuousMap.continuous_precomp ι).comp continuous_toContinuousMap

/-- `InvertibleBinOp.ofHomeomorphGroupHom` is a topological embedding of `HomeomorphGroup X` into
`InvertibleBinOp X` for every topological space `X`. -/
theorem isEmbedding_ofHomeomorphGroupHom :
    Topology.IsEmbedding (ofHomeomorphGroupHom (X := X)) := by
  let δ : C(X, X × X) := (ContinuousMap.id X).prodMk (ContinuousMap.id X)
  let diagPull : InvertibleBinOp X → C(X, X) := fun ψ ↦ ψ.toContinuousMap.comp δ
  have hdiag : Continuous diagPull :=
    (ContinuousMap.continuous_precomp δ).comp continuous_toContinuousMap
  have hcomp : diagPull ∘ (ofHomeomorphGroupHom (X := X)) = HomeomorphGroup.toContinuousMap := by
    funext f; ext x; simp [diagPull, δ]
  refine .of_comp continuous_ofHomeomorphGroupHom hdiag ?_
  rw [hcomp]
  exact HomeomorphGroup.isEmbedding_toContinuousMap

/-- `InvertibleBinOp.ofHomeomorphGroupHom` is topology-inducing. -/
theorem isInducing_ofHomeomorphGroupHom :
    Topology.IsInducing (ofHomeomorphGroupHom (X := X)) :=
  isEmbedding_ofHomeomorphGroupHom.isInducing

/-- An invertible continuous binary operation `φ : InvertibleBinOp X` belongs to the range of
`ofHomeomorphGroupHom` if and only if it is independent of its first argument via some
`f : HomeomorphGroup X`. -/
theorem mem_range_ofHomeomorphGroupHom_iff {φ : InvertibleBinOp X} :
    φ ∈ (ofHomeomorphGroupHom (X := X)).range ↔
      ∃ f : HomeomorphGroup X, ∀ t x : X, φ (t, x) = f x := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun t x ↦ by simp [← hf]⟩, fun ⟨f, hf⟩ ↦ ⟨f, ?_⟩⟩
  ext ⟨t, x⟩
  simpa using (hf t x).symm

end HomeomorphEmbedding

end InvertibleBinOp

namespace HomeomorphGroup

section SubgroupIsomorphism
variable {X : Type*} [TopologicalSpace X]

/-- Bundled algebraic and topological group isomorphism between `HomeomorphGroup X` and the
subgroup `(InvertibleBinOp.ofHomeomorphGroupHom (X := X)).range` of `InvertibleBinOp X`. -/
def continuousMulEquivRange :
    HomeomorphGroup X ≃ₜ* (InvertibleBinOp.ofHomeomorphGroupHom (X := X)).range where
  toFun f := ⟨InvertibleBinOp.ofHomeomorphGroupHom f, f, rfl⟩
  invFun φ :=
    { toHomeomorph :=
        { toFun := fun x ↦ (φ : InvertibleBinOp X) (x, x)
          invFun := fun x ↦ (φ : InvertibleBinOp X)⁻¹ (x, x)
          left_inv := fun x ↦ by
            obtain ⟨f, hf⟩ := φ.2
            simp [← hf]
          right_inv := fun x ↦ by
            obtain ⟨f, hf⟩ := φ.2
            simp [← hf]
          continuous_toFun :=
            (map_continuous (φ : InvertibleBinOp X)).comp (continuous_id.prodMk continuous_id)
          continuous_invFun :=
            (map_continuous (φ : InvertibleBinOp X)⁻¹).comp (continuous_id.prodMk continuous_id) } }
  left_inv f := by ext x; simp
  right_inv φ := by
    apply Subtype.ext
    obtain ⟨f, hf⟩ := φ.2
    ext ⟨t, x⟩
    simp [← hf]
  map_mul' f g := Subtype.ext (map_mul InvertibleBinOp.ofHomeomorphGroupHom f g)
  continuous_toFun :=
    InvertibleBinOp.continuous_ofHomeomorphGroupHom.subtype_mk fun f ↦ ⟨f, rfl⟩
  continuous_invFun := by
    rw [isInducing_toContinuousMap.continuous_iff]
    let δ : C(X, X × X) := (ContinuousMap.id X).prodMk (ContinuousMap.id X)
    let invMap : (InvertibleBinOp.ofHomeomorphGroupHom (X := X)).range → C(X, X) :=
      fun φ ↦ (φ : InvertibleBinOp X).toContinuousMap.comp δ
    have hcont : Continuous invMap :=
      (ContinuousMap.continuous_precomp δ).comp
        (InvertibleBinOp.continuous_toContinuousMap.comp continuous_subtype_val)
    refine hcont.congr fun φ ↦ ?_
    ext x
    simp [invMap, δ]

/-- Definitional characterization of `HomeomorphGroup.continuousMulEquivRange`. -/
theorem continuousMulEquivRange_def (f : HomeomorphGroup X) :
    (continuousMulEquivRange f : InvertibleBinOp X) = InvertibleBinOp.ofHomeomorphGroupHom f := by
  rfl

@[simp, grind =] theorem coe_continuousMulEquivRange_apply (f : HomeomorphGroup X) :
    (continuousMulEquivRange f : InvertibleBinOp X) = InvertibleBinOp.ofHomeomorphGroupHom f := by
  rfl

@[simp, grind =] theorem continuousMulEquivRange_symm_apply
    (φ : (InvertibleBinOp.ofHomeomorphGroupHom (X := X)).range) (x : X) :
    continuousMulEquivRange.symm φ x = (φ : InvertibleBinOp X) (x, x) := by
  rfl

@[simp] theorem ofHomeomorphGroupHom_continuousMulEquivRange_symm
    (φ : (InvertibleBinOp.ofHomeomorphGroupHom (X := X)).range) :
    InvertibleBinOp.ofHomeomorphGroupHom (continuousMulEquivRange.symm φ) =
      (φ : InvertibleBinOp X) :=
  congrArg Subtype.val (continuousMulEquivRange.apply_symm_apply φ)

variable (X) in
/-- For every topological space `X`, the group `HomeomorphGroup X` of self-homeomorphisms of `X` is
isomorphic (both algebraically and topologically) to a subgroup of `InvertibleBinOp X`. -/
theorem exists_subgroup_continuousMulEquiv :
    ∃ H : Subgroup (InvertibleBinOp X), Nonempty (HomeomorphGroup X ≃ₜ* H) :=
  ⟨(InvertibleBinOp.ofHomeomorphGroupHom (X := X)).range, ⟨continuousMulEquivRange⟩⟩

end SubgroupIsomorphism

end HomeomorphGroup

/-! ### 2. Classification of `InvertibleBinOp X` on Locally Compact Locally Connected Spaces -/

private def compLeftContinuousMulEquiv {X G H : Type*} [TopologicalSpace X]
    [TopologicalSpace G] [Mul G] [ContinuousMul G]
    [TopologicalSpace H] [Mul H] [ContinuousMul H] (e : G ≃ₜ* H) :
    C(X, G) ≃ₜ* C(X, H) where
  toFun F := (e.toHomeomorph : C(G, H)).comp F
  invFun F := (e.symm.toHomeomorph : C(H, G)).comp F
  left_inv F := by ext x; exact e.symm_apply_apply (F x)
  right_inv F := by ext x; exact e.apply_symm_apply (F x)
  map_mul' F₁ F₂ := by ext x; exact map_mul e (F₁ x) (F₂ x)
  continuous_toFun := ContinuousMap.continuous_postcomp (e.toHomeomorph : C(G, H))
  continuous_invFun := ContinuousMap.continuous_postcomp (e.symm.toHomeomorph : C(H, G))

@[simp] private theorem compLeftContinuousMulEquiv_apply {X G H : Type*} [TopologicalSpace X]
    [TopologicalSpace G] [Mul G] [ContinuousMul G]
    [TopologicalSpace H] [Mul H] [ContinuousMul H]
    (e : G ≃ₜ* H) (F : C(X, G)) (x : X) :
    compLeftContinuousMulEquiv e F x = e (F x) := by rfl

@[simp] private theorem compLeftContinuousMulEquiv_symm_apply {X G H : Type*} [TopologicalSpace X]
    [TopologicalSpace G] [Mul G] [ContinuousMul G]
    [TopologicalSpace H] [Mul H] [ContinuousMul H]
    (e : G ≃ₜ* H) (F : C(X, H)) (x : X) :
    (compLeftContinuousMulEquiv e).symm F x = e.symm (F x) := by rfl

namespace InvertibleBinOp

section LocallyCompactSliceEmbedding
variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]

/-- On any locally compact space `X`, the slice map
`sliceContinuousMap : InvertibleBinOp X → C(X, HomeomorphGroup X)` is continuous for the
compact-open topologies. -/
@[fun_prop] theorem continuous_sliceContinuousMap :
    Continuous (sliceContinuousMap (X := X)) := by
  let ι : C(HomeomorphGroup X, C(X, X)) :=
    ⟨HomeomorphGroup.toContinuousMap, HomeomorphGroup.continuous_toContinuousMap⟩
  rw [(ContinuousMap.isInducing_postcomp ι
    HomeomorphGroup.isInducing_toContinuousMap).continuous_iff]
  have heq : ι.comp ∘ (sliceContinuousMap (X := X)) =
      ContinuousMap.curry ∘ toContinuousMap := by
    funext f; ext t x; simp [ι]
  rw [heq]
  exact ContinuousMap.continuous_curry.comp continuous_toContinuousMap

/-- On any locally compact space `X`, `sliceContinuousMap` embeds `InvertibleBinOp X`
topologically into `C(X, HomeomorphGroup X)`. -/
theorem isEmbedding_sliceContinuousMap :
    Topology.IsEmbedding (sliceContinuousMap (X := X)) := by
  let ι : C(HomeomorphGroup X, C(X, X)) :=
    ⟨HomeomorphGroup.toContinuousMap, HomeomorphGroup.continuous_toContinuousMap⟩
  have hcomp : ι.comp ∘ (sliceContinuousMap (X := X)) =
      (Homeomorph.curry (X := X) (Y := X) (Z := X)) ∘ toContinuousMap := by
    funext f; ext t x; simp [ι, Homeomorph.curry]
  refine .of_comp continuous_sliceContinuousMap (ContinuousMap.continuous_postcomp ι) ?_
  rw [hcomp]
  exact (Homeomorph.curry (X := X) (Y := X) (Z := X)).isEmbedding.comp isEmbedding_toContinuousMap

end LocallyCompactSliceEmbedding

section Classification
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [LocallyConnectedSpace X]

/-- On a locally compact, locally connected Hausdorff space `X`, uncurrying
`ofContinuousSlice : C(X, HomeomorphGroup X) → InvertibleBinOp X` (`p(f)(t, x) = f(t)(x)`) is
continuous for the compact-open topologies. -/
@[fun_prop] theorem continuous_ofContinuousSlice :
    Continuous (ofContinuousSlice (X := X)) := by
  let ι : C(HomeomorphGroup X, C(X, X)) :=
    ⟨HomeomorphGroup.toContinuousMap, HomeomorphGroup.continuous_toContinuousMap⟩
  rw [isInducing_toContinuousMap.continuous_iff]
  have heq : toContinuousMap ∘ (ofContinuousSlice (X := X)) =
      ContinuousMap.uncurry ∘ ι.comp := by
    funext F; ext ⟨t, x⟩; simp [ι]
  rw [heq]
  exact ContinuousMap.continuous_uncurry.comp (ContinuousMap.continuous_postcomp ι)

/-- Under `ofContinuousSlice`, the preimage of a product compact-open subbasic set
`{φ : InvertibleBinOp X | MapsTo φ (K ×ˢ K') U}` is the compact-open subbasic set
`{F : C(X, HomeomorphGroup X) | MapsTo F K {h : HomeomorphGroup X | MapsTo h K' U}}`. -/
theorem preimage_ofContinuousSlice_setOf_mapsTo_prod (K K' U : Set X) :
    ofContinuousSlice ⁻¹' {φ : InvertibleBinOp X | MapsTo φ (K ×ˢ K') U} =
      {F : C(X, HomeomorphGroup X) | MapsTo F K {h : HomeomorphGroup X | MapsTo h K' U}} := by
  ext F
  simp only [mem_preimage, mem_ofPred_eq, MapsTo, mem_prod, Prod.forall, and_imp,
    ofContinuousSlice_apply]
  exact ⟨fun h a ha b hb ↦ h a b ha hb, fun h a b ha hb ↦ h ha hb⟩

/-- On a locally compact, locally connected Hausdorff space `X`, uncurrying `p(f)(t, x) = f(t)(x)`
defines an algebraic and topological group isomorphism
`C(X, HomeomorphGroup X) ≃ₜ* InvertibleBinOp X` with inverse `sliceContinuousMap`. -/
def ofContinuousSliceContinuousMulEquiv :
    C(X, HomeomorphGroup X) ≃ₜ* InvertibleBinOp X where
  toFun := ofContinuousSlice
  invFun := sliceContinuousMap
  left_inv := sliceContinuousMap_ofContinuousSlice
  right_inv := ofContinuousSlice_sliceContinuousMap
  map_mul' := ofContinuousSlice_mul
  continuous_toFun := continuous_ofContinuousSlice
  continuous_invFun := continuous_sliceContinuousMap

/-- Definitional unfolding of `InvertibleBinOp.ofContinuousSliceContinuousMulEquiv`. -/
theorem ofContinuousSliceContinuousMulEquiv_def (F : C(X, HomeomorphGroup X)) :
    ofContinuousSliceContinuousMulEquiv F = ofContinuousSlice F := by rfl

@[simp, grind =] theorem ofContinuousSliceContinuousMulEquiv_apply
    (F : C(X, HomeomorphGroup X)) :
    ofContinuousSliceContinuousMulEquiv F = ofContinuousSlice F := by rfl

@[simp, grind =] theorem ofContinuousSliceContinuousMulEquiv_symm_apply (f : InvertibleBinOp X) :
    ofContinuousSliceContinuousMulEquiv.symm f = f.sliceContinuousMap := by rfl

/-- **Classification of `H_2(X)`**: on a locally compact, locally connected Hausdorff space `X`,
the group `InvertibleBinOp X` (`H_2(X)`) is algebraically and topologically isomorphic to
`C(X, HomeomorphGroup X)` (`C(X, H(X))`) via `f ↦ (t ↦ f_t)`. -/
def continuousMulEquivContinuousMap :
    InvertibleBinOp X ≃ₜ* C(X, HomeomorphGroup X) :=
  ofContinuousSliceContinuousMulEquiv.symm

/-- Definitional unfolding of `InvertibleBinOp.continuousMulEquivContinuousMap`. -/
theorem continuousMulEquivContinuousMap_def (f : InvertibleBinOp X) :
    continuousMulEquivContinuousMap f = f.sliceContinuousMap := by rfl

@[simp, grind =] theorem continuousMulEquivContinuousMap_apply (f : InvertibleBinOp X) :
    continuousMulEquivContinuousMap f = f.sliceContinuousMap := by rfl

@[simp, grind =] theorem continuousMulEquivContinuousMap_symm_apply
    (F : C(X, HomeomorphGroup X)) :
    continuousMulEquivContinuousMap.symm F = ofContinuousSlice F := by rfl

variable (X) in
/-- For every locally compact, locally connected Hausdorff space `X`, `InvertibleBinOp X` and
`C(X, HomeomorphGroup X)` are isomorphic as topological groups. -/
theorem nonempty_continuousMulEquiv_continuousMap :
    Nonempty (InvertibleBinOp X ≃ₜ* C(X, HomeomorphGroup X)) :=
  ⟨continuousMulEquivContinuousMap⟩

/-- Companion classification isomorphism `InvertibleBinOp X ≃ₜ* C(X, X ≃ₜ X)` identifying
`HomeomorphGroup X` with `X ≃ₜ X` (in Arens's bilateral compact-open topology) when `X` is
Hausdorff, locally compact, and locally connected. -/
def continuousMulEquivContinuousMapHomeomorph :
    InvertibleBinOp X ≃ₜ* C(X, X ≃ₜ X) :=
  continuousMulEquivContinuousMap.trans
    (compLeftContinuousMulEquiv HomeomorphGroup.continuousMulEquivHomeomorph)

/-- Evaluation of `InvertibleBinOp.continuousMulEquivContinuousMapHomeomorph`. -/
theorem continuousMulEquivContinuousMapHomeomorph_def (f : InvertibleBinOp X) (t : X) :
    continuousMulEquivContinuousMapHomeomorph f t = (f.sliceHomeomorph t).toHomeomorph := by
  simp [continuousMulEquivContinuousMapHomeomorph]

@[simp, grind =] theorem continuousMulEquivContinuousMapHomeomorph_apply
    (f : InvertibleBinOp X) (t : X) :
    continuousMulEquivContinuousMapHomeomorph f t = (f.sliceHomeomorph t).toHomeomorph :=
  continuousMulEquivContinuousMapHomeomorph_def f t

@[simp, grind =] theorem continuousMulEquivContinuousMapHomeomorph_symm_apply
    (F : C(X, X ≃ₜ X)) (p : X × X) :
    continuousMulEquivContinuousMapHomeomorph.symm F p = F p.1 p.2 := by
  simp [continuousMulEquivContinuousMapHomeomorph]

/-! ### 3. Topological Group Structure, Sharpness, and Non-Discrete Connected Witness -/

/-- If `X` is Hausdorff, locally compact, and locally connected, then `InvertibleBinOp X` (`H_2(X)`)
equipped with the compact-open topology is a topological group, deduced from the topological group
structure on `HomeomorphGroup X`, the pointwise topological group structure on
`C(X, HomeomorphGroup X)`, and `InvertibleBinOp.continuousMulEquivContinuousMap`. -/
instance instIsTopologicalGroup : IsTopologicalGroup (InvertibleBinOp X) :=
  continuousMulEquivContinuousMap.toHomeomorph.isInducing.isTopologicalGroup
    continuousMulEquivContinuousMap.toMulEquiv

variable (X) in
/-- Named statement that `InvertibleBinOp X` is a topological group whenever `X` is Hausdorff,
locally compact, and locally connected. -/
theorem isTopologicalGroup_of_locallyCompact_locallyConnected :
    IsTopologicalGroup (InvertibleBinOp X) :=
  instIsTopologicalGroup

end Classification

section SharpnessAndRealWitness

/-- `InvertibleBinOp X` is not a topological group in general, even on locally compact Hausdorff
metric spaces when local connectedness is dropped: on Dijkstra's subspace
`Homeomorph.dijkstraSet ⊆ ℝ`, `InvertibleBinOp Homeomorph.dijkstraSet` fails to be a topological
group. -/
theorem not_isTopologicalGroup_dijkstraSet :
    ¬ IsTopologicalGroup (InvertibleBinOp Homeomorph.dijkstraSet) := by
  intro hgrp
  exact HomeomorphGroup.not_isTopologicalGroup_dijkstraSet
    (isInducing_ofHomeomorphGroupHom.isTopologicalGroup ofHomeomorphGroupHom)

/-- On `Homeomorph.dijkstraSet` (locally compact metric, not locally connected), there is no
topological group isomorphism between `InvertibleBinOp Homeomorph.dijkstraSet` and
`C(Homeomorph.dijkstraSet, Homeomorph.dijkstraSet ≃ₜ Homeomorph.dijkstraSet)` (where self-
homeomorphisms carry Arens's bilateral compact-open topology). -/
theorem isEmpty_continuousMulEquiv_dijkstraSet :
    IsEmpty (InvertibleBinOp Homeomorph.dijkstraSet ≃ₜ*
      C(Homeomorph.dijkstraSet, Homeomorph.dijkstraSet ≃ₜ Homeomorph.dijkstraSet)) where
  false e :=
    not_isTopologicalGroup_dijkstraSet
      (e.toHomeomorph.isInducing.isTopologicalGroup e.toMulEquiv)

/-- Concrete invertible continuous binary operation `(t, x) ↦ x + t` on the connected non-discrete
manifold `ℝ`, with inverse `(t, x) ↦ x - t`. -/
def realAdd : InvertibleBinOp ℝ where
  toContinuousBinOp := ⟨(ContinuousMap.snd : C(ℝ × ℝ, ℝ)) + (ContinuousMap.fst : C(ℝ × ℝ, ℝ))⟩
  invContinuousBinOp := ⟨(ContinuousMap.snd : C(ℝ × ℝ, ℝ)) - (ContinuousMap.fst : C(ℝ × ℝ, ℝ))⟩
  mul_inv := by ext ⟨t, x⟩; simp
  inv_mul := by ext ⟨t, x⟩; simp

/-- Underlying continuous map evaluation of `InvertibleBinOp.realAdd`. -/
theorem realAdd_def (p : ℝ × ℝ) : realAdd.toContinuousMap p = p.2 + p.1 := by
  simp [realAdd]

@[simp, grind =] theorem realAdd_apply (p : ℝ × ℝ) : realAdd p = p.2 + p.1 := by
  simp [realAdd]

@[simp, grind =] theorem realAdd_inv_apply (t x : ℝ) : realAdd⁻¹ (t, x) = x - t := by
  simp [realAdd]

/-- `InvertibleBinOp.realAdd` is nontrivial (`realAdd ≠ 1`). -/
theorem realAdd_ne_one : realAdd ≠ 1 := by
  intro h
  have hval := congrArg (fun f : InvertibleBinOp ℝ ↦ f (1, 0)) h
  norm_num at hval

/-- `InvertibleBinOp.realAdd` does not lie in the image of `ofHomeomorphGroupHom`, because its
slices `x ↦ x + t` vary nontrivially with `t : ℝ`. -/
theorem realAdd_notMem_range_ofHomeomorphGroupHom :
    realAdd ∉ (ofHomeomorphGroupHom (X := ℝ)).range := by
  rw [mem_range_ofHomeomorphGroupHom_iff]
  rintro ⟨f, hf⟩
  have h0 : (0 : ℝ) + 0 = f 0 := hf 0 0
  have h1 : (0 : ℝ) + 1 = f 0 := hf 1 0
  linarith

/-- On `ℝ`, the embedded homeomorphism subgroup `(ofHomeomorphGroupHom (X := ℝ)).range` is a strict
subgroup of `InvertibleBinOp ℝ`. -/
theorem range_ofHomeomorphGroupHom_lt_top_real :
    (ofHomeomorphGroupHom (X := ℝ)).range < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦
    realAdd_notMem_range_ofHomeomorphGroupHom (htop ▸ Subgroup.mem_top realAdd)

/-- On the connected locally compact Hausdorff space `ℝ`, `InvertibleBinOp ℝ` is a topological
group. -/
theorem isTopologicalGroup_real : IsTopologicalGroup (InvertibleBinOp ℝ) := inferInstance

end SharpnessAndRealWitness

/-! ### 4. Cardinality of `InvertibleBinOp X` on Finite Spaces -/

section FiniteCardinality

/-- On any discrete topological space `X`, the classification isomorphism
`InvertibleBinOp X ≃ₜ* C(X, HomeomorphGroup X)` composes with `ContinuousMap.homeoFnOfDiscrete` to
yield a topological group isomorphism `InvertibleBinOp X ≃ₜ* (X → HomeomorphGroup X)`. -/
def continuousMulEquivPiOfDiscrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X] :
    InvertibleBinOp X ≃ₜ* (X → HomeomorphGroup X) :=
  continuousMulEquivContinuousMap.trans
    (ContinuousMulEquiv.mk' ContinuousMap.homeoFnOfDiscrete fun _ _ ↦ rfl)

@[simp, grind =] theorem continuousMulEquivPiOfDiscrete_apply {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] (f : InvertibleBinOp X) (t : X) :
    continuousMulEquivPiOfDiscrete f t = f.sliceHomeomorph t := by
  change (continuousMulEquivContinuousMap f) t = f.sliceHomeomorph t
  simp

@[simp, grind =] theorem continuousMulEquivPiOfDiscrete_symm_apply {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] (F : X → HomeomorphGroup X) (p : X × X) :
    continuousMulEquivPiOfDiscrete.symm F p = F p.1 p.2 := by
  change continuousMulEquivContinuousMap.symm ⟨F, continuous_of_discreteTopology⟩ p = F p.1 p.2
  simp

/-- On any finite discrete space `X`, `|InvertibleBinOp X| = (|X|!) ^ |X|`, deduced from the
classification isomorphism `InvertibleBinOp X ≃ₜ* C(X, HomeomorphGroup X)` and
`HomeomorphGroup.card_eq_factorial_of_discrete`. -/
theorem card_eq_factorial_pow_of_discrete (X : Type*) [TopologicalSpace X] [DiscreteTopology X]
    [Fintype X] :
    Fintype.card (InvertibleBinOp X) = (Fintype.card X).factorial ^ Fintype.card X := by
  classical
  let e : InvertibleBinOp X ≃ (X → HomeomorphGroup X) :=
    (continuousMulEquivContinuousMap (X := X)).toEquiv.trans
      (ContinuousMap.homeoFnOfDiscrete (X := X) (Y := HomeomorphGroup X)).toEquiv
  rw [Fintype.card_congr e, Fintype.card_fun, HomeomorphGroup.card_eq_factorial_of_discrete]

/-- **Finite cardinality formula**: for any finite Hausdorff space `X`, the group
`InvertibleBinOp X` (`H_2(X)`) has order `(|X|!) ^ |X|`. -/
theorem card_eq_factorial_pow (X : Type*) [TopologicalSpace X] [T2Space X] [Fintype X] :
    Fintype.card (InvertibleBinOp X) = (Fintype.card X).factorial ^ Fintype.card X :=
  card_eq_factorial_pow_of_discrete X

/-- Explicit `n`-element form of the finite cardinality formula: if `X` is a finite Hausdorff space
with `Fintype.card X = n`, then `Fintype.card (InvertibleBinOp X) = (n!) ^ n`. -/
theorem card_eq_factorial_pow_of_card_eq {X : Type*} [TopologicalSpace X] [T2Space X] [Fintype X]
    {n : ℕ} (hn : Fintype.card X = n) :
    Fintype.card (InvertibleBinOp X) = n.factorial ^ n := by
  rw [card_eq_factorial_pow, hn]

/-- `Nat.card` form of the finite cardinality formula: for any finite Hausdorff space `X`,
`Nat.card (InvertibleBinOp X) = (Nat.card X)! ^ Nat.card X`. -/
theorem natCard_eq_factorial_pow (X : Type*) [TopologicalSpace X] [T2Space X] [Finite X] :
    Nat.card (InvertibleBinOp X) = (Nat.card X).factorial ^ Nat.card X := by
  cases nonempty_fintype X
  simp only [Nat.card_eq_fintype_card]
  exact card_eq_factorial_pow X

end FiniteCardinality

end InvertibleBinOp

end Papers.arxiv_2307_16539
