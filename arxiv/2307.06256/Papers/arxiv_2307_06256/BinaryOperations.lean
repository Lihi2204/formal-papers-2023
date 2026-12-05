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

public import PaperLib.Topology.Homeomorph.CompactOpen
public import Mathlib.Data.Finite.Perm
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.WithTopology

import PaperLib.Topology.CompactOpen.MappingSpace.Group
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Topology.CompactOpen

/-!
# Continuous and Invertible Binary Operations on Topological Spaces

This module formalizes the topological function-space preliminaries (Section 1) and the theory of
continuous and invertible binary operations (Section 2, first half) of Pavel S. Gevorgyan,
*Groups of Binary Operations and Binary $G$-Spaces*, `arXiv:2307.06256v1`.

For any Hausdorff space `X`, compact subsets of `X` are compact Hausdorff and therefore regular,
allowing pointwise pairing `C(X, Y) × C(X, Z) → C(X, Y × Z)` and topological-group operations on
`C(X, G)` to be deduced from compact restrictions. Equipping self-homeomorphisms with the
compact-open subspace topology `Homeomorph.WithForwardCompactOpen X X` yields a group that fails to
be a topological group on general locally compact Hausdorff spaces (`Homeomorph.dijkstraSet`), yet
is a topological group whenever `X` is locally compact, locally connected, and regular (in
particular, Hausdorff).

A continuous binary operation `f : ContinuousBinaryOp X` is a continuous map `X × X → X` endowed
with the compact-open topology and right-nested composition `(f * φ) (t, x) = f (t, φ (t, x))`
having identity `1 (t, x) = x`. Its slices `f.slice t : C(X, X)` (`x ↦ f (t, x)`) assemble
continuously into `X → C(X, X)` and satisfy `(f * φ).slice t = (f.slice t).comp (φ.slice t)`.
Invertible binary operations form the group `InvertibleBinaryOp X` (`H_2(X)`) in the subspace
topology induced from `ContinuousBinaryOp X`; every invertible binary operation induces slice
self-homeomorphisms `InvertibleBinaryOp.sliceHomeomorph`, and on locally compact locally connected
regular (or Hausdorff) spaces slicewise homeomorphicity is necessary and sufficient for
invertibility.

## Main declarations

- `ContinuousMap.continuous_prodMk_of_t2Space`, `ContinuousMap.instContinuousMulOfT2Space`,
  `ContinuousMap.instIsTopologicalGroupOfT2Space`, `ContinuousMap.isTopologicalGroup_of_t2Space`:
  pointwise pairing and topological-group structure on `C(X, G)` for Hausdorff `X`.
- `Homeomorph.WithForwardCompactOpen.instGroup`, `Homeomorph.WithForwardCompactOpen.mulEquiv`,
  `Homeomorph.WithForwardCompactOpen.instT2Space`,
  `Homeomorph.WithForwardCompactOpen.continuousMulEquiv`,
  `Homeomorph.WithForwardCompactOpen.instIsTopologicalGroupOfLocallyConnected`,
  `Homeomorph.WithForwardCompactOpen.isTopologicalGroup_of_locallyConnected`,
  `Homeomorph.WithForwardCompactOpen.not_isTopologicalGroup_dijkstraSet`:
  group and topological-group theory of `H(X)` in the compact-open topology.
- `Equiv.Perm.natCard_eq_factorial`: `|S_n(X)| = n!` for finite `X` with `Nat.card X = n`.
- `ContinuousBinaryOp`, `ContinuousBinaryOp.toContinuousMapHomeomorph`,
  `ContinuousBinaryOp.subbaseSet`, `ContinuousBinaryOp.slice`, `ContinuousBinaryOp.instMonoid`:
  space and monoid `C_2(X)` of continuous binary operations.
- `ContinuousBinaryOp.continuous_mul_right`, `ContinuousBinaryOp.continuous_mul_left`,
  `ContinuousBinaryOp.instContinuousMul`, `ContinuousBinaryOp.not_continuousMul_rat`:
  separate and joint continuity properties of composition on `C_2(X)`, together with the
  counterexample on `ℚ`.
- `ContinuousBinaryOp.AreMutuallyInverse`, `ContinuousBinaryOp.IsInvertible`,
  `ContinuousBinaryOp.IsInvertible.isHomeomorph_slice`: invertibility and slice homeomorphisms.
- `InvertibleBinaryOp`, `InvertibleBinaryOp.instGroup`, `InvertibleBinaryOp.toUnitsMulEquiv`,
  `InvertibleBinaryOp.toBinaryOpMonoidHom`, `InvertibleBinaryOp.sliceHomeomorph`,
  `InvertibleBinaryOp.ofForallIsHomeomorphSlice`, `InvertibleBinaryOp.boolMulEquiv`:
  the group `H_2(X)` of invertible continuous binary operations, slice homeomorphisms, and the
  two-point discrete Klein four-group isomorphism.
- `ContinuousBinaryOp.exists_areMutuallyInverse_of_forall_isHomeomorph_slice`,
  `ContinuousBinaryOp.isInvertible_of_forall_isHomeomorph_slice`,
  `ContinuousBinaryOp.isInvertible_iff_forall_isHomeomorph_slice`:
  converse and criterion for invertibility on locally compact locally connected spaces.

## Source correspondence

Formalizes Sections 1 and 2 of `arXiv:2307.06256v1` (compiled equation numbers):

- Section 1, Theorem 1:
  `ContinuousMap.continuous_prodMk_of_t2Space`, `ContinuousMap.instIsTopologicalGroupOfT2Space`,
  `ContinuousMap.isTopologicalGroup_of_t2Space`.
- Section 1, Theorem 2 and non-group remark:
  `Homeomorph.WithForwardCompactOpen.not_isTopologicalGroup_dijkstraSet`,
  `Homeomorph.WithForwardCompactOpen.instIsTopologicalGroupOfLocallyConnected`,
  `Homeomorph.WithForwardCompactOpen.isTopologicalGroup_of_locallyConnected`,
  `Homeomorph.WithForwardCompactOpen.continuousMulEquiv`.
- Section 1, symmetric group order: `Equiv.Perm.natCard_eq_factorial`.
- Section 2, `C_2(X)` and Eq. (1):
  `ContinuousBinaryOp`, `ContinuousBinaryOp.instMonoid`, `ContinuousBinaryOp.mul_apply`.
- Section 2, Proposition 1:
  `ContinuousBinaryOp.instMonoid`, `ContinuousBinaryOp.continuous_mul_right`,
  `ContinuousBinaryOp.continuous_mul_left`, `ContinuousBinaryOp.instContinuousMul`,
  `ContinuousBinaryOp.not_continuousMul_rat`.
- Section 2, Definition 1 (Eq. (2)) and Example 1:
  `ContinuousBinaryOp.AreMutuallyInverse`, `ContinuousBinaryOp.IsInvertible`,
  `InvertibleBinaryOp`, `InvertibleBinaryOp.instGroup`, `InvertibleBinaryOp.boolMulEquiv`,
  `InvertibleBinaryOp.natCard_bool`.
- Section 2, Theorem 3 (Eq. (3)):
  `ContinuousBinaryOp.slice`, `InvertibleBinaryOp.sliceHomeomorph`,
  `InvertibleBinaryOp.sliceHomeomorph_symm`, `ContinuousBinaryOp.IsInvertible.isHomeomorph_slice`.
- Section 2, Theorem 4 (Eqs. (4)–(9)):
  `InvertibleBinaryOp.ofForallIsHomeomorphSlice`,
  `InvertibleBinaryOp.ofForallIsHomeomorphSlice_inv_apply`,
  `ContinuousBinaryOp.isInvertible_of_forall_isHomeomorph_slice_of_regularSpace`,
  `ContinuousBinaryOp.exists_areMutuallyInverse_of_forall_isHomeomorph_slice`,
  `ContinuousBinaryOp.isInvertible_of_forall_isHomeomorph_slice`.
- Section 2, Theorem 5:
  `ContinuousBinaryOp.isInvertible_iff_forall_isHomeomorph_slice_of_regularSpace`,
  `ContinuousBinaryOp.isInvertible_iff_forall_isHomeomorph_slice`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2307_06256

/-! ### 1. Pointwise pairing and topological groups `C(X, G)` for Hausdorff `X` -/

namespace ContinuousMap

section T2Pairing
variable {X Y Z : Type*} [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [TopologicalSpace Z]

/-- When the source space `X` is Hausdorff, pointwise pairing `C(X, Y) × C(X, Z) → C(X, Y × Z)` is
continuous for the compact-open topologies because every compact subset of `X` is compact Hausdorff
and hence regular. -/
theorem continuous_prodMk_of_t2Space :
    Continuous (fun p : C(X, Y) × C(X, Z) ↦ p.1.prodMk p.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, ContinuousMap.tendsto_compactOpen_iff_forall]
  intro K hK
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hprod : Continuous (fun p : C(K, Y) × C(K, Z) ↦ p.1.prodMk p.2) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h1 : Continuous (fun q : (C(K, Y) × C(K, Z)) × K ↦ q.1.1) :=
      continuous_fst.comp continuous_fst
    have h2 : Continuous (fun q : (C(K, Y) × C(K, Z)) × K ↦ q.1.2) :=
      continuous_snd.comp continuous_fst
    exact (h1.eval continuous_snd).prodMk (h2.eval continuous_snd)
  have heq : (fun p : C(X, Y) × C(X, Z) ↦ (p.1.prodMk p.2).restrict K) =
      fun p ↦ (p.1.restrict K).prodMk (p.2.restrict K) := by
    ext p x <;> rfl
  rw [heq]
  exact (hprod.comp
    ((ContinuousMap.continuous_restrict K).prodMap
      (ContinuousMap.continuous_restrict K))).continuousAt

end T2Pairing

section T2Group
variable {X M G : Type*} [TopologicalSpace X] [T2Space X]

/-- Pointwise multiplication on `C(X, M)` is continuous whenever `X` is Hausdorff and `M` has
continuous multiplication. -/
@[to_additive /-- Pointwise addition on `C(X, M)` is continuous whenever `X` is Hausdorff and `M`
has continuous addition. -/]
instance instContinuousMulOfT2Space [TopologicalSpace M] [Mul M] [ContinuousMul M] :
    ContinuousMul C(X, M) where
  continuous_mul :=
    (ContinuousMap.continuous_postcomp ⟨fun p : M × M ↦ p.1 * p.2, continuous_mul⟩).comp
      continuous_prodMk_of_t2Space

/-- For any Hausdorff space `X` and topological group `G`, `C(X, G)` with the compact-open topology
and pointwise operations is a topological group. -/
@[to_additive /-- For any Hausdorff space `X` and topological additive group `G`, `C(X, G)` with
the compact-open topology and pointwise operations is a topological additive group. -/]
instance instIsTopologicalGroupOfT2Space [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    IsTopologicalGroup C(X, G) where
  continuous_inv := by
    change Continuous (fun f : C(X, G) ↦ f⁻¹)
    have heq : (fun f : C(X, G) ↦ f⁻¹) =
        (⟨fun g : G ↦ g⁻¹, continuous_inv⟩ : C(G, G)).comp := by
      ext f x
      rfl
    rw [heq]
    exact ContinuousMap.continuous_postcomp _

/-- Pointwise operations make `C(X, G)` a topological group whenever `X` is Hausdorff and `G` is a
topological group. -/
theorem isTopologicalGroup_of_t2Space [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    IsTopologicalGroup C(X, G) :=
  inferInstance

end T2Group

end ContinuousMap

/-! ### 2. Self-homeomorphism group `H(X)` in the compact-open topology and finite permutations -/

namespace Homeomorph

namespace WithForwardCompactOpen

section Separation
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem isEmbedding_toContinuousMap :
    IsEmbedding (fun h : Homeomorph.WithForwardCompactOpen X Y ↦ h.ofTopology.toContinuousMap) := by
  refine ⟨⟨?_⟩, fun h₁ h₂ heq ↦
    WithTopology.ofTopology_injective Homeomorph.forwardCompactOpen
      (Homeomorph.toContinuousMap_injective heq)⟩
  ext s
  rw [WithTopology.isOpen_iff Homeomorph.forwardCompactOpen,
    Homeomorph.isOpen_forwardCompactOpen_iff, isOpen_induced_iff]
  refine ⟨fun ⟨U, hU, hpre⟩ ↦ ⟨U, hU, ?_⟩, fun ⟨U, hU, hpre⟩ ↦ ⟨U, hU, ?_⟩⟩
  · ext h
    have := Set.ext_iff.mp hpre h.ofTopology
    simpa only [mem_preimage, WithTopology.toTopology_ofTopology] using this
  · rw [← hpre]
    rfl

/-- `Homeomorph.WithForwardCompactOpen X Y` is Hausdorff whenever `Y` is Hausdorff. -/
instance instT2Space [T2Space Y] : T2Space (Homeomorph.WithForwardCompactOpen X Y) :=
  isEmbedding_toContinuousMap.t2Space

end Separation

section GroupStructure
variable {X : Type*} [TopologicalSpace X]

/-- Identity self-homeomorphism in `Homeomorph.WithForwardCompactOpen X X`. -/
instance instOne : One (Homeomorph.WithForwardCompactOpen X X) :=
  ⟨WithTopology.toTopology Homeomorph.forwardCompactOpen 1⟩

/-- Group multiplication (composition) on `Homeomorph.WithForwardCompactOpen X X`. -/
instance instMul : Mul (Homeomorph.WithForwardCompactOpen X X) :=
  ⟨fun h₁ h₂ ↦
    WithTopology.toTopology Homeomorph.forwardCompactOpen (h₁.ofTopology * h₂.ofTopology)⟩

/-- Group inversion (`Homeomorph.symm`) on `Homeomorph.WithForwardCompactOpen X X`. -/
instance instInv : Inv (Homeomorph.WithForwardCompactOpen X X) :=
  ⟨fun h ↦ WithTopology.toTopology Homeomorph.forwardCompactOpen h.ofTopology⁻¹⟩

/-- Group division on `Homeomorph.WithForwardCompactOpen X X`. -/
instance instDiv : Div (Homeomorph.WithForwardCompactOpen X X) :=
  ⟨fun h₁ h₂ ↦
    WithTopology.toTopology Homeomorph.forwardCompactOpen (h₁.ofTopology / h₂.ofTopology)⟩

/-- Natural-number powers on `Homeomorph.WithForwardCompactOpen X X`. -/
instance instPowNat : Pow (Homeomorph.WithForwardCompactOpen X X) ℕ :=
  ⟨fun h n ↦ WithTopology.toTopology Homeomorph.forwardCompactOpen (h.ofTopology ^ n)⟩

/-- Integer powers on `Homeomorph.WithForwardCompactOpen X X`. -/
instance instPowInt : Pow (Homeomorph.WithForwardCompactOpen X X) ℤ :=
  ⟨fun h z ↦ WithTopology.toTopology Homeomorph.forwardCompactOpen (h.ofTopology ^ z)⟩

@[simp, grind =] theorem ofTopology_one :
    WithTopology.ofTopology (1 : Homeomorph.WithForwardCompactOpen X X) = 1 := by rfl
@[simp, grind =] theorem ofTopology_mul (h₁ h₂ : Homeomorph.WithForwardCompactOpen X X) :
    WithTopology.ofTopology (h₁ * h₂) = h₁.ofTopology * h₂.ofTopology := by rfl
@[simp, grind =] theorem ofTopology_inv (h : Homeomorph.WithForwardCompactOpen X X) :
    WithTopology.ofTopology h⁻¹ = h.ofTopology⁻¹ := by rfl
@[simp, grind =] theorem ofTopology_div (h₁ h₂ : Homeomorph.WithForwardCompactOpen X X) :
    WithTopology.ofTopology (h₁ / h₂) = h₁.ofTopology / h₂.ofTopology := by rfl
@[simp, grind =] theorem ofTopology_pow (h : Homeomorph.WithForwardCompactOpen X X) (n : ℕ) :
    WithTopology.ofTopology (h ^ n) = h.ofTopology ^ n := by rfl
@[simp, grind =] theorem ofTopology_zpow (h : Homeomorph.WithForwardCompactOpen X X) (z : ℤ) :
    WithTopology.ofTopology (h ^ z) = h.ofTopology ^ z := by rfl
@[simp, grind =] theorem toTopology_one :
    WithTopology.toTopology Homeomorph.forwardCompactOpen (1 : X ≃ₜ X) = 1 := by rfl
@[simp, grind =] theorem toTopology_mul (h₁ h₂ : X ≃ₜ X) :
    WithTopology.toTopology Homeomorph.forwardCompactOpen (h₁ * h₂) =
      WithTopology.toTopology Homeomorph.forwardCompactOpen h₁ *
        WithTopology.toTopology Homeomorph.forwardCompactOpen h₂ := by rfl
@[simp, grind =] theorem toTopology_inv (h : X ≃ₜ X) :
    WithTopology.toTopology Homeomorph.forwardCompactOpen h⁻¹ =
      (WithTopology.toTopology Homeomorph.forwardCompactOpen h)⁻¹ := by rfl

/-- Group structure on `Homeomorph.WithForwardCompactOpen X X` under self-homeomorphism
composition. -/
instance instGroup : Group (Homeomorph.WithForwardCompactOpen X X) :=
  (WithTopology.ofTopology_injective Homeomorph.forwardCompactOpen).group
    WithTopology.ofTopology rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

variable (X) in
/-- Canonical group isomorphism between `Homeomorph.WithForwardCompactOpen X X` and `X ≃ₜ X`. -/
def mulEquiv : Homeomorph.WithForwardCompactOpen X X ≃* (X ≃ₜ X) where
  toFun := WithTopology.ofTopology
  invFun := WithTopology.toTopology Homeomorph.forwardCompactOpen
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Underlying-function formula for `Homeomorph.WithForwardCompactOpen.mulEquiv`. -/
theorem mulEquiv_def :
    (mulEquiv X : Homeomorph.WithForwardCompactOpen X X → (X ≃ₜ X)) =
      WithTopology.ofTopology := by rfl
@[simp, grind =] theorem mulEquiv_apply (h : Homeomorph.WithForwardCompactOpen X X) :
    mulEquiv X h = h.ofTopology := by rfl
@[simp, grind =] theorem mulEquiv_symm_apply (h : X ≃ₜ X) :
    (mulEquiv X).symm h = WithTopology.toTopology Homeomorph.forwardCompactOpen h := by rfl

end GroupStructure

section ArensAndSharpness
variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- On a locally compact, locally connected, regular space `X`, `WithForwardCompactOpen X X` and
`X ≃ₜ X` (with Arens's bilateral compact-open topology) are isomorphic as topological groups. -/
def continuousMulEquiv [RegularSpace X] [LocallyCompactSpace X] [LocallyConnectedSpace X] :
    Homeomorph.WithForwardCompactOpen X X ≃ₜ* (X ≃ₜ X) where
  __ := mulEquiv X
  continuous_toFun := by
    change @Continuous (Homeomorph.WithForwardCompactOpen X X) (X ≃ₜ X) _
      Homeomorph.bilateralCompactOpen WithTopology.ofTopology
    rw [Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_locallyConnected]
    exact WithTopology.continuous_ofTopology Homeomorph.forwardCompactOpen
  continuous_invFun := Homeomorph.continuous_toWithForwardCompactOpen

/-- Underlying `MulEquiv` of `Homeomorph.WithForwardCompactOpen.continuousMulEquiv`. -/
@[simp] theorem continuousMulEquiv_toMulEquiv [RegularSpace X] [LocallyCompactSpace X]
    [LocallyConnectedSpace X] :
    (continuousMulEquiv X : Homeomorph.WithForwardCompactOpen X X ≃* (X ≃ₜ X)) =
      mulEquiv X := by rfl
@[simp, grind =] theorem continuousMulEquiv_apply [RegularSpace X] [LocallyCompactSpace X]
    [LocallyConnectedSpace X] (h : Homeomorph.WithForwardCompactOpen X X) :
    continuousMulEquiv X h = h.ofTopology := by rfl
@[simp, grind =] theorem continuousMulEquiv_symm_apply [RegularSpace X] [LocallyCompactSpace X]
    [LocallyConnectedSpace X] (h : X ≃ₜ X) :
    (continuousMulEquiv X).symm h =
      WithTopology.toTopology Homeomorph.forwardCompactOpen h := by rfl

/-- Arens's theorem for regular spaces: if `X` is locally compact, locally connected, and regular,
then `Homeomorph.WithForwardCompactOpen X X` is a topological group. -/
instance instIsTopologicalGroupOfLocallyConnected [RegularSpace X] [LocallyCompactSpace X]
    [LocallyConnectedSpace X] :
    IsTopologicalGroup (Homeomorph.WithForwardCompactOpen X X) where
  continuous_mul := by
    rw [(continuousMulEquiv X).toHomeomorph.isInducing.continuous_iff]
    change Continuous
      (fun p : Homeomorph.WithForwardCompactOpen X X × Homeomorph.WithForwardCompactOpen X X ↦
        continuousMulEquiv X p.1 * continuousMulEquiv X p.2)
    exact ((continuousMulEquiv X).continuous.comp continuous_fst).mul
      ((continuousMulEquiv X).continuous.comp continuous_snd)
  continuous_inv := by
    rw [(continuousMulEquiv X).toHomeomorph.isInducing.continuous_iff]
    change Continuous (fun h : Homeomorph.WithForwardCompactOpen X X ↦ (continuousMulEquiv X h)⁻¹)
    exact (continuousMulEquiv X).continuous.inv

/-- If a Hausdorff space `X` is locally compact and locally connected, then its self-homeomorphism
group `Homeomorph.WithForwardCompactOpen X X` in the compact-open topology is a topological
group. -/
theorem isTopologicalGroup_of_locallyConnected [T2Space X] [LocallyCompactSpace X]
    [LocallyConnectedSpace X] :
    IsTopologicalGroup (Homeomorph.WithForwardCompactOpen X X) :=
  inferInstance

/-- If a regular space `X` is locally compact and locally connected, then its self-homeomorphism
group `Homeomorph.WithForwardCompactOpen X X` in the compact-open topology is a topological
group. -/
theorem isTopologicalGroup_of_locallyConnected_of_regularSpace [RegularSpace X]
    [LocallyCompactSpace X] [LocallyConnectedSpace X] :
    IsTopologicalGroup (Homeomorph.WithForwardCompactOpen X X) :=
  inferInstance

/-- On the locally compact Hausdorff space `Homeomorph.dijkstraSet` (which is not locally
connected), `Homeomorph.WithForwardCompactOpen` fails to be a topological group. -/
theorem not_isTopologicalGroup_dijkstraSet :
    ¬ IsTopologicalGroup
        (Homeomorph.WithForwardCompactOpen Homeomorph.dijkstraSet Homeomorph.dijkstraSet) := by
  intro hgrp
  apply Homeomorph.not_continuous_inv_dijkstraSet_forwardCompactOpen
  let _ : TopologicalSpace (Homeomorph.dijkstraSet ≃ₜ Homeomorph.dijkstraSet) :=
    Homeomorph.forwardCompactOpen
  have hto : Continuous (WithTopology.toTopology Homeomorph.forwardCompactOpen :
      (Homeomorph.dijkstraSet ≃ₜ Homeomorph.dijkstraSet) →
        Homeomorph.WithForwardCompactOpen Homeomorph.dijkstraSet Homeomorph.dijkstraSet) :=
    WithTopology.continuous_toTopology Homeomorph.forwardCompactOpen
  have hof : Continuous (WithTopology.ofTopology :
      Homeomorph.WithForwardCompactOpen Homeomorph.dijkstraSet Homeomorph.dijkstraSet →
        (Homeomorph.dijkstraSet ≃ₜ Homeomorph.dijkstraSet)) :=
    WithTopology.continuous_ofTopology Homeomorph.forwardCompactOpen
  exact hof.comp (hgrp.continuous_inv.comp hto)

end ArensAndSharpness

end WithForwardCompactOpen

end Homeomorph

namespace Equiv.Perm

/-- For a finite type `X` of cardinality `n`, the symmetric group `Equiv.Perm X` has cardinality
`n!`. -/
theorem natCard_eq_factorial {X : Type*} [Finite X] {n : ℕ} (hn : Nat.card X = n) :
    Nat.card (Equiv.Perm X) = n.factorial := by
  rw [Nat.card_perm, hn]

end Equiv.Perm

/-! ### 3. Continuous binary operations `C_2(X)` and monoid structure -/

/-- A continuous binary operation on a topological space `X` (`C_2(X)`), i.e., a continuous map
`X × X → X`, endowed with the compact-open topology and the composition law
`(f * φ) (t, x) = f (t, φ (t, x))`. -/
structure ContinuousBinaryOp (X : Type*) [TopologicalSpace X] where
  /-- The underlying continuous map `C(X × X, X)` of a continuous binary operation. -/
  toContinuousMap : C(X × X, X)

namespace ContinuousBinaryOp

section Basic
variable {X : Type*} [TopologicalSpace X]

/-- Forgetful injection `toContinuousMap : ContinuousBinaryOp X → C(X × X, X)` is injective. -/
theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap : ContinuousBinaryOp X → C(X × X, X)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

@[simp]
theorem toContinuousMap_inj {f g : ContinuousBinaryOp X} :
    f.toContinuousMap = g.toContinuousMap ↔ f = g :=
  toContinuousMap_injective.eq_iff

/-- `ContinuousBinaryOp X` coerces to functions `(X × X) → X`. -/
instance instFunLike : FunLike (ContinuousBinaryOp X) (X × X) X where
  coe f := ⇑f.toContinuousMap
  coe_injective _ _ h := toContinuousMap_injective (DFunLike.coe_injective h)

/-- Every `ContinuousBinaryOp X` is a continuous map `X × X → X`. -/
instance instContinuousMapClass : ContinuousMapClass (ContinuousBinaryOp X) (X × X) X where
  map_continuous f := f.toContinuousMap.continuous

@[simp, grind =] theorem toContinuousMap_apply (f : ContinuousBinaryOp X) (p : X × X) :
    f.toContinuousMap p = f p := by rfl
@[simp, grind =] theorem coe_mk (f : C(X × X, X)) :
    ⇑(⟨f⟩ : ContinuousBinaryOp X) = ⇑f := by rfl
@[simp, grind =] theorem mk_toContinuousMap (f : ContinuousBinaryOp X) :
    (⟨f.toContinuousMap⟩ : ContinuousBinaryOp X) = f := by rfl

/-- Pointwise extensionality for continuous binary operations. -/
@[ext]
theorem ext {f g : ContinuousBinaryOp X} (h : ∀ t x, f (t, x) = g (t, x)) : f = g :=
  toContinuousMap_injective (ContinuousMap.ext fun ⟨t, x⟩ ↦ h t x)

/-- Compact-open topology on `ContinuousBinaryOp X`, induced from `C(X × X, X)` along
`toContinuousMap`. -/
instance instTopologicalSpace : TopologicalSpace (ContinuousBinaryOp X) :=
  TopologicalSpace.induced toContinuousMap ContinuousMap.compactOpen

/-- `ContinuousBinaryOp.toContinuousMap` is topology-inducing. -/
theorem isInducing_toContinuousMap :
    IsInducing (toContinuousMap : ContinuousBinaryOp X → C(X × X, X)) := ⟨rfl⟩

/-- `ContinuousBinaryOp.toContinuousMap` is a topological embedding into `C(X × X, X)`. -/
theorem isEmbedding_toContinuousMap :
    IsEmbedding (toContinuousMap : ContinuousBinaryOp X → C(X × X, X)) :=
  ⟨isInducing_toContinuousMap, toContinuousMap_injective⟩

variable (X) in
/-- Canonical homeomorphism identifying `ContinuousBinaryOp X` with `C(X × X, X)`. -/
def toContinuousMapHomeomorph : ContinuousBinaryOp X ≃ₜ C(X × X, X) where
  toFun := toContinuousMap
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := isInducing_toContinuousMap.continuous
  continuous_invFun := isInducing_toContinuousMap.continuous_iff.mpr continuous_id

/-- Underlying-function formula for `ContinuousBinaryOp.toContinuousMapHomeomorph`. -/
theorem toContinuousMapHomeomorph_def :
    (toContinuousMapHomeomorph X : ContinuousBinaryOp X → C(X × X, X)) = toContinuousMap := by rfl
@[simp, grind =] theorem toContinuousMapHomeomorph_apply (f : ContinuousBinaryOp X) :
    toContinuousMapHomeomorph X f = f.toContinuousMap := by rfl
@[simp, grind =] theorem toContinuousMapHomeomorph_symm_apply (f : C(X × X, X)) :
    (toContinuousMapHomeomorph X).symm f = ⟨f⟩ := by rfl

/-- `ContinuousBinaryOp X` is Hausdorff whenever `X` is Hausdorff. -/
instance instT2Space [T2Space X] : T2Space (ContinuousBinaryOp X) :=
  isEmbedding_toContinuousMap.t2Space

/-- Compact-open subbasic set `W(K, U) = {f : ContinuousBinaryOp X | MapsTo f K U}`. -/
def subbaseSet (K : Set (X × X)) (U : Set X) : Set (ContinuousBinaryOp X) := {f | MapsTo f K U}

/-- Definitional formula for `ContinuousBinaryOp.subbaseSet`. -/
theorem subbaseSet_def (K : Set (X × X)) (U : Set X) :
    subbaseSet K U = {f : ContinuousBinaryOp X | MapsTo f K U} := by rfl
@[simp, grind =] theorem mem_subbaseSet_iff {K : Set (X × X)} {U : Set X}
    {f : ContinuousBinaryOp X} : f ∈ subbaseSet K U ↔ MapsTo f K U := Iff.rfl

/-- Every compact-open subbasic set `subbaseSet K U` (`K` compact, `U` open) is open in
`ContinuousBinaryOp X`. -/
theorem isOpen_subbaseSet {K : Set (X × X)} {U : Set X} (hK : IsCompact K) (hU : IsOpen U) :
    IsOpen (subbaseSet K U) :=
  (ContinuousMap.isOpen_setOfPred_mapsTo hK hU).preimage isInducing_toContinuousMap.continuous

/-- The `t`-slice `f_t : C(X, X)` of `f : ContinuousBinaryOp X`, given by `f_t(x) = f(t, x)`. -/
def slice (f : ContinuousBinaryOp X) (t : X) : C(X, X) := f.toContinuousMap.curry t

/-- Definitional formula for `ContinuousBinaryOp.slice`. -/
theorem slice_def (f : ContinuousBinaryOp X) (t : X) :
    f.slice t = f.toContinuousMap.curry t := by rfl
@[simp, grind =] theorem slice_apply (f : ContinuousBinaryOp X) (t x : X) :
    f.slice t x = f (t, x) := by rfl

/-- Taking slices `t ↦ f.slice t` is continuous from `X` into `C(X, X)` for every space `X`. -/
@[fun_prop] theorem continuous_slice (f : ContinuousBinaryOp X) : Continuous f.slice :=
  f.toContinuousMap.curry.continuous

/-- Identity continuous binary operation `e(t, x) = x`, given by the second projection. -/
instance instOne : One (ContinuousBinaryOp X) := ⟨⟨ContinuousMap.snd⟩⟩

/-- Definitional formula for `1 : ContinuousBinaryOp X`. -/
theorem one_def : (1 : ContinuousBinaryOp X) = ⟨ContinuousMap.snd⟩ := by rfl
@[simp] theorem toContinuousMap_one :
    (1 : ContinuousBinaryOp X).toContinuousMap = ContinuousMap.snd := by rfl
@[simp, grind =] theorem one_apply (t x : X) : (1 : ContinuousBinaryOp X) (t, x) = x := by rfl

/-- Right-nested composition `(f * φ) (t, x) = f (t, φ (t, x))` on `ContinuousBinaryOp X`. -/
instance instMul : Mul (ContinuousBinaryOp X) :=
  ⟨fun f φ ↦ ⟨f.toContinuousMap.comp (ContinuousMap.fst.prodMk φ.toContinuousMap)⟩⟩

/-- Definitional formula for multiplication on `ContinuousBinaryOp X`. -/
theorem mul_def (f φ : ContinuousBinaryOp X) :
    f * φ = ⟨f.toContinuousMap.comp (ContinuousMap.fst.prodMk φ.toContinuousMap)⟩ := by rfl
@[simp] theorem toContinuousMap_mul (f φ : ContinuousBinaryOp X) :
    (f * φ).toContinuousMap =
      f.toContinuousMap.comp (ContinuousMap.fst.prodMk φ.toContinuousMap) := by rfl
@[simp, grind =] theorem mul_apply (f φ : ContinuousBinaryOp X) (t x : X) :
    (f * φ) (t, x) = f (t, φ (t, x)) := by rfl
@[simp, grind =] theorem slice_one (t : X) :
    (1 : ContinuousBinaryOp X).slice t = ContinuousMap.id X := by ext x; rfl
@[simp, grind =] theorem slice_mul (f φ : ContinuousBinaryOp X) (t : X) :
    (f * φ).slice t = (f.slice t).comp (φ.slice t) := by ext x; rfl

/-- Algebraic monoid structure on `ContinuousBinaryOp X` under `(f * φ) (t, x) = f (t, φ (t, x))`
with identity `1 (t, x) = x`. -/
instance instMonoid : Monoid (ContinuousBinaryOp X) where
  mul_assoc _ _ _ := by ext t x; rfl
  one_mul _ := by ext t x; rfl
  mul_one _ := by ext t x; rfl

end Basic

/-! ### 4. Separate continuity, locally compact joint continuity, and counterexample on `ℚ` -/

section ContinuityOfMul
variable {X : Type*} [TopologicalSpace X]

/-- Right multiplication `f ↦ f * φ` on `ContinuousBinaryOp X` is continuous for every topological
space `X`. -/
theorem continuous_mul_right (φ : ContinuousBinaryOp X) : Continuous (· * φ) := by
  rw [isInducing_toContinuousMap.continuous_iff]
  exact (ContinuousMap.continuous_precomp
    (ContinuousMap.fst.prodMk φ.toContinuousMap)).comp isInducing_toContinuousMap.continuous

/-- Left multiplication `φ ↦ f * φ` on `ContinuousBinaryOp X` is continuous whenever `X` is
Hausdorff. -/
theorem continuous_mul_left [T2Space X] (f : ContinuousBinaryOp X) : Continuous (f * ·) := by
  rw [isInducing_toContinuousMap.continuous_iff]
  exact (ContinuousMap.continuous_postcomp f.toContinuousMap).comp
    (ContinuousMap.continuous_prodMk_of_t2Space.comp
      (continuous_const.prodMk isInducing_toContinuousMap.continuous))

/-- Whenever `X` is locally compact, composition on `ContinuousBinaryOp X` is jointly continuous,
making `ContinuousBinaryOp X` a topological monoid. -/
instance instContinuousMul [LocallyCompactSpace X] : ContinuousMul (ContinuousBinaryOp X) where
  continuous_mul := by
    rw [isInducing_toContinuousMap.continuous_iff]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hf : Continuous
        (fun q : (ContinuousBinaryOp X × ContinuousBinaryOp X) × (X × X) ↦
          q.1.1.toContinuousMap) :=
      isInducing_toContinuousMap.continuous.comp (continuous_fst.comp continuous_fst)
    have hφ : Continuous
        (fun q : (ContinuousBinaryOp X × ContinuousBinaryOp X) × (X × X) ↦
          q.1.2.toContinuousMap) :=
      isInducing_toContinuousMap.continuous.comp (continuous_snd.comp continuous_fst)
    have hφ_eval : Continuous
        (fun q : (ContinuousBinaryOp X × ContinuousBinaryOp X) × (X × X) ↦
          q.1.2.toContinuousMap q.2) :=
      hφ.eval continuous_snd
    exact hf.eval ((continuous_fst.comp continuous_snd).prodMk hφ_eval)

end ContinuityOfMul

section RatCounterexample

private theorem exists_rat_mem_ball_notMem_compact {K : Set ℚ} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) : ∃ q₀ : ℚ, q₀ ∈ Metric.ball (0 : ℚ) ε ∧ q₀ ∉ K := by
  by_contra! hsub
  let KR : Set ℝ := ((↑) : ℚ → ℝ) '' K
  have hKR_closed : IsClosed KR := (hK.image Rat.continuous_coe_real).isClosed
  obtain ⟨α, hα_irr, hα_pos, hα_lt⟩ := exists_irrational_btwn hε
  have hα_closure : α ∈ closure KR := by
    rw [mem_closure_iff]
    intro W hW hαW
    have hW_int : IsOpen (W ∩ Ioo (-ε) ε) := hW.inter isOpen_Ioo
    have hα_int : α ∈ W ∩ Ioo (-ε) ε := ⟨hαW, by linarith, hα_lt⟩
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hW_int ⟨α, hα_int⟩
    have hq_ball : q ∈ Metric.ball (0 : ℚ) ε := by
      rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_lt]
      exact hq.2
    exact ⟨(q : ℝ), hq.1, q, hsub q hq_ball, rfl⟩
  rw [hKR_closed.closure_eq] at hα_closure
  obtain ⟨q, _, hqα⟩ := hα_closure
  exact hα_irr.ne_rat q hqα.symm

private theorem exists_ratClopenIndicator {α₁ α₂ : ℝ}
    (hα₁ : Irrational α₁) (hα₂ : Irrational α₂) :
    ∃ f : C(ℚ, ℚ),
      (∀ q : ℚ, α₁ < (q : ℝ) ∧ (q : ℝ) < α₂ → f q = 1) ∧
      (∀ q : ℚ, ¬ (α₁ < (q : ℝ) ∧ (q : ℝ) < α₂) → f q = 0) := by
  classical
  let C : Set ℚ := {q : ℚ | α₁ < (q : ℝ) ∧ (q : ℝ) < α₂}
  have hC_open : IsOpen C := isOpen_Ioo.preimage Rat.continuous_coe_real
  have hC_eq_Icc : C = ((↑) : ℚ → ℝ) ⁻¹' Icc α₁ α₂ := by
    ext q
    simp only [C, mem_ofPred_eq, mem_preimage, mem_Icc]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁.le, h₂.le⟩, fun ⟨h₁, h₂⟩ ↦
      ⟨lt_of_le_of_ne h₁ fun heq ↦ hα₁.ne_rat q heq,
        lt_of_le_of_ne h₂ fun heq ↦ hα₂.ne_rat q heq.symm⟩⟩
  have hC_closed : IsClosed C := hC_eq_Icc ▸ isClosed_Icc.preimage Rat.continuous_coe_real
  refine ⟨⟨fun q ↦ if q ∈ C then 1 else 0, continuous_iff_continuousAt.mpr fun q ↦ ?_⟩,
    fun q hq ↦ by simp [C, hq], fun q hq ↦ by simp [C, hq]⟩
  by_cases hq : q ∈ C
  · refine (continuousAt_const (y := (1 : ℚ))).congr
      (eventuallyEq_of_mem (hC_open.mem_nhds hq) fun y hy ↦ ?_)
    simp [hy]
  · refine (continuousAt_const (y := (0 : ℚ))).congr
      (eventuallyEq_of_mem (hC_closed.isOpen_compl.mem_nhds hq) fun y (hy : y ∉ C) ↦ ?_)
    simp [hy]

/-- On the Hausdorff space `ℚ`, composition on `ContinuousBinaryOp ℚ` is not jointly continuous:
`ContinuousBinaryOp ℚ` is not a topological monoid. -/
theorem not_continuousMul_rat : ¬ ContinuousMul (ContinuousBinaryOp ℚ) := by
  intro hmul
  let ι : C(ℚ, ℚ) → ContinuousBinaryOp ℚ := fun g ↦ ⟨g.comp ContinuousMap.snd⟩
  have hι : Continuous ι :=
    isInducing_toContinuousMap.continuous_iff.mpr (ContinuousMap.continuous_precomp _)
  let κ : ℚ → ContinuousBinaryOp ℚ := fun q ↦ ⟨ContinuousMap.const (ℚ × ℚ) q⟩
  have hκ : Continuous κ :=
    isInducing_toContinuousMap.continuous_iff.mpr ContinuousMap.continuous_const'
  have heval : Continuous (fun p : C(ℚ, ℚ) × ℚ ↦ p.1 p.2) := by
    have heq : (fun p : C(ℚ, ℚ) × ℚ ↦ p.1 p.2) =
        fun p ↦ ((ι p.1 * κ p.2).toContinuousMap) (0, 0) := by
      ext ⟨f, q⟩
      rfl
    rw [heq]
    exact (continuous_eval_const ((0 : ℚ), (0 : ℚ))).comp
      (isInducing_toContinuousMap.continuous.comp
        ((hι.comp continuous_fst).mul (hκ.comp continuous_snd)))
  have hat : ContinuousAt (fun p : C(ℚ, ℚ) × ℚ ↦ p.1 p.2) (ContinuousMap.const ℚ 0, 0) :=
    heval.continuousAt
  rw [ContinuousAt, nhds_prod_eq] at hat
  have hbasis :=
    (((Metric.nhds_basis_ball (x := (0 : ℚ))).nhds_continuousMapConst (X := ℚ)).prod
      (Metric.nhds_basis_ball (x := (0 : ℚ)))).tendsto_left_iff.mp hat
      (Metric.ball (0 : ℚ) (1 / 2)) (Metric.ball_mem_nhds 0 (by positivity))
  obtain ⟨⟨⟨K, ε₁⟩, ε₂⟩, ⟨⟨hK, hε₁⟩, hε₂⟩, hmaps⟩ := hbasis
  obtain ⟨q₀, hq₀_ball, hq₀K⟩ := exists_rat_mem_ball_notMem_compact hK hε₂
  obtain ⟨δ, hδ, hballK⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl q₀ hq₀K
  obtain ⟨α₁, hα₁, hα₁_gt, hα₁_lt⟩ := exists_irrational_btwn (sub_lt_self (q₀ : ℝ) hδ)
  obtain ⟨α₂, hα₂, hα₂_gt, hα₂_lt⟩ := exists_irrational_btwn (lt_add_of_pos_right (q₀ : ℝ) hδ)
  obtain ⟨f, hf_in, hf_out⟩ := exists_ratClopenIndicator hα₁ hα₂
  have hfK : MapsTo f K (Metric.ball (0 : ℚ) ε₁) := by
    intro q hqK
    have hq_not_in : ¬ (α₁ < (q : ℝ) ∧ (q : ℝ) < α₂) := by
      intro ⟨h₁, h₂⟩
      have hq_ball : q ∈ Metric.ball q₀ δ := by
        rw [Metric.mem_ball, Rat.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      exact hballK hq_ball hqK
    rw [hf_out q hq_not_in]
    exact Metric.mem_ball_self hε₁
  have hfq₀_mem : f q₀ ∈ Metric.ball (0 : ℚ) (1 / 2) := @hmaps (f, q₀) ⟨hfK, hq₀_ball⟩
  rw [hf_in q₀ ⟨hα₁_lt, hα₂_gt⟩, Metric.mem_ball, Rat.dist_eq] at hfq₀_mem
  norm_num at hfq₀_mem

end RatCounterexample

/-! ### 5. Mutual inverses and invertibility of continuous binary operations -/

section Invertibility
variable {X : Type*} [TopologicalSpace X]

/-- Two continuous binary operations `f` and `φ` are mutually inverse if `f * φ = 1` and
`φ * f = 1`. -/
def AreMutuallyInverse (f φ : ContinuousBinaryOp X) : Prop :=
  f * φ = 1 ∧ φ * f = 1

/-- Definitional formula for `ContinuousBinaryOp.AreMutuallyInverse`. -/
theorem areMutuallyInverse_def (f φ : ContinuousBinaryOp X) :
    f.AreMutuallyInverse φ = (f * φ = 1 ∧ φ * f = 1) := by
  rfl

@[simp, grind =]
theorem areMutuallyInverse_iff {f φ : ContinuousBinaryOp X} :
    f.AreMutuallyInverse φ ↔ f * φ = 1 ∧ φ * f = 1 :=
  Iff.rfl

/-- Symmetry of `ContinuousBinaryOp.AreMutuallyInverse`. -/
theorem AreMutuallyInverse.symm {f φ : ContinuousBinaryOp X} (h : f.AreMutuallyInverse φ) :
    φ.AreMutuallyInverse f :=
  ⟨h.2, h.1⟩

/-- Uniqueness of a two-sided inverse in `ContinuousBinaryOp X`. -/
theorem AreMutuallyInverse.unique {f φ₁ φ₂ : ContinuousBinaryOp X}
    (h₁ : f.AreMutuallyInverse φ₁) (h₂ : f.AreMutuallyInverse φ₂) : φ₁ = φ₂ := by
  calc
    φ₁ = φ₁ * 1 := (mul_one φ₁).symm
    _ = φ₁ * (f * φ₂) := by rw [h₂.1]
    _ = (φ₁ * f) * φ₂ := (mul_assoc φ₁ f φ₂).symm
    _ = 1 * φ₂ := by rw [h₁.2]
    _ = φ₂ := one_mul φ₂

/-- A continuous binary operation `f` is invertible if it admits a mutually inverse continuous
binary operation `φ`. -/
def IsInvertible (f : ContinuousBinaryOp X) : Prop :=
  ∃ φ : ContinuousBinaryOp X, f.AreMutuallyInverse φ

/-- Definitional formula for `ContinuousBinaryOp.IsInvertible`. -/
theorem isInvertible_def (f : ContinuousBinaryOp X) :
    f.IsInvertible = (∃ φ : ContinuousBinaryOp X, f.AreMutuallyInverse φ) := by
  rfl

@[simp, grind =]
theorem isInvertible_iff_isUnit {f : ContinuousBinaryOp X} :
    f.IsInvertible ↔ IsUnit f := by
  refine ⟨fun ⟨φ, h₁, h₂⟩ ↦ ⟨⟨f, φ, h₁, h₂⟩, rfl⟩, ?_⟩
  rintro ⟨u, rfl⟩
  exact ⟨u.inv, u.val_inv, u.inv_val⟩

end Invertibility

end ContinuousBinaryOp

/-! ### 6. The group `H_2(X)` of invertible binary operations and slice homeomorphisms -/

/-- An invertible continuous binary operation on `X` (`H_2(X)`), bundling `toBinaryOp` with its
two-sided inverse `invBinaryOp` in `ContinuousBinaryOp X` and carrying the subspace topology
induced from `ContinuousBinaryOp X`. -/
structure InvertibleBinaryOp (X : Type*) [TopologicalSpace X] where
  /-- Underlying forward continuous binary operation `f : ContinuousBinaryOp X`. -/
  toBinaryOp : ContinuousBinaryOp X
  /-- Two-sided inverse continuous binary operation `φ : ContinuousBinaryOp X`. -/
  invBinaryOp : ContinuousBinaryOp X
  /-- Right-inverse identity `toBinaryOp * invBinaryOp = 1`. -/
  mul_inv : toBinaryOp * invBinaryOp = 1
  /-- Left-inverse identity `invBinaryOp * toBinaryOp = 1`. -/
  inv_mul : invBinaryOp * toBinaryOp = 1

namespace InvertibleBinaryOp

section GroupAndTopology
variable {X : Type*} [TopologicalSpace X]

/-- `InvertibleBinaryOp.toBinaryOp` is injective because two-sided inverses in a monoid are
unique. -/
theorem toBinaryOp_injective :
    Function.Injective (toBinaryOp : InvertibleBinaryOp X → ContinuousBinaryOp X) := by
  intro ⟨f₁, φ₁, h₁₁, h₁₂⟩ ⟨f₂, φ₂, h₂₁, h₂₂⟩ hf
  dsimp at hf
  subst hf
  have hφ : φ₁ = φ₂ := ContinuousBinaryOp.AreMutuallyInverse.unique ⟨h₁₁, h₁₂⟩ ⟨h₂₁, h₂₂⟩
  subst hφ
  rfl

@[simp]
theorem toBinaryOp_inj {f g : InvertibleBinaryOp X} :
    f.toBinaryOp = g.toBinaryOp ↔ f = g :=
  toBinaryOp_injective.eq_iff

/-- `InvertibleBinaryOp X` coerces to functions `(X × X) → X`. -/
instance instFunLike : FunLike (InvertibleBinaryOp X) (X × X) X where
  coe f := ⇑f.toBinaryOp
  coe_injective _ _ h := toBinaryOp_injective (DFunLike.coe_injective h)

/-- Every `InvertibleBinaryOp X` is a continuous map `X × X → X`. -/
instance instContinuousMapClass : ContinuousMapClass (InvertibleBinaryOp X) (X × X) X where
  map_continuous f := f.toBinaryOp.toContinuousMap.continuous

@[simp, grind =] theorem toBinaryOp_apply (f : InvertibleBinaryOp X) (p : X × X) :
    f.toBinaryOp p = f p := by rfl
@[simp] theorem coe_toBinaryOp (f : InvertibleBinaryOp X) : ⇑f.toBinaryOp = ⇑f := by rfl

/-- Pointwise extensionality for `InvertibleBinaryOp X`. -/
@[ext]
theorem ext {f g : InvertibleBinaryOp X} (h : ∀ t x, f (t, x) = g (t, x)) : f = g :=
  toBinaryOp_injective (ContinuousBinaryOp.ext h)

/-- The underlying `ContinuousBinaryOp` of `f : InvertibleBinaryOp X` is invertible. -/
theorem isInvertible_toBinaryOp (f : InvertibleBinaryOp X) : f.toBinaryOp.IsInvertible :=
  ⟨f.invBinaryOp, f.mul_inv, f.inv_mul⟩

/-- Compact-open subspace topology on `InvertibleBinaryOp X`, induced from `ContinuousBinaryOp X`
along `toBinaryOp`. -/
instance instTopologicalSpace : TopologicalSpace (InvertibleBinaryOp X) :=
  TopologicalSpace.induced toBinaryOp inferInstance

/-- `InvertibleBinaryOp.toBinaryOp` is topology-inducing. -/
theorem isInducing_toBinaryOp :
    IsInducing (toBinaryOp : InvertibleBinaryOp X → ContinuousBinaryOp X) := ⟨rfl⟩

/-- `InvertibleBinaryOp.toBinaryOp` is a topological embedding into `ContinuousBinaryOp X`. -/
theorem isEmbedding_toBinaryOp :
    IsEmbedding (toBinaryOp : InvertibleBinaryOp X → ContinuousBinaryOp X) :=
  ⟨isInducing_toBinaryOp, toBinaryOp_injective⟩

/-- `InvertibleBinaryOp.toBinaryOp` is continuous. -/
@[fun_prop] theorem continuous_toBinaryOp :
    Continuous (toBinaryOp : InvertibleBinaryOp X → ContinuousBinaryOp X) :=
  isInducing_toBinaryOp.continuous

/-- `InvertibleBinaryOp X` is Hausdorff whenever `X` is Hausdorff. -/
instance instT2Space [T2Space X] : T2Space (InvertibleBinaryOp X) :=
  isEmbedding_toBinaryOp.t2Space

/-- Identity element `e(t, x) = x` of `InvertibleBinaryOp X`. -/
instance instOne : One (InvertibleBinaryOp X) := ⟨⟨1, 1, mul_one 1, one_mul 1⟩⟩

/-- Composition `(f * g) (t, x) = f (t, g (t, x))` on `InvertibleBinaryOp X`. -/
instance instMul : Mul (InvertibleBinaryOp X) where
  mul f g :=
    { toBinaryOp := f.toBinaryOp * g.toBinaryOp
      invBinaryOp := g.invBinaryOp * f.invBinaryOp
      mul_inv := by rw [mul_assoc, ← mul_assoc g.toBinaryOp, g.mul_inv, one_mul, f.mul_inv]
      inv_mul := by rw [mul_assoc, ← mul_assoc f.invBinaryOp, f.inv_mul, one_mul, g.inv_mul] }

/-- Inversion on `InvertibleBinaryOp X`, swapping `toBinaryOp` and `invBinaryOp`. -/
instance instInv : Inv (InvertibleBinaryOp X) :=
  ⟨fun f ↦ ⟨f.invBinaryOp, f.toBinaryOp, f.inv_mul, f.mul_inv⟩⟩

/-- Definitional formula for `1 : InvertibleBinaryOp X`. -/
theorem one_def : (1 : InvertibleBinaryOp X) = ⟨1, 1, mul_one 1, one_mul 1⟩ := by rfl

/-- Definitional formula for multiplication on `InvertibleBinaryOp X`. -/
theorem mul_def (f g : InvertibleBinaryOp X) :
    f * g =
      { toBinaryOp := f.toBinaryOp * g.toBinaryOp
        invBinaryOp := g.invBinaryOp * f.invBinaryOp
        mul_inv := by rw [mul_assoc, ← mul_assoc g.toBinaryOp, g.mul_inv, one_mul, f.mul_inv]
        inv_mul := by
          rw [mul_assoc, ← mul_assoc f.invBinaryOp, f.inv_mul, one_mul, g.inv_mul] } := by rfl

/-- Definitional formula for inversion on `InvertibleBinaryOp X`. -/
theorem inv_def (f : InvertibleBinaryOp X) :
    f⁻¹ = ⟨f.invBinaryOp, f.toBinaryOp, f.inv_mul, f.mul_inv⟩ := by rfl

@[simp, grind =] theorem toBinaryOp_one : (1 : InvertibleBinaryOp X).toBinaryOp = 1 := by rfl
@[simp, grind =] theorem toBinaryOp_mul (f g : InvertibleBinaryOp X) :
    (f * g).toBinaryOp = f.toBinaryOp * g.toBinaryOp := by rfl
@[simp, grind =] theorem inv_toBinaryOp (f : InvertibleBinaryOp X) :
    (f⁻¹).toBinaryOp = f.invBinaryOp := by rfl
@[simp, grind =] theorem one_apply (t x : X) : (1 : InvertibleBinaryOp X) (t, x) = x := by rfl
@[simp, grind =] theorem mul_apply (f g : InvertibleBinaryOp X) (t x : X) :
    (f * g) (t, x) = f (t, g (t, x)) := by rfl

/-- Group structure on `InvertibleBinaryOp X` (`H_2(X)`). -/
instance instGroup : Group (InvertibleBinaryOp X) where
  mul_assoc f g h := toBinaryOp_injective (mul_assoc f.toBinaryOp g.toBinaryOp h.toBinaryOp)
  one_mul f := toBinaryOp_injective (one_mul f.toBinaryOp)
  mul_one f := toBinaryOp_injective (mul_one f.toBinaryOp)
  inv_mul_cancel f := toBinaryOp_injective f.inv_mul

variable (X) in
/-- Group isomorphism identifying `InvertibleBinaryOp X` with the group of units
`(ContinuousBinaryOp X)ˣ`. -/
def toUnitsMulEquiv : InvertibleBinaryOp X ≃* (ContinuousBinaryOp X)ˣ where
  toFun f := ⟨f.toBinaryOp, f.invBinaryOp, f.mul_inv, f.inv_mul⟩
  invFun u := ⟨u.val, u.inv, u.val_inv, u.inv_val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Underlying-function formula for `InvertibleBinaryOp.toUnitsMulEquiv`. -/
theorem toUnitsMulEquiv_def (f : InvertibleBinaryOp X) :
    toUnitsMulEquiv X f = ⟨f.toBinaryOp, f.invBinaryOp, f.mul_inv, f.inv_mul⟩ := by rfl
@[simp, grind =] theorem val_toUnitsMulEquiv (f : InvertibleBinaryOp X) :
    (toUnitsMulEquiv X f : ContinuousBinaryOp X) = f.toBinaryOp := by rfl
@[simp, grind =] theorem toBinaryOp_toUnitsMulEquiv_symm (u : (ContinuousBinaryOp X)ˣ) :
    ((toUnitsMulEquiv X).symm u).toBinaryOp = (u : ContinuousBinaryOp X) := by rfl

variable (X) in
/-- Forgetful monoid homomorphism `InvertibleBinaryOp X →* ContinuousBinaryOp X`. -/
def toBinaryOpMonoidHom : InvertibleBinaryOp X →* ContinuousBinaryOp X where
  toFun := toBinaryOp
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Underlying-function formula for `InvertibleBinaryOp.toBinaryOpMonoidHom`. -/
theorem toBinaryOpMonoidHom_def :
    (toBinaryOpMonoidHom X : InvertibleBinaryOp X → ContinuousBinaryOp X) = toBinaryOp := by rfl
@[simp, grind =] theorem toBinaryOpMonoidHom_apply (f : InvertibleBinaryOp X) :
    toBinaryOpMonoidHom X f = f.toBinaryOp := by rfl

end GroupAndTopology

section SliceHomeomorph
variable {X : Type*} [TopologicalSpace X]

/-- For an invertible continuous binary operation `f` and any `t : X`, the `t`-slice
`x ↦ f (t, x)` is a self-homeomorphism of `X` with inverse `x ↦ f⁻¹ (t, x)`. -/
def sliceHomeomorph (f : InvertibleBinaryOp X) (t : X) : X ≃ₜ X where
  toFun := f.toBinaryOp.slice t
  invFun := (f⁻¹).toBinaryOp.slice t
  left_inv x := by
    simp only [ContinuousBinaryOp.slice_apply, toBinaryOp_apply]
    change (f⁻¹ * f) (t, x) = x; rw [inv_mul_cancel, one_apply]
  right_inv x := by
    simp only [ContinuousBinaryOp.slice_apply, toBinaryOp_apply]
    change (f * f⁻¹) (t, x) = x; rw [mul_inv_cancel, one_apply]
  continuous_toFun := (f.toBinaryOp.slice t).continuous
  continuous_invFun := ((f⁻¹).toBinaryOp.slice t).continuous

/-- Underlying-function formula for `InvertibleBinaryOp.sliceHomeomorph`. -/
theorem sliceHomeomorph_def (f : InvertibleBinaryOp X) (t : X) :
    (f.sliceHomeomorph t : X → X) = f.toBinaryOp.slice t := by rfl
@[simp, grind =] theorem sliceHomeomorph_apply (f : InvertibleBinaryOp X) (t x : X) :
    f.sliceHomeomorph t x = f (t, x) := by rfl
@[simp, grind =] theorem sliceHomeomorph_symm (f : InvertibleBinaryOp X) (t : X) :
    (f.sliceHomeomorph t).symm = (f⁻¹).sliceHomeomorph t := by ext x; rfl
@[simp, grind =] theorem sliceHomeomorph_toContinuousMap (f : InvertibleBinaryOp X) (t : X) :
    (f.sliceHomeomorph t).toContinuousMap = f.toBinaryOp.slice t := by ext x; simp
@[simp] theorem sliceHomeomorph_one (t : X) :
    (1 : InvertibleBinaryOp X).sliceHomeomorph t = Homeomorph.refl X := by ext x; rfl
@[simp] theorem sliceHomeomorph_mul (f g : InvertibleBinaryOp X) (t : X) :
    (f * g).sliceHomeomorph t = f.sliceHomeomorph t * g.sliceHomeomorph t := by ext x; simp

end SliceHomeomorph

section BoolKleinFourGroup

/-- On the two-point discrete space `Bool`, `InvertibleBinaryOp Bool` is isomorphic to the Klein
four-group `Equiv.Perm Bool × Equiv.Perm Bool` via
`(f.sliceHomeomorph false, f.sliceHomeomorph true)`. -/
def boolMulEquiv : InvertibleBinaryOp Bool ≃* Equiv.Perm Bool × Equiv.Perm Bool where
  toFun f := ((f.sliceHomeomorph false).toEquiv, (f.sliceHomeomorph true).toEquiv)
  invFun p :=
    { toBinaryOp := ⟨⟨fun tx ↦ if tx.1 then p.2 tx.2 else p.1 tx.2, continuous_of_discreteTopology⟩⟩
      invBinaryOp :=
        ⟨⟨fun tx ↦ if tx.1 then p.2.symm tx.2 else p.1.symm tx.2, continuous_of_discreteTopology⟩⟩
      mul_inv := by
        ext t x
        cases t <;> simp
      inv_mul := by
        ext t x
        cases t <;> simp }
  left_inv f := by
    ext t x
    cases t <;> rfl
  right_inv p := by
    ext x <;> rfl
  map_mul' f g := by
    ext x <;> simp

@[simp, grind =]
theorem boolMulEquiv_fst (f : InvertibleBinaryOp Bool) :
    (boolMulEquiv f).1 = (f.sliceHomeomorph false).toEquiv := by
  rfl

@[simp, grind =]
theorem boolMulEquiv_snd (f : InvertibleBinaryOp Bool) :
    (boolMulEquiv f).2 = (f.sliceHomeomorph true).toEquiv := by
  rfl

/-- The group `InvertibleBinaryOp Bool` on a two-point discrete space has order `4`. -/
theorem natCard_bool : Nat.card (InvertibleBinaryOp Bool) = 4 := by
  rw [Nat.card_congr boolMulEquiv.toEquiv, Nat.card_prod, Nat.card_perm, Nat.card_eq_fintype_card]
  decide

end BoolKleinFourGroup

end InvertibleBinaryOp

/-! ### 7. Slicewise homeomorphicity criterion for invertibility -/

namespace ContinuousBinaryOp

/-- If a continuous binary operation `f` on `X` is invertible, then every slice `f.slice t`
(`x ↦ f (t, x)`) is a homeomorphism of `X`. -/
theorem IsInvertible.isHomeomorph_slice {X : Type*} [TopologicalSpace X]
    {f : ContinuousBinaryOp X} (hf : f.IsInvertible) (t : X) :
    IsHomeomorph (f.slice t) := by
  obtain ⟨φ, h₁, h₂⟩ := hf
  exact ((⟨f, φ, h₁, h₂⟩ : InvertibleBinaryOp X).sliceHomeomorph t).isHomeomorph

end ContinuousBinaryOp

namespace InvertibleBinaryOp

section Converse
variable {X : Type*} [TopologicalSpace X] [RegularSpace X] [LocallyCompactSpace X]
  [LocallyConnectedSpace X]

private theorem continuous_invSliceAux (f : ContinuousBinaryOp X)
    (hf : ∀ t : X, IsHomeomorph (f.slice t)) :
    Continuous (fun p : X × X ↦ ((hf p.1).homeomorph).symm p.2) := by
  have hslice_cont : Continuous (fun t : X ↦ (hf t).homeomorph) := by
    change @Continuous X (X ≃ₜ X) _ Homeomorph.bilateralCompactOpen (fun t ↦ (hf t).homeomorph)
    rw [Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_locallyConnected]
    let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.forwardCompactOpen
    rw [Homeomorph.isInducing_toContinuousMap_forwardCompactOpen.continuous_iff]
    have heq : (Homeomorph.toContinuousMap ∘ fun t : X ↦ (hf t).homeomorph) = f.slice := by
      ext t x
      simp
    rw [heq]
    exact f.continuous_slice
  exact ((Homeomorph.continuous_symm_bilateral.comp hslice_cont).comp continuous_fst).eval
    continuous_snd

/-- On a locally compact, locally connected, regular space `X`, any continuous binary operation
`f` whose slices `f.slice t` are all homeomorphisms upgrades to an `InvertibleBinaryOp X` with
pointwise slice inverse `(t, x) ↦ ((hf t).homeomorph).symm x`. -/
noncomputable def ofForallIsHomeomorphSlice (f : ContinuousBinaryOp X)
    (hf : ∀ t : X, IsHomeomorph (f.slice t)) : InvertibleBinaryOp X where
  toBinaryOp := f
  invBinaryOp := ⟨⟨fun p ↦ ((hf p.1).homeomorph).symm p.2, continuous_invSliceAux f hf⟩⟩
  mul_inv := by
    ext t x
    exact ((hf t).homeomorph).apply_symm_apply x
  inv_mul := by
    ext t x
    exact ((hf t).homeomorph).symm_apply_apply x

@[simp, grind =] theorem toBinaryOp_ofForallIsHomeomorphSlice (f : ContinuousBinaryOp X)
    (hf : ∀ t : X, IsHomeomorph (f.slice t)) :
    (ofForallIsHomeomorphSlice f hf).toBinaryOp = f := by rfl
@[simp, grind =] theorem ofForallIsHomeomorphSlice_apply (f : ContinuousBinaryOp X)
    (hf : ∀ t : X, IsHomeomorph (f.slice t)) (t x : X) :
    ofForallIsHomeomorphSlice f hf (t, x) = f (t, x) := by rfl
@[simp, grind =] theorem ofForallIsHomeomorphSlice_inv_apply (f : ContinuousBinaryOp X)
    (hf : ∀ t : X, IsHomeomorph (f.slice t)) (t x : X) :
    (ofForallIsHomeomorphSlice f hf)⁻¹ (t, x) = ((hf t).homeomorph).symm x := by rfl
@[simp] theorem sliceHomeomorph_ofForallIsHomeomorphSlice (f : ContinuousBinaryOp X)
    (hf : ∀ t : X, IsHomeomorph (f.slice t)) (t : X) :
    (ofForallIsHomeomorphSlice f hf).sliceHomeomorph t = (hf t).homeomorph := by ext x; rfl

end Converse

end InvertibleBinaryOp

namespace ContinuousBinaryOp

section RegularConverse
variable {X : Type*} [TopologicalSpace X] [RegularSpace X] [LocallyCompactSpace X]
  [LocallyConnectedSpace X]

/-- On a locally compact, locally connected, regular space `X`, a continuous binary operation `f`
whose slices `f.slice t` are all homeomorphisms is invertible. -/
theorem isInvertible_of_forall_isHomeomorph_slice_of_regularSpace
    {f : ContinuousBinaryOp X} (hf : ∀ t : X, IsHomeomorph (f.slice t)) :
    f.IsInvertible :=
  (InvertibleBinaryOp.ofForallIsHomeomorphSlice f hf).isInvertible_toBinaryOp

/-- On a locally compact, locally connected, regular space `X`, a continuous binary operation `f`
is invertible if and only if every slice `f.slice t` is a homeomorphism. -/
theorem isInvertible_iff_forall_isHomeomorph_slice_of_regularSpace {f : ContinuousBinaryOp X} :
    f.IsInvertible ↔ ∀ t : X, IsHomeomorph (f.slice t) :=
  ⟨fun hf t ↦ hf.isHomeomorph_slice t, isInvertible_of_forall_isHomeomorph_slice_of_regularSpace⟩

end RegularConverse

section HausdorffConverse
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [LocallyConnectedSpace X]

/-- On a locally compact, locally connected, Hausdorff space `X`, if every slice `f.slice t` of a
continuous binary operation `f` is a homeomorphism, then `f` has a mutually inverse continuous
binary operation `φ` defined pointwise by `φ (t, x) = ((hf t).homeomorph).symm x`. -/
theorem exists_areMutuallyInverse_of_forall_isHomeomorph_slice
    {f : ContinuousBinaryOp X} (hf : ∀ t : X, IsHomeomorph (f.slice t)) :
    ∃ φ : ContinuousBinaryOp X,
      f.AreMutuallyInverse φ ∧ ∀ t x : X, φ (t, x) = ((hf t).homeomorph).symm x := by
  let F := InvertibleBinaryOp.ofForallIsHomeomorphSlice f hf
  exact ⟨(F⁻¹).toBinaryOp, ⟨F.mul_inv, F.inv_mul⟩, fun t x ↦ by rfl⟩

/-- On a locally compact, locally connected, Hausdorff space `X`, if every slice `f.slice t` of a
continuous binary operation `f` is a homeomorphism, then `f` is invertible. -/
theorem isInvertible_of_forall_isHomeomorph_slice
    {f : ContinuousBinaryOp X} (hf : ∀ t : X, IsHomeomorph (f.slice t)) :
    f.IsInvertible :=
  isInvertible_of_forall_isHomeomorph_slice_of_regularSpace hf

/-- On a locally compact, locally connected, Hausdorff space `X`, a continuous binary operation `f`
is invertible if and only if every slice `f.slice t` is a homeomorphism. -/
theorem isInvertible_iff_forall_isHomeomorph_slice {f : ContinuousBinaryOp X} :
    f.IsInvertible ↔ ∀ t : X, IsHomeomorph (f.slice t) :=
  isInvertible_iff_forall_isHomeomorph_slice_of_regularSpace

end HausdorffConverse

end ContinuousBinaryOp

end Papers.arxiv_2307_06256
