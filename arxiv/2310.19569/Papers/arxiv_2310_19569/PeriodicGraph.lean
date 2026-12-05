/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Inoue, Yusuke Nakamura, "Ehrhart
   theory on periodic graphs II: Stratified Ehrhart ring theory", arXiv:2310.19569,
   https://arxiv.org/abs/2310.19569, DOI: https://doi.org/10.5802/alco.445. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Papers.arxiv_2310_19569.GraphWalks

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Periodic Graphs, Real Lattice Extensions, Homology Realizations, and Growth Series

Develops the real scalar extension `LatticeReal L = ℝ ⊗[ℤ] L` and rational span `ratSpan L` of an
abelian group `L` equipped with the real module topology, `n`-dimensional periodic weighted
directed multigraphs (`WeightedDirectedGraph.IsPeriodicGraph`) and their finite quotient graphs
(`quotientGraph`), unique lifting of walks (`existsUnique_lift_walk`, `liftWalk`), periodic
realizations (`IsPeriodicRealization`) and the realization-independent first homology displacement
homomorphism (`homologyMap`), and metric balls, spheres, growth sequences, and generating series
(`ball`, `sphere`, `cumulativeGrowth`, `growthSeq`, `growthSeries`, `cumulativeGrowthSeries`).

## Main declarations

- `LatticeReal`, `LatticeReal.toTensorEquiv`, `LatticeReal.coeLattice`,
  `LatticeReal.coeLattice_injective`, `LatticeReal.ratSpan`, `LatticeReal.ratTensorEquivRatSpan`,
  `LatticeReal.finrank_eq`, `LatticeReal.basisCoordCLE`
- `WeightedDirectedGraph.IsPeriodicGraph`, `WeightedDirectedGraph.QuotVertex`,
  `WeightedDirectedGraph.QuotEdge`, `WeightedDirectedGraph.quotientGraph`,
  `WeightedDirectedGraph.maxEdgeWeight`, `WeightedDirectedGraph.orbitSub`,
  `WeightedDirectedGraph.Walk.toQuotient`, `WeightedDirectedGraph.Walk.vec`,
  `WeightedDirectedGraph.existsUnique_lift_walk`, `WeightedDirectedGraph.liftWalk`,
  `WeightedDirectedGraph.IsStronglyConnected.quotientGraph`
- `WeightedDirectedGraph.IsPeriodicRealization`, `WeightedDirectedGraph.chainRealizationMap`,
  `WeightedDirectedGraph.exists_isPeriodicRealization_eq_zero`,
  `WeightedDirectedGraph.walkVec_eq_coeLattice_vec`, `WeightedDirectedGraph.homologyMap`,
  `WeightedDirectedGraph.cycleDisplacement`,
  `WeightedDirectedGraph.tgt_eq_homologyMap_vadd_of_toChain_add`
- `WeightedDirectedGraph.ball`, `WeightedDirectedGraph.sphere`,
  `WeightedDirectedGraph.finite_ball`, `WeightedDirectedGraph.finite_sphere`,
  `WeightedDirectedGraph.cumulativeGrowth`, `WeightedDirectedGraph.growthSeq`,
  `WeightedDirectedGraph.growthSeries`, `WeightedDirectedGraph.cumulativeGrowthSeries`

## Source correspondence

- `bound_v12.tex` Section 3.2, `\label{defi:pg}` (lines 438–459), `\label{defi:peri}`(1)–(4)
  (lines 460–486), `\label{defi:pr}`(1)–(3) (lines 488–521), `\label{rmk:finmap}` (lines 523–526),
  `\label{lem:bunkai}`(3) (lines 560–563), and Section 3.4 Remark 3.11 (`L_ℚ`, line 654).
- `bound_v12.tex` Section 3.3 (`\label{subsection:CS}`, lines 566–582).
-/

@[expose] public section

namespace Papers.arxiv_2310_19569

open scoped BigOperators TensorProduct
open Finset Polynomial

/-! ### Real Scalar Extension `LatticeReal L` and Rational Span `ratSpan L` -/

/-- Basis-free real scalar extension `L_ℝ = ℝ ⊗[ℤ] L` equipped with the real module topology. -/
def LatticeReal (L : Type*) [AddCommGroup L] : Type _ := ℝ ⊗[ℤ] L

namespace LatticeReal

section Basic
variable (L : Type*) [AddCommGroup L]
instance instAddCommGroup : AddCommGroup (LatticeReal L) :=
  inferInstanceAs (AddCommGroup (ℝ ⊗[ℤ] L))
noncomputable instance instModuleReal : Module ℝ (LatticeReal L) :=
  inferInstanceAs (Module ℝ (ℝ ⊗[ℤ] L))
noncomputable instance instModuleRat : Module ℚ (LatticeReal L) :=
  inferInstanceAs (Module ℚ (ℝ ⊗[ℤ] L))
instance instIsScalarTowerRatReal : IsScalarTower ℚ ℝ (LatticeReal L) :=
  inferInstanceAs (IsScalarTower ℚ ℝ (ℝ ⊗[ℤ] L))
instance instTopologicalSpace : TopologicalSpace (LatticeReal L) := moduleTopology ℝ (ℝ ⊗[ℤ] L)
instance instIsModuleTopology : IsModuleTopology ℝ (LatticeReal L) := ⟨rfl⟩
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (LatticeReal L) :=
  IsModuleTopology.isTopologicalAddGroup ℝ (LatticeReal L)
instance instContinuousAdd : ContinuousAdd (LatticeReal L) := inferInstance
instance instContinuousNeg : ContinuousNeg (LatticeReal L) := inferInstance
instance instContinuousSMulReal : ContinuousSMul ℝ (LatticeReal L) := inferInstance
/-- Canonical `ℝ`-linear equivalence `LatticeReal L ≃ₗ[ℝ] (ℝ ⊗[ℤ] L)`. -/
noncomputable def toTensorEquiv : LatticeReal L ≃ₗ[ℝ] (ℝ ⊗[ℤ] L) := LinearEquiv.refl ℝ (ℝ ⊗[ℤ] L)
/-- Canonical additive group homomorphism `L →+ LatticeReal L` sending `u ↦ 1 ⊗ₜ[ℤ] u`. -/
noncomputable def coeLattice : L →+ LatticeReal L :=
  ⟨⟨fun u ↦ (1 : ℝ) ⊗ₜ[ℤ] u, TensorProduct.tmul_zero _ _⟩, TensorProduct.tmul_add _⟩
noncomputable instance instAddAction : AddAction L (LatticeReal L) where
  vadd u z := coeLattice L u + z
  zero_vadd z := by change coeLattice L 0 + z = z; rw [map_zero, zero_add]
  add_vadd u v z := by
    change coeLattice L (u + v) + z = coeLattice L u + (coeLattice L v + z); rw [map_add, add_assoc]
/-- Rational subspace `L_ℚ ⊆ L_ℝ`, defined as the `ℚ`-linear span of `Set.range (coeLattice L)`. -/
noncomputable def ratSpan : Submodule ℚ (LatticeReal L) :=
  Submodule.span ℚ (Set.range (coeLattice L))
theorem ratSpan_def : ratSpan L = Submodule.span ℚ (Set.range (coeLattice L)) := rfl
end Basic
section BasicAPI
variable {L : Type*} [AddCommGroup L]
@[simp] theorem toTensorEquiv_symm_apply_coeLattice (u : L) :
    (toTensorEquiv L).symm ((1 : ℝ) ⊗ₜ[ℤ] u) = coeLattice L u := rfl
@[simp] theorem toTensorEquiv_coeLattice (u : L) :
    toTensorEquiv L (coeLattice L u) = (1 : ℝ) ⊗ₜ[ℤ] u := rfl
theorem vadd_def (u : L) (z : LatticeReal L) : u +ᵥ z = coeLattice L u + z := rfl
@[simp] theorem vadd_zero (u : L) : u +ᵥ (0 : LatticeReal L) = coeLattice L u := add_zero _
@[simp] theorem vadd_sub_vadd (u : L) (z₁ z₂ : LatticeReal L) :
    (u +ᵥ z₁) - (u +ᵥ z₂) = z₁ - z₂ := add_sub_add_left_eq_sub z₁ z₂ (coeLattice L u)
@[simp] theorem vadd_sub_self (u : L) (z : LatticeReal L) :
    (u +ᵥ z) - z = coeLattice L u := add_sub_cancel_right (coeLattice L u) z
theorem sub_vadd_eq_sub_sub (u : L) (z₁ z₂ : LatticeReal L) :
    z₁ - (u +ᵥ z₂) = (z₁ - z₂) - coeLattice L u := by rw [vadd_def]; abel
/-- When `L` is a free `ℤ`-module, `coeLattice L : L →+ LatticeReal L` is injective. -/
theorem coeLattice_injective [Module.Free ℤ L] : Function.Injective (coeLattice L) := by
  let b := Module.Free.chooseBasis ℤ L; intro u v huv; apply b.repr.injective; ext i
  have hrepr := congrArg (fun x ↦ ((b.baseChange ℝ).repr (toTensorEquiv L x)) i) huv
  simpa [toTensorEquiv_coeLattice, Module.Basis.baseChange_repr_tmul, zsmul_one] using hrepr
@[simp] theorem coeLattice_inj [Module.Free ℤ L] {u v : L} :
    coeLattice L u = coeLattice L v ↔ u = v := (coeLattice_injective (L := L)).eq_iff
@[simp] theorem vadd_eq_self_iff [Module.Free ℤ L] {u : L} {z : LatticeReal L} :
    u +ᵥ z = z ↔ u = 0 := by rw [vadd_def, add_eq_right, ← map_zero (coeLattice L), coeLattice_inj]
@[simp] theorem coeLattice_mem_ratSpan (u : L) : coeLattice L u ∈ ratSpan L :=
  Submodule.subset_span ⟨u, rfl⟩
/-- Closure of `ratSpan L` under real scalar multiplication by rational numbers `(q : ℝ)`. -/
theorem ratCast_smul_mem_ratSpan (q : ℚ) {z : LatticeReal L} (hz : z ∈ ratSpan L) :
    (q : ℝ) • z ∈ ratSpan L := by
  rw [show (q : ℝ) • z = q • z from algebraMap_smul ℝ q z]; exact (ratSpan L).smul_mem q hz
/-- Closure of `ratSpan L` under `ℚ`-linear combinations in `LatticeReal L`. -/
theorem sum_ratCast_smul_mem_ratSpan {ι : Type*} (s : Finset ι) (c : ι → ℚ)
    (v : ι → LatticeReal L) (hv : ∀ i ∈ s, v i ∈ ratSpan L) :
    (∑ i ∈ s, (c i : ℝ) • v i) ∈ ratSpan L :=
  (ratSpan L).sum_mem fun i hi ↦ ratCast_smul_mem_ratSpan (c i) (hv i hi)
/-- Closure of `ratSpan L` under division by natural numbers via real scalar multiplication. -/
theorem inv_natCast_smul_mem_ratSpan (k : ℕ) {z : LatticeReal L} (hz : z ∈ ratSpan L) :
    ((k : ℝ)⁻¹) • z ∈ ratSpan L := by
  simpa [Rat.cast_inv, Rat.cast_natCast] using ratCast_smul_mem_ratSpan ((k : ℚ)⁻¹) hz
/-- If a positive natural multiple `k • w` lies in `ratSpan L`, then `w` lies in `ratSpan L`. -/
theorem mem_ratSpan_of_nsmul_mem {k : ℕ} (hk : 0 < k) {w : LatticeReal L}
    (hw : k • w ∈ ratSpan L) : w ∈ ratSpan L := by
  have h1 : ((k : ℝ)⁻¹) • ((k : ℝ) • w) ∈ ratSpan L :=
    Nat.cast_smul_eq_nsmul ℝ k w ▸ inv_natCast_smul_mem_ratSpan k hw
  rwa [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hk.ne')] at h1
@[simp] theorem vadd_mem_ratSpan_iff (u : L) {z : LatticeReal L} :
    u +ᵥ z ∈ ratSpan L ↔ z ∈ ratSpan L := by
  rw [vadd_def]; exact (ratSpan L).add_mem_iff_right (coeLattice_mem_ratSpan u)
end BasicAPI
section FreeAndFiniteRank
variable (L : Type*) [AddCommGroup L] [Module.Free ℤ L]
/-- Canonical `ℚ`-linear equivalence `(ℚ ⊗[ℤ] L) ≃ₗ[ℚ] LatticeReal.ratSpan L` for free `L`. -/
noncomputable def ratTensorEquivRatSpan : (ℚ ⊗[ℤ] L) ≃ₗ[ℚ] ratSpan L :=
  LinearEquiv.ofBijective
    ((LinearMap.liftBaseChange ℚ (coeLattice L).toIntLinearMap).codRestrict (ratSpan L) fun x ↦ by
      have hmem : LinearMap.liftBaseChange ℚ (coeLattice L).toIntLinearMap x ∈
          LinearMap.range (LinearMap.liftBaseChange ℚ (coeLattice L).toIntLinearMap) := ⟨x, rfl⟩
      rwa [LinearMap.range_liftBaseChange] at hmem)
    ⟨fun x y hxy ↦ by
      have hinj : Function.Injective
          (LinearMap.liftBaseChange ℚ (coeLattice L).toIntLinearMap) := by
        let b := Module.Free.chooseBasis ℤ L; rw [LinearMap.liftBaseChange_injective_iff _ b]
        have hR : LinearIndependent ℝ ((coeLattice L).toIntLinearMap ∘ b) := by
          rw [show ((coeLattice L).toIntLinearMap ∘ b) =
              (toTensorEquiv L).symm ∘ (b.baseChange ℝ) by ext i; simp]
          exact (b.baseChange ℝ).linearIndependent.map'
            (toTensorEquiv L).symm.toLinearMap (LinearEquiv.ker _)
        exact hR.restrict_scalars' ℚ
      exact hinj (congrArg Subtype.val hxy),
     fun ⟨z, hz⟩ ↦ by
      have hmem : z ∈ LinearMap.range
          (LinearMap.liftBaseChange ℚ (coeLattice L).toIntLinearMap) := by
        rwa [LinearMap.range_liftBaseChange]
      obtain ⟨x, rfl⟩ := hmem; exact ⟨x, rfl⟩⟩
@[simp] theorem coe_ratTensorEquivRatSpan_tmul (q : ℚ) (u : L) :
    ((ratTensorEquivRatSpan L (q ⊗ₜ[ℤ] u)) : LatticeReal L) = q • coeLattice L u := rfl
@[simp] theorem ratTensorEquivRatSpan_symm_coeLattice (u : L) :
    (ratTensorEquivRatSpan L).symm ⟨coeLattice L u, coeLattice_mem_ratSpan u⟩ =
      (1 : ℚ) ⊗ₜ[ℤ] u := by apply (ratTensorEquivRatSpan L).injective; ext; simp
/-- The real dimension of `LatticeReal L` equals the `ℤ`-rank of `L`. -/
theorem finrank_eq : Module.finrank ℝ (LatticeReal L) = Module.finrank ℤ L :=
  (LinearEquiv.finrank_eq (toTensorEquiv L)).trans Module.finrank_baseChange
/-- When `L` is a finite free `ℤ`-module, `LatticeReal L` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalReal [Module.Finite ℤ L] : FiniteDimensional ℝ (LatticeReal L) := by
  let b := Module.Free.chooseBasis ℤ L
  have : Finite (Module.Free.ChooseBasisIndex ℤ L) := Module.Finite.finite_basis b
  exact Module.Finite.equiv (b.baseChange ℝ).equivFun.symm |>.equiv (toTensorEquiv L).symm
/-- When `L` is a finite free `ℤ`-module, `LatticeReal L` is Hausdorff (`T2Space`). -/
instance instT2Space [Module.Finite ℤ L] : T2Space (LatticeReal L) := by
  let b := Module.Free.chooseBasis ℤ L
  have : Finite (Module.Free.ChooseBasisIndex ℤ L) := Module.Finite.finite_basis b
  let φ : LatticeReal L →ₗ[ℝ] (Module.Free.ChooseBasisIndex ℤ L → ℝ) :=
    (b.baseChange ℝ).equivFun.toLinearMap.comp (toTensorEquiv L).toLinearMap
  exact T2Space.of_injective_continuous
    ((b.baseChange ℝ).equivFun.injective.comp (toTensorEquiv L).injective)
    (IsModuleTopology.continuous_of_linearMap φ)
end FreeAndFiniteRank
section BasisCoords
variable {L : Type*} [AddCommGroup L] {n : ℕ} (b : Module.Basis (Fin n) ℤ L)
/-- Continuous `ℝ`-linear equivalence `LatticeReal L ≃L[ℝ] EuclideanSpace ℝ (Fin n)` induced by
`b : Module.Basis (Fin n) ℤ L`. -/
noncomputable def basisCoordCLE : LatticeReal L ≃L[ℝ] EuclideanSpace ℝ (Fin n) := by
  let eLin : LatticeReal L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (toTensorEquiv L).trans <|
    (b.baseChange ℝ).equivFun.trans (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv
  have : IsModuleTopology ℝ (EuclideanSpace ℝ (Fin n)) :=
    IsModuleTopology.iso (EuclideanSpace.equiv (Fin n) ℝ).symm
  exact ⟨eLin, IsModuleTopology.continuous_of_linearMap eLin.toLinearMap,
    IsModuleTopology.continuous_of_linearMap eLin.symm.toLinearMap⟩
@[simp] theorem basisCoordCLE_coeLattice_apply (u : L) (i : Fin n) :
    basisCoordCLE b (coeLattice L u) i = (b.repr u i : ℝ) := by
  change (b.baseChange ℝ).equivFun ((1 : ℝ) ⊗ₜ[ℤ] u) i = (b.repr u i : ℝ)
  rw [Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul, zsmul_one]
/-- Under `basisCoordCLE b`, each `coeLattice L (b i)` maps to `EuclideanSpace.single i 1`. -/
@[simp] theorem basisCoordCLE_coeLattice_basis (i : Fin n) :
    basisCoordCLE b (coeLattice L (b i)) = EuclideanSpace.single i 1 := by
  ext j; rw [basisCoordCLE_coeLattice_apply, PiLp.single_apply, b.repr_self, Finsupp.single_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]
/-- Under `basisCoordCLE b`, `z ∈ Set.range (coeLattice L)` iff all coordinates are integers. -/
theorem mem_range_coeLattice_iff_basisCoordCLE (z : LatticeReal L) :
    z ∈ Set.range (coeLattice L) ↔ ∀ i : Fin n, ∃ k : ℤ, basisCoordCLE b z i = (k : ℝ) := by
  refine ⟨fun ⟨u, hu⟩ i ↦ ⟨b.repr u i, hu ▸ basisCoordCLE_coeLattice_apply b u i⟩, fun hz ↦ ?_⟩
  choose k hk using hz; refine ⟨∑ i : Fin n, k i • b i, (basisCoordCLE b).injective ?_⟩
  ext j; rw [hk j, map_sum]; simp [Pi.single_apply, zsmul_eq_mul]
/-- `basisCoordCLE b` maps `Set.range (coeLattice L)` onto the standard integer lattice. -/
theorem image_range_coeLattice_basisCoordCLE : basisCoordCLE b '' Set.range (coeLattice L) =
    {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ∃ k : ℤ, x i = (k : ℝ)} := by
  ext x; refine ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ (mem_range_coeLattice_iff_basisCoordCLE b z).mp hz,
    fun hx ↦ ⟨(basisCoordCLE b).symm x, ?_, (basisCoordCLE b).apply_symm_apply x⟩⟩
  rw [mem_range_coeLattice_iff_basisCoordCLE b]; simpa using hx
/-- Under `basisCoordCLE b`, `z ∈ ratSpan L` iff all Euclidean coordinates are rational. -/
theorem mem_ratSpan_iff_basisCoordCLE (z : LatticeReal L) :
    z ∈ ratSpan L ↔ ∀ i : Fin n, ∃ q : ℚ, basisCoordCLE b z i = (q : ℝ) := by
  constructor
  · intro hz; induction hz using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨u, rfl⟩; exact fun i ↦ ⟨(b.repr u i : ℚ), by simp⟩
    | zero => exact fun _ ↦ ⟨0, by simp⟩
    | add _ _ _ _ ihx ihy =>
      intro i; obtain ⟨qx, hqx⟩ := ihx i; obtain ⟨qy, hqy⟩ := ihy i
      exact ⟨qx + qy, by simp [hqx, hqy]⟩
    | smul c x _ ihx =>
      intro i; obtain ⟨qx, hqx⟩ := ihx i; refine ⟨c * qx, ?_⟩
      have hsmul : basisCoordCLE b (c • x) = (c : ℝ) • basisCoordCLE b x := by
        rw [← algebraMap_smul ℝ c x, (basisCoordCLE b).map_smul]; rfl
      simp [hsmul, hqx]
  · intro hz; choose q hq using hz
    have heq : z = ∑ i : Fin n, (q i : ℝ) • coeLattice L (b i) := by
      apply (basisCoordCLE b).injective; ext j; rw [hq j, map_sum]; simp [Pi.single_apply]
    rw [heq]; exact sum_ratCast_smul_mem_ratSpan Finset.univ q
      (fun i ↦ coeLattice L (b i)) fun i _ ↦ coeLattice_mem_ratSpan (b i)
/-- `basisCoordCLE b` maps `(ratSpan L : Set (LatticeReal L))` onto the rational points. -/
theorem image_ratSpan_basisCoordCLE : basisCoordCLE b '' (ratSpan L : Set (LatticeReal L)) =
    {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ∃ q : ℚ, x i = (q : ℝ)} := by
  ext x; refine ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ (mem_ratSpan_iff_basisCoordCLE b z).mp hz,
    fun hx ↦ ⟨(basisCoordCLE b).symm x, ?_, (basisCoordCLE b).apply_symm_apply x⟩⟩
  rw [SetLike.mem_coe, mem_ratSpan_iff_basisCoordCLE b]; simpa using hx
end BasisCoords
end LatticeReal

/-! ### Periodic Graphs, Quotient Graph `Γ / L`, Walk Actions, and Orbit Differences -/

namespace WeightedDirectedGraph

/-- An `n`-dimensional periodic weighted directed multigraph `(Γ, L)` consists of a free finite
`ℤ`-module `L` of rank `n > 0` acting freely on vertices `V` and edges `E` with finite orbit
quotients `V / L` and `E / L`, preserving edge sources, targets, and weights. -/
class IsPeriodicGraph (L : Type*) {V E : Type*} [AddCommGroup L] [AddAction L V] [AddAction L E]
    (G : WeightedDirectedGraph V E) (n : outParam ℕ) : Prop where
  /-- Positivity `n > 0` of the periodicity dimension. -/
  pos_dim : 0 < n
  /-- Freeness of the translation lattice `L` over `ℤ`. -/
  free_lattice : Module.Free ℤ L
  /-- Finite generation of the translation lattice `L` over `ℤ`. -/
  finite_lattice : Module.Finite ℤ L
  /-- Rank `finrank ℤ L = n` of the translation lattice `L`. -/
  finrank_lattice : Module.finrank ℤ L = n
  /-- Freeness of the `L`-action on vertices `V`. -/
  free_vadd_vertex : ∀ (u : L) (x : V), u +ᵥ x = x → u = 0
  /-- Freeness of the `L`-action on edges `E`. -/
  free_vadd_edge : ∀ (u : L) (e : E), u +ᵥ e = e → u = 0
  /-- Finiteness of the vertex quotient `V / L`. -/
  finite_quotient_vertex : Finite (Quotient (AddAction.orbitRel L V))
  /-- Finiteness of the edge quotient `E / L`. -/
  finite_quotient_edge : Finite (Quotient (AddAction.orbitRel L E))
  /-- Equivariance of `src` under `L`-translation. -/
  src_vadd : ∀ (u : L) (e : E), G.src (u +ᵥ e) = u +ᵥ G.src e
  /-- Equivariance of `tgt` under `L`-translation. -/
  tgt_vadd : ∀ (u : L) (e : E), G.tgt (u +ᵥ e) = u +ᵥ G.tgt e
  /-- Invariance of positive integer edge weights under `L`-translation. -/
  weight_vadd : ∀ (u : L) (e : E), G.weight (u +ᵥ e) = G.weight e
/-- Orbit quotient `V / L` of vertices under the additive action of `L`. -/
abbrev QuotVertex (L V : Type*) [AddCommGroup L] [AddAction L V] :=
  Quotient (AddAction.orbitRel L V)
/-- Orbit quotient `E / L` of edges under the additive action of `L`. -/
abbrev QuotEdge (L E : Type*) [AddCommGroup L] [AddAction L E] := Quotient (AddAction.orbitRel L E)
/-- Quotient projection `x ↦ \overline{x}` from `V` to `QuotVertex L V`. -/
def quotVertexMk (L : Type*) {V : Type*} [AddCommGroup L] [AddAction L V] (x : V) :
    QuotVertex L V := Quotient.mk (AddAction.orbitRel L V) x
/-- Quotient projection `e ↦ \overline{e}` from `E` to `QuotEdge L E`. -/
def quotEdgeMk (L : Type*) {E : Type*} [AddCommGroup L] [AddAction L E] (e : E) :
    QuotEdge L E := Quotient.mk (AddAction.orbitRel L E) e
section QuotientMkAPI
variable (L : Type*) {V E : Type*} [AddCommGroup L] [AddAction L V] [AddAction L E]
theorem quotVertexMk_def (x : V) : quotVertexMk L x = Quotient.mk (AddAction.orbitRel L V) x := rfl
theorem quotEdgeMk_def (e : E) : quotEdgeMk L e = Quotient.mk (AddAction.orbitRel L E) e := rfl
theorem quotVertexMk_surjective : Function.Surjective (quotVertexMk L (V := V)) :=
  Quotient.mk_surjective
theorem quotEdgeMk_surjective : Function.Surjective (quotEdgeMk L (E := E)) :=
  Quotient.mk_surjective
@[simp] theorem quotVertexMk_vadd (u : L) (x : V) :
    quotVertexMk L (u +ᵥ x) = quotVertexMk L x := Quotient.sound ⟨u, rfl⟩
@[simp] theorem quotEdgeMk_vadd (u : L) (e : E) :
    quotEdgeMk L (u +ᵥ e) = quotEdgeMk L e := Quotient.sound ⟨u, rfl⟩
theorem quotVertexMk_eq_iff {x y : V} :
    quotVertexMk L x = quotVertexMk L y ↔ ∃ u : L, u +ᵥ x = y := by
  rw [quotVertexMk_def, quotVertexMk_def, Quotient.eq]
  change (∃ u : L, u +ᵥ y = x) ↔ ∃ u : L, u +ᵥ x = y
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨-u, by rw [← hu, neg_vadd_vadd]⟩,
    fun ⟨u, hu⟩ ↦ ⟨-u, by rw [← hu, neg_vadd_vadd]⟩⟩
theorem quotEdgeMk_eq_iff {e₁ e₂ : E} :
    quotEdgeMk L e₁ = quotEdgeMk L e₂ ↔ ∃ u : L, u +ᵥ e₁ = e₂ := by
  rw [quotEdgeMk_def, quotEdgeMk_def, Quotient.eq]
  change (∃ u : L, u +ᵥ e₂ = e₁) ↔ ∃ u : L, u +ᵥ e₁ = e₂
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨-u, by rw [← hu, neg_vadd_vadd]⟩,
    fun ⟨u, hu⟩ ↦ ⟨-u, by rw [← hu, neg_vadd_vadd]⟩⟩
end QuotientMkAPI
section QuotientGraph
variable {V E : Type*} (G : WeightedDirectedGraph V E)

@[simp] theorem edgeWeight_vadd {L : Type*} [AddCommGroup L] [AddAction L V] [AddAction L E]
    {n : ℕ} [hG : G.IsPeriodicGraph L n] (u : L) (e : E) :
    G.edgeWeight (u +ᵥ e) = G.edgeWeight e := by rw [edgeWeight_def, edgeWeight_def, hG.weight_vadd]

/-- Quotient weighted directed multigraph `Γ / L` on vertex set `V / L` and edge set `E / L`. -/
def quotientGraph (L : Type*) [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ}
    [hG : G.IsPeriodicGraph L n] : WeightedDirectedGraph (QuotVertex L V) (QuotEdge L E) where
  src := Quotient.lift (fun e ↦ quotVertexMk L (G.src e)) fun _ _ ⟨u, hu⟩ ↦ by
    rw [← hu, hG.src_vadd, quotVertexMk_vadd]
  tgt := Quotient.lift (fun e ↦ quotVertexMk L (G.tgt e)) fun _ _ ⟨u, hu⟩ ↦ by
    rw [← hu, hG.tgt_vadd, quotVertexMk_vadd]
  weight := Quotient.lift G.weight fun _ _ ⟨u, hu⟩ ↦ by rw [← hu, hG.weight_vadd]

/-- Maximum edge weight `W = max {w(e) | e ∈ E_Γ}` of a periodic graph (`0` when `E` is empty). -/
noncomputable def maxEdgeWeight (L : Type*) [AddCommGroup L] [AddAction L V] [AddAction L E]
    {n : ℕ} [hG : G.IsPeriodicGraph L n] : ℕ := by
  classical
  let _ : Finite (QuotEdge L E) := hG.finite_quotient_edge
  let _ : Fintype (QuotEdge L E) := Fintype.ofFinite (QuotEdge L E)
  exact Finset.univ.sup fun qe ↦ (G.quotientGraph L).edgeWeight qe

section QuotientGraphAPI
variable {L : Type*} [AddCommGroup L] [AddAction L V] [AddAction L E]
  {n : ℕ} [hG : G.IsPeriodicGraph L n]
@[simp] theorem quotientGraph_src (e : E) :
    (G.quotientGraph L).src (quotEdgeMk L e) = quotVertexMk L (G.src e) := rfl
@[simp] theorem quotientGraph_tgt (e : E) :
    (G.quotientGraph L).tgt (quotEdgeMk L e) = quotVertexMk L (G.tgt e) := rfl
@[simp] theorem quotientGraph_weight (e : E) :
    (G.quotientGraph L).weight (quotEdgeMk L e) = G.weight e := rfl
@[simp] theorem quotientGraph_edgeWeight (e : E) :
    (G.quotientGraph L).edgeWeight (quotEdgeMk L e) = G.edgeWeight e := rfl
/-- Every edge of a periodic graph has weight at most `G.maxEdgeWeight L`. -/
theorem edgeWeight_le_maxEdgeWeight (e : E) : G.edgeWeight e ≤ G.maxEdgeWeight L := by
  classical dsimp only [maxEdgeWeight]
  let _ := hG.finite_quotient_edge; let _ := Fintype.ofFinite (QuotEdge L E)
  simpa using Finset.le_sup (f := fun qe ↦ (G.quotientGraph L).edgeWeight qe)
    (Finset.mem_univ (quotEdgeMk L e))
@[simp] theorem maxEdgeWeight_eq_zero_of_isEmpty [IsEmpty E] : G.maxEdgeWeight L = 0 := by
  classical dsimp only [maxEdgeWeight]
  let _ := hG.finite_quotient_edge; let _ := Fintype.ofFinite (QuotEdge L E)
  have : IsEmpty (QuotEdge L E) := ⟨fun qe ↦ Quotient.inductionOn qe fun e ↦ IsEmpty.elim ‹_› e⟩
  simp
/-- When `E` is nonempty, `G.maxEdgeWeight L` is attained by some edge of `G`. -/
theorem exists_edgeWeight_eq_maxEdgeWeight [Nonempty E] :
    ∃ e : E, G.edgeWeight e = G.maxEdgeWeight L := by
  classical dsimp only [maxEdgeWeight]
  let _ := hG.finite_quotient_edge; let _ := Fintype.ofFinite (QuotEdge L E)
  obtain ⟨e₀⟩ := ‹Nonempty E›
  obtain ⟨qe, _, hqe⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨quotEdgeMk L e₀, Finset.mem_univ _⟩
    (fun q ↦ (G.quotientGraph L).edgeWeight q)
  obtain ⟨e, rfl⟩ := quotEdgeMk_surjective L qe; exact ⟨e, hqe.symm⟩
end QuotientGraphAPI
end QuotientGraph

/-! ### `L`-Action on `G.Walk`, Distance Translation Invariance, and Quotient Walk Projection -/

section WalkAction
variable {L V E : Type*} [AddCommGroup L] [AddAction L V] [AddAction L E]
  {G : WeightedDirectedGraph V E} {n : ℕ} [hG : G.IsPeriodicGraph L n]
/-- Additive action of `L` on `G.Walk` translating starting vertices and traversed edges. -/
instance instAddActionWalk : AddAction L G.Walk where
  vadd u p := p.map (u +ᵥ ·) (u +ᵥ ·) (fun e ↦ hG.src_vadd u e) (fun e ↦ hG.tgt_vadd u e)
  zero_vadd p := Walk.ext (zero_vadd L p.start) <| by
    change p.edges.map ((0 : L) +ᵥ ·) = p.edges
    rw [show ((0 : L) +ᵥ · : E → E) = id from funext (zero_vadd L), List.map_id]
  add_vadd u v p := Walk.ext (add_vadd u v p.start) <| by
    change p.edges.map ((u + v) +ᵥ ·) = (p.edges.map (v +ᵥ ·)).map (u +ᵥ ·)
    rw [List.map_map]; exact congrArg (fun f ↦ p.edges.map f) (funext fun e ↦ add_vadd u v e)

namespace Walk
section WalkVaddAPI
variable (u : L) (p : G.Walk)
theorem vadd_def :
    u +ᵥ p = p.map (u +ᵥ ·) (u +ᵥ ·) (fun e ↦ hG.src_vadd u e) (fun e ↦ hG.tgt_vadd u e) := rfl
@[simp] theorem vadd_start : (u +ᵥ p).start = u +ᵥ p.start := rfl
@[simp] theorem vadd_edges : (u +ᵥ p).edges = p.edges.map (u +ᵥ ·) := rfl
@[simp] theorem vadd_src : (u +ᵥ p).src = u +ᵥ p.src := rfl
@[simp] theorem vadd_tgt : (u +ᵥ p).tgt = u +ᵥ p.tgt := p.map_tgt (u +ᵥ ·) (u +ᵥ ·) _ _
@[simp] theorem vadd_length : (u +ᵥ p).length = p.length := p.map_length (u +ᵥ ·) (u +ᵥ ·) _ _
@[simp] theorem vadd_weight : (u +ᵥ p).weight = p.weight :=
  p.map_weight (u +ᵥ ·) (u +ᵥ ·) _ _ fun e ↦ hG.weight_vadd u e
@[simp] theorem vadd_vertexList : (u +ᵥ p).vertexList = p.vertexList.map (u +ᵥ ·) :=
  p.map_vertexList (u +ᵥ ·) (u +ᵥ ·) _ _
@[simp] theorem vadd_support : (u +ᵥ p).support = (u +ᵥ ·) '' p.support :=
  p.map_support (u +ᵥ ·) (u +ᵥ ·) _ _
@[simp] theorem vadd_nil (x : V) : u +ᵥ nil G x = nil G (u +ᵥ x) := rfl
@[simp] theorem vadd_single (e : E) : u +ᵥ single G e = single G (u +ᵥ e) :=
  Walk.map_single (u +ᵥ ·) (u +ᵥ ·) _ _ e
@[simp] theorem vadd_cons (e : E) (h : G.tgt e = p.src) :
    u +ᵥ cons e p h = cons (u +ᵥ e) (u +ᵥ p) (by rw [hG.tgt_vadd, h, vadd_src]) :=
  Walk.ext (hG.src_vadd u e).symm rfl
@[simp] theorem vadd_append (q : G.Walk) (h : p.tgt = q.src) :
    u +ᵥ p.append q h = (u +ᵥ p).append (u +ᵥ q) (by simp [h]) := Walk.ext rfl List.map_append
end WalkVaddAPI
end Walk
end WalkAction
section DistanceTranslation
variable {L V E : Type*} [AddCommGroup L] [AddAction L V] [AddAction L E]
private theorem edist_vadd_le (G : WeightedDirectedGraph V E) {n : ℕ} [G.IsPeriodicGraph L n]
    (u : L) (x y : V) : G.edist (u +ᵥ x) (u +ᵥ y) ≤ G.edist x y := by
  rw [edist_def, edist_def]; refine le_iInf₂ fun p ⟨hps, hpt⟩ ↦ ?_
  have hle := G.edist_le_walk_weight (u +ᵥ p) (by rw [Walk.vadd_src, hps])
    (by rw [Walk.vadd_tgt, hpt])
  rw [edist_def] at hle; simpa using hle
/-- Extended shortest-walk distance on a periodic graph is invariant under `L`-translations. -/
@[simp] theorem edist_vadd (G : WeightedDirectedGraph V E) {n : ℕ} [G.IsPeriodicGraph L n]
    (u : L) (x y : V) : G.edist (u +ᵥ x) (u +ᵥ y) = G.edist x y :=
  le_antisymm (G.edist_vadd_le u x y) <| by
    simpa [neg_vadd_vadd] using G.edist_vadd_le (-u) (u +ᵥ x) (u +ᵥ y)
/-- Natural shortest-walk distance on a periodic graph is invariant under `L`-translations. -/
@[simp] theorem dist_vadd (G : WeightedDirectedGraph V E) {n : ℕ} [G.IsPeriodicGraph L n]
    (u : L) (x y : V) : G.dist (u +ᵥ x) (u +ᵥ y) = G.dist x y := by
  rw [dist_def, dist_def, G.edist_vadd]
end DistanceTranslation

namespace Walk
section WalkToQuotient
variable {V E : Type*} {G : WeightedDirectedGraph V E}
private def consTail {e : E} {es : List E}
    (hchain : List.IsChain (fun e₁ e₂ ↦ G.tgt e₁ = G.src e₂) (e :: es)) : G.Walk where
  start := G.tgt e
  edges := es
  valid := ⟨(List.isChain_cons.mp hchain).2, fun e₂ he₂ ↦ by
    cases es with | nil => simp at he₂ | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at he₂; subst he₂
      exact (List.isChain_cons_cons.mp hchain).1.symm⟩
private theorem consTail_start {e : E} {es : List E}
    (hchain : List.IsChain (fun e₁ e₂ ↦ G.tgt e₁ = G.src e₂) (e :: es)) :
    (consTail (G := G) hchain).start = G.tgt e := rfl
private theorem consTail_edges {e : E} {es : List E}
    (hchain : List.IsChain (fun e₁ e₂ ↦ G.tgt e₁ = G.src e₂) (e :: es)) :
    (consTail (G := G) hchain).edges = es := rfl
private theorem consTail_src {e : E} {es : List E}
    (hchain : List.IsChain (fun e₁ e₂ ↦ G.tgt e₁ = G.src e₂) (e :: es)) :
    G.tgt e = (consTail (G := G) hchain).src := (consTail_start hchain).symm.trans (src_def _).symm
/-- Projection `p ↦ \overline{p}` of a walk in `G` to a walk in `G.quotientGraph L`. -/
def toQuotient (L : Type*) [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ}
    [G.IsPeriodicGraph L n] (p : G.Walk) : (G.quotientGraph L).Walk :=
  p.map (quotVertexMk L) (quotEdgeMk L) G.quotientGraph_src G.quotientGraph_tgt
section WalkToQuotientAPI
variable (L : Type*) [AddCommGroup L] [AddAction L V] [AddAction L E]
  {n : ℕ} [G.IsPeriodicGraph L n] (p : G.Walk)
theorem toQuotient_def : p.toQuotient L =
    p.map (quotVertexMk L) (quotEdgeMk L) G.quotientGraph_src G.quotientGraph_tgt := rfl
@[simp] theorem toQuotient_start : (p.toQuotient L).start = quotVertexMk L p.start := rfl
@[simp] theorem toQuotient_edges : (p.toQuotient L).edges = p.edges.map (quotEdgeMk L) := rfl
@[simp] theorem toQuotient_src : (p.toQuotient L).src = quotVertexMk L p.src := rfl
@[simp] theorem toQuotient_tgt : (p.toQuotient L).tgt = quotVertexMk L p.tgt :=
  p.map_tgt (quotVertexMk L) (quotEdgeMk L) _ _
@[simp] theorem toQuotient_length : (p.toQuotient L).length = p.length :=
  p.map_length (quotVertexMk L) (quotEdgeMk L) _ _
@[simp] theorem toQuotient_weight : (p.toQuotient L).weight = p.weight :=
  p.map_weight (quotVertexMk L) (quotEdgeMk L) _ _ G.quotientGraph_weight
@[simp] theorem toQuotient_vertexList :
    (p.toQuotient L).vertexList = p.vertexList.map (quotVertexMk L) :=
  p.map_vertexList (quotVertexMk L) (quotEdgeMk L) _ _
@[simp] theorem toQuotient_support : (p.toQuotient L).support = quotVertexMk L '' p.support :=
  p.map_support (quotVertexMk L) (quotEdgeMk L) _ _
@[simp] theorem toQuotient_nil (x : V) :
    (nil G x).toQuotient L = nil (G.quotientGraph L) (quotVertexMk L x) := rfl
@[simp] theorem toQuotient_single (e : E) :
    (single G e).toQuotient L = single (G.quotientGraph L) (quotEdgeMk L e) :=
  Walk.map_single (quotVertexMk L) (quotEdgeMk L) _ _ e
@[simp] theorem toQuotient_cons (e : E) (h : G.tgt e = p.src) : (cons e p h).toQuotient L =
    cons (quotEdgeMk L e) (p.toQuotient L) (by rw [quotientGraph_tgt, toQuotient_src, h]) :=
  Walk.ext rfl rfl
@[simp] theorem toQuotient_append (q : G.Walk) (h : p.tgt = q.src) : (p.append q h).toQuotient L =
    (p.toQuotient L).append (q.toQuotient L) (by rw [toQuotient_tgt, toQuotient_src, h]) :=
  Walk.ext rfl List.map_append
@[simp] theorem toQuotient_vadd (u : L) : (u +ᵥ p).toQuotient L = p.toQuotient L :=
  Walk.ext (quotVertexMk_vadd L u p.start) (by simp [List.map_map, Function.comp_def])
end WalkToQuotientAPI
end WalkToQuotient
end Walk

/-! ### Orbit Difference `y - x ∈ L` and Closed-Quotient Walk Displacement `vec(p)` -/

section OrbitSub
/-- Unique translation vector `y - x ∈ L` sending `x` to `y` whenever `\overline{x} = \overline{y}`
in `V / L`. -/
noncomputable def orbitSub (L : Type*) {V : Type*} [AddCommGroup L] [AddAction L V] {x y : V}
    (h : quotVertexMk L x = quotVertexMk L y) : L := by
  classical exact if x = y then 0 else Classical.choose ((quotVertexMk_eq_iff L).mp h)
/-- Lattice displacement vector `\mathrm{vec}(p) = t(p) - s(p) ∈ L` of a walk `p` in `G` whose
projection to `G.quotientGraph L` is closed (`\overline{s(p)} = \overline{t(p)}`). -/
noncomputable def Walk.vec (L : Type*) {V E : Type*} [AddCommGroup L] [AddAction L V]
    {G : WeightedDirectedGraph V E} (p : G.Walk)
    (h : quotVertexMk L p.src = quotVertexMk L p.tgt) : L := orbitSub L h
section OrbitSubBasic
variable {L V E : Type*} [AddCommGroup L] [AddAction L V]
@[simp] theorem orbitSub_vadd {x y : V} (h : quotVertexMk L x = quotVertexMk L y) :
    orbitSub L h +ᵥ x = y := by
  classical dsimp only [orbitSub]; split_ifs with hxy
  · rw [zero_vadd, hxy]
  · exact Classical.choose_spec ((quotVertexMk_eq_iff L).mp h)
@[simp] theorem orbitSub_self (x : V) :
    orbitSub L (rfl : quotVertexMk L x = quotVertexMk L x) = 0 := by classical simp [orbitSub]
theorem Walk.vec_def {G : WeightedDirectedGraph V E} (p : G.Walk)
    (h : quotVertexMk L p.src = quotVertexMk L p.tgt) : p.vec L h = orbitSub L h := rfl
@[simp] theorem Walk.vec_vadd_src {G : WeightedDirectedGraph V E} (p : G.Walk)
    (h : quotVertexMk L p.src = quotVertexMk L p.tgt) :
    p.vec L h +ᵥ p.src = p.tgt := orbitSub_vadd h
@[simp] theorem Walk.vec_nil {G : WeightedDirectedGraph V E} (x : V) :
    (Walk.nil G x).vec L rfl = 0 := orbitSub_self x
end OrbitSubBasic
section PeriodicOrbitSub
variable {L V E : Type*} [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ}

/-- Uniqueness of `orbitSub L h`: any `u : L` satisfying `u +ᵥ x = y` equals `orbitSub L h`. -/
theorem eq_orbitSub_of_vadd_eq (G : WeightedDirectedGraph V E) [hG : G.IsPeriodicGraph L n]
    {x y : V} (h : quotVertexMk L x = quotVertexMk L y) {u : L} (hu : u +ᵥ x = y) :
    u = orbitSub L h := by
  have hfix : (u - orbitSub L h) +ᵥ y = y := by
    calc (u - orbitSub L h) +ᵥ y = u +ᵥ (-orbitSub L h) +ᵥ (orbitSub L h +ᵥ x) := by
          rw [sub_eq_add_neg, add_vadd, orbitSub_vadd]
      _ = y := by rw [neg_vadd_vadd, hu]
  exact sub_eq_zero.mp (hG.free_vadd_vertex _ y hfix)
/-- Transitivity (Chasles' relation) `(z - y) + (y - x) = z - x` for `orbitSub`. -/
theorem orbitSub_trans (G : WeightedDirectedGraph V E) [G.IsPeriodicGraph L n] {x y z : V}
    (h₁ : quotVertexMk L x = quotVertexMk L y) (h₂ : quotVertexMk L y = quotVertexMk L z) :
    orbitSub L (h₁.trans h₂) = orbitSub L h₂ + orbitSub L h₁ :=
  (G.eq_orbitSub_of_vadd_eq (h₁.trans h₂) <| by rw [add_vadd, orbitSub_vadd, orbitSub_vadd]).symm
theorem orbitSub_symm (G : WeightedDirectedGraph V E) [G.IsPeriodicGraph L n] {x y : V}
    (h : quotVertexMk L x = quotVertexMk L y) : orbitSub L h.symm = -orbitSub L h :=
  (G.eq_orbitSub_of_vadd_eq h.symm <| by
    calc (-orbitSub L h) +ᵥ y = (-orbitSub L h) +ᵥ (orbitSub L h +ᵥ x) := by rw [orbitSub_vadd]
      _ = x := neg_vadd_vadd _ x).symm
/-- Left translation rule `y - (u +ᵥ x) = (y - x) - u` for `orbitSub`. -/
theorem orbitSub_vadd_left (G : WeightedDirectedGraph V E) [G.IsPeriodicGraph L n] (u : L)
    {x y : V} (h : quotVertexMk L (u +ᵥ x) = quotVertexMk L y) :
    orbitSub L h = orbitSub L ((quotVertexMk_vadd L u x).symm.trans h) - u :=
  (G.eq_orbitSub_of_vadd_eq h <| by
    rw [sub_eq_add_neg, add_vadd, neg_vadd_vadd, orbitSub_vadd]).symm
/-- Right translation rule `(u +ᵥ y) - x = u + (y - x)` for `orbitSub`. -/
theorem orbitSub_vadd_right (G : WeightedDirectedGraph V E) [G.IsPeriodicGraph L n] (u : L)
    {x y : V} (h : quotVertexMk L x = quotVertexMk L (u +ᵥ y)) :
    orbitSub L h = u + orbitSub L (h.trans (quotVertexMk_vadd L u y)) :=
  (G.eq_orbitSub_of_vadd_eq h <| by rw [add_vadd, orbitSub_vadd]).symm
theorem Walk.eq_vec_of_vadd_src_eq {G : WeightedDirectedGraph V E} [G.IsPeriodicGraph L n]
    (p : G.Walk) (h : quotVertexMk L p.src = quotVertexMk L p.tgt) {u : L}
    (hu : u +ᵥ p.src = p.tgt) : u = p.vec L h := G.eq_orbitSub_of_vadd_eq h hu
@[simp] theorem Walk.vec_vadd {G : WeightedDirectedGraph V E} [G.IsPeriodicGraph L n] (u : L)
    (p : G.Walk) (h : quotVertexMk L (u +ᵥ p).src = quotVertexMk L (u +ᵥ p).tgt) :
    (u +ᵥ p).vec L h = p.vec L (by simpa only [Walk.vadd_src, Walk.vadd_tgt,
      quotVertexMk_vadd] using h) :=
  (Walk.eq_vec_of_vadd_src_eq (u +ᵥ p) h <| by
    rw [Walk.vadd_src, Walk.vadd_tgt, vadd_comm, Walk.vec_vadd_src]).symm
/-- Additivity of `Walk.vec` under concatenation of walks that are closed in `G.quotientGraph L`. -/
theorem Walk.vec_append {G : WeightedDirectedGraph V E} [G.IsPeriodicGraph L n] (p q : G.Walk)
    (hpq : p.tgt = q.src) (hp : quotVertexMk L p.src = quotVertexMk L p.tgt)
    (hq : quotVertexMk L q.src = quotVertexMk L q.tgt)
    (h : quotVertexMk L (p.append q hpq).src = quotVertexMk L (p.append q hpq).tgt) :
    (p.append q hpq).vec L h = p.vec L hp + q.vec L hq :=
  (Walk.eq_vec_of_vadd_src_eq (p.append q hpq) h <| by
    rw [Walk.append_src, Walk.append_tgt, add_comm, add_vadd, Walk.vec_vadd_src, hpq,
      Walk.vec_vadd_src]).symm
end PeriodicOrbitSub
end OrbitSub

/-! ### Unique Walk Lifting from `Γ / L` to `Γ` and Strong Connectivity Projection -/

section WalkLifting
variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG : G.IsPeriodicGraph L n]

private theorem existsUnique_lift_edge (qe : QuotEdge L E) (x : V)
    (hx : (G.quotientGraph L).src qe = quotVertexMk L x) :
    ∃! e : E, quotEdgeMk L e = qe ∧ G.src e = x := by
  obtain ⟨e₀, rfl⟩ := quotEdgeMk_surjective L qe; rw [quotientGraph_src] at hx
  obtain ⟨u, hu⟩ := (quotVertexMk_eq_iff L).mp hx
  refine ⟨u +ᵥ e₀, ⟨quotEdgeMk_vadd L u e₀, (hG.src_vadd u e₀).trans hu⟩, ?_⟩
  rintro e₁ ⟨he₁, hs₁⟩; obtain ⟨v, rfl⟩ := (quotEdgeMk_eq_iff L).mp he₁.symm
  have hfix : (v - u) +ᵥ x = x := by
    calc (v - u) +ᵥ x = v +ᵥ (-u) +ᵥ (u +ᵥ G.src e₀) := by rw [sub_eq_add_neg, add_vadd, hu]
      _ = v +ᵥ G.src e₀ := by rw [neg_vadd_vadd]
      _ = G.src (v +ᵥ e₀) := (hG.src_vadd v e₀).symm
      _ = x := hs₁
  rw [sub_eq_zero.mp (hG.free_vadd_vertex _ x hfix)]

/-- Unique walk lifting: for every walk `q` in `G.quotientGraph L` and `x : V` with
`q.src = quotVertexMk L x`, there is a unique walk `p` in `G` with `p.toQuotient L = q` and
`p.src = x`. -/
theorem existsUnique_lift_walk (q : (G.quotientGraph L).Walk) (x : V)
    (h : q.src = quotVertexMk L x) : ∃! p : G.Walk, p.toQuotient L = q ∧ p.src = x := by
  rcases q with ⟨s, es, hchain, hhead⟩
  induction es generalizing s x with
  | nil =>
    refine ⟨Walk.nil G x, ⟨Walk.ext h.symm rfl, rfl⟩, fun p ⟨hpq, hps⟩ ↦ ?_⟩
    exact Walk.ext hps (List.map_eq_nil_iff.mp (congrArg Walk.edges hpq))
  | cons qe es' ih =>
    have hqe_src : (G.quotientGraph L).src qe = quotVertexMk L x := (hhead qe rfl).trans h
    obtain ⟨e, ⟨he_mk, he_src⟩, he_uniq⟩ := G.existsUnique_lift_edge L qe x hqe_src
    let q' : (G.quotientGraph L).Walk := Walk.consTail (G := G.quotientGraph L) hchain
    have hq'_src : q'.src = quotVertexMk L (G.tgt e) := by
      change (G.quotientGraph L).tgt qe = quotVertexMk L (G.tgt e)
      rw [← he_mk, G.quotientGraph_tgt]
    obtain ⟨p', ⟨hp'_quot, hp'_src⟩, hp'_uniq⟩ :=
      ih (G.tgt e) q'.start q'.valid.1 q'.valid.2 hq'_src
    let p := Walk.cons e p' hp'_src.symm
    have hp_quot : p.toQuotient L = ⟨s, qe :: es', hchain, hhead⟩ := Walk.ext
      (by dsimp only [p, Walk.toQuotient_start, Walk.cons_start]; rw [he_src]; exact h.symm)
      (by dsimp only [p, Walk.toQuotient_edges, Walk.cons_edges]; simp only [List.map_cons, he_mk]
          exact congrArg (qe :: ·) (congrArg Walk.edges hp'_quot))
    refine ⟨p, ⟨hp_quot, he_src⟩, fun p₁ ⟨hp₁_quot, hp₁_src⟩ ↦ ?_⟩
    have hp₁_map : p₁.edges.map (quotEdgeMk L) = qe :: es' := congrArg Walk.edges hp₁_quot
    rcases hp₁_edges : p₁.edges with _ | ⟨e₁, es₁⟩
    · rw [hp₁_edges] at hp₁_map; exact False.elim (List.cons_ne_nil _ _ hp₁_map.symm)
    rw [hp₁_edges, List.map_cons, List.cons.injEq] at hp₁_map
    have he₁_src : G.src e₁ = x := (p₁.valid.2 e₁ (by rw [hp₁_edges]; rfl)).trans hp₁_src
    have he₁_eq : e₁ = e := he_uniq e₁ ⟨hp₁_map.1, he₁_src⟩; subst he₁_eq
    let p₁' : G.Walk := Walk.consTail (G := G) (hp₁_edges ▸ p₁.valid.1)
    have hp₁'_quot : p₁'.toQuotient L = q' := Walk.ext
      (by dsimp only [p₁', q', Walk.toQuotient_start]; rw [Walk.consTail_start, Walk.consTail_start,
            ← he_mk]; rfl)
      (by dsimp only [p₁', q', Walk.toQuotient_edges]; rw [Walk.consTail_edges, Walk.consTail_edges]
          exact hp₁_map.2)
    have hp₁'_eq : p₁' = p' := hp'_uniq p₁' ⟨hp₁'_quot, (Walk.consTail_src _).symm⟩
    exact Walk.ext (hp₁_src.trans he_src.symm)
      (by dsimp only [p, Walk.cons_edges]; rw [hp₁_edges, ← hp₁'_eq, Walk.consTail_edges])

/-- Unique lift `p` in `G` of a walk `q` in `G.quotientGraph L` starting at `x : V`. -/
noncomputable def liftWalk (q : (G.quotientGraph L).Walk) (x : V)
    (h : q.src = quotVertexMk L x) : G.Walk :=
  Classical.choose (G.existsUnique_lift_walk L q x h).exists
end WalkLifting

section LiftWalkAPI
variable {V E L : Type*} [AddCommGroup L] [AddAction L V] [AddAction L E]
  (G : WeightedDirectedGraph V E) {n : ℕ} [G.IsPeriodicGraph L n]
  (q : (G.quotientGraph L).Walk) (x : V)
@[simp] theorem toQuotient_liftWalk (h : q.src = quotVertexMk L x) :
    (G.liftWalk L q x h).toQuotient L = q :=
  (Classical.choose_spec (G.existsUnique_lift_walk L q x h).exists).1
@[simp] theorem src_liftWalk (h : q.src = quotVertexMk L x) : (G.liftWalk L q x h).src = x :=
  (Classical.choose_spec (G.existsUnique_lift_walk L q x h).exists).2
@[simp] theorem weight_liftWalk (h : q.src = quotVertexMk L x) :
    (G.liftWalk L q x h).weight = q.weight := by
  rw [← Walk.toQuotient_weight L, G.toQuotient_liftWalk]
@[simp] theorem length_liftWalk (h : q.src = quotVertexMk L x) :
    (G.liftWalk L q x h).length = q.length := by
  rw [← Walk.toQuotient_length L, G.toQuotient_liftWalk]
/-- Any walk `p` in `G` with `p.toQuotient L = q` and `p.src = x` equals `G.liftWalk L q x h`. -/
theorem eq_liftWalk {p : G.Walk} {q : (G.quotientGraph L).Walk} {x : V}
    (h : q.src = quotVertexMk L x) (hpq : p.toQuotient L = q) (hps : p.src = x) :
    p = G.liftWalk L q x h :=
  (G.existsUnique_lift_walk L q x h).unique ⟨hpq, hps⟩
    ⟨G.toQuotient_liftWalk q x h, G.src_liftWalk q x h⟩
@[simp] theorem liftWalk_vadd (u : L) (h : q.src = quotVertexMk L (u +ᵥ x)) :
    G.liftWalk L q (u +ᵥ x) h = u +ᵥ G.liftWalk L q x (h.trans (quotVertexMk_vadd L u x)) :=
  (G.eq_liftWalk h (by simp) (by simp)).symm
end LiftWalkAPI

/-- If a periodic graph `G` is strongly connected, then `G.quotientGraph L` is strongly
connected. -/
theorem IsStronglyConnected.quotientGraph {V E : Type*} {G : WeightedDirectedGraph V E} (L : Type*)
    [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [G.IsPeriodicGraph L n]
    (hconn : G.IsStronglyConnected) : (G.quotientGraph L).IsStronglyConnected := by
  rw [isStronglyConnected_iff_exists_walk] at hconn ⊢
  intro qx qy; obtain ⟨x, rfl⟩ := quotVertexMk_surjective L qx
  obtain ⟨y, rfl⟩ := quotVertexMk_surjective L qy; obtain ⟨p, hps, hpt⟩ := hconn x y
  exact ⟨p.toQuotient L, by simp [hps], by simp [hpt]⟩

/-! ### Periodic Realizations and the First Homology Displacement Map `μ` -/

section RealizationDefs
variable {V E : Type*}
/-- A map `Φ : V → LatticeReal L` is a periodic realization if `Φ (u +ᵥ x) = u +ᵥ Φ x`. -/
def IsPeriodicRealization (L : Type*) [AddCommGroup L] [AddAction L V]
    (Φ : V → LatticeReal L) : Prop := ∀ (u : L) (x : V), Φ (u +ᵥ x) = u +ᵥ Φ x
theorem isPeriodicRealization_def (L : Type*) [AddCommGroup L] [AddAction L V]
    (Φ : V → LatticeReal L) :
    IsPeriodicRealization L Φ ↔ ∀ (u : L) (x : V), Φ (u +ᵥ x) = u +ᵥ Φ x := Iff.rfl
@[simp, grind =] theorem isPeriodicRealization_iff (L : Type*) [AddCommGroup L] [AddAction L V]
    (Φ : V → LatticeReal L) :
    IsPeriodicRealization L Φ ↔ ∀ (u : L) (x : V), Φ (u +ᵥ x) = u +ᵥ Φ x := Iff.rfl
/-- Realization displacement vector `\mathrm{vec}_Φ(e) = Φ(t(e)) - Φ(s(e)) ∈ LatticeReal L`. -/
def edgeVec {L : Type*} [AddCommGroup L] (G : WeightedDirectedGraph V E)
    (Φ : V → LatticeReal L) (e : E) : LatticeReal L := Φ (G.tgt e) - Φ (G.src e)
/-- Realization displacement vector `\mathrm{vec}_Φ(p) = Φ(t(p)) - Φ(s(p)) ∈ LatticeReal L`. -/
def walkVec {L : Type*} [AddCommGroup L] (G : WeightedDirectedGraph V E)
    (Φ : V → LatticeReal L) (p : G.Walk) : LatticeReal L := Φ p.tgt - Φ p.src
section EdgeWalkVecBasic
variable {L : Type*} [AddCommGroup L] (G : WeightedDirectedGraph V E) (Φ : V → LatticeReal L)
theorem edgeVec_def (e : E) : G.edgeVec Φ e = Φ (G.tgt e) - Φ (G.src e) := rfl
theorem walkVec_def (p : G.Walk) : G.walkVec Φ p = Φ p.tgt - Φ p.src := rfl
@[simp] theorem walkVec_nil (x : V) : G.walkVec Φ (Walk.nil G x) = 0 := sub_self _
@[simp] theorem walkVec_single (e : E) : G.walkVec Φ (Walk.single G e) = G.edgeVec Φ e := rfl
@[simp] theorem walkVec_cons (e : E) (p : G.Walk) (h : G.tgt e = p.src) :
    G.walkVec Φ (Walk.cons e p h) = G.edgeVec Φ e + G.walkVec Φ p := by
  rw [walkVec_def, edgeVec_def, walkVec_def, Walk.cons_src, Walk.cons_tgt, h]; abel
@[simp] theorem walkVec_append (p q : G.Walk) (h : p.tgt = q.src) :
    G.walkVec Φ (p.append q h) = G.walkVec Φ p + G.walkVec Φ q := by
  rw [walkVec_def, walkVec_def, walkVec_def, Walk.append_src, Walk.append_tgt, h]; abel
/-- For any walk `p` in `G` with closed quotient projection (`\overline{s(p)} = \overline{t(p)}`)
and any periodic realization `Φ`, `\mathrm{vec}_Φ(p) = \mathrm{vec}(p)` in `LatticeReal L`. -/
theorem walkVec_eq_coeLattice_vec [AddAction L V] {Φ : V → LatticeReal L}
    (hΦ : IsPeriodicRealization L Φ) (p : G.Walk)
    (h : quotVertexMk L p.src = quotVertexMk L p.tgt) :
    G.walkVec Φ p = LatticeReal.coeLattice L (p.vec L h) := by
  rw [walkVec_def, ← Walk.vec_vadd_src p h, hΦ (p.vec L h) p.src, LatticeReal.vadd_sub_self]
end EdgeWalkVecBasic
end RealizationDefs
section RealizationAndHomology
variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ}

/-- For every base vertex `x₀ : V` of a periodic graph, there exists a periodic realization
`Φ : V → LatticeReal L` satisfying `Φ x₀ = 0`. -/
theorem exists_isPeriodicRealization_eq_zero [G.IsPeriodicGraph L n] (x₀ : V) :
    ∃ Φ : V → LatticeReal L, IsPeriodicRealization L Φ ∧ Φ x₀ = 0 := by
  classical
  let rep : QuotVertex L V → V := fun q ↦
    if q = quotVertexMk L x₀ then x₀ else Classical.choose (Quotient.exists_rep q)
  have hrep : ∀ q : QuotVertex L V, quotVertexMk L (rep q) = q := fun q ↦ by
    dsimp only [rep]; split_ifs with hq
    · exact hq.symm
    · exact Classical.choose_spec (Quotient.exists_rep q)
  refine ⟨fun x ↦ LatticeReal.coeLattice L (orbitSub L (hrep (quotVertexMk L x))),
    fun u x ↦ ?_, ?_⟩
  · have h_eq : orbitSub L (hrep (quotVertexMk L (u +ᵥ x))) =
        u + orbitSub L (hrep (quotVertexMk L x)) := by
      refine (G.eq_orbitSub_of_vadd_eq (hrep (quotVertexMk L (u +ᵥ x))) ?_).symm
      rw [congrArg rep (quotVertexMk_vadd L u x), add_vadd, orbitSub_vadd]
    dsimp only; rw [h_eq, map_add, ← LatticeReal.vadd_def]
  · have h0 : orbitSub L (hrep (quotVertexMk L x₀)) = 0 :=
      (G.eq_orbitSub_of_vadd_eq (hrep (quotVertexMk L x₀)) (by simp [rep])).symm
    dsimp only; rw [h0, map_zero]

/-- Every periodic graph admits a periodic realization `Φ : V → LatticeReal L`. -/
theorem exists_isPeriodicRealization [G.IsPeriodicGraph L n] :
    ∃ Φ : V → LatticeReal L, IsPeriodicRealization L Φ := by
  by_cases hV : Nonempty V
  · obtain ⟨x₀⟩ := hV; obtain ⟨Φ, hΦ, -⟩ := G.exists_isPeriodicRealization_eq_zero L x₀
    exact ⟨Φ, hΦ⟩
  · exact ⟨fun x ↦ False.elim (hV ⟨x⟩), fun _ x ↦ False.elim (hV ⟨x⟩)⟩
/-- Edge displacement `\mathrm{vec}_Φ` is invariant under `L`-translations. -/
theorem edgeVec_vadd [hG : G.IsPeriodicGraph L n]
    {Φ : V → LatticeReal L} (hΦ : IsPeriodicRealization L Φ) (u : L) (e : E) :
    G.edgeVec Φ (u +ᵥ e) = G.edgeVec Φ e := by
  rw [edgeVec_def, edgeVec_def, hG.tgt_vadd, hG.src_vadd, hΦ u, hΦ u, LatticeReal.vadd_sub_vadd]
/-- Quotient edge displacement map `\overline{e} ↦ \mathrm{vec}_Φ(e)` induced by `Φ`. -/
def quotEdgeVec [G.IsPeriodicGraph L n] (Φ : V → LatticeReal L)
    (hΦ : IsPeriodicRealization L Φ) : QuotEdge L E → LatticeReal L :=
  Quotient.lift (G.edgeVec Φ) fun _ _ ⟨u, hu⟩ ↦ by rw [← hu, G.edgeVec_vadd L hΦ u]
/-- Additive homomorphism `μ_Φ : C_1(Γ / L, ℤ) →+ LatticeReal L` extending `quotEdgeVec`. -/
def chainRealizationMap [G.IsPeriodicGraph L n] (Φ : V → LatticeReal L)
    (hΦ : IsPeriodicRealization L Φ) : (G.quotientGraph L).Chain1 →+ LatticeReal L where
  toFun c := c.sum fun qe k ↦ k • G.quotEdgeVec L Φ hΦ qe
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)
end RealizationAndHomology
section RealizationAPI
variable {V E L : Type*} [AddCommGroup L] [AddAction L V] [AddAction L E]
  (G : WeightedDirectedGraph V E) {n : ℕ} [G.IsPeriodicGraph L n]
/-- Walk displacement `\mathrm{vec}_Φ` is invariant under `L`-translations. -/
theorem walkVec_vadd {Φ : V → LatticeReal L} (hΦ : IsPeriodicRealization L Φ) (u : L)
    (p : G.Walk) : G.walkVec Φ (u +ᵥ p) = G.walkVec Φ p := by
  rw [walkVec_def, walkVec_def, Walk.vadd_tgt, Walk.vadd_src, hΦ u, hΦ u,
    LatticeReal.vadd_sub_vadd]
@[simp] theorem quotEdgeVec_mk (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ) (e : E) :
    G.quotEdgeVec L Φ hΦ (quotEdgeMk L e) = G.edgeVec Φ e := rfl
theorem chainRealizationMap_def (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ)
    (c : (G.quotientGraph L).Chain1) :
    G.chainRealizationMap L Φ hΦ c = c.sum (fun qe k ↦ k • G.quotEdgeVec L Φ hΦ qe) := rfl
@[simp] theorem chainRealizationMap_single (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ)
    (qe : QuotEdge L E) (k : ℤ) :
    G.chainRealizationMap L Φ hΦ (Finsupp.single qe k) = k • G.quotEdgeVec L Φ hΦ qe := by
  rw [chainRealizationMap_def]; exact Finsupp.sum_single_index (zero_smul _ _)
/-- Evaluating `μ_Φ` on `⟨\overline{p}⟩` recovers `\mathrm{vec}_Φ(p) = Φ(t(p)) - Φ(s(p))`. -/
@[simp] theorem chainRealizationMap_toChain (Φ : V → LatticeReal L)
    (hΦ : IsPeriodicRealization L Φ) (p : G.Walk) :
    G.chainRealizationMap L Φ hΦ (p.toQuotient L).toChain = G.walkVec Φ p := by
  rcases p with ⟨s, es, hchain, hhead⟩
  induction es generalizing s with
  | nil =>
    change G.chainRealizationMap L Φ hΦ ((Walk.nil G s).toQuotient L).toChain =
      G.walkVec Φ (Walk.nil G s)
    simp
  | cons e es ih =>
    have hs : G.src e = s := hhead e rfl; subst hs
    have hcons : (⟨G.src e, e :: es, hchain, hhead⟩ : G.Walk) =
        Walk.cons e (Walk.consTail hchain) (Walk.consTail_src hchain) := Walk.ext rfl rfl
    rw [hcons, Walk.toQuotient_cons, Walk.toChain_cons, map_add, chainRealizationMap_single,
      one_smul, quotEdgeVec_mk, walkVec_cons]
    exact congrArg (G.edgeVec Φ e + ·)
      (ih (Walk.consTail hchain).start (Walk.consTail hchain).valid.1
        (Walk.consTail hchain).valid.2)
/-- On every homology class `c ∈ (G.quotientGraph L).homology1`, all periodic realizations induce
the same value in `Set.range (LatticeReal.coeLattice L)`. -/
theorem exists_coeLattice_eq_chainRealizationMap_of_mem_homology1
    {c : (G.quotientGraph L).Chain1} (hc : c ∈ (G.quotientGraph L).homology1) :
    ∃ u : L, ∀ (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ),
      G.chainRealizationMap L Φ hΦ c = LatticeReal.coeLattice L u := by
  rw [homology1_def] at hc
  induction hc using AddSubgroup.closure_induction with
  | mem c hmem =>
    rcases hmem with ⟨q, hq, rfl⟩
    obtain ⟨x, hx⟩ := quotVertexMk_surjective L q.src; let p := G.liftWalk L q x hx.symm
    have hclosed : quotVertexMk L p.src = quotVertexMk L p.tgt := by
      rw [← Walk.toQuotient_src L, ← Walk.toQuotient_tgt L, G.toQuotient_liftWalk]
      exact (q.isCycle_def.mp ((mem_cycles _ q).mp hq)).2.1
    refine ⟨p.vec L hclosed, fun Φ hΦ ↦ ?_⟩
    rw [← G.toQuotient_liftWalk q x hx.symm, G.chainRealizationMap_toChain Φ hΦ p,
      G.walkVec_eq_coeLattice_vec hΦ p hclosed]
  | zero => exact ⟨0, fun _ _ ↦ by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨u₁, hu₁⟩ := ih₁; obtain ⟨u₂, hu₂⟩ := ih₂
    exact ⟨u₁ + u₂, fun Φ hΦ ↦ by rw [map_add, hu₁ Φ hΦ, hu₂ Φ hΦ, map_add]⟩
  | neg _ _ ih => obtain ⟨u, hu⟩ := ih; exact ⟨-u, fun Φ hΦ ↦ by rw [map_neg, hu Φ hΦ, map_neg]⟩
/-- Independence of `chainRealizationMap` from `Φ` on `(G.quotientGraph L).homology1`. -/
theorem chainRealizationMap_eq_of_mem_homology1 (Φ₁ Φ₂ : V → LatticeReal L)
    (hΦ₁ : IsPeriodicRealization L Φ₁) (hΦ₂ : IsPeriodicRealization L Φ₂)
    {c : (G.quotientGraph L).Chain1} (hc : c ∈ (G.quotientGraph L).homology1) :
    G.chainRealizationMap L Φ₁ hΦ₁ c = G.chainRealizationMap L Φ₂ hΦ₂ c :=
  let ⟨_, hu⟩ := G.exists_coeLattice_eq_chainRealizationMap_of_mem_homology1 hc
  (hu Φ₁ hΦ₁).trans (hu Φ₂ hΦ₂).symm
/-- On `(G.quotientGraph L).homology1`, `chainRealizationMap` lands in `Set.range coeLattice`. -/
theorem chainRealizationMap_mem_range_coeLattice_of_mem_homology1 (Φ : V → LatticeReal L)
    (hΦ : IsPeriodicRealization L Φ) {c : (G.quotientGraph L).Chain1}
    (hc : c ∈ (G.quotientGraph L).homology1) :
    G.chainRealizationMap L Φ hΦ c ∈ Set.range (LatticeReal.coeLattice L) :=
  let ⟨u, hu⟩ := G.exists_coeLattice_eq_chainRealizationMap_of_mem_homology1 hc
  ⟨u, (hu Φ hΦ).symm⟩
end RealizationAPI
section HomologyMapDefs
variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG : G.IsPeriodicGraph L n]
/-- Canonical realization-independent homology displacement homomorphism `μ : H_1(Γ/L, ℤ) →+ L`. -/
noncomputable def homologyMap : (G.quotientGraph L).homology1 →+ L where
  toFun z := Classical.choose (G.exists_coeLattice_eq_chainRealizationMap_of_mem_homology1 z.2)
  map_zero' := by
    have : Module.Free ℤ L := hG.free_lattice; obtain ⟨Φ₀, hΦ₀⟩ := G.exists_isPeriodicRealization L
    refine LatticeReal.coeLattice_injective (L := L) ?_
    rw [← Classical.choose_spec (G.exists_coeLattice_eq_chainRealizationMap_of_mem_homology1
      (0 : (G.quotientGraph L).homology1).2) Φ₀ hΦ₀, map_zero, AddSubgroup.coe_zero, map_zero]
  map_add' z₁ z₂ := by
    have : Module.Free ℤ L := hG.free_lattice; obtain ⟨Φ₀, hΦ₀⟩ := G.exists_isPeriodicRealization L
    refine LatticeReal.coeLattice_injective (L := L) ?_
    rw [map_add,
      ← Classical.choose_spec (G.exists_coeLattice_eq_chainRealizationMap_of_mem_homology1
        (z₁ + z₂).2) Φ₀ hΦ₀,
      ← Classical.choose_spec
        (G.exists_coeLattice_eq_chainRealizationMap_of_mem_homology1 z₁.2) Φ₀ hΦ₀,
      ← Classical.choose_spec
        (G.exists_coeLattice_eq_chainRealizationMap_of_mem_homology1 z₂.2) Φ₀ hΦ₀,
      AddSubgroup.coe_add, map_add]
/-- Lattice displacement `μ(⟨q⟩) ∈ L` of a directed cycle `q` in `G.quotientGraph L`. -/
noncomputable def cycleDisplacement (q : (G.quotientGraph L).Walk) (hq : q.IsCycle) : L :=
  G.homologyMap L ⟨q.toChain, (G.quotientGraph L).toChain_mem_homology1_of_isCycle hq⟩
end HomologyMapDefs
section HomologyMapAPI
variable {V E L : Type*} [AddCommGroup L] [AddAction L V] [AddAction L E]
  (G : WeightedDirectedGraph V E) {n : ℕ} [hG : G.IsPeriodicGraph L n]
/-- `coeLattice` intertwines `homologyMap` with `chainRealizationMap` for every `Φ`. -/
theorem coeLattice_homologyMap (Φ : V → LatticeReal L) (hΦ : IsPeriodicRealization L Φ)
    (z : (G.quotientGraph L).homology1) :
    LatticeReal.coeLattice L (G.homologyMap L z) = G.chainRealizationMap L Φ hΦ z.1 :=
  (Classical.choose_spec
    (G.exists_coeLattice_eq_chainRealizationMap_of_mem_homology1 z.2) Φ hΦ).symm
theorem cycleDisplacement_def (q : (G.quotientGraph L).Walk) (hq : q.IsCycle) :
    G.cycleDisplacement L q hq =
      G.homologyMap L ⟨q.toChain, (G.quotientGraph L).toChain_mem_homology1_of_isCycle hq⟩ := rfl
/-- For any lift `p` in `G` of a cycle `q`, `G.cycleDisplacement L q hq = p.vec L hclosed`. -/
theorem cycleDisplacement_eq_vec {q : (G.quotientGraph L).Walk} (hq : q.IsCycle) {p : G.Walk}
    (hpq : p.toQuotient L = q) (hclosed : quotVertexMk L p.src = quotVertexMk L p.tgt) :
    G.cycleDisplacement L q hq = p.vec L hclosed := by
  have : Module.Free ℤ L := hG.free_lattice; obtain ⟨Φ₀, hΦ₀⟩ := G.exists_isPeriodicRealization L
  apply LatticeReal.coeLattice_injective (L := L)
  rw [cycleDisplacement_def, G.coeLattice_homologyMap Φ₀ hΦ₀]; dsimp only
  rw [← hpq, G.chainRealizationMap_toChain Φ₀ hΦ₀, G.walkVec_eq_coeLattice_vec hΦ₀ p hclosed]
/-- Walk-chain target displacement (additive form): if `p, p' : G.Walk` share the same source, have
equal target orbits in `G.quotientGraph L`, and satisfy `(p'.toQuotient L).toChain = (p.toQuotient
L).toChain + z.1` for `z` in `homology1`, then `p'.tgt = G.homologyMap L z +ᵥ p.tgt` and
`(p'.weight : ℤ) = p.weight + chainWeight z.1`. -/
theorem tgt_eq_homologyMap_vadd_of_toChain_add {p p' : G.Walk}
    (hsrc : p.src = p'.src) (htgt : (p'.toQuotient L).tgt = (p.toQuotient L).tgt)
    (z : (G.quotientGraph L).homology1)
    (hchain : (p'.toQuotient L).toChain = (p.toQuotient L).toChain + z.1) :
    p'.tgt = G.homologyMap L z +ᵥ p.tgt ∧
      (p'.weight : ℤ) = (p.weight : ℤ) + (G.quotientGraph L).chainWeight z.1 := by
  refine ⟨?_, ?_⟩
  · have : Module.Free ℤ L := hG.free_lattice
    obtain ⟨Φ₀, hΦ₀⟩ := G.exists_isPeriodicRealization L
    have horb : quotVertexMk L p.tgt = quotVertexMk L p'.tgt := by simpa using htgt.symm
    let u := orbitSub L horb; have hu_vadd : u +ᵥ p.tgt = p'.tgt := orbitSub_vadd horb
    have hmap := congrArg (G.chainRealizationMap L Φ₀ hΦ₀) hchain
    rw [map_add, G.chainRealizationMap_toChain Φ₀ hΦ₀, G.chainRealizationMap_toChain Φ₀ hΦ₀,
      ← G.coeLattice_homologyMap Φ₀ hΦ₀ z, walkVec_def, walkVec_def, ← hsrc] at hmap
    have hsub : Φ₀ p'.tgt - Φ₀ p.tgt = LatticeReal.coeLattice L (G.homologyMap L z) := by
      calc Φ₀ p'.tgt - Φ₀ p.tgt = (Φ₀ p'.tgt - Φ₀ p.src) - (Φ₀ p.tgt - Φ₀ p.src) := by abel
        _ = LatticeReal.coeLattice L (G.homologyMap L z) := by rw [hmap]; abel
    have hu_real : Φ₀ p'.tgt - Φ₀ p.tgt = LatticeReal.coeLattice L u := by
      rw [← hu_vadd, hΦ₀ u p.tgt, LatticeReal.vadd_sub_self]
    rw [← LatticeReal.coeLattice_injective (L := L) (hu_real.symm.trans hsub), hu_vadd]
  · have hw := congrArg (G.quotientGraph L).chainWeight hchain
    rwa [map_add, chainWeight_toChain, chainWeight_toChain, Walk.toQuotient_weight,
      Walk.toQuotient_weight] at hw
/-- Walk-chain target displacement (subtractive form): if `p, p' : G.Walk` share the same source,
have equal target orbits in `G.quotientGraph L`, and satisfy `(p'.toQuotient L).toChain =
(p.toQuotient L).toChain - z.1` for `z` in `homology1`, then `p'.tgt = (- G.homologyMap L z) +ᵥ
p.tgt` and `(p'.weight : ℤ) = p.weight - (G.quotientGraph L).chainWeight z.1`. -/
theorem tgt_eq_neg_homologyMap_vadd_of_toChain_sub {p p' : G.Walk}
    (hsrc : p.src = p'.src) (htgt : (p'.toQuotient L).tgt = (p.toQuotient L).tgt)
    (z : (G.quotientGraph L).homology1)
    (hchain : (p'.toQuotient L).toChain = (p.toQuotient L).toChain - z.1) :
    p'.tgt = (- G.homologyMap L z) +ᵥ p.tgt ∧
      (p'.weight : ℤ) = (p.weight : ℤ) - (G.quotientGraph L).chainWeight z.1 := by
  have hchain' : (p'.toQuotient L).toChain = (p.toQuotient L).toChain + (-z).1 := by
    rwa [AddSubgroup.coe_neg, ← sub_eq_add_neg]
  obtain ⟨ht, hw⟩ := G.tgt_eq_homologyMap_vadd_of_toChain_add hsrc htgt (-z) hchain'
  rw [map_neg] at ht; rw [AddSubgroup.coe_neg, map_neg, ← sub_eq_add_neg] at hw; exact ⟨ht, hw⟩
end HomologyMapAPI

/-! ### Metric Balls, Spheres, Growth Sequences, and Growth Generating Series -/

section BallsAndGrowth
variable {V E : Type*} (G : WeightedDirectedGraph V E)
/-- Closed shortest-walk ball `B_{G, x₀, i} = {y ∈ V | d_G(x₀, y) ≤ i}`. -/
def ball (x₀ : V) (i : ℕ) : Set V := {y | G.edist x₀ y ≤ i}
/-- Shortest-walk sphere `S_{G, x₀, i} = {y ∈ V | d_G(x₀, y) = i}`. -/
def sphere (x₀ : V) (i : ℕ) : Set V := {y | G.edist x₀ y = i}
/-- Cumulative growth sequence `b_{G, x₀, i} = # B_{G, x₀, i}`. -/
noncomputable def cumulativeGrowth (x₀ : V) (i : ℕ) : ℕ := (G.ball x₀ i).ncard
/-- Growth sequence `s_{G, x₀, i} = # S_{G, x₀, i}`. -/
noncomputable def growthSeq (x₀ : V) (i : ℕ) : ℕ := (G.sphere x₀ i).ncard
/-- Growth generating series `G_{G, x₀}(t) = ∑_{i ≥ 0} s_{G, x₀, i} t^i ∈ ℤ⟦X⟧`. -/
noncomputable def growthSeries (x₀ : V) : PowerSeries ℤ :=
  PowerSeries.mk fun i ↦ (G.growthSeq x₀ i : ℤ)
/-- Cumulative growth generating series `∑_{i ≥ 0} b_{G, x₀, i} t^i ∈ ℤ⟦X⟧`. -/
noncomputable def cumulativeGrowthSeries (x₀ : V) : PowerSeries ℤ :=
  PowerSeries.mk fun i ↦ (G.cumulativeGrowth x₀ i : ℤ)
section BasicBallAPI
theorem ball_def (x₀ : V) (i : ℕ) : G.ball x₀ i = {y | G.edist x₀ y ≤ i} := rfl
theorem sphere_def (x₀ : V) (i : ℕ) : G.sphere x₀ i = {y | G.edist x₀ y = i} := rfl
theorem cumulativeGrowth_def (x₀ : V) (i : ℕ) : G.cumulativeGrowth x₀ i = (G.ball x₀ i).ncard := rfl
theorem growthSeq_def (x₀ : V) (i : ℕ) : G.growthSeq x₀ i = (G.sphere x₀ i).ncard := rfl
theorem growthSeries_def (x₀ : V) :
    G.growthSeries x₀ = PowerSeries.mk (fun i ↦ (G.growthSeq x₀ i : ℤ)) := rfl
theorem cumulativeGrowthSeries_def (x₀ : V) :
    G.cumulativeGrowthSeries x₀ = PowerSeries.mk (fun i ↦ (G.cumulativeGrowth x₀ i : ℤ)) := rfl
@[simp, grind =] theorem mem_ball_iff (x₀ y : V) (i : ℕ) :
    y ∈ G.ball x₀ i ↔ G.edist x₀ y ≤ i := Iff.rfl
@[simp, grind =] theorem mem_sphere_iff (x₀ y : V) (i : ℕ) :
    y ∈ G.sphere x₀ i ↔ G.edist x₀ y = i := Iff.rfl
@[simp] theorem coeff_growthSeries (x₀ : V) (i : ℕ) :
    PowerSeries.coeff i (G.growthSeries x₀) = (G.growthSeq x₀ i : ℤ) := PowerSeries.coeff_mk i _
@[simp] theorem coeff_cumulativeGrowthSeries (x₀ : V) (i : ℕ) :
    PowerSeries.coeff i (G.cumulativeGrowthSeries x₀) = (G.cumulativeGrowth x₀ i : ℤ) :=
  PowerSeries.coeff_mk i _
@[simp] theorem edist_eq_zero_iff {x y : V} : G.edist x y = 0 ↔ y = x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ G.edist_self x⟩
  obtain ⟨p, hps, hpt, hpw⟩ := exists_walk_of_edist_eq_coe (n := 0) (by simpa using h)
  have hnil := p.eq_nil_of_length_eq_zero (by rw [p.length_def, p.weight_eq_zero_iff.mp hpw]; rfl)
  rw [← hpt, hnil, Walk.nil_tgt, hps]
@[simp] theorem ball_zero (x₀ : V) : G.ball x₀ 0 = {x₀} := by ext y; simp
@[simp] theorem sphere_zero (x₀ : V) : G.sphere x₀ 0 = {x₀} := by ext y; simp
@[simp] theorem cumulativeGrowth_zero (x₀ : V) : G.cumulativeGrowth x₀ 0 = 1 := by
  simp [cumulativeGrowth]
@[simp] theorem growthSeq_zero (x₀ : V) : G.growthSeq x₀ 0 = 1 := by simp [growthSeq]
theorem sphere_subset_ball (x₀ : V) (i : ℕ) : G.sphere x₀ i ⊆ G.ball x₀ i := fun _ hy ↦ hy.le
theorem ball_succ_eq_union (x₀ : V) (i : ℕ) :
    G.ball x₀ (i + 1) = G.ball x₀ i ∪ G.sphere x₀ (i + 1) := by
  ext y; rw [mem_ball_iff, Set.mem_union, mem_ball_iff, mem_sphere_iff]
  rcases eq_or_ne (G.edist x₀ y) ⊤ with htop | hntop
  · rw [htop, top_le_iff, top_le_iff]
    exact ⟨fun h ↦ absurd h (ENat.natCast_ne_top (i + 1)), fun h ↦
      h.elim (fun h₁ ↦ absurd h₁ (ENat.natCast_ne_top i))
        (fun h₂ ↦ absurd h₂.symm (ENat.natCast_ne_top (i + 1)))⟩
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hntop
    rw [← hk, Nat.cast_le, Nat.cast_le, Nat.cast_inj]; omega
theorem disjoint_ball_sphere_succ (x₀ : V) (i : ℕ) :
    Disjoint (G.ball x₀ i) (G.sphere x₀ (i + 1)) := by
  rw [Set.disjoint_left]; intro y hyb hys
  rw [mem_ball_iff] at hyb; rw [mem_sphere_iff] at hys; rw [hys, Nat.cast_le] at hyb; omega
theorem Walk.length_le_weight {G : WeightedDirectedGraph V E} (p : G.Walk) :
    p.length ≤ p.weight := by
  rw [p.length_def, p.weight_def]
  induction p.edges with
  | nil => simp
  | cons e _ ih =>
    have := G.edgeWeight_pos e; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
end BasicBallAPI
end BallsAndGrowth
section PeriodicBallFiniteness
variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*) [AddCommGroup L]
  [AddAction L V] [AddAction L E] {n : ℕ}

/-- On a periodic graph, every metric ball `G.ball x₀ i` is finite. -/
theorem finite_ball [hG : G.IsPeriodicGraph L n] (x₀ : V) (i : ℕ) : (G.ball x₀ i).Finite := by
  have : Finite (QuotVertex L V) := hG.finite_quotient_vertex
  have : Finite (QuotEdge L E) := hG.finite_quotient_edge
  let S : Set (G.quotientGraph L).Walk := {q | q.length ≤ i ∧ q.src = quotVertexMk L x₀}
  have hfinS : S.Finite := ((G.quotientGraph L).finite_setOf_length_le i).subset fun _ hq ↦ hq.1
  have : Finite S := hfinS.to_subtype; let f : S → V := fun q ↦ (G.liftWalk L q.1 x₀ q.2.2).tgt
  refine (Set.finite_range f).subset fun y hy ↦ ?_; rw [mem_ball_iff] at hy
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top i) hy)
  rw [← hk] at hy; have hki : k ≤ i := Nat.cast_le.mp hy
  obtain ⟨p, hps, hpt, hpw⟩ := exists_walk_of_edist_eq_coe hk.symm; let q := p.toQuotient L
  have hqS : q ∈ S :=
    ⟨by rw [Walk.toQuotient_length]; exact p.length_le_weight.trans (hpw ▸ hki), by simp [q, hps]⟩
  exact ⟨⟨q, hqS⟩, by dsimp only [f]; rw [← G.eq_liftWalk hqS.2 rfl hps, hpt]⟩
/-- On a periodic graph, every metric sphere `G.sphere x₀ i` is finite. -/
theorem finite_sphere [G.IsPeriodicGraph L n] (x₀ : V) (i : ℕ) : (G.sphere x₀ i).Finite :=
  (G.finite_ball L x₀ i).subset (G.sphere_subset_ball x₀ i)
theorem cumulativeGrowth_succ [G.IsPeriodicGraph L n] (x₀ : V) (i : ℕ) :
    G.cumulativeGrowth x₀ (i + 1) = G.cumulativeGrowth x₀ i + G.growthSeq x₀ (i + 1) := by
  rw [cumulativeGrowth_def, G.ball_succ_eq_union x₀ i,
    Set.ncard_union_eq (G.disjoint_ball_sphere_succ x₀ i) (G.finite_ball L x₀ i)
      (G.finite_sphere L x₀ (i + 1)), ← cumulativeGrowth_def, ← growthSeq_def]
/-- Cumulative growth equals the partial sum of the growth sequence up to radius `i`. -/
theorem cumulativeGrowth_eq_sum_growthSeq [G.IsPeriodicGraph L n] (x₀ : V) (i : ℕ) :
    G.cumulativeGrowth x₀ i = ∑ j ∈ Finset.range (i + 1), G.growthSeq x₀ j := by
  induction i with
  | zero => simp
  | succ i ih => rw [G.cumulativeGrowth_succ L x₀ i, Finset.sum_range_succ, ih]
/-- Generating-series relation `(1 - X) * cumulativeGrowthSeries = growthSeries`. -/
theorem one_sub_X_mul_cumulativeGrowthSeries [G.IsPeriodicGraph L n] (x₀ : V) :
    (1 - PowerSeries.X) * G.cumulativeGrowthSeries x₀ = G.growthSeries x₀ := by
  ext i; rw [sub_mul, one_mul, map_sub, coeff_cumulativeGrowthSeries, coeff_growthSeries]
  cases i with
  | zero => simp
  | succ i =>
    have hX : PowerSeries.coeff (i + 1) (PowerSeries.X * G.cumulativeGrowthSeries x₀) =
        (G.cumulativeGrowth x₀ i : ℤ) := by
      rw [← pow_one (PowerSeries.X : PowerSeries ℤ), PowerSeries.coeff_X_pow_mul]; simp
    rw [hX, G.cumulativeGrowth_succ L x₀ i]; push_cast; ring
end PeriodicBallFiniteness
end WeightedDirectedGraph

end Papers.arxiv_2310_19569
