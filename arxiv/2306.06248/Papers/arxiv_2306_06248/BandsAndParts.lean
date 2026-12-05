module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achintya Raya Polavarapu, Vladimir G.
   Troitsky, "A representation of sup-completion", arXiv:2306.06248v1,
   https://arxiv.org/abs/2306.06248v1, DOI: https://doi.org/10.1090/proc/16796. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.VectorLattice.Band
public import Papers.arxiv_2306_06248.SupCompletion

/-!
# Positive Cones, Clopen–Band Duality, Finite/Infinite Parts, and Riesz Decomposition

Applications of the functional representation of the sup-completion from Section 4 of
Polavarapu–Troitsky (*A representation of sup-completion*, `arXiv:2306.06248`), proved under
standard Lean axioms:

1. **Positive cones and order-dense sublattices**: identification of `(FuncSupCompletion ρ)₊` with
   `{u : C(K, EReal) | 0 ≤ u}`, cone embedding `FuncSupCompletion.ofCInftyNonneg`, composition
   `OrderDenseRieszRep.compOrderDense` along order-dense Riesz sublattices, equality of positive
   cones `(Y^s)₊ = (X^s)₊`, and surjectivity when `Y^s = X^s`
   (`surjective_of_supCompletion_range_eq`).
2. **Maeda–Ogasawara clopen–band correspondence and band projections**: clopen support
   `supportClopen`, band projections `clopenBandProj`, bands `clopenBand`, the order isomorphism
   `clopenBandOrderIso : Clopens K ≃o {B : Submodule ℝ X // IsBand B}`, universal completion
   representation `clopenBandRieszRep` in `CInfty U`, clopen projections
   `FuncSupCompletion.clopenProj` on `X^s`, and principal band projections `principalBandOnX` and
   `FuncSupCompletion.principalProj`.
3. **Finite and infinite parts in `X^s`**: decomposition `u = u.finitePart + u.infinitePart` along
   `u.finiteClopen = closure {t | u t < ⊤}`, lift `FuncSupCompletion.finitePartCInfty : CInfty K`,
   disjointness, and characterizations of membership in `CInfty K`.
4. **Functional Riesz decomposition in `X^s`**: `x = y + z` with `y ≤ u` and `z ≤ v` whenever
   `x ≤ u + v` and `0 ≤ v` in `FuncSupCompletion ρ` (`FuncSupCompletion.exists_add_eq_of_le_add`).

## Main declarations

- `Papers.«arxiv-2306.06248».FuncSupCompletion.image_toContinuousMap_nonneg`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.ofCInftyNonneg`,
  `Papers.«arxiv-2306.06248».OrderDenseRieszRep.compOrderDense`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.mapCompOrderDense`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.image_toContinuousMap_nonneg_compOrderDense`,
  `Papers.«arxiv-2306.06248».surjective_of_supCompletion_range_eq`
- `Papers.«arxiv-2306.06248».supportClopen`, `Papers.«arxiv-2306.06248».clopenBandProj`,
  `Papers.«arxiv-2306.06248».clopenBand`, `Papers.«arxiv-2306.06248».isBand_clopenBand`,
  `Papers.«arxiv-2306.06248».isProjectionBand_clopenBand`,
  `Papers.«arxiv-2306.06248».clopenBandProj_eq_bandProj`,
  `Papers.«arxiv-2306.06248».clopenBandOrderIso`, `Papers.«arxiv-2306.06248».clopenBandRieszRep`
- `Papers.«arxiv-2306.06248».FuncSupCompletion.clopenProj`,
  `Papers.«arxiv-2306.06248».principalBandOnX`,
  `Papers.«arxiv-2306.06248».clopenBand_supportClopen_eq_principalBand`,
  `Papers.«arxiv-2306.06248».principalBandOnX_ofX_eq_bandProj`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.principalProj`
- `Papers.«arxiv-2306.06248».FuncSupCompletion.finiteClopen`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.finitePart`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.finitePartCInfty`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.infinitePart`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.finitePart_add_infinitePart`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.exists_cInfty_eq_iff_infinitePart_eq_zero`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.exists_cInfty_eq_iff_finitePart_eq_self`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.exists_add_eq_of_le_add`

## Source correspondence

- Section 4 (`main.tex`, lines 526–540):
  `FuncSupCompletion.image_toContinuousMap_nonneg`, `FuncSupCompletion.ofCInftyNonneg`,
  `OrderDenseRieszRep.compOrderDense`, `FuncSupCompletion.mapCompOrderDense`,
  `FuncSupCompletion.image_toContinuousMap_nonneg_compOrderDense`,
  `surjective_of_supCompletion_range_eq`.
- Section 4 (`main.tex`, lines 556–579): `supportClopen`,
  `clopenBandProj`, `clopenBand`, `clopenBandOrderIso`, `clopenBandRieszRep`,
  `FuncSupCompletion.clopenProj`, `principalBandOnX`, `clopenBand_supportClopen_eq_principalBand`,
  `principalBandOnX_ofX_eq_bandProj`, `FuncSupCompletion.principalProj`.
- Section 4 (`main.tex`, lines 582–596):
  `FuncSupCompletion.finiteClopen`, `FuncSupCompletion.finitePart`,
  `FuncSupCompletion.finitePartCInfty`, `FuncSupCompletion.infinitePart`,
  `FuncSupCompletion.finitePart_add_infinitePart`,
  `FuncSupCompletion.abs_finitePart_inf_infinitePart`,
  `FuncSupCompletion.exists_cInfty_eq_iff_infinitePart_eq_zero`,
  `FuncSupCompletion.exists_cInfty_eq_iff_finitePart_eq_self`.
- Section 4, `\label{RDPs}` (`main.tex`, lines 600–630):
  `FuncSupCompletion.exists_add_eq_of_le_add`.
-/

public section

namespace Papers.arxiv_2306_06248

open Set TopologicalSpace
open scoped NNReal Topology Papers.arxiv_2306_06248

/-! ### Part 1: Nonnegative Cones and Order-Dense Sublattices -/

namespace FuncSupCompletion

section NonnegCone

variable {K X : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
  [AddCommGroup X] [Lattice X] [Module ℝ X] {ρ : OrderDenseRieszRep K X}

private lemma eq_of_eqOn_dense' {u v : FuncSupCompletion ρ} {U : Set K} (hU : Dense U)
    (huv : ∀ t ∈ U, u t = v t) : u = v :=
  FuncSupCompletion.ext <| DFunLike.coe_injective <|
    Continuous.ext_on hU u.toContinuousMap.continuous v.toContinuousMap.continuous huv

@[simp] lemma ofNonneg_nonneg {u : C(K, EReal)} (hu : 0 ≤ u) :
    (0 : FuncSupCompletion ρ) ≤ ofNonneg hu := hu

/-- Every nonnegative continuous map `K → EReal` belongs to `FuncSupCompletion ρ`: the image of the
nonnegative cone under `toContinuousMap` is `{u : C(K, EReal) | 0 ≤ u}`. -/
theorem image_toContinuousMap_nonneg (ρ : OrderDenseRieszRep K X) :
    FuncSupCompletion.toContinuousMap '' {u : FuncSupCompletion ρ | 0 ≤ u} =
      {u : C(K, EReal) | 0 ≤ u} := by
  ext w; refine ⟨?_, fun hw ↦ ⟨ofNonneg hw, hw, toContinuousMap_ofNonneg hw⟩⟩
  rintro ⟨u, hu, rfl⟩; exact hu

/-- Canonical embedding of the nonnegative cone of `CInfty K` into `FuncSupCompletion ρ`. -/
noncomputable def ofCInftyNonneg {g : CInfty K} (hg : 0 ≤ g) : FuncSupCompletion ρ :=
  FuncSupCompletion.ofNonneg (show (0 : C(K, EReal)) ≤ g.toContinuousMap from hg)

lemma ofCInftyNonneg_def {g : CInfty K} (hg : 0 ≤ g) :
    (ofCInftyNonneg hg : FuncSupCompletion ρ) =
      FuncSupCompletion.ofNonneg (show (0 : C(K, EReal)) ≤ g.toContinuousMap from hg) := by rfl

@[simp, grind =] lemma ofCInftyNonneg_apply {g : CInfty K} (hg : 0 ≤ g) (t : K) :
    (ofCInftyNonneg hg : FuncSupCompletion ρ) t = g t := by rfl

@[simp, grind =] lemma toContinuousMap_ofCInftyNonneg {g : CInfty K} (hg : 0 ≤ g) :
    (ofCInftyNonneg hg : FuncSupCompletion ρ).toContinuousMap = g.toContinuousMap := by rfl

@[simp] lemma ofCInftyNonneg_nonneg {g : CInfty K} (hg : 0 ≤ g) :
    (0 : FuncSupCompletion ρ) ≤ ofCInftyNonneg hg := hg

@[simp] lemma ofCInftyNonneg_zero :
    (ofCInftyNonneg (le_rfl : (0 : CInfty K) ≤ 0) : FuncSupCompletion ρ) = 0 :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- Embedding `(CInfty K)₊ → FuncSupCompletion ρ` preserves addition. -/
theorem ofCInftyNonneg_add {g₁ g₂ : CInfty K} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    (ofCInftyNonneg (add_nonneg hg₁ hg₂) : FuncSupCompletion ρ) =
      ofCInftyNonneg hg₁ + ofCInftyNonneg hg₂ := by
  refine eq_of_eqOn_dense'
    (g₁.dense_finiteLocus.inter_of_isOpen_left g₂.dense_finiteLocus g₁.isOpen_finiteLocus)
    fun t ⟨ht₁, ht₂⟩ ↦ ?_
  have hb₁ : ⊥ < (ofCInftyNonneg hg₁ : FuncSupCompletion ρ) t :=
    bot_lt_iff_ne_bot.mpr (CInfty.mem_finiteLocus_iff.mp ht₁).1
  have hb₂ : ⊥ < (ofCInftyNonneg hg₂ : FuncSupCompletion ρ) t :=
    bot_lt_iff_ne_bot.mpr (CInfty.mem_finiteLocus_iff.mp ht₂).1
  rw [ofCInftyNonneg_apply, CInfty.add_apply_of_mem ⟨ht₁, ht₂⟩,
    add_apply_of_gt_bot hb₁ hb₂, ofCInftyNonneg_apply, ofCInftyNonneg_apply]

/-- Embedding `(CInfty K)₊ → FuncSupCompletion ρ` is `ℝ≥0`-homogeneous. -/
theorem ofCInftyNonneg_smul (r : ℝ≥0) {g : CInfty K} (hg : 0 ≤ g) :
    (ofCInftyNonneg (smul_nonneg r.coe_nonneg hg) : FuncSupCompletion ρ) =
      r • ofCInftyNonneg hg :=
  DFunLike.ext _ _ fun _ ↦ by simp [FuncSupCompletion.smul_apply, CInfty.smul_apply]

@[simp] lemma ofCInftyNonneg_le_iff {g₁ g₂ : CInfty K} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    (ofCInftyNonneg hg₁ : FuncSupCompletion ρ) ≤ ofCInftyNonneg hg₂ ↔ g₁ ≤ g₂ := by
  rw [← toContinuousMap_le_toContinuousMap, toContinuousMap_ofCInftyNonneg,
    toContinuousMap_ofCInftyNonneg, CInfty.toContinuousMap_le_toContinuousMap]

/-- The canonical cone inclusion `{g : CInfty K // 0 ≤ g} → FuncSupCompletion ρ` is injective. -/
theorem ofCInftyNonneg_injective (ρ : OrderDenseRieszRep K X) :
    Function.Injective
      (fun g : {g : CInfty K // 0 ≤ g} ↦ (ofCInftyNonneg g.2 : FuncSupCompletion ρ)) :=
  fun _ _ h ↦ Subtype.ext <| CInfty.toContinuousMap_injective <| by
    simpa using congrArg toContinuousMap h

end NonnegCone

end FuncSupCompletion

section OrderDenseSublattice

variable {K X Y : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
  [AddCommGroup X] [Lattice X] [Module ℝ X] [AddCommGroup Y] [Lattice Y] [Module ℝ Y]

/-- Composing `ρ : OrderDenseRieszRep K X` with an injective Riesz homomorphism `ι : Y →ₗ[ℝ] X`
whose image is order dense in `X` yields an order-dense Riesz representation of `Y` in
`CInfty K`. -/
noncomputable def OrderDenseRieszRep.compOrderDense (ρ : OrderDenseRieszRep K X) (ι : Y →ₗ[ℝ] X)
    (hι_inj : Function.Injective ι) (hι_sup : ∀ y₁ y₂ : Y, ι (y₁ ⊔ y₂) = ι y₁ ⊔ ι y₂)
    (hι_dense : ∀ x : X, 0 < x → ∃ y : Y, 0 < ι y ∧ ι y ≤ x) : OrderDenseRieszRep K Y where
  toLinearMap := ρ.toLinearMap.comp ι
  isOrderDense := isOrderDenseRieszRep_iff.mpr
    ⟨ρ.injective.comp hι_inj, fun y₁ y₂ ↦ by simp [hι_sup], fun g hg ↦ by
      obtain ⟨x, hx_pos, hx_le⟩ := ρ.exists_pos_le hg
      obtain ⟨y, hy_pos, hy_le⟩ := hι_dense x (ρ.lt_iff.mp (by simpa using hx_pos))
      exact ⟨y, by simpa using ρ.lt_iff.mpr hy_pos, (ρ.le_iff.mpr hy_le).trans hx_le⟩⟩

@[simp, grind =] lemma OrderDenseRieszRep.compOrderDense_apply (ρ : OrderDenseRieszRep K X)
    (ι : Y →ₗ[ℝ] X) (hι_inj : Function.Injective ι)
    (hι_sup : ∀ y₁ y₂ : Y, ι (y₁ ⊔ y₂) = ι y₁ ⊔ ι y₂)
    (hι_dense : ∀ x : X, 0 < x → ∃ y : Y, 0 < ι y ∧ ι y ≤ x) (y : Y) :
    ρ.compOrderDense ι hι_inj hι_sup hι_dense y = ρ (ι y) := by rfl

namespace FuncSupCompletion

variable (ρ : OrderDenseRieszRep K X) (ι : Y →ₗ[ℝ] X) (hι_inj : Function.Injective ι)
  (hι_sup : ∀ y₁ y₂ : Y, ι (y₁ ⊔ y₂) = ι y₁ ⊔ ι y₂)
  (hι_dense : ∀ x : X, 0 < x → ∃ y : Y, 0 < ι y ∧ ι y ≤ x)

/-- Canonical inclusion of `FuncSupCompletion (ρ.compOrderDense ...)` into `FuncSupCompletion ρ`
preserving the underlying continuous map `K → EReal`. -/
noncomputable def mapCompOrderDense
    (u : FuncSupCompletion (ρ.compOrderDense ι hι_inj hι_sup hι_dense)) : FuncSupCompletion ρ where
  toContinuousMap := u.toContinuousMap
  exists_le := by obtain ⟨y, hy⟩ := u.exists_le; exact ⟨ι y, by simpa using hy⟩

@[simp, grind =] lemma toContinuousMap_mapCompOrderDense
    (u : FuncSupCompletion (ρ.compOrderDense ι hι_inj hι_sup hι_dense)) :
    (mapCompOrderDense ρ ι hι_inj hι_sup hι_dense u).toContinuousMap = u.toContinuousMap := by rfl

@[simp, grind =] lemma mapCompOrderDense_apply
    (u : FuncSupCompletion (ρ.compOrderDense ι hι_inj hι_sup hι_dense)) (t : K) :
    mapCompOrderDense ρ ι hι_inj hι_sup hι_dense u t = u t := by rfl

/-- `mapCompOrderDense` is injective. -/
theorem mapCompOrderDense_injective :
    Function.Injective (mapCompOrderDense ρ ι hι_inj hι_sup hι_dense) :=
  fun u₁ u₂ h ↦ DFunLike.ext u₁ u₂ fun t ↦ by simpa using DFunLike.congr_fun h t

@[simp] lemma mapCompOrderDense_zero : mapCompOrderDense ρ ι hι_inj hι_sup hι_dense 0 = 0 :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- `mapCompOrderDense` preserves cone addition. -/
theorem mapCompOrderDense_add
    (u₁ u₂ : FuncSupCompletion (ρ.compOrderDense ι hι_inj hι_sup hι_dense)) :
    mapCompOrderDense ρ ι hι_inj hι_sup hι_dense (u₁ + u₂) =
      mapCompOrderDense ρ ι hι_inj hι_sup hι_dense u₁ +
        mapCompOrderDense ρ ι hι_inj hι_sup hι_dense u₂ := by
  refine eq_of_eqOn_dense' (u₁.dense_gt_bot.inter_of_isOpen_left u₂.dense_gt_bot u₁.isOpen_gt_bot)
    fun t ⟨ht₁, ht₂⟩ ↦ ?_
  rw [mapCompOrderDense_apply, add_apply_of_gt_bot ht₁ ht₂,
    add_apply_of_gt_bot (by simpa using ht₁) (by simpa using ht₂),
    mapCompOrderDense_apply, mapCompOrderDense_apply]

/-- `mapCompOrderDense` preserves `ℝ≥0`-scalar multiplication. -/
theorem mapCompOrderDense_smul (r : ℝ≥0)
    (u : FuncSupCompletion (ρ.compOrderDense ι hι_inj hι_sup hι_dense)) :
    mapCompOrderDense ρ ι hι_inj hι_sup hι_dense (r • u) =
      r • mapCompOrderDense ρ ι hι_inj hι_sup hι_dense u :=
  DFunLike.ext _ _ fun _ ↦ by simp

@[simp] lemma mapCompOrderDense_le_iff
    {u₁ u₂ : FuncSupCompletion (ρ.compOrderDense ι hι_inj hι_sup hι_dense)} :
    mapCompOrderDense ρ ι hι_inj hι_sup hι_dense u₁ ≤
      mapCompOrderDense ρ ι hι_inj hι_sup hι_dense u₂ ↔ u₁ ≤ u₂ := by
  rw [← toContinuousMap_le_toContinuousMap, toContinuousMap_mapCompOrderDense,
    toContinuousMap_mapCompOrderDense, toContinuousMap_le_toContinuousMap]

/-- `mapCompOrderDense` preserves binary suprema. -/
theorem mapCompOrderDense_sup
    (u₁ u₂ : FuncSupCompletion (ρ.compOrderDense ι hι_inj hι_sup hι_dense)) :
    mapCompOrderDense ρ ι hι_inj hι_sup hι_dense (u₁ ⊔ u₂) =
      mapCompOrderDense ρ ι hι_inj hι_sup hι_dense u₁ ⊔
        mapCompOrderDense ρ ι hι_inj hι_sup hι_dense u₂ :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- `mapCompOrderDense` preserves binary infima. -/
theorem mapCompOrderDense_inf
    (u₁ u₂ : FuncSupCompletion (ρ.compOrderDense ι hι_inj hι_sup hι_dense)) :
    mapCompOrderDense ρ ι hι_inj hι_sup hι_dense (u₁ ⊓ u₂) =
      mapCompOrderDense ρ ι hι_inj hι_sup hι_dense u₁ ⊓
        mapCompOrderDense ρ ι hι_inj hι_sup hι_dense u₂ :=
  DFunLike.ext _ _ fun _ ↦ by simp

@[simp] lemma mapCompOrderDense_ofX (y : Y) :
    mapCompOrderDense ρ ι hι_inj hι_sup hι_dense
      (ofX (ρ.compOrderDense ι hι_inj hι_sup hι_dense) y) = ofX ρ (ι y) :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- For any order-dense sublattice `Y` of `X`, the nonnegative cones `(Y^s)₊` and `(X^s)₊` coincide
inside `C(K, EReal)`. -/
theorem image_toContinuousMap_nonneg_compOrderDense :
    FuncSupCompletion.toContinuousMap ''
      {u : FuncSupCompletion (ρ.compOrderDense ι hι_inj hι_sup hι_dense) | 0 ≤ u} =
    FuncSupCompletion.toContinuousMap '' {u : FuncSupCompletion ρ | 0 ≤ u} := by
  rw [image_toContinuousMap_nonneg, image_toContinuousMap_nonneg]

end FuncSupCompletion

end OrderDenseSublattice

section OrderDenseSublatticeEq

variable {K X Y : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
  [AddCommGroup X] [ConditionallyCompleteLattice X] [Module ℝ X]
  [AddCommGroup Y] [ConditionallyCompleteLattice Y] [Module ℝ Y]

/-- If `Y` is a Dedekind complete order-dense sublattice of a Dedekind complete vector lattice `X`
whose functional sup-completions `Y^s` and `X^s` have the same underlying functions in
`C(K, EReal)`, then `ι : Y →ₗ[ℝ] X` is surjective (`Y = X`). -/
theorem surjective_of_supCompletion_range_eq (ρ : OrderDenseRieszRep K X) (ι : Y →ₗ[ℝ] X)
    (hι_inj : Function.Injective ι) (hι_sup : ∀ y₁ y₂ : Y, ι (y₁ ⊔ y₂) = ι y₁ ⊔ ι y₂)
    (hι_dense : ∀ x : X, 0 < x → ∃ y : Y, 0 < ι y ∧ ι y ≤ x)
    (hrange :
      Set.range (FuncSupCompletion.toContinuousMap
        (ρ := ρ.compOrderDense ι hι_inj hι_sup hι_dense)) =
      Set.range (FuncSupCompletion.toContinuousMap (ρ := ρ))) :
    Function.Surjective ι := by
  let ρY := ρ.compOrderDense ι hι_inj hι_sup hι_dense
  have hnonpos : ∀ g : X, ρ g ≤ 0 → ∃ y : Y, ι y = g := fun g hg ↦ by
    obtain ⟨w, hw⟩ : (FuncSupCompletion.ofX ρ g).toContinuousMap ∈
        Set.range (FuncSupCompletion.toContinuousMap (ρ := ρY)) := by
      rw [hrange]; exact ⟨FuncSupCompletion.ofX ρ g, rfl⟩
    have hw_le : w ≤ 0 := FuncSupCompletion.toContinuousMap_le_toContinuousMap.mp (hw ▸ hg)
    obtain ⟨y, hy⟩ := (FuncSupCompletion.isAddUnit_iff_mem_range_ofX w).mp
      (IsSupCompletion.isAddUnit_of_le isAddUnit_zero hw_le)
    refine ⟨y, ρ.injective (CInfty.toContinuousMap_injective ?_)⟩
    have h1 : (ρY y).toContinuousMap = (ρ g).toContinuousMap :=
      (congrArg FuncSupCompletion.toContinuousMap hy).trans hw
    simpa [ρY] using h1
  intro f
  obtain ⟨y₁, hy₁⟩ := hnonpos (-(f ⊔ 0))
    (by rw [map_neg, ρ.map_sup, map_zero, neg_nonpos]; exact le_sup_right)
  obtain ⟨y₂, hy₂⟩ := hnonpos (-((-f) ⊔ 0))
    (by rw [map_neg, ρ.map_sup, map_zero, neg_nonpos]; exact le_sup_right)
  refine ⟨-y₁ + y₂, ?_⟩
  rw [map_add, map_neg, hy₁, hy₂, neg_neg, ← sub_eq_add_neg]
  exact ρ.injective (by
    rw [map_sub, ρ.map_sup, ρ.map_sup, map_neg, map_zero, ← posPart_def, ← negPart_def,
      posPart_sub_negPart])

end OrderDenseSublatticeEq

/-! ### Part 2: Maeda–Ogasawara Clopen–Band Correspondence and Band Projections -/

section SupportClopen

variable {K : Type*} [TopologicalSpace K] [ExtremallyDisconnected K]

/-- Clopen support $\overline{\{t \in K \mid u(t) \ne 0\}}$ of `u : C(K, EReal)` on an extremally
disconnected space `K`. -/
def supportClopen (u : C(K, EReal)) : Clopens K :=
  ⟨closure {t : K | u t ≠ 0}, isClosed_closure,
    ExtremallyDisconnected.open_closure _ (isOpen_ne_fun u.continuous continuous_const)⟩

lemma supportClopen_def (u : C(K, EReal)) :
    supportClopen u =
      ⟨closure {t : K | u t ≠ 0}, isClosed_closure,
        ExtremallyDisconnected.open_closure _ (isOpen_ne_fun u.continuous continuous_const)⟩ := by
  rfl

@[simp] lemma coe_supportClopen (u : C(K, EReal)) :
    (supportClopen u : Set K) = closure {t : K | u t ≠ 0} := by rfl

lemma mem_supportClopen_of_ne_zero {u : C(K, EReal)} {t : K} (ht : u t ≠ 0) :
    t ∈ supportClopen u := subset_closure ht

lemma apply_eq_zero_of_notMem_supportClopen {u : C(K, EReal)} {t : K}
    (ht : t ∉ supportClopen u) : u t = 0 := by
  by_contra hne; exact ht (mem_supportClopen_of_ne_zero hne)

@[simp] lemma supportClopen_zero : supportClopen (0 : C(K, EReal)) = ⊥ := by ext t; simp

/-- `supportClopen u ≤ U` if and only if `u` vanishes outside `U`. -/
theorem supportClopen_le_iff {u : C(K, EReal)} {U : Clopens K} :
    supportClopen u ≤ U ↔ ∀ t ∉ U, u t = 0 := by
  change (supportClopen u : Set K) ⊆ (U : Set K) ↔ ∀ t ∉ U, u t = 0
  rw [coe_supportClopen, U.isClosed.closure_subset_iff]
  exact ⟨fun h t htU ↦ by by_contra hne; exact htU (h hne),
    fun h t hne ↦ by by_contra htU; exact hne (h t htU)⟩

@[simp] lemma supportClopen_clopenIndicator (U : Clopens K) :
    supportClopen (CInfty.clopenIndicator U).toContinuousMap = U := by
  apply SetLike.coe_injective; rw [coe_supportClopen]
  have hset : {s : K | (CInfty.clopenIndicator U).toContinuousMap s ≠ 0} = (U : Set K) := by
    ext s; by_cases hs : s ∈ U <;> simp [hs]
  rw [hset, U.isClosed.closure_eq]

end SupportClopen

section ClopenSubspaceInstances

/-- Every clopen subset `U : Clopens K` of a compact space `K` is compact. -/
scoped instance instCompactSpaceClopens {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (U : Clopens K) : CompactSpace U :=
  isCompact_iff_compactSpace.mp U.isClosed.isCompact

/-- Every clopen subset `U : Clopens K` of an extremally disconnected space `K` is extremally
disconnected. -/
scoped instance instExtremallyDisconnectedClopens {K : Type*} [TopologicalSpace K]
    [ExtremallyDisconnected K] (U : Clopens K) : ExtremallyDisconnected U where
  open_closure O hO := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    exact (ExtremallyDisconnected.open_closure _ (U.isOpen.isOpenMap_subtype_val O hO)).preimage
      continuous_subtype_val

end ClopenSubspaceInstances

section CInftyClopenHelpers

private noncomputable def extendClopenZeroMap {K : Type*} [TopologicalSpace K] (U : Clopens K)
    (g : C(U, EReal)) : C(K, EReal) where
  toFun t := by classical exact if ht : t ∈ U then g ⟨t, ht⟩ else 0
  continuous_toFun := by
    classical
    rw [continuous_def]; intro W hW
    have hopen : IsOpen (Subtype.val '' (g ⁻¹' W)) :=
      U.isOpen.isOpenMap_subtype_val _ (hW.preimage g.continuous)
    by_cases h0 : (0 : EReal) ∈ W
    · have hpre : (fun t : K ↦ if ht : t ∈ U then g ⟨t, ht⟩ else 0) ⁻¹' W =
          Subtype.val '' (g ⁻¹' W) ∪ (U : Set K)ᶜ := by
        ext t; by_cases ht : t ∈ U
        · simp [ht]
        · simp [ht, h0, show t ∉ (U : Set K) from ht]
      rw [hpre]; exact hopen.union U.isClosed.isOpen_compl
    · have hpre : (fun t : K ↦ if ht : t ∈ U then g ⟨t, ht⟩ else 0) ⁻¹' W =
          Subtype.val '' (g ⁻¹' W) := by
        ext t; by_cases ht : t ∈ U <;> simp [ht, h0]
      rw [hpre]; exact hopen

private lemma extendClopenZeroMap_of_mem {K : Type*} [TopologicalSpace K] (U : Clopens K)
    (g : C(U, EReal)) {t : K} (ht : t ∈ U) : extendClopenZeroMap U g t = g ⟨t, ht⟩ := by
  classical exact dite_eq_left_of_eq_true (eq_true ht)

private lemma extendClopenZeroMap_of_notMem {K : Type*} [TopologicalSpace K] (U : Clopens K)
    (g : C(U, EReal)) {t : K} (ht : t ∉ U) : extendClopenZeroMap U g t = 0 := by
  classical exact dite_eq_right_of_eq_false (eq_false ht)

private noncomputable def cInftyPullbackClopen {K : Type*} [TopologicalSpace K] (U : Clopens K)
    (f : CInfty K) : CInfty U where
  toContinuousMap := f.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩
  dense_finiteLocus := by
    rw [dense_iff_inter_open]; intro O hO ⟨t₀, ht₀⟩
    obtain ⟨s, ⟨t₁, ht₁O, rfl⟩, hsfin⟩ :=
      f.dense_finiteLocus.inter_open_nonempty (Subtype.val '' O)
        (U.isOpen.isOpenMap_subtype_val O hO) ⟨t₀.1, t₀, ht₀, rfl⟩
    exact ⟨t₁, ht₁O, hsfin⟩

private noncomputable def cInftyExtendClopenZero {K : Type*} [TopologicalSpace K] (U : Clopens K)
    (g : CInfty U) : CInfty K where
  toContinuousMap := extendClopenZeroMap U g.toContinuousMap
  dense_finiteLocus := by
    rw [dense_iff_inter_open]; intro O hO hOne
    by_cases hOU : (O ∩ (U : Set K)).Nonempty
    · obtain ⟨s₀, hs₀O, hs₀U⟩ := hOU
      obtain ⟨u₁, hu₁O, hu₁fin⟩ :=
        g.dense_finiteLocus.inter_open_nonempty (Subtype.val ⁻¹' O)
          (hO.preimage continuous_subtype_val) ⟨⟨s₀, hs₀U⟩, hs₀O⟩
      refine ⟨u₁.1, hu₁O, ?_⟩
      change extendClopenZeroMap U g.toContinuousMap u₁.1 ≠ ⊥ ∧
        extendClopenZeroMap U g.toContinuousMap u₁.1 ≠ ⊤
      rw [extendClopenZeroMap_of_mem U g.toContinuousMap u₁.2]; exact hu₁fin
    · obtain ⟨s₀, hs₀O⟩ := hOne
      have hs₀U : s₀ ∉ U := fun hs ↦ hOU ⟨s₀, hs₀O, hs⟩
      refine ⟨s₀, hs₀O, ?_⟩
      change extendClopenZeroMap U g.toContinuousMap s₀ ≠ ⊥ ∧
        extendClopenZeroMap U g.toContinuousMap s₀ ≠ ⊤
      rw [extendClopenZeroMap_of_notMem U g.toContinuousMap hs₀U]
      exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩

private lemma restrictClopen_comp {K : Type*} [TopologicalSpace K] (U V : Clopens K)
    (f : CInfty K) :
    CInfty.restrictClopen U (CInfty.restrictClopen V f) = CInfty.restrictClopen (U ⊓ V) f :=
  DFunLike.ext _ _ fun t ↦ by
    by_cases htU : t ∈ U <;> by_cases htV : t ∈ V
    · have htUV : t ∈ U ⊓ V := ⟨htU, htV⟩; simp [htU, htV, htUV]
    · have htUV : t ∉ U ⊓ V := fun h ↦ htV h.2; simp [htU, htV, htUV]
    · have htUV : t ∉ U ⊓ V := fun h ↦ htU h.1; simp [htU, htUV]
    · have htUV : t ∉ U ⊓ V := fun h ↦ htU h.1; simp [htU, htUV]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]

private lemma abs_restrictClopen_le (U : Clopens K) (f : CInfty K) :
    |CInfty.restrictClopen U f| ≤ |f| := by
  have habs : |CInfty.restrictClopen U f| = CInfty.restrictClopen U |f| :=
    DFunLike.ext _ _ fun t ↦ by
      change (CInfty.restrictClopen U f ⊔ -CInfty.restrictClopen U f) t =
        CInfty.restrictClopen U (f ⊔ -f) t
      by_cases ht : t ∈ U <;> simp [ht]
  rw [habs, CInfty.le_def]; intro t
  by_cases ht : t ∈ U
  · rw [CInfty.restrictClopen_of_mem U |f| ht]
  · rw [CInfty.restrictClopen_of_notMem U |f| ht]; exact (abs_nonneg f : (0 : CInfty K) ≤ |f|) t

private lemma clopenIndicator_add_compl (U : Clopens K) :
    CInfty.clopenIndicator U + CInfty.clopenIndicator Uᶜ = (1 : CInfty K) :=
  DFunLike.ext _ _ fun t ↦ by
    have h1b : (1 : EReal) ≠ ⊥ := EReal.coe_ne_bot (1 : ℝ)
    have h1t : (1 : EReal) ≠ ⊤ := EReal.coe_ne_top (1 : ℝ)
    have hf (V : Clopens K) : t ∈ (CInfty.clopenIndicator V).finiteLocus := by
      by_cases ht : t ∈ V <;>
        simp [CInfty.mem_finiteLocus_iff, ht, h1b, h1t, EReal.zero_ne_bot, EReal.zero_ne_top]
    rw [CInfty.add_apply_of_mem ⟨hf U, hf Uᶜ⟩]
    by_cases ht : t ∈ U
    · have ht' : t ∉ Uᶜ := fun h ↦ h ht
      simp [ht, ht']
    · have ht' : t ∈ Uᶜ := ht
      simp [ht, ht']

private lemma restrictClopen_add (U : Clopens K) (f g : CInfty K) :
    CInfty.restrictClopen U (f + g) = CInfty.restrictClopen U f + CInfty.restrictClopen U g := by
  rw [CInfty.restrictClopen_eq_mul_clopenIndicator, CInfty.restrictClopen_eq_mul_clopenIndicator,
    CInfty.restrictClopen_eq_mul_clopenIndicator, right_distrib]

private lemma restrictClopen_smul (U : Clopens K) (r : ℝ) (f : CInfty K) :
    CInfty.restrictClopen U (r • f) = r • CInfty.restrictClopen U f := by
  rw [CInfty.restrictClopen_eq_mul_clopenIndicator, CInfty.restrictClopen_eq_mul_clopenIndicator,
    smul_mul_assoc]

private lemma restrictClopen_add_compl (U : Clopens K) (f : CInfty K) :
    CInfty.restrictClopen U f + CInfty.restrictClopen Uᶜ f = f := by
  rw [CInfty.restrictClopen_eq_mul_clopenIndicator, CInfty.restrictClopen_eq_mul_clopenIndicator,
    ← left_distrib, clopenIndicator_add_compl, mul_one]

end CInftyClopenHelpers

section ClopenBandDefs

variable {K X : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
  [AddCommGroup X] [ConditionallyCompleteLattice X] [Module ℝ X]

/-- For every clopen `U : Clopens K` and `x : X`, there is a unique `y : X` whose representation in
`CInfty K` equals `CInfty.restrictClopen U (ρ x)`. -/
theorem existsUnique_clopenBandProj (ρ : OrderDenseRieszRep K X) (U : Clopens K) (x : X) :
    ∃! y : X, ρ y = CInfty.restrictClopen U (ρ x) := by
  obtain ⟨y, hy⟩ := ρ.isOrderDense.exists_eq_of_abs_le (abs_restrictClopen_le U (ρ x))
  exact ⟨y, hy, fun z hz ↦ ρ.injective (hz.trans hy.symm)⟩

/-- Band projection operator $P_U : X \to X$ associated with `U : Clopens K`, characterized by
$\rho(P_U x) = \rho(x) \cdot \mathbf{1}_U$. -/
noncomputable def clopenBandProj (ρ : OrderDenseRieszRep K X) (U : Clopens K) : X →ₗ[ℝ] X where
  toFun x := (existsUnique_clopenBandProj ρ U x).choose
  map_add' x y := ρ.injective <| by
    rw [(existsUnique_clopenBandProj ρ U (x + y)).choose_spec.1, map_add, map_add,
      (existsUnique_clopenBandProj ρ U x).choose_spec.1,
      (existsUnique_clopenBandProj ρ U y).choose_spec.1, restrictClopen_add]
  map_smul' r x := ρ.injective <| by
    rw [(existsUnique_clopenBandProj ρ U (r • x)).choose_spec.1, map_smul, RingHom.id_apply,
      map_smul, (existsUnique_clopenBandProj ρ U x).choose_spec.1, restrictClopen_smul]

lemma clopenBandProj_def (ρ : OrderDenseRieszRep K X) (U : Clopens K) (x : X) :
    clopenBandProj ρ U x = (existsUnique_clopenBandProj ρ U x).choose := by rfl

@[simp, grind =] theorem rieszRep_clopenBandProj (ρ : OrderDenseRieszRep K X) (U : Clopens K)
    (x : X) : ρ (clopenBandProj ρ U x) = CInfty.restrictClopen U (ρ x) :=
  (existsUnique_clopenBandProj ρ U x).choose_spec.1

/-- Algebraic product formula $\rho(P_U x) = \rho(x) \cdot \mathbf{1}_U$ in `CInfty K`. -/
theorem rieszRep_clopenBandProj_eq_mul_clopenIndicator (ρ : OrderDenseRieszRep K X) (U : Clopens K)
    (x : X) : ρ (clopenBandProj ρ U x) = ρ x * CInfty.clopenIndicator U := by
  rw [rieszRep_clopenBandProj, CInfty.restrictClopen_eq_mul_clopenIndicator]

/-- Composition of clopen band projections corresponds to intersection of clopens. -/
theorem clopenBandProj_comp (ρ : OrderDenseRieszRep K X) (U V : Clopens K) (x : X) :
    clopenBandProj ρ U (clopenBandProj ρ V x) = clopenBandProj ρ (U ⊓ V) x :=
  ρ.injective <| by simp [restrictClopen_comp]

@[simp] theorem clopenBandProj_idem (ρ : OrderDenseRieszRep K X) (U : Clopens K) (x : X) :
    clopenBandProj ρ U (clopenBandProj ρ U x) = clopenBandProj ρ U x := by
  rw [clopenBandProj_comp, inf_idem]

/-- Complementary clopen band projections sum to the identity on `X`. -/
theorem clopenBandProj_add_compl (ρ : OrderDenseRieszRep K X) (U : Clopens K) (x : X) :
    clopenBandProj ρ U x + clopenBandProj ρ Uᶜ x = x :=
  ρ.injective <| by
    rw [map_add, rieszRep_clopenBandProj, rieszRep_clopenBandProj, restrictClopen_add_compl]

/-- The subspace $B_U = \{x \in X \mid \mathrm{supp}(\rho x) \subseteq U\}$ associated with a
clopen subset `U : Clopens K`. -/
def clopenBand (ρ : OrderDenseRieszRep K X) (U : Clopens K) : Submodule ℝ X where
  carrier := {x : X | (supportClopen (ρ x).toContinuousMap : Set K) ⊆ U}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change supportClopen (ρ (x + y)).toContinuousMap ≤ U
    rw [supportClopen_le_iff]; intro t htU
    have hx0 : ρ x t = 0 := supportClopen_le_iff.mp hx t htU
    have hy0 : ρ y t = 0 := supportClopen_le_iff.mp hy t htU
    have hfx : t ∈ (ρ x).finiteLocus :=
      ⟨by simp [hx0, EReal.zero_ne_bot], by simp [hx0, EReal.zero_ne_top]⟩
    have hfy : t ∈ (ρ y).finiteLocus :=
      ⟨by simp [hy0, EReal.zero_ne_bot], by simp [hy0, EReal.zero_ne_top]⟩
    change ρ (x + y) t = 0
    rw [map_add, CInfty.add_apply_of_mem ⟨hfx, hfy⟩, hx0, hy0, add_zero]
  smul_mem' r x hx := by
    change supportClopen (ρ (r • x)).toContinuousMap ≤ U
    rw [supportClopen_le_iff]; intro t htU
    have hx0 : ρ x t = 0 := supportClopen_le_iff.mp hx t htU
    change ρ (r • x) t = 0
    rw [map_smul, CInfty.smul_apply, hx0, mul_zero]

lemma clopenBand_def (ρ : OrderDenseRieszRep K X) (U : Clopens K) :
    (clopenBand ρ U : Set X) =
      {x : X | (supportClopen (ρ x).toContinuousMap : Set K) ⊆ U} := by rfl

@[simp, grind =] lemma mem_clopenBand_iff {ρ : OrderDenseRieszRep K X} {U : Clopens K} {x : X} :
    x ∈ clopenBand ρ U ↔ supportClopen (ρ x).toContinuousMap ≤ U := by
  change (supportClopen (ρ x).toContinuousMap : Set K) ⊆ U ↔ _; rfl

/-- Membership in `clopenBand ρ U` is equivalent to vanishing of `ρ x` outside `U`. -/
theorem mem_clopenBand_iff_forall_notMem {ρ : OrderDenseRieszRep K X} {U : Clopens K} {x : X} :
    x ∈ clopenBand ρ U ↔ ∀ t ∉ U, ρ x t = 0 :=
  mem_clopenBand_iff.trans supportClopen_le_iff

/-- Membership in `clopenBand ρ U` is equivalent to being fixed by `clopenBandProj ρ U`. -/
theorem mem_clopenBand_iff_clopenBandProj_eq {ρ : OrderDenseRieszRep K X} {U : Clopens K}
    {x : X} : x ∈ clopenBand ρ U ↔ clopenBandProj ρ U x = x := by
  rw [mem_clopenBand_iff_forall_notMem, ← ρ.injective.eq_iff, rieszRep_clopenBandProj]
  refine ⟨fun h ↦ DFunLike.ext _ _ fun t ↦ ?_, fun h t htU ↦ ?_⟩
  · by_cases ht : t ∈ U
    · simp [ht]
    · simp [ht, h t ht]
  · rw [← h, CInfty.restrictClopen_of_notMem U (ρ x) htU]

private lemma clopenBandProj_mem_clopenBand (ρ : OrderDenseRieszRep K X) (U : Clopens K) (x : X) :
    clopenBandProj ρ U x ∈ clopenBand ρ U := by
  rw [mem_clopenBand_iff_clopenBandProj_eq, clopenBandProj_idem]

/-- Inclusion of clopen subsets of `K` corresponds to inclusion of clopen bands in `X`. -/
@[simp] theorem clopenBand_le_clopenBand_iff (ρ : OrderDenseRieszRep K X) {U V : Clopens K} :
    clopenBand ρ U ≤ clopenBand ρ V ↔ U ≤ V := by
  refine ⟨fun h t₀ ht₀U ↦ ?_,
    fun h _ hx ↦ mem_clopenBand_iff.mpr ((mem_clopenBand_iff.mp hx).trans h)⟩
  by_contra ht₀V
  let W : Clopens K := U ⊓ Vᶜ
  have ht₀W : t₀ ∈ W := ⟨ht₀U, ht₀V⟩
  have hW_pos : (0 : CInfty K) < CInfty.clopenIndicator W := by
    refine lt_of_le_of_ne (CInfty.le_def.mpr fun t ↦ ?_) fun hzero ↦ ?_
    · by_cases ht : t ∈ W <;> simp [ht]
    · have h1 := DFunLike.congr_fun hzero t₀; simp [ht₀W] at h1
  obtain ⟨x, hx_pos, hx_le⟩ := ρ.exists_pos_le hW_pos
  have hxW : ∀ t ∉ W, ρ x t = 0 := fun t htW ↦
    le_antisymm ((hx_le t).trans_eq (CInfty.clopenIndicator_of_notMem W htW)) (hx_pos.le t)
  have hxV : x ∈ clopenBand ρ V := h (mem_clopenBand_iff_forall_notMem.mpr fun t htU ↦
    hxW t fun htW ↦ htU htW.1)
  refine hx_pos.ne' (DFunLike.ext _ _ fun t ↦ ?_)
  by_cases htV : t ∈ V
  · simpa using hxW t fun htW ↦ htW.2 htV
  · simpa using mem_clopenBand_iff_forall_notMem.mp hxV t htV

end ClopenBandDefs

section ClopenBands

variable {K X : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
  [AddCommGroup X] [ConditionallyCompleteLattice X] [IsOrderedAddMonoid X] [Module ℝ X]

/-- The disjoint complement of `clopenBand ρ U` in `X` is `clopenBand ρ Uᶜ`. -/
theorem disjointComplement_clopenBand (ρ : OrderDenseRieszRep K X) (U : Clopens K) :
    VectorLattice.disjointComplement (clopenBand ρ U : Set X) = (clopenBand ρ Uᶜ : Set X) := by
  ext z; refine ⟨fun hz ↦ ?_, fun hz y hy ↦ ?_⟩
  · let b : X := clopenBandProj ρ U z
    have hle : |b| ≤ |z| := by
      rw [← ρ.le_iff, ρ.map_abs, ρ.map_abs, rieszRep_clopenBandProj]
      exact abs_restrictClopen_le U (ρ z)
    have hb0 : b = 0 := VectorLattice.disjoint_self_iff.mp
      (VectorLattice.disjoint_of_abs_le_left hle (hz b (clopenBandProj_mem_clopenBand ρ U z)))
    have hsum := clopenBandProj_add_compl ρ U z
    change b + clopenBandProj ρ Uᶜ z = z at hsum
    rw [hb0, zero_add] at hsum; rw [← hsum]
    exact clopenBandProj_mem_clopenBand ρ Uᶜ z
  · rw [VectorLattice.disjoint_iff, ← ρ.injective.eq_iff, ρ.map_inf, ρ.map_abs, ρ.map_abs, map_zero]
    refine DFunLike.ext _ _ fun t ↦ ?_
    by_cases ht : t ∈ U
    · have hz0 : ρ z t = 0 := mem_clopenBand_iff_forall_notMem.mp hz t (fun h ↦ h ht)
      have hz_abs : |ρ z| t = 0 := by change (ρ z ⊔ -ρ z) t = 0; simp [hz0]
      rw [CInfty.inf_apply, hz_abs, CInfty.zero_apply]
      exact min_eq_left ((abs_nonneg (ρ y) : (0 : CInfty K) ≤ |ρ y|) t)
    · have hy0 : ρ y t = 0 := mem_clopenBand_iff_forall_notMem.mp hy t ht
      have hy_abs : |ρ y| t = 0 := by change (ρ y ⊔ -ρ y) t = 0; simp [hy0]
      rw [CInfty.inf_apply, hy_abs, CInfty.zero_apply]
      exact min_eq_right ((abs_nonneg (ρ z) : (0 : CInfty K) ≤ |ρ z|) t)

variable [IsOrderedModule ℝ X]

/-- For every clopen `U : Clopens K`, `clopenBand ρ U` is a projection band in `X`. -/
theorem isProjectionBand_clopenBand (ρ : OrderDenseRieszRep K X) (U : Clopens K) :
    VectorLattice.IsProjectionBand (clopenBand ρ U) :=
  VectorLattice.isProjectionBand_of_decomp_nonneg fun x _ ↦
    ⟨clopenBandProj ρ U x, clopenBandProj_mem_clopenBand ρ U x, clopenBandProj ρ Uᶜ x,
      (disjointComplement_clopenBand ρ U).symm ▸ clopenBandProj_mem_clopenBand ρ Uᶜ x,
      (clopenBandProj_add_compl ρ U x).symm⟩

/-- For every clopen `U : Clopens K`, `clopenBand ρ U` is a band in `X`. -/
theorem isBand_clopenBand (ρ : OrderDenseRieszRep K X) (U : Clopens K) :
    VectorLattice.IsBand (clopenBand ρ U) :=
  (isProjectionBand_clopenBand ρ U).isBand

/-- `clopenBandProj ρ U` coincides with the canonical Riesz-space band projection onto
`clopenBand ρ U`. -/
theorem clopenBandProj_eq_bandProj (ρ : OrderDenseRieszRep K X) (U : Clopens K) :
    clopenBandProj ρ U =
      VectorLattice.bandProj (clopenBand ρ U) (isProjectionBand_clopenBand ρ U) := by
  ext x; symm
  exact VectorLattice.bandProj_eq_of_decomp (isProjectionBand_clopenBand ρ U)
    (clopenBandProj_mem_clopenBand ρ U x)
    ((disjointComplement_clopenBand ρ U).symm ▸ clopenBandProj_mem_clopenBand ρ Uᶜ x)
    (clopenBandProj_add_compl ρ U x).symm

private lemma exists_clopenBand_eq (ρ : OrderDenseRieszRep K X) {B : Submodule ℝ X}
    (hB : VectorLattice.IsBand B) : ∃ U : Clopens K, clopenBand ρ U = B := by
  let S₀ : Set K := ⋃ x ∈ B, {t : K | ρ x t ≠ 0}
  have hS₀_open : IsOpen S₀ :=
    isOpen_biUnion fun x _ ↦ isOpen_ne_fun (ρ x).toContinuousMap.continuous continuous_const
  let U : Clopens K :=
    ⟨closure S₀, isClosed_closure, ExtremallyDisconnected.open_closure S₀ hS₀_open⟩
  have hBU : B ≤ clopenBand ρ U := fun x hxB ↦
    mem_clopenBand_iff.mpr (closure_mono fun t ht ↦ mem_iUnion₂.mpr ⟨x, hxB, ht⟩)
  refine ⟨U, le_antisymm ?_ hBU⟩
  have hnonneg : ∀ w : X, 0 ≤ w → w ∈ clopenBand ρ U → w ∈ B := fun w hw0 hwU ↦ by
    let A : Set X := {b : X | b ∈ B ∧ 0 ≤ b ∧ b ≤ w}
    have hs : IsLUB A (sSup A) := isLUB_csSup ⟨0, B.zero_mem, le_rfl, hw0⟩ ⟨w, fun _ hb ↦ hb.2.2⟩
    set s : X := sSup A
    have hsB : s ∈ B := by refine hB.lub_mem ?_ hs; exact fun _ hb ↦ hb.1
    have hs0 : 0 ≤ s := hs.1 ⟨B.zero_mem, le_rfl, hw0⟩
    have hd_eq : s = w := by
      by_contra hne
      let d : X := w - s
      have hd_pos : 0 < d := sub_pos.mpr (lt_of_le_of_ne (hs.2 fun _ hb ↦ hb.2.2) hne)
      have hdU : d ∈ clopenBand ρ U := (clopenBand ρ U).sub_mem hwU (hBU hsB)
      have hρd_pos : 0 < ρ d := by simpa using ρ.lt_iff.mpr hd_pos
      have hex_t₀ : ∃ t₀ : K, 0 < ρ d t₀ := by
        by_contra! hall; exact hρd_pos.not_ge (CInfty.le_def.mpr hall)
      obtain ⟨t₀, ht₀_pos⟩ := hex_t₀
      have ht₀U : t₀ ∈ closure S₀ := by
        by_contra ht₀_not; exact ht₀_pos.ne' (mem_clopenBand_iff_forall_notMem.mp hdU t₀ ht₀_not)
      obtain ⟨t₁, ht₁_pos, ht₁S₀⟩ := mem_closure_iff.mp ht₀U {t : K | 0 < ρ d t}
        (isOpen_Ioi.preimage (ρ d).toContinuousMap.continuous) ht₀_pos
      obtain ⟨x, hxB, hx_ne⟩ := mem_iUnion₂.mp ht₁S₀
      have hx'_pos : 0 < ρ |x| t₁ := by
        rw [ρ.map_abs]
        refine lt_of_le_of_ne ((abs_nonneg (ρ x) : (0 : CInfty K) ≤ |ρ x|) t₁) fun h0 ↦ hx_ne ?_
        have h1 : ρ x t₁ ≤ 0 := ((le_abs_self (ρ x)) t₁).trans_eq h0.symm
        have h2 : (-ρ x) t₁ ≤ 0 := ((neg_le_abs (ρ x)) t₁).trans_eq h0.symm
        rw [CInfty.neg_apply] at h2
        cases hv : ρ x t₁ with
        | bot => rw [hv] at h2; simp at h2
        | coe r =>
          rw [hv, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1
          rw [hv, ← EReal.coe_neg, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h2
          exact EReal.coe_eq_zero.mpr (by linarith)
        | top => rw [hv] at h1; simp at h1
      let y : X := d ⊓ |x|
      have hy0 : 0 ≤ y := le_inf hd_pos.le (abs_nonneg x)
      have hyB : y ∈ B :=
        hB.isOrderIdeal.mem_of_nonneg_of_le hy0 inf_le_right (hB.isOrderIdeal.abs_mem hxB)
      have hsyA : s + y ∈ A := ⟨B.add_mem hsB hyB, add_nonneg hs0 hy0,
        (add_le_add_right inf_le_left s).trans_eq (add_sub_cancel s w)⟩
      have hy_eq0 : y = 0 := le_antisymm (by simpa using add_le_add_right (hs.1 hsyA) (-s)) hy0
      have hy_pos_t₁ : 0 < ρ y t₁ := by rw [ρ.map_inf]; exact lt_inf_iff.mpr ⟨ht₁_pos, hx'_pos⟩
      exact hy_pos_t₁.ne' (by simp [hy_eq0])
    exact hd_eq ▸ hsB
  intro z hzU
  have hIU := (isBand_clopenBand ρ U).isOrderIdeal
  rw [← posPart_sub_negPart z]
  exact B.sub_mem (hnonneg z⁺ (posPart_nonneg z) (hIU.posPart_mem hzU))
    (hnonneg z⁻ (negPart_nonneg z) (hIU.negPart_mem hzU))

/-- Maeda–Ogasawara clopen–band order isomorphism: `U ↦ clopenBand ρ U` is an order isomorphism
between clopen subsets of `K` and bands of `X`. -/
noncomputable def clopenBandOrderIso (ρ : OrderDenseRieszRep K X) :
    Clopens K ≃o {B : Submodule ℝ X // VectorLattice.IsBand B} where
  toFun U := ⟨clopenBand ρ U, isBand_clopenBand ρ U⟩
  invFun B := (exists_clopenBand_eq ρ B.2).choose
  left_inv U := by
    have h := (exists_clopenBand_eq ρ (isBand_clopenBand ρ U)).choose_spec
    exact le_antisymm ((clopenBand_le_clopenBand_iff ρ).mp h.le)
      ((clopenBand_le_clopenBand_iff ρ).mp h.ge)
  right_inv B := Subtype.ext (exists_clopenBand_eq ρ B.2).choose_spec
  map_rel_iff' := clopenBand_le_clopenBand_iff ρ

@[simp] lemma clopenBandOrderIso_apply_coe (ρ : OrderDenseRieszRep K X) (U : Clopens K) :
    ((clopenBandOrderIso ρ U : {B : Submodule ℝ X // VectorLattice.IsBand B}) : Submodule ℝ X) =
      clopenBand ρ U := by rfl

/-- Sublattice structure on `clopenBand ρ U` inherited from `X`. -/
noncomputable instance instLatticeClopenBand (ρ : OrderDenseRieszRep K X) (U : Clopens K) :
    Lattice (clopenBand ρ U) where
  __ := (inferInstance : PartialOrder (clopenBand ρ U))
  sup x y := ⟨x.1 ⊔ y.1, (isBand_clopenBand ρ U).isOrderIdeal.sup_mem x.2 y.2⟩
  inf x y := ⟨x.1 ⊓ y.1, (isBand_clopenBand ρ U).isOrderIdeal.inf_mem x.2 y.2⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ := sup_le h₁ h₂
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ := le_inf h₁ h₂

@[simp] lemma coe_clopenBand_sup (ρ : OrderDenseRieszRep K X) (U : Clopens K)
    (x y : clopenBand ρ U) : ((x ⊔ y : clopenBand ρ U) : X) = (x : X) ⊔ (y : X) := by rfl

@[simp] lemma coe_clopenBand_inf (ρ : OrderDenseRieszRep K X) (U : Clopens K)
    (x y : clopenBand ρ U) : ((x ⊓ y : clopenBand ρ U) : X) = (x : X) ⊓ (y : X) := by rfl

/-- Dedekind complete lattice structure on the band `clopenBand ρ U`. -/
noncomputable instance instConditionallyCompleteLatticeClopenBand (ρ : OrderDenseRieszRep K X)
    (U : Clopens K) : ConditionallyCompleteLattice (clopenBand ρ U) where
  __ := instLatticeClopenBand ρ U
  sSup S := by
    classical
    exact if h : S.Nonempty ∧ BddAbove S then
      ⟨sSup (Subtype.val '' S), by
        obtain ⟨u, hu⟩ := h.2
        exact (isBand_clopenBand ρ U).lub_mem (by rintro _ ⟨x, _, rfl⟩; exact x.2)
          (isLUB_csSup (h.1.image _) ⟨u.1, by rintro _ ⟨x, hx, rfl⟩; exact hu hx⟩)⟩
    else 0
  sInf S := by
    classical
    exact if h : S.Nonempty ∧ BddBelow S then
      ⟨sInf (Subtype.val '' S), by
        obtain ⟨l, hl⟩ := h.2
        exact (isBand_clopenBand ρ U).glb_mem (by rintro _ ⟨x, _, rfl⟩; exact x.2)
          (isGLB_csInf (h.1.image _) ⟨l.1, by rintro _ ⟨x, hx, rfl⟩; exact hl hx⟩)⟩
    else 0
  isLUB_csSup S hne hbdd := by
    classical
    obtain ⟨u, hu⟩ := hbdd
    have hlub := isLUB_csSup (hne.image Subtype.val) ⟨u.1, by rintro _ ⟨x, hx, rfl⟩; exact hu hx⟩
    have hmem : sSup (Subtype.val '' S) ∈ clopenBand ρ U :=
      (isBand_clopenBand ρ U).lub_mem (by rintro _ ⟨x, _, rfl⟩; exact x.2) hlub
    change IsLUB S (if h : S.Nonempty ∧ BddAbove S then ⟨sSup (Subtype.val '' S), _⟩ else 0)
    rw [dite_eq_left_of_eq_true (eq_true ⟨hne, ⟨u, hu⟩⟩)]
    exact ⟨fun x hx ↦ hlub.1 ⟨x, hx, rfl⟩,
      fun b hb ↦ hlub.2 (by rintro _ ⟨x, hx, rfl⟩; exact hb hx)⟩
  isGLB_csInf S hne hbdd := by
    classical
    obtain ⟨l, hl⟩ := hbdd
    have hglb := isGLB_csInf (hne.image Subtype.val) ⟨l.1, by rintro _ ⟨x, hx, rfl⟩; exact hl hx⟩
    have hmem : sInf (Subtype.val '' S) ∈ clopenBand ρ U :=
      (isBand_clopenBand ρ U).glb_mem (by rintro _ ⟨x, _, rfl⟩; exact x.2) hglb
    change IsGLB S (if h : S.Nonempty ∧ BddBelow S then ⟨sInf (Subtype.val '' S), _⟩ else 0)
    rw [dite_eq_left_of_eq_true (eq_true ⟨hne, ⟨l, hl⟩⟩)]
    exact ⟨fun x hx ↦ hglb.1 ⟨x, hx, rfl⟩,
      fun b hb ↦ hglb.2 (by rintro _ ⟨x, hx, rfl⟩; exact hb hx)⟩

/-- Canonical order-dense Riesz representation of the band `clopenBand ρ U` in `CInfty U`,
realizing `CInfty U` as the universal completion of `clopenBand ρ U`. -/
noncomputable def clopenBandRieszRep (ρ : OrderDenseRieszRep K X) (U : Clopens K) :
    OrderDenseRieszRep U (clopenBand ρ U) where
  toFun x := cInftyPullbackClopen U (ρ x.1)
  map_add' x y := by
    have hD : Dense ((ρ x.1).finiteLocus ∩ (ρ y.1).finiteLocus) :=
      (ρ x.1).dense_finiteLocus.inter_of_isOpen_left
        (ρ y.1).dense_finiteLocus (ρ x.1).isOpen_finiteLocus
    have hDU : Dense (Subtype.val ⁻¹' ((ρ x.1).finiteLocus ∩ (ρ y.1).finiteLocus) : Set U) := by
      rw [dense_iff_inter_open]; intro O hO ⟨t₀, ht₀⟩
      obtain ⟨s, ⟨t₁, ht₁O, rfl⟩, hsD⟩ := hD.inter_open_nonempty (Subtype.val '' O)
        (U.isOpen.isOpenMap_subtype_val O hO) ⟨t₀.1, t₀, ht₀, rfl⟩
      exact ⟨t₁, ht₁O, hsD⟩
    apply CInfty.ext; apply DFunLike.coe_injective
    refine Continuous.ext_on hDU (ContinuousMap.continuous _) (ContinuousMap.continuous _)
      fun t ⟨hfx, hfy⟩ ↦ ?_
    change ρ (x.1 + y.1) t.1 = (cInftyPullbackClopen U (ρ x.1) + cInftyPullbackClopen U (ρ y.1)) t
    rw [map_add, CInfty.add_apply_of_mem ⟨hfx, hfy⟩]
    exact (CInfty.add_apply_of_mem (f := cInftyPullbackClopen U (ρ x.1))
      (g := cInftyPullbackClopen U (ρ y.1)) ⟨hfx, hfy⟩).symm
  map_smul' r x := DFunLike.ext _ _ fun t ↦ by
    change ρ (r • x.1) t.1 = (r : EReal) * ρ x.1 t.1
    rw [map_smul, CInfty.smul_apply]
  isOrderDense := isOrderDenseRieszRep_iff.mpr
    ⟨fun x y h ↦ Subtype.ext <| ρ.injective <| DFunLike.ext _ _ fun t ↦ by
      by_cases ht : t ∈ U
      · exact DFunLike.congr_fun h ⟨t, ht⟩
      · rw [mem_clopenBand_iff_forall_notMem.mp x.2 t ht,
          mem_clopenBand_iff_forall_notMem.mp y.2 t ht],
     fun x y ↦ DFunLike.ext _ _ fun t ↦ by
      change ρ (x.1 ⊔ y.1) t.1 = ρ x.1 t.1 ⊔ ρ y.1 t.1; rw [ρ.map_sup, CInfty.sup_apply],
     fun g hg ↦ by
      let g₀ : CInfty K := cInftyExtendClopenZero U g
      have hg₀_pos : 0 < g₀ := by
        refine lt_of_le_of_ne (CInfty.le_def.mpr fun t ↦ ?_) fun hzero ↦ hg.ne' ?_
        · change (0 : EReal) ≤ extendClopenZeroMap U g.toContinuousMap t
          by_cases ht : t ∈ U
          · rw [extendClopenZeroMap_of_mem U g.toContinuousMap ht]; exact hg.le ⟨t, ht⟩
          · rw [extendClopenZeroMap_of_notMem U g.toContinuousMap ht]
        · refine DFunLike.ext _ _ fun t ↦ ?_
          have h1 := DFunLike.congr_fun hzero t.1
          change (0 : EReal) = extendClopenZeroMap U g.toContinuousMap t.1 at h1
          rw [extendClopenZeroMap_of_mem U g.toContinuousMap t.2] at h1
          exact h1.symm
      obtain ⟨x, hx_pos, hx_le⟩ := ρ.exists_pos_le hg₀_pos
      have hxU : x ∈ clopenBand ρ U := mem_clopenBand_iff_forall_notMem.mpr fun t htU ↦
        le_antisymm ((hx_le t).trans_eq (extendClopenZeroMap_of_notMem U g.toContinuousMap htU))
          (hx_pos.le t)
      refine ⟨⟨x, hxU⟩,
        lt_of_le_of_ne (CInfty.le_def.mpr fun t ↦ hx_pos.le t.1) fun hzero ↦ hx_pos.ne' ?_,
        CInfty.le_def.mpr fun t ↦
          (hx_le t.1).trans_eq (extendClopenZeroMap_of_mem U g.toContinuousMap t.2)⟩
      refine DFunLike.ext _ _ fun t ↦ ?_
      by_cases ht : t ∈ U
      · exact (DFunLike.congr_fun hzero ⟨t, ht⟩).symm
      · simpa using mem_clopenBand_iff_forall_notMem.mp hxU t ht⟩

@[simp, grind =] lemma clopenBandRieszRep_apply (ρ : OrderDenseRieszRep K X) (U : Clopens K)
    (x : clopenBand ρ U) (t : U) : clopenBandRieszRep ρ U x t = ρ x.1 t.1 := by rfl

end ClopenBands

/-! ### Clopen Projections on `FuncSupCompletion ρ` and Principal Band Projections -/

namespace FuncSupCompletion

section ClopenProj

variable {K X : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
  [AddCommGroup X] [Lattice X] [Module ℝ X] {ρ : OrderDenseRieszRep K X}

/-- Clopen band projection $P_U u$ on `FuncSupCompletion ρ`, agreeing with `u` on `U` and vanishing
on `Uᶜ`. -/
noncomputable def clopenProj (U : Clopens K) (u : FuncSupCompletion ρ) : FuncSupCompletion ρ where
  toContinuousMap := piecewiseClopen U u.toContinuousMap 0
  exists_le := by
    obtain ⟨f, hf⟩ := u.exists_le
    refine ⟨f ⊓ 0, fun t ↦ ?_⟩
    change (ρ (f ⊓ 0)) t ≤ piecewiseClopen U u.toContinuousMap 0 t
    rw [ρ.map_inf, map_zero, CInfty.inf_apply, CInfty.zero_apply]
    by_cases ht : t ∈ U
    · rw [piecewiseClopen_of_mem U _ _ ht]; exact inf_le_of_left_le (hf t)
    · rw [piecewiseClopen_of_notMem U _ _ ht]; exact inf_le_right

@[simp] lemma toContinuousMap_clopenProj (U : Clopens K) (u : FuncSupCompletion ρ) :
    (u.clopenProj U).toContinuousMap = piecewiseClopen U u.toContinuousMap 0 := by rfl

@[simp, grind =] lemma clopenProj_apply_of_mem (U : Clopens K) (u : FuncSupCompletion ρ) {t : K}
    (ht : t ∈ U) : u.clopenProj U t = u t :=
  piecewiseClopen_of_mem U u.toContinuousMap 0 ht

@[simp, grind =] lemma clopenProj_apply_of_notMem (U : Clopens K) (u : FuncSupCompletion ρ) {t : K}
    (ht : t ∉ U) : u.clopenProj U t = 0 :=
  piecewiseClopen_of_notMem U u.toContinuousMap 0 ht

@[simp] lemma clopenProj_zero (U : Clopens K) : (0 : FuncSupCompletion ρ).clopenProj U = 0 :=
  DFunLike.ext _ _ fun t ↦ by by_cases ht : t ∈ U <;> simp [ht]

@[simp] lemma clopenProj_bot (u : FuncSupCompletion ρ) : u.clopenProj (⊥ : Clopens K) = 0 :=
  DFunLike.ext _ _ fun _ ↦ clopenProj_apply_of_notMem ⊥ u (fun h ↦ h)

@[simp] lemma clopenProj_top (u : FuncSupCompletion ρ) : u.clopenProj (⊤ : Clopens K) = u :=
  DFunLike.ext _ _ fun _ ↦ clopenProj_apply_of_mem ⊤ u trivial

/-- Composition of clopen projections on `FuncSupCompletion ρ` corresponds to clopen
intersection. -/
theorem clopenProj_clopenProj (U V : Clopens K) (u : FuncSupCompletion ρ) :
    (u.clopenProj V).clopenProj U = u.clopenProj (U ⊓ V) :=
  DFunLike.ext _ _ fun t ↦ by
    by_cases htU : t ∈ U <;> by_cases htV : t ∈ V
    · have htUV : t ∈ U ⊓ V := ⟨htU, htV⟩; simp [htU, htV, htUV]
    · have htUV : t ∉ U ⊓ V := fun h ↦ htV h.2; simp [htU, htV, htUV]
    · have htUV : t ∉ U ⊓ V := fun h ↦ htU h.1; simp [htU, htUV]
    · have htUV : t ∉ U ⊓ V := fun h ↦ htU h.1; simp [htU, htUV]

@[simp] theorem clopenProj_idem (U : Clopens K) (u : FuncSupCompletion ρ) :
    (u.clopenProj U).clopenProj U = u.clopenProj U := by
  rw [clopenProj_clopenProj, inf_idem]

/-- `clopenProj U` is additive on `FuncSupCompletion ρ`. -/
theorem clopenProj_add (U : Clopens K) (u v : FuncSupCompletion ρ) :
    (u + v).clopenProj U = u.clopenProj U + v.clopenProj U := by
  refine eq_of_eqOn_dense' (u.dense_gt_bot.inter_of_isOpen_left v.dense_gt_bot u.isOpen_gt_bot)
    fun t ⟨hu, hv⟩ ↦ ?_
  by_cases ht : t ∈ U
  · rw [clopenProj_apply_of_mem U _ ht, add_apply_of_gt_bot hu hv,
      add_apply_of_gt_bot (by simpa [ht] using hu) (by simpa [ht] using hv),
      clopenProj_apply_of_mem U u ht, clopenProj_apply_of_mem U v ht]
  · rw [clopenProj_apply_of_notMem U _ ht,
      add_apply_of_gt_bot (by simp [ht]) (by simp [ht]),
      clopenProj_apply_of_notMem U u ht, clopenProj_apply_of_notMem U v ht, add_zero]

/-- `clopenProj U` commutes with `ℝ≥0`-scalar multiplication on `FuncSupCompletion ρ`. -/
theorem clopenProj_smul (U : Clopens K) (r : ℝ≥0) (u : FuncSupCompletion ρ) :
    (r • u).clopenProj U = r • u.clopenProj U :=
  DFunLike.ext _ _ fun t ↦ by by_cases ht : t ∈ U <;> simp [ht]

/-- `clopenProj U` is monotone on `FuncSupCompletion ρ`. -/
theorem clopenProj_mono (U : Clopens K) {u v : FuncSupCompletion ρ} (huv : u ≤ v) :
    u.clopenProj U ≤ v.clopenProj U :=
  le_def.mpr fun t ↦ by
    by_cases ht : t ∈ U
    · rw [clopenProj_apply_of_mem U u ht, clopenProj_apply_of_mem U v ht]; exact huv t
    · rw [clopenProj_apply_of_notMem U u ht, clopenProj_apply_of_notMem U v ht]

/-- `clopenProj U` preserves nonnegativity. -/
theorem clopenProj_nonneg (U : Clopens K) {u : FuncSupCompletion ρ} (hu : 0 ≤ u) :
    0 ≤ u.clopenProj U := by simpa using clopenProj_mono U hu

/-- `clopenProj U` preserves binary suprema. -/
theorem clopenProj_sup (U : Clopens K) (u v : FuncSupCompletion ρ) :
    (u ⊔ v).clopenProj U = u.clopenProj U ⊔ v.clopenProj U :=
  DFunLike.ext _ _ fun t ↦ by by_cases ht : t ∈ U <;> simp [ht]

/-- `clopenProj U` preserves binary infima. -/
theorem clopenProj_inf (U : Clopens K) (u v : FuncSupCompletion ρ) :
    (u ⊓ v).clopenProj U = u.clopenProj U ⊓ v.clopenProj U :=
  DFunLike.ext _ _ fun t ↦ by by_cases ht : t ∈ U <;> simp [ht]

/-- On disjoint clopen subsets `U` and `V`, `clopenProj (U ⊔ V) u` splits as
`clopenProj U u + clopenProj V u`. -/
theorem clopenProj_sup_of_disjoint {U V : Clopens K} (hUV : Disjoint U V)
    (u : FuncSupCompletion ρ) :
    u.clopenProj (U ⊔ V) = u.clopenProj U + u.clopenProj V := by
  have hUVset : Disjoint (U : Set K) (V : Set K) := Clopens.coe_disjoint.mpr hUV
  refine eq_of_eqOn_dense' u.dense_gt_bot fun t hu ↦ ?_
  by_cases htU : t ∈ U
  · have htV : t ∉ V := Set.disjoint_left.mp hUVset htU
    rw [clopenProj_apply_of_mem _ u (Or.inl htU),
      add_apply_of_gt_bot (by simpa [htU] using hu) (by simp [htV]),
      clopenProj_apply_of_mem U u htU, clopenProj_apply_of_notMem V u htV, add_zero]
  · by_cases htV : t ∈ V
    · rw [clopenProj_apply_of_mem (U ⊔ V) u (Or.inr htV),
        add_apply_of_gt_bot (by simp [htU]) (by simpa [htV] using hu),
        clopenProj_apply_of_notMem U u htU, clopenProj_apply_of_mem V u htV, zero_add]
    · rw [clopenProj_apply_of_notMem (U ⊔ V) u (fun h ↦ h.elim htU htV),
        add_apply_of_gt_bot (by simp [htU]) (by simp [htV]),
        clopenProj_apply_of_notMem U u htU, clopenProj_apply_of_notMem V u htV, add_zero]

/-- Complementary clopen projections sum to the identity on `FuncSupCompletion ρ`. -/
theorem clopenProj_add_compl (U : Clopens K) (u : FuncSupCompletion ρ) :
    u.clopenProj U + u.clopenProj Uᶜ = u := by
  rw [← clopenProj_sup_of_disjoint disjoint_compl_right, sup_compl_eq_top, clopenProj_top]

/-- Principal band projection on `FuncSupCompletion ρ` generated by `a : FuncSupCompletion ρ`. -/
noncomputable def principalProj (a u : FuncSupCompletion ρ) : FuncSupCompletion ρ :=
  u.clopenProj (supportClopen a.toContinuousMap)

lemma principalProj_def (a u : FuncSupCompletion ρ) :
    principalProj a u = u.clopenProj (supportClopen a.toContinuousMap) := by rfl

@[simp] lemma principalProj_apply_of_mem (a u : FuncSupCompletion ρ) {t : K}
    (ht : t ∈ supportClopen a.toContinuousMap) : principalProj a u t = u t := by
  rw [principalProj_def, clopenProj_apply_of_mem _ u ht]

@[simp] lemma principalProj_apply_of_notMem (a u : FuncSupCompletion ρ) {t : K}
    (ht : t ∉ supportClopen a.toContinuousMap) : principalProj a u t = 0 := by
  rw [principalProj_def, clopenProj_apply_of_notMem _ u ht]
end ClopenProj
end FuncSupCompletion
section PrincipalBandOnX
variable {K X : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
  [AddCommGroup X] [ConditionallyCompleteLattice X] [Module ℝ X]

@[simp] theorem FuncSupCompletion.clopenProj_ofX (ρ : OrderDenseRieszRep K X) (U : Clopens K)
    (x : X) : (FuncSupCompletion.ofX ρ x).clopenProj U =
      FuncSupCompletion.ofX ρ (clopenBandProj ρ U x) :=
  DFunLike.ext _ _ fun t ↦ by by_cases ht : t ∈ U <;> simp [ht]

/-- If `ofX ρ f ≤ u`, then `ofX ρ (clopenBandProj ρ U f) ≤ u.clopenProj U`. -/
theorem FuncSupCompletion.ofX_clopenBandProj_le_clopenProj {ρ : OrderDenseRieszRep K X}
    (U : Clopens K) {f : X} {u : FuncSupCompletion ρ} (hfu : FuncSupCompletion.ofX ρ f ≤ u) :
    FuncSupCompletion.ofX ρ (clopenBandProj ρ U f) ≤ u.clopenProj U := by
  rw [← FuncSupCompletion.clopenProj_ofX]; exact FuncSupCompletion.clopenProj_mono U hfu

/-- Principal band projection $P_a : X \to X$ associated with any `a : FuncSupCompletion ρ` of
$X^s$, projecting onto the clopen band of $U = \overline{\{a \ne 0\}}$. -/
noncomputable def principalBandOnX (ρ : OrderDenseRieszRep K X) (a : FuncSupCompletion ρ) :
    X →ₗ[ℝ] X :=
  clopenBandProj ρ (supportClopen a.toContinuousMap)

lemma principalBandOnX_def (ρ : OrderDenseRieszRep K X) (a : FuncSupCompletion ρ) :
    principalBandOnX ρ a = clopenBandProj ρ (supportClopen a.toContinuousMap) := by rfl

@[simp] theorem rieszRep_principalBandOnX (ρ : OrderDenseRieszRep K X) (a : FuncSupCompletion ρ)
    (x : X) : ρ (principalBandOnX ρ a x) =
      CInfty.restrictClopen (supportClopen a.toContinuousMap) (ρ x) := by
  rw [principalBandOnX_def, rieszRep_clopenBandProj]

lemma rieszRep_principalBandOnX_apply_of_mem (ρ : OrderDenseRieszRep K X)
    (a : FuncSupCompletion ρ) (x : X) {t : K} (ht : t ∈ supportClopen a.toContinuousMap) :
    ρ (principalBandOnX ρ a x) t = ρ x t := by simp [ht]

lemma rieszRep_principalBandOnX_apply_of_notMem (ρ : OrderDenseRieszRep K X)
    (a : FuncSupCompletion ρ) (x : X) {t : K} (ht : t ∉ supportClopen a.toContinuousMap) :
    ρ (principalBandOnX ρ a x) t = 0 := by simp [ht]

/-- Piecewise functional formula for `(P_a x)(t)` on `K`: `ρ x t` on `supportClopen a` and `0`
outside. -/
theorem rieszRep_principalBandOnX_apply (ρ : OrderDenseRieszRep K X) (a : FuncSupCompletion ρ)
    (x : X) (t : K) : ρ (principalBandOnX ρ a x) t =
      piecewiseClopen (supportClopen a.toContinuousMap) (ρ x).toContinuousMap 0 t := by
  by_cases ht : t ∈ supportClopen a.toContinuousMap <;> simp [ht]

@[simp] theorem FuncSupCompletion.principalProj_ofX (ρ : OrderDenseRieszRep K X)
    (a : FuncSupCompletion ρ) (x : X) :
    FuncSupCompletion.principalProj a (FuncSupCompletion.ofX ρ x) =
      FuncSupCompletion.ofX ρ (principalBandOnX ρ a x) := by
  rw [FuncSupCompletion.principalProj_def, principalBandOnX_def, FuncSupCompletion.clopenProj_ofX]

variable [IsOrderedAddMonoid X] [IsOrderedModule ℝ X]

/-- For every `a : X`, the clopen band associated with `supportClopen (ρ a).toContinuousMap` equals
the Riesz-space principal band `VectorLattice.principalBand a`. -/
theorem clopenBand_supportClopen_eq_principalBand (ρ : OrderDenseRieszRep K X) (a : X) :
    clopenBand ρ (supportClopen (ρ a).toContinuousMap) = VectorLattice.principalBand a := by
  set U := supportClopen (ρ a).toContinuousMap
  obtain ⟨V, hBV⟩ := exists_clopenBand_eq ρ (VectorLattice.isBand_principalBand a)
  refine le_antisymm ?_
    ((VectorLattice.principalBand_le_iff (isBand_clopenBand ρ U)).mpr
      (mem_clopenBand_iff.mpr le_rfl))
  have haV : a ∈ clopenBand ρ V := hBV.symm ▸ VectorLattice.mem_principalBand_self a
  exact ((clopenBand_le_clopenBand_iff ρ).mpr (mem_clopenBand_iff.mp haV)).trans_eq hBV

/-- For every `a : X`, `principalBandOnX ρ (ofX ρ a)` coincides with the canonical Riesz-space
principal band projection onto `VectorLattice.principalBand a`. -/
theorem principalBandOnX_ofX_eq_bandProj (ρ : OrderDenseRieszRep K X) (a : X) :
    principalBandOnX ρ (FuncSupCompletion.ofX ρ a) =
      VectorLattice.bandProj (VectorLattice.principalBand a)
        (VectorLattice.isProjectionBand_of_conditionallyCompleteLattice
          (VectorLattice.isBand_principalBand a)) := by
  ext x; symm
  rw [principalBandOnX_def, FuncSupCompletion.toContinuousMap_ofX]
  set U := supportClopen (ρ a).toContinuousMap
  have hB : clopenBand ρ U = VectorLattice.principalBand a :=
    clopenBand_supportClopen_eq_principalBand ρ a
  refine VectorLattice.bandProj_eq_of_decomp
    (VectorLattice.isProjectionBand_of_conditionallyCompleteLattice
      (VectorLattice.isBand_principalBand a))
    (hB ▸ clopenBandProj_mem_clopenBand ρ U x) ?_ (clopenBandProj_add_compl ρ U x).symm
  rw [← hB, disjointComplement_clopenBand]
  exact clopenBandProj_mem_clopenBand ρ Uᶜ x

end PrincipalBandOnX

/-! ### Part 3: Finite and Infinite Parts in `FuncSupCompletion ρ` -/

namespace FuncSupCompletion

section FiniteAndInfiniteParts

variable {K X : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
  [AddCommGroup X] [Lattice X] [Module ℝ X] {ρ : OrderDenseRieszRep K X}

/-- Clopen finiteness locus $\overline{\{t \in K \mid u(t) < \infty\}}$ of
`u : FuncSupCompletion ρ`. -/
def finiteClopen (u : FuncSupCompletion ρ) : Clopens K :=
  ⟨closure {t : K | u t < ⊤}, isClosed_closure,
    ExtremallyDisconnected.open_closure _ (isOpen_Iio.preimage u.toContinuousMap.continuous)⟩

lemma finiteClopen_def (u : FuncSupCompletion ρ) :
    u.finiteClopen =
      ⟨closure {t : K | u t < ⊤}, isClosed_closure,
        ExtremallyDisconnected.open_closure _
          (isOpen_Iio.preimage u.toContinuousMap.continuous)⟩ := by rfl

@[simp] lemma coe_finiteClopen (u : FuncSupCompletion ρ) :
    (u.finiteClopen : Set K) = closure {t : K | u t < ⊤} := by rfl

lemma mem_finiteClopen_of_lt_top {u : FuncSupCompletion ρ} {t : K} (ht : u t < ⊤) :
    t ∈ u.finiteClopen := subset_closure ht

lemma apply_eq_top_of_notMem_finiteClopen {u : FuncSupCompletion ρ} {t : K}
    (ht : t ∉ u.finiteClopen) : u t = ⊤ := by
  by_contra hne; exact ht (mem_finiteClopen_of_lt_top (lt_top_iff_ne_top.mpr hne))

/-- The complement of `u.finiteClopen` is the interior of `{t : K | u t = ⊤}`. -/
theorem coe_compl_finiteClopen (u : FuncSupCompletion ρ) :
    ((u.finiteClopenᶜ : Clopens K) : Set K) = interior {t : K | u t = ⊤} := by
  have hcompl : ({t : K | u t < ⊤})ᶜ = {t : K | u t = ⊤} := by ext t; simp [lt_top_iff_ne_top]
  rw [Clopens.coe_compl, coe_finiteClopen, ← interior_compl, hcompl]

/-- Finite part $P_U u$ of `u : FuncSupCompletion ρ`, agreeing with `u` on `u.finiteClopen` and
vanishing on `(u.finiteClopen)ᶜ`. -/
noncomputable def finitePart (u : FuncSupCompletion ρ) : FuncSupCompletion ρ :=
  u.clopenProj u.finiteClopen

lemma finitePart_def (u : FuncSupCompletion ρ) :
    u.finitePart = u.clopenProj u.finiteClopen := by rfl

@[simp, grind =] lemma finitePart_apply_of_mem {u : FuncSupCompletion ρ} {t : K}
    (ht : t ∈ u.finiteClopen) : u.finitePart t = u t := by
  rw [finitePart_def, clopenProj_apply_of_mem _ u ht]

@[simp, grind =] lemma finitePart_apply_of_notMem {u : FuncSupCompletion ρ} {t : K}
    (ht : t ∉ u.finiteClopen) : u.finitePart t = 0 := by
  rw [finitePart_def, clopenProj_apply_of_notMem _ u ht]

private lemma dense_lt_top_finitePart (u : FuncSupCompletion ρ) :
    Dense {t : K | u.finitePart t < ⊤} := by
  rw [dense_iff_inter_open]; intro O hO hOne
  by_cases hOU : (O ∩ (u.finiteClopen : Set K)).Nonempty
  · obtain ⟨t₀, ht₀O, ht₀U⟩ := hOU
    obtain ⟨t₁, ht₁O, ht₁lt⟩ := mem_closure_iff.mp ht₀U O hO ht₀O
    refine ⟨t₁, ht₁O, ?_⟩
    change u.finitePart t₁ < ⊤
    rw [finitePart_apply_of_mem (mem_finiteClopen_of_lt_top ht₁lt)]; exact ht₁lt
  · obtain ⟨t₀, ht₀O⟩ := hOne
    refine ⟨t₀, ht₀O, ?_⟩
    change u.finitePart t₀ < ⊤
    rw [finitePart_apply_of_notMem fun h ↦ hOU ⟨t₀, ht₀O, h⟩]; exact EReal.coe_lt_top 0

/-- The finite part of any `u : FuncSupCompletion ρ` viewed as an element of `CInfty K`. -/
noncomputable def finitePartCInfty (u : FuncSupCompletion ρ) : CInfty K where
  toContinuousMap := u.finitePart.toContinuousMap
  dense_finiteLocus := by
    refine Dense.mono ?_ (u.finitePart.dense_gt_bot.inter_of_isOpen_left
      (dense_lt_top_finitePart u) u.finitePart.isOpen_gt_bot)
    exact fun _ ⟨hb, ht⟩ ↦ ⟨hb.ne', ht.ne⟩

lemma finitePartCInfty_def (u : FuncSupCompletion ρ) :
    u.finitePartCInfty.toContinuousMap = u.finitePart.toContinuousMap := by rfl

@[simp, grind =] lemma toContinuousMap_finitePartCInfty (u : FuncSupCompletion ρ) :
    u.finitePartCInfty.toContinuousMap = u.finitePart.toContinuousMap := by rfl

@[simp, grind =] lemma finitePartCInfty_apply (u : FuncSupCompletion ρ) (t : K) :
    u.finitePartCInfty t = u.finitePart t := by rfl

/-- Infinite part $P_{U^c} u$ of `u : FuncSupCompletion ρ`, vanishing on `u.finiteClopen` and equal
to `⊤` on `(u.finiteClopen)ᶜ`. -/
noncomputable def infinitePart (u : FuncSupCompletion ρ) : FuncSupCompletion ρ :=
  u.clopenProj u.finiteClopenᶜ

lemma infinitePart_def (u : FuncSupCompletion ρ) :
    u.infinitePart = u.clopenProj u.finiteClopenᶜ := by rfl

@[simp, grind =] lemma infinitePart_apply_of_mem {u : FuncSupCompletion ρ} {t : K}
    (ht : t ∈ u.finiteClopen) : u.infinitePart t = 0 := by
  rw [infinitePart_def, clopenProj_apply_of_notMem u.finiteClopenᶜ u (fun h ↦ h ht)]

@[simp, grind =] lemma infinitePart_apply_of_notMem {u : FuncSupCompletion ρ} {t : K}
    (ht : t ∉ u.finiteClopen) : u.infinitePart t = ⊤ := by
  rw [infinitePart_def, clopenProj_apply_of_mem u.finiteClopenᶜ u ht,
    apply_eq_top_of_notMem_finiteClopen ht]

/-- The infinite part of every `u : FuncSupCompletion ρ` is nonnegative. -/
theorem infinitePart_nonneg (u : FuncSupCompletion ρ) : 0 ≤ u.infinitePart :=
  le_def.mpr fun t ↦ by by_cases ht : t ∈ u.finiteClopen <;> simp [ht]

/-- Every `u : FuncSupCompletion ρ` decomposes as `u.finitePart + u.infinitePart = u`. -/
theorem finitePart_add_infinitePart (u : FuncSupCompletion ρ) :
    u.finitePart + u.infinitePart = u := by
  rw [finitePart_def, infinitePart_def, clopenProj_add_compl]

/-- Disjointness of the modulus of the finite part and the infinite part in
`FuncSupCompletion ρ`. -/
theorem abs_finitePart_inf_infinitePart (u : FuncSupCompletion ρ) :
    (FuncSupCompletion.ofCInftyNonneg (abs_nonneg u.finitePartCInfty) : FuncSupCompletion ρ) ⊓
      u.infinitePart = 0 :=
  DFunLike.ext _ _ fun t ↦ by
    by_cases ht : t ∈ u.finiteClopen
    · rw [inf_apply, ofCInftyNonneg_apply, infinitePart_apply_of_mem ht, zero_apply]
      exact min_eq_right ((abs_nonneg u.finitePartCInfty : (0 : CInfty K) ≤ |u.finitePartCInfty|) t)
    · rw [inf_apply, ofCInftyNonneg_apply, infinitePart_apply_of_notMem ht, zero_apply]
      change (u.finitePartCInfty ⊔ -u.finitePartCInfty) t ⊓ ⊤ = 0; simp [ht]

/-- For nonnegative `u : FuncSupCompletion ρ`, `u.finitePart ⊓ u.infinitePart = 0`. -/
theorem finitePart_inf_infinitePart_of_nonneg {u : FuncSupCompletion ρ} (hu : 0 ≤ u) :
    u.finitePart ⊓ u.infinitePart = 0 :=
  DFunLike.ext _ _ fun t ↦ by
    by_cases ht : t ∈ u.finiteClopen
    · simp [ht, show (0 : EReal) ≤ u t from hu t]
    · simp [ht]

/-- `u.infinitePart = 0` if and only if `u.finiteClopen = ⊤`. -/
theorem infinitePart_eq_zero_iff_finiteClopen_eq_top (u : FuncSupCompletion ρ) :
    u.infinitePart = 0 ↔ u.finiteClopen = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ DFunLike.ext _ _ fun t ↦ ?_⟩
  · ext t; simp only [Clopens.coe_top, mem_univ, iff_true]; by_contra ht
    exact EReal.zero_ne_top ((DFunLike.congr_fun h t).symm.trans (infinitePart_apply_of_notMem ht))
  · have ht : t ∈ u.finiteClopen := by rw [h]; trivial
    simp [ht]

/-- An element `u : FuncSupCompletion ρ` comes from `CInfty K` if and only if its infinite part is
zero. -/
theorem exists_cInfty_eq_iff_infinitePart_eq_zero (u : FuncSupCompletion ρ) :
    (∃ g : CInfty K, g.toContinuousMap = u.toContinuousMap) ↔ u.infinitePart = 0 := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun h0 ↦ ⟨u.finitePartCInfty, ?_⟩⟩
  · rw [infinitePart_eq_zero_iff_finiteClopen_eq_top]
    have hd : Dense {t : K | u t < ⊤} := by
      refine Dense.mono ?_ g.dense_finiteLocus
      exact fun t ht ↦
        lt_top_iff_ne_top.mpr (DFunLike.congr_fun hg t ▸ (CInfty.mem_finiteLocus_iff.mp ht).2)
    apply SetLike.coe_injective; simpa using hd.closure_eq
  · rw [toContinuousMap_finitePartCInfty]
    exact congrArg toContinuousMap (by simpa [h0] using finitePart_add_infinitePart u)

/-- `u.infinitePart = 0` if and only if `u.finitePart = u`. -/
theorem infinitePart_eq_zero_iff_finitePart_eq_self (u : FuncSupCompletion ρ) :
    u.infinitePart = 0 ↔ u.finitePart = u :=
  ⟨fun h0 ↦ by simpa [h0] using finitePart_add_infinitePart u, fun hf ↦
    (exists_cInfty_eq_iff_infinitePart_eq_zero u).mp
      ⟨u.finitePartCInfty,
        (toContinuousMap_finitePartCInfty u).trans (congrArg toContinuousMap hf)⟩⟩

/-- An element `u : FuncSupCompletion ρ` comes from `CInfty K` if and only if it equals its finite
part. -/
theorem exists_cInfty_eq_iff_finitePart_eq_self (u : FuncSupCompletion ρ) :
    (∃ g : CInfty K, g.toContinuousMap = u.toContinuousMap) ↔ u.finitePart = u :=
  (exists_cInfty_eq_iff_infinitePart_eq_zero u).trans
    (infinitePart_eq_zero_iff_finitePart_eq_self u)

/-! ### Part 4: Riesz Decomposition in `FuncSupCompletion ρ` -/

private lemma add_inf_cInfty (a b c : CInfty K) : a + (b ⊓ c) = (a + b) ⊓ (a + c) := by
  refine le_antisymm (le_inf (add_le_add_right inf_le_left a) (add_le_add_right inf_le_right a)) ?_
  have h1 : -a + ((a + b) ⊓ (a + c)) ≤ b :=
    (add_le_add_right inf_le_left (-a)).trans_eq (neg_add_cancel_left a b)
  have h2 : -a + ((a + b) ⊓ (a + c)) ≤ c :=
    (add_le_add_right inf_le_right (-a)).trans_eq (neg_add_cancel_left a c)
  exact (add_neg_cancel_left a ((a + b) ⊓ (a + c))).symm.trans_le
    (add_le_add_right (le_inf h1 h2) a)

private lemma three_clopen_decomp (U V : Clopens K) (w : FuncSupCompletion ρ) :
    w.clopenProj Uᶜ + w.clopenProj (U ⊓ Vᶜ) + w.clopenProj (U ⊓ V) = w := by
  have hdisj₂₃ : Disjoint (U ⊓ Vᶜ) (U ⊓ V) := by rw [disjoint_iff]; ext t; simp; tauto
  have hsup₂₃ : (U ⊓ Vᶜ) ⊔ (U ⊓ V) = U := by rw [← inf_sup_left, compl_sup_eq_top, inf_top_eq]
  rw [add_assoc, ← clopenProj_sup_of_disjoint hdisj₂₃, hsup₂₃, add_comm, clopenProj_add_compl]

/-- Riesz decomposition in `FuncSupCompletion ρ`: if `x, u, v : FuncSupCompletion ρ` satisfy `0 ≤ v`
and `x ≤ u + v`, then there exist `y, z : FuncSupCompletion ρ` with `x = y + z`, `y ≤ u`, and
`z ≤ v`. -/
theorem exists_add_eq_of_le_add {x u v : FuncSupCompletion ρ} (hv : 0 ≤ v) (hle : x ≤ u + v) :
    ∃ y z : FuncSupCompletion ρ, x = y + z ∧ y ≤ u ∧ z ≤ v := by
  let U : Clopens K := u.finiteClopen
  let V : Clopens K := v.finiteClopen
  let W₁ : Clopens K := Uᶜ
  let W₂ : Clopens K := U ⊓ Vᶜ
  let W₃ : Clopens K := U ⊓ V
  -- Piece 1 on `W₁ = Uᶜ` (`u = ⊤` on `W₁`).
  let y₁ : FuncSupCompletion ρ := x.clopenProj W₁
  have hy₁_le : y₁ ≤ u.clopenProj W₁ := le_def.mpr fun t ↦ by
    by_cases ht : t ∈ W₁
    · rw [clopenProj_apply_of_mem W₁ u ht, apply_eq_top_of_notMem_finiteClopen ht]; exact le_top
    · simp [y₁, ht]
  have hv₁_nn : 0 ≤ v.clopenProj W₁ := clopenProj_nonneg W₁ hv
  -- Piece 2 on `W₂ = U ⊓ Vᶜ` (`u` a.e. finite on `U`, `v = ⊤` on `Vᶜ`).
  let x₂ : FuncSupCompletion ρ := x.clopenProj W₂
  let u₂ : FuncSupCompletion ρ := u.clopenProj W₂
  let y₂ : FuncSupCompletion ρ := (x ⊓ u).clopenProj W₂
  have hy₂_eq : y₂ = x₂ ⊓ u₂ := clopenProj_inf W₂ x u
  have hy₂_le_u₂ : y₂ ≤ u₂ := hy₂_eq ▸ inf_le_right
  have hy₂_le_x₂ : y₂ ≤ x₂ := hy₂_eq ▸ inf_le_left
  have hu₂_eq : u₂ = u.finitePart.clopenProj Vᶜ := by
    change u.clopenProj (U ⊓ Vᶜ) = u.finitePart.clopenProj Vᶜ
    rw [finitePart_def, clopenProj_clopenProj, inf_comm]
  have hy₂_fin : Dense {t : K | y₂.toContinuousMap t ≠ ⊥ ∧ y₂.toContinuousMap t ≠ ⊤} := by
    have hlt_top : Dense {t : K | y₂ t < ⊤} := by
      refine Dense.mono ?_ u.finitePartCInfty.dense_finiteLocus
      intro t ht
      have huf : u.finitePart t < ⊤ := lt_top_iff_ne_top.mpr (CInfty.mem_finiteLocus_iff.mp ht).2
      refine (hy₂_le_u₂ t).trans_lt ?_
      rw [hu₂_eq]; by_cases htV : t ∈ Vᶜ <;> simp [htV, huf]
    refine Dense.mono ?_ (y₂.dense_gt_bot.inter_of_isOpen_left hlt_top y₂.isOpen_gt_bot)
    exact fun _ ⟨hb, ht⟩ ↦ ⟨hb.ne', ht.ne⟩
  let y₂C : CInfty K := ⟨y₂.toContinuousMap, hy₂_fin⟩
  have hE₂ : Dense ({t : K | ⊥ < x₂ t} ∩ y₂C.finiteLocus) :=
    x₂.dense_gt_bot.inter_of_isOpen_left y₂C.dense_finiteLocus x₂.isOpen_gt_bot
  have hbot_neg {s : K} (hs : y₂ s ≠ ⊤) : ⊥ < (-y₂C).toContinuousMap s :=
    bot_lt_iff_ne_bot.mpr (EReal.neg_eq_bot_iff.not.mpr hs)
  have hD₂ : Dense ({t : K | ⊥ < x₂.toContinuousMap t} ∩
      {t : K | ⊥ < (-y₂C).toContinuousMap t}) := by
    refine Dense.mono ?_ hE₂; exact fun _ ⟨hx₂t, hy₂t⟩ ↦ ⟨hx₂t, hbot_neg hy₂t.2⟩
  let w₂ : C(K, EReal) := denseAdd hD₂
  have hw₂_nn : (0 : C(K, EReal)) ≤ w₂ := fun t ↦
    closure_minimal (fun s (hs : s ∈ {q : K | ⊥ < x₂ q} ∩ y₂C.finiteLocus) ↦ by
      change (0 : EReal) ≤ denseAdd hD₂ s
      rw [denseAdd_apply_of_mem hD₂ ⟨hs.1, hbot_neg hs.2.2⟩]
      change (0 : EReal) ≤ x₂ s + -y₂ s
      have hle_s : y₂ s ≤ x₂ s := hy₂_le_x₂ s
      lift y₂ s to ℝ using ⟨hs.2.2, hs.2.1⟩ with ry
      have h0 : (0 : EReal) = (ry : EReal) + -(ry : EReal) := by
        rw [← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
      rw [h0]; exact add_le_add_left hle_s _)
      (isClosed_le continuous_const w₂.continuous) (hE₂ t)
  let z₂ : FuncSupCompletion ρ := ofNonneg hw₂_nn
  have hz₂_le : z₂ ≤ v.clopenProj W₂ := le_def.mpr fun t ↦ by
    by_cases ht : t ∈ W₂
    · rw [clopenProj_apply_of_mem W₂ v ht, apply_eq_top_of_notMem_finiteClopen ht.2]; exact le_top
    · have hx₂0 : x₂ t = 0 := clopenProj_apply_of_notMem W₂ x ht
      have hy₂0 : y₂ t = 0 := clopenProj_apply_of_notMem W₂ (x ⊓ u) ht
      have htD₂ : t ∈ {q : K | ⊥ < x₂.toContinuousMap q} ∩
          {q : K | ⊥ < (-y₂C).toContinuousMap q} :=
        ⟨by change ⊥ < x₂ t; simp [hx₂0], by change ⊥ < -y₂ t; simp [hy₂0]⟩
      change denseAdd hD₂ t ≤ v.clopenProj W₂ t
      rw [denseAdd_apply_of_mem hD₂ htD₂, clopenProj_apply_of_notMem W₂ v ht]
      change x₂ t + -y₂ t ≤ 0; simp [hx₂0, hy₂0]
  have hxy₂ : x₂ = y₂ + z₂ := eq_of_eqOn_dense' hE₂ fun t ⟨hx₂t, hy₂t⟩ ↦ by
    have hby₂ : ⊥ < y₂ t := bot_lt_iff_ne_bot.mpr hy₂t.1
    have hbz₂ : ⊥ < z₂ t := (EReal.bot_lt_coe 0).trans_le (hw₂_nn t)
    rw [add_apply_of_gt_bot hby₂ hbz₂]
    change x₂ t = y₂ t + denseAdd hD₂ t
    rw [denseAdd_apply_of_mem hD₂ ⟨hx₂t, hbot_neg hy₂t.2⟩]
    change x₂ t = y₂ t + (x₂ t + -y₂ t)
    lift y₂ t to ℝ using ⟨hy₂t.2, hy₂t.1⟩ with ry
    rcases eq_or_ne (x₂ t) ⊤ with htop | hne_top
    · rw [htop, ← EReal.coe_neg, EReal.top_add_of_ne_bot (EReal.coe_ne_bot (-ry)),
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot ry)]
    · lift x₂ t to ℝ using ⟨hne_top, hx₂t.ne'⟩ with rx
      rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add]
      exact congrArg Real.toEReal (by ring)
  -- Piece 3 on `W₃ = U ⊓ V` (`u, v, x` all belong to `CInfty K` on `W₃`).
  let x₃ : FuncSupCompletion ρ := x.clopenProj W₃
  let u₃ : FuncSupCompletion ρ := u.clopenProj W₃
  let v₃ : FuncSupCompletion ρ := v.clopenProj W₃
  let u₃C : CInfty K := CInfty.restrictClopen V u.finitePartCInfty
  let v₃C : CInfty K := CInfty.restrictClopen U v.finitePartCInfty
  have hu₃C : u₃C.toContinuousMap = u₃.toContinuousMap := DFunLike.ext _ _ fun t ↦ by
    change CInfty.restrictClopen V u.finitePartCInfty t = u.clopenProj (U ⊓ V) t
    rw [inf_comm U V, ← clopenProj_clopenProj V U u, ← finitePart_def]
    by_cases htV : t ∈ V <;> simp [htV]
  have hv₃C : v₃C.toContinuousMap = v₃.toContinuousMap := DFunLike.ext _ _ fun t ↦ by
    change CInfty.restrictClopen U v.finitePartCInfty t = v.clopenProj (U ⊓ V) t
    rw [← clopenProj_clopenProj U V v, ← finitePart_def]
    by_cases htU : t ∈ U <;> simp [htU]
  have hv₃C_nn : 0 ≤ v₃C := CInfty.le_def.mpr fun t ↦ by
    change (0 : EReal) ≤ v₃C.toContinuousMap t; rw [hv₃C]; exact clopenProj_nonneg W₃ hv t
  have hx₃_le_sum : x₃.toContinuousMap ≤ (u₃C + v₃C).toContinuousMap := by
    have h₁ : x₃ ≤ u₃ + v₃ := (clopenProj_mono W₃ hle).trans_eq (clopenProj_add W₃ u v)
    have h₂ : (u₃ + v₃).toContinuousMap = (u₃C + v₃C).toContinuousMap := by
      have hD : Dense (u₃C.finiteLocus ∩ v₃C.finiteLocus) :=
        u₃C.dense_finiteLocus.inter_of_isOpen_left v₃C.dense_finiteLocus u₃C.isOpen_finiteLocus
      refine DFunLike.coe_injective (Continuous.ext_on hD (u₃ + v₃).toContinuousMap.continuous
        (u₃C + v₃C).toContinuousMap.continuous fun t ⟨htu, htv⟩ ↦ ?_)
      have hbu : ⊥ < u₃ t := by
        rw [← toContinuousMap_apply, ← hu₃C]
        exact bot_lt_iff_ne_bot.mpr (CInfty.mem_finiteLocus_iff.mp htu).1
      have hbv : ⊥ < v₃ t := by
        rw [← toContinuousMap_apply, ← hv₃C]
        exact bot_lt_iff_ne_bot.mpr (CInfty.mem_finiteLocus_iff.mp htv).1
      change (u₃ + v₃) t = (u₃C + v₃C) t
      rw [add_apply_of_gt_bot hbu hbv, CInfty.add_apply_of_mem ⟨htu, htv⟩,
        ← toContinuousMap_apply u₃, ← hu₃C, ← toContinuousMap_apply v₃, ← hv₃C]
      rfl
    exact h₂ ▸ h₁
  have hx₃_fin : Dense {t : K | x₃.toContinuousMap t ≠ ⊥ ∧ x₃.toContinuousMap t ≠ ⊤} := by
    have hlt_top : Dense {t : K | x₃ t < ⊤} := by
      refine Dense.mono ?_ (u₃C + v₃C).dense_finiteLocus
      exact fun t ht ↦
        (hx₃_le_sum t).trans_lt (lt_top_iff_ne_top.mpr (CInfty.mem_finiteLocus_iff.mp ht).2)
    refine Dense.mono ?_ (x₃.dense_gt_bot.inter_of_isOpen_left hlt_top x₃.isOpen_gt_bot)
    exact fun _ ⟨hb, ht⟩ ↦ ⟨hb.ne', ht.ne⟩
  let x₃C : CInfty K := ⟨x₃.toContinuousMap, hx₃_fin⟩
  let y₃C : CInfty K := x₃C ⊓ u₃C
  let z₃C : CInfty K := x₃C - y₃C
  have hz₃C_nn : 0 ≤ z₃C := sub_nonneg.mpr inf_le_left
  have hz₃C_le : z₃C ≤ v₃C := by
    rw [← sub_nonneg]
    have hcalc : v₃C - z₃C = v₃C ⊓ (u₃C + v₃C - x₃C) := by
      calc
        v₃C - z₃C = (v₃C - x₃C) + (x₃C ⊓ u₃C) := by dsimp [z₃C, y₃C]; abel
        _ = ((v₃C - x₃C) + x₃C) ⊓ ((v₃C - x₃C) + u₃C) := add_inf_cInfty (v₃C - x₃C) x₃C u₃C
        _ = v₃C ⊓ (u₃C + v₃C - x₃C) := by rw [sub_add_cancel]; exact congrArg (v₃C ⊓ ·) (by abel)
    rw [hcalc]; exact le_inf hv₃C_nn (sub_nonneg.mpr hx₃_le_sum)
  let y₃ : FuncSupCompletion ρ := x₃ ⊓ u₃
  let z₃ : FuncSupCompletion ρ := ofCInftyNonneg hz₃C_nn
  have hy₃_le : y₃ ≤ u₃ := inf_le_right
  have hz₃_le : z₃ ≤ v₃ := toContinuousMap_le_toContinuousMap.mp
    (by rw [toContinuousMap_ofCInftyNonneg, ← hv₃C]; exact hz₃C_le)
  have hy₃C_eq : y₃.toContinuousMap = y₃C.toContinuousMap := by
    change x₃.toContinuousMap ⊓ u₃.toContinuousMap = x₃C.toContinuousMap ⊓ u₃C.toContinuousMap
    rw [hu₃C]
  have hxy₃ : x₃ = y₃ + z₃ :=
    eq_of_eqOn_dense'
      (y₃C.dense_finiteLocus.inter_of_isOpen_left z₃C.dense_finiteLocus y₃C.isOpen_finiteLocus)
      fun t ⟨hty, htz⟩ ↦ by
        have hby : ⊥ < y₃ t := by
          rw [← toContinuousMap_apply, hy₃C_eq]
          exact bot_lt_iff_ne_bot.mpr (CInfty.mem_finiteLocus_iff.mp hty).1
        have hbz : ⊥ < z₃ t := bot_lt_iff_ne_bot.mpr (CInfty.mem_finiteLocus_iff.mp htz).1
        rw [add_apply_of_gt_bot hby hbz, ← toContinuousMap_apply y₃, hy₃C_eq,
          ofCInftyNonneg_apply, CInfty.toContinuousMap_apply,
          ← CInfty.add_apply_of_mem ⟨hty, htz⟩, add_sub_cancel y₃C x₃C]
        rfl
  refine ⟨y₁ + y₂ + y₃, z₂ + z₃, ?_, ?_, ?_⟩
  · calc
      x = x.clopenProj W₁ + x.clopenProj W₂ + x.clopenProj W₃ := (three_clopen_decomp U V x).symm
      _ = y₁ + (y₂ + z₂) + (y₃ + z₃) := by rw [← hxy₂, ← hxy₃]
      _ = (y₁ + y₂ + y₃) + (z₂ + z₃) := by abel
  · calc
      y₁ + y₂ + y₃ ≤ u.clopenProj W₁ + u.clopenProj W₂ + u.clopenProj W₃ :=
        add_le_add (add_le_add hy₁_le hy₂_le_u₂) hy₃_le
      _ = u := three_clopen_decomp U V u
  · calc
      z₂ + z₃ = 0 + z₂ + z₃ := by rw [zero_add]
      _ ≤ v.clopenProj W₁ + v.clopenProj W₂ + v.clopenProj W₃ :=
        add_le_add (add_le_add hv₁_nn hz₂_le) hz₃_le
      _ = v := three_clopen_decomp U V v

end FiniteAndInfiniteParts
end FuncSupCompletion
end Papers.arxiv_2306_06248
