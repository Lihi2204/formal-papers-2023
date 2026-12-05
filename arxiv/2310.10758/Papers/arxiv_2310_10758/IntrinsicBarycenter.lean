module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Chen, Yeshwanth Cherapanamjeri,
   "Statistical Barriers to Affine-equivariant Estimation", arXiv:2310.10758,
   https://arxiv.org/abs/2310.10758v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.IsotropicConvex.Isotropic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Intrinsic Affine-Equivariant Barycenter

Formalizes the intrinsic affine-equivariant barycenter `affineBarycenter` used as the convex-set
selection rule in Algorithm 1 (`alg:gentuk`, `thm:gen_tuk_existence`) of Chen–Cherapanamjeri
(`arXiv:2310.10758v1`).

For any subset `T ⊆ ℝ^d` (including lower-dimensional convex subsets and singletons),
`affineBarycenter T` embeds `T` into its intrinsic affine hull `affineSpan ℝ T`, computes the
Euclidean centroid `Convex.barycenter`, and embeds back into `ℝ^d`.

## Main declarations

- `affineBarycenter`, `affineBarycenter_def`, `affineBarycenter_empty`,
  `affineBarycenter_singleton`
- `affineBarycenter_mem`: `affineBarycenter T ∈ T` for nonempty compact convex `T ⊆ ℝ^d`
- `affineBarycenter_affineEquiv`: `affineBarycenter (e '' T) = e (affineBarycenter T)` for every
  invertible affine equivalence `e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)`
-/

public section

open scoped RealInnerProductSpace Pointwise

namespace Papers.arxiv_2310_10758

section IntrinsicBarycenter

open MeasureTheory Set

private noncomputable def subspaceIso {d : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
  (stdOrthonormalBasis ℝ V).repr

private noncomputable def affineBasepoint {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  by classical exact if h : T.Nonempty then h.some else 0

private lemma affineBasepoint_mem {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : T.Nonempty) : affineBasepoint T ∈ T := by
  classical
  simp only [affineBasepoint, hT, ↓reduceDIte]
  exact hT.some_mem

private noncomputable def pullToSubspace {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (affineSpan ℝ T).direction))) :=
  subspaceIso (affineSpan ℝ T).direction ''
    {v : (affineSpan ℝ T).direction | x₀ + (v : EuclideanSpace ℝ (Fin d)) ∈ T}

private lemma mem_pullToSubspace_iff {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (x₀ : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ (affineSpan ℝ T).direction))) :
    y ∈ pullToSubspace T x₀ ↔
      x₀ + ((subspaceIso (affineSpan ℝ T).direction).symm y : EuclideanSpace ℝ (Fin d)) ∈ T := by
  simp only [pullToSubspace, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simp [hv]
  · intro hy
    refine ⟨(subspaceIso (affineSpan ℝ T).direction).symm y, hy, ?_⟩
    simp

private lemma image_pullToSubspace {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ affineSpan ℝ T) :
    (fun y ↦ x₀ + ((subspaceIso (affineSpan ℝ T).direction).symm y :
      EuclideanSpace ℝ (Fin d))) '' pullToSubspace T x₀ = T := by
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_pullToSubspace_iff x₀ y).mp hy
  · intro hz
    have hv : z - x₀ ∈ (affineSpan ℝ T).direction := by
      rw [← vsub_eq_sub]
      exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ T hz) hx₀
    refine ⟨subspaceIso (affineSpan ℝ T).direction ⟨z - x₀, hv⟩, ?_, ?_⟩
    · rw [mem_pullToSubspace_iff x₀]
      simpa using hz
    · simp

private lemma pullToSubspace_convex {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : Convex ℝ T) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (pullToSubspace T x₀) := by
  have hsub : Convex ℝ {v : (affineSpan ℝ T).direction |
      x₀ + (v : EuclideanSpace ℝ (Fin d)) ∈ T} := by
    intro u hu v hv a b ha hb hab
    simp only [Set.mem_ofPred_eq, Submodule.coe_add, Submodule.coe_smul] at hu hv ⊢
    have hEq : x₀ + (a • (u : EuclideanSpace ℝ (Fin d)) + b • (v : EuclideanSpace ℝ (Fin d))) =
        a • (x₀ + (u : EuclideanSpace ℝ (Fin d))) +
          b • (x₀ + (v : EuclideanSpace ℝ (Fin d))) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rw [hEq]
    exact hT hu hv ha hb hab
  exact hsub.linear_image (subspaceIso (affineSpan ℝ T).direction).toLinearMap

private lemma pullToSubspace_isCompact {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsCompact T) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsCompact (pullToSubspace T x₀) := by
  let L : (affineSpan ℝ T).direction → EuclideanSpace ℝ (Fin d) := fun v ↦ x₀ + (v : _)
  have hL_closed : IsClosed (Set.range L) := by
    let A := AffineSubspace.mk' x₀ (affineSpan ℝ T).direction
    have hA : (A : Set (EuclideanSpace ℝ (Fin d))) = Set.range L := by
      ext z
      simp only [A, AffineSubspace.mem_mk', SetLike.mem_coe, Set.mem_range, L]
      constructor
      · intro hz
        refine ⟨⟨z - x₀, hz⟩, by simp⟩
      · rintro ⟨v, rfl⟩
        simp
    rw [← hA]
    exact A.isClosed_of_finiteDimensional
  have hL_emb : Topology.IsClosedEmbedding L :=
    ⟨Topology.IsInducing.isEmbedding
      ((Homeomorph.addLeft x₀).isInducing.comp Topology.IsInducing.subtypeVal), hL_closed⟩
  have hpre : {v : (affineSpan ℝ T).direction |
      x₀ + (v : EuclideanSpace ℝ (Fin d)) ∈ T} = L ⁻¹' T := rfl
  have hc_sub : IsCompact {v : (affineSpan ℝ T).direction |
      x₀ + (v : EuclideanSpace ℝ (Fin d)) ∈ T} := by
    rw [hpre]
    exact hL_emb.isCompact_preimage hT
  exact hc_sub.image (subspaceIso _).continuous

private lemma pullToSubspace_nonempty {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : T.Nonempty) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ affineSpan ℝ T) :
    (pullToSubspace T x₀).Nonempty := by
  obtain ⟨z, hz⟩ := hT
  have hv : z - x₀ ∈ (affineSpan ℝ T).direction := by
    rw [← vsub_eq_sub]
    exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ T hz) hx₀
  refine ⟨subspaceIso (affineSpan ℝ T).direction ⟨z - x₀, hv⟩, ?_⟩
  rw [mem_pullToSubspace_iff x₀]
  simpa using hz

private lemma pullToSubspace_affineSpan_eq_top {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : T.Nonempty) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ affineSpan ℝ T) :
    affineSpan ℝ (pullToSubspace T x₀) = ⊤ := by
  let V := (affineSpan ℝ T).direction
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := subspaceIso V
  let φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (AffineEquiv.vaddConst ℝ x₀).toAffineMap.comp
      ((V.subtype.toAffineMap).comp e.symm.toLinearMap.toAffineMap)
  have himg : φ '' pullToSubspace T x₀ = T := by
    have hfun : (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →
        EuclideanSpace ℝ (Fin d)) =
        fun y ↦ x₀ + (e.symm y : EuclideanSpace ℝ (Fin d)) := by
      ext y
      simp [φ, add_comm]
    rw [hfun]
    exact image_pullToSubspace hx₀
  have hspan_image : (affineSpan ℝ (pullToSubspace T x₀)).map φ = affineSpan ℝ T := by
    rw [AffineSubspace.map_span, himg]
  have hdir_map := congrArg AffineSubspace.direction hspan_image
  rw [AffineSubspace.map_direction] at hdir_map
  have hφlin : φ.linear = V.subtype.comp e.symm.toLinearMap := by
    ext y
    simp [φ]
  have hinj : Function.Injective φ.linear := by
    rw [hφlin]
    exact V.injective_subtype.comp e.symm.injective
  have hrank := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective φ.linear hinj (affineSpan ℝ (pullToSubspace T x₀)).direction)
  have h1 : Submodule.map φ.linear (affineSpan ℝ (pullToSubspace T x₀)).direction = V := hdir_map
  rw [h1] at hrank
  have hfin : Module.finrank ℝ (affineSpan ℝ (pullToSubspace T x₀)).direction =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) :=
    hrank.trans (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  have hdir_top : (affineSpan ℝ (pullToSubspace T x₀)).direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq hfin
  exact AffineSubspace.ext_of_direction_eq
    (by simp [hdir_top]) ⟨_, Set.mem_inter (subset_affineSpan ℝ _
      (pullToSubspace_nonempty hT hx₀).some_mem) (AffineSubspace.mem_top ℝ _ _)⟩

private lemma pullToSubspace_interior_nonempty {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_conv : Convex ℝ T) (hT_ne : T.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ affineSpan ℝ T) :
    (interior (pullToSubspace T x₀)).Nonempty :=
  ((pullToSubspace_convex hT_conv x₀).interior_nonempty_iff_affineSpan_eq_top).mpr
    (pullToSubspace_affineSpan_eq_top hT_ne hx₀)

private lemma barycenter_mem_of_convex_isCompact_interior {r : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin r))} (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty) :
    Convex.barycenter K ∈ K := by
  have hfin : volume K ≠ ⊤ := hK_comp.measure_lt_top.ne
  have hpos : volume K ≠ 0 :=
    (lt_of_lt_of_le (isOpen_interior.measure_pos volume hK_int) (measure_mono interior_subset)).ne'
  have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin r) ↦ x) K :=
    continuous_id.continuousOn.integrableOn_compact hK_comp
  rw [Convex.barycenter_def, ← MeasureTheory.setAverage_eq]
  exact hK_conv.set_average_mem hK_comp.isClosed hpos hfin
    (ae_restrict_mem hK_comp.isClosed.measurableSet) hint

private lemma barycenter_image_linearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (φ : E₁ ≃ₗᵢ[ℝ] E₂) (K : Set E₁) :
    Convex.barycenter (φ '' K) = φ (Convex.barycenter K) := by
  have hmp : MeasurePreserving φ.toMeasurableEquiv volume volume := φ.measurePreserving
  have hvol : volume.real (φ '' K) = volume.real K := by
    rw [Measure.real, Measure.real, ← hmp.measure_preimage_equiv (φ '' K)]
    simp [φ.injective.preimage_image]
  have hmap_res : Measure.map φ.toMeasurableEquiv (volume.restrict K) =
      volume.restrict (φ '' K) := by
    ext s hs
    rw [φ.toMeasurableEquiv.map_apply, Measure.restrict_apply (φ.toMeasurableEquiv.measurable hs),
      Measure.restrict_apply hs, ← hmp.measure_preimage_equiv (s ∩ φ '' K)]
    congr 1
    ext x
    simp [φ.injective.mem_set_image]
  have hint_eq : ∫ y in φ '' K, y = φ (∫ x in K, x) := by
    rw [← hmap_res, φ.toMeasurableEquiv.measurableEmbedding.integral_map]
    change ∫ x in K, φ x = φ (∫ x in K, x)
    exact φ.toContinuousLinearEquiv.integral_comp_comm (fun x : E₁ ↦ x)
  rw [Convex.barycenter_def, Convex.barycenter_def, hvol, hint_eq, map_smul]

private noncomputable def affineBarycenterAt {d : ℕ}
    (T : Set (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x₀ + ((subspaceIso (affineSpan ℝ T).direction).symm
    (Convex.barycenter (pullToSubspace T x₀)) : EuclideanSpace ℝ (Fin d))

private lemma affineBarycenterAt_eq_of_mem {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_conv : Convex ℝ T) (hT_comp : IsCompact T) (hT_ne : T.Nonempty)
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ affineSpan ℝ T) (hx₁ : x₁ ∈ affineSpan ℝ T) :
    affineBarycenterAt T x₁ = affineBarycenterAt T x₀ := by
  let a : EuclideanSpace ℝ (Fin (Module.finrank ℝ (affineSpan ℝ T).direction)) :=
    subspaceIso (affineSpan ℝ T).direction ⟨x₀ - x₁, by
      rw [← vsub_eq_sub]
      exact AffineSubspace.vsub_mem_direction hx₀ hx₁⟩
  have hpull : pullToSubspace T x₁ = a +ᵥ pullToSubspace T x₀ := by
    ext y
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_pullToSubspace_iff x₁,
      mem_pullToSubspace_iff x₀]
    have hsub : x₁ + ((subspaceIso (affineSpan ℝ T).direction).symm y : EuclideanSpace ℝ (Fin d)) =
        x₀ + ((subspaceIso (affineSpan ℝ T).direction).symm (-a + y) :
          EuclideanSpace ℝ (Fin d)) := by
      simp only [a, map_add, map_neg, LinearIsometryEquiv.symm_apply_apply, Submodule.coe_add,
        Submodule.coe_neg]
      abel
    rw [hsub]
  have hbar := Convex.barycenter_vadd_of_isCompact (pullToSubspace_isCompact hT_comp x₀)
    (pullToSubspace_interior_nonempty hT_conv hT_ne hx₀) a
  simp only [affineBarycenterAt, hpull, hbar, map_add, LinearIsometryEquiv.symm_apply_apply,
    Submodule.coe_add, a]
  abel

/-- **Intrinsic affine-equivariant barycenter** of `T ⊆ ℝ^d`: places a basepoint `x₀ ∈ T`
(or `0` if empty), computes the Euclidean centroid `Convex.barycenter` in the intrinsic
`Module.finrank ℝ (affineSpan ℝ T).direction`-dimensional affine hull of `T`, and embeds back
into `EuclideanSpace ℝ (Fin d)`. Returns `0` when `T = ∅` and `x` when `T = {x}`. -/
noncomputable def affineBarycenter {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact if hT : T.Nonempty then
    let x₀ := hT.some
    let V := (affineSpan ℝ T).direction
    let iso : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
      (stdOrthonormalBasis ℝ V).repr
    x₀ + (iso.symm (Convex.barycenter (iso '' {v : V | x₀ + (v : _) ∈ T})) : _)
  else 0

/-- Definitional unfolding lemma for `affineBarycenter`. -/
theorem affineBarycenter_def {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d))) :
    affineBarycenter T = by
      classical
      exact if hT : T.Nonempty then
        let x₀ := hT.some
        let V := (affineSpan ℝ T).direction
        let iso : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
          (stdOrthonormalBasis ℝ V).repr
        x₀ + (iso.symm (Convex.barycenter (iso '' {v : V | x₀ + (v : _) ∈ T})) : _)
      else 0 := by
  rfl

private lemma affineBarycenter_eq_affineBarycenterAt {d : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : T.Nonempty) :
    affineBarycenter T = affineBarycenterAt T (affineBasepoint T) := by
  classical
  simp [affineBarycenter, affineBarycenterAt, affineBasepoint, hT, pullToSubspace, subspaceIso]

/-- The intrinsic affine barycenter of the empty set is `0`. -/
@[simp]
lemma affineBarycenter_empty {d : ℕ} :
    affineBarycenter (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  classical
  simp [affineBarycenter]

/-- The intrinsic affine barycenter of a singleton `{x}` is `x`. -/
@[simp]
lemma affineBarycenter_singleton {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    affineBarycenter ({x} : Set (EuclideanSpace ℝ (Fin d))) = x := by
  classical
  have hne : ({x} : Set (EuclideanSpace ℝ (Fin d))).Nonempty := Set.singleton_nonempty x
  rw [affineBarycenter_eq_affineBarycenterAt hne]
  have hx₀ : affineBasepoint ({x} : Set (EuclideanSpace ℝ (Fin d))) = x :=
    Set.mem_singleton_iff.mp (affineBasepoint_mem hne)
  have hdir : (affineSpan ℝ ({x} : Set (EuclideanSpace ℝ (Fin d)))).direction = ⊥ := by
    simp
  have hr :
      Module.finrank ℝ (affineSpan ℝ ({x} : Set (EuclideanSpace ℝ (Fin d)))).direction = 0 := by
    rw [hdir, finrank_bot]
  have hzero : Subsingleton (EuclideanSpace ℝ (Fin
      (Module.finrank ℝ (affineSpan ℝ ({x} : Set (EuclideanSpace ℝ (Fin d)))).direction))) := by
    rw [hr]
    infer_instance
  simp only [affineBarycenterAt, hx₀]
  have hzero_bar : Convex.barycenter (pullToSubspace ({x} : Set (EuclideanSpace ℝ (Fin d))) x) =
      0 := Subsingleton.elim _ _
  simp [hzero_bar]

/-- For every nonempty compact convex set `T ⊆ ℝ^d` (including lower-dimensional sets and
singletons), its intrinsic affine barycenter `affineBarycenter T` belongs to `T`. -/
theorem affineBarycenter_mem {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_conv : Convex ℝ T) (hT_comp : IsCompact T) (hT_ne : T.Nonempty) :
    affineBarycenter T ∈ T := by
  rw [affineBarycenter_eq_affineBarycenterAt hT_ne]
  let x₀ := affineBasepoint T
  have hx₀ : x₀ ∈ affineSpan ℝ T := subset_affineSpan ℝ T (affineBasepoint_mem hT_ne)
  have hmem : Convex.barycenter (pullToSubspace T x₀) ∈ pullToSubspace T x₀ :=
    barycenter_mem_of_convex_isCompact_interior (pullToSubspace_convex hT_conv x₀)
      (pullToSubspace_isCompact hT_comp x₀) (pullToSubspace_interior_nonempty hT_conv hT_ne hx₀)
  exact (mem_pullToSubspace_iff x₀ _).mp hmem

/-- Unconditional affine equivariance of `affineBarycenter` on every nonempty compact convex set
`T ⊆ ℝ^d` under every invertible affine map `e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] _`. -/
theorem affineBarycenter_affineEquiv {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_conv : Convex ℝ T) (hT_comp : IsCompact T) (hT_ne : T.Nonempty)
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    affineBarycenter (e '' T) = e (affineBarycenter T) := by
  let T' := (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) '' T
  have hT'_ne : T'.Nonempty := hT_ne.image e
  have hT'_conv : Convex ℝ T' := hT_conv.affine_image e.toAffineMap
  have hT'_comp : IsCompact T' := hT_comp.image e.continuous_of_finiteDimensional
  let x₀ := affineBasepoint T
  have hx₀_T : x₀ ∈ T := affineBasepoint_mem hT_ne
  have hx₀ : x₀ ∈ affineSpan ℝ T := subset_affineSpan ℝ T hx₀_T
  have hex₀ : e x₀ ∈ affineSpan ℝ T' := subset_affineSpan ℝ T' (Set.mem_image_of_mem e hx₀_T)
  have hbase_T : affineBarycenter T = affineBarycenterAt T x₀ :=
    affineBarycenter_eq_affineBarycenterAt hT_ne
  have hbase_T' : affineBarycenter T' = affineBarycenterAt T' (e x₀) := by
    rw [affineBarycenter_eq_affineBarycenterAt hT'_ne]
    exact affineBarycenterAt_eq_of_mem hT'_conv hT'_comp hT'_ne
      hex₀ (subset_affineSpan ℝ T' (affineBasepoint_mem hT'_ne))
  rw [show e '' T = T' from rfl, hbase_T, hbase_T']
  have hspan_eq : (affineSpan ℝ T).map e.toAffineMap = affineSpan ℝ T' :=
    AffineSubspace.map_span e.toAffineMap T
  have hdir_map : Submodule.map e.linear.toLinearMap (affineSpan ℝ T).direction =
      (affineSpan ℝ T').direction := by
    have h := congrArg AffineSubspace.direction hspan_eq
    simpa [AffineSubspace.map_direction] using h
  let L_sub : (affineSpan ℝ T).direction ≃ₗ[ℝ] (affineSpan ℝ T').direction :=
    (Submodule.equivMapOfInjective e.linear.toLinearMap e.linear.injective _).trans
      (LinearEquiv.ofEq _ _ hdir_map)
  have hr : Module.finrank ℝ (affineSpan ℝ T).direction =
      Module.finrank ℝ (affineSpan ℝ T').direction := L_sub.finrank_eq
  let J : EuclideanSpace ℝ (Fin (Module.finrank ℝ (affineSpan ℝ T).direction)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (affineSpan ℝ T').direction)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hr)
  let T_lin : EuclideanSpace ℝ (Fin (Module.finrank ℝ (affineSpan ℝ T).direction)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (affineSpan ℝ T).direction)) :=
    ((subspaceIso (affineSpan ℝ T).direction).symm.toLinearEquiv.trans L_sub).trans
      ((subspaceIso (affineSpan ℝ T').direction).toLinearEquiv.trans
        J.symm.toLinearEquiv)
  have hJT : ∀ y, (subspaceIso (affineSpan ℝ T').direction).symm (J (T_lin y)) =
      L_sub ((subspaceIso (affineSpan ℝ T).direction).symm y) := by
    intro y
    simp [T_lin]
  have hL_coe : ∀ v : (affineSpan ℝ T).direction,
      (L_sub v : EuclideanSpace ℝ (Fin d)) = e.linear (v : EuclideanSpace ℝ (Fin d)) :=
    fun _ ↦ rfl
  have he_add : ∀ w : EuclideanSpace ℝ (Fin d), e (x₀ + w) = e x₀ + e.linear w := by
    intro w
    rw [add_comm x₀ w, ← vadd_eq_add, e.map_vadd, vadd_eq_add, add_comm]
  have hpull_map :
      pullToSubspace T' (e x₀) = J '' (T_lin '' pullToSubspace T x₀) := by
    ext z
    rw [mem_pullToSubspace_iff (e x₀)]
    constructor
    · intro hz
      obtain ⟨y, hy⟩ : ∃ y, J (T_lin y) = z :=
        ⟨T_lin.symm (J.symm z), by simp⟩
      refine ⟨T_lin y, ⟨y, ?_, rfl⟩, hy⟩
      rw [mem_pullToSubspace_iff x₀]
      have hcoe := congrArg Subtype.val (hJT y)
      rw [hy, hL_coe] at hcoe
      rw [hcoe, ← he_add] at hz
      exact e.injective.mem_set_image.mp hz
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      rw [mem_pullToSubspace_iff x₀] at hy
      have hcoe := congrArg Subtype.val (hJT y)
      rw [hL_coe] at hcoe
      rw [hcoe, ← he_add]
      exact Set.mem_image_of_mem e hy
  simp only [affineBarycenterAt, hpull_map]
  rw [barycenter_image_linearIsometryEquiv J, Convex.barycenter_image_linearEquiv T_lin]
  have hcoe := congrArg Subtype.val (hJT (Convex.barycenter (pullToSubspace T x₀)))
  rw [hL_coe] at hcoe
  rw [hcoe, ← he_add]

end IntrinsicBarycenter

end Papers.arxiv_2310_10758
