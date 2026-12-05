module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangyue Zhang, "Notes on any given number
   of non-hyperbolic physical measures of some partially hyperbolic diffeomorphism",
   arXiv:2310.19363v2, https://arxiv.org/abs/2310.19363v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.PhysicalMeasure
public import PaperLib.Dynamics.Hyperbolic.PartiallyHyperbolic
public import PaperLib.Geometry.Riemannian.FlatTorus
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2310_19363.CatRotationErgodic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

import PaperLib.Dynamics.Ergodic.ErgodicBasin
import PaperLib.Geometry.Riemannian.ProductSpectrum
import PaperLib.Dynamics.Torus.Automorphism
import Mathlib.Topology.MetricSpace.Basic

/-!
# Absence of Physical Measures for Direct Products with the Identity

This module formalizes the remark in `main.tex` showing that
taking the direct product `φ × id_{M₂}` of any map (or diffeomorphism) `φ : M₁ → M₁` with the
identity map on a positive-dimensional compact Riemannian manifold `M₂` yields a system with no
physical measures:

1. **Fiber confinement of ergodic basins**: any ergodic basin `ergodicBasin (Prod.map φ id) μ` is
   contained in a single slice `Set.univ ×ˢ {y₀}`, because `y`-distances `z ↦ dist z.2 y₀` are
   constant along orbits of `Prod.map φ id`.
2. **General vanishing of physical measures**: on any product `(M₁ × M₂, I₁.prod I₂)` of compact
   metric Riemannian manifolds with `Nontrivial E₂`, `physicalMeasures (I₁.prod I₂) (Prod.map φ id)`
   is empty.
3. **Partially hyperbolic witness with empty physical measures**: `catRotation 0` equals
   `arnoldCatMap × id_{S¹}` on `UnitAddTorus (Fin 2) × UnitAddCircle`, which is partially
   hyperbolic yet admits no physical measures.

## Main declarations

- `Papers.«arxiv-2310.19363».ergodicBasin_prod_id_subset`: every ergodic basin of `Prod.map φ id`
  lies inside a single `M₁ × {y₀}` fiber.
- `Papers.«arxiv-2310.19363».physicalMeasures_prod_id_eq_empty`: general vanishing of
  `physicalMeasures (I₁.prod I₂) (Prod.map φ id)` for `[Nontrivial E₂]`.
- `Papers.«arxiv-2310.19363».physicalMeasures_homeomorph_prod_refl_eq_empty`: homeomorphism /
  diffeomorphism phrasing `φ.prodCongr (Homeomorph.refl M₂)`.
- `Papers.«arxiv-2310.19363».exists_partiallyHyperbolic_physicalMeasures_eq_empty`: `catRotation 0`
  (`arnoldCatMap × id`) on `UnitAddTorus (Fin 2) × UnitAddCircle` is partially hyperbolic and has
  no physical measures.

## Source correspondence

Corresponds to the remark preceding Theorem 0.3 in `main.tex`
(line 293).
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ENNReal FlatTorus PhysicalMeasure TauCeti Topology

namespace Papers.arxiv_2310_19363

/-- Every forward Birkhoff ergodic basin of `Prod.map φ id : M₁ × M₂ → M₁ × M₂` is contained in a
single horizontal slice `Set.univ ×ˢ {y₀}`. -/
theorem ergodicBasin_prod_id_subset
    {M₁ : Type*} [TopologicalSpace M₁]
    {M₂ : Type*} [MetricSpace M₂]
    [MeasurableSpace M₁] [MeasurableSpace M₂]
    {φ : M₁ → M₁} {μ : Measure (M₁ × M₂)} {x₀ : M₁} {y₀ : M₂}
    (h₀ : (x₀, y₀) ∈ ergodicBasin (Prod.map φ id) μ) :
    ergodicBasin (Prod.map φ id) μ ⊆ Set.univ ×ˢ {y₀} := by
  rintro ⟨x, y⟩ hxy
  refine ⟨Set.mem_univ x, ?_⟩
  let ψ : C(M₁ × M₂, ℝ) := ⟨fun p ↦ dist p.2 y₀, continuous_snd.dist continuous_const⟩
  have havg : ∀ (a : M₁) (b : M₂),
      Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ (Prod.map φ id) ψ N (a, b))
        atTop (𝓝 (dist b y₀)) := by
    intro a b
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hiter : ∀ k : ℕ, ((Prod.map φ id)^[k] (a, b)).2 = b := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Prod.map_apply, id_eq, ih]
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    have hsum : ∑ k ∈ Finset.range N, ψ ((Prod.map φ id)^[k] (a, b)) =
        (N : ℝ) * dist b y₀ := by
      calc ∑ k ∈ Finset.range N, ψ ((Prod.map φ id)^[k] (a, b))
          = ∑ _k ∈ Finset.range N, dist b y₀ := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              change dist ((Prod.map φ id)^[k] (a, b)).2 y₀ = dist b y₀
              rw [hiter k]
        _ = (N : ℝ) * dist b y₀ := by simp
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  have h0_eq : dist y₀ y₀ = ∫ p, ψ p ∂μ := tendsto_nhds_unique (havg x₀ y₀) (h₀ ψ)
  have hxy_eq : dist y y₀ = ∫ p, ψ p ∂μ := tendsto_nhds_unique (havg x y) (hxy ψ)
  rw [Set.mem_singleton_iff]
  exact dist_eq_zero.mp (hxy_eq.trans (h0_eq.symm.trans (dist_self y₀)))

/-- Direct products `Prod.map φ id` with the identity map on a positive-dimensional compact
metric Riemannian manifold `(M₂, I₂)` (`[Nontrivial E₂]`) admit no physical measures. -/
theorem physicalMeasures_prod_id_eq_empty
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
    [CompactSpace M₁] [SecondCountableTopology M₁]
    [MeasurableSpace M₁] [BorelSpace M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContinuousRiemannianBundle E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [Nontrivial E₂]
    {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
    {M₂ : Type*} [MetricSpace M₂] [CompactSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
    [MeasurableSpace M₂] [BorelSpace M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContinuousRiemannianBundle E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    (φ : M₁ → M₁) :
    physicalMeasures (M := M₁ × M₂) (I₁.prod I₂) (Prod.map φ id) = ∅ := by
  ext μ
  simp only [mem_physicalMeasures_iff, Set.mem_empty_iff_false, iff_false]
  intro hμ
  obtain ⟨⟨x₀, y₀⟩, h₀⟩ := hμ.nonempty_ergodicBasin
  have hsub : ergodicBasin (Prod.map φ id) μ ⊆ Set.univ ×ˢ {y₀} :=
    ergodicBasin_prod_id_subset h₀
  have hslice_zero :
      TauCeti.riemannianVolume (I₁.prod I₂) (M₁ × M₂) (Set.univ ×ˢ {y₀}) = 0 := by
    rw [TauCeti.Manifold.riemannianVolume_prod, Measure.prod_prod,
      riemannianVolume_singleton I₂ y₀, mul_zero]
  exact hμ.volume_ergodicBasin_pos.ne' (measure_mono_null hsub hslice_zero)

/-- Bundled homeomorphism / diffeomorphism form of `physicalMeasures_prod_id_eq_empty` for
`φ.prodCongr (Homeomorph.refl M₂)`. -/
theorem physicalMeasures_homeomorph_prod_refl_eq_empty
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
    [CompactSpace M₁] [SecondCountableTopology M₁]
    [MeasurableSpace M₁] [BorelSpace M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [IsContinuousRiemannianBundle E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [Nontrivial E₂]
    {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
    {M₂ : Type*} [MetricSpace M₂] [CompactSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
    [MeasurableSpace M₂] [BorelSpace M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContinuousRiemannianBundle E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    (φ : M₁ ≃ₜ M₁) :
    physicalMeasures (M := M₁ × M₂) (I₁.prod I₂) (φ.prodCongr (Homeomorph.refl M₂)) = ∅ :=
  physicalMeasures_prod_id_eq_empty I₁ I₂ φ

/-- On `UnitAddTorus (Fin 2) × UnitAddCircle`, `catRotation 0` (`arnoldCatMap × id`) is a
partially hyperbolic diffeomorphism that admits no physical measures. -/
theorem exists_partiallyHyperbolic_physicalMeasures_eq_empty :
    let I := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)
    let g := catRotation 0
    Dynamics.IsPartiallyHyperbolic I g ∧ physicalMeasures I g = ∅ := by
  intro I g
  refine ⟨(isPartiallyHyperbolicWith_catRotation 0).isPartiallyHyperbolic, ?_⟩
  have hmap : (g : UnitAddTorus (Fin 2) × UnitAddCircle → _) =
      Prod.map Dynamics.arnoldCatMap id := by
    ext p <;> simp [g]
  rw [hmap]
  exact physicalMeasures_prod_id_eq_empty
    (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 𝓘(ℝ) Dynamics.arnoldCatMap

end Papers.arxiv_2310_19363

end
