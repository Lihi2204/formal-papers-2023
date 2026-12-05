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
public import Papers.arxiv_2310_19363.MorseSmaleCircle
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Dynamics.Ergodic.ErgodicBasin
import PaperLib.Dynamics.Torus.Automorphism
import PaperLib.Geometry.Riemannian.ProductSpectrum
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Any Finite Number of Non-Hyperbolic Physical Measures for a Partially Hyperbolic Diffeomorphism

This module formalizes the main construction and Theorem 0.3 of
`main.tex`, together with its multiple-center generalization:

1. **Construction of `g = f × h`**: combining `f = catRotation α` (`A × τ_α`) on
   `UnitAddTorus (Fin 2) × UnitAddCircle` with the Morse–Smale circle diffeomorphism
   `h = msCircle l hl` having `2 * l` alternating sources and sinks yields a `C¹` (in fact
   `C^∞`) diffeomorphism `exampleDiffeo l hl α` on
   `(UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle` that is partially hyperbolic.
2. **Exact basin characterization and exhaustion**: for each sink `msSink l i` (`i : Fin l`),
   the product measure `exampleSinkMeasure l i = volume × δ_{msSink l i}` satisfies the exact
   basin identity `ergodicBasin g (μ i) = ergodicBasin f m ×ˢ msSinkArc l i`, has positive
   Riemannian volume `1 / l`, and the union of all `l` basins has full Riemannian volume. Hence
   `physicalMeasures I g = Set.range (exampleSinkMeasure l)` with cardinality `l`.
3. **Non-hyperbolicity**: every invariant probability measure of `exampleDiffeo l hl α` — and in
   particular each physical measure `exampleSinkMeasure l i` — fails to be hyperbolic because every
   point admits a nonzero tangent vector along the rotation coordinate with Lyapunov exponent `0`.
4. **Main existence theorems (`ℕ` and `ℤ⁺`) and multiple-center generalization**: for every
   positive integer `l`, there exists a partially hyperbolic diffeomorphism admitting exactly `l`
   physical measures, all non-hyperbolic, with full-volume basin union, including in the
   multiple-center setting `UnitAddTorus (Fin 2) × UnitAddTorus (Fin k) × UnitAddCircle` (`0 < k`).

## Main declarations

- `Papers.«arxiv-2310.19363».exampleDiffeo`, `Papers.«arxiv-2310.19363».exampleDiffeo_def`,
  `Papers.«arxiv-2310.19363».exampleDiffeo_apply`,
  `Papers.«arxiv-2310.19363».exampleSinkMeasure`,
  `Papers.«arxiv-2310.19363».exampleSinkMeasure_def`: construction of `g = f × h` and the `l`
  sink product measures `m_{T² × S¹} × δ_{u_{2i}}`.
- `Papers.«arxiv-2310.19363».isPartiallyHyperbolic_exampleDiffeo`: partial hyperbolicity of `g`.
- `Papers.«arxiv-2310.19363».ergodicBasin_exampleDiffeo_sinkMeasure`: exact basin equality
  `B(μ_i) = B(f, m) × msSinkArc l i`.
- `Papers.«arxiv-2310.19363».physicalMeasures_exampleDiffeo_eq_range`,
  `Papers.«arxiv-2310.19363».ncard_physicalMeasures_exampleDiffeo`,
  `Papers.«arxiv-2310.19363».not_isHyperbolicMeasure_exampleDiffeo`,
  `Papers.«arxiv-2310.19363».main_exampleDiffeo_physicalMeasures`: full characterization of the
  `l` non-hyperbolic physical measures and full-volume basin union for `exampleDiffeo l hl α`.
- `Papers.«arxiv-2310.19363».exists_partiallyHyperbolic_exact_physicalMeasures`,
  `Papers.«arxiv-2310.19363».exists_partiallyHyperbolic_exact_physicalMeasures_int`: existential
  main theorem for `l : ℕ` (`0 < l`) and `l : ℤ` (`0 < l`).
- `Papers.«arxiv-2310.19363».exampleMultiDiffeo`,
  `Papers.«arxiv-2310.19363».exists_partiallyHyperbolic_multiCenter_physicalMeasures`:
  multiple-center generalization on `(UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)) × UnitAddCircle`
  (`0 < k`).

## Source correspondence

Corresponds to `main.tex`, Theorem 0.3, the
construction of `g`, its proof, and the multiple-center remark on line 307.
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal FlatTorus Manifold PhysicalMeasure TauCeti Topology

namespace Papers.arxiv_2310_19363

/-! ### 1. Construction of `g = f × h` and the `l` sink measures -/

/-- The product diffeomorphism `g = catRotation α × msCircle l hl` on
`(UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle`. -/
@[expose] def exampleDiffeo (l : ℕ) (hl : 0 < l) (α : ℝ) :
    (UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle ≃ₜ
      (UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle :=
  (catRotation α).prodCongr (msCircle l hl)

/-- Definitional unfolding of `exampleDiffeo`. -/
lemma exampleDiffeo_def (l : ℕ) (hl : 0 < l) (α : ℝ) :
    exampleDiffeo l hl α = (catRotation α).prodCongr (msCircle l hl) :=
  rfl

/-- Pointwise evaluation of `exampleDiffeo l hl α`. -/
@[simp, grind =]
theorem exampleDiffeo_apply (l : ℕ) (hl : 0 < l) (α : ℝ)
    (p : (UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle) :
    exampleDiffeo l hl α p = (catRotation α p.1, msCircle l hl p.2) :=
  rfl

/-- Forward iterates of `exampleDiffeo l hl α`. -/
@[simp, grind =]
theorem exampleDiffeo_iterate (l : ℕ) (hl : 0 < l) (α : ℝ) (n : ℕ)
    (p : (UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle) :
    (exampleDiffeo l hl α)^[n] p = ((catRotation α)^[n] p.1, (msCircle l hl)^[n] p.2) := by
  induction n generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, exampleDiffeo_apply]
    congr 1 <;> exact (Function.iterate_succ_apply' _ _ _).symm

/-- The `i`-th sink product measure `m_{T² × S¹} × δ_{msSink l i}` on
`(UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle`. -/
@[expose] def exampleSinkMeasure (l : ℕ) (i : Fin l) :
    Measure ((UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle) :=
  (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle)).prod (Measure.dirac (msSink l i))

/-- Definitional unfolding of `exampleSinkMeasure`. -/
lemma exampleSinkMeasure_def (l : ℕ) (i : Fin l) :
    exampleSinkMeasure l i =
      (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle)).prod
        (Measure.dirac (msSink l i)) :=
  rfl

/-- Each sink product measure `exampleSinkMeasure l i` is a probability measure. -/
theorem isProbabilityMeasure_exampleSinkMeasure (l : ℕ) (i : Fin l) :
    IsProbabilityMeasure (exampleSinkMeasure l i) := by
  have _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [exampleSinkMeasure_def]
  infer_instance

/-- Distinct sink indices produce distinct measures `exampleSinkMeasure l i`. -/
theorem injective_exampleSinkMeasure (l : ℕ) : Function.Injective (exampleSinkMeasure l) := by
  intro i j hij
  have _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hval := congrArg (fun m : Measure _ ↦ m (Set.univ ×ˢ {msSink l i})) hij
  rw [exampleSinkMeasure_def, exampleSinkMeasure_def, Measure.prod_prod, Measure.prod_prod,
    measure_univ, one_mul, one_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _)] at hval
  by_contra hne
  have hnot : msSink l j ∉ ({msSink l i} : Set UnitAddCircle) := by
    simp only [Set.mem_singleton_iff]
    exact fun heq ↦ hne (injective_msSink l heq).symm
  rw [Measure.dirac_apply' _ (MeasurableSet.singleton _),
    Set.indicator_of_notMem hnot] at hval
  exact one_ne_zero hval

/-- Each `exampleSinkMeasure l i` is preserved by `exampleDiffeo l hl α`. -/
theorem measurePreserving_exampleDiffeo_sinkMeasure (l : ℕ) (hl : 0 < l) (α : ℝ) (i : Fin l) :
    MeasurePreserving (exampleDiffeo l hl α)
      (exampleSinkMeasure l i) (exampleSinkMeasure l i) := by
  have hmp1 : MeasurePreserving (catRotation α)
      (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle))
      (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle)) := by
    rw [Measure.volume_eq_prod]
    exact (UnitAddTorus.measurePreserving_matrixAutomorphism UnitAddTorus.catMapGL).prod
      (measurePreserving_add_right volume (α : UnitAddCircle))
  have hmp2 : MeasurePreserving (msCircle l hl)
      (Measure.dirac (msSink l i)) (Measure.dirac (msSink l i)) := by
    refine ⟨(msCircle l hl).continuous.measurable, ?_⟩
    rw [Measure.map_dirac' (msCircle l hl).continuous.measurable, msCircle_msSink]
  rw [exampleSinkMeasure_def]
  exact hmp1.prod hmp2

/-- The Riemannian volume on `(UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle` equals the
product of the `catRotation` volume and the circle volume. -/
theorem riemannianVolume_exampleSpace_eq_prod :
    let I₁ := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)
    TauCeti.riemannianVolume (I₁.prod 𝓘(ℝ))
        ((UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle) =
      (TauCeti.riemannianVolume I₁ (UnitAddTorus (Fin 2) × UnitAddCircle)).prod
        (TauCeti.riemannianVolume 𝓘(ℝ) UnitAddCircle) :=
  TauCeti.Manifold.riemannianVolume_prod

/-! ### 2. Partial hyperbolicity and non-hyperbolicity of `exampleDiffeo` -/

/-- The product diffeomorphism `exampleDiffeo l hl α` is partially hyperbolic on
`(UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle`. -/
theorem isPartiallyHyperbolicWith_exampleDiffeo (l : ℕ) (hl : 0 < l) (α : ℝ) :
    let I₁ := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)
    Dynamics.IsPartiallyHyperbolicWith (I₁.prod 𝓘(ℝ)) (exampleDiffeo l hl α)
      1 (((3 - Real.sqrt 5) / 2) * (3 / 2)) := by
  intro I₁
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hprod : ((3 - Real.sqrt 5) / 2) * (3 / 2 : ℝ) < 1 := by
    have hgt : 5 < 3 * Real.sqrt 5 := by nlinarith
    linarith
  have hph :=
    (isPartiallyHyperbolicWith_catRotation α).prodCongr
      (contMDiff_msCircle l hl) (contMDiff_msCircle_symm l hl)
      (C₂ := 1) (mu := 3 / 2) le_rfl (by norm_num) hprod
      fun y n v₂ ↦ by
        simpa only [one_mul] using norm_mfderiv_msCircle_iterate l hl y n v₂
  simpa [exampleDiffeo_def, max_self, one_mul, mul_one] using hph

/-- `exampleDiffeo l hl α` is partially hyperbolic. -/
theorem isPartiallyHyperbolic_exampleDiffeo (l : ℕ) (hl : 0 < l) (α : ℝ) :
    let I₁ := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)
    Dynamics.IsPartiallyHyperbolic (I₁.prod 𝓘(ℝ)) (exampleDiffeo l hl α) :=
  (isPartiallyHyperbolicWith_exampleDiffeo l hl α).isPartiallyHyperbolic

private lemma norm_prod_tangent_sq
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    (p : M₁ × M₂) (w : TangentSpace (I₁.prod I₂) p) :
    ‖w‖ ^ 2 = ‖(TauCeti.Manifold.tangentSpaceProdEquiv p w).1‖ ^ 2 +
      ‖(TauCeti.Manifold.tangentSpaceProdEquiv p w).2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, TauCeti.Manifold.inner_tangentSpace_prod,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private lemma norm_tangentSpace_unitAddCircle_symm_one (θ : UnitAddCircle) :
    ‖(tangentSpaceCastModel 𝓘(ℝ) θ).symm (1 : ℝ)‖ = 1 := by
  have hsq : ‖(tangentSpaceCastModel 𝓘(ℝ) θ).symm (1 : ℝ)‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change (TauCeti.Manifold.flatAddCircleMetric 1).inner θ
      ((tangentSpaceCastModel 𝓘(ℝ) θ).symm 1)
      ((tangentSpaceCastModel 𝓘(ℝ) θ).symm 1) = 1 ^ 2
    rw [TauCeti.Manifold.flatAddCircleMetric_inner, ContinuousLinearEquiv.apply_symm_apply]
    ring
  nlinarith [norm_nonneg ((tangentSpaceCastModel 𝓘(ℝ) θ).symm (1 : ℝ))]

private lemma norm_mfderiv_addRight_unitAddCircle_one (a : UnitAddCircle) (n : ℕ)
    (θ : UnitAddCircle) :
    ‖mfderiv 𝓘(ℝ) 𝓘(ℝ) ((Homeomorph.addRight a)^[n]) θ
      ((tangentSpaceCastModel 𝓘(ℝ) θ).symm (1 : ℝ))‖ = 1 := by
  have hiter : ((Homeomorph.addRight a : UnitAddCircle → UnitAddCircle)^[n]) =
      (· + n • a) := by
    funext z
    induction n generalizing z with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change (z + k • a) + a = z + (k + 1) • a
      rw [succ_nsmul, add_assoc]
  rw [hiter]
  have hmf : mfderiv 𝓘(ℝ) 𝓘(ℝ) (· + n • a) θ ((tangentSpaceCastModel 𝓘(ℝ) θ).symm (1 : ℝ)) =
      (tangentSpaceCastModel 𝓘(ℝ) (θ + n • a)).symm (1 : ℝ) := by
    have h1 := AddCircle.mfderiv_add_right (1 : ℝ) (n • a) θ
    have h2 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (· + n • a) θ
        ((tangentSpaceCastModel 𝓘(ℝ) θ).symm (1 : ℝ)) =
        (tangentSpaceCastModel 𝓘(ℝ) (θ + n • a)).symm
          (tangentSpaceCastModel 𝓘(ℝ) θ ((tangentSpaceCastModel 𝓘(ℝ) θ).symm (1 : ℝ))) :=
      h1 ▸ rfl
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h2
  rw [hmf]
  exact norm_tangentSpace_unitAddCircle_symm_one _

private lemma norm_tangentSpace_congr'
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {x y : M} (hxy : x = y) (u : TangentSpace I x) (v : TangentSpace I y)
    (huv : (u : E) = (v : E)) : ‖u‖ = ‖v‖ := by
  subst hxy
  have : u = v := huv
  subst this
  rfl

/-- Every point of `(UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle` admits a nonzero
tangent vector in the rotation circle direction along which `exampleDiffeo l hl α` has Lyapunov
exponent `0`. -/
theorem exists_zero_lyapunov_exampleDiffeo (l : ℕ) (hl : 0 < l) (α : ℝ)
    (p : (UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle) :
    let I₁ := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)
    ∃ v : TangentSpace (I₁.prod 𝓘(ℝ)) p, v ≠ 0 ∧
      Dynamics.HasLyapunovExponentAt (I₁.prod 𝓘(ℝ)) (exampleDiffeo l hl α) p v 0 := by
  intro I₁
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  let u₂ : TangentSpace 𝓘(ℝ) p.1.2 := (tangentSpaceCastModel 𝓘(ℝ) p.1.2).symm (1 : ℝ)
  let v₁ : TangentSpace I₁ p.1 :=
    (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₂) (J := 𝓘(ℝ)) p.1).symm (0, u₂)
  let v : TangentSpace (I₁.prod 𝓘(ℝ)) p :=
    (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := 𝓘(ℝ)) p).symm (v₁, 0)
  have hu₂_norm : ‖u₂‖ = 1 := norm_tangentSpace_unitAddCircle_symm_one p.1.2
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_prod_tangent_sq,
      ContinuousLinearEquiv.apply_symm_apply]
    simp [hu₂_norm]
  have hv_norm : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_prod_tangent_sq,
      ContinuousLinearEquiv.apply_symm_apply]
    simp [hv₁_norm]
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv_norm
    exact zero_ne_one hv_norm
  refine ⟨v, hv_ne, Dynamics.hasLyapunovExponentAt_zero_of_norm_eq fun n ↦ ?_⟩
  have hgn : ((exampleDiffeo l hl α)^[n] : _ → _) =
      Prod.map ((catRotation α)^[n]) ((msCircle l hl)^[n]) := by
    ext q <;> simp
  have hfn : ((catRotation α)^[n] : _ → _) =
      Prod.map ((UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL)^[n])
        ((Homeomorph.addRight (α : UnitAddCircle))^[n]) := by
    clear hgn
    induction n with
    | zero => rfl
    | succ m ih =>
      funext q
      rw [Function.iterate_succ_apply', ih, Prod.map_apply, catRotation_apply]
      dsimp only
      rw [Dynamics.arnoldCatMap_apply]
      congr 1 <;> exact (Function.iterate_succ_apply' _ m _).symm
  have hmd1 : MDifferentiableAt I₁ I₁ ((catRotation α)^[n]) p.1 :=
    (((contMDiff_catRotation α).iterate n) p.1).mdifferentiableAt one_ne_zero
  have hmd2 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) ((msCircle l hl)^[n]) p.2 :=
    (((contMDiff_msCircle l hl).iterate n) p.2).mdifferentiableAt one_ne_zero
  have hcat_md : MDifferentiableAt I₂ I₂
      ((UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL)^[n]) p.1.1 := by
    have h_eq :
        (fun x : UnitAddTorus (Fin 2) ↦
          (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL) x) =
          fun x ↦ UnitAddTorus.catMapGL • x := by
      ext x i
      rw [UnitAddTorus.matrixAutomorphism_apply, UnitAddTorus.matrixEndomorphism_apply,
        AddCircle.generalLinearGroup_smul_apply, UnitAddTorus.catMapGL_val]
    have hc : ContMDiff I₂ I₂ 1 (fun x : UnitAddTorus (Fin 2) ↦
        (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL) x) := by
      rw [h_eq]
      exact (AddCircle.instContMDiffConstSMulGeneralLinearGroup
        (p := 1) (n := 1)).contMDiff_const_smul UnitAddTorus.catMapGL
    exact ((hc.iterate n) p.1.1).mdifferentiableAt one_ne_zero
  have hrot_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ)
      ((Homeomorph.addRight (α : UnitAddCircle))^[n]) p.1.2 :=
    (((contMDiff_id.add contMDiff_const : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1
      (Homeomorph.addRight (α : UnitAddCircle))).iterate n) p.1.2).mdifferentiableAt one_ne_zero
  have hmf_g := TauCeti.Manifold.mfderiv_prodMap_apply (I := I₁) (J := 𝓘(ℝ)) (I' := I₁)
    (J' := 𝓘(ℝ)) hmd1 hmd2 (v₁, (0 : TangentSpace 𝓘(ℝ) p.2))
  have hmf_f := TauCeti.Manifold.mfderiv_prodMap_apply (I := I₂) (J := 𝓘(ℝ)) (I' := I₂)
    (J' := 𝓘(ℝ)) hcat_md hrot_md ((0 : TangentSpace I₂ p.1.1), u₂)
  rw [← hgn] at hmf_g
  rw [← hfn] at hmf_f
  have hnorm_f : ‖mfderiv I₁ I₁ ((catRotation α)^[n]) p.1 v₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      norm_tangentSpace_congr' (congrFun hfn p.1) _ _ hmf_f,
      norm_prod_tangent_sq, ContinuousLinearEquiv.apply_symm_apply]
    dsimp only
    rw [map_zero, norm_zero, zero_pow two_ne_zero, zero_add,
      norm_mfderiv_addRight_unitAddCircle_one (α : UnitAddCircle) n p.1.2, one_pow]
  rw [hv_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    norm_tangentSpace_congr' (congrFun hgn p) _ _ hmf_g,
    norm_prod_tangent_sq, ContinuousLinearEquiv.apply_symm_apply]
  dsimp only
  rw [map_zero, norm_zero, zero_pow two_ne_zero, add_zero, hnorm_f, one_pow]

/-- No invariant probability measure of `exampleDiffeo l hl α` is hyperbolic; in particular,
each physical measure `exampleSinkMeasure l i` is non-hyperbolic. -/
theorem not_isHyperbolicMeasure_exampleDiffeo (l : ℕ) (hl : 0 < l) (α : ℝ)
    (ν : Measure ((UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle))
    [IsProbabilityMeasure ν] :
    let I₁ := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)
    ¬ Dynamics.IsHyperbolicMeasure (I₁.prod 𝓘(ℝ)) (exampleDiffeo l hl α) ν :=
  Dynamics.not_isHyperbolicMeasure_of_forall_exists_zero_lyapunov
    (exists_zero_lyapunov_exampleDiffeo l hl α)

/-! ### 3. Exact basin characterization, full-volume union, and physical-measure exhaustion -/

/-- A point `(w, msSink l i)` lies in `ergodicBasin (exampleDiffeo l hl α) (exampleSinkMeasure l i)`
whenever `w` lies in the ergodic basin of `catRotation α`. -/
private lemma mem_ergodicBasin_exampleDiffeo_sink (l : ℕ) (hl : 0 < l) (α : ℝ) (i : Fin l)
    {w : UnitAddTorus (Fin 2) × UnitAddCircle}
    (hw : w ∈ ergodicBasin (catRotation α)
      (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle))) :
    (w, msSink l i) ∈ ergodicBasin (exampleDiffeo l hl α) (exampleSinkMeasure l i) := by
  rw [mem_ergodicBasin_iff] at hw ⊢
  intro ψ
  let φ : C(UnitAddTorus (Fin 2) × UnitAddCircle, ℝ) :=
    ⟨fun w' ↦ ψ (w', msSink l i), ψ.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hms_iter : ∀ k : ℕ, (msCircle l hl)^[k] (msSink l i) = msSink l i := fun k ↦ by
    induction k with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, msCircle_msSink]
  have havg : ∀ N : ℕ,
      birkhoffAverage ℝ (exampleDiffeo l hl α) ψ N (w, msSink l i) =
        birkhoffAverage ℝ (catRotation α) φ N w := fun N ↦ by
    simp only [birkhoffAverage, birkhoffSum, exampleDiffeo_iterate, hms_iter]
    rfl
  have hint : ∫ p, ψ p ∂(exampleSinkMeasure l i) = ∫ w', φ w' := by
    have _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle)) := by
      rw [Measure.volume_eq_prod]
      infer_instance
    rw [exampleSinkMeasure_def, integral_prod_symm _
      (ψ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
    simp [φ, integral_dirac]
  simp_rw [havg, hint]
  exact hw φ

/-- **Exact basin equality (`B(μ_i) = B(f, m) × msSinkArc l i`).** -/
theorem ergodicBasin_exampleDiffeo_sinkMeasure (l : ℕ) (hl : 0 < l) (α : ℝ) (i : Fin l) :
    let I₁ := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)
    let vol₁ := TauCeti.riemannianVolume I₁ (UnitAddTorus (Fin 2) × UnitAddCircle)
    ergodicBasin (exampleDiffeo l hl α) (exampleSinkMeasure l i) =
      ergodicBasin (catRotation α) vol₁ ×ˢ msSinkArc l i := by
  intro I₁ vol₁
  have hvol_eq : vol₁ = (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle)) :=
    riemannianVolume_catRotation_eq_volume
  ext ⟨w, z⟩
  simp only [Set.mem_prod]
  constructor
  · intro hwz
    have hw : w ∈ ergodicBasin (catRotation α) vol₁ := by
      rw [mem_ergodicBasin_iff] at hwz ⊢
      intro φ
      let ψ : C((UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle, ℝ) :=
        ⟨fun p ↦ φ p.1, φ.continuous.comp continuous_fst⟩
      have havg : ∀ N : ℕ,
          birkhoffAverage ℝ (catRotation α) φ N w =
            birkhoffAverage ℝ (exampleDiffeo l hl α) ψ N (w, z) := fun N ↦ by
        simp [birkhoffAverage, birkhoffSum, ψ]
      have hint : ∫ w', φ w' ∂vol₁ = ∫ p, ψ p ∂(exampleSinkMeasure l i) := by
        have _ :
            IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle)) := by
          rw [Measure.volume_eq_prod]
          infer_instance
        rw [exampleSinkMeasure_def, integral_prod _
          (ψ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)), hvol_eq]
        simp [ψ]
      simp_rw [havg, hint]
      exact hwz ψ
    refine ⟨hw, ?_⟩
    have hnot_src : z ∉ Set.range (msSource l) := by
      rintro ⟨j, rfl⟩
      let χ : C((UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle, ℝ) :=
        ⟨fun p ↦ dist p.2 (msSink l i), continuous_snd.dist continuous_const⟩
      have hsrc_iter : ∀ k : ℕ, (msCircle l hl)^[k] (msSource l j) = msSource l j := fun k ↦ by
        induction k with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, msCircle_msSource]
      have hconst_lim :
          Tendsto (fun N : ℕ ↦
            birkhoffAverage ℝ (exampleDiffeo l hl α) χ N (w, msSource l j))
            atTop (𝓝 (dist (msSource l j) (msSink l i))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hterm : ∀ x, χ ((exampleDiffeo l hl α)^[x] (w, msSource l j)) =
            dist (msSource l j) (msSink l i) := fun x ↦ by
          rw [exampleDiffeo_iterate, hsrc_iter]
          rfl
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, hterm, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
      have hint_zero : ∫ p, χ p ∂(exampleSinkMeasure l i) = 0 := by
        have _ :
            IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle)) := by
          rw [Measure.volume_eq_prod]
          infer_instance
        rw [exampleSinkMeasure_def, integral_prod_symm _
          (χ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
        simp [χ, integral_dirac, dist_self]
      have h_eq := tendsto_nhds_unique hconst_lim ((mem_ergodicBasin_iff.mp hwz) χ)
      rw [hint_zero, dist_eq_zero] at h_eq
      exact msSource_ne_msSink l j i h_eq
    have hz_union : z ∈ ⋃ j : Fin l, msSinkArc l j := by
      rw [iUnion_msSinkArc_eq_compl_range_msSource l hl]
      exact hnot_src
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz_union
    have hj_eq : j = i := by
      by_contra hne
      have hms_tend := tendsto_msCircle_iterate_of_mem_msSinkArc l hl j hj
      have hms_fix : ∀ k : ℕ, (msCircle l hl)^[k] (msSink l j) = msSink l j := fun k ↦ by
        induction k with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, msCircle_msSink]
      have hdist_tend :
          Tendsto (fun n : ℕ ↦
            dist ((exampleDiffeo l hl α)^[n] (w, z))
              ((exampleDiffeo l hl α)^[n] (w, msSink l j)))
            atTop (𝓝 0) := by
        have hdist_eq : ∀ n : ℕ,
            dist ((exampleDiffeo l hl α)^[n] (w, z))
              ((exampleDiffeo l hl α)^[n] (w, msSink l j)) =
              dist ((msCircle l hl)^[n] z) (msSink l j) := fun n ↦ by
          rw [exampleDiffeo_iterate, exampleDiffeo_iterate, Prod.dist_eq, dist_self,
            max_eq_right dist_nonneg, hms_fix n]
        simp_rw [hdist_eq]
        exact tendsto_iff_dist_tendsto_zero.mp hms_tend
      have h_sink_mem :
          (w, msSink l j) ∈ ergodicBasin (exampleDiffeo l hl α) (exampleSinkMeasure l i) :=
        (mem_ergodicBasin_of_tendsto_dist hdist_tend).mp hwz
      let χ : C((UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle, ℝ) :=
        ⟨fun p ↦ dist p.2 (msSink l i), continuous_snd.dist continuous_const⟩
      have hconst_lim :
          Tendsto (fun N : ℕ ↦
            birkhoffAverage ℝ (exampleDiffeo l hl α) χ N (w, msSink l j))
            atTop (𝓝 (dist (msSink l j) (msSink l i))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hterm : ∀ x, χ ((exampleDiffeo l hl α)^[x] (w, msSink l j)) =
            dist (msSink l j) (msSink l i) := fun x ↦ by
          rw [exampleDiffeo_iterate, hms_fix]
          rfl
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, hterm, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
      have hint_zero : ∫ p, χ p ∂(exampleSinkMeasure l i) = 0 := by
        have _ :
            IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle)) := by
          rw [Measure.volume_eq_prod]
          infer_instance
        rw [exampleSinkMeasure_def, integral_prod_symm _
          (χ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
        simp [χ, integral_dirac, dist_self]
      have h_eq := tendsto_nhds_unique hconst_lim ((mem_ergodicBasin_iff.mp h_sink_mem) χ)
      rw [hint_zero, dist_eq_zero] at h_eq
      exact hne (injective_msSink l h_eq)
    exact hj_eq ▸ hj
  · rintro ⟨hw, hz⟩
    rw [hvol_eq] at hw
    have h_sink_mem := mem_ergodicBasin_exampleDiffeo_sink l hl α i hw
    have hms_tend := tendsto_msCircle_iterate_of_mem_msSinkArc l hl i hz
    have hms_fix : ∀ k : ℕ, (msCircle l hl)^[k] (msSink l i) = msSink l i := fun k ↦ by
      induction k with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, msCircle_msSink]
    have hdist_tend :
        Tendsto (fun n : ℕ ↦
          dist ((exampleDiffeo l hl α)^[n] (w, z))
            ((exampleDiffeo l hl α)^[n] (w, msSink l i)))
          atTop (𝓝 0) := by
      have hdist_eq : ∀ n : ℕ,
          dist ((exampleDiffeo l hl α)^[n] (w, z))
            ((exampleDiffeo l hl α)^[n] (w, msSink l i)) =
            dist ((msCircle l hl)^[n] z) (msSink l i) := fun n ↦ by
        rw [exampleDiffeo_iterate, exampleDiffeo_iterate, Prod.dist_eq, dist_self,
          max_eq_right dist_nonneg, hms_fix n]
      simp_rw [hdist_eq]
      exact tendsto_iff_dist_tendsto_zero.mp hms_tend
    exact (mem_ergodicBasin_of_tendsto_dist hdist_tend).mpr h_sink_mem

/-- Each `exampleSinkMeasure l i` is a physical measure of `exampleDiffeo l hl α` whose basin
has Riemannian volume `1 / l`. -/
theorem isPhysicalMeasure_exampleSinkMeasure (l : ℕ) (hl : 0 < l) {α : ℝ} (hα : Irrational α)
    (i : Fin l) :
    let I₁ := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)
    let vol := TauCeti.riemannianVolume (I₁.prod 𝓘(ℝ))
      ((UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle)
    IsPhysicalMeasure (I₁.prod 𝓘(ℝ)) (exampleDiffeo l hl α) (exampleSinkMeasure l i) ∧
      vol (ergodicBasin (exampleDiffeo l hl α) (exampleSinkMeasure l i)) =
        ENNReal.ofReal (1 / (l : ℝ)) := by
  intro I₁ vol
  let vol₁ := TauCeti.riemannianVolume I₁ (UnitAddTorus (Fin 2) × UnitAddCircle)
  obtain ⟨_, _, hcompl₁⟩ := unique_isPhysicalMeasure_catRotation hα
  have hvol₁_univ : vol₁ Set.univ = 1 := by
    rw [show vol₁ = volume from riemannianVolume_catRotation_eq_volume, Measure.volume_eq_prod]
    exact measure_univ
  have hvol₁_basin : vol₁ (ergodicBasin (catRotation α) vol₁) = 1 := by
    have hmeas : MeasurableSet (ergodicBasin (catRotation α) vol₁) := by
      have _ : IsProbabilityMeasure vol₁ := ⟨hvol₁_univ⟩
      exact measurableSet_ergodicBasin (catRotation α).continuous vol₁
    have hadd := measure_add_measure_compl hmeas (μ := vol₁)
    rw [hcompl₁, add_zero, hvol₁_univ] at hadd
    exact hadd
  have hbasin_vol :
      vol (ergodicBasin (exampleDiffeo l hl α) (exampleSinkMeasure l i)) =
        ENNReal.ofReal (1 / (l : ℝ)) := by
    dsimp only [vol]
    rw [ergodicBasin_exampleDiffeo_sinkMeasure, riemannianVolume_exampleSpace_eq_prod,
      Measure.prod_prod, hvol₁_basin, one_mul, volume_msSinkArc l i]
  have hpos : 0 < vol (ergodicBasin (exampleDiffeo l hl α) (exampleSinkMeasure l i)) := by
    rw [hbasin_vol, ENNReal.ofReal_pos]
    have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
    positivity
  refine ⟨⟨isProbabilityMeasure_exampleSinkMeasure l i,
    measurePreserving_exampleDiffeo_sinkMeasure l hl α i, hpos⟩, hbasin_vol⟩

/-- The union of the `l` ergodic basins of `exampleSinkMeasure l` has full Riemannian volume. -/
theorem volume_compl_iUnion_ergodicBasin_exampleDiffeo (l : ℕ) (hl : 0 < l) {α : ℝ}
    (hα : Irrational α) :
    let I₁ := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)
    let vol := TauCeti.riemannianVolume (I₁.prod 𝓘(ℝ))
      ((UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle)
    vol (⋃ i : Fin l, ergodicBasin (exampleDiffeo l hl α) (exampleSinkMeasure l i))ᶜ = 0 := by
  intro I₁ vol
  let vol₁ := TauCeti.riemannianVolume I₁ (UnitAddTorus (Fin 2) × UnitAddCircle)
  obtain ⟨_, _, hcompl₁⟩ := unique_isPhysicalMeasure_catRotation hα
  have h_eq :
      (⋃ i : Fin l, ergodicBasin (exampleDiffeo l hl α) (exampleSinkMeasure l i)) =
        ergodicBasin (catRotation α) vol₁ ×ˢ ⋃ i : Fin l, msSinkArc l i := by
    simp_rw [ergodicBasin_exampleDiffeo_sinkMeasure]
    dsimp only [vol₁, I₁]
    ext ⟨w, z⟩
    simp [Set.mem_iUnion, Set.mem_prod]
  rw [h_eq, Set.compl_prod_eq_union]
  dsimp only [vol]
  refine measure_union_null ?_ ?_
  · rw [riemannianVolume_exampleSpace_eq_prod, Measure.prod_prod, hcompl₁, zero_mul]
  · rw [riemannianVolume_exampleSpace_eq_prod, Measure.prod_prod,
      volume_compl_iUnion_msSinkArc l hl, mul_zero]

/-- **Physical-measure exhaustion:** the set of physical measures of `exampleDiffeo l hl α` equals
`Set.range (exampleSinkMeasure l)` and has cardinality `l`. -/
theorem physicalMeasures_exampleDiffeo_eq_range (l : ℕ) (hl : 0 < l) {α : ℝ} (hα : Irrational α) :
    let I₁ := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)
    physicalMeasures (I₁.prod 𝓘(ℝ)) (exampleDiffeo l hl α) =
      Set.range (exampleSinkMeasure l) := by
  intro I₁
  exact physicalMeasures_eq_range_of_full_riemannianVolume (I₁.prod 𝓘(ℝ))
    (exampleDiffeo l hl α) (exampleSinkMeasure l)
    (fun i ↦ (isPhysicalMeasure_exampleSinkMeasure l hl hα i).1)
    (volume_compl_iUnion_ergodicBasin_exampleDiffeo l hl hα)

/-- The number of physical measures of `exampleDiffeo l hl α` is exactly `l`. -/
theorem ncard_physicalMeasures_exampleDiffeo (l : ℕ) (hl : 0 < l) {α : ℝ} (hα : Irrational α) :
    let I₁ := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)
    (physicalMeasures (I₁.prod 𝓘(ℝ)) (exampleDiffeo l hl α)).Finite ∧
      (physicalMeasures (I₁.prod 𝓘(ℝ)) (exampleDiffeo l hl α)).ncard = l := by
  intro I₁
  rw [physicalMeasures_exampleDiffeo_eq_range l hl hα]
  exact ⟨Set.finite_range _, by
    rw [Set.ncard_range_of_injective (injective_exampleSinkMeasure l), Nat.card_fin]⟩

/-- Full characterization of `exampleDiffeo l hl α` bundling partial hyperbolicity, exact finite
exhaustion of `l` physical measures, full-volume basin union, and non-hyperbolicity of every
physical (and every invariant) measure. -/
theorem main_exampleDiffeo_physicalMeasures (l : ℕ) (hl : 0 < l) {α : ℝ} (hα : Irrational α) :
    let I₁ := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)
    let I := I₁.prod 𝓘(ℝ)
    let vol := TauCeti.riemannianVolume I
      ((UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle)
    let g := exampleDiffeo l hl α
    Dynamics.IsPartiallyHyperbolic I g ∧
      physicalMeasures I g = Set.range (exampleSinkMeasure l) ∧
      (physicalMeasures I g).Finite ∧
      (physicalMeasures I g).ncard = l ∧
      vol (⋃ μ ∈ physicalMeasures I g, ergodicBasin g μ)ᶜ = 0 ∧
      (∀ μ ∈ physicalMeasures I g, ¬ Dynamics.IsHyperbolicMeasure I g μ) ∧
      (∀ ν : Measure ((UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle),
        IsProbabilityMeasure ν → ¬ Dynamics.IsHyperbolicMeasure I g ν) := by
  intro I₁ I vol g
  obtain ⟨hfin, hcard⟩ := ncard_physicalMeasures_exampleDiffeo l hl hα
  have hrange := physicalMeasures_exampleDiffeo_eq_range l hl hα
  have hunion : vol (⋃ μ ∈ physicalMeasures I g, ergodicBasin g μ)ᶜ = 0 := by
    rw [hrange]
    have h_eq : (⋃ μ ∈ Set.range (exampleSinkMeasure l), ergodicBasin g μ) =
        ⋃ i : Fin l, ergodicBasin g (exampleSinkMeasure l i) := by
      ext p
      simp
    rw [h_eq]
    exact volume_compl_iUnion_ergodicBasin_exampleDiffeo l hl hα
  have hnot_hyp : ∀ ν : Measure _, IsProbabilityMeasure ν → ¬ Dynamics.IsHyperbolicMeasure I g ν :=
    fun ν _ ↦ not_isHyperbolicMeasure_exampleDiffeo l hl α ν
  refine ⟨isPartiallyHyperbolic_exampleDiffeo l hl α, hrange, hfin, hcard, hunion,
    fun μ hμ ↦ ?_, hnot_hyp⟩
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact hnot_hyp μ inferInstance

/-- **Main Theorem (`ℕ` formulation):** for any positive natural number `l : ℕ`, there exists a
partially hyperbolic diffeomorphism `g` on `(UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle`
admitting exactly `l` physical measures whose basins cover full Riemannian volume, such that every
physical measure is non-hyperbolic. -/
theorem exists_partiallyHyperbolic_exact_physicalMeasures (l : ℕ) (hl : 0 < l) :
    let I := ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)
    let vol := TauCeti.riemannianVolume I
      ((UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle)
    ∃ g : (UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle ≃ₜ
        (UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle,
      Dynamics.IsPartiallyHyperbolic I g ∧
        (physicalMeasures I g).Finite ∧
        (physicalMeasures I g).ncard = l ∧
        vol (⋃ μ ∈ physicalMeasures I g, ergodicBasin g μ)ᶜ = 0 ∧
        ∀ μ ∈ physicalMeasures I g, ¬ Dynamics.IsHyperbolicMeasure I g μ := by
  obtain ⟨hph, _, hfin, hcard, hunion, hnot, _⟩ :=
    main_exampleDiffeo_physicalMeasures l hl irrational_sqrt_two
  exact ⟨exampleDiffeo l hl (Real.sqrt 2), hph, hfin, hcard, hunion, hnot⟩

/-- **Main Theorem (`ℤ⁺` formulation):** for any positive integer `l : ℤ` (`0 < l`), there exists
a partially hyperbolic diffeomorphism `g` on
`(UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle` admitting exactly `l.toNat` physical
measures whose basins cover full Riemannian volume, such that every physical measure is
non-hyperbolic. -/
theorem exists_partiallyHyperbolic_exact_physicalMeasures_int (l : ℤ) (hl : 0 < l) :
    let I := ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)
    let vol := TauCeti.riemannianVolume I
      ((UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle)
    ∃ g : (UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle ≃ₜ
        (UnitAddTorus (Fin 2) × UnitAddCircle) × UnitAddCircle,
      Dynamics.IsPartiallyHyperbolic I g ∧
        (physicalMeasures I g).Finite ∧
        (physicalMeasures I g).ncard = l.toNat ∧
        vol (⋃ μ ∈ physicalMeasures I g, ergodicBasin g μ)ᶜ = 0 ∧
        ∀ μ ∈ physicalMeasures I g, ¬ Dynamics.IsHyperbolicMeasure I g μ :=
  exists_partiallyHyperbolic_exact_physicalMeasures l.toNat (by omega)

/-! ### 4. Multiple-center generalization -/

/-- The multiple-center product diffeomorphism `catMultiRotation α × msCircle l hl` on
`(UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)) × UnitAddCircle`. -/
@[expose] def exampleMultiDiffeo {k : ℕ} (l : ℕ) (hl : 0 < l) (α : Fin k → ℝ) :
    (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)) × UnitAddCircle ≃ₜ
      (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)) × UnitAddCircle :=
  (catMultiRotation α).prodCongr (msCircle l hl)

/-- Definitional unfolding of `exampleMultiDiffeo`. -/
lemma exampleMultiDiffeo_def {k : ℕ} (l : ℕ) (hl : 0 < l) (α : Fin k → ℝ) :
    exampleMultiDiffeo l hl α = (catMultiRotation α).prodCongr (msCircle l hl) :=
  rfl

/-- Pointwise evaluation of `exampleMultiDiffeo l hl α`. -/
@[simp, grind =]
theorem exampleMultiDiffeo_apply {k : ℕ} (l : ℕ) (hl : 0 < l) (α : Fin k → ℝ)
    (p : (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)) × UnitAddCircle) :
    exampleMultiDiffeo l hl α p = (catMultiRotation α p.1, msCircle l hl p.2) :=
  rfl

/-- Forward iterates of `exampleMultiDiffeo l hl α`. -/
@[simp, grind =]
theorem exampleMultiDiffeo_iterate {k : ℕ} (l : ℕ) (hl : 0 < l) (α : Fin k → ℝ) (n : ℕ)
    (p : (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)) × UnitAddCircle) :
    (exampleMultiDiffeo l hl α)^[n] p =
      ((catMultiRotation α)^[n] p.1, (msCircle l hl)^[n] p.2) := by
  induction n generalizing p with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, exampleMultiDiffeo_apply]
    congr 1 <;> exact (Function.iterate_succ_apply' _ _ _).symm

/-- The `i`-th sink product measure for `exampleMultiDiffeo`. -/
@[expose] def exampleMultiSinkMeasure (k l : ℕ) (i : Fin l) :
    Measure ((UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)) × UnitAddCircle) :=
  (volume : Measure (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k))).prod
    (Measure.dirac (msSink l i))

private lemma injective_exampleMultiSinkMeasure (k l : ℕ) :
    Function.Injective (exampleMultiSinkMeasure k l) := by
  intro i j hij
  have _ :
      IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k))) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hval := congrArg (fun m : Measure _ ↦ m (Set.univ ×ˢ {msSink l i})) hij
  rw [exampleMultiSinkMeasure, exampleMultiSinkMeasure, Measure.prod_prod, Measure.prod_prod,
    measure_univ, one_mul, one_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _)] at hval
  by_contra hne
  have hnot : msSink l j ∉ ({msSink l i} : Set UnitAddCircle) := by
    simp only [Set.mem_singleton_iff]
    exact fun heq ↦ hne (injective_msSink l heq).symm
  rw [Measure.dirac_apply' _ (MeasurableSet.singleton _),
    Set.indicator_of_notMem hnot] at hval
  exact one_ne_zero hval

private lemma norm_mfderiv_addRight_unitAddTorus_unit {k : ℕ} (hk : 0 < k)
    (a : UnitAddTorus (Fin k)) (n : ℕ) (y : UnitAddTorus (Fin k)) :
    let Ik := ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ)
    let e₀ : TangentSpace Ik y := fun j ↦ if j = ⟨0, hk⟩ then 1 else 0
    ‖e₀‖ = 1 ∧
      ‖mfderiv Ik Ik ((Homeomorph.addRight a)^[n]) y e₀‖ = 1 := by
  intro Ik e₀
  have he₀ : ‖e₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, UnitAddTorus.norm_sq_flatTorus]
    simp [e₀]
  have hiter : ((Homeomorph.addRight a : UnitAddTorus (Fin k) → UnitAddTorus (Fin k))^[n]) =
      (· + n • a) := by
    funext z
    induction n generalizing z with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      change (z + m • a) + a = z + (m + 1) • a
      rw [succ_nsmul, add_assoc]
  have hpi : HasMFDerivAt Ik Ik (· + n • a) y
      (ContinuousLinearMap.pi fun j : Fin k ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j) := by
    refine TauCeti.hasMFDerivAt_pi (M := fun _ : Fin k ↦ AddCircle (1 : ℝ))
      (I := fun _ : Fin k ↦ 𝓘(ℝ)) (f := fun z ↦ z + n • a)
      (f' := fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j) fun j ↦ ?_
    have hproj := TauCeti.hasMFDerivAt_apply (M := fun _ : Fin k ↦ AddCircle (1 : ℝ))
      (I := fun _ : Fin k ↦ 𝓘(ℝ)) j y
    have hrot : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (· + (n • a) j) (y j) (ContinuousLinearMap.id ℝ ℝ) := by
      rw [← AddCircle.mfderiv_add_right (1 : ℝ) ((n • a) j) (y j)]
      exact ((contMDiff_id.add contMDiff_const).mdifferentiableAt one_ne_zero).hasMFDerivAt
    exact (hrot.comp y hproj).congr_mfderiv (ContinuousLinearMap.id_comp _)
  refine ⟨he₀, ?_⟩
  have hnorm_eq : ‖mfderiv Ik Ik ((Homeomorph.addRight a)^[n]) y e₀‖ = ‖e₀‖ := by
    rw [hiter, hpi.mfderiv, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      UnitAddTorus.norm_sq_flatTorus, UnitAddTorus.norm_sq_flatTorus]
    rfl
  exact hnorm_eq.trans he₀

private lemma not_isHyperbolicMeasure_exampleMultiDiffeo {k : ℕ} (hk : 0 < k)
    (l : ℕ) (hl : 0 < l) (α : Fin k → ℝ)
    (ν : Measure ((UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)) × UnitAddCircle))
    [IsProbabilityMeasure ν] :
    let Ik := ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ)
    let I₁ := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod Ik
    ¬ Dynamics.IsHyperbolicMeasure (I₁.prod 𝓘(ℝ)) (exampleMultiDiffeo l hl α) ν := by
  intro Ik I₁
  refine Dynamics.not_isHyperbolicMeasure_of_forall_exists_zero_lyapunov fun p ↦ ?_
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  let u₂ : TangentSpace Ik p.1.2 := fun j ↦ if j = ⟨0, hk⟩ then 1 else 0
  let v₁ : TangentSpace I₁ p.1 :=
    (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₂) (J := Ik) p.1).symm (0, u₂)
  let v : TangentSpace (I₁.prod 𝓘(ℝ)) p :=
    (TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := 𝓘(ℝ)) p).symm (v₁, 0)
  have hu₂_norm : ‖u₂‖ = 1 :=
    (norm_mfderiv_addRight_unitAddTorus_unit hk (UnitAddTorus.torusMk α) 0 p.1.2).1
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_prod_tangent_sq,
      ContinuousLinearEquiv.apply_symm_apply]
    simp [hu₂_norm]
  have hv_norm : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_prod_tangent_sq,
      ContinuousLinearEquiv.apply_symm_apply]
    simp [hv₁_norm]
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv_norm
    exact zero_ne_one hv_norm
  refine ⟨v, hv_ne, Dynamics.hasLyapunovExponentAt_zero_of_norm_eq fun n ↦ ?_⟩
  have hgn : ((exampleMultiDiffeo l hl α)^[n] : _ → _) =
      Prod.map ((catMultiRotation α)^[n]) ((msCircle l hl)^[n]) := by
    ext q <;> simp
  have hfn : ((catMultiRotation α)^[n] : _ → _) =
      Prod.map ((UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL)^[n])
        ((Homeomorph.addRight (UnitAddTorus.torusMk α))^[n]) := by
    clear hgn
    induction n with
    | zero => rfl
    | succ m ih =>
      funext q
      rw [Function.iterate_succ_apply', ih, Prod.map_apply, catMultiRotation_apply]
      dsimp only
      rw [Dynamics.arnoldCatMap_apply]
      congr 1
      · exact (Function.iterate_succ_apply' _ m _).symm
      · exact (Function.iterate_succ_apply'
          (Homeomorph.addRight (UnitAddTorus.torusMk α)) m q.2).symm
  have hmd1 : MDifferentiableAt I₁ I₁ ((catMultiRotation α)^[n]) p.1 :=
    (((contMDiff_catMultiRotation α).iterate n) p.1).mdifferentiableAt one_ne_zero
  have hmd2 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) ((msCircle l hl)^[n]) p.2 :=
    (((contMDiff_msCircle l hl).iterate n) p.2).mdifferentiableAt one_ne_zero
  have hcat_md : MDifferentiableAt I₂ I₂
      ((UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL)^[n]) p.1.1 := by
    have h_eq :
        (fun x : UnitAddTorus (Fin 2) ↦
          (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL) x) =
          fun x ↦ UnitAddTorus.catMapGL • x := by
      ext x i
      rw [UnitAddTorus.matrixAutomorphism_apply, UnitAddTorus.matrixEndomorphism_apply,
        AddCircle.generalLinearGroup_smul_apply, UnitAddTorus.catMapGL_val]
    have hc : ContMDiff I₂ I₂ 1 (fun x : UnitAddTorus (Fin 2) ↦
        (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL) x) := by
      rw [h_eq]
      exact (AddCircle.instContMDiffConstSMulGeneralLinearGroup
        (p := 1) (n := 1)).contMDiff_const_smul UnitAddTorus.catMapGL
    exact ((hc.iterate n) p.1.1).mdifferentiableAt one_ne_zero
  have hrot_md : MDifferentiableAt Ik Ik
      ((Homeomorph.addRight (UnitAddTorus.torusMk α))^[n]) p.1.2 :=
    ((contMDiff_pi_iff.2 fun i ↦ (contMDiff_apply.add contMDiff_const :
      ContMDiff Ik 𝓘(ℝ) 1 (fun y : UnitAddTorus (Fin k) ↦
        (y + UnitAddTorus.torusMk α) i))).iterate n p.1.2).mdifferentiableAt one_ne_zero
  have hmf_g := TauCeti.Manifold.mfderiv_prodMap_apply (I := I₁) (J := 𝓘(ℝ)) (I' := I₁)
    (J' := 𝓘(ℝ)) hmd1 hmd2 (v₁, (0 : TangentSpace 𝓘(ℝ) p.2))
  have hmf_f := TauCeti.Manifold.mfderiv_prodMap_apply (I := I₂) (J := Ik) (I' := I₂)
    (J' := Ik) hcat_md hrot_md ((0 : TangentSpace I₂ p.1.1), u₂)
  rw [← hgn] at hmf_g
  rw [← hfn] at hmf_f
  have hrot_norm :
      ‖mfderiv Ik Ik ((Homeomorph.addRight (UnitAddTorus.torusMk α))^[n]) p.1.2 u₂‖ = 1 :=
    (norm_mfderiv_addRight_unitAddTorus_unit hk (UnitAddTorus.torusMk α) n p.1.2).2
  have hnorm_f : ‖mfderiv I₁ I₁ ((catMultiRotation α)^[n]) p.1 v₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      norm_tangentSpace_congr' (congrFun hfn p.1) _ _ hmf_f,
      norm_prod_tangent_sq, ContinuousLinearEquiv.apply_symm_apply]
    dsimp only
    rw [map_zero, norm_zero, zero_pow two_ne_zero, zero_add, hrot_norm, one_pow]
  rw [hv_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    norm_tangentSpace_congr' (congrFun hgn p) _ _ hmf_g,
    norm_prod_tangent_sq, ContinuousLinearEquiv.apply_symm_apply]
  dsimp only
  rw [map_zero, norm_zero, zero_pow two_ne_zero, add_zero, hnorm_f, one_pow]

private lemma ergodicBasin_exampleMultiDiffeo_sinkMeasure {k : ℕ} (l : ℕ) (hl : 0 < l)
    (α : Fin k → ℝ) (i : Fin l) :
    let Ik := ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ)
    let I₁ := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod Ik
    let vol₁ := TauCeti.riemannianVolume I₁ (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k))
    ergodicBasin (exampleMultiDiffeo l hl α) (exampleMultiSinkMeasure k l i) =
      ergodicBasin (catMultiRotation α) vol₁ ×ˢ msSinkArc l i := by
  intro Ik I₁ vol₁
  have hvol_eq : vol₁ = (volume : Measure (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k))) :=
    riemannianVolume_catMultiRotation_eq_volume k
  ext ⟨w, z⟩
  simp only [Set.mem_prod]
  constructor
  · intro hwz
    have hw : w ∈ ergodicBasin (catMultiRotation α) vol₁ := by
      rw [mem_ergodicBasin_iff] at hwz ⊢
      intro φ
      let ψ : C((UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)) × UnitAddCircle, ℝ) :=
        ⟨fun p ↦ φ p.1, φ.continuous.comp continuous_fst⟩
      have havg : ∀ N : ℕ,
          birkhoffAverage ℝ (catMultiRotation α) φ N w =
            birkhoffAverage ℝ (exampleMultiDiffeo l hl α) ψ N (w, z) := fun N ↦ by
        simp [birkhoffAverage, birkhoffSum, ψ]
      have hint : ∫ w', φ w' ∂vol₁ = ∫ p, ψ p ∂(exampleMultiSinkMeasure k l i) := by
        have _ : IsProbabilityMeasure
            (volume : Measure (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k))) := by
          rw [Measure.volume_eq_prod]
          infer_instance
        rw [exampleMultiSinkMeasure, integral_prod _
          (ψ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)), hvol_eq]
        simp [ψ]
      simp_rw [havg, hint]
      exact hwz ψ
    refine ⟨hw, ?_⟩
    have hnot_src : z ∉ Set.range (msSource l) := by
      rintro ⟨j, rfl⟩
      let χ : C((UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)) × UnitAddCircle, ℝ) :=
        ⟨fun p ↦ dist p.2 (msSink l i), continuous_snd.dist continuous_const⟩
      have hsrc_iter : ∀ m : ℕ, (msCircle l hl)^[m] (msSource l j) = msSource l j := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, msCircle_msSource]
      have hconst_lim :
          Tendsto (fun N : ℕ ↦
            birkhoffAverage ℝ (exampleMultiDiffeo l hl α) χ N (w, msSource l j))
            atTop (𝓝 (dist (msSource l j) (msSink l i))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hterm : ∀ x, χ ((exampleMultiDiffeo l hl α)^[x] (w, msSource l j)) =
            dist (msSource l j) (msSink l i) := fun x ↦ by
          rw [exampleMultiDiffeo_iterate, hsrc_iter]
          rfl
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, hterm, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
      have hint_zero : ∫ p, χ p ∂(exampleMultiSinkMeasure k l i) = 0 := by
        have _ : IsProbabilityMeasure
            (volume : Measure (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k))) := by
          rw [Measure.volume_eq_prod]
          infer_instance
        rw [exampleMultiSinkMeasure, integral_prod_symm _
          (χ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
        simp [χ, integral_dirac, dist_self]
      have h_eq := tendsto_nhds_unique hconst_lim ((mem_ergodicBasin_iff.mp hwz) χ)
      rw [hint_zero, dist_eq_zero] at h_eq
      exact msSource_ne_msSink l j i h_eq
    have hz_union : z ∈ ⋃ j : Fin l, msSinkArc l j := by
      rw [iUnion_msSinkArc_eq_compl_range_msSource l hl]
      exact hnot_src
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz_union
    have hj_eq : j = i := by
      by_contra hne
      have hms_tend := tendsto_msCircle_iterate_of_mem_msSinkArc l hl j hj
      have hms_fix : ∀ m : ℕ, (msCircle l hl)^[m] (msSink l j) = msSink l j := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, msCircle_msSink]
      have hdist_tend :
          Tendsto (fun n : ℕ ↦
            dist ((exampleMultiDiffeo l hl α)^[n] (w, z))
              ((exampleMultiDiffeo l hl α)^[n] (w, msSink l j)))
            atTop (𝓝 0) := by
        have hdist_eq : ∀ n : ℕ,
            dist ((exampleMultiDiffeo l hl α)^[n] (w, z))
              ((exampleMultiDiffeo l hl α)^[n] (w, msSink l j)) =
              dist ((msCircle l hl)^[n] z) (msSink l j) := fun n ↦ by
          rw [exampleMultiDiffeo_iterate, exampleMultiDiffeo_iterate, Prod.dist_eq, dist_self,
            max_eq_right dist_nonneg, hms_fix n]
        simp_rw [hdist_eq]
        exact tendsto_iff_dist_tendsto_zero.mp hms_tend
      have h_sink_mem :
          (w, msSink l j) ∈
            ergodicBasin (exampleMultiDiffeo l hl α) (exampleMultiSinkMeasure k l i) :=
        (mem_ergodicBasin_of_tendsto_dist hdist_tend).mp hwz
      let χ : C((UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)) × UnitAddCircle, ℝ) :=
        ⟨fun p ↦ dist p.2 (msSink l i), continuous_snd.dist continuous_const⟩
      have hconst_lim :
          Tendsto (fun N : ℕ ↦
            birkhoffAverage ℝ (exampleMultiDiffeo l hl α) χ N (w, msSink l j))
            atTop (𝓝 (dist (msSink l j) (msSink l i))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hterm : ∀ x, χ ((exampleMultiDiffeo l hl α)^[x] (w, msSink l j)) =
            dist (msSink l j) (msSink l i) := fun x ↦ by
          rw [exampleMultiDiffeo_iterate, hms_fix]
          rfl
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, hterm, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
      have hint_zero : ∫ p, χ p ∂(exampleMultiSinkMeasure k l i) = 0 := by
        have _ : IsProbabilityMeasure
            (volume : Measure (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k))) := by
          rw [Measure.volume_eq_prod]
          infer_instance
        rw [exampleMultiSinkMeasure, integral_prod_symm _
          (χ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
        simp [χ, integral_dirac, dist_self]
      have h_eq := tendsto_nhds_unique hconst_lim ((mem_ergodicBasin_iff.mp h_sink_mem) χ)
      rw [hint_zero, dist_eq_zero] at h_eq
      exact hne (injective_msSink l h_eq)
    exact hj_eq ▸ hj
  · rintro ⟨hw, hz⟩
    rw [hvol_eq] at hw
    have h_sink_mem :
        (w, msSink l i) ∈
          ergodicBasin (exampleMultiDiffeo l hl α) (exampleMultiSinkMeasure k l i) := by
      rw [mem_ergodicBasin_iff] at hw ⊢
      intro ψ
      let φ : C(UnitAddTorus (Fin 2) × UnitAddTorus (Fin k), ℝ) :=
        ⟨fun w' ↦ ψ (w', msSink l i), ψ.continuous.comp (continuous_id.prodMk continuous_const)⟩
      have hms_iter : ∀ m : ℕ, (msCircle l hl)^[m] (msSink l i) = msSink l i := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, msCircle_msSink]
      have havg : ∀ N : ℕ,
          birkhoffAverage ℝ (exampleMultiDiffeo l hl α) ψ N (w, msSink l i) =
            birkhoffAverage ℝ (catMultiRotation α) φ N w := fun N ↦ by
        simp only [birkhoffAverage, birkhoffSum, exampleMultiDiffeo_iterate, hms_iter]
        rfl
      have hint : ∫ p, ψ p ∂(exampleMultiSinkMeasure k l i) = ∫ w', φ w' := by
        have _ : IsProbabilityMeasure
            (volume : Measure (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k))) := by
          rw [Measure.volume_eq_prod]
          infer_instance
        rw [exampleMultiSinkMeasure, integral_prod_symm _
          (ψ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
        simp [φ, integral_dirac]
      simp_rw [havg, hint]
      exact hw φ
    have hms_tend := tendsto_msCircle_iterate_of_mem_msSinkArc l hl i hz
    have hms_fix : ∀ m : ℕ, (msCircle l hl)^[m] (msSink l i) = msSink l i := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, msCircle_msSink]
    have hdist_tend :
        Tendsto (fun n : ℕ ↦
          dist ((exampleMultiDiffeo l hl α)^[n] (w, z))
            ((exampleMultiDiffeo l hl α)^[n] (w, msSink l i)))
          atTop (𝓝 0) := by
      have hdist_eq : ∀ n : ℕ,
          dist ((exampleMultiDiffeo l hl α)^[n] (w, z))
            ((exampleMultiDiffeo l hl α)^[n] (w, msSink l i)) =
            dist ((msCircle l hl)^[n] z) (msSink l i) := fun n ↦ by
        rw [exampleMultiDiffeo_iterate, exampleMultiDiffeo_iterate, Prod.dist_eq, dist_self,
          max_eq_right dist_nonneg, hms_fix n]
      simp_rw [hdist_eq]
      exact tendsto_iff_dist_tendsto_zero.mp hms_tend
    exact (mem_ergodicBasin_of_tendsto_dist hdist_tend).mpr h_sink_mem

section MultiCenterBorel

/-- Local cache of `BorelSpace UnitAddCircle` to keep nested product Borel synthesis within the
default typeclass search size limit. -/
local instance instBorelSpaceUnitAddCircle : BorelSpace UnitAddCircle := inferInstance

/-- Local cache of `SecondCountableTopology UnitAddCircle` to keep nested product Borel
synthesis within the default typeclass search size limit. -/
local instance instSecondCountableTopologyUnitAddCircle :
    SecondCountableTopology UnitAddCircle := inferInstance

/-- **Multiple-center generalization:** for any positive `k, l : ℕ` and rationally independent
`α : Fin k → ℝ`, `exampleMultiDiffeo l hl α` is partially hyperbolic, has
`physicalMeasures = Set.range (exampleMultiSinkMeasure k l)` of cardinality `l` with full-volume
basin union, and every physical (and every invariant probability) measure is non-hyperbolic. -/
theorem exists_partiallyHyperbolic_multiCenter_physicalMeasures {k : ℕ} (hk : 0 < k)
    (l : ℕ) (hl : 0 < l) {α : Fin k → ℝ} (hα : IsRationallyIndependent α) :
    let Ik := ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ)
    let I₁ := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod Ik
    let I := I₁.prod 𝓘(ℝ)
    let vol := TauCeti.riemannianVolume I
      ((UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)) × UnitAddCircle)
    let g := exampleMultiDiffeo l hl α
    Dynamics.IsPartiallyHyperbolic I g ∧
      physicalMeasures I g = Set.range (exampleMultiSinkMeasure k l) ∧
      (physicalMeasures I g).Finite ∧
      (physicalMeasures I g).ncard = l ∧
      vol (⋃ μ ∈ physicalMeasures I g, ergodicBasin g μ)ᶜ = 0 ∧
      ∀ μ ∈ physicalMeasures I g, ¬ Dynamics.IsHyperbolicMeasure I g μ := by
  intro Ik I₁ I vol g
  let vol₁ := TauCeti.riemannianVolume I₁ (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k))
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hprod : ((3 - Real.sqrt 5) / 2) * (3 / 2 : ℝ) < 1 := by
    have hgt : 5 < 3 * Real.sqrt 5 := by nlinarith
    linarith
  have hph : Dynamics.IsPartiallyHyperbolic I g :=
    ((isPartiallyHyperbolicWith_catMultiRotation α).prodCongr
      (contMDiff_msCircle l hl) (contMDiff_msCircle_symm l hl)
      (C₂ := 1) (mu := 3 / 2) le_rfl (by norm_num) hprod
      fun y n v₂ ↦ by
        simpa only [one_mul] using norm_mfderiv_msCircle_iterate l hl y n v₂).isPartiallyHyperbolic
  have hvol_prod : vol = vol₁.prod (TauCeti.riemannianVolume 𝓘(ℝ) UnitAddCircle) := by
    dsimp only [vol]
    exact TauCeti.Manifold.riemannianVolume_prod
  obtain ⟨_, _, hcompl₁⟩ := unique_isPhysicalMeasure_catMultiRotation hα
  have hvol₁_univ : vol₁ Set.univ = 1 := by
    rw [show vol₁ = volume from riemannianVolume_catMultiRotation_eq_volume k,
      Measure.volume_eq_prod]
    exact measure_univ
  have hvol₁_basin : vol₁ (ergodicBasin (catMultiRotation α) vol₁) = 1 := by
    have _ : IsProbabilityMeasure vol₁ := ⟨hvol₁_univ⟩
    have hmeas := measurableSet_ergodicBasin (catMultiRotation α).continuous vol₁
    have hadd := measure_add_measure_compl hmeas (μ := vol₁)
    rw [hcompl₁, add_zero, hvol₁_univ] at hadd
    exact hadd
  have hphys : ∀ i : Fin l, IsPhysicalMeasure I g (exampleMultiSinkMeasure k l i) := by
    intro i
    have hprob : IsProbabilityMeasure (exampleMultiSinkMeasure k l i) := by
      have _ : IsProbabilityMeasure
          (volume : Measure (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k))) := by
        rw [Measure.volume_eq_prod]
        infer_instance
      rw [exampleMultiSinkMeasure]
      infer_instance
    have hmp :
        MeasurePreserving g (exampleMultiSinkMeasure k l i) (exampleMultiSinkMeasure k l i) := by
      have h1 : MeasurePreserving (catMultiRotation α)
          (volume : Measure (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)))
          (volume : Measure (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k))) := by
        rw [Measure.volume_eq_prod]
        exact (UnitAddTorus.measurePreserving_matrixAutomorphism UnitAddTorus.catMapGL).prod
          (measurePreserving_add_right volume (UnitAddTorus.torusMk α))
      have h2 : MeasurePreserving (msCircle l hl)
          (Measure.dirac (msSink l i)) (Measure.dirac (msSink l i)) := by
        refine ⟨(msCircle l hl).continuous.measurable, ?_⟩
        rw [Measure.map_dirac' (msCircle l hl).continuous.measurable, msCircle_msSink]
      exact h1.prod h2
    have hpos : 0 < vol (ergodicBasin g (exampleMultiSinkMeasure k l i)) := by
      rw [ergodicBasin_exampleMultiDiffeo_sinkMeasure, hvol_prod, Measure.prod_prod, hvol₁_basin,
        one_mul]
      exact volume_msSinkArc_pos l i
    exact ⟨hprob, hmp, hpos⟩
  have hfull : vol (⋃ i : Fin l, ergodicBasin g (exampleMultiSinkMeasure k l i))ᶜ = 0 := by
    have h_eq : (⋃ i : Fin l, ergodicBasin g (exampleMultiSinkMeasure k l i)) =
        ergodicBasin (catMultiRotation α) vol₁ ×ˢ ⋃ i : Fin l, msSinkArc l i := by
      dsimp only [g]
      simp_rw [ergodicBasin_exampleMultiDiffeo_sinkMeasure]
      dsimp only [vol₁, I₁, Ik]
      ext ⟨w, z⟩
      simp [Set.mem_iUnion, Set.mem_prod]
    rw [h_eq, Set.compl_prod_eq_union]
    refine measure_union_null ?_ ?_
    · rw [hvol_prod, Measure.prod_prod, hcompl₁, zero_mul]
    · rw [hvol_prod, Measure.prod_prod, volume_compl_iUnion_msSinkArc l hl, mul_zero]
  have hrange : physicalMeasures I g = Set.range (exampleMultiSinkMeasure k l) :=
    physicalMeasures_eq_range_of_full_riemannianVolume I g (exampleMultiSinkMeasure k l) hphys hfull
  have hfin : (physicalMeasures I g).Finite := hrange ▸ Set.finite_range _
  have hcard : (physicalMeasures I g).ncard = l := by
    rw [hrange, Set.ncard_range_of_injective (injective_exampleMultiSinkMeasure k l), Nat.card_fin]
  have hunion : vol (⋃ μ ∈ physicalMeasures I g, ergodicBasin g μ)ᶜ = 0 := by
    rw [hrange]
    have h_eq : (⋃ μ ∈ Set.range (exampleMultiSinkMeasure k l), ergodicBasin g μ) =
        ⋃ i : Fin l, ergodicBasin g (exampleMultiSinkMeasure k l i) := by
      ext p
      simp
    rwa [h_eq]
  refine ⟨hph, hrange, hfin, hcard, hunion, fun μ hμ ↦ ?_⟩
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact not_isHyperbolicMeasure_exampleMultiDiffeo hk l hl α μ

end MultiCenterBorel

end Papers.arxiv_2310_19363

end
