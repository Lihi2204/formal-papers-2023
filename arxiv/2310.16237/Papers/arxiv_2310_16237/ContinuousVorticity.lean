module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Ricardo, Kenneth Duru, David Lee,
   "An Entropy Stable Discontinuous Galerkin Method for the Spherical Thermal Shallow Water
   Equations", arXiv:2310.16237, https://arxiv.org/abs/2310.16237, DOI:
   https://doi.org/10.1137/24m1638938. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16237.ContinuousEquations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Mass, Buoyancy, and Vorticity Evolution for Continuous TRSW Equations

This module formalizes the global conservation of fluid mass and mass-weighted buoyancy, the local
baroclinic absolute vorticity evolution equation, the vanishing of the baroclinic source for
spatially constant buoyancy, and global conservation of total absolute vorticity for the continuous
rotating thermal shallow water (TRSW) equations from `arXiv:2310.16237v3` on closed oriented `C²`
surfaces `Ω ⊆ ℝ³`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2310.16237».continuous_mass_and_buoyancy_conservation`,
  `Papers.«arxiv-2310.16237».totalMass_eq_initial`,
  `Papers.«arxiv-2310.16237».totalMassWeightedBuoyancy_eq_initial`: global conservation of mass and
  mass-weighted buoyancy.
* `Papers.«arxiv-2310.16237».local_vorticity_evolution`,
  `Papers.«arxiv-2310.16237».baroclinic_source_eq_zero_of_const_buoyancy`: local absolute vorticity
  evolution equation with baroclinic source `(1/2) k · (∇_Ω b × ∇_Ω h)` and its constant-buoyancy
  reduction.
* `Papers.«arxiv-2310.16237».continuous_vorticity_conservation`,
  `Papers.«arxiv-2310.16237».totalVorticity_eq_initial`: global conservation of total absolute
  vorticity under time-invariant planetary Coriolis parameter `f`.

## Source correspondence

* Section 2.2 (Theorem 2.1): global conservation of mass and mass-weighted buoyancy.
* Section 2.3 (Eq. (9), `\label{eq:vorticity_continuity}`, and Theorem 2.2): local baroclinic
  vorticity evolution and global conservation of total absolute vorticity.
-/

@[expose] public section

open Function Matrix MeasureTheory Measure Set TangentialCalculus WithLp
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

noncomputable section

namespace Papers.arxiv_2310_16237

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma continuousOn_sum_fin3 {X M : Type*}
    [TopologicalSpace X] [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    {g : Fin 3 → X → M} {U : Set X} (hg : ∀ i : Fin 3, ContinuousOn (g i) U) :
    ContinuousOn (fun x ↦ ∑ i : Fin 3, g i x) U := by
  simp_rw [Fin.sum_univ_three]; exact ((hg 0).add (hg 1)).add (hg 2)

private lemma contDiffOn_sum_fin3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {g : Fin 3 → X → ℝ} {U : Set X}
    (hg : ∀ i : Fin 3, ContDiffOn ℝ n (g i) U) :
    ContDiffOn ℝ n (fun x ↦ ∑ i : Fin 3, g i x) U := by
  simp_rw [Fin.sum_univ_three]; exact ((hg 0).add (hg 1)).add (hg 2)

private lemma continuousOn_ambientCurl_of_contDiffOn {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U) :
    ContinuousOn (ambientCurl v) U := by
  have hJ := continuousOn_ambientJacobian_of_contDiffOn hU hv
  have hentry : ∀ i j : Fin 3, ContinuousOn (fun x ↦ ambientJacobian v x i j) U := fun i j ↦ by
    let L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i j)
    exact L.continuous.comp_continuousOn hJ
  rw [continuousOn_pi]; intro i; fin_cases i
  · exact (hentry 2 1).sub (hentry 1 2)
  · exact (hentry 0 2).sub (hentry 2 0)
  · exact (hentry 1 0).sub (hentry 0 1)

private lemma eq_initial_of_hasDerivAt_zero {F : ℝ → ℝ}
    (hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivAt F 0 s) {t : ℝ} (ht : 0 ≤ t) : F t = F 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope F ht_pos
      (fun s hs ↦ (hderiv s hs.1).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s hs.1.le).differentiableAt.differentiableWithinAt)
    rw [(hderiv c hc.1.le).deriv, sub_zero] at hslope
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right ht_pos.ne']

private lemma contDiffOn_slice_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {Φ : ℝ → (Fin 3 → ℝ) → E} {V : Set ℝ} {U : Set (Fin 3 → ℝ)} {t : ℝ}
    (hΦ : ContDiffOn ℝ n (Function.uncurry Φ) (V ×ˢ U)) (ht : t ∈ V) :
    ContDiffOn ℝ n (Φ t) U :=
  hΦ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx ↦ Set.mk_mem_prod ht hx

/-! ### Conservation of Mass, Mass-Weighted Buoyancy, and Vorticity -/

section MassBuoyancyAndVorticity

variable {Ω : Set (Fin 3 → ℝ)} {kField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
  [hS : IsCompactOrientedC2Surface Ω ∅ kField (fun _ ↦ 0)]
  {f : ℝ → (Fin 3 → ℝ) → ℝ} {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {h b : ℝ → (Fin 3 → ℝ) → ℝ}

private lemma hasDerivAt_totalMass_and_buoyancy_zero
    (hsol : IsContinuousTRSWSolution Ω kField f u h b) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (totalMass Ω h) 0 t ∧ HasDerivAt (totalMassWeightedBuoyancy Ω h b) 0 t := by
  rcases hsol with ⟨V, U, hV, hIci, hU, hΩU, hu_c1, hh_c1, hb_c1, _, _, hu_tan, _, hmass, hbuoy⟩
  have htV : t ∈ V := hIci ht
  have hu_t := contDiffOn_slice_right hu_c1 htV
  have hh_t := contDiffOn_slice_right hh_c1 htV
  have hb_t := contDiffOn_slice_right hb_c1 htV
  refine ⟨?_, ?_⟩
  · have hd := hasDerivAt_surfaceIntegral (kField := kField) hV htV hU hΩU hh_c1
    have hF_c1 : ContDiffOn ℝ 1 (massFlux u h t) U := hh_t.smul hu_t
    have hF_tan : ∀ x ∈ Ω, dotProduct (massFlux u h t x) (kField x) = 0 := fun x hx ↦ by
      rw [massFlux_def, smul_dotProduct, hu_tan t ht x hx, smul_zero]
    have hint_eq : (∫ x in Ω, deriv (fun s ↦ h s x) t ∂euclideanSurfaceMeasure) =
        -(∫ x in Ω, vecSurfaceDiv (kField x) (massFlux u h t) x ∂euclideanSurfaceMeasure) := by
      rw [← integral_neg]; exact setIntegral_congr_fun hS.measurableSet_surface fun x hx ↦
        eq_neg_of_add_eq_zero_left (hmass t ht x hx)
    rw [hint_eq, integral_vecSurfaceDiv_eq_zero_of_tangential hU hΩU hF_c1 hF_tan,
      neg_zero] at hd; exact hd
  · have hhb_c1 : ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ h s y * b s y) (V ×ˢ U) :=
      hh_c1.mul hb_c1
    have hd := hasDerivAt_surfaceIntegral (kField := kField) hV htV hU hΩU hhb_c1
    have hB_c1 : ContDiffOn ℝ 1 (buoyancyFlux u h b t) U := (hh_t.mul hb_t).smul hu_t
    have hB_tan : ∀ x ∈ Ω, dotProduct (buoyancyFlux u h b t x) (kField x) = 0 := fun x hx ↦ by
      rw [buoyancyFlux_def, smul_dotProduct, hu_tan t ht x hx, smul_zero]
    have hint_eq : (∫ x in Ω, deriv (fun s ↦ h s x * b s x) t ∂euclideanSurfaceMeasure) =
        -(∫ x in Ω, vecSurfaceDiv (kField x) (buoyancyFlux u h b t) x
          ∂euclideanSurfaceMeasure) := by
      rw [← integral_neg]; exact setIntegral_congr_fun hS.measurableSet_surface fun x hx ↦
        eq_neg_of_add_eq_zero_left (hbuoy t ht x hx)
    rw [hint_eq, integral_vecSurfaceDiv_eq_zero_of_tangential hU hΩU hB_c1 hB_tan,
      neg_zero] at hd; exact hd

/-- **Global conservation of mass and mass-weighted buoyancy** on closed `Ω`. -/
theorem continuous_mass_and_buoyancy_conservation
    (hsol : IsContinuousTRSWSolution Ω kField f u h b) {t : ℝ} (ht : 0 ≤ t) :
    deriv (totalMass Ω h) t = 0 ∧ deriv (totalMassWeightedBuoyancy Ω h b) t = 0 :=
  let ⟨h1, h2⟩ := hasDerivAt_totalMass_and_buoyancy_zero hsol ht; ⟨h1.deriv, h2.deriv⟩

/-- Total fluid mass equals its initial value for all `t ≥ 0`. -/
theorem totalMass_eq_initial (hsol : IsContinuousTRSWSolution Ω kField f u h b) {t : ℝ}
    (ht : 0 ≤ t) : totalMass Ω h t = totalMass Ω h 0 :=
  eq_initial_of_hasDerivAt_zero (fun _ hs ↦ (hasDerivAt_totalMass_and_buoyancy_zero hsol hs).1) ht

/-- Total mass-weighted buoyancy equals its initial value for all `t ≥ 0`. -/
theorem totalMassWeightedBuoyancy_eq_initial (hsol : IsContinuousTRSWSolution Ω kField f u h b)
    {t : ℝ} (ht : 0 ≤ t) : totalMassWeightedBuoyancy Ω h b t = totalMassWeightedBuoyancy Ω h b 0 :=
  eq_initial_of_hasDerivAt_zero (fun _ hs ↦ (hasDerivAt_totalMass_and_buoyancy_zero hsol hs).2) ht

private lemma scalarTangentialGrad_eq_zero_of_eqOn_zero
    {U : Set (Fin 3 → ℝ)} {φ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hU : IsOpen U) (hΩU : Ω ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (hφ0 : ∀ y ∈ Ω, φ y = 0) (hx : x ∈ Ω) :
    scalarTangentialGrad (kField x) φ x = 0 := by
  obtain ⟨A⟩ := hS.nonempty_atlas
  have hx' := (Set.ext_iff.mp A.cover_surface x).mp hx
  rw [mem_iUnion] at hx'; rcases hx' with ⟨i, _, ⟨ξ, hξ, rfl⟩, rfl⟩
  let toLp2 : (Fin 2 → ℝ) →L[ℝ] ℝ² :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let ofLp3 : ℝ³ →L[ℝ] (Fin 3 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let B_cl := closedParamBox (A.lower i) (A.upper i)
  let B_op := openParamBox (A.lower i) (A.upper i)
  let g : ℝ² → (Fin 3 → ℝ) :=
    fun ζ ↦ scalarTangentialGrad (kField (A.chart i ζ).ofLp) φ (A.chart i ζ).ofLp
  have hchart_Ω : ∀ ζ ∈ B_cl, (A.chart i ζ).ofLp ∈ Ω := fun ζ hζ ↦
    (Set.ext_iff.mp A.cover_surface _).mpr (mem_iUnion.mpr ⟨i, _, ⟨ζ, hζ, rfl⟩, rfl⟩)
  have hσ1 : ContDiffOn ℝ 1 (A.chart i) (A.openDom i) :=
    (A.contDiffOn_chart i).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hf_cont : ContinuousOn (fun ζ ↦ (A.chart i ζ).ofLp) B_cl :=
    ofLp3.continuous.comp_continuousOn (hσ1.continuousOn.mono (A.closedBox_subset i))
  have hk_cont : ContinuousOn (fun ζ ↦ kField (A.chart i ζ).ofLp) B_cl :=
    hS.continuousOn_nField.comp hf_cont hchart_Ω
  have hgrad_cont : ContinuousOn (ambientGrad φ) U :=
    continuousOn_pi.mpr fun _ ↦
      (hφ.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hg_cont : ContinuousOn g B_cl := by
    rw [continuousOn_pi]; intro m
    have hfn : (fun ζ ↦ g ζ m) = fun ζ ↦ ambientGrad φ (A.chart i ζ).ofLp m -
        (∑ l : Fin 3, kField (A.chart i ζ).ofLp l * ambientGrad φ (A.chart i ζ).ofLp l) *
          kField (A.chart i ζ).ofLp m :=
      funext fun ζ ↦ by
        simp [g, scalarTangentialGrad_def, tangentProj_mulVec, dotProduct]
    rw [hfn]
    have hgm : ∀ l : Fin 3, ContinuousOn (fun ζ ↦ ambientGrad φ (A.chart i ζ).ofLp l) B_cl :=
      fun l ↦ (continuousOn_pi.mp hgrad_cont l).comp hf_cont fun ζ hζ ↦ hΩU (hchart_Ω ζ hζ)
    exact (hgm m).sub ((continuousOn_sum_fin3 fun l ↦
      (continuousOn_pi.mp hk_cont l).mul (hgm l)).mul (continuousOn_pi.mp hk_cont m))
  have hg_open : ∀ ζ ∈ B_op, g ζ = 0 := fun ζ hζ ↦ by
    have hζ_cl := openParamBox_subset_closedParamBox (A.lower i) (A.upper i) hζ
    have hζ_dom := A.closedBox_subset i hζ_cl
    let ψ : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun r ↦ (A.chart i (toLp2 r)).ofLp
    have hψ_ζ : ψ ζ.ofLp = (A.chart i ζ).ofLp := by simp [ψ, toLp2]
    have hd_σ : DifferentiableAt ℝ (A.chart i) ζ :=
      (hσ1.contDiffAt ((A.isOpen_openDom i).mem_nhds hζ_dom)).differentiableAt one_ne_zero
    have hψ_diff : DifferentiableAt ℝ ψ ζ.ofLp := by
      have h1 : toLp2 ζ.ofLp = ζ := by simp [toLp2]
      exact ofLp3.differentiableAt.comp ζ.ofLp ((h1 ▸ hd_σ).comp ζ.ofLp toLp2.differentiableAt)
    have hφ_diff : DifferentiableAt ℝ φ (ψ ζ.ofLp) := by
      rw [hψ_ζ]; exact (hφ.contDiffAt (hU.mem_nhds (hΩU (hchart_Ω ζ hζ_cl)))).differentiableAt
        one_ne_zero
    have hJcol : ∀ α : Fin 2, (fun k ↦ paramJacobian ψ ζ.ofLp k α) =
        (ParametricSurface.paramTangent (A.chart i) ζ α).ofLp :=
      fun α ↦ funext fun k ↦ by simpa [ψ, toLp2, ofLp3] using paramJacobian_comp_toLp_ofLp hd_σ k α
    have hcross : crossProduct (fun k ↦ paramJacobian ψ ζ.ofLp k 0)
        (fun k ↦ paramJacobian ψ ζ.ofLp k 1) ≠ 0 := by
      rw [hJcol 0, hJcol 1]; intro h0
      apply A.normalCross_ne_zero i ζ hζ_dom
      rw [ParametricSurface.normalCross_def]; ext k; simpa using congrFun h0 k
    have hn_unit : IsUnitNormal (kField (ψ ζ.ofLp)) := by
      rw [hψ_ζ]; exact hS.isUnitNormal_on_surface _ (hchart_Ω ζ hζ_cl)
    have horth : ∀ α : Fin 2,
        dotProduct (fun k ↦ paramJacobian ψ ζ.ofLp k α) (kField (ψ ζ.ofLp)) = 0 := fun α ↦ by
      rw [hJcol α, hψ_ζ, A.nField_eq_unitNormal i ζ hζ_dom, dotProduct_comm]
      have hin := ParametricSurface.inner_paramTangent_unitNormal (A.chart i) ζ α
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hin
    have heq := explicitScalarTangentialGrad_comp_eq_scalarTangentialGrad hφ_diff hψ_diff hcross
      hn_unit (horth 0) (horth 1)
    have hcomp0 : φ ∘ ψ =ᶠ[𝓝 ζ.ofLp] fun _ ↦ (0 : ℝ) := by
      have hop : IsOpen (toLp2 ⁻¹' B_op) := (isOpen_openParamBox _ _).preimage toLp2.continuous
      filter_upwards [hop.mem_nhds (by simpa [toLp2] using hζ)] with r hr
      exact hφ0 (ψ r) (hchart_Ω (toLp2 r) (openParamBox_subset_closedParamBox _ _ hr))
    have hpgrad0 : paramGrad (φ ∘ ψ) ζ.ofLp = 0 := by
      ext α; rw [paramGrad_apply, hcomp0.fderiv_eq]; simp
    change g ζ = 0; dsimp only [g]
    rw [← hψ_ζ, ← heq, explicitScalarTangentialGrad_def, hpgrad0, mulVec_zero, mulVec_zero]
  have hξ_cl : ξ ∈ closure B_op := by
    rw [closure_openParamBox_eq_closedParamBox (A.lower_lt_upper i)]; exact hξ
  have hne : (𝓝[B_op] ξ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hξ_cl
  exact tendsto_nhds_unique ((hg_cont ξ hξ).mono (openParamBox_subset_closedParamBox _ _))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ζ hζ ↦ (hg_open ζ hζ).symm))

private lemma scalarTangentialGrad_congr_surface
    {U : Set (Fin 3 → ℝ)} {φ₁ φ₂ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hU : IsOpen U) (hΩU : Ω ⊆ U) (hφ₁ : ContDiffOn ℝ 1 φ₁ U) (hφ₂ : ContDiffOn ℝ 1 φ₂ U)
    (heq : ∀ y ∈ Ω, φ₁ y = φ₂ y) (hx : x ∈ Ω) :
    scalarTangentialGrad (kField x) φ₁ x = scalarTangentialGrad (kField x) φ₂ x := by
  have hd₁ := (hφ₁.contDiffAt (hU.mem_nhds (hΩU hx))).differentiableAt one_ne_zero
  have hd₂ := (hφ₂.contDiffAt (hU.mem_nhds (hΩU hx))).differentiableAt one_ne_zero
  have h0 := scalarTangentialGrad_eq_zero_of_eqOn_zero (Ω := Ω) (kField := kField) hU hΩU
    (hφ₁.sub hφ₂) (fun y hy ↦ sub_eq_zero.mpr (heq y hy)) hx
  rw [scalarTangentialGrad_sub (kField x) hd₁ hd₂] at h0; exact sub_eq_zero.mp h0

private lemma vecSurfaceDiv_congr_surface
    {U : Set (Fin 3 → ℝ)} {q₁ q₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hU : IsOpen U) (hΩU : Ω ⊆ U) (hq₁ : ContDiffOn ℝ 1 q₁ U) (hq₂ : ContDiffOn ℝ 1 q₂ U)
    (heq : ∀ y ∈ Ω, q₁ y = q₂ y) (hx : x ∈ Ω) :
    vecSurfaceDiv (kField x) q₁ x = vecSurfaceDiv (kField x) q₂ x := by
  rw [vecSurfaceDiv_eq_sum_scalarTangentialGrad, vecSurfaceDiv_eq_sum_scalarTangentialGrad]
  exact Finset.sum_congr rfl fun i _ ↦ congrFun (scalarTangentialGrad_congr_surface (Ω := Ω)
    hU hΩU (contDiffOn_pi.mp hq₁ i) (contDiffOn_pi.mp hq₂ i)
    (fun y hy ↦ congrFun (heq y hy) i) hx) i

private lemma dotProduct_normal_ambientCurl_scalarTangentialGrad_eq_zero
    {ψ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) (hk : DifferentiableAt ℝ kField x)
    (hsymm : (weingartenMap kField x)ᵀ = weingartenMap kField x) :
    dotProduct (kField x) (ambientCurl (fun y ↦ scalarTangentialGrad (kField y) ψ y) x) = 0 := by
  have hd_grad := differentiableAt_ambientGrad_of_contDiffAt_two hψ
  let α : (Fin 3 → ℝ) → ℝ := fun y ↦ dotProduct (kField y) (ambientGrad ψ y)
  have hki := differentiableAt_pi.mp hk; have hgi := differentiableAt_pi.mp hd_grad
  have hd_α : DifferentiableAt ℝ α x := by
    have hfn : α = fun y ↦ kField y 0 * ambientGrad ψ y 0 + kField y 1 * ambientGrad ψ y 1 +
        kField y 2 * ambientGrad ψ y 2 := funext fun y ↦ by simp [α, dotProduct, Fin.sum_univ_three]
    rw [hfn]; exact (((hki 0).fun_mul (hgi 0)).fun_add ((hki 1).fun_mul (hgi 1))).fun_add
      ((hki 2).fun_mul (hgi 2))
  have hdecomp : (fun y ↦ scalarTangentialGrad (kField y) ψ y) =
      fun y ↦ ambientGrad ψ y - α y • kField y :=
    funext fun y ↦ by rw [scalarTangentialGrad_def, tangentProj_mulVec]
  have hk_curl0 : dotProduct (kField x) (ambientCurl kField x) = 0 := by
    rw [← vecSurfaceDiv_cross_normal_eq_dot_ambientCurl hk hk hsymm,
      show (fun y ↦ crossProduct (kField y) (kField y)) = fun _ ↦ 0 from
        funext fun y ↦ cross_self (kField y), vecSurfaceDiv_const]
  rw [hdecomp, ambientCurl_sub hd_grad (hd_α.fun_smul hk), ambientCurl_ambientGrad_eq_zero hψ,
    ambientCurl_scalar_mul hd_α hk, zero_sub, dotProduct_neg, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hk_curl0, mul_zero, add_zero, dot_cross_self, neg_zero]

private lemma contDiffOn_one_scalarTangentialGrad
    {U : Set (Fin 3 → ℝ)} {ψ : (Fin 3 → ℝ) → ℝ}
    (hU : IsOpen U) (hk : ContDiffOn ℝ 1 kField U) (hψ : ContDiffOn ℝ 2 ψ U) :
    ContDiffOn ℝ 1 (fun y ↦ scalarTangentialGrad (kField y) ψ y) U := by
  have hg : ContDiffOn ℝ 1 (ambientGrad ψ) U := contDiffOn_pi.mpr fun _ ↦
    (hψ.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffOn_const
  rw [contDiffOn_pi]; intro i
  have hfn : (fun y ↦ scalarTangentialGrad (kField y) ψ y i) =
      fun y ↦ ∑ j : Fin 3, ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j - kField y i * kField y j) *
        ambientGrad ψ y j :=
    funext fun y ↦ by simp [scalarTangentialGrad_def, Matrix.mulVec, dotProduct]
  rw [hfn]; exact contDiffOn_sum_fin3 fun j ↦
    (contDiffOn_const.sub ((contDiffOn_pi.mp hk i).mul (contDiffOn_pi.mp hk j))).mul
      (contDiffOn_pi.mp hg j)

/-- **Local absolute vorticity evolution law** with baroclinic source term on closed `Ω`:
`ω_t + div_Ω (ω • u) + (1/2) k · (∇_Ω b × ∇_Ω h) = 0`. -/
theorem local_vorticity_evolution
    {V : Set ℝ} {U : Set (Fin 3 → ℝ)} {t : ℝ} {x : Fin 3 → ℝ}
    (hV : IsOpen V) (ht : t ∈ V) (hU : IsOpen U) (hΩU : Ω ⊆ U) (hx : x ∈ Ω)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (V ×ˢ U))
    (hh : ContDiffOn ℝ 2 (h t) U) (hb : ContDiffOn ℝ 2 (b t) U)
    (hk : ContDiffOn ℝ 2 kField U) (hf_space : ContDiffOn ℝ 1 (f t) U)
    (hf_time : ∀ s ∈ V, f s x = f t x) (htan : ∀ y ∈ Ω, dotProduct (u t y) (kField y) = 0)
    (hmom : ∀ y ∈ Ω,
      deriv (fun s ↦ u s y) t + absVorticity kField f u t y • crossProduct (kField y) (u t y) +
        scalarTangentialGrad (kField y) (potential u h b t) y +
        ((1 / 2 : ℝ) * b t y) • scalarTangentialGrad (kField y) (h t) y = 0) :
    deriv (fun s ↦ absVorticity kField f u s x) t +
      vecSurfaceDiv (kField x) (fun y ↦ absVorticity kField f u t y • u t y) x +
      (1 / 2 : ℝ) * dotProduct (kField x)
        (crossProduct (scalarTangentialGrad (kField x) (b t) x)
          (scalarTangentialGrad (kField x) (h t) x)) = 0 := by
  have hxU : x ∈ U := hΩU hx; have hVU : IsOpen (V ×ˢ U) := hV.prod hU
  have hk1 : ContDiffOn ℝ 1 kField U := hk.of_le (by norm_num)
  have hk_diff := (hk1.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
  have hsymm := (hS.isWeingartenMatrix_on_surface hU hΩU hk1 x hx).1
  let u_t : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ deriv (fun s ↦ u s y) t
  have hu_t_eq : EqOn u_t (fun y ↦ fderiv ℝ (Function.uncurry u) (t, y) (1, 0)) U := fun y hy ↦ by
    have hd := ((hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hVU.mem_nhds (Set.mk_mem_prod ht hy))).differentiableAt one_ne_zero
    have hin : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, (0 : Fin 3 → ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    exact (hd.hasFDerivAt.comp_hasDerivAt t hin).deriv
  have hu_t_c1 : ContDiffOn ℝ 1 u_t U :=
    (((hu.fderiv_of_isOpen hVU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy ↦ Set.mk_mem_prod ht hy)).clm_apply
      contDiffOn_const).congr hu_t_eq
  have hu_t_diff := (hu_t_c1.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
  have hmixed : ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ ambientJacobian (u s) x i j) (ambientJacobian u_t x i j) t :=
    fun i j ↦ by
    let g : ℝ × (Fin 3 → ℝ) → ℝ := fun p ↦ u p.1 p.2 i
    have hg : ContDiffAt ℝ 2 g (t, x) :=
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).contDiffAt).comp (t, x)
        (hu.contDiffAt (hVU.mem_nhds (Set.mk_mem_prod ht hxU)))
    have hdf := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    let evj : ((ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (0, Pi.single j 1)
    let ev0 : ((ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
    have hin_y : ∀ (s₀ : ℝ) (z : Fin 3 → ℝ),
        HasFDerivAt (fun y : Fin 3 → ℝ ↦ (s₀, y)) (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) z :=
      fun s₀ z ↦ (hasFDerivAt_const s₀ z).prodMk (hasFDerivAt_id z)
    have hin_t : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : Fin 3 → ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have h_s_eq : (fun s ↦ ambientJacobian (u s) x i j) =ᶠ[𝓝 t]
        fun s ↦ evj (fderiv ℝ g (s, x)) := by
      filter_upwards [hV.mem_nhds ht] with s hs
      have hdg := (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).contDiffAt).comp (s, x)
        (hu.contDiffAt (hVU.mem_nhds (Set.mk_mem_prod hs hxU)))).differentiableAt (by norm_num)
      rw [ambientJacobian_apply]
      exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1))
        (hdg.hasFDerivAt.comp x (hin_y s x)).fderiv
    have hd_evj : HasFDerivAt (fun p : ℝ × (Fin 3 → ℝ) ↦ evj (fderiv ℝ g p))
        (evj.comp (fderiv ℝ (fderiv ℝ g) (t, x))) (t, x) :=
      evj.hasFDerivAt.comp (t, x) hdf.hasFDerivAt
    have hd_time : HasDerivAt (fun s ↦ evj (fderiv ℝ g (s, x)))
        (fderiv ℝ (fderiv ℝ g) (t, x) (1, 0) (0, Pi.single j 1)) t := by
      simpa [evj, Function.comp_def] using hd_evj.comp_hasDerivAt t hin_t
    have h_y_eq : (fun y ↦ u_t y i) =ᶠ[𝓝 x] fun y ↦ ev0 (fderiv ℝ g (t, y)) := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      rw [congrFun (hu_t_eq hy) i]
      have hd_u := ((hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
        (hVU.mem_nhds (Set.mk_mem_prod ht hy))).differentiableAt one_ne_zero
      let pi_i : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i
      exact congrArg (fun L : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (1, 0))
        ((pi_i.hasFDerivAt.comp (t, y) hd_u.hasFDerivAt).fderiv).symm
    have hd_space : ambientJacobian u_t x i j =
        fderiv ℝ (fderiv ℝ g) (t, x) (0, Pi.single j 1) (1, 0) := by
      rw [ambientJacobian_apply, h_y_eq.fderiv_eq]
      have hcomp : HasFDerivAt (fun y ↦ ev0 (fderiv ℝ g (t, y))) _ x :=
        (ev0.hasFDerivAt.comp (t, x) hdf.hasFDerivAt).comp x (hin_y t x)
      exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) hcomp.fderiv
    rw [hd_space, ← (hg.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, Pi.single j 1)]
    exact hd_time.congr_of_eventuallyEq h_s_eq
  have hd_curl : HasDerivAt (fun s ↦ dotProduct (kField x) (ambientCurl (u s) x))
      (dotProduct (kField x) (ambientCurl u_t x)) t := by
    have hfn : (fun s ↦ dotProduct (kField x) (ambientCurl (u s) x)) =
        fun s ↦ kField x 0 * (ambientJacobian (u s) x 2 1 - ambientJacobian (u s) x 1 2) +
          kField x 1 * (ambientJacobian (u s) x 0 2 - ambientJacobian (u s) x 2 0) +
          kField x 2 * (ambientJacobian (u s) x 1 0 - ambientJacobian (u s) x 0 1) :=
      funext fun s ↦ by simp [dotProduct, Fin.sum_univ_three]
    rw [hfn]
    have hd0 : HasDerivAt (fun s ↦
        kField x 0 * (ambientJacobian (u s) x 2 1 - ambientJacobian (u s) x 1 2) +
          kField x 1 * (ambientJacobian (u s) x 0 2 - ambientJacobian (u s) x 2 0) +
          kField x 2 * (ambientJacobian (u s) x 1 0 - ambientJacobian (u s) x 0 1)) _ t :=
      ((((hmixed 2 1).sub (hmixed 1 2)).const_mul (kField x 0)).add
        (((hmixed 0 2).sub (hmixed 2 0)).const_mul (kField x 1))).add
        (((hmixed 1 0).sub (hmixed 0 1)).const_mul (kField x 2))
    convert hd0 using 1; simp [dotProduct, Fin.sum_univ_three]
  have hd_f : HasDerivAt (fun s ↦ f s x) 0 t :=
    (hasDerivAt_const t (f t x)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hV.mem_nhds ht) fun s hs ↦ hf_time s hs)
  have hd_omega : deriv (fun s ↦ absVorticity kField f u s x) t =
      dotProduct (kField x) (ambientCurl u_t x) := by
    have hsum : HasDerivAt (fun s ↦ absVorticity kField f u s x)
        (dotProduct (kField x) (ambientCurl u_t x) + 0) t := hd_curl.add hd_f
    simpa only [add_zero] using hsum.deriv
  have hu_c2 : ContDiffOn ℝ 2 (u t) U := contDiffOn_slice_right hu ht
  have hu1 : ContDiffOn ℝ 1 (u t) U := hu_c2.of_le (by norm_num)
  have hb1 : ContDiffOn ℝ 1 (b t) U := hb.of_le (by norm_num)
  have hcurl_u_c1 : ContDiffOn ℝ 1 (ambientCurl (u t)) U := by
    have hJ : ∀ i j : Fin 3, ContDiffOn ℝ 1 (fun y ↦ ambientJacobian (u t) y i j) U := fun i j ↦
      ((contDiffOn_pi.mp hu_c2 i).fderiv_of_isOpen hU
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffOn_const
    rw [contDiffOn_pi]; intro k; fin_cases k
    · exact (hJ 2 1).sub (hJ 1 2)
    · exact (hJ 0 2).sub (hJ 2 0)
    · exact (hJ 1 0).sub (hJ 0 1)
  have homega_c1 : ContDiffOn ℝ 1 (absVorticity kField f u t) U :=
    (contDiffOn_sum_fin3 fun k ↦ (contDiffOn_pi.mp hk1 k).mul (contDiffOn_pi.mp hcurl_u_c1 k)).add
      hf_space
  have hpot_c2 : ContDiffOn ℝ 2 (potential u h b t) U :=
    (contDiffOn_const.mul (contDiffOn_sum_fin3 fun k ↦
      (contDiffOn_pi.mp hu_c2 k).mul (contDiffOn_pi.mp hu_c2 k))).add
      (contDiffOn_const.mul (hh.mul hb))
  let T2 : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun y ↦ absVorticity kField f u t y • crossProduct (kField y) (u t y)
  let T3 : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun y ↦ scalarTangentialGrad (kField y) (potential u h b t) y
  let T4 : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun y ↦ ((1 / 2 : ℝ) * b t y) • scalarTangentialGrad (kField y) (h t) y
  have hcross_c1 : ∀ {w₁ w₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ)},
      ContDiffOn ℝ 1 w₁ U → ContDiffOn ℝ 1 w₂ U →
      ContDiffOn ℝ 1 (fun y ↦ crossProduct (w₁ y) (w₂ y)) U := fun hw₁ hw₂ ↦ by
    rw [contDiffOn_pi]; intro k; fin_cases k <;> simp only [cross_apply] <;>
      exact ((contDiffOn_pi.mp hw₁ _).mul (contDiffOn_pi.mp hw₂ _)).sub
        ((contDiffOn_pi.mp hw₁ _).mul (contDiffOn_pi.mp hw₂ _))
  have hT2_c1 : ContDiffOn ℝ 1 T2 U := homega_c1.smul (hcross_c1 hk1 hu1)
  have hT3_c1 : ContDiffOn ℝ 1 T3 U := contDiffOn_one_scalarTangentialGrad hU hk1 hpot_c2
  have hgrad_h_c1 := contDiffOn_one_scalarTangentialGrad hU hk1 hh
  have hT4_c1 : ContDiffOn ℝ 1 T4 U := (contDiffOn_const.mul hb1).smul hgrad_h_c1
  let M : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ u_t y + T2 y + T3 y + T4 y
  have hM_c1 : ContDiffOn ℝ 1 M U := ((hu_t_c1.add hT2_c1).add hT3_c1).add hT4_c1
  have hM_curl0 : dotProduct (kField x) (ambientCurl M x) = 0 := by
    rw [← vecSurfaceDiv_cross_normal_eq_dot_ambientCurl
      ((hM_c1.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero) hk_diff hsymm,
      vecSurfaceDiv_congr_surface (Ω := Ω) hU hΩU (hcross_c1 hM_c1 hk1) contDiffOn_const
        (fun y hy ↦ by have hm : M y = 0 := hmom y hy; rw [hm, map_zero, LinearMap.zero_apply]) hx,
      vecSurfaceDiv_const]
  have hT2_diff := (hT2_c1.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
  have hT3_diff := (hT3_c1.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
  have hT4_diff := (hT4_c1.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
  have hpiece2 : dotProduct (kField x) (ambientCurl T2 x) =
      vecSurfaceDiv (kField x) (fun y ↦ absVorticity kField f u t y • u t y) x := by
    rw [← vecSurfaceDiv_cross_normal_eq_dot_ambientCurl hT2_diff hk_diff hsymm]
    refine vecSurfaceDiv_congr_surface (Ω := Ω) hU hΩU (hcross_c1 hT2_c1 hk1) (homega_c1.smul hu1)
      (fun y hy ↦ ?_) hx
    dsimp only [T2]; rw [LinearMap.map_smul₂, cross_cross_eq_smul_sub_smul,
      (hS.isUnitNormal_on_surface y hy).dotProduct_self, htan y hy, one_smul, zero_smul, sub_zero]
  have hpiece3 : dotProduct (kField x) (ambientCurl T3 x) = 0 :=
    dotProduct_normal_ambientCurl_scalarTangentialGrad_eq_zero
      (hpot_c2.contDiffAt (hU.mem_nhds hxU)) hk_diff hsymm
  have hpiece4 : dotProduct (kField x) (ambientCurl T4 x) =
      (1 / 2 : ℝ) * dotProduct (kField x)
        (crossProduct (scalarTangentialGrad (kField x) (b t) x)
          (scalarTangentialGrad (kField x) (h t) x)) := by
    have hb_diff := (hb1.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
    have hgh_diff := (hgrad_h_c1.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
    have hcurl_gh0 := dotProduct_normal_ambientCurl_scalarTangentialGrad_eq_zero
      (hh.contDiffAt (hU.mem_nhds hxU)) hk_diff hsymm
    dsimp only [T4]
    rw [ambientCurl_scalar_mul (hb_diff.const_mul _) hgh_diff, ambientGrad_smul _ hb_diff,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hcurl_gh0, mul_zero, add_zero,
      LinearMap.map_smul₂, dotProduct_smul, smul_eq_mul]; congr 1
    have hb_split : ambientGrad (b t) x = scalarTangentialGrad (kField x) (b t) x +
        dotProduct (kField x) (ambientGrad (b t) x) • kField x := by
      rw [scalarTangentialGrad_def, tangentProj_mulVec, sub_add_cancel]
    rw [hb_split, LinearMap.map_add₂, LinearMap.map_smul₂, dotProduct_add, dotProduct_smul,
      dot_self_cross, smul_zero, add_zero]
  have hexpand : dotProduct (kField x) (ambientCurl M x) =
      dotProduct (kField x) (ambientCurl u_t x) + dotProduct (kField x) (ambientCurl T2 x) +
        dotProduct (kField x) (ambientCurl T3 x) + dotProduct (kField x) (ambientCurl T4 x) := by
    dsimp only [M]
    rw [ambientCurl_add (u := fun y ↦ u_t y + T2 y + T3 y) (v := T4)
        ((hu_t_diff.fun_add hT2_diff).fun_add hT3_diff) hT4_diff,
      ambientCurl_add (u := fun y ↦ u_t y + T2 y) (v := T3)
        (hu_t_diff.fun_add hT2_diff) hT3_diff,
      ambientCurl_add (u := u_t) (v := T2) hu_t_diff hT2_diff,
      dotProduct_add, dotProduct_add, dotProduct_add]
  rw [hexpand, ← hd_omega, hpiece2, hpiece3, hpiece4, add_zero] at hM_curl0; exact hM_curl0

/-- When `b t` is spatially constant on `Ω`, the baroclinic vorticity source vanishes on `Ω`. -/
theorem baroclinic_source_eq_zero_of_const_buoyancy
    {U : Set (Fin 3 → ℝ)} {c t : ℝ} {x : Fin 3 → ℝ}
    (hU : IsOpen U) (hΩU : Ω ⊆ U) (hb : ContDiffOn ℝ 1 (b t) U)
    (hb_const : ∀ y ∈ Ω, b t y = c) (hx : x ∈ Ω) :
    (1 / 2 : ℝ) * dotProduct (kField x)
      (crossProduct (scalarTangentialGrad (kField x) (b t) x)
        (scalarTangentialGrad (kField x) (h t) x)) = 0 := by
  rw [scalarTangentialGrad_congr_surface (Ω := Ω) hU hΩU hb contDiffOn_const hb_const hx,
    scalarTangentialGrad_const, map_zero, LinearMap.zero_apply, dotProduct_zero, mul_zero]

private lemma hasDerivAt_totalVorticity_zero
    (hsol : IsContinuousTRSWSolution Ω kField f u h b)
    (hf : ∀ t₁ t₂ : ℝ, ∀ x ∈ Ω, f t₁ x = f t₂ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (totalVorticity Ω kField f u) 0 t := by
  rcases hsol with ⟨V, U, hV, hIci, hU, hΩU, hu_c1, _, _, hf_cont, _, _, _, _, _⟩
  have hev : totalVorticity Ω kField f u =ᶠ[𝓝 t]
      fun _ ↦ ∫ x in Ω, f 0 x ∂euclideanSurfaceMeasure := by
    filter_upwards [hV.mem_nhds (hIci ht)] with s hs
    have hu_s := contDiffOn_slice_right hu_c1 hs
    have hint1 : IntegrableOn (fun x ↦ dotProduct (kField x) (ambientCurl (u s) x)) Ω
        euclideanSurfaceMeasure :=
      hS.integrableOn_surface_of_continuousOn <| continuousOn_sum_fin3 fun k ↦
        (continuousOn_pi.mp hS.continuousOn_nField k).mul
          (continuousOn_pi.mp ((continuousOn_ambientCurl_of_contDiffOn hU hu_s).mono hΩU) k)
    have hint2 : IntegrableOn (fun x ↦ f s x) Ω euclideanSurfaceMeasure :=
      hS.integrableOn_surface_of_continuousOn <|
        hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦
          Set.mk_mem_prod hs hx
    change (∫ x in Ω, (dotProduct (kField x) (ambientCurl (u s) x) + f s x)
      ∂euclideanSurfaceMeasure) = _
    rw [integral_add hint1 hint2, integral_dot_ambientCurl_eq_zero hU hΩU hu_s, zero_add]
    exact setIntegral_congr_fun hS.measurableSet_surface fun x hx ↦ hf s 0 x hx
  exact (hasDerivAt_const t (∫ x in Ω, f 0 x ∂euclideanSurfaceMeasure)).congr_of_eventuallyEq hev

/-- **Global conservation of total absolute vorticity** under time-invariant Coriolis `f`. -/
theorem continuous_vorticity_conservation
    (hsol : IsContinuousTRSWSolution Ω kField f u h b)
    (hf : ∀ t₁ t₂ : ℝ, ∀ x ∈ Ω, f t₁ x = f t₂ x) {t : ℝ} (ht : 0 ≤ t) :
    deriv (totalVorticity Ω kField f u) t = 0 :=
  (hasDerivAt_totalVorticity_zero hsol hf ht).deriv

/-- Total absolute vorticity equals its initial value for all `t ≥ 0` under time-invariant `f`. -/
theorem totalVorticity_eq_initial
    (hsol : IsContinuousTRSWSolution Ω kField f u h b)
    (hf : ∀ t₁ t₂ : ℝ, ∀ x ∈ Ω, f t₁ x = f t₂ x) {t : ℝ} (ht : 0 ≤ t) :
    totalVorticity Ω kField f u t = totalVorticity Ω kField f u 0 :=
  eq_initial_of_hasDerivAt_zero (fun _ hs ↦ hasDerivAt_totalVorticity_zero hsol hf hs) ht

end MassBuoyancyAndVorticity

end Papers.arxiv_2310_16237
