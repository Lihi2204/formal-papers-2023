module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex S. Arvanitakis, "Topological defects
   as lagrangian correspondences", arXiv:2301.04143 (v3), https://arxiv.org/abs/2301.04143v3, DOI:
   https://doi.org/10.1103/PhysRevD.107.066016. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04143.TopologicalDefect
public import Papers.arxiv_2301_04143.LagrangianCorrespondences
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Graph
import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Correspondence
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes

/-!
# Canonical Transformations, S-Duality, and Time-Dependent Boundary Reduction

Formalizes Section 5 (`arXivV3.tex:259-275`) and the non-invertible canonical transformation
remark (`arXivV3.tex:150`) of `arXiv:2301.04143v3` (`arXivV3.tex`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_04143.isLagrangianCorrespondence_graph` and
  `Papers.arxiv_2301_04143.exists_adapted_potential_symplectomorphism_defect`: symplectomorphism
  graphs as Lagrangian correspondences and topological defects (`arXivV3.tex:260`).
* `Papers.arxiv_2301_04143.exists_adapted_potential_type1_defect` and
  `Papers.arxiv_2301_04143.not_range_eq_graph_zeroMomentumLocusParam`: Type 1 generating
  function topological defects and non-invertibility of `L_0 = {p = p₂ = 0}` (`arXivV3.tex:150`).
* `Papers.arxiv_2301_04143.sDualCoupling`, `Papers.arxiv_2301_04143.sDualInv`,
  `Papers.arxiv_2301_04143.integralTopForm_wedge_mextDerivₗ_eq_zero`, and
  `Papers.arxiv_2301_04143.exists_adapted_potential_sDualMaxwell_defect`: 4d `U(1)` S-duality
  coupling inversion, Stokes vanishing of `∫_{M_4} dA ∧ d Ã`, and reduced 1-mode Maxwell defect.
* `Papers.arxiv_2301_04143.eq_on_range_of_mfderiv_zero_preconnected` and
  `Papers.arxiv_2301_04143.sDefect_time_indep_of_curve_stationary_variation`: constancy of
  `S_D (ι y) t₁₂` along a preconnected correspondence under stationary boundary variation
  (`arXivV3.tex:274`).

## Formalization Notes

None.
-/

public noncomputable section

open Bundle Filter Manifold MeasureTheory Module Set TopologicalSpace Topology
open scoped ContDiff Interval Manifold

namespace Papers.arxiv_2301_04143

open TauCeti

private lemma contMDiff_prod_of_contDiff {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ F :=
  contMDiff_iff.2 ⟨hF.continuous, fun _ _ ↦ hF.contDiffOn⟩

section

local notation "IR" => ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ)
local notation "TR" => TauCeti.CotangentBundle 𝓘(ℝ) ℝ
local notation "IR2" => ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ))
local notation "TR2" => TauCeti.CotangentBundle 𝓘(ℝ) ℝ × TauCeti.CotangentBundle 𝓘(ℝ) ℝ
local notation "ωR" => TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ) ℝ

private lemma isSymplectic_realCotangent : TauCeti.SmoothTwoForm.IsSymplectic ωR :=
  TauCeti.CotangentBundle.isSymplectic_symplecticForm (I := 𝓘(ℝ)) (M := ℝ)

private lemma contMDiff_cotangentEvalOne : ContMDiff IR 𝓘(ℝ) ∞ (fun z : TR ↦ z.2 (1 : ℝ)) := by
  intro z₀; rw [contMDiffAt_iff]
  let L : ℝ × (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →L[ℝ] ℝ))
  have heq : (fun z : TR ↦ z.2 (1 : ℝ)) = fun z ↦ L (extChartAt IR z₀ z) := funext fun z ↦ by
    rw [TauCeti.CotangentBundle.extChartAt_apply]; simp [L, TangentBundle.symmL_model_space]; rfl
  have hfun : (fun w : ℝ × (ℝ →L[ℝ] ℝ) ↦ ((extChartAt IR z₀).symm w).2 (1 : ℝ)) = L :=
    funext fun w ↦ by
      rw [TauCeti.CotangentBundle.extChartAt_symm_apply z₀ w.2 (by simp)]; simp [L]; rfl
  refine ⟨heq ▸ L.continuous.continuousAt.comp (continuousAt_extChartAt (I := IR) z₀), ?_⟩
  change ContDiffWithinAt ℝ ∞ ((fun z : TR ↦ z.2 (1 : ℝ)) ∘ (extChartAt IR z₀).symm) _ _
  simp only [Function.comp_def, hfun]; exact L.contDiff.contDiffWithinAt

/-! ### 1. Canonical Transformations and Non-Invertible Correspondences -/

section CanonicalTransformations

/-- **Symplectomorphism graph as a Lagrangian correspondence (`arXivV3.tex:260`)**: any
symplectic diffeomorphism `Φ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂` (`Φ^* ω₂ = ω₁`) defines an
`IsLagrangianCorrespondence` via its graph `x ↦ (x, Φ x)`. -/
theorem isLagrangianCorrespondence_graph {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] [TopologicalSpace M₁]
    [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    {ω₁ : SmoothTwoForm I₁ M₁} {ω₂ : SmoothTwoForm I₂ M₂} (hω₁ : ω₁.IsNondegenerate)
    (hω₂ : ω₂.IsNondegenerate) (Φ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    (hΦ : SmoothForm.mpullback Φ Φ.contMDiff ω₂ = ω₁) :
    IsLagrangianCorrespondence hω₁ hω₂ I₁ (fun x ↦ (x, Φ x)) :=
  (isLagrangianCorrespondence_iff_twistedProd hω₁ hω₂ I₁ (fun x ↦ (x, Φ x))).mpr
    ((hω₁.isLagrangianEmbedding_graph_iff hω₂ Φ).mpr hΦ)

/-- **Topological defect from a symplectomorphism (`arXivV3.tex:260`)**: a symplectomorphism
`Φ` with matching Hamiltonians `h₂ (Φ x₀) = h₁ x₀` produces an adapted potential realizing
`dS/dt₁₂ = 0`. -/
theorem exists_adapted_potential_symplectomorphism_defect {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] [TopologicalSpace M₁]
    [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [I₂.Boundaryless] [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    {ω₁ : SmoothTwoForm I₁ M₁} {ω₂ : SmoothTwoForm I₂ M₂} (hω₁ : ω₁.IsSymplectic)
    (hω₂ : ω₂.IsSymplectic) (Φ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    (hΦ : SmoothForm.mpullback Φ Φ.contMDiff ω₂ = ω₁) {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ}
    {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} {t₀ : ℝ} {x₀ : M₁}
    (hx₀_eq : (x₀, Φ x₀) = (γ₁ t₀, γ₂ t₀)) (hh_eq : h₂ (Φ x₀) = h₁ x₀)
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 2 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 2 γ₂)
    (hh₁ : ContMDiff I₁ 𝓘(ℝ) 1 h₁) (hh₂ : ContMDiff I₂ 𝓘(ℝ) 1 h₂) :
    ∃ (U_L : Opens (M₁ × M₂)) (hx₀ : (γ₁ t₀, γ₂ t₀) ∈ U_L)
      (Θ_L : SmoothForm (I₁.prod I₂) U_L ℝ 1),
      mextDerivₗ (I₁.prod I₂) 1 Θ_L = SmoothForm.mpullback (Subtype.val : U_L → M₁ × M₂)
        contMDiff_subtype_val (-(ω₁.twistedProd ω₂)) ∧ Θ_L.1 ⟨(γ₁ t₀, γ₂ t₀), hx₀⟩ = 0 ∧
      (∀ᶠ x in 𝓝 x₀, ∃ hx : (x, Φ x) ∈ U_L, Θ_L.1 ⟨(x, Φ x), hx⟩ = 0) ∧
      (∀ {T : ℝ}, 0 ≤ T → (∀ τ ∈ Icc 0 T, foldedCurve γ₁ γ₂ t₀ τ ∈ U_L) →
        (openOneFormSPairing Θ_L (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ T -
          (h₂ (γ₂ (t₀ + T)) - h₁ (γ₁ (t₀ - T))) = 0) →
        HasDerivAt (fun s ↦ openWorldlineAction Θ_L (foldedHamiltonian h₁ h₂)
          (foldedCurve γ₁ γ₂ s) 0 T) 0 t₀) ∧
      (∀ {u : Set ℝ} {bound : ℝ → ℝ}, u ∈ 𝓝 t₀ →
        (∀ s ∈ u, ∀ τ ∈ Ici (0 : ℝ), foldedCurve γ₁ γ₂ s τ ∈ U_L) →
        IntegrableOn (fun τ ↦ openWorldlineIntegrand Θ_L (foldedHamiltonian h₁ h₂)
          (foldedCurve γ₁ γ₂ t₀) τ) (Ici 0) →
        (∀ᵐ τ ∂volume.restrict (Ici 0), ∀ s ∈ u, ‖deriv (fun q ↦ openWorldlineIntegrand Θ_L
          (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ q) τ) s‖ ≤ bound τ) →
        IntegrableOn bound (Ici 0) → Tendsto (fun τ ↦ openOneFormSPairing Θ_L
          (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ τ -
          (h₂ (γ₂ (t₀ + τ)) - h₁ (γ₁ (t₀ - τ)))) atTop (𝓝 0) →
        HasDerivAt (fun s ↦ ∫ τ in Ici 0, openWorldlineIntegrand Θ_L (foldedHamiltonian h₁ h₂)
          (foldedCurve γ₁ γ₂ s) τ) 0 t₀) := by
  have hL := (isLagrangianCorrespondence_iff_twistedProd hω₁.isNondegenerate hω₂.isNondegenerate
    I₁ (fun x ↦ (x, Φ x))).1 (isLagrangianCorrespondence_graph hω₁.isNondegenerate
    hω₂.isNondegenerate Φ hΦ)
  have hh' : h₁ (γ₁ t₀) = h₂ (γ₂ t₀) := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hx₀_eq; rw [← h1, ← h2, hh_eq]
  exact exists_adapted_potential_hasDerivAt_defectAction_zero hω₁ hω₂
    (contMDiff_id.prodMk Φ.contMDiff) hL.isLagrangianMap hx₀_eq
    (hL.isImmersion.mfderiv_injective (by simp) x₀) hh' hγ₁ hγ₂ hh₁ hh₂

/-- **Topological defect from a Type 1 generating function (`arXivV3.tex:86, 149, 260`)**:
any smooth `F : ℝ × ℝ → ℝ` defines a Lagrangian correspondence `L_F` on `T^* ℝ × T^* ℝ` and,
whenever `h₂` and `h₁` match at `(L_F (x, x₂))`, an adapted potential realizing `dS/dt₁₂ = 0`. -/
theorem exists_adapted_potential_type1_defect {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {h₁ h₂ : TR → ℝ} {γ₁ γ₂ : ℝ → TR} {t₀ x x₂ : ℝ}
    (hx₀_eq : TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) F (x, x₂) =
      (γ₁ t₀, γ₂ t₀))
    (hh_eq : h₂ (TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) F (x, x₂)).2 =
      h₁ (TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) F (x, x₂)).1)
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IR 2 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IR 2 γ₂)
    (hh₁ : ContMDiff IR 𝓘(ℝ) 1 h₁) (hh₂ : ContMDiff IR 𝓘(ℝ) 1 h₂) :
    IsLagrangianCorrespondence
        (TauCeti.CotangentBundle.isSymplectic_symplecticForm
          (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate
        (TauCeti.CotangentBundle.isSymplectic_symplecticForm
          (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate
        (𝓘(ℝ).prod 𝓘(ℝ)) (TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) F) ∧
      ∃ (U_L : Opens TR2) (hx₀ : (γ₁ t₀, γ₂ t₀) ∈ U_L) (Θ_L : SmoothForm IR2 U_L ℝ 1),
        mextDerivₗ IR2 1 Θ_L = SmoothForm.mpullback (Subtype.val : U_L → TR2)
          contMDiff_subtype_val (-(SmoothTwoForm.twistedProd ωR ωR)) ∧
        Θ_L.1 ⟨(γ₁ t₀, γ₂ t₀), hx₀⟩ = 0 ∧
        (∀ᶠ q in 𝓝 (x, x₂), ∃ hq : TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) F
          q ∈ U_L, Θ_L.1 ⟨TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) F q, hq⟩ =
            0) ∧
        (∀ {T : ℝ}, 0 ≤ T → (∀ τ ∈ Icc 0 T, foldedCurve γ₁ γ₂ t₀ τ ∈ U_L) →
          (openOneFormSPairing Θ_L (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ T -
            (h₂ (γ₂ (t₀ + T)) - h₁ (γ₁ (t₀ - T))) = 0) →
          HasDerivAt (fun s ↦ openWorldlineAction Θ_L (foldedHamiltonian h₁ h₂)
            (foldedCurve γ₁ γ₂ s) 0 T) 0 t₀) ∧
        (∀ {u : Set ℝ} {bound : ℝ → ℝ}, u ∈ 𝓝 t₀ →
          (∀ s ∈ u, ∀ τ ∈ Ici (0 : ℝ), foldedCurve γ₁ γ₂ s τ ∈ U_L) →
          IntegrableOn (fun τ ↦ openWorldlineIntegrand Θ_L (foldedHamiltonian h₁ h₂)
            (foldedCurve γ₁ γ₂ t₀) τ) (Ici 0) →
          (∀ᵐ τ ∂volume.restrict (Ici 0), ∀ s ∈ u, ‖deriv (fun q ↦ openWorldlineIntegrand Θ_L
            (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ q) τ) s‖ ≤ bound τ) →
          IntegrableOn bound (Ici 0) → Tendsto (fun τ ↦ openOneFormSPairing Θ_L
            (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ τ -
            (h₂ (γ₂ (t₀ + τ)) - h₁ (γ₁ (t₀ - τ)))) atTop (𝓝 0) →
          HasDerivAt (fun s ↦ ∫ τ in Ici 0, openWorldlineIntegrand Θ_L (foldedHamiltonian h₁ h₂)
            (foldedCurve γ₁ γ₂ s) τ) 0 t₀) := by
  have hcorr : IsLagrangianCorrespondence isSymplectic_realCotangent.isNondegenerate
      isSymplectic_realCotangent.isNondegenerate (𝓘(ℝ).prod 𝓘(ℝ))
      (TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) F) :=
    (isLagrangianCorrespondence_def _ _ _ _).mpr
      (isLagrangianEmbedding_generatingCorrespondence_real hF)
  have hL := (isLagrangianCorrespondence_iff_twistedProd isSymplectic_realCotangent.isNondegenerate
    isSymplectic_realCotangent.isNondegenerate (𝓘(ℝ).prod 𝓘(ℝ)) _).1 hcorr
  have hh' : h₁ (γ₁ t₀) = h₂ (γ₂ t₀) := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hx₀_eq; rw [← h1, ← h2, hh_eq]
  exact ⟨hcorr, exists_adapted_potential_hasDerivAt_defectAction_zero isSymplectic_realCotangent
    isSymplectic_realCotangent hL.isImmersion.contMDiff hL.isLagrangianMap hx₀_eq
    (hL.isImmersion.mfderiv_injective (by simp) (x, x₂)) hh' hγ₁ hγ₂ hh₁ hh₂⟩

/-- **Non-invertible canonical transformation (`arXivV3.tex:150`)**: `Set.range
zeroMomentumLocusParam` (`L_0 = {p = p₂ = 0}`) is not the graph of any map `TR → TR`, hence
not the graph of a symplectomorphism. -/
theorem not_range_eq_graph_zeroMomentumLocusParam :
    ¬ ∃ f : TR → TR, Set.range zeroMomentumLocusParam = {p : TR2 | p.2 = f p.1} := by
  rintro ⟨f, hf⟩
  have h0 : realZeroSection 0 = f (realZeroSection 0) := by
    have hm : zeroMomentumLocusParam (0, 0) ∈ {p : TR2 | p.2 = f p.1} :=
      hf ▸ Set.mem_range_self (0, 0)
    simpa [zeroMomentumLocusParam_apply] using hm
  have h1 : realZeroSection 1 = f (realZeroSection 0) := by
    have hm : zeroMomentumLocusParam (0, 1) ∈ {p : TR2 | p.2 = f p.1} :=
      hf ▸ Set.mem_range_self (0, 1)
    simpa [zeroMomentumLocusParam_apply] using hm
  have hp := congrArg TotalSpace.proj (h0.trans h1.symm)
  rw [realZeroSection_proj, realZeroSection_proj] at hp
  exact zero_ne_one hp

end CanonicalTransformations

/-! ### 2. S-Duality in 4d `U(1)` Gauge Theory -/

section SDuality

/-- Complexified gauge coupling `τ = θ / (2π) + 4π i / g^2` (`arXivV3.tex:260`). -/
def sDualCoupling (θ g : ℝ) : ℂ :=
  ((θ / (2 * Real.pi) : ℝ) : ℂ) + Complex.I * ((4 * Real.pi / g ^ 2 : ℝ) : ℂ)

/-- Defining equation for `sDualCoupling`. -/
theorem sDualCoupling_def (θ g : ℝ) : sDualCoupling θ g =
    ((θ / (2 * Real.pi) : ℝ) : ℂ) + Complex.I * ((4 * Real.pi / g ^ 2 : ℝ) : ℂ) := (rfl)

/-- Evaluation of `sDualCoupling`. -/
theorem sDualCoupling_apply (θ g : ℝ) : sDualCoupling θ g =
    ((θ / (2 * Real.pi) : ℝ) : ℂ) + Complex.I * ((4 * Real.pi / g ^ 2 : ℝ) : ℂ) := (rfl)

/-- Real part of `sDualCoupling θ g` is `θ / (2π)`. -/
@[simp] theorem re_sDualCoupling (θ g : ℝ) : (sDualCoupling θ g).re = θ / (2 * Real.pi) := by
  rw [sDualCoupling_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Imaginary part of `sDualCoupling θ g` is `4π / g^2`. -/
@[simp] theorem im_sDualCoupling (θ g : ℝ) : (sDualCoupling θ g).im = 4 * Real.pi / g ^ 2 := by
  rw [sDualCoupling_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- For nonzero coupling `g`, `sDualCoupling θ g` lies in the upper half-plane (`0 < τ.im`). -/
theorem im_sDualCoupling_pos (θ : ℝ) {g : ℝ} (hg : g ≠ 0) : 0 < (sDualCoupling θ g).im := by
  rw [im_sDualCoupling]; positivity

/-- For nonzero coupling `g`, `sDualCoupling θ g ≠ 0`. -/
theorem sDualCoupling_ne_zero (θ : ℝ) {g : ℝ} (hg : g ≠ 0) : sDualCoupling θ g ≠ 0 :=
  ne_of_apply_ne Complex.im (by simpa using (im_sDualCoupling_pos θ hg).ne')

/-- S-duality inversion `τ ↦ -τ⁻¹` (`arXivV3.tex:260`). -/
def sDualInv (τ : ℂ) : ℂ := -τ⁻¹

/-- Defining equation for `sDualInv`. -/
theorem sDualInv_def (τ : ℂ) : sDualInv τ = -τ⁻¹ := (rfl)

/-- Evaluation of `sDualInv`. -/
@[simp] theorem sDualInv_apply (τ : ℂ) : sDualInv τ = -τ⁻¹ := (rfl)

/-- `sDualInv` is involutive on `ℂ \ {0}`. -/
theorem sDualInv_involutive {τ : ℂ} (hτ : τ ≠ 0) : sDualInv (sDualInv τ) = τ := by
  rw [sDualInv_def, sDualInv_def]
  field_simp [hτ]

/-- `sDualInv` preserves the upper half-plane `0 < τ.im`. -/
theorem im_sDualInv_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (sDualInv τ).im := by
  have hne : τ ≠ 0 := ne_of_apply_ne Complex.im (by simpa using hτ.ne')
  rw [sDualInv_def, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hτ (Complex.normSq_pos.mpr hne)

/-- At `θ = 0`, S-duality sends `g` to `4π / g` (`arXivV3.tex:260`). -/
theorem sDualInv_zero_theta {g : ℝ} (hg : g ≠ 0) :
    sDualInv (sDualCoupling 0 g) = sDualCoupling 0 (4 * Real.pi / g) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  apply Complex.ext
  · rw [sDualInv_def, Complex.neg_re, Complex.inv_re, re_sDualCoupling, zero_div, zero_div,
      neg_zero, re_sDualCoupling, zero_div]
  · rw [sDualInv_def, Complex.neg_im, Complex.inv_im, Complex.normSq_apply, re_sDualCoupling,
      im_sDualCoupling, im_sDualCoupling, zero_div, mul_zero, zero_add, neg_div, neg_neg]
    field_simp [hg, hpi]

/-- Exterior derivative identity `d(A ∧ d Ã) = dA ∧ dÃ` (`arXivV3.tex:262`). -/
theorem mextDerivₗ_wedge_mextDerivₗ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (A A_tilde : SmoothForm I M ℝ 1) :
    mextDerivₗ I (1 + 2) (SmoothForm.wedge A (mextDerivₗ I 1 A_tilde)) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (show (1 + 1) + (1 + 1) = 1 + 2 + 1 by omega)
        (SmoothForm.wedge (mextDerivₗ I 1 A) (mextDerivₗ I 1 A_tilde)) := by
  have h0 : mextDerivₗ I (1 + 1) (mextDerivₗ I 1 A_tilde) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) A_tilde
  rw [SmoothForm.mextDerivₗ_wedge A (mextDerivₗ I 1 A_tilde), h0, map_zero, map_zero, smul_zero,
    add_zero]

/-- On any compact oriented boundaryless 4-manifold, `∫_{M_4} dA ∧ dÃ = 0` (`arXivV3.tex:262`).
-/
theorem integralTopForm_wedge_mextDerivₗ_eq_zero {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [BoundarylessManifold I M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin 4)) (A A_tilde : SmoothForm I M ℝ 1) :
    TauCeti.integralTopForm o
      (SmoothForm.wedge (mextDerivₗ I 1 A) (mextDerivₗ I 1 A_tilde)).1 = 0 := by
  let φ : SmoothForm I M ℝ 3 := SmoothForm.wedge A (mextDerivₗ I 1 A_tilde)
  have hcast := congrArg Subtype.val (mextDerivₗ_wedge_mextDerivₗ A A_tilde)
  have htop : (SmoothForm.wedge (mextDerivₗ I 1 A) (mextDerivₗ I 1 A_tilde)).1 =
      TauCeti.mextDeriv φ.1 := by
    rw [← mextDerivₗ_apply I 3 φ]
    ext x v
    have hv := congrArg (fun η : RoughForm I M ℝ 4 ↦ η x v) hcast
    rw [SmoothForm.cast_apply] at hv
    exact hv.symm
  rw [htop]
  exact TauCeti.integralTopForm_mextDeriv_eq_zero o (φ.isSmoothForm.of_le (by simp))
    (isClosed_tsupport _).isCompact

/-- Type 1 generating function `F(x, x₂) = x * x₂` for the reduced 1-mode `U(1)` S-duality
canonical transformation on `T^* ℝ` (`arXivV3.tex:262`). -/
def sDualMaxwellGenerating (q : ℝ × ℝ) : ℝ := q.1 * q.2

/-- Defining equation for `sDualMaxwellGenerating`. -/
theorem sDualMaxwellGenerating_def :
    sDualMaxwellGenerating = fun q : ℝ × ℝ ↦ q.1 * q.2 := (rfl)

/-- Evaluation of `sDualMaxwellGenerating`. -/
@[simp] theorem sDualMaxwellGenerating_apply (x x₂ : ℝ) :
    sDualMaxwellGenerating (x, x₂) = x * x₂ := (rfl)

/-- Smoothness of `sDualMaxwellGenerating`. -/
theorem contDiff_sDualMaxwellGenerating : ContDiff ℝ ∞ sDualMaxwellGenerating :=
  contDiff_fst.mul contDiff_snd

/-- Reduced 1-mode Maxwell Hamiltonian `H_κ(x, p) = (κ⁻¹ * p^2 + κ * x^2) / 2` on `T^* ℝ`. -/
def sDualMaxwellHamiltonian (κ : ℝ) (z : TR) : ℝ :=
  (κ⁻¹ * (z.2 (1 : ℝ)) ^ 2 + κ * z.proj ^ 2) / 2

/-- Defining equation for `sDualMaxwellHamiltonian`. -/
theorem sDualMaxwellHamiltonian_def (κ : ℝ) : sDualMaxwellHamiltonian κ =
    fun z : TR ↦ (κ⁻¹ * (z.2 (1 : ℝ)) ^ 2 + κ * z.proj ^ 2) / 2 := (rfl)

/-- Evaluation of `sDualMaxwellHamiltonian`. -/
@[simp] theorem sDualMaxwellHamiltonian_apply (κ : ℝ) (z : TR) :
    sDualMaxwellHamiltonian κ z = (κ⁻¹ * (z.2 (1 : ℝ)) ^ 2 + κ * z.proj ^ 2) / 2 := (rfl)

/-- Smoothness of `sDualMaxwellHamiltonian κ` on `T^* ℝ`. -/
theorem contMDiff_sDualMaxwellHamiltonian (κ : ℝ) :
    ContMDiff IR 𝓘(ℝ) ∞ (sDualMaxwellHamiltonian κ) := by
  have hf : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (κ⁻¹ * q.2 ^ 2 + κ * q.1 ^ 2) / 2) :=
    ((contDiff_const.mul (contDiff_snd.pow 2)).add
      (contDiff_const.mul (contDiff_fst.pow 2))).div_const 2
  have hq : ContMDiff IR (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (fun z : TR ↦ (z.proj, z.2 (1 : ℝ))) :=
    (contMDiff_proj _).prodMk contMDiff_cotangentEvalOne
  exact (contMDiff_prod_of_contDiff hf).comp hq

/-- First-component momentum along `L_{x * x₂}` is `p = x₂`. -/
theorem generatingCorrespondence_sDualMaxwell_fst_snd_one (x x₂ : ℝ) :
    (TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) sDualMaxwellGenerating
      (x, x₂)).1.2 (1 : ℝ) = x₂ := by
  rw [generatingCorrespondence_real_fst_snd_one]
  simp

/-- Second-component momentum along `L_{x * x₂}` is `p₂ = -x`. -/
theorem generatingCorrespondence_sDualMaxwell_snd_snd_one (x x₂ : ℝ) :
    (TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) sDualMaxwellGenerating
      (x, x₂)).2.2 (1 : ℝ) = -x := by
  rw [generatingCorrespondence_real_snd_snd_one]
  simp

/-- Characterization of `L_{x * x₂}`: `p = x₂` and `p₂ = -x`. -/
theorem mem_range_sDualMaxwellGenerating_iff (z : TR2) :
    z ∈ Set.range (TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ)
      sDualMaxwellGenerating) ↔ z.1.2 (1 : ℝ) = z.2.proj ∧ z.2.2 (1 : ℝ) = -z.1.proj := by
  rw [mem_range_generatingCorrespondence_iff]
  have h1 : deriv (fun u ↦ sDualMaxwellGenerating (u, z.2.proj)) z.1.proj = z.2.proj := by simp
  have h2 : deriv (fun v ↦ sDualMaxwellGenerating (z.1.proj, v)) z.2.proj = z.1.proj := by simp
  rw [h1, h2]

/-- **S-duality Hamiltonian matching (`arXivV3.tex:260-264`)**: along `L_{x * x₂}`,
`H_{κ⁻¹}(x₂, p₂) = H_κ(x, p)` for `κ ≠ 0`. -/
theorem sDualMaxwellHamiltonian_inv_eq (κ : ℝ) (hκ : κ ≠ 0) (x x₂ : ℝ) :
    sDualMaxwellHamiltonian κ⁻¹ (TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ)
        sDualMaxwellGenerating (x, x₂)).2 =
      sDualMaxwellHamiltonian κ (TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ)
        sDualMaxwellGenerating (x, x₂)).1 := by
  rw [sDualMaxwellHamiltonian_apply, sDualMaxwellHamiltonian_apply,
    generatingCorrespondence_sDualMaxwell_snd_snd_one,
    generatingCorrespondence_sDualMaxwell_fst_snd_one,
    TauCeti.CotangentBundle.generatingCorrespondence_apply,
    TauCeti.CotangentBundle.proj_generatingTarget,
    TauCeti.CotangentBundle.proj_generatingSource]
  field_simp [hκ]
  ring

/-- Concrete 1-mode S-duality topological defect on `T^* ℝ` between `H_κ` and `H_{κ⁻¹}`. -/
theorem exists_adapted_potential_sDualMaxwell_defect (κ : ℝ) (hκ : κ ≠ 0) {γ₁ γ₂ : ℝ → TR}
    {t₀ x x₂ : ℝ}
    (hx₀_eq : TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) sDualMaxwellGenerating
      (x, x₂) = (γ₁ t₀, γ₂ t₀))
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IR 2 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IR 2 γ₂) :
    IsLagrangianCorrespondence
        (TauCeti.CotangentBundle.isSymplectic_symplecticForm
          (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate
        (TauCeti.CotangentBundle.isSymplectic_symplecticForm
          (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate
        (𝓘(ℝ).prod 𝓘(ℝ)) (TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ)
          sDualMaxwellGenerating) ∧
      ∃ (U_L : Opens TR2) (hx₀ : (γ₁ t₀, γ₂ t₀) ∈ U_L) (Θ_L : SmoothForm IR2 U_L ℝ 1),
        mextDerivₗ IR2 1 Θ_L = SmoothForm.mpullback (Subtype.val : U_L → TR2)
          contMDiff_subtype_val (-(SmoothTwoForm.twistedProd ωR ωR)) ∧
        Θ_L.1 ⟨(γ₁ t₀, γ₂ t₀), hx₀⟩ = 0 ∧
        (∀ᶠ q in 𝓝 (x, x₂), ∃ hq : TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ)
          sDualMaxwellGenerating q ∈ U_L, Θ_L.1 ⟨TauCeti.CotangentBundle.generatingCorrespondence
          𝓘(ℝ) 𝓘(ℝ) sDualMaxwellGenerating q, hq⟩ = 0) ∧
        (∀ {T : ℝ}, 0 ≤ T → (∀ τ ∈ Icc 0 T, foldedCurve γ₁ γ₂ t₀ τ ∈ U_L) →
          (openOneFormSPairing Θ_L (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ T -
            (sDualMaxwellHamiltonian κ⁻¹ (γ₂ (t₀ + T)) -
              sDualMaxwellHamiltonian κ (γ₁ (t₀ - T))) = 0) →
          HasDerivAt (fun s ↦ openWorldlineAction Θ_L
            (foldedHamiltonian (sDualMaxwellHamiltonian κ) (sDualMaxwellHamiltonian κ⁻¹))
            (foldedCurve γ₁ γ₂ s) 0 T) 0 t₀) ∧
        (∀ {u : Set ℝ} {bound : ℝ → ℝ}, u ∈ 𝓝 t₀ →
          (∀ s ∈ u, ∀ τ ∈ Ici (0 : ℝ), foldedCurve γ₁ γ₂ s τ ∈ U_L) →
          IntegrableOn (fun τ ↦ openWorldlineIntegrand Θ_L
            (foldedHamiltonian (sDualMaxwellHamiltonian κ) (sDualMaxwellHamiltonian κ⁻¹))
            (foldedCurve γ₁ γ₂ t₀) τ) (Ici 0) →
          (∀ᵐ τ ∂volume.restrict (Ici 0), ∀ s ∈ u, ‖deriv (fun q ↦ openWorldlineIntegrand Θ_L
            (foldedHamiltonian (sDualMaxwellHamiltonian κ) (sDualMaxwellHamiltonian κ⁻¹))
            (foldedCurve γ₁ γ₂ q) τ) s‖ ≤ bound τ) →
          IntegrableOn bound (Ici 0) → Tendsto (fun τ ↦ openOneFormSPairing Θ_L
            (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ τ -
            (sDualMaxwellHamiltonian κ⁻¹ (γ₂ (t₀ + τ)) -
              sDualMaxwellHamiltonian κ (γ₁ (t₀ - τ)))) atTop (𝓝 0) →
          HasDerivAt (fun s ↦ ∫ τ in Ici 0, openWorldlineIntegrand Θ_L
            (foldedHamiltonian (sDualMaxwellHamiltonian κ) (sDualMaxwellHamiltonian κ⁻¹))
            (foldedCurve γ₁ γ₂ s) τ) 0 t₀) :=
  exists_adapted_potential_type1_defect contDiff_sDualMaxwellGenerating hx₀_eq
    (sDualMaxwellHamiltonian_inv_eq κ hκ x x₂) hγ₁ hγ₂
    ((contMDiff_sDualMaxwellHamiltonian κ).of_le (by simp))
    ((contMDiff_sDualMaxwellHamiltonian κ⁻¹).of_le (by simp))

end SDuality

/-! ### 3. Time-Dependent Defect Action Boundary Reduction -/

section TimeDependentBoundaryReduction

/-- **Boundary reduction of `S^D₁₂` on a connected correspondence (`arXivV3.tex:274`)**:
if `y ↦ S_D (ι y) t₁₂` has zero differential everywhere along a preconnected manifold `L`, then
`S_D (ι x) t₁₂ = S_D (ι y) t₁₂` for all `x, y : L`. -/
theorem eq_on_range_of_mfderiv_zero_preconnected {E₁ H₁ M₁ E₂ H₂ M₂ EL HL L : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL]
    {K : ModelWithCorners ℝ EL HL} [TopologicalSpace L] [ChartedSpace HL L] [IsManifold K 1 L]
    [PreconnectedSpace L] {ι : L → M₁ × M₂} (hι : ContMDiff K (I₁.prod I₂) 1 ι)
    {S_D : (M₁ × M₂) → ℝ → ℝ} {t₁₂ : ℝ}
    (hS : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 1 (fun p ↦ S_D p t₁₂))
    (hstat : ∀ x : L, ∀ v : TangentSpace K x,
      mvfderiv K (fun y ↦ S_D (ι y) t₁₂) x v = 0) (x y : L) :
    S_D (ι x) t₁₂ = S_D (ι y) t₁₂ := by
  have hf : MDifferentiable K 𝓘(ℝ) (fun z ↦ S_D (ι z) t₁₂) :=
    (hS.mdifferentiable one_ne_zero).comp (hι.mdifferentiable one_ne_zero)
  have hzero : ∀ z : L, mfderiv K 𝓘(ℝ) (fun w ↦ S_D (ι w) t₁₂) z = 0 := fun z ↦
    ContinuousLinearMap.ext fun v ↦
      (mvfderiv_apply_eq_mfderiv_apply (I := K) (fun w ↦ S_D (ι w) t₁₂) z v).symm.trans
        (hstat z v)
  exact hf.apply_eq_of_mfderiv_eq_zero hzero x y

/-- Alias of `eq_on_range_of_mfderiv_zero_preconnected` emphasizing boundary constancy in
time-dependent defect actions. -/
theorem sDefect_time_indep_of_stationary_variation {E₁ H₁ M₁ E₂ H₂ M₂ EL HL L : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL]
    {K : ModelWithCorners ℝ EL HL} [TopologicalSpace L] [ChartedSpace HL L] [IsManifold K 1 L]
    [PreconnectedSpace L] {ι : L → M₁ × M₂} (hι : ContMDiff K (I₁.prod I₂) 1 ι)
    {S_D : (M₁ × M₂) → ℝ → ℝ} {t₁₂ : ℝ}
    (hS : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 1 (fun p ↦ S_D p t₁₂))
    (hstat : ∀ x : L, ∀ v : TangentSpace K x,
      mvfderiv K (fun y ↦ S_D (ι y) t₁₂) x v = 0) (x y : L) :
    S_D (ι x) t₁₂ = S_D (ι y) t₁₂ :=
  eq_on_range_of_mfderiv_zero_preconnected hι hS hstat x y

/-- **Variational derivation of `d(S_D ∘ ι) = 0` (`arXivV3.tex:274`)**: on a boundaryless
manifold `L`, if every smooth curve `c : ℝ → L` with `c 0 = x₀` gives stationary boundary
variation `HasDerivAt (fun ε ↦ S_D (ι (c ε)) t₁₂) 0 0`, then `mfderiv` of `y ↦ S_D (ι y) t₁₂`
vanishes at `x₀`. -/
theorem mfderiv_comp_eq_zero_of_hasDerivAt_curves {E₁ H₁ M₁ E₂ H₂ M₂ EL HL L : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL]
    {K : ModelWithCorners ℝ EL HL} [K.Boundaryless] [TopologicalSpace L] [ChartedSpace HL L]
    [IsManifold K 1 L] {ι : L → M₁ × M₂} (hι : ContMDiff K (I₁.prod I₂) 1 ι)
    {S_D : (M₁ × M₂) → ℝ → ℝ} {t₁₂ : ℝ}
    (hS : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 1 (fun p ↦ S_D p t₁₂)) {x₀ : L}
    (hvar : ∀ c : ℝ → L, ContMDiff 𝓘(ℝ) K 1 c → c 0 = x₀ →
      HasDerivAt (fun ε ↦ S_D (ι (c ε)) t₁₂) 0 0) :
    mfderiv K 𝓘(ℝ) (fun y ↦ S_D (ι y) t₁₂) x₀ = 0 := by
  let f : L → ℝ := fun y ↦ S_D (ι y) t₁₂
  have hf : MDifferentiableAt K 𝓘(ℝ) f x₀ :=
    ((hS.mdifferentiable one_ne_zero).comp (hι.mdifferentiable one_ne_zero)) x₀
  apply ContinuousLinearMap.ext; intro v
  let vE : EL := v
  by_cases hv : vE = 0
  · have hv0 : v = 0 := hv; rw [hv0, map_zero, zero_apply]
  · have hmem : (extChartAt K x₀).target ∈ 𝓝 (extChartAt K x₀ x₀) :=
      (isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
    let δ : ℝ := r / ‖vE‖
    have hδ : 0 < δ := div_pos hr (norm_pos_iff.mpr hv)
    let u : ℝ → ℝ := fun ε ↦ ε / (1 + (ε / δ) ^ 2)
    let φ : ℝ → EL := fun ε ↦ extChartAt K x₀ x₀ + u ε • vE
    have hφ_mem : ∀ ε : ℝ, φ ε ∈ (extChartAt K x₀).target := fun ε ↦ by
      refine hball (Metric.mem_ball.mpr ?_)
      rw [dist_eq_norm]
      dsimp only [φ]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hden : 0 < 1 + (ε / δ) ^ 2 := by positivity
      have hq : 2 * |ε| ≤ δ * (1 + (ε / δ) ^ 2) := by
        have h1 : 2 * |ε / δ| ≤ 1 + (ε / δ) ^ 2 := by
          nlinarith [sq_abs (ε / δ), sq_nonneg (1 - |ε / δ|)]
        have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
        rw [← mul_assoc, mul_comm δ 2, mul_assoc, abs_div, abs_of_pos hδ,
          mul_div_cancel₀ _ hδ.ne'] at h2
        exact h2
      have habs : |u ε| ≤ δ / 2 := by
        dsimp only [u]
        rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden two_pos]
        linarith
      calc |u ε| * ‖vE‖ ≤ (δ / 2) * ‖vE‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
        _ = r / 2 := by dsimp [δ]; field_simp [norm_ne_zero_iff.mpr hv]
        _ < r := half_lt_self hr
    let c : ℝ → L := fun ε ↦ (extChartAt K x₀).symm (φ ε)
    have hu_cd : ContDiff ℝ ∞ u :=
      contDiff_id.div (contDiff_const.add ((contDiff_id.div_const δ).pow 2)) fun _ ↦ by positivity
    have hφ_cd : ContDiff ℝ ∞ φ := contDiff_const.add (hu_cd.smul contDiff_const)
    have hc_cd : ContMDiff 𝓘(ℝ) K 1 c := fun ε ↦ by
      have hsymm_at : ContMDiffAt 𝓘(ℝ, EL) K 1 (extChartAt K x₀).symm (φ ε) :=
        (contMDiffOn_extChartAt_symm (n := 1) x₀ (φ ε) (hφ_mem ε)).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds (hφ_mem ε))
      exact hsymm_at.comp ε ((hφ_cd.contMDiff.contMDiffAt).of_le (by simp))
    have hφ0_eq : φ 0 = extChartAt K x₀ x₀ := by simp [φ, u]
    have hc0 : c 0 = x₀ := by
      dsimp only [c]; rw [hφ0_eq, (extChartAt K x₀).left_inv (mem_extChartAt_source x₀)]
    have hden0 : HasDerivAt (fun ε : ℝ ↦ 1 + (ε / δ) ^ 2) 0 0 := by
      have h1 : HasDerivAt (fun ε : ℝ ↦ ε / δ) (1 / δ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).div_const δ
      have h2 := (h1.pow 2).const_add 1
      simpa using h2
    have hu0 : HasDerivAt u 1 0 := by
      have hdiv : HasDerivAt (fun ε : ℝ ↦ ε / (1 + (ε / δ) ^ 2))
          ((1 * (1 + (0 / δ) ^ 2) - 0 * 0) / (1 + (0 / δ) ^ 2) ^ 2) 0 :=
        (hasDerivAt_id (0 : ℝ)).div hden0 (by norm_num)
      have hdiv' : HasDerivAt u 1 0 := by
        convert hdiv using 1
        norm_num
      exact hdiv'
    have hφ0 : HasDerivAt φ vE 0 := by
      simpa [φ, one_smul] using (hu0.smul_const vE).const_add (extChartAt K x₀ x₀)
    have hsymm_cd : ContMDiffAt 𝓘(ℝ, EL) K 1 (extChartAt K x₀).symm (extChartAt K x₀ x₀) :=
      (contMDiffOn_extChartAt_symm (n := 1) x₀ (extChartAt K x₀ x₀)
        (mem_extChartAt_target x₀)).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
    have hsymm_mf : HasMFDerivAt 𝓘(ℝ, EL) K (extChartAt K x₀).symm (φ 0)
        (ContinuousLinearMap.id ℝ EL) := by
      rw [hφ0_eq]
      have hm := (hsymm_cd.mdifferentiableAt one_ne_zero).hasMFDerivAt
      have hid := mfderivWithin_range_extChartAt_symm (I := K) (x := x₀)
      rw [ModelWithCorners.range_eq_univ K, mfderivWithin_univ] at hid
      exact hid ▸ hm
    have hφ_mf : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, EL) φ 0 (ContinuousLinearMap.toSpanSingleton ℝ vE) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr hφ0.hasFDerivAt
    have hc_deriv : HasMFDerivAt 𝓘(ℝ) K c 0 (ContinuousLinearMap.toSpanSingleton ℝ vE) :=
      (hsymm_mf.comp 0 hφ_mf).congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hcomp : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (f ∘ c) 0
        ((mfderiv K 𝓘(ℝ) f x₀).comp (ContinuousLinearMap.toSpanSingleton ℝ vE)) :=
      ((hc0 ▸ hf.hasMFDerivAt).comp 0 hc_deriv).congr_mfderiv
        (ContinuousLinearMap.ext fun _ ↦ by rw [hc0])
    have hlin : (mfderiv K 𝓘(ℝ) f x₀).comp (ContinuousLinearMap.toSpanSingleton ℝ vE) =
        ContinuousLinearMap.toSpanSingleton ℝ (mfderiv K 𝓘(ℝ) f x₀ v) :=
      ContinuousLinearMap.ext fun r ↦
        (congrArg (mfderiv K 𝓘(ℝ) f x₀) (ContinuousLinearMap.toSpanSingleton_apply ℝ vE r)).trans
          ((map_smul (mfderiv K 𝓘(ℝ) f x₀) r v).trans
            (ContinuousLinearMap.toSpanSingleton_apply ℝ (mfderiv K 𝓘(ℝ) f x₀ v) r).symm)
    have hder : HasDerivAt (fun ε ↦ f (c ε)) (mfderiv K 𝓘(ℝ) f x₀ v) 0 :=
      hasDerivAt_iff_hasFDerivAt.mpr (hlin ▸ hasMFDerivAt_iff_hasFDerivAt.mp hcomp)
    exact hder.unique (hvar c hc_cd hc0)

/-- On a connected boundaryless manifold `L`, if every smooth curve variation vanishes,
`S_D (ι x) t₁₂` is constant along `L`. -/
theorem sDefect_time_indep_of_curve_stationary_variation {E₁ H₁ M₁ E₂ H₂ M₂ EL HL L : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL]
    {K : ModelWithCorners ℝ EL HL} [K.Boundaryless] [TopologicalSpace L] [ChartedSpace HL L]
    [IsManifold K 1 L] [PreconnectedSpace L] {ι : L → M₁ × M₂}
    (hι : ContMDiff K (I₁.prod I₂) 1 ι) {S_D : (M₁ × M₂) → ℝ → ℝ} {t₁₂ : ℝ}
    (hS : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 1 (fun p ↦ S_D p t₁₂))
    (hvar : ∀ (x₀ : L) (c : ℝ → L), ContMDiff 𝓘(ℝ) K 1 c → c 0 = x₀ →
      HasDerivAt (fun ε ↦ S_D (ι (c ε)) t₁₂) 0 0) (x y : L) :
    S_D (ι x) t₁₂ = S_D (ι y) t₁₂ :=
  eq_on_range_of_mfderiv_zero_preconnected hι hS (fun x₀ v ↦ by
    rw [mvfderiv_apply_eq_mfderiv_apply,
      mfderiv_comp_eq_zero_of_hasDerivAt_curves hι hS (hvar x₀)]; rfl) x y

end TimeDependentBoundaryReduction

end

end Papers.arxiv_2301_04143
