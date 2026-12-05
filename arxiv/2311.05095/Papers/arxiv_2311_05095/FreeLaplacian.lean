module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Fischbacher, Fritz Gesztesy,
   Roger Nichols, "A Bessel Analog of the Riesz Composition Formula", arXiv:2311.05095,
   https://arxiv.org/abs/2311.05095. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.WholeSpaceSchrodinger.EssentialSpectrum
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2311_05095.Convolution

import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TemperedDistribution.LaplacianResolvent
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.Sobolev.BesselPotential.Basic

/-!
# The Self-Adjoint Free Laplacian $H_0 = -\Delta$ and Its Spectrum

This module formalizes the self-adjoint realization $H_0 = -\Delta$ on $L^2(\mathbb{R}^n)$ with
Sobolev domain $W^{2,2}(\mathbb{R}^n) = H^2(\mathbb{R}^n)$, its purely absolutely continuous
spectrum $\sigma(H_0) = \sigma_{\mathrm{ac}}(H_0) = [0, \infty)$ with
$\sigma_{\mathrm{sc}}(H_0) = \sigma_p(H_0) = \emptyset$, and its spectral PVM.

## Main declarations

* Free Laplacian `freeLaplacianOp`: Fourier-conjugation definition, self-adjointness,
  `freeLaplacianOp_eq_freeSchrodingerPMap_zero`, `freeLaplacianOp_eq_freeLaplacianNegPow_neg_one`,
  Sobolev domain characterizations (`mem_freeLaplacianOp_domain_iff`,
  `mem_freeLaplacianOp_domain_iff_wkp`), and distributional/weak-Laplacian action
  (`freeLaplacianOp_toTemperedDistribution_apply`, `freeLaplacianOp_of_wkp`).
* Spectrum and Lebesgue decomposition of $H_0$: `spectrum_freeLaplacianOp`,
  `pointSpectrum_freeLaplacianOp`, `realSpectralPVM_freeLaplacianOp`,
  `isPurelyAbsolutelyContinuousOn_freeLaplacianOp`,
  `absolutelyContinuousSubspace_freeLaplacianOp`, `singularContinuousSubspace_freeLaplacianOp`,
  `purePointSubspace_freeLaplacianOp`, `pvmACSpectrum_freeLaplacianOp`,
  `pvmSCSpectrum_freeLaplacianOp`.

## Source correspondence

All references are to `main.tex` (`arXiv:2311.05095v1`):

* Section 2, eq. `(2.1)` (lines 450–453): `freeLaplacianOp`, `isSelfAdjoint_freeLaplacianOp`,
  `mem_freeLaplacianOp_domain_iff`, `mem_freeLaplacianOp_domain_iff_wkp`,
  `freeLaplacianOp_toTemperedDistribution_apply`, `freeLaplacianOp_of_wkp`.
* Section 2, eq. `(2.2)` (lines 454–456): `spectrum_freeLaplacianOp`,
  `pointSpectrum_freeLaplacianOp`, `pvmACSpectrum_freeLaplacianOp`,
  `pvmSCSpectrum_freeLaplacianOp`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ENNReal FourierTransform Laplacian LinearPMap Real SchwartzMap

namespace Papers.arxiv_2311_05095

/-! ### 1. Self-Adjoint Free Laplacian $H_0 = -\Delta$ on $W^{2,2}(\mathbb{R}^n)$ -/

section FreeLaplacian

private lemma unitaryConj_trans {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (V : H₂ ≃ₗᵢ[ℂ] H₃) (T : H₁ →ₗ.[ℂ] H₁) :
    LinearPMap.unitaryConj (U.trans V) T =
      LinearPMap.unitaryConj V (LinearPMap.unitaryConj U T) := by
  have hsymm : (U.trans V).symm = V.symm.trans U.symm := LinearIsometryEquiv.ext fun _ ↦ rfl
  have hdom : (LinearPMap.unitaryConj (U.trans V) T).domain =
      (LinearPMap.unitaryConj V (LinearPMap.unitaryConj U T)).domain := by
    ext x
    simp only [LinearPMap.mem_unitaryConj_domain_iff, hsymm, LinearIsometryEquiv.trans_apply]
  refine LinearPMap.ext hdom fun x hx₁ hx₂ ↦ ?_
  simp only [LinearPMap.unitaryConj_apply, LinearIsometryEquiv.trans_apply]
  rfl

/-- The maximal self-adjoint realization `H₀ = -Δ` on `L²(ℝⁿ)` (`EuclideanSpace ℝ (Fin n)`),
defined by inverse Bochner–Plancherel conjugation of multiplication by `‖ξ‖²`. -/
def freeLaplacianOp (n : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  LinearPMap.unitaryConj
    (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
    (MeasureTheory.mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2))

/-- Definitional unfolding of `freeLaplacianOp`. -/
theorem freeLaplacianOp_def (n : ℕ) :
    freeLaplacianOp n =
      LinearPMap.unitaryConj
        (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
        (MeasureTheory.mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin n)))
          (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2)) :=
  rfl

/-- `freeLaplacianOp n` coincides with `freeLaplacianNegPow n (-1)`. -/
theorem freeLaplacianOp_eq_freeLaplacianNegPow_neg_one (n : ℕ) :
    freeLaplacianOp n = freeLaplacianNegPow n (-1) := by
  rw [freeLaplacianOp_def, freeLaplacianNegPow_def]
  congr 1
  have hdom : (MeasureTheory.mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2)).domain =
      (MeasureTheory.l2MultOp (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (laplacianNegPowSymbol n (-1))).domain := by
    ext f
    simp only [MeasureTheory.mem_mulRealLp_domain_iff, MeasureTheory.l2MultOp_domain,
      MeasureTheory.mem_l2MultOpDomain_iff, laplacianNegPowSymbol_neg_one]
  refine LinearPMap.ext hdom fun f hf₁ hf₂ ↦ ?_
  apply Lp.ext
  filter_upwards [MeasureTheory.coeFn_mulRealLp_apply volume
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) ⟨f, hf₁⟩,
    MeasureTheory.l2MultOp_apply_ae volume (laplacianNegPowSymbol n (-1)) ⟨f, hf₂⟩]
    with ξ h1 h2
  rw [h1, h2, laplacianNegPowSymbol_neg_one]

/-- `freeLaplacianOp n` coincides with `TauCeti.freeSchrodingerPMap 0` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem freeLaplacianOp_eq_freeSchrodingerPMap_zero (n : ℕ) :
    freeLaplacianOp n = TauCeti.freeSchrodingerPMap (E := EuclideanSpace ℝ (Fin n)) 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc : c ≠ 0 := by positivity
  let U₁ : Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) :=
    MeasureTheory.Lp.fourierTransformₗᵢ E ℂ
  let D : Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) :=
    MeasureTheory.Lp.dilateLinearIsometryEquiv E ℂ c hc
  have hF : MeasureTheory.Lp.bochnerPlancherelEquiv E ℂ = U₁.trans D :=
    MeasureTheory.Lp.bochnerPlancherelEquiv_def
  have hsymm : (MeasureTheory.Lp.bochnerPlancherelEquiv E ℂ).symm = D.symm.trans U₁.symm := by
    rw [hF]; exact LinearIsometryEquiv.ext fun _ ↦ rfl
  have hconj : LinearPMap.unitaryConj D.symm
      (MeasureTheory.mulRealLp volume (fun ξ : E ↦ ‖ξ‖ ^ 2)) =
      MeasureTheory.mulRealLp volume (fun η : E ↦ (2 * Real.pi) ^ 2 * ‖η‖ ^ 2 + 0) := by
    have hD_symm : D.symm = MeasureTheory.Lp.dilateLinearIsometryEquiv E ℂ (2 * Real.pi)
        (by positivity) := by
      dsimp only [D, c]
      rw [MeasureTheory.Lp.dilateLinearIsometryEquiv_symm]
      simp only [inv_inv]
    have hqmp_2pi : QuasiMeasurePreserving (fun x : E ↦ (2 * Real.pi) • x) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (by positivity)
    have hae_D (g : Lp ℂ 2 (volume : Measure E)) :
        (fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (D g : E → ℂ) ξ) =ᵐ[volume]
          fun ξ : E ↦ (|c| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) •
            ((2 * Real.pi) ^ 2 * ((‖c • ξ‖ ^ 2 : ℝ) : ℂ) * g (c • ξ)) := by
      filter_upwards [MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv c hc g] with ξ hξ
      rw [hξ, Complex.real_smul]
      have hnorm : ‖c • ξ‖ ^ 2 = c ^ 2 * ‖ξ‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ c), mul_pow]
      have hpi : (2 * Real.pi) ^ 2 * c ^ 2 = 1 := by
        dsimp only [c]; field_simp [Real.pi_ne_zero]
      calc ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (((|c| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * g (c • ξ))
          = ((|c| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
              (((2 * Real.pi) ^ 2 * c ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) * g (c • ξ) := by
              rw [hpi, Complex.ofReal_one]; ring
        _ = ((|c| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
              ((2 * Real.pi) ^ 2 * ((‖c • ξ‖ ^ 2 : ℝ) : ℂ) * g (c • ξ)) := by
              rw [hnorm]; push_cast; ring
    have hdom : (LinearPMap.unitaryConj D.symm
        (MeasureTheory.mulRealLp volume (fun ξ : E ↦ ‖ξ‖ ^ 2))).domain =
        (MeasureTheory.mulRealLp volume
          (fun η : E ↦ (2 * Real.pi) ^ 2 * ‖η‖ ^ 2 + 0)).domain := by
      ext g
      rw [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
        MeasureTheory.mem_mulRealLp_domain_iff, MeasureTheory.mem_mulRealLp_domain_iff]
      have hmem_iff : MemLp (fun ξ : E ↦ (|c| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) •
            ((2 * Real.pi) ^ 2 * ((‖c • ξ‖ ^ 2 : ℝ) : ℂ) * g (c • ξ))) 2 volume ↔
          MemLp (fun η : E ↦ ((2 * Real.pi) ^ 2 * ‖η‖ ^ 2 + 0 : ℝ) * g η) 2 volume := by
        constructor
        · intro hL
          have hdil := MeasureTheory.MemLp.unitaryDilate hL (by positivity : (2 * Real.pi) ≠ 0)
          refine hdil.ae_eq (.of_forall fun η ↦ ?_)
          have hc2pi : c • (2 * Real.pi) • η = η := by
            rw [smul_smul,
              show c * (2 * Real.pi) = 1 by dsimp only [c]; field_simp [Real.pi_ne_zero],
              one_smul]
          have hinv_k : |2 * Real.pi| ^ ((Module.finrank ℝ E : ℝ) / 2) *
              (|c| ^ ((Module.finrank ℝ E : ℝ) / 2)) = 1 := by
            dsimp only [c]
            rw [abs_of_pos (by positivity), abs_of_pos (inv_pos.mpr (by positivity)),
              Real.inv_rpow (by positivity), mul_inv_cancel₀ (by positivity)]
          rw [hc2pi, smul_smul, hinv_k, one_smul]
          simp only [add_zero]; push_cast; ring
        · intro hR
          have hR' : MemLp (fun η : E ↦ (2 * Real.pi) ^ 2 * ((‖η‖ ^ 2 : ℝ) : ℂ) * g η)
              2 volume :=
            hR.ae_eq (.of_forall fun η ↦ by simp only [add_zero]; push_cast; ring)
          exact MeasureTheory.MemLp.unitaryDilate hR' hc
      exact (memLp_congr_ae (hae_D g)).trans hmem_iff
    refine LinearPMap.ext hdom fun g hg₁ hg₂ ↦ ?_
    have hg₁' :
        D g ∈ (MeasureTheory.mulRealLp (volume : Measure E) (fun ξ : E ↦ ‖ξ‖ ^ 2)).domain := by
      simpa [LinearPMap.mem_unitaryConj_domain_iff] using hg₁
    have happly : LinearPMap.unitaryConj D.symm
        (MeasureTheory.mulRealLp (volume : Measure E) (fun ξ : E ↦ ‖ξ‖ ^ 2)) ⟨g, hg₁⟩ =
        D.symm (MeasureTheory.mulRealLp (volume : Measure E)
          (fun ξ : E ↦ ‖ξ‖ ^ 2) ⟨D g, hg₁'⟩) := by
      rw [LinearPMap.unitaryConj_apply]; rfl
    rw [happly, hD_symm]
    apply Lp.ext
    have hqmp2 := hqmp_2pi.ae_eq_comp
      (MeasureTheory.coeFn_mulRealLp_apply (volume : Measure E) (fun ξ : E ↦ ‖ξ‖ ^ 2) ⟨D g, hg₁'⟩)
    have hqmp2' := hqmp_2pi.ae_eq_comp (MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv c hc g)
    filter_upwards [MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi) (by positivity)
        (MeasureTheory.mulRealLp (volume : Measure E) (fun ξ : E ↦ ‖ξ‖ ^ 2) ⟨D g, hg₁'⟩),
      hqmp2, hqmp2',
      MeasureTheory.coeFn_mulRealLp_apply (volume : Measure E)
        (fun η : E ↦ (2 * Real.pi) ^ 2 * ‖η‖ ^ 2 + 0) ⟨g, hg₂⟩] with η h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h2 h3
    rw [h1, h2, h3, h4, Complex.real_smul, Complex.real_smul, smul_smul]
    have hc2pi : (c * (2 * Real.pi)) • η = η := by
      rw [show c * (2 * Real.pi) = 1 by dsimp only [c]; field_simp [Real.pi_ne_zero], one_smul]
    have hnorm : ‖(2 * Real.pi) • η‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖η‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have hcoeff : |2 * Real.pi| ^ ((Module.finrank ℝ E : ℝ) / 2) *
        |c| ^ ((Module.finrank ℝ E : ℝ) / 2) = 1 := by
      dsimp only [c]
      rw [abs_of_pos (by positivity), abs_of_pos (inv_pos.mpr (by positivity)),
        Real.inv_rpow (by positivity), mul_inv_cancel₀ (by positivity)]
    rw [hc2pi, hnorm]
    simp only [add_zero]
    calc ((|2 * Real.pi| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
          ((((2 * Real.pi) ^ 2 * ‖η‖ ^ 2 : ℝ) : ℂ) *
            (((|c| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * g η))
        = ((|2 * Real.pi| ^ ((Module.finrank ℝ E : ℝ) / 2) *
            |c| ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
            ((((2 * Real.pi) ^ 2 * ‖η‖ ^ 2 : ℝ) : ℂ) * g η) := by push_cast; ring
      _ = (((2 * Real.pi) ^ 2 * ‖η‖ ^ 2 : ℝ) : ℂ) * g η := by
          rw [hcoeff, Complex.ofReal_one, one_mul]
  rw [freeLaplacianOp_def, TauCeti.freeSchrodingerPMap_def, hsymm, unitaryConj_trans, hconj]

/-- `freeLaplacianOp n` is self-adjoint on `L²(ℝⁿ)`. -/
theorem isSelfAdjoint_freeLaplacianOp (n : ℕ) : IsSelfAdjoint (freeLaplacianOp n) := by
  rw [freeLaplacianOp_eq_freeSchrodingerPMap_zero]
  exact TauCeti.isSelfAdjoint_freeSchrodingerPMap 0

/-- `freeLaplacianOp n` is a closed operator on `L²(ℝⁿ)`. -/
theorem isClosed_freeLaplacianOp (n : ℕ) : (freeLaplacianOp n).IsClosed :=
  (isSelfAdjoint_freeLaplacianOp n).isClosed

/-- The domain of `freeLaplacianOp n` is dense in `L²(ℝⁿ)`. -/
theorem dense_freeLaplacianOp_domain (n : ℕ) :
    Dense ((freeLaplacianOp n).domain :
      Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))) :=
  (isSelfAdjoint_freeLaplacianOp n).dense_domain

/-- `freeLaplacianOp n` is nonnegative (`0 ≤ ⟪u, H₀ u⟫`). -/
theorem isNonnegative_freeLaplacianOp (n : ℕ) : (freeLaplacianOp n).IsNonnegative := by
  intro u
  have hu' : MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
      (u : Lp ℂ 2 volume) ∈
      (MeasureTheory.mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2)).domain := by
    simpa [freeLaplacianOp_def, LinearPMap.mem_unitaryConj_domain_iff] using u.2
  have hval : freeLaplacianOp n u =
      (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
        (MeasureTheory.mulRealLp volume (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) ⟨_, hu'⟩) := by
    let U := (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
    let T := MeasureTheory.mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2)
    have hfree : (freeLaplacianOp n u : Lp ℂ 2 volume) = LinearPMap.unitaryConj U T ⟨u, u.2⟩ := rfl
    rw [hfree, LinearPMap.unitaryConj_apply U T ⟨u, u.2⟩]
    simp only [U, T, LinearIsometryEquiv.symm_symm]
  have hinner :
      ⟪(u : Lp ℂ 2 volume), (MeasureTheory.Lp.bochnerPlancherelEquiv _ ℂ).symm
          (MeasureTheory.mulRealLp volume (fun ξ ↦ ‖ξ‖ ^ 2) ⟨_, hu'⟩)⟫_ℂ =
        ⟪MeasureTheory.Lp.bochnerPlancherelEquiv _ ℂ (u : Lp ℂ 2 volume),
          MeasureTheory.mulRealLp volume (fun ξ ↦ ‖ξ‖ ^ 2) ⟨_, hu'⟩⟫_ℂ := by
    rw [← LinearIsometryEquiv.inner_map_map
      (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ),
      LinearIsometryEquiv.apply_symm_apply]
  have hae : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ⟪(MeasureTheory.Lp.bochnerPlancherelEquiv _ ℂ (u : Lp ℂ 2 volume)) ξ,
        (MeasureTheory.mulRealLp volume (fun ξ ↦ ‖ξ‖ ^ 2) ⟨_, hu'⟩) ξ⟫_ℂ) =ᵐ[volume]
      fun ξ ↦ (((‖ξ‖ ^ 2 *
        ‖(MeasureTheory.Lp.bochnerPlancherelEquiv _ ℂ (u : Lp ℂ 2 volume)) ξ‖ ^ 2 : ℝ)) : ℂ) := by
    filter_upwards [MeasureTheory.coeFn_mulRealLp_apply volume
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) ⟨_, hu'⟩] with ξ hξ
    rw [hξ, RCLike.inner_apply]
    have hmul : (MeasureTheory.Lp.bochnerPlancherelEquiv _ ℂ (u : Lp ℂ 2 volume)) ξ *
        starRingEnd ℂ ((MeasureTheory.Lp.bochnerPlancherelEquiv _ ℂ (u : Lp ℂ 2 volume)) ξ) =
        ((‖(MeasureTheory.Lp.bochnerPlancherelEquiv _ ℂ (u : Lp ℂ 2 volume)) ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    calc (((‖ξ‖ ^ 2 : ℝ) : ℂ) *
          (MeasureTheory.Lp.bochnerPlancherelEquiv _ ℂ (u : Lp ℂ 2 volume)) ξ) *
          starRingEnd ℂ ((MeasureTheory.Lp.bochnerPlancherelEquiv _ ℂ (u : Lp ℂ 2 volume)) ξ)
        = ((‖ξ‖ ^ 2 : ℝ) : ℂ) * ((MeasureTheory.Lp.bochnerPlancherelEquiv _ ℂ
            (u : Lp ℂ 2 volume)) ξ * starRingEnd ℂ ((MeasureTheory.Lp.bochnerPlancherelEquiv _ ℂ
              (u : Lp ℂ 2 volume)) ξ)) := by ring
      _ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) *
            ((‖(MeasureTheory.Lp.bochnerPlancherelEquiv _ ℂ
              (u : Lp ℂ 2 volume)) ξ‖ ^ 2 : ℝ) : ℂ) := by
          rw [hmul]
      _ = _ := by push_cast; ring
  rw [zero_mul, hval, hinner, L2.inner_def, RCLike.re_eq_complex_re,
    integral_congr_ae hae, integral_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg fun ξ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Domain characterization of `freeLaplacianOp`: `u ∈ D(H₀)` if and only if `u ∈ H²(ℝⁿ)` as a
tempered distribution. -/
theorem mem_freeLaplacianOp_domain_iff (n : ℕ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    u ∈ (freeLaplacianOp n).domain ↔
      TemperedDistribution.MemSobolev 2 2 (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  rw [freeLaplacianOp_eq_freeSchrodingerPMap_zero]
  exact TauCeti.mem_freeSchrodingerPMap_domain_iff 0 u

/-- Distributional PDE action of `freeLaplacianOp`: on `D(H₀)`, `(H₀ u : 𝓢') = -Δ u`. -/
theorem freeLaplacianOp_toTemperedDistribution_apply (n : ℕ)
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : u ∈ (freeLaplacianOp n).domain) :
    ((freeLaplacianOp n ⟨u, hu⟩ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      -Δ (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  have hu' : u ∈ (TauCeti.freeSchrodingerPMap (E := EuclideanSpace ℝ (Fin n)) 0).domain := by
    rwa [← freeLaplacianOp_eq_freeSchrodingerPMap_zero]
  have heq : freeLaplacianOp n ⟨u, hu⟩ = TauCeti.freeSchrodingerPMap 0 ⟨u, hu'⟩ := by
    revert hu
    rw [freeLaplacianOp_eq_freeSchrodingerPMap_zero n]
    intro _
    rfl
  rw [heq, TauCeti.freeSchrodingerPMap_toTemperedDistribution_apply hu', zero_smul, add_zero]

private lemma memSobolev_re_and_im_of_memSobolev {n : ℕ}
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hu : TemperedDistribution.MemSobolev 2 2 (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))) :
    TemperedDistribution.MemSobolev 2 2
        ((Complex.ofRealCLM.compLp (Complex.reCLM.compLp u) : Lp ℂ 2 volume) :
          𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) ∧
      TemperedDistribution.MemSobolev 2 2
        ((Complex.ofRealCLM.compLp (Complex.imCLM.compLp u) : Lp ℂ 2 volume) :
          𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hu_dom : u ∈ (TauCeti.freeSchrodingerPMap (E := E) 0).domain :=
    (TauCeti.mem_freeSchrodingerPMap_domain_iff 0 u).mpr hu
  let h : Lp ℂ 2 (volume : Measure E) := TauCeti.freeSchrodingerPMap 0 ⟨u, hu_dom⟩ + (1 : ℝ) • u
  have huh : -Δ (u : 𝓢'(E, ℂ)) + (1 : ℝ) • (u : 𝓢'(E, ℂ)) = (h : 𝓢'(E, ℂ)) := by
    have hv := TauCeti.freeSchrodingerPMap_toTemperedDistribution_apply hu_dom
    rw [zero_smul, add_zero] at hv
    have hsm : (((1 : ℝ) • u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
        (1 : ℝ) • (u : 𝓢'(E, ℂ)) := by
      rw [← Lp.toTemperedDistributionCLM_apply,
        (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).map_smul_of_tower]
      rfl
    rw [Lp.toTemperedDistribution_add, hv, hsm]
  have hre_aux (Z K : Lp ℂ 2 (volume : Measure E))
      (hZK : -Δ (Z : 𝓢'(E, ℂ)) + (1 : ℝ) • (Z : 𝓢'(E, ℂ)) = (K : 𝓢'(E, ℂ))) :
      TemperedDistribution.MemSobolev 2 2
        ((Complex.ofRealCLM.compLp (Complex.reCLM.compLp Z) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) := by
    have heq : -Δ ((Complex.ofRealCLM.compLp (Complex.reCLM.compLp Z) : Lp ℂ 2 volume) :
          𝓢'(E, ℂ)) +
        (1 : ℝ) • ((Complex.ofRealCLM.compLp (Complex.reCLM.compLp Z) : Lp ℂ 2 volume) :
          𝓢'(E, ℂ)) =
        ((Complex.ofRealCLM.compLp (Complex.reCLM.compLp K) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) := by
      refine TemperedDistribution.ext_real fun φ _ ↦ ?_
      let ψ : 𝓢(E, ℝ) := -Δ φ + (1 : ℝ) • φ
      have hψ_eval (W : Lp ℂ 2 (volume : Measure E)) :
          (-Δ (W : 𝓢'(E, ℂ)) + (1 : ℝ) • (W : 𝓢'(E, ℂ))) (φ.postcompCLM Complex.ofRealCLM) =
            (W : 𝓢'(E, ℂ)) (ψ.postcompCLM Complex.ofRealCLM) := by
        simp only [ψ, map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply,
          TemperedDistribution.laplacian_apply_apply, TauCeti.laplacian_postcompCLM,
          RCLike.real_smul_eq_coe_smul (K := ℂ)]
      have hre_eval (W : Lp ℂ 2 (volume : Measure E)) (χ : 𝓢(E, ℝ)) :
          ((Complex.ofRealCLM.compLp (Complex.reCLM.compLp W) : Lp ℂ 2 volume) : 𝓢'(E, ℂ))
              (χ.postcompCLM Complex.ofRealCLM) =
            ((Complex.re ((W : 𝓢'(E, ℂ)) (χ.postcompCLM Complex.ofRealCLM)) : ℝ) : ℂ) := by
        rw [Lp.toTemperedDistribution_ofRealCLM_compLp_apply_postcompCLM]
        congr 1
        have hInt : Integrable (fun x : E ↦ (χ x : ℂ) * W x) (volume : Measure E) :=
          ((χ.memLp 2 volume).ofReal).integrable_mul (Lp.memLp W)
        simp only [Lp.toTemperedDistribution_apply, SchwartzMap.postcompCLM_apply,
          Complex.ofRealCLM_apply, smul_eq_mul]
        change _ = Complex.reCLM (∫ x : E, (χ x : ℂ) * W x)
        rw [← Complex.reCLM.integral_comp_comm hInt]
        refine integral_congr_ae ?_
        filter_upwards [Complex.reCLM.coeFn_compLp W] with x hx
        simp [hx, Complex.mul_re]
      have heval : (Z : 𝓢'(E, ℂ)) (ψ.postcompCLM Complex.ofRealCLM) =
          (K : 𝓢'(E, ℂ)) (φ.postcompCLM Complex.ofRealCLM) := by rw [← hψ_eval Z, hZK]
      rw [hψ_eval, hre_eval Z ψ, hre_eval K φ, heval]
    have hmem0 : TemperedDistribution.MemSobolev 0 2
        ((Complex.ofRealCLM.compLp (Complex.reCLM.compLp K) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) :=
      TemperedDistribution.memSobolev_zero_iff.mpr ⟨_, rfl⟩
    rw [show (2 : ℝ) = 0 + 2 by norm_num,
      TemperedDistribution.memSobolev_add_two_iff_neg_laplacian_add_smul zero_lt_one]
    have hsm : (((-Δ ((Complex.ofRealCLM.compLp (Complex.reCLM.compLp Z) : Lp ℂ 2 volume) :
          𝓢'(E, ℂ)) + (1 : ℝ) • ((Complex.ofRealCLM.compLp (Complex.reCLM.compLp Z) :
            Lp ℂ 2 volume) : 𝓢'(E, ℂ))))) =
        -Δ ((Complex.ofRealCLM.compLp (Complex.reCLM.compLp Z) : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) +
          (1 : ℝ) • ((Complex.ofRealCLM.compLp (Complex.reCLM.compLp Z) : Lp ℂ 2 volume) :
            𝓢'(E, ℂ)) := rfl
    rw [hsm, heq]
    exact hmem0
  refine ⟨hre_aux u h huh, ?_⟩
  have huh' : -Δ (u : 𝓢'(E, ℂ)) + (u : 𝓢'(E, ℂ)) = (h : 𝓢'(E, ℂ)) := by
    simpa only [one_smul] using huh
  have huhI : -Δ (((-Complex.I) • u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) +
      (1 : ℝ) • (((-Complex.I) • u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      (((-Complex.I) • h : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [Lp.toTemperedDistribution_smul, Lp.toTemperedDistribution_smul,
      ← TemperedDistribution.laplacianCLM_apply, map_smul,
      TemperedDistribution.laplacianCLM_apply, one_smul, ← smul_neg, ← smul_add, huh']
  have hre_im : Complex.reCLM.compLp ((-Complex.I) • u) = Complex.imCLM.compLp u := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLp ((-Complex.I) • u),
      Lp.coeFn_smul (-Complex.I) u, Complex.imCLM.coeFn_compLp u] with x h1 h2 h3
    rw [h1, h3, Complex.reCLM_apply, Complex.imCLM_apply, h2, Pi.smul_apply, smul_eq_mul]
    simp [Complex.mul_re]
  simpa only [hre_im] using hre_aux ((-Complex.I) • u) ((-Complex.I) • h) huhI

/-- Weak-Sobolev domain characterization `D(H₀) = W^{2,2}(ℝⁿ)` (real and imaginary parts):
`u ∈ D(H₀)` if and only if both `Re u` and `Im u` are represented by elements of
`TauCeti.Wkp volume ⊤ 2 2`. -/
theorem mem_freeLaplacianOp_domain_iff_wkp (n : ℕ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    u ∈ (freeLaplacianOp n).domain ↔
      (∃ wRe : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2,
        (TauCeti.Wkp.value 2 wRe : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
          Complex.reCLM.compLp u) ∧
      (∃ wIm : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2,
        (TauCeti.Wkp.value 2 wIm : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
          Complex.imCLM.compLp u) := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [mem_freeLaplacianOp_domain_iff,
    ← MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq ENNReal.one_lt_two
      ENNReal.ofNat_ne_top 2 (Complex.reCLM.compLp u),
    ← MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq ENNReal.one_lt_two
      ENNReal.ofNat_ne_top 2 (Complex.imCLM.compLp u)]
  simp only [Nat.cast_ofNat]
  constructor
  · exact memSobolev_re_and_im_of_memSobolev
  · rintro ⟨hRe, hIm⟩
    have hu_split : u = Complex.ofRealCLM.compLp (Complex.reCLM.compLp u) +
        Complex.I • Complex.ofRealCLM.compLp (Complex.imCLM.compLp u) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp (Complex.reCLM.compLp u))
          (Complex.I • Complex.ofRealCLM.compLp (Complex.imCLM.compLp u)),
        Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp (Complex.imCLM.compLp u)),
        Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp u),
        Complex.ofRealCLM.coeFn_compLp (Complex.imCLM.compLp u),
        Complex.reCLM.coeFn_compLp u, Complex.imCLM.coeFn_compLp u]
        with x hadd hsm hc1 hc2 hre him
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hc1, hc2,
        Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, hre, him,
        Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I, Complex.re_add_im]
    rw [hu_split, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_smul]
    exact hRe.add (hIm.smul Complex.I)

/-- Every real `W^{2,2}(ℝⁿ)` function embeds into `D(H₀)` and `freeLaplacianOp` acts on it as
the negated weak Laplacian `-Wkp.laplacianL2 w`. -/
theorem freeLaplacianOp_of_wkp (n : ℕ)
    (w : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2) :
    let hμ : (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) = volume := by
      rw [Opens.coe_top, Measure.restrict_univ]
    let wL2 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      Complex.ofRealCLM.compLp (TauCeti.castLpₗᵢ (𝕜 := ℝ) hμ (TauCeti.Wkp.value 2 w))
    ∃ hw : wL2 ∈ (freeLaplacianOp n).domain,
      freeLaplacianOp n ⟨wL2, hw⟩ =
        -(Complex.ofRealCLM.compLp
          (TauCeti.castLpₗᵢ (𝕜 := ℝ) hμ (TauCeti.Wkp.laplacianL2 w))) := by
  intro hμ wL2
  have hw_mem : wL2 ∈ (freeLaplacianOp n).domain := by
    rw [mem_freeLaplacianOp_domain_iff, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq ENNReal.one_lt_two
        ENNReal.ofNat_ne_top 2]
    exact ⟨w, .of_forall fun x ↦ (TauCeti.coeFn_castLpₗᵢ hμ _ x).symm⟩
  refine ⟨hw_mem, ?_⟩
  let h₂ : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin n)) := ⟨w⟩
  have hL2 : TauCeti.LaplacianH2Space.toL2CLM h₂ = TauCeti.Wkp.value 2 w :=
    TauCeti.LaplacianH2Space.toL2CLM_apply h₂
  have hLap : TauCeti.LaplacianH2Space.laplacianCLM h₂ = TauCeti.Wkp.laplacianL2 w :=
    TauCeti.LaplacianH2Space.laplacianCLM_apply h₂
  have hw_bessel := (TauCeti.LaplacianH2Space.toBesselH2CLM h₂).bessel_toDistr_eq_toLp
  have hw_distr : (TauCeti.LaplacianH2Space.toBesselH2CLM h₂).toDistr =
      (wL2 : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
    rw [TauCeti.LaplacianH2Space.toDistr_toBesselH2CLM h₂, hL2]
  have hw_lp : (TauCeti.LaplacianH2Space.toBesselH2CLM h₂).toLp =
      wL2 - (((2 * Real.pi) ^ 2)⁻¹ : ℝ) • Complex.ofRealCLM.compLp
        (TauCeti.castLpₗᵢ (𝕜 := ℝ) hμ (TauCeti.Wkp.laplacianL2 w)) := by
    apply Lp.ext
    filter_upwards [TauCeti.LaplacianH2Space.toLp_toBesselH2CLM_ae h₂,
      Lp.coeFn_sub wL2 ((((2 * Real.pi) ^ 2)⁻¹ : ℝ) • Complex.ofRealCLM.compLp
        (TauCeti.castLpₗᵢ (𝕜 := ℝ) hμ (TauCeti.Wkp.laplacianL2 w))),
      Lp.coeFn_smul (((2 * Real.pi) ^ 2)⁻¹ : ℝ) (Complex.ofRealCLM.compLp
        (TauCeti.castLpₗᵢ (𝕜 := ℝ) hμ (TauCeti.Wkp.laplacianL2 w))),
      Complex.ofRealCLM.coeFn_compLp
        (TauCeti.castLpₗᵢ (𝕜 := ℝ) hμ (TauCeti.Wkp.value 2 w)),
      Complex.ofRealCLM.coeFn_compLp
        (TauCeti.castLpₗᵢ (𝕜 := ℝ) hμ (TauCeti.Wkp.laplacianL2 w))]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply, hL2, hLap, TauCeti.coeFn_castLpₗᵢ, TauCeti.coeFn_castLpₗᵢ,
      Complex.real_smul]
    norm_cast
  rw [hw_distr, hw_lp, TemperedDistribution.besselPotential_two_eq_sub_laplacian,
    Lp.toTemperedDistribution_sub] at hw_bessel
  have hsm : (((((2 * Real.pi) ^ 2)⁻¹ : ℝ) • Complex.ofRealCLM.compLp
        (TauCeti.castLpₗᵢ (𝕜 := ℝ) hμ (TauCeti.Wkp.laplacianL2 w)) :
        Lp ℂ 2 volume) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      (((2 * Real.pi) ^ 2)⁻¹ : ℝ) • (Complex.ofRealCLM.compLp
        (TauCeti.castLpₗᵢ (𝕜 := ℝ) hμ (TauCeti.Wkp.laplacianL2 w)) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
    rw [← Lp.toTemperedDistributionCLM_apply,
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin n)))
        2).map_smul_of_tower]
    rfl
  rw [hsm] at hw_bessel
  have hcancel := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) ↦
      -((2 * Real.pi) ^ 2 : ℝ) • T) (congrArg Neg.neg (sub_right_inj.mp hw_bessel))
  have hpi : ((2 * Real.pi) ^ 2 : ℝ) ≠ 0 := by positivity
  have hΔ : Δ (wL2 : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      (Complex.ofRealCLM.compLp (TauCeti.castLpₗᵢ (𝕜 := ℝ) hμ
        (TauCeti.Wkp.laplacianL2 w)) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
    simpa [smul_smul, mul_inv_cancel₀ hpi] using hcancel
  have hdistr_eq :
      ((freeLaplacianOp n ⟨wL2, hw_mem⟩ : Lp ℂ 2 volume) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      ((-(Complex.ofRealCLM.compLp (TauCeti.castLpₗᵢ (𝕜 := ℝ) hμ
        (TauCeti.Wkp.laplacianL2 w))) : Lp ℂ 2 volume) : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
    rw [freeLaplacianOp_toTemperedDistribution_apply n hw_mem, Lp.toTemperedDistribution_neg, hΔ]
  rw [← Lp.toTemperedDistributionCLM_apply, ← Lp.toTemperedDistributionCLM_apply] at hdistr_eq
  exact LinearMap.ker_eq_bot.mp (MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot) hdistr_eq

end FreeLaplacian

/-! ### 2. Spectrum and Pure Absolute Continuity of $H_0$ -/

section FreeLaplacianSpectrum

private lemma range_norm_sq_eq_Ici (n : ℕ) [NeZero n] :
    Set.range (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) = Set.Ici (0 : ℝ) := by
  ext r
  simp only [Set.mem_range, Set.mem_Ici]
  constructor
  · rintro ⟨ξ, rfl⟩
    exact sq_nonneg ‖ξ‖
  · intro hr
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 (Real.sqrt r)
    refine ⟨e₀, ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    simp [e₀, Real.sq_sqrt hr]

private lemma preimage_norm_sq_eq_sphere (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) ⁻¹' {r} =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt r) := by
  ext ξ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_sphere, dist_zero_right]
  refine ⟨fun h ↦ (sq_eq_sq₀ (norm_nonneg ξ) (Real.sqrt_nonneg r)).mp ?_, fun h ↦ ?_⟩
  · rwa [Real.sq_sqrt hr]
  · rw [h, Real.sq_sqrt hr]

private lemma continuous_norm_sq (n : ℕ) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) :=
  continuous_norm.pow 2

/-- For `n ≥ 1`, the spectrum of `freeLaplacianOp n` equals `[0, ∞) ⊆ ℂ`. -/
theorem spectrum_freeLaplacianOp (n : ℕ) [NeZero n] :
    (freeLaplacianOp n).spectrum = Complex.ofReal '' Set.Ici (0 : ℝ) := by
  rw [freeLaplacianOp_def, LinearPMap.spectrum_unitaryConj,
    MeasureTheory.spectrum_mulRealLp_eq_ofReal_essentialRange volume
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) (continuous_norm_sq n).aemeasurable,
    MeasureTheory.essentialRange_eq_closure_image_of_continuousOn volume isOpen_univ (by simp)
      (fun U hU _ hUne ↦ (hU.measure_pos volume hUne).ne')
      (continuous_norm_sq n).continuousOn,
    Set.image_univ, range_norm_sq_eq_Ici n, isClosed_Ici.closure_eq]

/-- For `n ≥ 1`, the real spectrum `{r : ℝ | (r : ℂ) ∈ (freeLaplacianOp n).spectrum}` equals
`[0, ∞)`. -/
theorem realSpectrum_freeLaplacianOp (n : ℕ) [NeZero n] :
    {r : ℝ | (r : ℂ) ∈ (freeLaplacianOp n).spectrum} = Set.Ici (0 : ℝ) := by
  ext r
  rw [Set.mem_ofPred_eq, spectrum_freeLaplacianOp n]
  exact ⟨fun ⟨s, hs, hsr⟩ ↦ (Complex.ofReal_injective hsr) ▸ hs, fun hr ↦ ⟨r, hr, rfl⟩⟩

/-- For `n ≥ 1`, `z` lies in the resolvent set of `freeLaplacianOp n` if and only if
`z ∉ [0, ∞)`. -/
theorem mem_resolventSet_freeLaplacianOp_iff (n : ℕ) [NeZero n] (z : ℂ) :
    z ∈ (freeLaplacianOp n).resolventSet ↔ z ∉ Complex.ofReal '' Set.Ici (0 : ℝ) := by
  rw [← not_iff_not, not_not, ← LinearPMap.mem_spectrum_iff, spectrum_freeLaplacianOp n]

/-- For `n ≥ 1`, `freeLaplacianOp n` has no eigenvalues (`σ_p(H₀) = ∅`). -/
theorem pointSpectrum_freeLaplacianOp (n : ℕ) [NeZero n] :
    (freeLaplacianOp n).pointSpectrum = ∅ := by
  rw [freeLaplacianOp_def, LinearPMap.pointSpectrum_unitaryConj, Set.eq_empty_iff_forall_notMem]
  intro z hz
  have hz_spec : z ∈ (MeasureTheory.mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (fun ξ ↦ ‖ξ‖ ^ 2)).spectrum :=
    (LinearPMap.pointSpectrum_subset_spectrum _).trans_eq rfl hz
  rw [MeasureTheory.spectrum_mulRealLp_eq_ofReal_essentialRange volume
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) (continuous_norm_sq n).aemeasurable] at hz_spec
  rcases hz_spec with ⟨r, hr, rfl⟩
  have hr0 : 0 ≤ r := by
    rw [MeasureTheory.essentialRange_eq_closure_image_of_continuousOn volume isOpen_univ (by simp)
      (fun U hU _ hUne ↦ (hU.measure_pos volume hUne).ne')
      (continuous_norm_sq n).continuousOn, Set.image_univ, range_norm_sq_eq_Ici n,
      isClosed_Ici.closure_eq] at hr
    exact hr
  have hnull : (volume : Measure (EuclideanSpace ℝ (Fin n)))
      ((fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) ⁻¹' {r}) = 0 := by
    rw [preimage_norm_sq_eq_sphere n r hr0]
    exact Measure.addHaar_sphere volume 0 _
  rcases hz with ⟨g, hg0, hMg⟩
  exact hg0 (MeasureTheory.no_eigenvalue_of_measure_preimage_eq_zero volume _ hnull g hMg)

/-- For `n ≥ 1`, the real point spectrum of `freeLaplacianOp n` is empty. -/
theorem realPointSpectrum_freeLaplacianOp (n : ℕ) [NeZero n] :
    {r : ℝ | (r : ℂ) ∈ (freeLaplacianOp n).pointSpectrum} = ∅ := by
  rw [pointSpectrum_freeLaplacianOp n]
  ext r; simp

/-- For `n ≥ 1`, the discrete spectrum of `freeLaplacianOp n` is empty. -/
theorem discreteSpectrum_freeLaplacianOp (n : ℕ) [NeZero n] :
    (freeLaplacianOp n).discreteSpectrum = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  have hz_pt : z ∈ (freeLaplacianOp n).pointSpectrum :=
    LinearPMap.discreteSpectrum_subset_pointSpectrum _ hz
  rw [pointSpectrum_freeLaplacianOp n] at hz_pt
  exact hz_pt

/-- For `n ≥ 1`, the non-discrete (essential) spectrum of `freeLaplacianOp n` equals `[0, ∞)`. -/
theorem nonDiscreteSpectrum_freeLaplacianOp (n : ℕ) [NeZero n] :
    (freeLaplacianOp n).nonDiscreteSpectrum = Complex.ofReal '' Set.Ici (0 : ℝ) := by
  rw [LinearPMap.nonDiscreteSpectrum_def, discreteSpectrum_freeLaplacianOp n, Set.sdiff_empty,
    spectrum_freeLaplacianOp n]

/-- Identification of the real spectral PVM of `mulRealLp μ f` with `mulRealLpPVM μ f hf`. -/
theorem realSpectralPVM_mulRealLp {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ)
    (hf : Measurable f) :
    (MeasureTheory.mulRealLp μ f).realSpectralPVM
        (MeasureTheory.isSelfAdjoint_mulRealLp μ f hf.aemeasurable) =
      MeasureTheory.mulRealLpPVM μ f hf := by
  symm
  refine LinearPMap.eq_realSpectralPVM_of_integral_resolvent
    (MeasureTheory.isSelfAdjoint_mulRealLp μ f hf.aemeasurable) (hz := by norm_num) ?_
  exact (MeasureTheory.resolvent_mulRealLp_eq_integral_mulRealLpPVM μ f hf (by norm_num)).symm

/-- Spectral PVM of `freeLaplacianOp n` as the unitary conjugate of `mulRealLpPVM` for `‖ξ‖²`. -/
theorem realSpectralPVM_freeLaplacianOp (n : ℕ) :
    (freeLaplacianOp n).realSpectralPVM (isSelfAdjoint_freeLaplacianOp n) =
      (MeasureTheory.mulRealLpPVM (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2)
        (by fun_prop : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2))).unitaryConj
        (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm := by
  have hm : Measurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) :=
    (continuous_norm_sq n).measurable
  have h := LinearPMap.realSpectralPVM_unitaryConj
    (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
    (MeasureTheory.isSelfAdjoint_mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) hm.aemeasurable)
  have h1 : (freeLaplacianOp n).realSpectralPVM (isSelfAdjoint_freeLaplacianOp n) =
      (LinearPMap.unitaryConj
        (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm
        (MeasureTheory.mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin n)))
          (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2))).realSpectralPVM
        (LinearPMap.isSelfAdjoint_unitaryConj
          (MeasureTheory.isSelfAdjoint_mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin n)))
            (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) hm.aemeasurable)) := rfl
  rw [h1, h, realSpectralPVM_mulRealLp volume (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) hm]

/-- For `n ≥ 1`, pushing forward Lebesgue measure on `ℝⁿ` along `ξ ↦ ‖ξ‖²` yields a measure
absolutely continuous with respect to one-dimensional Lebesgue measure on `ℝ`. -/
theorem map_volume_norm_sq_absolutelyContinuous (n : ℕ) [NeZero n] :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).map
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) ≪ (volume : Measure ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  subst hm
  refine Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ ?_
  rw [Measure.map_apply (continuous_norm_sq (m + 1)).measurable hB]
  let eLp : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
  have heLp : MeasurePreserving eLp volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
  let ePi : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hePi : MeasurePreserving ePi volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) := eLp.trans ePi
  have he : MeasurePreserving e volume (volume.prod volume) := hePi.comp heLp
  have hnorm_e (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
      ‖ξ‖ ^ 2 = (e ξ).1 ^ 2 + ∑ i : Fin m, ((e ξ).2 i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp only [Real.norm_eq_abs, sq_abs, e, MeasurableEquiv.trans_apply, ePi, eLp,
      MeasurableEquiv.piFinSuccAbove_apply]
    rfl
  let S : Set (ℝ × (Fin m → ℝ)) := e '' ((fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖ξ‖ ^ 2) ⁻¹' B)
  have hS_eq : S = {p : ℝ × (Fin m → ℝ) | p.1 ^ 2 + ∑ i : Fin m, (p.2 i) ^ 2 ∈ B} := by
    ext p
    simp only [S, Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      rwa [← hnorm_e]
    · intro hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simpa only [hnorm_e, e.apply_symm_apply] using hp
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    have hm_fn : Measurable (fun p : ℝ × (Fin m → ℝ) ↦ p.1 ^ 2 + ∑ i : Fin m, (p.2 i) ^ 2) :=
      Measurable.add (measurable_fst.pow_const 2)
        (Finset.measurable_sum Finset.univ fun i _ ↦
          ((measurable_pi_apply i).comp measurable_snd).pow_const 2)
    exact hB.preimage hm_fn
  have hpre_eq : ((fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖ξ‖ ^ 2) ⁻¹' B) = e ⁻¹' S := by
    dsimp only [S]
    exact (e.preimage_image _).symm
  have hslice (w : Fin m → ℝ) : (volume : Measure ℝ) {t : ℝ | (t, w) ∈ S} = 0 := by
    let c : ℝ := ∑ i : Fin m, (w i) ^ 2
    let f_w : ℝ → ℝ := fun t ↦ t ^ 2 + c
    have hf_w_cont : Continuous f_w := (continuous_pow 2).add continuous_const
    have hf_w_meas : Measurable f_w := hf_w_cont.measurable
    have hslice_eq : {t : ℝ | (t, w) ∈ S} = f_w ⁻¹' B := by
      rw [hS_eq]
      rfl
    rw [hslice_eq]
    have hpos_ac : ((volume : Measure ℝ).restrict (Set.Ioi 0)).map f_w ≪ volume := by
      refine MeasureTheory.map_restrict_volume_absolutelyContinuous_of_leftInverse
        (g_inv := fun s ↦ Real.sqrt (s - c)) hf_w_meas ?_ ?_
      · intro t ht
        simp only [f_w, add_sub_cancel_right, Real.sqrt_sq (le_of_lt ht)]
      · have himg : f_w '' Set.Ioi (0 : ℝ) = Set.Ioi c := by
          ext s; simp only [Set.mem_image, Set.mem_Ioi, f_w]
          constructor
          · rintro ⟨t, ht, rfl⟩; nlinarith
          · intro hs; exact ⟨Real.sqrt (s - c), Real.sqrt_pos.mpr (sub_pos.mpr hs), by
              rw [Real.sq_sqrt (sub_nonneg.mpr hs.le), sub_add_cancel]⟩
        rw [himg]
        intro s hs
        have hne : s - c ≠ 0 := ne_of_gt (sub_pos.mpr hs)
        exact ((Real.hasDerivAt_sqrt hne).differentiableAt.comp s
          (differentiableAt_id.sub (differentiableAt_const c))).differentiableWithinAt
    have hneg_ac : ((volume : Measure ℝ).restrict (Set.Iio 0)).map f_w ≪ volume := by
      refine MeasureTheory.map_restrict_volume_absolutelyContinuous_of_leftInverse
        (g_inv := fun s ↦ -Real.sqrt (s - c)) hf_w_meas ?_ ?_
      · intro t ht
        simp only [f_w, add_sub_cancel_right, Real.sqrt_sq_eq_abs, abs_of_neg ht, neg_neg]
      · have himg : f_w '' Set.Iio (0 : ℝ) = Set.Ioi c := by
          ext s; simp only [Set.mem_image, Set.mem_Iio, Set.mem_Ioi, f_w]
          constructor
          · rintro ⟨t, ht, rfl⟩; nlinarith
          · intro hs
            exact ⟨-Real.sqrt (s - c), neg_lt_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hs)),
              by rw [neg_sq, Real.sq_sqrt (sub_nonneg.mpr hs.le), sub_add_cancel]⟩
        rw [himg]
        intro s hs
        have hne : s - c ≠ 0 := ne_of_gt (sub_pos.mpr hs)
        exact (((Real.hasDerivAt_sqrt hne).differentiableAt.comp s
          (differentiableAt_id.sub (differentiableAt_const c))).neg).differentiableWithinAt
    have hpos0 : (volume : Measure ℝ) (f_w ⁻¹' B ∩ Set.Ioi 0) = 0 := by
      have h := hpos_ac hB0
      rwa [Measure.map_apply hf_w_meas hB, Measure.restrict_apply (hf_w_meas hB)] at h
    have hneg0 : (volume : Measure ℝ) (f_w ⁻¹' B ∩ Set.Iio 0) = 0 := by
      have h := hneg_ac hB0
      rwa [Measure.map_apply hf_w_meas hB, Measure.restrict_apply (hf_w_meas hB)] at h
    have hsub : f_w ⁻¹' B ⊆ (f_w ⁻¹' B ∩ Set.Ioi 0) ∪ (f_w ⁻¹' B ∩ Set.Iio 0) ∪ {0} := by
      intro t ht
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · exact Or.inl (Or.inr ⟨ht, hlt⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inl ⟨ht, hgt⟩)
    exact measure_mono_null hsub (measure_union_null (measure_union_null hpos0 hneg0)
      Real.volume_singleton)
  rw [hpre_eq, he.measure_preimage hS_meas.nullMeasurableSet, Measure.prod_apply_symm hS_meas]
  trans ∫⁻ _ : Fin m → ℝ, (0 : ℝ≥0∞) ∂volume
  · refine lintegral_congr fun w ↦ ?_
    exact hslice w
  · simp

/-- For `n ≥ 1`, the spectral PVM of `freeLaplacianOp n` is purely absolutely continuous on
every subset of `ℝ`. -/
theorem isPurelyAbsolutelyContinuousOn_freeLaplacianOp (n : ℕ) [NeZero n] (U : Set ℝ) :
    ((freeLaplacianOp n).realSpectralPVM
      (isSelfAdjoint_freeLaplacianOp n)).IsPurelyAbsolutelyContinuousOn U := by
  rw [realSpectralPVM_freeLaplacianOp n,
    TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_unitaryConj_iff]
  exact MeasureTheory.isPurelyAbsolutelyContinuousOn_mulRealLpPVM volume _
    (continuous_norm_sq n).measurable (map_volume_norm_sq_absolutelyContinuous n) U

/-- For `n ≥ 1`, the absolutely continuous spectral subspace of `freeLaplacianOp n` is the full
space `L²(ℝⁿ)`. -/
theorem absolutelyContinuousSubspace_freeLaplacianOp (n : ℕ) [NeZero n] :
    ((freeLaplacianOp n).realSpectralPVM
      (isSelfAdjoint_freeLaplacianOp n)).absolutelyContinuousSubspace = ⊤ := by
  rw [realSpectralPVM_freeLaplacianOp n,
    TauCeti.ProjValMeasure.absolutelyContinuousSubspace_unitaryConj_eq_top_iff]
  exact MeasureTheory.absolutelyContinuousSubspace_mulRealLpPVM_eq_top volume _
    (continuous_norm_sq n).measurable (map_volume_norm_sq_absolutelyContinuous n)

/-- For `n ≥ 1`, the singular continuous spectral subspace of `freeLaplacianOp n` is trivial. -/
theorem singularContinuousSubspace_freeLaplacianOp (n : ℕ) [NeZero n] :
    ((freeLaplacianOp n).realSpectralPVM
      (isSelfAdjoint_freeLaplacianOp n)).singularContinuousSubspace = ⊥ := by
  let P := (freeLaplacianOp n).realSpectralPVM (isSelfAdjoint_freeLaplacianOp n)
  rw [Submodule.eq_bot_iff]
  intro ψ hψ
  have hψ_ac : ψ ∈ P.absolutelyContinuousSubspace := by
    rw [absolutelyContinuousSubspace_freeLaplacianOp n]
    trivial
  have hle := Submodule.isOrtho_iff_le.mp
    (TauCeti.ProjValMeasure.isOrtho_absolutelyContinuousSubspace_singularContinuousSubspace P)
  have horth := (Submodule.mem_orthogonal _ _).mp (hle hψ_ac) ψ hψ
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp horth

/-- For `n ≥ 1`, the pure-point spectral subspace of `freeLaplacianOp n` is trivial. -/
theorem purePointSubspace_freeLaplacianOp (n : ℕ) [NeZero n] :
    ((freeLaplacianOp n).realSpectralPVM
      (isSelfAdjoint_freeLaplacianOp n)).purePointSubspace = ⊥ := by
  rw [realSpectralPVM_freeLaplacianOp n,
    TauCeti.ProjValMeasure.purePointSubspace_unitaryConj_eq_bot_iff]
  exact MeasureTheory.purePointSubspace_mulRealLpPVM_eq_bot volume _
    (continuous_norm_sq n).measurable (map_volume_norm_sq_absolutelyContinuous n)

/-- The absolutely continuous spectrum `σ_ac(P)` of a real Borel PVM `P`, defined as the
closure of the union of the supports of all diagonal measures `P.diag (P.acProjection ψ)`. -/
def pvmACSpectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : TauCeti.ProjValMeasure ℝ H) : Set ℝ :=
  closure (⋃ ψ : H, (P.diag (P.acProjection ψ)).support)

theorem pvmACSpectrum_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : TauCeti.ProjValMeasure ℝ H) :
    pvmACSpectrum P = closure (⋃ ψ : H, (P.diag (P.acProjection ψ)).support) := rfl

/-- The singular continuous spectrum `σ_sc(P)` of a real Borel PVM `P`, defined as the
closure of the union of the supports of all diagonal measures `P.diag (P.scProjection ψ)`. -/
def pvmSCSpectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : TauCeti.ProjValMeasure ℝ H) : Set ℝ :=
  closure (⋃ ψ : H, (P.diag (P.scProjection ψ)).support)

theorem pvmSCSpectrum_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : TauCeti.ProjValMeasure ℝ H) :
    pvmSCSpectrum P = closure (⋃ ψ : H, (P.diag (P.scProjection ψ)).support) := rfl

/-- For `n ≥ 1`, the singular continuous spectrum of `freeLaplacianOp n` is empty
(`σ_sc(H₀) = ∅`). -/
theorem pvmSCSpectrum_freeLaplacianOp (n : ℕ) [NeZero n] :
    pvmSCSpectrum ((freeLaplacianOp n).realSpectralPVM (isSelfAdjoint_freeLaplacianOp n)) = ∅ := by
  let P := (freeLaplacianOp n).realSpectralPVM (isSelfAdjoint_freeLaplacianOp n)
  have hsc : ∀ ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))), P.scProjection ψ = 0 := by
    intro ψ
    have hmem : P.scProjection ψ ∈ P.singularContinuousSubspace := P.scProjection_apply_mem ψ
    rw [singularContinuousSubspace_freeLaplacianOp n, Submodule.mem_bot] at hmem
    exact hmem
  change closure (⋃ ψ, (P.diag (P.scProjection ψ)).support) = ∅
  simp only [hsc, P.diag_zero, Measure.support_zero, Set.iUnion_empty, closure_empty]

/-- For `n ≥ 1`, the absolutely continuous spectrum of `freeLaplacianOp n` equals `[0, ∞)`
(`σ_ac(H₀) = [0, ∞)`). -/
theorem pvmACSpectrum_freeLaplacianOp (n : ℕ) [NeZero n] :
    pvmACSpectrum ((freeLaplacianOp n).realSpectralPVM (isSelfAdjoint_freeLaplacianOp n)) =
      Set.Ici (0 : ℝ) := by
  let P := (freeLaplacianOp n).realSpectralPVM (isSelfAdjoint_freeLaplacianOp n)
  have hac : ∀ ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))), P.acProjection ψ = ψ := by
    intro ψ
    rw [TauCeti.ProjValMeasure.acProjection_def]
    exact Submodule.starProjection_eq_self_iff.mpr
      (by rw [absolutelyContinuousSubspace_freeLaplacianOp n]; trivial)
  refine subset_antisymm ?_ ?_
  · rw [pvmACSpectrum_def]
    refine closure_minimal (Set.iUnion_subset fun ψ r hr ↦ ?_) isClosed_Ici
    by_contra hnot
    let U : Set ℝ := (Set.Ici (0 : ℝ))ᶜ
    have hU_open : IsOpen U := isClosed_Ici.isOpen_compl
    have hpos : 0 < P.diag (P.acProjection ψ) U :=
      (Measure.support_eq_forall_isOpen.subset hr) U hnot hU_open
    have hdisj : Disjoint U (Complex.ofReal ⁻¹' (freeLaplacianOp n).spectrum) := by
      rw [spectrum_freeLaplacianOp n, Set.disjoint_left]
      rintro x hx ⟨s, hs, hxs⟩
      exact hx ((Complex.ofReal_injective hxs) ▸ hs)
    have hproj0 := LinearPMap.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum
      (isSelfAdjoint_freeLaplacianOp n) hU_open.measurableSet hdisj
    have h0 : P.diag (P.acProjection ψ) U = 0 :=
      (P.diag_apply_eq_zero_iff hU_open.measurableSet (P.acProjection ψ)).mpr
        (by rw [hproj0]; simp)
    exact lt_irrefl 0 (h0 ▸ hpos)
  · intro r hr
    rw [pvmACSpectrum_def, Metric.mem_closure_iff]
    intro ε hε
    let U : Set ℝ := Metric.ball r ε
    have hU_open : IsOpen U := Metric.isOpen_ball
    have hne : (U ∩ Complex.ofReal ⁻¹' (freeLaplacianOp n).spectrum).Nonempty := by
      refine ⟨r, Metric.mem_ball_self hε, ?_⟩
      rw [spectrum_freeLaplacianOp n]
      exact ⟨r, hr, rfl⟩
    have hproj_ne : P.proj U hU_open.measurableSet ≠ 0 :=
      LinearPMap.realSpectralPVM_proj_ne_zero_of_isOpen (isSelfAdjoint_freeLaplacianOp n)
        hU_open hne
    have hdiag_ne : ∃ ψ, P.diag ψ U ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hproj_ne
      ext1 ψ
      exact (P.diag_apply_eq_zero_iff hU_open.measurableSet ψ).mp (hall ψ)
    obtain ⟨ψ, hψ⟩ := hdiag_ne
    have hpos : 0 < P.diag (P.acProjection ψ) U := by
      rw [hac ψ]; exact pos_iff_ne_zero.mpr hψ
    obtain ⟨y, hy_ball, hy_supp⟩ := Measure.nonempty_inter_support_of_pos hpos
    exact ⟨y, Set.mem_iUnion.mpr ⟨ψ, hy_supp⟩, by rwa [Metric.mem_ball, dist_comm] at hy_ball⟩

end FreeLaplacianSpectrum

end Papers.arxiv_2311_05095

end
