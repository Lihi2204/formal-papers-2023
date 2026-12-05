module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Moucha, "Spectral synthesis of the
   invariant Laplacian and complexified spherical harmonics", arXiv:2312.12931,
   https://arxiv.org/abs/2312.12931, DOI: https://doi.org/10.4064/sm240507-14-1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12931.ComplexSphereCharts
public import Papers.arxiv_2312_12931.OmegaSpectralSynthesis

import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Complex Euclidean Laplacian of Complexified Spherical Harmonics

Formalization of the complexified spherical harmonic extension $\hat{G}(\mathbf{z}) =
|\mathbf{z}|_{\mathbb{C}}^m (F \circ S^{-1})(\mathbf{z}/|\mathbf{z}|_{\mathbb{C}})$
(`\label{eq:complexsphericalharmonic}`, `l.1096`), its Euclidean Laplacian identity
`\label{eq:sphericalharmonics}` (`l.1102`, with repaired $|\mathbf{z}|_{\mathbb{C}}^{m-2}$),
the characterization $\Delta_{\mathbb{C}^3}\hat{G} = 0 \iff F \in X_{4m(m+1)}(\Omega)$,
and the Jacobi formula `\label{eq:CSHJacobi}` (`l.1112`) on $\mathbb{S}_{\mathbb{C}}^2$ from
Annika Moucha, *Spectral synthesis of the invariant Laplacian and complexified spherical harmonics*
(`arXiv:2312.12931`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_12931.sphereHarmonicExtend`, `complexSphericalHarmonicHat`,
  `complexSphericalHarmonicHat_of_mem_sphere`, `complexSphericalHarmonicHat_smul_of_re_pos`,
  `complexSphericalHarmonicHat_neg`.
* `Papers.arxiv_2312_12931.complexLaplacian3_complexSphericalHarmonicHat`,
  `Papers.arxiv_2312_12931.complexLaplacian3_complexSphericalHarmonicHat_eq_zero_iff`,
* `Papers.arxiv_2312_12931.rightHalfPlaneRadialDomain`,
  `complexLaplacian3_complexSphericalHarmonicHat_eq_zero_iff_radialDomain`.
* `Papers.arxiv_2312_12931.complexSphericalHarmonicHat_pfmOmega_nonneg_of_mem_sphere`,
  `Papers.arxiv_2312_12931.complexSphericalHarmonicHat_pfmOmega_neg_of_mem_sphere`.

## Formalization Notes

* `\label{eq:sphericalharmonics}` (`l.1102`) prints $|\mathbf{z}|_{\mathbb{C}}^{2 - m}$ instead of
  the mathematically correct $|\mathbf{z}|_{\mathbb{C}}^{m - 2}$; see
  `Papers/arxiv_2312_12931/README.md` (`## Formalization Notes`) and `ErrataWitnesses.lean`.
-/

public section

open Filter Finset Function Metric Set TopologicalSpace
open scoped ContDiff Real Topology

namespace Papers.arxiv_2312_12931

noncomputable section

/-- Sphere pushforward $G_F = F \circ S^{-1} \in \mathcal{H}(\mathbb{S}_{\mathbb{C}}^2)$
(`\label{eq:CSHonsphereonly}`, `l.1092`). -/
def sphereHarmonicExtend (F : holomorphicFunctionsOmega) : holomorphicFunctionsSphere :=
  holomorphicOmegaEquivSphere F

theorem sphereHarmonicExtend_def (F : holomorphicFunctionsOmega) :
    sphereHarmonicExtend F = holomorphicOmegaEquivSphere F := by rw [sphereHarmonicExtend]

@[simp] theorem coe_sphereHarmonicExtend_apply (F : holomorphicFunctionsOmega)
    (σ : ComplexTwoSphere) :
    ((sphereHarmonicExtend F : holomorphicFunctionsSphere) : C(ComplexTwoSphere, ℂ)) σ =
      (F : C(OmegaDomain, ℂ)) (complexSphereToOmega σ) := by
  rw [sphereHarmonicExtend_def, holomorphicOmegaEquivSphere_apply]

/-- Homogeneous radial extension $\hat{G}(\mathbf{z}) = |\mathbf{z}|_{\mathbb{C}}^m
(F \circ S^{-1})(\mathbf{z}/|\mathbf{z}|_{\mathbb{C}})$ on `complexNormSqDomain`
(`\label{eq:complexsphericalharmonic}`, `l.1096`). -/
def complexSphericalHarmonicHat (m : ℕ) (F : holomorphicFunctionsOmega) (z : Fin 3 → ℂ) : ℂ := by
  classical
  exact if hz : z ∈ complexNormSqDomain then
    complexLength z ^ m *
      (F : C(OmegaDomain, ℂ))
        (complexSphereToOmega
          (ComplexTwoSphere.mk (fun i ↦ z i / complexLength z)
            (div_complexLength_mem_complexTwoSphereSet hz)))
  else 0

theorem complexSphericalHarmonicHat_def (m : ℕ) (F : holomorphicFunctionsOmega)
    (z : Fin 3 → ℂ) :
    complexSphericalHarmonicHat m F z = by
      classical
      exact if hz : z ∈ complexNormSqDomain then
        complexLength z ^ m *
          (F : C(OmegaDomain, ℂ))
            (complexSphereToOmega
              (ComplexTwoSphere.mk (fun i ↦ z i / complexLength z)
                (div_complexLength_mem_complexTwoSphereSet hz)))
      else 0 := by rw [complexSphericalHarmonicHat]

@[simp] theorem complexSphericalHarmonicHat_of_mem_sphere (m : ℕ) (F : holomorphicFunctionsOmega)
    (σ : ComplexTwoSphere) :
    complexSphericalHarmonicHat m F (σ : Fin 3 → ℂ) =
      (F : C(OmegaDomain, ℂ)) (complexSphereToOmega σ) := by
  classical
  have hmem := complexTwoSphereSet_subset_complexNormSqDomain σ.mem_complexTwoSphereSet
  have hmk : ComplexTwoSphere.mk (fun i ↦ (σ : Fin 3 → ℂ) i / complexLength (σ : Fin 3 → ℂ))
      (div_complexLength_mem_complexTwoSphereSet hmem) = σ := by
    apply ComplexTwoSphere.ext; ext i; simp
  rw [complexSphericalHarmonicHat_def, dite_eq_left_of_eq_true (eq_true hmem),
    hmk, complexLength_coe, one_pow, one_mul]

/-- $m$-homogeneity $\hat{G}(t\sigma) = t^m \hat{G}(\sigma)$ for $\mathrm{Re}\, t > 0$ and
$\sigma \in \mathbb{S}_{\mathbb{C}}^2$ (`l.1099`). -/
theorem complexSphericalHarmonicHat_smul_of_re_pos (m : ℕ) (F : holomorphicFunctionsOmega)
    {t : ℂ} (ht : 0 < t.re) (σ : ComplexTwoSphere) :
    complexSphericalHarmonicHat m F (t • (σ : Fin 3 → ℂ)) =
      t ^ m * complexSphericalHarmonicHat m F (σ : Fin 3 → ℂ) := by
  classical
  have hmem := smul_mem_complexNormSqDomain_of_re_pos ht σ.mem_complexTwoSphereSet
  have ht0 : t ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at ht; exact lt_irrefl 0 ht
  have hmk : ComplexTwoSphere.mk
      (fun i ↦ (t • (σ : Fin 3 → ℂ)) i / complexLength (t • (σ : Fin 3 → ℂ)))
      (div_complexLength_mem_complexTwoSphereSet hmem) = σ := by
    apply ComplexTwoSphere.ext; ext i
    simp [Pi.smul_apply, smul_eq_mul, ht0,
      complexLength_smul_of_re_pos ht σ.mem_complexTwoSphereSet]
  rw [complexSphericalHarmonicHat_def, dite_eq_left_of_eq_true (eq_true hmem),
    hmk, complexLength_smul_of_re_pos ht σ.mem_complexTwoSphereSet,
    complexSphericalHarmonicHat_of_mem_sphere]

private lemma omegaToComplexSphere_inj : Function.Injective omegaToComplexSphere := by
  intro p q h
  have := congrArg complexSphereToOmega h
  simpa only [complexSphereToOmega_omegaToComplexSphere] using this

theorem complexSphericalHarmonicHat_neg (m : ℕ) (F : holomorphicFunctionsOmega)
    {z : Fin 3 → ℂ} (hz : z ∈ complexNormSqDomain) :
    complexSphericalHarmonicHat m (compOmegaFlipCLM F) (-z) =
      complexSphericalHarmonicHat m F z := by
  classical
  have hneg : -z ∈ complexNormSqDomain := by
    rw [mem_complexNormSqDomain_iff]; simpa only [Pi.neg_apply, neg_sq] using
      mem_complexNormSqDomain_iff.mp hz
  have hlen : complexLength (-z) = complexLength z := by
    rw [complexLength_def, complexLength_def]; simp only [Pi.neg_apply, neg_sq]
  have hfl : complexSphereToOmega
      (ComplexTwoSphere.mk (fun i ↦ (-z) i / complexLength (-z))
        (div_complexLength_mem_complexTwoSphereSet hneg)) =
      omegaFlip (complexSphereToOmega
        (ComplexTwoSphere.mk (fun i ↦ z i / complexLength z)
          (div_complexLength_mem_complexTwoSphereSet hz))) := by
    apply omegaToComplexSphere_inj; apply ComplexTwoSphere.ext
    conv_rhs => rw [coe_omegaToComplexSphere, omegaToComplexSphereCoords_omegaFlip,
      ← coe_omegaToComplexSphere]
    rw [omegaToComplexSphere_complexSphereToOmega, omegaToComplexSphere_complexSphereToOmega,
      ComplexTwoSphere.val_mk, ComplexTwoSphere.val_mk]
    ext i; simp [hlen, neg_div]
  rw [complexSphericalHarmonicHat_def, dite_eq_left_of_eq_true (eq_true hneg),
    complexSphericalHarmonicHat_def, dite_eq_left_of_eq_true (eq_true hz),
    hfl, hlen, compOmegaFlipCLM_apply, omegaFlip_omegaFlip]

private lemma complexSphericalHarmonicHat_eq_chart00 {m : ℕ} {F : holomorphicFunctionsOmega}
    {z : Fin 3 → ℂ} (hz : z ∈ radialChart00Domain) :
    complexSphericalHarmonicHat m F z =
      complexLength z ^ m *
        ((F : C(OmegaDomain, ℂ)) ∘ chart00Fun) (radialZeta z, radialOmega z) := by
  classical
  rw [complexSphericalHarmonicHat_def,
    dite_eq_left_of_eq_true (eq_true (mem_radialChart00Domain_iff.mp hz).1),
    complexSphereToOmega_div_complexLength_of_mem hz, Function.comp_apply]

private lemma complexLaplacian3_hat_radialChart00 (m : ℕ) (F : holomorphicFunctionsOmega)
    {z : Fin 3 → ℂ} (hz : z ∈ radialChart00Domain) :
    complexLaplacian3 (complexSphericalHarmonicHat m F) z =
      complexLength z ^ ((m : ℤ) - 2) *
        ((m : ℂ) * ((m : ℂ) + 1) * (F : C(OmegaDomain, ℂ))
          (complexSphereToOmega
            (ComplexTwoSphere.mk (fun i ↦ z i / complexLength z)
              (div_complexLength_mem_complexTwoSphereSet
                (mem_radialChart00Domain_iff.mp hz).1))) -
          (4 : ℂ)⁻¹ * ((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ))
            (complexSphereToOmega
              (ComplexTwoSphere.mk (fun i ↦ z i / complexLength z)
                (div_complexLength_mem_complexTwoSphereSet
                  (mem_radialChart00Domain_iff.mp hz).1)))) := by
  have hz' := mem_radialChart00Domain_iff.mp hz
  let g : ℂ × ℂ → ℂ := (F : C(OmegaDomain, ℂ)) ∘ chart00Fun
  let H : (Fin 3 → ℂ) → ℂ := fun w ↦ g (radialZeta w, radialOmega w)
  have hg : DifferentiableOn ℂ g affineOmegaSet :=
    (mem_holomorphicFunctionsOmega_iff.mp F.2).differentiableOn_chart00
  have hH_diff : DifferentiableOn ℂ H radialChart00Domain :=
    hg.comp (differentiableOn_radialZeta.prodMk differentiableOn_radialOmega)
      fun _ hw ↦ radialZeta_mul_radialOmega_mem_affineOmegaSet hw
  have hlen_diff : DifferentiableOn ℂ (fun w : Fin 3 → ℂ ↦ complexLength w ^ m)
      radialChart00Domain :=
    (differentiableOn_complexLength.mono fun _ hw ↦ (mem_radialChart00Domain_iff.mp hw).1).pow m
  have hev_hat : complexSphericalHarmonicHat m F =ᶠ[𝓝 z]
      fun w ↦ complexLength w ^ m * H w := by
    filter_upwards [isOpen_radialChart00Domain.mem_nhds hz] with w hw
    exact complexSphericalHarmonicHat_eq_chart00 hw
  have hsec : ∀ k : Fin 3, complexSecondPartial k (complexSphericalHarmonicHat m F) z =
      complexSecondPartial k (fun w ↦ complexLength w ^ m * H w) z := fun k ↦ by
    rw [complexSecondPartial_def, complexSecondPartial_def]
    have h1 : (fun w ↦ fderiv ℂ (complexSphericalHarmonicHat m F) w (Pi.single k 1)) =ᶠ[𝓝 z]
        fun w ↦ fderiv ℂ (fun u ↦ complexLength u ^ m * H u) w (Pi.single k 1) := by
      filter_upwards [hev_hat.eventuallyEq_nhds] with w hw; rw [hw.fderiv_eq]
    rw [h1.fderiv_eq]
  have hLap_H : complexLaplacian3 H z =
      -(1 - radialZeta z * radialOmega z) ^ 2 *
        mixedPartialZW g (radialZeta z, radialOmega z) / complexLength z ^ 2 :=
    complexLaplacian3_comp_pair hz hg
  have hcross : ∑ k : Fin 3,
      fderiv ℂ (fun w : Fin 3 → ℂ ↦ complexLength w ^ m) z (Pi.single k 1) *
        fderiv ℂ H z (Pi.single k 1) = 0 :=
    radial_chain_cross_eq_zero hz hg m
  have hLap_mul : complexLaplacian3 (complexSphericalHarmonicHat m F) z =
      complexLaplacian3 (fun w ↦ complexLength w ^ m) z * H z +
        2 * ∑ k : Fin 3, fderiv ℂ (fun w ↦ complexLength w ^ m) z (Pi.single k 1) *
          fderiv ℂ H z (Pi.single k 1) +
        complexLength z ^ m * complexLaplacian3 H z := by
    rw [complexLaplacian3_def]
    simp_rw [hsec, complexSecondPartial_mul isOpen_radialChart00Domain hlen_diff hH_diff _ hz,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← complexLaplacian3_def]
  have hzw := mem_affineOmegaSet_iff.mp (radialZeta_mul_radialOmega_mem_affineOmegaSet hz)
  have hLap_omega := laplaceOmega_coeProdOmega F (radialZeta z) (radialOmega z) hzw
  have hpt : complexSphereToOmega
      (ComplexTwoSphere.mk (fun i ↦ z i / complexLength z)
        (div_complexLength_mem_complexTwoSphereSet hz'.1)) =
      coeProdOmega (radialZeta z) (radialOmega z) hzw := by
    rw [complexSphereToOmega_div_complexLength_of_mem hz,
      chart00Fun_apply (radialZeta_mul_radialOmega_mem_affineOmegaSet hz)]
  have hH_val :
      H z = (F : C(OmegaDomain, ℂ)) (coeProdOmega (radialZeta z) (radialOmega z) hzw) := by
    simp [H, g, chart00Fun_apply (radialZeta_mul_radialOmega_mem_affineOmegaSet hz)]
  have hr0 := complexLength_ne_zero hz'.1
  rw [hLap_mul, hcross, mul_zero, add_zero, complexLaplacian3_complexLength_pow m hz'.1,
    hLap_H, hpt, hH_val]
  have hpow : complexLength z ^ m / complexLength z ^ 2 = complexLength z ^ ((m : ℤ) - 2) := by
    rw [← zpow_natCast (complexLength z) m, ← zpow_natCast (complexLength z) 2,
      ← zpow_sub₀ hr0]; rfl
  have hlap_eq : -(1 - radialZeta z * radialOmega z) ^ 2 *
      mixedPartialZW g (radialZeta z, radialOmega z) =
      -(4 : ℂ)⁻¹ * ((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ))
        (coeProdOmega (radialZeta z) (radialOmega z) hzw) := by
    change -(1 - radialZeta z * radialOmega z) ^ 2 *
      mixedPartialZW ((F : C(OmegaDomain, ℂ)) ∘ chart00Fun) (radialZeta z, radialOmega z) = _
    rw [hLap_omega]; ring
  calc (m : ℂ) * ((m : ℂ) + 1) * complexLength z ^ ((m : ℤ) - 2) *
        (F : C(OmegaDomain, ℂ)) (coeProdOmega (radialZeta z) (radialOmega z) hzw) +
      complexLength z ^ m * (-(1 - radialZeta z * radialOmega z) ^ 2 *
        mixedPartialZW g (radialZeta z, radialOmega z) / complexLength z ^ 2)
      = (m : ℂ) * ((m : ℂ) + 1) * complexLength z ^ ((m : ℤ) - 2) *
          (F : C(OmegaDomain, ℂ)) (coeProdOmega (radialZeta z) (radialOmega z) hzw) +
        (complexLength z ^ m / complexLength z ^ 2) *
          (-(1 - radialZeta z * radialOmega z) ^ 2 *
            mixedPartialZW g (radialZeta z, radialOmega z)) := by ring
    _ = _ := by rw [hpow, hlap_eq]; ring

/-- **Complex spherical harmonic Laplacian identity (`\label{eq:sphericalharmonics}`, `l.1102`)**
with the corrected $|\mathbf{z}|_{\mathbb{C}}^{m - 2}$ radial exponent: for all
$F \in \mathcal{H}(\Omega)$, $m \in \mathbb{N}_0$, and $\mathbf{z} \in
\mathrm{complexNormSqDomain}$,
$$\Delta_{\mathbb{C}^3} \hat{G}(\mathbf{z}) = |\mathbf{z}|_{\mathbb{C}}^{m - 2}
  \Big(\big(m(m+1) F - \tfrac{1}{4}\Delta_{zw} F\big) \circ S^{-1}\Big)
  \Big(\frac{\mathbf{z}}{|\mathbf{z}|_{\mathbb{C}}}\Big).$$ -/
theorem complexLaplacian3_complexSphericalHarmonicHat (m : ℕ) (F : holomorphicFunctionsOmega)
    {z : Fin 3 → ℂ} (hz : z ∈ complexNormSqDomain) :
    complexLaplacian3 (complexSphericalHarmonicHat m F) z =
      complexLength z ^ ((m : ℤ) - 2) *
        ((m : ℂ) * ((m : ℂ) + 1) * (F : C(OmegaDomain, ℂ))
          (complexSphereToOmega
            (ComplexTwoSphere.mk (fun i ↦ z i / complexLength z)
              (div_complexLength_mem_complexTwoSphereSet hz))) -
          (4 : ℂ)⁻¹ * ((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ))
            (complexSphereToOmega
              (ComplexTwoSphere.mk (fun i ↦ z i / complexLength z)
                (div_complexLength_mem_complexTwoSphereSet hz)))) := by
  by_cases h00 : z ∈ radialChart00Domain
  · exact complexLaplacian3_hat_radialChart00 m F h00
  · have hz2 : z 2 = complexLength z := by
      by_contra hne; exact h00 (mem_radialChart00Domain_iff.mpr ⟨hz, hne⟩)
    have hneg_mem : -z ∈ complexNormSqDomain := by
      rw [mem_complexNormSqDomain_iff]; simpa only [Pi.neg_apply, neg_sq] using
        mem_complexNormSqDomain_iff.mp hz
    have hlen : complexLength (-z) = complexLength z := by
      rw [complexLength_def, complexLength_def]; simp only [Pi.neg_apply, neg_sq]
    have hneg_r00 : -z ∈ radialChart00Domain := by
      refine mem_radialChart00Domain_iff.mpr ⟨hneg_mem, fun h ↦ ?_⟩
      rw [Pi.neg_apply, hlen, hz2] at h
      have h0 : (2 : ℂ) * complexLength z = 0 := by linear_combination -h
      exact complexLength_ne_zero hz ((mul_eq_zero.mp h0).resolve_left two_ne_zero)
    have hdiff_flip : DifferentiableOn ℂ (complexSphericalHarmonicHat m (compOmegaFlipCLM F))
        radialChart00Domain := by
      have hprod : DifferentiableOn ℂ (fun w : Fin 3 → ℂ ↦ complexLength w ^ m *
          (((compOmegaFlipCLM F : C(OmegaDomain, ℂ)) ∘ chart00Fun)
            (radialZeta w, radialOmega w))) radialChart00Domain :=
        ((differentiableOn_complexLength.mono
          fun _ hw ↦ (mem_radialChart00Domain_iff.mp hw).1).pow m).mul
          ((mem_holomorphicFunctionsOmega_iff.mp
            (compOmegaFlipCLM F).2).differentiableOn_chart00.comp
            (differentiableOn_radialZeta.prodMk differentiableOn_radialOmega)
            fun _ hw ↦ radialZeta_mul_radialOmega_mem_affineOmegaSet hw)
      exact hprod.congr fun w hw ↦ complexSphericalHarmonicHat_eq_chart00 hw
    have hev_neg : complexSphericalHarmonicHat m F =ᶠ[𝓝 z]
        fun w ↦ complexSphericalHarmonicHat m (compOmegaFlipCLM F) (-w) := by
      filter_upwards [isOpen_complexNormSqDomain.mem_nhds hz] with w hw
      exact (complexSphericalHarmonicHat_neg m F hw).symm
    have hev_lap : complexLaplacian3 (complexSphericalHarmonicHat m F) z =
        complexLaplacian3 (fun w ↦ complexSphericalHarmonicHat m (compOmegaFlipCLM F) (-w)) z := by
      rw [complexLaplacian3_def, complexLaplacian3_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [complexSecondPartial_def, complexSecondPartial_def]
      have h1 : (fun w ↦ fderiv ℂ (complexSphericalHarmonicHat m F) w (Pi.single k 1)) =ᶠ[𝓝 z]
          fun w ↦ fderiv ℂ (fun u ↦
            complexSphericalHarmonicHat m (compOmegaFlipCLM F) (-u)) w (Pi.single k 1) := by
        filter_upwards [hev_neg.eventuallyEq_nhds] with w hw; rw [hw.fderiv_eq]
      rw [h1.fderiv_eq]
    have hfl : complexSphereToOmega
        (ComplexTwoSphere.mk (fun i ↦ (-z) i / complexLength (-z))
          (div_complexLength_mem_complexTwoSphereSet hneg_mem)) =
        omegaFlip (complexSphereToOmega
          (ComplexTwoSphere.mk (fun i ↦ z i / complexLength z)
            (div_complexLength_mem_complexTwoSphereSet hz))) := by
      apply omegaToComplexSphere_inj; apply ComplexTwoSphere.ext
      conv_rhs => rw [coe_omegaToComplexSphere, omegaToComplexSphereCoords_omegaFlip,
        ← coe_omegaToComplexSphere]
      rw [omegaToComplexSphere_complexSphereToOmega, omegaToComplexSphere_complexSphereToOmega,
        ComplexTwoSphere.val_mk, ComplexTwoSphere.val_mk]
      ext i; simp [hlen, neg_div]
    have hch := complexLaplacian3_hat_radialChart00 m (compOmegaFlipCLM F) hneg_r00
    rw [hev_lap, complexLaplacian3_comp_neg isOpen_radialChart00Domain hdiff_flip hneg_r00, hch]
    have hpow : complexLength (-z) ^ ((m : ℤ) - 2) = complexLength z ^ ((m : ℤ) - 2) := by
      rw [hlen]
    have hpt1 : complexSphereToOmega
        (ComplexTwoSphere.mk (fun i ↦ (-z) i / complexLength (-z))
          (div_complexLength_mem_complexTwoSphereSet (mem_radialChart00Domain_iff.mp hneg_r00).1)) =
        omegaFlip (complexSphereToOmega
          (ComplexTwoSphere.mk (fun i ↦ z i / complexLength z)
            (div_complexLength_mem_complexTwoSphereSet hz))) := by
      convert hfl using 2
    rw [hpt1, hpow, compOmegaFlipCLM_apply, laplaceOmega_comp_omegaFlip, compOmegaFlipCLM_apply,
      omegaFlip_omegaFlip]

/-- Complexified spherical harmonic characterization (`l.1106`):
$\Delta_{\mathbb{C}^3}\hat{G} = 0$ on `complexNormSqDomain` iff $F \in X_{4m(m+1)}(\Omega)$. -/
theorem complexLaplacian3_complexSphericalHarmonicHat_eq_zero_iff (m : ℕ)
    (F : holomorphicFunctionsOmega) :
    (∀ z ∈ complexNormSqDomain, complexLaplacian3 (complexSphericalHarmonicHat m F) z = 0) ↔
      F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) := by
  constructor
  · intro hzero
    rw [mem_eigenspaceOmega_iff]
    ext1; ext1 p
    let σ := omegaToComplexSphere p
    have hz := complexTwoSphereSet_subset_complexNormSqDomain σ.mem_complexTwoSphereSet
    have hσ := hzero (σ : Fin 3 → ℂ) hz
    rw [complexLaplacian3_complexSphericalHarmonicHat m F hz] at hσ
    have hlen : complexLength (σ : Fin 3 → ℂ) = 1 := complexLength_coe σ
    have hsp_mk : ComplexTwoSphere.mk (fun i ↦ (σ : Fin 3 → ℂ) i / complexLength (σ : Fin 3 → ℂ))
        (div_complexLength_mem_complexTwoSphereSet hz) = σ := by
      apply ComplexTwoSphere.ext; ext i; simp
    have hmk : complexSphereToOmega
        (ComplexTwoSphere.mk (fun i ↦ (σ : Fin 3 → ℂ) i / complexLength (σ : Fin 3 → ℂ))
          (div_complexLength_mem_complexTwoSphereSet hz)) = p := by
      rw [hsp_mk]; exact complexSphereToOmega_omegaToComplexSphere p
    rw [hmk, hlen, one_zpow, one_mul] at hσ
    change ((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) p =
      (4 * (m : ℂ) * ((m : ℂ) + 1)) * (F : C(OmegaDomain, ℂ)) p
    linear_combination -4 * hσ
  · intro hF z hz
    rw [complexLaplacian3_complexSphericalHarmonicHat m F hz, mem_eigenspaceOmega_iff.mp hF]
    simp only [Subalgebra.coe_smul, ContinuousMap.smul_apply, smul_eq_mul]
    ring

/-- Right-half-plane domain $\Lambda = \{t \sigma \mid \mathrm{Re}\, t > 0,\; \sigma \in
\mathbb{S}_{\mathbb{C}}^2\} \subseteq \mathrm{complexNormSqDomain}$ (`l.1096`). -/
def rightHalfPlaneRadialDomain : Set (Fin 3 → ℂ) :=
  {z | ∃ t : ℂ, 0 < t.re ∧ ∃ σ : ComplexTwoSphere, z = t • (σ : Fin 3 → ℂ)}

theorem rightHalfPlaneRadialDomain_def :
    rightHalfPlaneRadialDomain =
      {z | ∃ t : ℂ, 0 < t.re ∧ ∃ σ : ComplexTwoSphere, z = t • (σ : Fin 3 → ℂ)} := by
  rw [rightHalfPlaneRadialDomain]

theorem rightHalfPlaneRadialDomain_subset_complexNormSqDomain :
    rightHalfPlaneRadialDomain ⊆ complexNormSqDomain := by
  rintro z ⟨t, ht, σ, rfl⟩
  exact smul_mem_complexNormSqDomain_of_re_pos ht σ.mem_complexTwoSphereSet

theorem complexLaplacian3_complexSphericalHarmonicHat_eq_zero_iff_radialDomain (m : ℕ)
    (F : holomorphicFunctionsOmega) :
    (∀ z ∈ rightHalfPlaneRadialDomain, complexLaplacian3 (complexSphericalHarmonicHat m F) z = 0) ↔
      F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) := by
  refine ⟨fun h ↦ (complexLaplacian3_complexSphericalHarmonicHat_eq_zero_iff m F).mp ?_,
    fun hF z hz ↦ (complexLaplacian3_complexSphericalHarmonicHat_eq_zero_iff m F).mpr hF z
      (rightHalfPlaneRadialDomain_subset_complexNormSqDomain hz)⟩
  have hsub : ∀ p : OmegaDomain,
      ((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) p =
        (4 * (m : ℂ) * ((m : ℂ) + 1)) * (F : C(OmegaDomain, ℂ)) p := fun p ↦ by
    let σ := omegaToComplexSphere p
    have hσ_mem : (σ : Fin 3 → ℂ) ∈ rightHalfPlaneRadialDomain := ⟨1, by simp, σ, by simp⟩
    have h0 := h (σ : Fin 3 → ℂ) hσ_mem
    have hz := complexTwoSphereSet_subset_complexNormSqDomain σ.mem_complexTwoSphereSet
    rw [complexLaplacian3_complexSphericalHarmonicHat m F hz] at h0
    have hlen : complexLength (σ : Fin 3 → ℂ) = 1 := complexLength_coe σ
    have hsp_mk : ComplexTwoSphere.mk (fun i ↦ (σ : Fin 3 → ℂ) i / complexLength (σ : Fin 3 → ℂ))
        (div_complexLength_mem_complexTwoSphereSet hz) = σ := by
      apply ComplexTwoSphere.ext; ext i; simp
    have hmk : complexSphereToOmega
        (ComplexTwoSphere.mk (fun i ↦ (σ : Fin 3 → ℂ) i / complexLength (σ : Fin 3 → ℂ))
          (div_complexLength_mem_complexTwoSphereSet hz)) = p := by
      rw [hsp_mk]; exact complexSphereToOmega_omegaToComplexSphere p
    rw [hmk, hlen, one_zpow, one_mul] at h0
    linear_combination -4 * h0
  have hF : F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) := by
    rw [mem_eigenspaceOmega_iff]; ext1; ext1 p; exact hsub p
  exact (complexLaplacian3_complexSphericalHarmonicHat_eq_zero_iff m F).mpr hF

private lemma complexSphereToOmega_neg (σ : ComplexTwoSphere) :
    complexSphereToOmega (ComplexTwoSphere.mk (-(σ : Fin 3 → ℂ)) (by
      rw [mem_complexTwoSphereSet_iff]; simp only [Pi.neg_apply, neg_sq]; exact σ.sum_sq_eq_one)) =
      omegaFlip (complexSphereToOmega σ) := by
  apply omegaToComplexSphere_inj; apply ComplexTwoSphere.ext
  conv_rhs => rw [coe_omegaToComplexSphere, omegaToComplexSphereCoords_omegaFlip,
    ← coe_omegaToComplexSphere]
  rw [omegaToComplexSphere_complexSphereToOmega, omegaToComplexSphere_complexSphereToOmega,
    ComplexTwoSphere.val_mk]

/-- Jacobi polynomial formula `\label{eq:CSHJacobi}` (`l.1112`) for $F = P_n^{-m}$ with
$0 \le n \le m$: $\hat{G}(\sigma) = (-1)^m \left(\frac{-\sigma_1 + i \sigma_2}{2}\right)^n
P_{m - n}^{(n, n)}(\sigma_3)$ on $\mathbb{S}_{\mathbb{C}}^2$. -/
theorem complexSphericalHarmonicHat_pfmOmega_nonneg_of_mem_sphere {m n : ℕ} (hn : n ≤ m)
    (σ : ComplexTwoSphere) :
    complexSphericalHarmonicHat m (pfmOmega m (n : ℤ)) (σ : Fin 3 → ℂ) =
      (-1 : ℂ) ^ m * (((-(σ : Fin 3 → ℂ) 0 + Complex.I * (σ : Fin 3 → ℂ) 1) / 2) ^ n) *
        (Polynomial.jacobiPoly ℂ (n : ℂ) (n : ℂ) (m - n)).eval ((σ : Fin 3 → ℂ) 2) := by
  rw [complexSphericalHarmonicHat_of_mem_sphere, coe_pfmOmega_apply]
  have hne : ∀ τ : ComplexTwoSphere, (τ : Fin 3 → ℂ) 2 ≠ 1 →
      pfmFun m (n : ℤ) (complexSphereToOmega τ) =
        (-1 : ℂ) ^ m * (((-(τ : Fin 3 → ℂ) 0 + Complex.I * (τ : Fin 3 → ℂ) 1) / 2) ^ n) *
          (Polynomial.jacobiPoly ℂ (n : ℂ) (n : ℂ) (m - n)).eval ((τ : Fin 3 → ℂ) 2) := by
    intro τ hτ
    have h1m : 1 - (τ : Fin 3 → ℂ) 2 ≠ 0 := sub_ne_zero.mpr hτ.symm
    have hsq : ((τ : Fin 3 → ℂ) 0 + Complex.I * (τ : Fin 3 → ℂ) 1) *
        ((τ : Fin 3 → ℂ) 0 - Complex.I * (τ : Fin 3 → ℂ) 1) =
        (1 - (τ : Fin 3 → ℂ) 2) * (1 + (τ : Fin 3 → ℂ) 2) := by
      have hs := τ.sum_sq_eq_one
      calc _ = (τ : Fin 3 → ℂ) 0 ^ 2 - Complex.I ^ 2 * (τ : Fin 3 → ℂ) 1 ^ 2 := by ring
        _ = _ := by rw [Complex.I_sq]; linear_combination hs
    let a := ((τ : Fin 3 → ℂ) 0 + Complex.I * (τ : Fin 3 → ℂ) 1) / (1 - (τ : Fin 3 → ℂ) 2)
    let b := -((τ : Fin 3 → ℂ) 0 - Complex.I * (τ : Fin 3 → ℂ) 1) / (1 - (τ : Fin 3 → ℂ) 2)
    have h1ab : 1 - a * b = 2 / (1 - (τ : Fin 3 → ℂ) 2) := by
      dsimp [a, b]; rw [div_mul_div_comm, mul_neg, hsq]; field_simp [h1m]; ring
    have harg : (a * b + 1) / (a * b - 1) = (τ : Fin 3 → ℂ) 2 := by
      dsimp [a, b]; rw [div_mul_div_comm, mul_neg, hsq]; field_simp [h1m]; ring
    have hb_div : b / (1 - a * b) =
        (-(τ : Fin 3 → ℂ) 0 + Complex.I * (τ : Fin 3 → ℂ) 1) / 2 := by
      rw [h1ab]; dsimp [b]; field_simp [h1m]; ring
    rw [complexSphereToOmega_of_ne_one hτ,
      pfmFun_coeProd_eq_jacobiPoly (m := m) (n := (n : ℤ)) (by simpa using hn)]
    simp only [Int.natAbs_natCast, Int.natCast_nonneg, ↓reduceIte]
    change (-1 : ℂ) ^ m / (1 - a * b) ^ n *
        (Polynomial.jacobiPoly ℂ (n : ℂ) (n : ℂ) (m - n)).eval ((a * b + 1) / (a * b - 1)) *
        b ^ n = _
    rw [harg, ← hb_div, div_pow b (1 - a * b) n]
    ring
  by_cases hσ : (σ : Fin 3 → ℂ) 2 ≠ 1
  · exact hne σ hσ
  · push Not at hσ
    let σneg : ComplexTwoSphere := ComplexTwoSphere.mk (-(σ : Fin 3 → ℂ)) (by
      rw [mem_complexTwoSphereSet_iff]; simp only [Pi.neg_apply, neg_sq]; exact σ.sum_sq_eq_one)
    have hσneg2 : (σneg : Fin 3 → ℂ) 2 ≠ 1 := by
      simp [σneg, hσ]; norm_num
    have hfl := congrArg (pfmFun m (n : ℤ)) (complexSphereToOmega_neg σ)
    rw [pfmFun_omegaFlip, hne σneg hσneg2] at hfl
    simp only [σneg, ComplexTwoSphere.val_mk, Pi.neg_apply,
      Polynomial.jacobiPoly_eval_neg] at hfl
    have hsign_m : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (m - n) = (-1 : ℂ) ^ m := by
      rw [← pow_add, Nat.add_sub_cancel' hn]
    have hlin : (-( -(σ : Fin 3 → ℂ) 0) + Complex.I * -(σ : Fin 3 → ℂ) 1) / 2 =
        (-1 : ℂ) * ((-(σ : Fin 3 → ℂ) 0 + Complex.I * (σ : Fin 3 → ℂ) 1) / 2) := by ring
    rw [hlin, mul_pow] at hfl
    have hfl' : (-1 : ℂ) ^ m * pfmFun m (n : ℤ) (complexSphereToOmega σ) =
        (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m *
          ((-(σ : Fin 3 → ℂ) 0 + Complex.I * (σ : Fin 3 → ℂ) 1) / 2) ^ n *
          (Polynomial.jacobiPoly ℂ (n : ℂ) (n : ℂ) (m - n)).eval ((σ : Fin 3 → ℂ) 2)) := by
      calc (-1 : ℂ) ^ m * pfmFun m (n : ℤ) (complexSphereToOmega σ)
          = (-1 : ℂ) ^ m *
              ((-1 : ℂ) ^ n * ((-(σ : Fin 3 → ℂ) 0 + Complex.I * (σ : Fin 3 → ℂ) 1) / 2) ^ n) *
              ((-1 : ℂ) ^ (m - n) *
                (Polynomial.jacobiPoly ℂ (n : ℂ) (n : ℂ) (m - n)).eval ((σ : Fin 3 → ℂ) 2)) :=
            hfl.symm
        _ = (-1 : ℂ) ^ m * (((-1 : ℂ) ^ n * (-1 : ℂ) ^ (m - n)) *
              ((-(σ : Fin 3 → ℂ) 0 + Complex.I * (σ : Fin 3 → ℂ) 1) / 2) ^ n *
              (Polynomial.jacobiPoly ℂ (n : ℂ) (n : ℂ) (m - n)).eval ((σ : Fin 3 → ℂ) 2)) := by
            ring
        _ = _ := by rw [hsign_m]
    exact mul_left_cancel₀ (pow_ne_zero m (by norm_num : (-1 : ℂ) ≠ 0)) hfl'

/-- Jacobi polynomial formula `\label{eq:CSHJacobi}` (`l.1112`) for $F = P_{-n}^{-m}$ with
$0 \le n \le m$: $\hat{G}(\sigma) = (-1)^m \left(\frac{\sigma_1 + i \sigma_2}{2}\right)^n
P_{m - n}^{(n, n)}(\sigma_3)$ on $\mathbb{S}_{\mathbb{C}}^2$. -/
theorem complexSphericalHarmonicHat_pfmOmega_neg_of_mem_sphere {m n : ℕ} (hn : n ≤ m)
    (σ : ComplexTwoSphere) :
    complexSphericalHarmonicHat m (pfmOmega m (-(n : ℤ))) (σ : Fin 3 → ℂ) =
      (-1 : ℂ) ^ m * ((((σ : Fin 3 → ℂ) 0 + Complex.I * (σ : Fin 3 → ℂ) 1) / 2) ^ n) *
        (Polynomial.jacobiPoly ℂ (n : ℂ) (n : ℂ) (m - n)).eval ((σ : Fin 3 → ℂ) 2) := by
  let τ : ComplexTwoSphere := ComplexTwoSphere.mk
    ![-(σ : Fin 3 → ℂ) 0, (σ : Fin 3 → ℂ) 1, (σ : Fin 3 → ℂ) 2] (by
      rw [mem_complexTwoSphereSet_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_sq]
      exact σ.sum_sq_eq_one)
  have hswap : complexSphereToOmega τ = omegaSwap (complexSphereToOmega σ) := by
    apply omegaToComplexSphere_inj; apply ComplexTwoSphere.ext
    conv_rhs => rw [coe_omegaToComplexSphere, omegaToComplexSphereCoords_omegaSwap,
      ← coe_omegaToComplexSphere]
    rw [omegaToComplexSphere_complexSphereToOmega, omegaToComplexSphere_complexSphereToOmega,
      ComplexTwoSphere.val_mk]
  have h := complexSphericalHarmonicHat_pfmOmega_nonneg_of_mem_sphere hn τ
  rw [complexSphericalHarmonicHat_of_mem_sphere, coe_pfmOmega_apply, hswap, pfmFun_omegaSwap] at h
  rw [complexSphericalHarmonicHat_of_mem_sphere, coe_pfmOmega_apply, h]
  simp [τ]

end

end Papers.arxiv_2312_12931

end
