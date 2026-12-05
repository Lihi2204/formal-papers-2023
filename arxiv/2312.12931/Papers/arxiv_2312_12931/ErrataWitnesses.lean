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

public import Papers.arxiv_2312_12931.ComplexSphericalHarmonics
public import Papers.arxiv_2312_12931.SphericalHarmonicLaplacian
public import Papers.arxiv_2312_12931.ZonalShadows

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.NormNum
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Source Discrepancy Counterexample Witnesses for `arXiv:2312.12931`

Explicit, `sorry`-free Lean 4 counterexample witnesses on canonical domain carriers (satisfying
all standing assumptions of Annika Moucha, *Spectral synthesis of the invariant Laplacian and
complexified spherical harmonics*, `arXiv:2312.12931`) for the ten source statement discrepancies
documented in `Papers/arxiv_2312_12931/README.md` (`## Formalization Notes`), proved under
standard Lean axioms:

1. `erratum_sphericalHarmonics_exponent`: `\label{eq:sphericalharmonics}` (`l.1102`) prints radial
   exponent `2 - m` instead of `m - 2`.
2. `erratum_sphereShadow_eigenvalue_sign`: `l.1124`(ii) prints `+4m(m+1)` instead of `-4m(m+1)`
   (or `-m(m+1)` unscaled).
3. `erratum_laplacian_factor_four`: factor-of-`4` normalization mismatch between
   `\label{eq:sphericalLaplaceIntro}`, `\label{eq:hyperbolicLaplaceIntro}` (`l.432–433`) and the
   `4m(m+1)` eigenspaces (`l.1464, 1468`).
4. `erratum_moebiusGenerators_missing_swap`: `\label{lem:MoebiusGenerators}` (`l.1257–1268`) omits
   the two swap cosets containing `\mathcal{S}`.
5. `erratum_crossRatio_boundary_zero` and `erratum_crossRatio_boundary_infty`:
   `\label{lem:scalarproductforautomorphisms}` (`l.1335–1339`) and `\label{rem:scalarproductforM}`
   (`l.1353–1358`) fail on boundary pairs where `p = q` vs `p' ≠ q'` (`0`) or `p = \mathcal{F}(q)`
   vs `p' ≠ \mathcal{F}(q')` (`∞`).
6. `erratum_sPFM_orthogonality_and_schauderCoeff`: `\label{cor:Jacobiorthogonalityspherical}`
   (`l.1151`) omits `|n|` for negative indices, and `\label{eq:SchaudercoefficientSphere}`
   (`l.1167`) prints `(2m + 1) / 2` instead of `2m + 1`.
7. `erratum_pullbackProposition_swap`: `\label{lem:Pullbackproposition}` (`l.1367`) omits the
   coordinate swap on the base point when `T = T_\psi \circ \mathcal{S}`.
8. `erratum_eigenspaceDisc_not_subset_shadowAlgebraDisc`: `X_{4m(m+1)}(\mathbb{D}) \not\subseteq
   \mathcal{A}(\mathbb{D})` (`l.1468, 1539`), witnessed at `m = 0` by `z ↦ z`.
9. `erratum_zonalSphere_zonalDisc_sign`: `\label{eq:zonalonsphere}` (`l.1479`) and `l.1524`
   include a spurious `(-1)^m` factor before `P_m^{(0,0)}`.
10. `erratum_zonalDisc_onb_sum`: `\label{cor:zonalpropertieshyp}`(f) (`l.1535`) writes
    `\overline{e_j(u)} e_j(z)` without the alternating sign `(-1)^{|j|}` / negated pole `-u`.
-/

public section

open Filter Finset Function Matrix Metric OnePoint Polynomial Set TopologicalSpace
open scoped ComplexConjugate ContDiff Manifold Topology

namespace Papers.arxiv_2312_12931

noncomputable section

/-- **Erratum 1 (`\label{eq:sphericalharmonics}`, `l.1102`)**: the radial factor in the Euclidean
Laplacian of $\hat{G}(\mathbf{z}) = |\mathbf{z}|_{\mathbb{C}}^m (F \circ S^{-1})(\mathbf{z} /
|\mathbf{z}|_{\mathbb{C}})$ is $|\mathbf{z}|_{\mathbb{C}}^{m - 2}$ rather than
$|\mathbf{z}|_{\mathbb{C}}^{2 - m}$, witnessed at $m = 0$, $F = P_0^{-1}$,
$\mathbf{z} = (0, 0, 2) \in \Lambda$. -/
theorem erratum_sphericalHarmonics_exponent :
    let m : ℕ := 0
    let F : holomorphicFunctionsOmega := pfmOmega 1 0
    let z : Fin 3 → ℂ := ![0, 0, 2]
    let σ : ComplexTwoSphere := ComplexTwoSphere.mk ![0, 0, 1] (by simp)
    z ∈ rightHalfPlaneRadialDomain ∧ z ∈ complexNormSqDomain ∧ complexLength z = 2 ∧
      complexLaplacian3 (complexSphericalHarmonicHat m F) z = 1 / 2 ∧
      complexLength z ^ ((2 : ℤ) - (m : ℤ)) *
        ((m : ℂ) * ((m : ℂ) + 1) * (F : C(OmegaDomain, ℂ)) (complexSphereToOmega σ) -
          (4 : ℂ)⁻¹ * ((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ))
            (complexSphereToOmega σ)) = 8 ∧
      complexLaplacian3 (complexSphericalHarmonicHat m F) z ≠
        complexLength z ^ ((2 : ℤ) - (m : ℤ)) *
          ((m : ℂ) * ((m : ℂ) + 1) * (F : C(OmegaDomain, ℂ)) (complexSphereToOmega σ) -
            (4 : ℂ)⁻¹ * ((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ))
              (complexSphereToOmega σ)) := by
  intro m F z σ
  have hrad : z ∈ rightHalfPlaneRadialDomain := by
    rw [rightHalfPlaneRadialDomain_def]
    refine ⟨2, by norm_num, σ, ?_⟩
    ext i; fin_cases i <;> simp [z, σ]
  have hnorm : z ∈ complexNormSqDomain :=
    rightHalfPlaneRadialDomain_subset_complexNormSqDomain hrad
  have hlen : complexLength z = 2 := by
    rw [show z = (2 : ℂ) • (σ : Fin 3 → ℂ) from by ext i; fin_cases i <;> simp [z, σ]]
    exact complexLength_smul_of_re_pos (by norm_num : 0 < (2 : ℂ).re) σ.mem_complexTwoSphereSet
  have hdiv : ComplexTwoSphere.mk (fun i ↦ z i / complexLength z)
      (div_complexLength_mem_complexTwoSphereSet hnorm) = σ := by
    apply ComplexTwoSphere.ext; ext i; fin_cases i <;> simp [z, σ, hlen]
  have hσ_om : complexSphereToOmega σ = omegaInfty := by
    have hS : omegaToComplexSphere omegaInfty = σ := by
      apply ComplexTwoSphere.ext
      rw [coe_omegaToComplexSphere, omegaInfty_def, omegaToComplexSphereCoords_infty_infty]
      rfl
    simpa [hS] using complexSphereToOmega_omegaToComplexSphere omegaInfty
  have hcp_inf : omegaCoordProd omegaInfty = (∞ : OnePoint ℂ) :=
    (omegaCoordProd_eq_infty_iff omegaInfty).mpr (Or.inl fst_omegaInfty)
  have hF_val : (F : C(OmegaDomain, ℂ)) (complexSphereToOmega σ) = -1 := by
    rw [hσ_om]; simp [F, pfmFun_zero_of_coordProd_eq_infty hcp_inf]
  have hLF_val : ((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ))
      (complexSphereToOmega σ) = -8 := by
    dsimp only [F]
    rw [laplaceOmega_pfmOmega 1 0, Subalgebra.coe_smul, ContinuousMap.smul_apply, smul_eq_mul,
      show ((pfmOmega 1 0 : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ))
        (complexSphereToOmega σ) = -1 from hF_val]
    norm_num
  have hL : complexLaplacian3 (complexSphericalHarmonicHat m F) z = 1 / 2 := by
    rw [complexLaplacian3_complexSphericalHarmonicHat m F hnorm, hdiv, hlen, hF_val, hLF_val]
    norm_num [m]
  have hR : complexLength z ^ ((2 : ℤ) - (m : ℤ)) *
      ((m : ℂ) * ((m : ℂ) + 1) * (F : C(OmegaDomain, ℂ)) (complexSphereToOmega σ) -
        (4 : ℂ)⁻¹ * ((laplaceOmega F : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ))
          (complexSphereToOmega σ)) = 8 := by
    rw [hlen, hF_val, hLF_val]; norm_num [m]
  refine ⟨hrad, hnorm, hlen, hL, hR, ?_⟩
  rw [hL, hR]; norm_num

/-- **Erratum 2 (`l.1124`(ii))**: if $F \in X_{4m(m+1)}(\Omega)$, then the spherical shadow
$f(z) = F(z, -\bar{z})$ satisfies $\Delta_{\widehat{\mathbb{C}}} f = -4m(m+1) f$ (and
$-m(m+1) f$ for the unscaled Laplacian) rather than $+4m(m+1) f$, witnessed at $m = 1$,
$F = P_0^{-1}$, $x = 0$. -/
theorem erratum_sphereShadow_eigenvalue_sign :
    let m : ℕ := 1
    let F : holomorphicFunctionsOmega := pfmOmega m 0
    F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) ∧
      sphericalLaplaceSphere (shadowSphereFun F) ((0 : ℂ) : OnePoint ℂ) = -8 ∧
      sphericalLaplaceUnscaled (fun u : ℂ ↦ shadowSphereFun F u) 0 = -2 ∧
      (4 * (m : ℂ) * ((m : ℂ) + 1)) * shadowSphereFun F ((0 : ℂ) : OnePoint ℂ) = 8 ∧
      sphericalLaplaceSphere (shadowSphereFun F) ((0 : ℂ) : OnePoint ℂ) ≠
        (4 * (m : ℂ) * ((m : ℂ) + 1)) * shadowSphereFun F ((0 : ℂ) : OnePoint ℂ) ∧
      sphericalLaplaceUnscaled (fun u : ℂ ↦ shadowSphereFun F u) 0 ≠
        (4 * (m : ℂ) * ((m : ℂ) + 1)) * shadowSphereFun F ((0 : ℂ) : OnePoint ℂ) := by
  intro m F
  have hF : F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) :=
    pfmOmega_mem_eigenspaceOmega m 0
  have hell0 : ellHatC ((0 : ℂ) : OnePoint ℂ) = omegaOrigin :=
    OmegaDomain.ext (by simp [val_ellHatC, negConjOnePoint_coe, omegaOrigin_def])
  have hval0 : shadowSphereFun F ((0 : ℂ) : OnePoint ℂ) = 1 := by
    rw [shadowSphereFun_apply, hell0]
    dsimp only [F]
    rw [coe_pfmOmega_apply, omegaOrigin_def, pfmFun_zero_zero]
    simp
  obtain ⟨hdegS, hdegU⟩ := sphericalLaplaceSphere_shadowSphereFun_degree m hF
  have hS : sphericalLaplaceSphere (shadowSphereFun F) ((0 : ℂ) : OnePoint ℂ) = -8 := by
    have h0 := congrFun hdegS ((0 : ℂ) : OnePoint ℂ)
    rw [h0]; simp only [Pi.smul_apply, smul_eq_mul, hval0]; norm_num [m]
  have hU : sphericalLaplaceUnscaled (fun u : ℂ ↦ shadowSphereFun F u) 0 = -2 := by
    rw [hdegU 0, hval0]; norm_num [m]
  have hC :
      (4 * (m : ℂ) * ((m : ℂ) + 1)) * shadowSphereFun F ((0 : ℂ) : OnePoint ℂ) = 8 := by
    rw [hval0]; norm_num [m]
  refine ⟨hF, hS, hU, hC, ?_, ?_⟩ <;> [rw [hS, hC]; rw [hU, hC]] <;> norm_num

/-- **Erratum 3 (`l.425, 432–433, 1464, 1468`)**: the unscaled spherical and hyperbolic Laplacians
$\Delta_{\widehat{\mathbb{C}}}^{\mathrm{unscaled}} = (1+|z|^2)^2 \partial_z\partial_{\bar{z}}$
and $\Delta_{\mathbb{D}}^{\mathrm{unscaled}} = (1-|z|^2)^2 \partial_z\partial_{\bar{z}}$ have
eigenvalues $\mp m(m+1)$ rather than $\mp 4m(m+1)$ on shadows of $X_{4m(m+1)}(\Omega)$, witnessed
at $m = 1$, $F = P_0^{-1}$, $z = 0$. -/
theorem erratum_laplacian_factor_four :
    let m : ℕ := 1
    let F : holomorphicFunctionsOmega := pfmOmega m 0
    F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) ∧
      sphericalLaplaceUnscaled (fun u : ℂ ↦ shadowSphereFun F u) 0 = -2 ∧
      sphericalLaplaceUnscaled (fun u : ℂ ↦ shadowSphereFun F u) 0 ≠
        -(4 * (m : ℂ) * ((m : ℂ) + 1)) * shadowSphereFun F ((0 : ℂ) : OnePoint ℂ) ∧
      hyperbolicLaplaceUnscaled (discExtend (shadowDiscFun F)) (0 : ℂ) = 2 ∧
      hyperbolicLaplaceUnscaled (discExtend (shadowDiscFun F)) (0 : ℂ) ≠
        (4 * (m : ℂ) * ((m : ℂ) + 1)) * shadowDiscFun F (0 : Complex.UnitDisc) := by
  intro m F
  have hF : F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) :=
    pfmOmega_mem_eigenspaceOmega m 0
  have hellS : ellHatC ((0 : ℂ) : OnePoint ℂ) = omegaOrigin :=
    OmegaDomain.ext (by simp [val_ellHatC, negConjOnePoint_coe, omegaOrigin_def])
  have hellD : ellDisc (0 : Complex.UnitDisc) = omegaOrigin :=
    OmegaDomain.ext (by simp [val_ellDisc, omegaOrigin_def])
  have hvalS : shadowSphereFun F ((0 : ℂ) : OnePoint ℂ) = 1 := by
    rw [shadowSphereFun_apply, hellS]
    dsimp only [F]
    rw [coe_pfmOmega_apply, omegaOrigin_def, pfmFun_zero_zero]
    simp
  have hvalD : shadowDiscFun F (0 : Complex.UnitDisc) = 1 := by
    rw [shadowDiscFun_apply, hellD]
    dsimp only [F]
    rw [coe_pfmOmega_apply, omegaOrigin_def, pfmFun_zero_zero]
    simp
  have hS : sphericalLaplaceUnscaled (fun u : ℂ ↦ shadowSphereFun F u) 0 = -2 := by
    rw [(sphericalLaplaceSphere_shadowSphereFun_degree m hF).2 0, hvalS]; norm_num [m]
  have hD : hyperbolicLaplaceUnscaled (discExtend (shadowDiscFun F)) (0 : ℂ) = 2 := by
    have h0 := (hyperbolicLaplaceDisc_shadowDiscFun_degree m hF).2 0
    rw [Complex.UnitDisc.coe_zero] at h0
    rw [h0, hvalD]
    norm_num [m]
  refine ⟨hF, hS, ?_, hD, ?_⟩
  · rw [hS, hvalS]; norm_num [m]
  · rw [hD, hvalD]; norm_num [m]

/-- **Erratum 4 (`\label{lem:MoebiusGenerators}`, `l.1257–1268`)**: the swap involution
$\mathcal{S}(z, w) = (w, z)$ belongs to $\mathcal{M}$, yet does not belong to the two-coset
subset $\{\varrho_\gamma \circ T_{z,w}\} \cup \{\varrho_\gamma \circ T_{z,w} \circ \mathcal{F}\}$.
-/
theorem erratum_moebiusGenerators_missing_swap :
    omegaSwap ∈ omegaMoebiusSubgroup ∧
      ¬ ∃ (z w : ℂ) (hzw : z * w ≠ 1) (γ : ℂˣ),
        omegaSwap = omegaRho γ * omegaTzw z w hzw ∨
          omegaSwap = omegaRho γ * omegaTzw z w hzw * omegaFlip :=
  ⟨omegaSwap_mem_omegaMoebiusSubgroup, omegaSwap_not_in_twoCosetSet⟩

/-- **Erratum 5a (`\label{lem:scalarproductforautomorphisms}`, `l.1335–1339`, zero cross-ratio
boundary)**: $(p, q) = ((0, 0), (0, 0))$ and $(p', q') = ((0, 0), (1, 0))$ have equal cross ratio
`0`, yet no automorphism $T \in \mathrm{Aut}(\Omega)$ maps $(p, q)$ to $(p', q')$. -/
theorem erratum_crossRatio_boundary_zero :
    let p : OmegaDomain := omegaOrigin
    let q : OmegaDomain := omegaOrigin
    let p' : OmegaDomain := omegaOrigin
    let q' : OmegaDomain := coeProdOmega 1 0 (by simp)
    omegaCrossRatio p q = omegaCrossRatio p' q' ∧
      ¬ ∃ T : OmegaAut, T p = p' ∧ T q = q' := by
  intro p q p' q'
  have h0 : omegaCrossRatio p q = ((0 : ℂ) : OnePoint ℂ) :=
    (omegaCrossRatio_eq_zero_iff p q).mpr (Or.inl rfl)
  have h0' : omegaCrossRatio p' q' = ((0 : ℂ) : OnePoint ℂ) :=
    (omegaCrossRatio_eq_zero_iff p' q').mpr (Or.inr (by simp [p', q']))
  refine ⟨h0.trans h0'.symm, ?_⟩
  rintro ⟨T, hTp, hTq⟩
  have heq : p' = q' := hTp.symm.trans hTq
  have hfst := congrArg OmegaDomain.fst heq
  simp only [p', q', fst_omegaOrigin, fst_coeProdOmega, OnePoint.coe_eq_coe] at hfst
  norm_num at hfst

/-- **Erratum 5b (`\label{lem:scalarproductforautomorphisms}`, `l.1335–1339`, infinity cross-ratio
boundary)**: $(p, q) = ((\infty, \infty), (0, 0))$ and $(p', q') = ((1/2, 0), (2, 2))$ have equal
cross ratio `∞`, yet no Möbius automorphism $T \in \mathcal{M}$ maps $(p, q)$ to $(p', q')$. -/
theorem erratum_crossRatio_boundary_infty :
    let p : OmegaDomain := omegaInfty
    let q : OmegaDomain := omegaOrigin
    let q' : OmegaDomain := coeProdOmega 2 2 (by norm_num)
    let p' : OmegaDomain := coeProdOmega (2⁻¹ : ℂ) 0 (by simp)
    omegaCrossRatio p q = omegaCrossRatio p' q' ∧
      ¬ ∃ T ∈ omegaMoebiusSubgroup, T p = p' ∧ T q = q' := by
  intro p q q' p'
  have hi : omegaCrossRatio p q = (∞ : OnePoint ℂ) :=
    (omegaCrossRatio_eq_infty_iff p q).mpr (Or.inl (by simp [p, q]))
  have hi' : omegaCrossRatio p' q' = (∞ : OnePoint ℂ) :=
    (omegaCrossRatio_eq_infty_iff p' q').mpr
      (Or.inl (by simp [p', q', invOnePoint_coe (two_ne_zero)]))
  refine ⟨hi.trans hi'.symm, ?_⟩
  rintro ⟨T, hT, hTp, hTq⟩
  have hcomm := congrArg (fun f : OmegaAut ↦ f q) (omegaFlip_mul_comm_of_mem_moebius hT)
  simp only [Diffeomorph.mul_apply, q, omegaFlip_omegaOrigin, hTq] at hcomm
  change omegaFlip q' = T p at hcomm
  have hsnd := congrArg OmegaDomain.snd (hTp.symm.trans hcomm.symm)
  simp only [p', q', snd_coeProdOmega, snd_omegaFlip, fst_coeProdOmega,
    invOnePoint_coe (two_ne_zero), OnePoint.coe_eq_coe] at hsnd
  norm_num at hsnd

/-- **Erratum 6 (`\label{cor:Jacobiorthogonalityspherical}`, `l.1151`, and
`\label{eq:SchaudercoefficientSphere}`, `l.1167`)**:
(a) For $m = 1, n = -1$, $\langle Q_{-1}^{-1}, Q_{-1}^{-1} \rangle_{\mathbb{S}_{\mathbb{R}}^2}
= 1/6 \ne 0$, requiring $|n|$ in place of $n$ in the binomial coefficients;
(b) For $Q = Q_0^0$ and index $u = (0, 0)$, the Schauder coefficient is $c_{0,0}(Q) = 1$, whereas
the printed $(2m+1)/2$ formula evaluates to $1/2 \ne 1$. -/
theorem erratum_sPFM_orthogonality_and_schauderCoeff :
    let Q : holomorphicFunctionsSphere := spfmSphere 0 0
    let u : pfmIndex := ⟨(0, 0), by simp⟩
    sphereInner (spfmSphere 1 (-1)) (spfmSphere 1 (-1)) = 1 / 6 ∧
      sphereInner (spfmSphere 1 (-1)) (spfmSphere 1 (-1)) ≠ 0 ∧
      spfmSchauderBasis.coord u Q = 1 ∧
      ((2 * (0 : ℂ) + 1) / 2 * (((0 : ℕ).choose 0 : ℕ) : ℂ)⁻¹ *
        (((0 + 0).choose 0 : ℕ) : ℂ)) * sphereInner Q (spfmSphere 0 0) = 1 / 2 ∧
      spfmSchauderBasis.coord u Q ≠
        ((2 * (0 : ℂ) + 1) / 2 * (((0 : ℕ).choose 0 : ℕ) : ℂ)⁻¹ *
          (((0 + 0).choose 0 : ℕ) : ℂ)) * sphereInner Q (spfmSphere 0 0) := by
  intro Q u
  have horth : sphereInner (spfmSphere 1 (-1)) (spfmSphere 1 (-1)) = 1 / 6 := by
    rw [sphereInner_spfmSphere_self]; norm_num
  have hcoord : spfmSchauderBasis.coord u Q = 1 := by
    rw [spfmSchauderBasis_coord_apply, show Q = spfmSphere 0 0 from rfl,
      holomorphicOmegaEquivSphere_symm_spfmSphere]
    change pfmCoeff u.1.1 u.1.2 (pfmOmega u.1.1 u.1.2) = 1
    rw [pfmCoeff_pfmOmega u u, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hQ_inner : sphereInner Q (spfmSphere 0 0) = 1 := by
    dsimp only [Q]; rw [sphereInner_spfmSphere_self]; norm_num
  have hprint : ((2 * (0 : ℂ) + 1) / 2 * (((0 : ℕ).choose 0 : ℕ) : ℂ)⁻¹ *
      (((0 + 0).choose 0 : ℕ) : ℂ)) * sphereInner Q (spfmSphere 0 0) = 1 / 2 := by
    rw [hQ_inner]; norm_num
  refine ⟨horth, ?_, hcoord, hprint, ?_⟩
  · rw [horth]; norm_num
  · rw [hcoord, hprint]; norm_num

/-- **Erratum 7 (`\label{lem:Pullbackproposition}`, `l.1367`)**: for $T = T_\psi \circ
\mathcal{S}$ with $\psi(z) = z - 1$, $m = 1$, and $p = (2, 0)$, the true value
$P_0^{-1}(T(p)) = -3$, whereas the source's unswapped formula evaluated at
$(\psi^{-1}(0), 1/\psi^{-1}(\infty)) = (1, 0)$ yields $1 \ne -3$. -/
theorem erratum_pullbackProposition_swap :
    let m : ℕ := 1
    let A : GL (Fin 2) ℂ :=
      GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![1, (-1 : ℂ)], ![0, 1]]) (by simp)
    let ψ : RiemannSphereAut := Diffeomorph.constSmul 𝓘(ℂ) ω A
    let T : OmegaAut := inducedOmegaAut ψ * omegaSwap
    let p : OmegaDomain := coeProdOmega 2 0 (by simp)
    let q₀ : OmegaDomain :=
      OmegaDomain.mk (ψ⁻¹ ((0 : ℂ) : OnePoint ℂ), invOnePoint (ψ⁻¹ (∞ : OnePoint ℂ)))
        (mem_omegaSet_inv_inducedOmegaAut_origin ψ)
    pfmFun m 0 (T p) = -3 ∧
      (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (-1 : ℂ) ^ j.natAbs * (((m + j.natAbs).choose j.natAbs : ℕ) : ℂ) /
          ((m.choose j.natAbs : ℕ) : ℂ) * pfmFun m (-j) q₀ * pfmFun m j p) = 1 ∧
      pfmFun m 0 (T p) ≠
        ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          (-1 : ℂ) ^ j.natAbs * (((m + j.natAbs).choose j.natAbs : ℕ) : ℂ) /
            ((m.choose j.natAbs : ℕ) : ℂ) * pfmFun m (-j) q₀ * pfmFun m j p := by
  intro m A ψ T p q₀
  have hψ_coe : ∀ z : ℂ, ψ (z : OnePoint ℂ) = ((z - 1 : ℂ) : OnePoint ℂ) := fun z ↦ by
    dsimp only [ψ]
    simp [A, smul_some_eq_ite, sub_eq_add_neg]
  have hψ_inf : ψ (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
    dsimp only [ψ]
    simp [A, smul_infty_eq_ite]
  have hψ_inv_zero : ψ⁻¹ ((0 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
    change ψ.symm ((0 : ℂ) : OnePoint ℂ) = _
    rw [show ((0 : ℂ) : OnePoint ℂ) = ((1 - 1 : ℂ) : OnePoint ℂ) by norm_num, ← hψ_coe 1]
    exact ψ.left_inv ((1 : ℂ) : OnePoint ℂ)
  have hψ_inv_inf : ψ⁻¹ (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
    change ψ.symm (∞ : OnePoint ℂ) = _
    nth_rw 1 [← hψ_inf]
    exact ψ.left_inv (∞ : OnePoint ℂ)
  have hq₀ : q₀ = coeProdOmega 1 0 (by simp) :=
    OmegaDomain.ext (Prod.ext (by simp [q₀, hψ_inv_zero]) (by simp [q₀, hψ_inv_inf]))
  have hTp : T p = coeProdOmega (-1) (-2) (by norm_num) := by
    refine OmegaDomain.ext (Prod.ext ?_ ?_)
    · change (inducedOmegaAut ψ (omegaSwap p)).fst = _
      rw [fst_inducedOmegaAut, fst_omegaSwap, snd_coeProdOmega, hψ_coe]; norm_num
    · change (inducedOmegaAut ψ (omegaSwap p)).snd = _
      rw [snd_inducedOmegaAut, snd_omegaSwap, fst_coeProdOmega, invOnePoint_coe two_ne_zero,
        hψ_coe, show (2⁻¹ - 1 : ℂ) = -2⁻¹ by norm_num, invOnePoint_coe (by norm_num)]
      norm_num
  have hLHS : pfmFun m 0 (T p) = -3 := by
    rw [hTp, pfmFun_coeProd, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      pfmChart00_of_nonneg 1 0 (Nat.zero_le 1)]
    simp [Finset.sum_range_succ]
    norm_num
  -- Note: for `j ≥ 0`, `(-1)^j * (m+j).choose j / m.choose j` equals the source's Pochhammer
  -- ratio `(-m-j)_j / (m-j+1)_j`; at `j = -1`, `pfmFun 1 (-(-1)) q₀ = pfmFun 1 1 (1, 0) = 0`.
  have hIcc : Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} := by decide
  have hp1_q₀ : pfmFun 1 1 (coeProdOmega 1 0 (by simp)) = 0 := by
    rw [pfmFun_coeProd, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      pfmChart00_of_nonneg 1 1 le_rfl]
    simp
  have hp0_q₀ : pfmFun 1 0 (coeProdOmega 1 0 (by simp)) = 1 := by
    rw [pfmFun_coeProd, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      pfmChart00_of_nonneg 1 0 (Nat.zero_le 1)]
    simp [Finset.sum_range_succ]
  have hp0_p : pfmFun 1 0 p = 1 := by
    dsimp only [p]
    rw [pfmFun_coeProd, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      pfmChart00_of_nonneg 1 0 (Nat.zero_le 1)]
    simp [Finset.sum_range_succ]
  have hp1_p : pfmFun 1 1 p = 0 := by
    dsimp only [p]
    rw [pfmFun_coeProd, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      pfmChart00_of_nonneg 1 1 le_rfl]
    simp
  have hRHS : (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      (-1 : ℂ) ^ j.natAbs * (((m + j.natAbs).choose j.natAbs : ℕ) : ℂ) /
        ((m.choose j.natAbs : ℕ) : ℂ) * pfmFun m (-j) q₀ * pfmFun m j p) = 1 := by
    dsimp only [m]
    simp only [Nat.cast_one]
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hq₀]
    simp only [neg_neg, neg_zero, hp1_q₀, hp0_q₀, hp0_p, hp1_p]
    norm_num
  refine ⟨hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]; norm_num

/-- **Erratum 8 (`l.1464, 1468, 1539`)**: $X_{4m(m+1)}(\mathbb{D}) \not\subseteq
\mathcal{A}(\mathbb{D})$, witnessed at $m = 0$ by the coordinate function $f(z) = z$ on
$\mathbb{D}$, which is harmonic ($\Delta_{\mathbb{D}} f = 0$) yet cannot extend to any
holomorphic function on $\Omega$ (along $(z, 2)$ it equals $z$, blowing up at $(\infty, 2) \in
\Omega$). -/
theorem erratum_eigenspaceDisc_not_subset_shadowAlgebraDisc :
    let f : smoothFunctionsDisc :=
      ⟨⟨fun z : Complex.UnitDisc ↦ (z : ℂ), Complex.UnitDisc.continuous_coe⟩, by
        rw [mem_smoothFunctionsDisc_iff, isSmoothDisc_iff_exists_contDiffOn]
        exact ⟨id, contDiff_id.contDiffOn, fun _ ↦ rfl⟩⟩
    f ∈ eigenspaceDisc (4 * (0 : ℂ) * ((0 : ℂ) + 1)) ∧ f ∉ shadowAlgebraDisc := by
  intro f
  have hEig : f ∈ eigenspaceDisc (4 * (0 : ℂ) * ((0 : ℂ) + 1)) := by
    rw [mem_eigenspaceDisc_iff]
    ext z
    simp only [Pi.smul_apply, smul_eq_mul, zero_add]
    rw [hyperbolicLaplaceDisc_eq_of_eq (⇑(f : C(Complex.UnitDisc, ℂ))) (g := id)
        (fun _ ↦ rfl) z,
      hyperbolicLaplaceChart_def]
    have hZBar : wirtingerZBar (id : ℂ → ℂ) = 0 := by
      ext u
      have hfd : fderiv ℝ (id : ℂ → ℂ) u = ContinuousLinearMap.id ℝ ℂ :=
        (hasFDerivAt_id u).fderiv
      rw [wirtingerZBar_def, hfd]
      simp only [ContinuousLinearMap.id_apply, Pi.zero_apply]
      calc (2 : ℂ)⁻¹ * (1 + Complex.I * Complex.I)
          = (2 : ℂ)⁻¹ * (1 + Complex.I ^ 2) := by ring
        _ = 0 := by rw [Complex.I_sq]; norm_num
    rw [wirtingerZZBar_def, hZBar, wirtingerZ_def]
    simp
  refine ⟨hEig, fun hf ↦ ?_⟩
  obtain ⟨F, hF⟩ := mem_shadowAlgebraDisc_iff.mp hf
  let H : ℂ × ℂ → ℂ := fun q ↦ (F : C(OmegaDomain, ℂ)) (chart00Fun q) - q.1
  have hH_diff : DifferentiableOn ℂ H affineOmegaSet :=
    (mem_holomorphicFunctionsOmega_iff.mp F.2).differentiableOn_chart00.sub
      differentiable_fst.differentiableOn
  have hdiag : ∀ᶠ z : ℂ in 𝓝 0, H (z, conj z) = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    have hzw : (z, conj z) ∈ affineOmegaSet := by
      rw [mem_affineOmegaSet_iff, ← mem_omegaSet_coe_coe_iff]
      have hnz : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      exact mem_omegaSet_of_norm_lt_one hnz (by simpa using hnz)
    let zd : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
    have hch : chart00Fun (z, conj z) = ellDisc zd := by
      rw [chart00Fun_apply hzw]
      exact OmegaDomain.ext (by simp [zd, val_ellDisc])
    have hFe := congrArg (fun g : smoothFunctionsDisc ↦ (g : C(Complex.UnitDisc, ℂ)) zd) hF
    simp only [shadowDiscAlgHom_apply, shadowDiscFun_apply] at hFe
    change (F : C(OmegaDomain, ℂ)) (chart00Fun (z, conj z)) - z = 0
    rw [hch, hFe]
    simp [f, zd]
  have hnhds := eq_zero_of_eqOn_diagonal_nhds isOpen_affineOmegaSet hH_diff (by simp) hdiag
  rw [map_zero] at hnhds
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  let r : ℝ := min δ (1 / 4)
  have hr : 0 < r := lt_min hδ (by norm_num)
  have hball_r : ∀ z ∈ Metric.ball (0 : ℂ) r, H (z, 2) = 0 := fun z hz ↦ by
    have hz_lt : ‖z‖ < r := mem_ball_zero_iff.mp hz
    have hsub : ∀ w ∈ Metric.ball (0 : ℂ) 3, (z, w) ∈ affineOmegaSet := fun w hw ↦ by
      rw [mem_affineOmegaSet_iff]
      intro hzw
      have hnorm : ‖z * w‖ < 1 := by
        rw [norm_mul]
        have hw_lt : ‖w‖ < 3 := mem_ball_zero_iff.mp hw
        have hz14 : ‖z‖ < 1 / 4 := hz_lt.trans_le (min_le_right _ _)
        nlinarith [norm_nonneg z, norm_nonneg w]
      linarith [show ‖z * w‖ = 1 by rw [hzw, norm_one]]
    have han : AnalyticOnNhd ℂ (fun w : ℂ ↦ H (z, w)) (Metric.ball 0 3) :=
      DifferentiableOn.analyticOnNhd
        (hH_diff.comp ((differentiable_const z).prodMk differentiable_id).differentiableOn hsub)
        Metric.isOpen_ball
    have hev0 : (fun w : ℂ ↦ H (z, w)) =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
      have hw_lt : ‖w‖ < r := mem_ball_zero_iff.mp hw
      have hprod : (z, w) ∈ Metric.ball ((0 : ℂ), (0 : ℂ)) δ := by
        rw [mem_ball_iff_norm, show ((0 : ℂ), (0 : ℂ)) = 0 from rfl, sub_zero, Prod.norm_def,
          max_lt_iff]
        exact ⟨hz_lt.trans_le (min_le_left _ _), hw_lt.trans_le (min_le_left _ _)⟩
      exact hδ_ball hprod
    exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 3).isPreconnected (mem_ball_self (by norm_num)) hev0
      (by norm_num : (2 : ℂ) ∈ Metric.ball (0 : ℂ) 3)
  let g : ℂ → ℂ := fun z ↦ H (z, 2)
  let U₁ : Set ℂ := {z : ℂ | 0 < z.im}
  have hU₁_open : IsOpen U₁ := isOpen_lt continuous_const Complex.continuous_im
  have hU₁_conv : Convex ℝ U₁ := fun x hx y hy a b _ _ hab ↦ by
    simp only [U₁, Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] at hx hy ⊢
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ a by assumption) with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; nlinarith
    · nlinarith [show (0 : ℝ) ≤ b by assumption]
  have hU₁_sub : ∀ z ∈ U₁, (z, (2 : ℂ)) ∈ affineOmegaSet := fun z hz ↦ by
    rw [mem_affineOmegaSet_iff]
    intro hzw
    have him : (z * 2).im = (1 : ℂ).im := congrArg Complex.im hzw
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_im] at him
    have hz_im : 0 < z.im := hz
    linarith
  have hg₁ : AnalyticOnNhd ℂ g U₁ :=
    DifferentiableOn.analyticOnNhd
      (hH_diff.comp (differentiable_id.prodMk (differentiable_const 2)).differentiableOn hU₁_sub)
      hU₁_open
  let z₁ : ℂ := ((r / 2 : ℝ) : ℂ) * Complex.I
  have hz₁_U₁ : z₁ ∈ U₁ := by
    simp only [U₁, Set.mem_ofPred_eq, z₁, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
    linarith
  have hz₁_ball : z₁ ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    simp only [z₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ r / 2),
      Complex.norm_I, mul_one]
    linarith
  have hev₁ : g =ᶠ[𝓝 z₁] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz₁_ball] with z hz
    exact hball_r z hz
  have hU₁_zero : Set.EqOn g 0 U₁ :=
    hg₁.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU₁_conv.isPreconnected hz₁_U₁ hev₁
  let U₂ : Set ℂ := {z : ℂ | 1 < z.re}
  have hU₂_open : IsOpen U₂ := isOpen_lt continuous_const Complex.continuous_re
  have hU₂_conv : Convex ℝ U₂ := fun x hx y hy a b ha hb hab ↦ by
    simp only [U₂, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp; linarith
    · have h1 : a * 1 < a * x.re := mul_lt_mul_of_pos_left hx ha_pos
      have h2 : b * 1 ≤ b * y.re := mul_le_mul_of_nonneg_left hy.le hb
      linarith
  have hU₂_sub : ∀ z ∈ U₂, (z, (2 : ℂ)) ∈ affineOmegaSet := fun z hz ↦ by
    rw [mem_affineOmegaSet_iff]
    intro hzw
    have hre : (z * 2).re = (1 : ℂ).re := congrArg Complex.re hzw
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re] at hre
    have hz_re : 1 < z.re := hz
    linarith
  have hg₂ : AnalyticOnNhd ℂ g U₂ :=
    DifferentiableOn.analyticOnNhd
      (hH_diff.comp (differentiable_id.prodMk (differentiable_const 2)).differentiableOn hU₂_sub)
      hU₂_open
  let z₂ : ℂ := 2 + Complex.I
  have hz₂_U₁ : z₂ ∈ U₁ := by simp [U₁, z₂]
  have hz₂_U₂ : z₂ ∈ U₂ := by simp [U₂, z₂]
  have hev₂ : g =ᶠ[𝓝 z₂] 0 := by
    filter_upwards [hU₁_open.mem_nhds hz₂_U₁] with z hz
    exact hU₁_zero hz
  have hU₂_zero : Set.EqOn g 0 U₂ :=
    hg₂.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU₂_conv.isPreconnected hz₂_U₂ hev₂
  let u : ℕ → ℂ := fun n ↦ ((n + 2 : ℕ) : ℂ)⁻¹
  have hu_tendsto : Tendsto (fun n : ℕ ↦ (u n, (2 : ℂ))) atTop (𝓝 ((0 : ℂ), (2 : ℂ))) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop := by
      simpa using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hnat
    have hc : Tendsto u atTop (𝓝 (0 : ℂ)) := by
      have hc' := (Complex.continuous_ofReal.tendsto 0).comp hinv
      simpa [u, Function.comp_def, Complex.ofReal_inv, Complex.ofReal_natCast] using hc'
    exact hc.prodMk_nhds tendsto_const_nhds
  have hF_cont : ContinuousAt (fun q : ℂ × ℂ ↦ (F : C(OmegaDomain, ℂ)) (chart10Fun q)) (0, 2) :=
    (F : C(OmegaDomain, ℂ)).continuous.continuousAt.comp
      (continuousOn_chart10Fun.continuousAt
        (isOpen_coeInvOmegaSet.mem_nhds (by simp : ((0 : ℂ), (2 : ℂ)) ∈ coeInvOmegaSet)))
  have hF_lim : Tendsto (fun n : ℕ ↦ ‖(F : C(OmegaDomain, ℂ)) (chart10Fun (u n, 2))‖)
      atTop (𝓝 ‖(F : C(OmegaDomain, ℂ)) (chart10Fun (0, 2))‖) :=
    (hF_cont.tendsto.comp hu_tendsto).norm
  have hval_n : ∀ n : ℕ,
      (F : C(OmegaDomain, ℂ)) (chart10Fun (u n, 2)) = ((n + 2 : ℕ) : ℂ) := fun n ↦ by
    have hun_ne0 : u n ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have hun_ne2 : (u n, (2 : ℂ)) ∈ coeInvOmegaSet := by
      rw [mem_coeInvOmegaSet_iff]
      intro h
      have hnorm := congrArg (‖·‖) h
      have hle : ‖u n‖ ≤ 1 := by
        simp only [u, norm_inv, Complex.norm_natCast]
        exact inv_le_one_of_one_le₀ (by norm_cast; omega)
      norm_num at hnorm
      linarith
    have hx_mem : ((n + 2 : ℕ) : ℂ) ∈ U₂ := by
      simp [U₂]; norm_cast; omega
    have hchart : chart10Fun (u n, 2) = chart00Fun (((n + 2 : ℕ) : ℂ), 2) := by
      rw [chart10Fun_apply hun_ne2, chart00Fun_apply (hU₂_sub _ hx_mem)]
      apply OmegaDomain.ext
      rw [val_invCoeProdOmega, val_coeProdOmega, OnePoint.invChart_symm_of_ne_zero hun_ne0]
      simp [u]
    have hgn : g ((n + 2 : ℕ) : ℂ) = 0 := hU₂_zero hx_mem
    dsimp only [g, H] at hgn
    rw [hchart]
    exact sub_eq_zero.mp hgn
  have hnorm_tendsto : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop
      (𝓝 ‖(F : C(OmegaDomain, ℂ)) (chart10Fun (0, 2))‖) := by
    refine hF_lim.congr fun n ↦ ?_
    rw [hval_n n, Complex.norm_natCast]
  have hbound := tendsto_atTop.mp (by
    simpa using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds :
      Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop)
    (‖(F : C(OmegaDomain, ℂ)) (chart10Fun (0, 2))‖ + 1)
  have hsmall := Metric.tendsto_nhds.mp hnorm_tendsto 1 zero_lt_one
  obtain ⟨N, hN⟩ := (hbound.and hsmall).exists
  rw [Real.dist_eq, abs_lt] at hN
  linarith

/-- **Erratum 9 (`\label{eq:zonalonsphere}`, `l.1479`, and `l.1524`)**: both
$Z_m^{\widehat{\mathbb{C}}}(z, u)$ and $Z_m^{\mathbb{D}}(z, u)$ equal
$(2m + 1) P_m^{(0, 0)}(\langle \mathbf{x}, \mathbf{y}\rangle)$ without an extra $(-1)^m$ factor,
witnessed at $m = 1$ on the diagonal $z = u = 0$. -/
theorem erratum_zonalSphere_zonalDisc_sign :
    zonalSphere 1 ((0 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) = 3 ∧
      zonalDisc 1 0 0 = 3 ∧
      (2 * (1 : ℂ) + 1) * (-1 : ℂ) ^ 1 * (Polynomial.jacobiPoly ℂ 0 0 1).eval 1 = -3 ∧
      zonalSphere 1 ((0 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) ≠
        (2 * (1 : ℂ) + 1) * (-1 : ℂ) ^ 1 * (Polynomial.jacobiPoly ℂ 0 0 1).eval 1 ∧
      zonalDisc 1 0 0 ≠
        (2 * (1 : ℂ) + 1) * (-1 : ℂ) ^ 1 * (Polynomial.jacobiPoly ℂ 0 0 1).eval 1 := by
  have hS : zonalSphere 1 ((0 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) = 3 := by
    rw [zonalSphere_self]; norm_num
  have hD : zonalDisc 1 0 0 = 3 := by rw [zonalDisc_self]; norm_num
  have hJ : (2 * (1 : ℂ) + 1) * (-1 : ℂ) ^ 1 * (Polynomial.jacobiPoly ℂ 0 0 1).eval 1 = -3 := by
    rw [Polynomial.eval_one_jacobiPoly]; simp; norm_num
  refine ⟨hS, hD, hJ, ?_, ?_⟩ <;> [rw [hS, hJ]; rw [hD, hJ]] <;> norm_num

/-- **Erratum 10 (`\label{cor:zonalpropertieshyp}`(f), `l.1535`)**: the hyperbolic zonal
reproducing expansion requires the alternating sign $(-1)^{|j|}$ (equivalently evaluating
$\overline{e_j(-u)}$ rather than $\overline{e_j(u)}$), witnessed for $m = 1$ at $z = u = 1/2$
and the orthonormal PFM basis $F_j = Y_j^{-1}$, where $\sum_{|j| \le 1} |e_j(1/2)|^2 = 41/3
\ne 3 = Z_1^{\mathbb{D}}(1/2, 1/2)$. -/
theorem erratum_zonalDisc_onb_sum :
    let idx : {n : ℤ // n ∈ Finset.Icc (-1 : ℤ) 1} → pfmIndex := fun j ↦
      ⟨(1, j.1), by rcases Finset.mem_Icc.mp j.2 with ⟨h1, h2⟩; omega⟩
    let F : {n : ℤ // n ∈ Finset.Icc (-1 : ℤ) 1} → holomorphicFunctionsOmega :=
      fun j ↦ orthonormalPFM (idx j)
    let e : {n : ℤ // n ∈ Finset.Icc (-1 : ℤ) 1} → smoothFunctionsDisc :=
      fun j ↦ shadowDiscAlgHom (F j)
    let z : Complex.UnitDisc := ⟨(1 / 2 : ℂ), by norm_num⟩
    (∀ j k, omegaPairing (F j) (F k) = if j = k then 1 else 0) ∧
      zonalDisc 1 z z = 3 ∧
      (∑ j, conj ((e j : C(Complex.UnitDisc, ℂ)) z) * (e j : C(Complex.UnitDisc, ℂ)) z) =
        41 / 3 ∧
      zonalDisc 1 z z ≠
        ∑ j, conj ((e j : C(Complex.UnitDisc, ℂ)) z) * (e j : C(Complex.UnitDisc, ℂ)) z := by
  intro idx F e z
  have horth : ∀ j k, omegaPairing (F j) (F k) = if j = k then 1 else 0 := fun j k ↦ by
    dsimp only [F]
    rw [omegaPairing_orthonormalPFM (idx j) (idx k)]
    have hiff : idx j = idx k ↔ j = k :=
      ⟨fun h ↦ Subtype.ext (congrArg (fun u : pfmIndex ↦ u.1.2) h),
        fun h ↦ pfmIndex.ext rfl (congrArg Subtype.val h)⟩
    simp only [hiff]
  have hzonal : zonalDisc 1 z z = 3 := by rw [zonalDisc_self]; norm_num
  have hterm : ∀ j : {n : ℤ // n ∈ Finset.Icc (-1 : ℤ) 1},
      conj ((e j : C(Complex.UnitDisc, ℂ)) z) * (e j : C(Complex.UnitDisc, ℂ)) z =
        ((2 * (1 : ℝ) + 1) * ((1 + j.1.natAbs).choose j.1.natAbs : ℝ) /
          ((1 : ℕ).choose j.1.natAbs : ℝ) : ℂ) *
          (conj (pfmFun 1 j.1 (ellDisc z)) * pfmFun 1 j.1 (ellDisc z)) := fun j ↦ by
    have hez : (e j : C(Complex.UnitDisc, ℂ)) z =
        orthonormalPFMScale 1 j.1 * pfmFun 1 j.1 (ellDisc z) := by
      dsimp only [e, F]
      rw [shadowDiscAlgHom_apply, shadowDiscFun_apply, coe_orthonormalPFM_apply]
    have hscale : conj (orthonormalPFMScale 1 j.1) * orthonormalPFMScale 1 j.1 =
        (((2 * (1 : ℝ) + 1) * ((1 + j.1.natAbs).choose j.1.natAbs : ℝ) /
          ((1 : ℕ).choose j.1.natAbs : ℝ) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
      have hnormsq := norm_sq_orthonormalPFMScale (idx j)
      dsimp only [idx] at hnormsq
      rw [Nat.cast_one] at hnormsq
      exact congrArg Complex.ofReal hnormsq
    rw [hez, map_mul]
    calc (conj (orthonormalPFMScale 1 j.1) * conj (pfmFun 1 j.1 (ellDisc z))) *
          (orthonormalPFMScale 1 j.1 * pfmFun 1 j.1 (ellDisc z))
        = (conj (orthonormalPFMScale 1 j.1) * orthonormalPFMScale 1 j.1) *
            (conj (pfmFun 1 j.1 (ellDisc z)) * pfmFun 1 j.1 (ellDisc z)) := by ring
      _ = _ := by rw [hscale]; push_cast; rfl
  have hell : ellDisc z = coeProdOmega (1 / 2 : ℂ) (1 / 2 : ℂ) (by norm_num) :=
    OmegaDomain.ext (by
      rw [val_ellDisc, val_coeProdOmega, show (z : ℂ) = 1 / 2 from rfl]
      simp [map_ofNat])
  have hp0 : pfmFun 1 0 (ellDisc z) = 5 / 3 := by
    rw [hell, pfmFun_coeProd, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      pfmChart00_of_nonneg 1 0 (Nat.zero_le 1)]
    simp [Finset.sum_range_succ]
    norm_num
  have hp1 : pfmFun 1 1 (ellDisc z) = -2 / 3 := by
    rw [hell, pfmFun_coeProd, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      pfmChart00_of_nonneg 1 1 le_rfl]
    simp; norm_num
  have hpm1 : pfmFun 1 (-1) (ellDisc z) = -2 / 3 := by
    rw [hell, pfmFun_coeProd, show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl,
      pfmChart00_of_nonpos 1 1 le_rfl]
    simp; norm_num
  have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  have hsum : (∑ j : {n : ℤ // n ∈ Finset.Icc (-1 : ℤ) 1},
      conj ((e j : C(Complex.UnitDisc, ℂ)) z) * (e j : C(Complex.UnitDisc, ℂ)) z) = 41 / 3 := by
    simp_rw [hterm]
    rw [Finset.sum_coe_sort (Finset.Icc (-1 : ℤ) 1) (fun n : ℤ ↦
        ((2 * (1 : ℝ) + 1) * ((1 + n.natAbs).choose n.natAbs : ℝ) /
          ((1 : ℕ).choose n.natAbs : ℝ) : ℂ) *
          (conj (pfmFun 1 n (ellDisc z)) * pfmFun 1 n (ellDisc z))),
      hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hpm1, hp0, hp1]
    simp only [map_div₀, map_neg, map_ofNat]
    norm_num
  refine ⟨horth, hzonal, hsum, ?_⟩
  rw [hzonal, hsum]; norm_num

end

end Papers.arxiv_2312_12931

end
