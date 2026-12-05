module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Blom, Stefan Engblom, "Morphological
   stability for in silico models of avascular tumors", arXiv:2309.07889,
   https://arxiv.org/abs/2309.07889, DOI: https://doi.org/10.1007/s11538-024-01297-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07889.DispersionRelation

/-!
# 2D Planar Dispersion Derivation, Constructive Witnesses, and Erratum 2

Formalization of the genuine 2D planar derivation of the linear morphological stability dispersion
relation, constructive joint non-vacuity of the coupled oxygen--pressure perturbation systems,
stationary witness on `standardStationaryParams`, and Erratum 2 (`main.tex` lines 1179–1184) from
Section 3.2 of Erik Blom and Stefan Engblom, *Morphological stability for in silico models of
avascular tumors* (`arXiv:2309.07889`, `main.tex` lines 1054–1239).

## Main declarations

- **2D planar derivation (`subsec:linear_stability_analysis`)**:
  `Papers.«arxiv-2309.07889».linear_stability_dispersion_planar`.
- **Constructive joint non-vacuity & stationary witness**:
  `Papers.«arxiv-2309.07889».pressure_perturbation_coefficients_exists`,
  `Papers.«arxiv-2309.07889».pressure_perturbation_coefficients_rn_zero_exists`,
  `Papers.«arxiv-2309.07889».dispersion_standardStationary_witness`.
- **Erratum 2 (`main.tex` lines 1179–1184)**:
  `Papers.«arxiv-2309.07889».erratum_2_printed_deriv_jump_sign`,
  `Papers.«arxiv-2309.07889».erratum_2_standardStationary_counterexample`.

## Source correspondence

- `main.tex` (`\label{subsec:linear_stability_analysis}`):
  - `\label{eq:dispersion_relation_explicit}`: `linear_stability_dispersion_planar`,
    `pressure_perturbation_coefficients_exists`,
    `pressure_perturbation_coefficients_rn_zero_exists`, `dispersion_standardStationary_witness`.
  - `\label{eq:perturbation_derivative-continuity_relations}` (lines 1179–1184):
    `erratum_2_printed_deriv_jump_sign`, `erratum_2_standardStationary_counterexample`.

## Formalization notes

2. `main.tex` lines 1179–1184 (`eq:perturbation_derivative-continuity_relations`): the printed
   derivative-continuity equations at `r_q` and `r_n` write `p^(p)''(r_q) - p^(q)''(r_q)` and
   `p^(q)''(r_n) - p^(n)''(r_n)`, reversing the sign `q₂'' - q₁''` of
   `\label{lemma:continuous_derivative}`.
   This sign reversal flips `- innerPerturbationTerm` in `\label{eq:dispersion_relation_explicit}`
   to `+ innerPerturbationTerm`, strictly increasing `Λ(2)` on `standardStationaryParams` and
   `standardStationaryRadii` (`erratum_2_printed_deriv_jump_sign`,
   `erratum_2_standardStationary_counterexample`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_07889

open EuclideanGeometry Filter InnerProductSpace Topology
open scoped Gradient RealInnerProductSpace

/-! ### 1. Genuine 2D Planar Derivation of the Dispersion Relation -/

section PlanarDispersion

private lemma planarRadialPert_conds {q q' : ℝ → ℝ} {k : ℕ} {a₁ a₂ r ζ : ℝ} (hr : 0 < r)
    (hq : ∀ᶠ s in 𝓝 r, HasDerivAt q (q' s) s) :
    (∀ᶠ ε in 𝓝 0, DifferentiableAt ℝ (fun x ↦ q ‖x‖ + ε * planarHarmonicMode k a₁ a₂ x)
      (perturbedCurve r ζ k ε 0)) ∧
    (∀ᶠ ε in 𝓝 0, (fun s ↦ q ‖s • polarUnitVec 0‖ +
      ε * planarHarmonicMode k a₁ a₂ (s • polarUnitVec 0)) =ᶠ[𝓝 (perturbedRadius r ζ k ε 0)]
      fun s ↦ q s + ε * planarRadialAmp k a₁ a₂ s * Real.cos (k * 0)) ∧
    (∀ᶠ ε in 𝓝 0, (fun ψ ↦ q ‖perturbedRadius r ζ k ε 0 • polarUnitVec ψ‖ +
      ε * planarHarmonicMode k a₁ a₂ (perturbedRadius r ζ k ε 0 • polarUnitVec ψ)) =ᶠ[𝓝 0]
      fun ψ ↦ q (perturbedRadius r ζ k ε 0) +
        ε * planarRadialAmp k a₁ a₂ (perturbedRadius r ζ k ε 0) * Real.cos (k * ψ)) := by
  have hR_tend : Tendsto (fun ε ↦ perturbedRadius r ζ k ε 0) (𝓝 0) (𝓝 r) := by
    simpa [perturbedRadius_zero] using
      (hasDerivAt_perturbedRadius_eps r ζ k 0 0).continuousAt.tendsto
  have hR_pos : ∀ᶠ ε in 𝓝 0, 0 < perturbedRadius r ζ k ε 0 := hR_tend (eventually_gt_nhds hr)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hR_pos, hR_tend hq] with ε hRpos hqR
    have hpt : perturbedCurve r ζ k ε 0 ≠ 0 := by
      intro h
      have hnorm : ‖perturbedCurve r ζ k ε 0‖ = 0 := by simp [h]
      rw [perturbedCurve_def, norm_smul, norm_polarUnitVec, mul_one,
        Real.norm_of_nonneg hRpos.le] at hnorm
      exact hRpos.ne' hnorm
    have hnorm : ‖perturbedCurve r ζ k ε 0‖ = perturbedRadius r ζ k ε 0 := by
      rw [perturbedCurve_def, norm_smul, norm_polarUnitVec, mul_one, Real.norm_of_nonneg hRpos.le]
    have hq_norm : HasDerivAt q (q' ‖perturbedCurve r ζ k ε 0‖) ‖perturbedCurve r ζ k ε 0‖ := by
      rw [hnorm]; exact hqR
    have hq_grad := hasGradientAt_comp_norm hpt hq_norm
    have hm_diff := (harmonicAt_planarHarmonicMode k a₁ a₂ hpt).1.differentiableAt (by norm_num)
    exact hq_grad.differentiableAt.add (hm_diff.const_mul ε)
  · filter_upwards [hR_pos] with ε hRpos
    filter_upwards [eventually_gt_nhds hRpos] with s hs
    have hnorm : ‖s • polarUnitVec 0‖ = s := by
      rw [norm_smul, norm_polarUnitVec, mul_one, Real.norm_of_nonneg hs.le]
    rw [hnorm, planarHarmonicMode_polar k a₁ a₂ s 0]; ring
  · filter_upwards [hR_pos] with ε hRpos
    refine Eventually.of_forall fun ψ ↦ ?_
    dsimp only
    have hnorm : ‖perturbedRadius r ζ k ε 0 • polarUnitVec ψ‖ = perturbedRadius r ζ k ε 0 := by
      rw [norm_smul, norm_polarUnitVec, mul_one, Real.norm_of_nonneg hRpos.le]
    rw [hnorm, planarHarmonicMode_polar k a₁ a₂ _ ψ]; ring

private lemma perturbed_planar_eval_eq {q : ℝ → ℝ} {r ζ : ℝ} {k : ℕ} {a₁ a₂ : ℝ} (hr : 0 < r) :
    (fun ε ↦ q ‖perturbedCurve r ζ k ε 0‖ +
      ε * planarHarmonicMode k a₁ a₂ (perturbedCurve r ζ k ε 0)) =ᶠ[𝓝 0]
      fun ε ↦ perturbedEval q (planarRadialAmp k a₁ a₂) r ζ k ε 0 := by
  have hR_tend : Tendsto (fun ε ↦ perturbedRadius r ζ k ε 0) (𝓝 0) (𝓝 r) := by
    simpa [perturbedRadius_zero] using
      (hasDerivAt_perturbedRadius_eps r ζ k 0 0).continuousAt.tendsto
  filter_upwards [hR_tend (eventually_gt_nhds hr)] with ε hRpos
  have hnorm : ‖perturbedCurve r ζ k ε 0‖ = perturbedRadius r ζ k ε 0 := by
    rw [perturbedCurve_def, norm_smul, norm_polarUnitVec, mul_one, Real.norm_of_nonneg hRpos.le]
  rw [hnorm, perturbedCurve_def, planarHarmonicMode_polar k a₁ a₂ _ 0, perturbedEval_def]
  simp

private lemma hasDerivAt_nhds_planarRadialAmp (k : ℕ) (a₁ a₂ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝 r, HasDerivAt (planarRadialAmp k a₁ a₂)
      (deriv (planarRadialAmp k a₁ a₂) s) s :=
  (eventually_gt_nhds hr).mono fun s hs ↦ by
    rw [(hasDerivAt_planarRadialAmp k a₁ a₂ hs.ne').deriv]
    exact hasDerivAt_planarRadialAmp k a₁ a₂ hs.ne'

private lemma deriv_continuousAt_planarRadialAmp (k : ℕ) (a₁ a₂ : ℝ) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (deriv (planarRadialAmp k a₁ a₂)) r := by
  have hev : deriv (planarRadialAmp k a₁ a₂) =ᶠ[𝓝 r]
      fun s ↦ (k : ℝ) * (a₁ * s ^ (k - 1) - a₂ / s ^ (k + 1)) :=
    (eventually_gt_nhds hr).mono fun s hs ↦ deriv_planarRadialAmp k a₁ a₂ hs.ne'
  have hc : ContinuousAt (fun s : ℝ ↦ (k : ℝ) * (a₁ * s ^ (k - 1) - a₂ / s ^ (k + 1))) r :=
    continuousAt_const.mul ((continuousAt_const.mul (continuousAt_id.pow (k - 1))).sub
      (continuousAt_const.div (continuousAt_id.pow (k + 1)) (pow_ne_zero (k + 1) hr.ne')))
  exact hc.congr hev.symm

private lemma hasDerivAt_nhds_radialPressureOuter (dExt muDeath rn rq rp : ℝ) {r : ℝ}
    (hr : 0 < r) :
    ∀ᶠ s in 𝓝 r, HasDerivAt (radialPressureOuter dExt muDeath rn rq rp)
      (radialPressureOuterDeriv dExt muDeath rn rq rp s) s :=
  (eventually_gt_nhds hr).mono fun _ hs ↦
    hasDerivAt_radialPressureOuter dExt muDeath rn rq rp hs.ne'

private lemma hasDerivAt_nhds_radialPressureProlif (dExt muDeath sigma rn rq rp : ℝ)
    (hrp : rp ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝 r, HasDerivAt (radialPressureProlif dExt muDeath sigma rn rq rp)
      (radialPressureProlifDeriv muDeath rn rq s) s :=
  (eventually_gt_nhds hr).mono fun _ hs ↦
    hasDerivAt_radialPressureProlif dExt muDeath sigma rn rq hrp hs.ne'

private lemma hasDerivAt_nhds_radialPressureQuiescent (dExt muDeath sigma rn rq rp : ℝ)
    (hrq : rq ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝 r, HasDerivAt (radialPressureQuiescent dExt muDeath sigma rn rq rp)
      (radialPressureQuiescentDeriv muDeath rn s) s :=
  (eventually_gt_nhds hr).mono fun _ hs ↦
    hasDerivAt_radialPressureQuiescent dExt muDeath sigma rn rp hrq hs.ne'

private lemma hasDerivAt_nhds_radialPressureNecrotic (dExt muDeath sigma rn rq rp : ℝ)
    (r : ℝ) :
    ∀ᶠ s in 𝓝 r, HasDerivAt (radialPressureNecrotic dExt muDeath sigma rn rq rp)
      (radialPressureNecroticDeriv muDeath s) s :=
  Eventually.of_forall fun _ ↦ hasDerivAt_radialPressureNecrotic dExt muDeath sigma rn rq rp _

/-- **2D Planar Derivation of the Dispersion Relation (`eq:dispersion_relation_explicit`)**:
derives `Λ = dispersionRelation k par.dExt par.muDeath par.sigma r_n r_q r_p` directly from
genuine 2D perturbed oxygen and pressure fields on `EuclideanSpace ℝ (Fin 2)` satisfying the
Young--Laplace capillary jump along `perturbedCurveCW`, Darcy flux continuity, `C¹` matching
across `r_q` and `r_n`, the kinematic front velocity condition with `darcyVelocity`, and
`oxygen_perturbation_response_planar` at `θ = 0`. -/
theorem linear_stability_dispersion_planar {par : TumorParams} (hpar : par.IsPositive)
    (hd : par.d = 1) {k : ℕ} (hk : 1 ≤ k) {rn rq rp : ℝ}
    (hrn : 0 < rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1)
    {a1Ext a2Ext a1P a2P a1Q a2Q a1N c2Ext c1P c2P c1Q c2Q c1N alphaP alphaQ alphaN Lambda : ℝ}
    (halphaP : alphaP ≠ 0)
    (hc_outer : ∀ᶠ ε in 𝓝 0, radialOxygenOuterBranch par.lam rn rp ‖(1 : ℝ) • polarUnitVec 0‖ +
      ε * planarHarmonicMode k a1Ext a2Ext ((1 : ℝ) • polarUnitVec 0) = par.cOut)
    (hc_cont_rp :
      deriv (fun ε ↦ radialOxygenOuterBranch par.lam rn rp ‖perturbedCurve rp alphaP k ε 0‖ +
        ε * planarHarmonicMode k a1Ext a2Ext (perturbedCurve rp alphaP k ε 0)) 0 =
      deriv (fun ε ↦ radialOxygenAnnulusBranch par.lam rn rp ‖perturbedCurve rp alphaP k ε 0‖ +
        ε * planarHarmonicMode k a1P a2P (perturbedCurve rp alphaP k ε 0)) 0)
    (hc_cont_rq :
      deriv (fun ε ↦ radialOxygenAnnulusBranch par.lam rn rp ‖perturbedCurve rq alphaQ k ε 0‖ +
        ε * planarHarmonicMode k a1P a2P (perturbedCurve rq alphaQ k ε 0)) 0 =
      deriv (fun ε ↦ radialOxygenAnnulusBranch par.lam rn rp ‖perturbedCurve rq alphaQ k ε 0‖ +
        ε * planarHarmonicMode k a1Q a2Q (perturbedCurve rq alphaQ k ε 0)) 0)
    (hc_cont_rn :
      deriv (fun ε ↦ radialOxygenAnnulusBranch par.lam rn rp ‖perturbedCurve rn alphaN k ε 0‖ +
        ε * planarHarmonicMode k a1Q a2Q (perturbedCurve rn alphaN k ε 0)) 0 =
      deriv (fun ε ↦ par.kappaDeath +
        ε * planarHarmonicMode k a1N 0 (perturbedCurve rn alphaN k ε 0)) 0)
    (hc_flux_rp :
      deriv (fun ε ↦ ⟪∇ (fun x ↦ radialOxygenOuterBranch par.lam rn rp ‖x‖ +
        ε * planarHarmonicMode k a1Ext a2Ext x) (perturbedCurve rp alphaP k ε 0),
        perturbedNormalVec rp alphaP k ε 0⟫_ℝ) 0 =
      deriv (fun ε ↦ ⟪∇ (fun x ↦ radialOxygenAnnulusBranch par.lam rn rp ‖x‖ +
        ε * planarHarmonicMode k a1P a2P x) (perturbedCurve rp alphaP k ε 0),
        perturbedNormalVec rp alphaP k ε 0⟫_ℝ) 0)
    (hc_flux_rq :
      deriv (fun ε ↦ ⟪∇ (fun x ↦ radialOxygenAnnulusBranch par.lam rn rp ‖x‖ +
        ε * planarHarmonicMode k a1P a2P x) (perturbedCurve rq alphaQ k ε 0),
        perturbedNormalVec rq alphaQ k ε 0⟫_ℝ) 0 =
      deriv (fun ε ↦ ⟪∇ (fun x ↦ radialOxygenAnnulusBranch par.lam rn rp ‖x‖ +
        ε * planarHarmonicMode k a1Q a2Q x) (perturbedCurve rq alphaQ k ε 0),
        perturbedNormalVec rq alphaQ k ε 0⟫_ℝ) 0)
    (hc_flux_rn :
      deriv (fun ε ↦ ⟪∇ (fun x ↦ radialOxygenAnnulusBranch par.lam rn rp ‖x‖ +
        ε * planarHarmonicMode k a1Q a2Q x) (perturbedCurve rn alphaN k ε 0),
        perturbedNormalVec rn alphaN k ε 0⟫_ℝ) 0 =
      deriv (fun ε ↦ ⟪∇ (fun x ↦ par.kappaDeath +
        ε * planarHarmonicMode k a1N 0 x) (perturbedCurve rn alphaN k ε 0),
        perturbedNormalVec rn alphaN k ε 0⟫_ℝ) 0)
    (hc_thresh_rq :
      deriv (fun ε ↦ radialOxygenAnnulusBranch par.lam rn rp ‖perturbedCurve rq alphaQ k ε 0‖ +
        ε * planarHarmonicMode k a1Q a2Q (perturbedCurve rq alphaQ k ε 0)) 0 = 0)
    (hc_thresh_rn :
      deriv (fun ε ↦ radialOxygenAnnulusBranch par.lam rn rp ‖perturbedCurve rn alphaN k ε 0‖ +
        ε * planarHarmonicMode k a1Q a2Q (perturbedCurve rn alphaN k ε 0)) 0 = 0)
    (hp_yl_rp :
      deriv (fun ε ↦ radialPressureProlif par.dExt par.muDeath par.sigma rn rq rp
          ‖perturbedCurve rp alphaP k ε 0‖ +
        ε * planarHarmonicMode k c1P c2P (perturbedCurve rp alphaP k ε 0)) 0 =
      deriv (fun ε ↦ radialPressureOuter par.dExt par.muDeath rn rq rp
          ‖perturbedCurve rp alphaP k ε 0‖ +
        ε * planarHarmonicMode k 0 c2Ext (perturbedCurve rp alphaP k ε 0) -
        par.sigma * planarSignedCurvature (perturbedCurveCW rp alphaP k ε) 0) 0)
    (hp_cont_rq :
      deriv (fun ε ↦ radialPressureProlif par.dExt par.muDeath par.sigma rn rq rp
          ‖perturbedCurve rq alphaQ k ε 0‖ +
        ε * planarHarmonicMode k c1P c2P (perturbedCurve rq alphaQ k ε 0)) 0 =
      deriv (fun ε ↦ radialPressureQuiescent par.dExt par.muDeath par.sigma rn rq rp
          ‖perturbedCurve rq alphaQ k ε 0‖ +
        ε * planarHarmonicMode k c1Q c2Q (perturbedCurve rq alphaQ k ε 0)) 0)
    (hp_cont_rn :
      deriv (fun ε ↦ radialPressureQuiescent par.dExt par.muDeath par.sigma rn rq rp
          ‖perturbedCurve rn alphaN k ε 0‖ +
        ε * planarHarmonicMode k c1Q c2Q (perturbedCurve rn alphaN k ε 0)) 0 =
      deriv (fun ε ↦ radialPressureNecrotic par.dExt par.muDeath par.sigma rn rq rp
          ‖perturbedCurve rn alphaN k ε 0‖ +
        ε * planarHarmonicMode k c1N 0 (perturbedCurve rn alphaN k ε 0)) 0)
    (hp_flux_rp :
      deriv (fun ε ↦ par.d * ⟪∇ (fun x ↦ radialPressureProlif par.dExt par.muDeath par.sigma
          rn rq rp ‖x‖ + ε * planarHarmonicMode k c1P c2P x) (perturbedCurve rp alphaP k ε 0),
        perturbedNormalVec rp alphaP k ε 0⟫_ℝ) 0 =
      deriv (fun ε ↦ par.dExt * ⟪∇ (fun x ↦ radialPressureOuter par.dExt par.muDeath rn rq rp ‖x‖ +
          ε * planarHarmonicMode k 0 c2Ext x) (perturbedCurve rp alphaP k ε 0),
        perturbedNormalVec rp alphaP k ε 0⟫_ℝ) 0)
    (hp_flux_rq :
      deriv (fun ε ↦ ⟪∇ (fun x ↦ radialPressureProlif par.dExt par.muDeath par.sigma
          rn rq rp ‖x‖ + ε * planarHarmonicMode k c1P c2P x) (perturbedCurve rq alphaQ k ε 0),
        perturbedNormalVec rq alphaQ k ε 0⟫_ℝ) 0 =
      deriv (fun ε ↦ ⟪∇ (fun x ↦ radialPressureQuiescent par.dExt par.muDeath par.sigma
          rn rq rp ‖x‖ + ε * planarHarmonicMode k c1Q c2Q x) (perturbedCurve rq alphaQ k ε 0),
        perturbedNormalVec rq alphaQ k ε 0⟫_ℝ) 0)
    (hp_flux_rn :
      deriv (fun ε ↦ ⟪∇ (fun x ↦ radialPressureQuiescent par.dExt par.muDeath par.sigma
          rn rq rp ‖x‖ + ε * planarHarmonicMode k c1Q c2Q x) (perturbedCurve rn alphaN k ε 0),
        perturbedNormalVec rn alphaN k ε 0⟫_ℝ) 0 =
      deriv (fun ε ↦ ⟪∇ (fun x ↦ radialPressureNecrotic par.dExt par.muDeath par.sigma
          rn rq rp ‖x‖ + ε * planarHarmonicMode k c1N 0 x) (perturbedCurve rn alphaN k ε 0),
        perturbedNormalVec rn alphaN k ε 0⟫_ℝ) 0)
    (hkin :
      deriv (fun ε ↦ ⟪darcyVelocity par.d (fun x ↦ radialPressureProlif par.dExt par.muDeath
          par.sigma rn rq rp ‖x‖ + ε * planarHarmonicMode k c1P c2P x)
          (perturbedCurve rp alphaP k ε 0),
        perturbedNormalVec rp alphaP k ε 0⟫_ℝ) 0 = Lambda * alphaP) :
    Lambda = dispersionRelation k par.dExt par.muDeath par.sigma rn rq rp := by
  have hrq : 0 < rq := hrn.trans hrnq
  have hrp_pos : 0 < rp := hrq.trans hrqp
  have h1dExt : par.dExt ≠ -1 := ne_of_gt (by linarith [hpar.dExt_pos])
  obtain ⟨halphaQ, halphaN⟩ := oxygen_perturbation_response_planar hpar hk hrn hrnq hrqp hrp
    hc_outer hc_cont_rp hc_cont_rq hc_cont_rn hc_flux_rp hc_flux_rq hc_flux_rn
    hc_thresh_rq hc_thresh_rn
  have hp_yl_rp' : planarRadialAmp k c1P c2P rp = planarRadialAmp k 0 c2Ext rp +
      (radialPressureOuterDeriv par.dExt par.muDeath rn rq rp rp -
        radialPressureProlifDeriv par.muDeath rn rq rp +
        par.sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)) * alphaP := by
    have hev1 := perturbed_planar_eval_eq (q := radialPressureProlif par.dExt par.muDeath par.sigma
      rn rq rp) (r := rp) (ζ := alphaP) (k := k) (a₁ := c1P) (a₂ := c2P) hrp_pos
    have hev2 : (fun ε ↦ radialPressureOuter par.dExt par.muDeath rn rq rp
          ‖perturbedCurve rp alphaP k ε 0‖ +
        ε * planarHarmonicMode k 0 c2Ext (perturbedCurve rp alphaP k ε 0) -
        par.sigma * planarSignedCurvature (perturbedCurveCW rp alphaP k ε) 0) =ᶠ[𝓝 0]
        fun ε ↦ perturbedEval (radialPressureOuter par.dExt par.muDeath rn rq rp)
          (planarRadialAmp k 0 c2Ext) rp alphaP k ε 0 -
          par.sigma * planarSignedCurvature (perturbedCurveCW rp alphaP k ε) 0 :=
      (perturbed_planar_eval_eq hrp_pos).mono fun _ h ↦ by dsimp only at h ⊢; rw [h]
    rw [hev1.deriv_eq, hev2.deriv_eq] at hp_yl_rp
    exact perturbation_youngLaplace_continuity hrp_pos
      (hasDerivAt_radialPressureProlif par.dExt par.muDeath par.sigma rn rq hrp_pos.ne' hrp_pos.ne')
      (hasDerivAt_radialPressureOuter par.dExt par.muDeath rn rq rp hrp_pos.ne')
      (hasDerivAt_planarRadialAmp k c1P c2P hrp_pos.ne').continuousAt
      (hasDerivAt_planarRadialAmp k 0 c2Ext hrp_pos.ne').continuousAt
      hp_yl_rp (by simp)
  have hp_cont_rq' : planarRadialAmp k c1P c2P rq = planarRadialAmp k c1Q c2Q rq := by
    rw [(perturbed_planar_eval_eq hrq).deriv_eq,
      (perturbed_planar_eval_eq hrq).deriv_eq] at hp_cont_rq
    exact perturbation_continuity_eq_of_deriv_eq
      (hasDerivAt_radialPressureProlif par.dExt par.muDeath par.sigma rn rq hrp_pos.ne' hrq.ne')
      (hasDerivAt_radialPressureQuiescent par.dExt par.muDeath par.sigma rn rp hrq.ne' hrq.ne')
      (hasDerivAt_planarRadialAmp k c1P c2P hrq.ne').continuousAt
      (hasDerivAt_planarRadialAmp k c1Q c2Q hrq.ne').continuousAt
      hp_cont_rq (by simp) (radialPressureProlifDeriv_at_rq_eq par.muDeath rn hrq.ne')
  have hp_cont_rn' : planarRadialAmp k c1Q c2Q rn = planarRadialAmp k c1N 0 rn := by
    rw [(perturbed_planar_eval_eq hrn).deriv_eq,
      (perturbed_planar_eval_eq hrn).deriv_eq] at hp_cont_rn
    exact perturbation_continuity_eq_of_deriv_eq
      (hasDerivAt_radialPressureQuiescent par.dExt par.muDeath par.sigma rn rp hrq.ne' hrn.ne')
      (hasDerivAt_radialPressureNecrotic par.dExt par.muDeath par.sigma rn rq rp rn)
      (hasDerivAt_planarRadialAmp k c1Q c2Q hrn.ne').continuousAt
      (hasDerivAt_planarRadialAmp k c1N 0 hrn.ne').continuousAt
      hp_cont_rn (by simp) (radialPressureQuiescentDeriv_at_rn_eq par.muDeath hrn.ne')
  obtain ⟨hP_diff_rp, hP_rad_rp, hP_ang_rp⟩ := planarRadialPert_conds (k := k) (a₁ := c1P)
    (a₂ := c2P) (ζ := alphaP) hrp_pos
    (hasDerivAt_nhds_radialPressureProlif par.dExt par.muDeath par.sigma rn rq rp
      hrp_pos.ne' hrp_pos)
  obtain ⟨hExt_diff, hExt_rad, hExt_ang⟩ := planarRadialPert_conds (k := k) (a₁ := 0)
    (a₂ := c2Ext) (ζ := alphaP) hrp_pos
    (hasDerivAt_nhds_radialPressureOuter par.dExt par.muDeath rn rq rp hrp_pos)
  obtain ⟨hP_diff_rq, hP_rad_rq, hP_ang_rq⟩ := planarRadialPert_conds (k := k) (a₁ := c1P)
    (a₂ := c2P) (ζ := alphaQ) hrq
    (hasDerivAt_nhds_radialPressureProlif par.dExt par.muDeath par.sigma rn rq rp hrp_pos.ne' hrq)
  obtain ⟨hQ_diff_rq, hQ_rad_rq, hQ_ang_rq⟩ := planarRadialPert_conds (k := k) (a₁ := c1Q)
    (a₂ := c2Q) (ζ := alphaQ) hrq
    (hasDerivAt_nhds_radialPressureQuiescent par.dExt par.muDeath par.sigma rn rq rp hrq.ne' hrq)
  obtain ⟨hQ_diff_rn, hQ_rad_rn, hQ_ang_rn⟩ := planarRadialPert_conds (k := k) (a₁ := c1Q)
    (a₂ := c2Q) (ζ := alphaN) hrn
    (hasDerivAt_nhds_radialPressureQuiescent par.dExt par.muDeath par.sigma rn rq rp hrq.ne' hrn)
  obtain ⟨hN_diff_rn, hN_rad_rn, hN_ang_rn⟩ := planarRadialPert_conds (k := k) (a₁ := c1N)
    (a₂ := 0) (ζ := alphaN) hrn
    (hasDerivAt_nhds_radialPressureNecrotic par.dExt par.muDeath par.sigma rn rq rp rn)
  have hp_flux_rp_raw := perturbation_flux_continuity_of_gradient hrp_pos
    (hasDerivAt_nhds_radialPressureProlif par.dExt par.muDeath par.sigma rn rq rp
      hrp_pos.ne' hrp_pos)
    (hasDerivAt_radialPressureProlifDeriv par.muDeath rn rq hrp_pos.ne')
    (hasDerivAt_nhds_planarRadialAmp k c1P c2P hrp_pos)
    (deriv_continuousAt_planarRadialAmp k c1P c2P hrp_pos)
    (hasDerivAt_nhds_radialPressureOuter par.dExt par.muDeath rn rq rp hrp_pos)
    (hasDerivAt_radialPressureOuterDeriv par.dExt par.muDeath rn rq rp hrp_pos.ne')
    (hasDerivAt_nhds_planarRadialAmp k 0 c2Ext hrp_pos)
    (deriv_continuousAt_planarRadialAmp k 0 c2Ext hrp_pos)
    hP_diff_rp hP_rad_rp hP_ang_rp hExt_diff hExt_rad hExt_ang hp_flux_rp (by simp)
  have hp_flux_rp' : deriv (planarRadialAmp k c1P c2P) rp +
      deriv (radialPressureProlifDeriv par.muDeath rn rq) rp * alphaP =
      par.dExt * (deriv (planarRadialAmp k 0 c2Ext) rp +
        deriv (radialPressureOuterDeriv par.dExt par.muDeath rn rq rp) rp * alphaP) := by
    rw [hd, one_mul] at hp_flux_rp_raw
    rw [(hasDerivAt_radialPressureProlifDeriv par.muDeath rn rq hrp_pos.ne').deriv,
      (hasDerivAt_radialPressureOuterDeriv par.dExt par.muDeath rn rq rp hrp_pos.ne').deriv]
    linear_combination hp_flux_rp_raw
  have hp_flux_rq_raw := perturbation_flux_continuity_of_gradient (d₁ := 1) (d₂ := 1) hrq
    (hasDerivAt_nhds_radialPressureProlif par.dExt par.muDeath par.sigma rn rq rp hrp_pos.ne' hrq)
    (hasDerivAt_radialPressureProlifDeriv par.muDeath rn rq hrq.ne')
    (hasDerivAt_nhds_planarRadialAmp k c1P c2P hrq)
    (deriv_continuousAt_planarRadialAmp k c1P c2P hrq)
    (hasDerivAt_nhds_radialPressureQuiescent par.dExt par.muDeath par.sigma rn rq rp hrq.ne' hrq)
    (hasDerivAt_radialPressureQuiescentDeriv par.muDeath rn hrq.ne')
    (hasDerivAt_nhds_planarRadialAmp k c1Q c2Q hrq)
    (deriv_continuousAt_planarRadialAmp k c1Q c2Q hrq)
    hP_diff_rq hP_rad_rq hP_ang_rq hQ_diff_rq hQ_rad_rq hQ_ang_rq
    (by simpa only [one_mul] using hp_flux_rq) (by simp)
  have hp_deriv_rq' : deriv (planarRadialAmp k c1P c2P) rq -
      deriv (planarRadialAmp k c1Q c2Q) rq =
        (deriv (radialPressureQuiescentDeriv par.muDeath rn) rq -
          deriv (radialPressureProlifDeriv par.muDeath rn rq) rq) * alphaQ := by
    rw [(hasDerivAt_radialPressureQuiescentDeriv par.muDeath rn hrq.ne').deriv,
      (hasDerivAt_radialPressureProlifDeriv par.muDeath rn rq hrq.ne').deriv]
    simp only [one_mul] at hp_flux_rq_raw
    linear_combination hp_flux_rq_raw
  have hp_flux_rn_raw := perturbation_flux_continuity_of_gradient (d₁ := 1) (d₂ := 1) hrn
    (hasDerivAt_nhds_radialPressureQuiescent par.dExt par.muDeath par.sigma rn rq rp hrq.ne' hrn)
    (hasDerivAt_radialPressureQuiescentDeriv par.muDeath rn hrn.ne')
    (hasDerivAt_nhds_planarRadialAmp k c1Q c2Q hrn)
    (deriv_continuousAt_planarRadialAmp k c1Q c2Q hrn)
    (hasDerivAt_nhds_radialPressureNecrotic par.dExt par.muDeath par.sigma rn rq rp rn)
    (hasDerivAt_radialPressureNecroticDeriv par.muDeath rn)
    (hasDerivAt_nhds_planarRadialAmp k c1N 0 hrn)
    (deriv_continuousAt_planarRadialAmp k c1N 0 hrn)
    hQ_diff_rn hQ_rad_rn hQ_ang_rn hN_diff_rn hN_rad_rn hN_ang_rn
    (by simpa only [one_mul] using hp_flux_rn) (by simp)
  have hp_deriv_rn' : deriv (planarRadialAmp k c1Q c2Q) rn -
      deriv (planarRadialAmp k c1N 0) rn =
        (deriv (radialPressureNecroticDeriv par.muDeath) rn -
          deriv (radialPressureQuiescentDeriv par.muDeath rn) rn) * alphaN := by
    rw [(hasDerivAt_radialPressureNecroticDeriv par.muDeath rn).deriv,
      (hasDerivAt_radialPressureQuiescentDeriv par.muDeath rn hrn.ne').deriv]
    simp only [one_mul] at hp_flux_rn_raw
    linear_combination hp_flux_rn_raw
  have hkin_grad := (hasDerivAt_inner_gradient_perturbedCurve_zero hrp_pos
    (hasDerivAt_nhds_radialPressureProlif par.dExt par.muDeath par.sigma rn rq rp
      hrp_pos.ne' hrp_pos)
    (hasDerivAt_radialPressureProlifDeriv par.muDeath rn rq hrp_pos.ne')
    (hasDerivAt_nhds_planarRadialAmp k c1P c2P hrp_pos)
    (deriv_continuousAt_planarRadialAmp k c1P c2P hrp_pos)
    hP_diff_rp hP_rad_rp hP_ang_rp).fun_neg
  have hkin_eq : (fun ε ↦ ⟪darcyVelocity par.d (fun x ↦ radialPressureProlif par.dExt par.muDeath
      par.sigma rn rq rp ‖x‖ + ε * planarHarmonicMode k c1P c2P x)
      (perturbedCurve rp alphaP k ε 0), perturbedNormalVec rp alphaP k ε 0⟫_ℝ) =
      fun ε ↦ -⟪∇ (fun x ↦ radialPressureProlif par.dExt par.muDeath par.sigma rn rq rp ‖x‖ +
        ε * planarHarmonicMode k c1P c2P x) (perturbedCurve rp alphaP k ε 0),
        perturbedNormalVec rp alphaP k ε 0⟫_ℝ := by
    ext ε
    simp [darcyVelocity_apply, hd]
  rw [hkin_eq, hkin_grad.deriv, mul_zero, Real.cos_zero, mul_one,
    ← (hasDerivAt_radialPressureProlifDeriv par.muDeath rn rq hrp_pos.ne').deriv] at hkin
  have hLambda : Lambda = implicitDispersionRelation par.muDeath rn rq rp alphaP
      (deriv (planarRadialAmp k c1P c2P) rp) := by
    rw [implicitDispersionRelation_def]
    apply mul_right_cancel₀ halphaP
    field_simp [halphaP]
    linarith
  rw [hLambda]
  have hwr_p : rp ^ (k + 1) * deriv (planarRadialAmp k c1P c2P) rp -
      (k : ℝ) * rp ^ k * planarRadialAmp k c1P c2P rp =
      rp ^ (k + 1) * alphaP * innerPerturbationTerm k par.muDeath rn rq rp := by
    rw [radialPressure_secondDeriv_jump_rq par.muDeath rn hrq.ne', one_mul] at hp_deriv_rq'
    rw [radialPressure_secondDeriv_jump_rn par.muDeath hrn.ne'] at hp_deriv_rn'
    have hwn : rn ^ (k + 1) * deriv (planarRadialAmp k c1N 0) rn -
        (k : ℝ) * rn ^ k * planarRadialAmp k c1N 0 rn = 0 := by
      simpa using planarRadialAmp_wronskian k c1N 0 hrn.ne'
    have hwq_rn : rn ^ (k + 1) * deriv (planarRadialAmp k c1Q c2Q) rn -
        (k : ℝ) * rn ^ k * planarRadialAmp k c1Q c2Q rn =
        par.muDeath * rn ^ (k + 1) * alphaN := by
      linear_combination hwn + rn ^ (k + 1) * hp_deriv_rn' - (k : ℝ) * rn ^ k * hp_cont_rn'
    have hwp_rq : rq ^ (k + 1) * deriv (planarRadialAmp k c1P c2P) rq -
        (k : ℝ) * rq ^ k * planarRadialAmp k c1P c2P rq =
        par.muDeath * rn ^ (k + 1) * alphaN + rq ^ (k + 1) * alphaQ := by
      have hwq := planarRadialAmp_wronskian_eq k c1Q c2Q hrq.ne' hrn.ne'
      linear_combination hwq + hwq_rn + rq ^ (k + 1) * hp_deriv_rq' -
        (k : ℝ) * rq ^ k * hp_cont_rq'
    have hpow_id : rp ^ (k + 1) * rp ^ (-((k : ℤ) + 1)) = 1 := by
      rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        mul_inv_cancel₀ (pow_ne_zero (k + 1) hrp_pos.ne')]
    have hwp := planarRadialAmp_wronskian_eq k c1P c2P hrp_pos.ne' hrq.ne'
    rw [hwp, hwp_rq, halphaN, halphaQ, innerPerturbationTerm_def]
    calc par.muDeath * rn ^ (k + 1) * (alphaNRatio k rn rp * alphaP) +
          rq ^ (k + 1) * (alphaQRatio k rn rq rp * alphaP)
        = (rp ^ (k + 1) * rp ^ (-((k : ℤ) + 1))) * alphaP *
            (par.muDeath * rn ^ (k + 1) * alphaNRatio k rn rp +
              rq ^ (k + 1) * alphaQRatio k rn rq rp) := by rw [hpow_id]; ring
      _ = rp ^ (k + 1) * alphaP * (rp ^ (-((k : ℤ) + 1)) *
            (par.muDeath * rn ^ (k + 1) * alphaNRatio k rn rp +
              rq ^ (k + 1) * alphaQRatio k rn rq rp)) := by ring
  simpa [dispersionRelation_def] using
    linear_stability_dispersion_solve_outer hpar.dExt_pos.ne' h1dExt hrp_pos.ne' halphaP hwr_p
      hp_yl_rp' hp_flux_rp'

end PlanarDispersion

/-! ### 2. Constructive Joint Non-Vacuity and Stationary Witness -/

section ExistenceAndWitnesses

private lemma pow_add_one_eq_sq_mul {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    r ^ (k + 1) = r ^ 2 * r ^ (k - 1) := by
  rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]

private lemma pow_eq_mul_sub_one {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    r ^ k = r * r ^ (k - 1) := by
  rw [← pow_succ', show k - 1 + 1 = k by omega]

private lemma pow_two_mul_eq_mul (k : ℕ) (r : ℝ) :
    r ^ (2 * k) = r ^ k * r ^ k := by
  rw [← pow_add, show k + k = 2 * k by omega]

private lemma pressure_perturbation_coefficients_core {k : ℕ} (hk : 1 ≤ k)
    {dExt muDeath sigma rn rq rp sQ sN : ℝ} (hdExt1 : dExt ≠ -1)
    (hrn : 0 < rn) (hrnq : rn < rq) (hrqp : rq < rp) (alphaP alphaQ alphaN : ℝ) :
    ∃ c2Ext c1P c2P c1Q c2Q c1N : ℝ,
      planarRadialAmp k c1P c2P rp = planarRadialAmp k 0 c2Ext rp +
        (radialPressureOuterDeriv dExt muDeath rn rq rp rp -
          radialPressureProlifDeriv muDeath rn rq rp +
          sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)) * alphaP ∧
      planarRadialAmp k c1P c2P rq = planarRadialAmp k c1Q c2Q rq ∧
      planarRadialAmp k c1Q c2Q rn = planarRadialAmp k c1N 0 rn ∧
      deriv (planarRadialAmp k c1P c2P) rp +
          deriv (radialPressureProlifDeriv muDeath rn rq) rp * alphaP =
        dExt * (deriv (planarRadialAmp k 0 c2Ext) rp +
          deriv (radialPressureOuterDeriv dExt muDeath rn rq rp) rp * alphaP) ∧
      deriv (planarRadialAmp k c1P c2P) rq - deriv (planarRadialAmp k c1Q c2Q) rq = sQ * alphaQ ∧
      deriv (planarRadialAmp k c1Q c2Q) rn - deriv (planarRadialAmp k c1N 0) rn = sN * alphaN := by
  have hk0 : k ≠ 0 := by omega
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  have hrq_pos : 0 < rq := hrn.trans hrnq
  have hrp_pos : 0 < rp := hrq_pos.trans hrqp
  have h1dExt : 1 + dExt ≠ 0 := fun h ↦ hdExt1 (by linarith)
  let J : ℝ := radialPressureOuterDeriv dExt muDeath rn rq rp rp -
    radialPressureProlifDeriv muDeath rn rq rp + sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)
  let c2Q : ℝ := -(sN * alphaN * rn ^ (k + 1)) / (2 * (k : ℝ))
  let c2P : ℝ := c2Q - (sQ * alphaQ * rq ^ (k + 1)) / (2 * (k : ℝ))
  let rhs1P : ℝ := (k : ℝ) * (1 - dExt) * c2P / rp ^ (k + 1) +
    (dExt * deriv (radialPressureOuterDeriv dExt muDeath rn rq rp) rp -
      deriv (radialPressureProlifDeriv muDeath rn rq) rp + dExt * (k : ℝ) / rp * J) * alphaP
  let c1P : ℝ := rhs1P / ((k : ℝ) * (1 + dExt) * rp ^ (k - 1))
  let c2Ext : ℝ := c1P * rp ^ (2 * k) + c2P - J * alphaP * rp ^ k
  let c1Q : ℝ := c1P - sQ * alphaQ / (2 * (k : ℝ) * rq ^ (k - 1))
  let c1N : ℝ := c1Q - sN * alphaN / (2 * (k : ℝ) * rn ^ (k - 1))
  refine ⟨c2Ext, c1P, c2P, c1Q, c2Q, c1N, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [planarRadialAmp_def, planarRadialAmp_zero_first]
    dsimp only [c2Ext, J]
    rw [pow_two_mul_eq_mul]
    field_simp [hrp_pos.ne']; ring
  · rw [planarRadialAmp_def, planarRadialAmp_def]
    dsimp only [c1Q, c2P]
    rw [pow_add_one_eq_sq_mul hk, pow_eq_mul_sub_one hk]
    field_simp [hk_ne, hrq_pos.ne']; ring
  · rw [planarRadialAmp_def, planarRadialAmp_zero_second]
    dsimp only [c1N, c2Q]
    rw [pow_add_one_eq_sq_mul hk, pow_eq_mul_sub_one hk]
    field_simp [hk_ne, hrn.ne']; ring
  · rw [deriv_planarRadialAmp k c1P c2P hrp_pos.ne',
      deriv_planarRadialAmp k 0 c2Ext hrp_pos.ne']
    dsimp only [c2Ext, c1P, rhs1P, J]
    rw [pow_two_mul_eq_mul, pow_add_one_eq_sq_mul hk, pow_eq_mul_sub_one hk]
    field_simp [h1dExt, hk_ne, hrp_pos.ne']; ring
  · rw [deriv_planarRadialAmp k c1P c2P hrq_pos.ne',
      deriv_planarRadialAmp k c1Q c2Q hrq_pos.ne']
    dsimp only [c1Q, c2P]
    rw [pow_add_one_eq_sq_mul hk]
    field_simp [hk_ne, hrq_pos.ne']; ring
  · rw [deriv_planarRadialAmp k c1Q c2Q hrn.ne',
      deriv_planarRadialAmp k c1N 0 hrn.ne']
    dsimp only [c1N, c2Q]
    rw [pow_add_one_eq_sq_mul hk]
    field_simp [hk_ne, hrn.ne']; ring

/-- **Constructive joint non-vacuity (`r_n > 0`)**: for any `k ≥ 1`, `D_ext ∉ {0, -1}`, `λ ≠ 0`,
`0 < r_n < r_q < r_p < 1`, and `α_p ≠ 0`, there constructively exist all oxygen and pressure
perturbation mode coefficients `(a₁^ext, ..., α_n, c₂^ext, c₁^p, c₂^p, c₁^q, c₂^q, c₁^n)`
simultaneously satisfying every hypothesis of `linear_stability_dispersion`. -/
theorem pressure_perturbation_coefficients_exists {k : ℕ} (hk : 1 ≤ k)
    {dExt muDeath sigma lam rn rq rp : ℝ}
    (hdExt0 : dExt ≠ 0) (hdExt1 : dExt ≠ -1) (hlam : lam ≠ 0)
    (hrn : 0 < rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1)
    {alphaP : ℝ} (halphaP : alphaP ≠ 0) :
    ∃ a1Ext a2Ext a1P a2P a1Q a2Q a1N alphaQ alphaN c2Ext c1P c2P c1Q c2Q c1N : ℝ,
      planarRadialAmp k a1Ext a2Ext 1 = 0 ∧
      planarRadialAmp k a1Ext a2Ext rp = planarRadialAmp k a1P a2P rp ∧
      planarRadialAmp k a1P a2P rq = planarRadialAmp k a1Q a2Q rq ∧
      planarRadialAmp k a1Q a2Q rn = planarRadialAmp k a1N 0 rn ∧
      deriv (planarRadialAmp k a1Ext a2Ext) rp -
        deriv (planarRadialAmp k a1P a2P) rp = lam * alphaP ∧
      deriv (planarRadialAmp k a1P a2P) rq - deriv (planarRadialAmp k a1Q a2Q) rq = 0 ∧
      deriv (planarRadialAmp k a1Q a2Q) rn - deriv (planarRadialAmp k a1N 0) rn = -lam * alphaN ∧
      alphaQ * radialOxygenAnnulusDeriv lam rn rq + planarRadialAmp k a1Q a2Q rq = 0 ∧
      alphaN * radialOxygenAnnulusDeriv lam rn rn + planarRadialAmp k a1Q a2Q rn = 0 ∧
      planarRadialAmp k c1P c2P rp = planarRadialAmp k 0 c2Ext rp +
        (radialPressureOuterDeriv dExt muDeath rn rq rp rp -
          radialPressureProlifDeriv muDeath rn rq rp +
          sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)) * alphaP ∧
      planarRadialAmp k c1P c2P rq = planarRadialAmp k c1Q c2Q rq ∧
      planarRadialAmp k c1Q c2Q rn = planarRadialAmp k c1N 0 rn ∧
      deriv (planarRadialAmp k c1P c2P) rp +
          deriv (radialPressureProlifDeriv muDeath rn rq) rp * alphaP =
        dExt * (deriv (planarRadialAmp k 0 c2Ext) rp +
          deriv (radialPressureOuterDeriv dExt muDeath rn rq rp) rp * alphaP) ∧
      deriv (planarRadialAmp k c1P c2P) rq - deriv (planarRadialAmp k c1Q c2Q) rq =
        (deriv (radialPressureQuiescentDeriv muDeath rn) rq -
          deriv (radialPressureProlifDeriv muDeath rn rq) rq) * alphaQ ∧
      deriv (planarRadialAmp k c1Q c2Q) rn - deriv (planarRadialAmp k c1N 0) rn =
        (deriv (radialPressureNecroticDeriv muDeath) rn -
          deriv (radialPressureQuiescentDeriv muDeath rn) rn) * alphaN ∧
      implicitDispersionRelation muDeath rn rq rp alphaP (deriv (planarRadialAmp k c1P c2P) rp) =
        dispersionRelation k dExt muDeath sigma rn rq rp := by
  have hrq_pos : 0 < rq := hrn.trans hrnq
  obtain ⟨a1Ext, a2Ext, a1P, a2P, a1Q, a2Q, a1N, alphaQ, alphaN,
    ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, _, _⟩ :=
    oxygen_perturbation_coefficients_exists hk hlam hrn hrnq hrqp hrp alphaP
  obtain ⟨c2Ext, c1P, c2P, c1Q, c2Q, c1N, hp1, hp2, hp3, hp4, hp5, hp6⟩ :=
    pressure_perturbation_coefficients_core hk hdExt1 hrn hrnq hrqp (sQ := 1) (sN := muDeath)
      alphaP alphaQ alphaN
  rw [← radialPressure_secondDeriv_jump_rq muDeath rn hrq_pos.ne'] at hp5
  rw [← radialPressure_secondDeriv_jump_rn muDeath hrn.ne'] at hp6
  have hdisp := linear_stability_dispersion hk hdExt0 hdExt1 hlam hrn hrnq hrqp hrp halphaP
    ho1 ho2 ho3 ho4 ho5 ho6 ho7 ho8 ho9 hp1 hp2 hp3 hp4 hp5 hp6
  exact ⟨a1Ext, a2Ext, a1P, a2P, a1Q, a2Q, a1N, alphaQ, alphaN,
    c2Ext, c1P, c2P, c1Q, c2Q, c1N,
    ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9,
    hp1, hp2, hp3, hp4, hp5, hp6, hdisp⟩

/-- **Constructive joint non-vacuity (`r_n = 0`)**: for any `k ≥ 1`, `D_ext ∉ {0, -1}`, `λ ≠ 0`,
`0 < r_q < r_p < 1`, and `α_p ≠ 0`, there constructively exist all oxygen and pressure
perturbation mode coefficients simultaneously satisfying every hypothesis of
`linear_stability_dispersion_rn_zero`. -/
theorem pressure_perturbation_coefficients_rn_zero_exists {k : ℕ} (hk : 1 ≤ k)
    {dExt muDeath sigma lam rq rp : ℝ}
    (hdExt0 : dExt ≠ 0) (hdExt1 : dExt ≠ -1) (hlam : lam ≠ 0)
    (hrq : 0 < rq) (hrqp : rq < rp) (hrp : rp < 1)
    {alphaP : ℝ} (halphaP : alphaP ≠ 0) :
    ∃ a1Ext a2Ext a1P a2P a1Q alphaQ c2Ext c1P c2P c1Q : ℝ,
      planarRadialAmp k a1Ext a2Ext 1 = 0 ∧
      planarRadialAmp k a1Ext a2Ext rp = planarRadialAmp k a1P a2P rp ∧
      planarRadialAmp k a1P a2P rq = planarRadialAmp k a1Q 0 rq ∧
      deriv (planarRadialAmp k a1Ext a2Ext) rp -
        deriv (planarRadialAmp k a1P a2P) rp = lam * alphaP ∧
      deriv (planarRadialAmp k a1P a2P) rq - deriv (planarRadialAmp k a1Q 0) rq = 0 ∧
      alphaQ * radialOxygenAnnulusDeriv lam 0 rq + planarRadialAmp k a1Q 0 rq = 0 ∧
      planarRadialAmp k c1P c2P rp = planarRadialAmp k 0 c2Ext rp +
        (radialPressureOuterDeriv dExt muDeath 0 rq rp rp -
          radialPressureProlifDeriv muDeath 0 rq rp +
          sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)) * alphaP ∧
      planarRadialAmp k c1P c2P rq = planarRadialAmp k c1Q 0 rq ∧
      deriv (planarRadialAmp k c1P c2P) rp +
          deriv (radialPressureProlifDeriv muDeath 0 rq) rp * alphaP =
        dExt * (deriv (planarRadialAmp k 0 c2Ext) rp +
          deriv (radialPressureOuterDeriv dExt muDeath 0 rq rp) rp * alphaP) ∧
      deriv (planarRadialAmp k c1P c2P) rq - deriv (planarRadialAmp k c1Q 0) rq =
        (deriv (radialPressureQuiescentDeriv muDeath 0) rq -
          deriv (radialPressureProlifDeriv muDeath 0 rq) rq) * alphaQ ∧
      implicitDispersionRelation muDeath 0 rq rp alphaP (deriv (planarRadialAmp k c1P c2P) rp) =
        dispersionRelation k dExt muDeath sigma 0 rq rp := by
  have hk0 : k ≠ 0 := by omega
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  have hrp_pos : 0 < rp := hrq.trans hrqp
  have h1dExt : 1 + dExt ≠ 0 := fun h ↦ hdExt1 (by linarith)
  obtain ⟨a1Ext, a2Ext, a1P, a2P, a1Q, alphaQ, ho1, ho2, ho3, ho4, ho5, ho6, _⟩ :=
    oxygen_perturbation_coefficients_rn_zero_exists hk hlam hrq hrqp hrp alphaP
  let J : ℝ := radialPressureOuterDeriv dExt muDeath 0 rq rp rp -
    radialPressureProlifDeriv muDeath 0 rq rp + sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)
  let c2P : ℝ := -(alphaQ * rq ^ (k + 1)) / (2 * (k : ℝ))
  let rhs1P : ℝ := (k : ℝ) * (1 - dExt) * c2P / rp ^ (k + 1) +
    (dExt * deriv (radialPressureOuterDeriv dExt muDeath 0 rq rp) rp -
      deriv (radialPressureProlifDeriv muDeath 0 rq) rp + dExt * (k : ℝ) / rp * J) * alphaP
  let c1P : ℝ := rhs1P / ((k : ℝ) * (1 + dExt) * rp ^ (k - 1))
  let c2Ext : ℝ := c1P * rp ^ (2 * k) + c2P - J * alphaP * rp ^ k
  let c1Q : ℝ := c1P - alphaQ / (2 * (k : ℝ) * rq ^ (k - 1))
  have hp1 : planarRadialAmp k c1P c2P rp = planarRadialAmp k 0 c2Ext rp +
      (radialPressureOuterDeriv dExt muDeath 0 rq rp rp -
        radialPressureProlifDeriv muDeath 0 rq rp +
        sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)) * alphaP := by
    rw [planarRadialAmp_def, planarRadialAmp_zero_first]
    dsimp only [c2Ext, J]; rw [pow_two_mul_eq_mul]; field_simp [hrp_pos.ne']; ring
  have hp2 : planarRadialAmp k c1P c2P rq = planarRadialAmp k c1Q 0 rq := by
    rw [planarRadialAmp_def, planarRadialAmp_zero_second]
    dsimp only [c1Q, c2P]; rw [pow_add_one_eq_sq_mul hk, pow_eq_mul_sub_one hk]
    field_simp [hk_ne, hrq.ne']; ring
  have hp3 : deriv (planarRadialAmp k c1P c2P) rp +
      deriv (radialPressureProlifDeriv muDeath 0 rq) rp * alphaP =
      dExt * (deriv (planarRadialAmp k 0 c2Ext) rp +
        deriv (radialPressureOuterDeriv dExt muDeath 0 rq rp) rp * alphaP) := by
    rw [deriv_planarRadialAmp k c1P c2P hrp_pos.ne', deriv_planarRadialAmp k 0 c2Ext hrp_pos.ne']
    dsimp only [c2Ext, c1P, rhs1P, J]
    rw [pow_two_mul_eq_mul, pow_add_one_eq_sq_mul hk, pow_eq_mul_sub_one hk]
    field_simp [h1dExt, hk_ne, hrp_pos.ne']; ring
  have hp4 : deriv (planarRadialAmp k c1P c2P) rq - deriv (planarRadialAmp k c1Q 0) rq =
      (deriv (radialPressureQuiescentDeriv muDeath 0) rq -
        deriv (radialPressureProlifDeriv muDeath 0 rq) rq) * alphaQ := by
    rw [radialPressure_secondDeriv_jump_rq muDeath 0 hrq.ne', one_mul,
      deriv_planarRadialAmp k c1P c2P hrq.ne', deriv_planarRadialAmp k c1Q 0 hrq.ne']
    dsimp only [c1Q, c2P]; rw [pow_add_one_eq_sq_mul hk]; field_simp [hk_ne, hrq.ne']; ring
  have hdisp := linear_stability_dispersion_rn_zero hk hdExt0 hdExt1 hlam hrq hrqp halphaP
    ho1 ho2 ho3 ho4 ho5 ho6 hp1 hp2 hp3 hp4
  exact ⟨a1Ext, a2Ext, a1P, a2P, a1Q, alphaQ, c2Ext, c1P, c2P, c1Q,
    ho1, ho2, ho3, ho4, ho5, ho6, hp1, hp2, hp3, hp4, hdisp⟩

/-- Concrete non-degenerate stationary witness for `k = 2` on `standardStationaryParams` and
`standardStationaryRadii`, witnessing joint consistency of all oxygen and pressure perturbation
hypotheses together with `implicitDispersionRelation = dispersionRelation`. -/
theorem dispersion_standardStationary_witness :
    let (rn, rq, rp) := standardStationaryRadii
    let par := standardStationaryParams
    par.IsPositive ∧ HasRadialOxygenEqs par rn rq rp ∧
      radialVolumeDeriv par.muDeath rn rq rp = 0 ∧
      0 < innerPerturbationTerm 2 par.muDeath rn rq rp ∧
      ∃ a1Ext a2Ext a1P a2P a1Q a2Q a1N alphaQ alphaN c2Ext c1P c2P c1Q c2Q c1N : ℝ,
        planarRadialAmp 2 a1Ext a2Ext 1 = 0 ∧
        planarRadialAmp 2 a1Ext a2Ext rp = planarRadialAmp 2 a1P a2P rp ∧
        planarRadialAmp 2 a1P a2P rq = planarRadialAmp 2 a1Q a2Q rq ∧
        planarRadialAmp 2 a1Q a2Q rn = planarRadialAmp 2 a1N 0 rn ∧
        deriv (planarRadialAmp 2 a1Ext a2Ext) rp -
          deriv (planarRadialAmp 2 a1P a2P) rp = par.lam * 1 ∧
        deriv (planarRadialAmp 2 a1P a2P) rq - deriv (planarRadialAmp 2 a1Q a2Q) rq = 0 ∧
        deriv (planarRadialAmp 2 a1Q a2Q) rn - deriv (planarRadialAmp 2 a1N 0) rn =
          -par.lam * alphaN ∧
        alphaQ * radialOxygenAnnulusDeriv par.lam rn rq + planarRadialAmp 2 a1Q a2Q rq = 0 ∧
        alphaN * radialOxygenAnnulusDeriv par.lam rn rn + planarRadialAmp 2 a1Q a2Q rn = 0 ∧
        planarRadialAmp 2 c1P c2P rp = planarRadialAmp 2 0 c2Ext rp +
          (radialPressureOuterDeriv par.dExt par.muDeath rn rq rp rp -
            radialPressureProlifDeriv par.muDeath rn rq rp +
            par.sigma * (((2 : ℝ) ^ 2 - 1) / rp ^ 2)) * 1 ∧
        planarRadialAmp 2 c1P c2P rq = planarRadialAmp 2 c1Q c2Q rq ∧
        planarRadialAmp 2 c1Q c2Q rn = planarRadialAmp 2 c1N 0 rn ∧
        deriv (planarRadialAmp 2 c1P c2P) rp +
            deriv (radialPressureProlifDeriv par.muDeath rn rq) rp * 1 =
          par.dExt * (deriv (planarRadialAmp 2 0 c2Ext) rp +
            deriv (radialPressureOuterDeriv par.dExt par.muDeath rn rq rp) rp * 1) ∧
        deriv (planarRadialAmp 2 c1P c2P) rq - deriv (planarRadialAmp 2 c1Q c2Q) rq =
          (deriv (radialPressureQuiescentDeriv par.muDeath rn) rq -
            deriv (radialPressureProlifDeriv par.muDeath rn rq) rq) * alphaQ ∧
        deriv (planarRadialAmp 2 c1Q c2Q) rn - deriv (planarRadialAmp 2 c1N 0) rn =
          (deriv (radialPressureNecroticDeriv par.muDeath) rn -
            deriv (radialPressureQuiescentDeriv par.muDeath rn) rn) * alphaN ∧
        implicitDispersionRelation par.muDeath rn rq rp 1 (deriv (planarRadialAmp 2 c1P c2P) rp) =
          dispersionRelation 2 par.dExt par.muDeath par.sigma rn rq rp := by
  have hr_eq : standardStationaryRadii = (1 / 8, 1 / 4, 1 / 3) := standardStationaryRadii_def
  have hinner : 0 < innerPerturbationTerm 2 standardStationaryParams.muDeath (1 / 8) (1 / 4)
      (1 / 3) :=
    innerPerturbationTerm_pos (by norm_num) standardStationaryParams_isPositive.muDeath_nonneg
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hex := pressure_perturbation_coefficients_exists (k := 2) (by norm_num)
    (dExt := standardStationaryParams.dExt) (muDeath := standardStationaryParams.muDeath)
    (sigma := standardStationaryParams.sigma) (lam := standardStationaryParams.lam)
    (rn := 1 / 8) (rq := 1 / 4) (rp := 1 / 3)
    standardStationaryParams_isPositive.dExt_pos.ne'
    (ne_of_gt (by linarith [standardStationaryParams_isPositive.dExt_pos]))
    standardStationaryParams_isPositive.lam_pos.ne'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (alphaP := 1) one_ne_zero
  dsimp only
  rw [hr_eq]
  exact ⟨standardStationaryParams_isPositive,
    by simpa [hr_eq] using standardStationaryRadii_hasRadialOxygenEqs,
    by simpa [hr_eq] using standardStationaryRadii_stationary,
    hinner, hex⟩

end ExistenceAndWitnesses

/-! ### 3. Source Erratum 2 (`main.tex` lines 1179–1184) -/

section SourceErratum2

/-- **Erratum 2 (`main.tex` lines 1179–1184)**: the printed pressure derivative-continuity
equations in `eq:perturbation_derivative-continuity_relations` write `p^(p)''(r_q) - p^(q)''(r_q)`
and `p^(q)''(r_n) - p^(n)''(r_n)`, reversing the `q₂'' - q₁''` sign of
`lemma:continuous_derivative`. Using the printed sign flips `- innerPerturbationTerm` to
`+ innerPerturbationTerm` in `eq:dispersion_relation_explicit`. -/
theorem erratum_2_printed_deriv_jump_sign {k : ℕ} (hk : 1 ≤ k)
    {dExt muDeath sigma lam rn rq rp : ℝ}
    (hdExt0 : dExt ≠ 0) (hdExt1 : dExt ≠ -1) (hlam : lam ≠ 0)
    (hrn : 0 < rn) (hrnq : rn < rq) (hrqp : rq < rp) (hrp : rp < 1)
    {a1Ext a2Ext a1P a2P a1Q a2Q a1N alphaP alphaQ alphaN : ℝ} (halphaP : alphaP ≠ 0)
    (hc_outer : planarRadialAmp k a1Ext a2Ext 1 = 0)
    (hc_cont_rp : planarRadialAmp k a1Ext a2Ext rp = planarRadialAmp k a1P a2P rp)
    (hc_cont_rq : planarRadialAmp k a1P a2P rq = planarRadialAmp k a1Q a2Q rq)
    (hc_cont_rn : planarRadialAmp k a1Q a2Q rn = planarRadialAmp k a1N 0 rn)
    (hc_deriv_rp : deriv (planarRadialAmp k a1Ext a2Ext) rp -
      deriv (planarRadialAmp k a1P a2P) rp = lam * alphaP)
    (hc_deriv_rq : deriv (planarRadialAmp k a1P a2P) rq -
      deriv (planarRadialAmp k a1Q a2Q) rq = 0)
    (hc_deriv_rn : deriv (planarRadialAmp k a1Q a2Q) rn -
      deriv (planarRadialAmp k a1N 0) rn = -lam * alphaN)
    (hc_thresh_rq : alphaQ * radialOxygenAnnulusDeriv lam rn rq + planarRadialAmp k a1Q a2Q rq = 0)
    (hc_thresh_rn : alphaN * radialOxygenAnnulusDeriv lam rn rn + planarRadialAmp k a1Q a2Q rn = 0)
    {c2Ext c1P c2P c1Q c2Q c1N : ℝ}
    (hp_yl_rp : planarRadialAmp k c1P c2P rp = planarRadialAmp k 0 c2Ext rp +
      (radialPressureOuterDeriv dExt muDeath rn rq rp rp -
        radialPressureProlifDeriv muDeath rn rq rp +
        sigma * (((k : ℝ) ^ 2 - 1) / rp ^ 2)) * alphaP)
    (hp_cont_rq : planarRadialAmp k c1P c2P rq = planarRadialAmp k c1Q c2Q rq)
    (hp_cont_rn : planarRadialAmp k c1Q c2Q rn = planarRadialAmp k c1N 0 rn)
    (hp_flux_rp : deriv (planarRadialAmp k c1P c2P) rp +
        deriv (radialPressureProlifDeriv muDeath rn rq) rp * alphaP =
      dExt * (deriv (planarRadialAmp k 0 c2Ext) rp +
        deriv (radialPressureOuterDeriv dExt muDeath rn rq rp) rp * alphaP))
    (hp_deriv_rq_printed : deriv (planarRadialAmp k c1P c2P) rq -
      deriv (planarRadialAmp k c1Q c2Q) rq =
        (deriv (radialPressureProlifDeriv muDeath rn rq) rq -
          deriv (radialPressureQuiescentDeriv muDeath rn) rq) * alphaQ)
    (hp_deriv_rn_printed : deriv (planarRadialAmp k c1Q c2Q) rn -
      deriv (planarRadialAmp k c1N 0) rn =
        (deriv (radialPressureQuiescentDeriv muDeath rn) rn -
          deriv (radialPressureNecroticDeriv muDeath) rn) * alphaN) :
    (deriv (radialPressureProlifDeriv muDeath rn rq) rq -
        deriv (radialPressureQuiescentDeriv muDeath rn) rq = -1 ∧
      deriv (radialPressureQuiescentDeriv muDeath rn) rn -
        deriv (radialPressureNecroticDeriv muDeath) rn = -muDeath) ∧
    implicitDispersionRelation muDeath rn rq rp alphaP (deriv (planarRadialAmp k c1P c2P) rp) =
      dispersionRelation k dExt muDeath sigma rn rq rp +
        2 * (dExt / (1 + dExt)) * innerPerturbationTerm k muDeath rn rq rp := by
  have hrq_pos : 0 < rq := hrn.trans hrnq
  have hsq : deriv (radialPressureProlifDeriv muDeath rn rq) rq -
      deriv (radialPressureQuiescentDeriv muDeath rn) rq = -1 := by
    linarith [radialPressure_secondDeriv_jump_rq muDeath rn hrq_pos.ne']
  have hsn : deriv (radialPressureQuiescentDeriv muDeath rn) rn -
      deriv (radialPressureNecroticDeriv muDeath) rn = -muDeath := by
    linarith [radialPressure_secondDeriv_jump_rn muDeath hrn.ne']
  rw [hsq] at hp_deriv_rq_printed
  rw [hsn] at hp_deriv_rn_printed
  have hcore := linear_stability_dispersion_of_multipliers hk hdExt0 hdExt1 hlam hrn hrnq hrqp hrp
    halphaP hc_outer hc_cont_rp hc_cont_rq hc_cont_rn hc_deriv_rp hc_deriv_rq hc_deriv_rn
    hc_thresh_rq hc_thresh_rn hp_yl_rp hp_cont_rq hp_cont_rn hp_flux_rp
    hp_deriv_rq_printed hp_deriv_rn_printed
  refine ⟨⟨hsq, hsn⟩, ?_⟩
  rw [hcore, dispersionRelation_def, innerPerturbationTerm_def]
  ring

/-- **Erratum 2 counterexample on `standardStationaryParams` and `standardStationaryRadii`**:
under all standing positivity, oxygen threshold, and radial stationarity hypotheses for `k = 2`,
solving the printed derivative-continuity system yields an implicit growth rate strictly greater
than `dispersionRelation`. -/
theorem erratum_2_standardStationary_counterexample :
    let (rn, rq, rp) := standardStationaryRadii
    let par := standardStationaryParams
    par.IsPositive ∧ HasRadialOxygenEqs par rn rq rp ∧
      radialVolumeDeriv par.muDeath rn rq rp = 0 ∧
      ∃ a1Ext a2Ext a1P a2P a1Q a2Q a1N alphaQ alphaN c2Ext c1P c2P c1Q c2Q c1N : ℝ,
        planarRadialAmp 2 a1Ext a2Ext 1 = 0 ∧
        planarRadialAmp 2 a1Ext a2Ext rp = planarRadialAmp 2 a1P a2P rp ∧
        planarRadialAmp 2 a1P a2P rq = planarRadialAmp 2 a1Q a2Q rq ∧
        planarRadialAmp 2 a1Q a2Q rn = planarRadialAmp 2 a1N 0 rn ∧
        deriv (planarRadialAmp 2 a1Ext a2Ext) rp -
          deriv (planarRadialAmp 2 a1P a2P) rp = par.lam * 1 ∧
        deriv (planarRadialAmp 2 a1P a2P) rq - deriv (planarRadialAmp 2 a1Q a2Q) rq = 0 ∧
        deriv (planarRadialAmp 2 a1Q a2Q) rn - deriv (planarRadialAmp 2 a1N 0) rn =
          -par.lam * alphaN ∧
        alphaQ * radialOxygenAnnulusDeriv par.lam rn rq + planarRadialAmp 2 a1Q a2Q rq = 0 ∧
        alphaN * radialOxygenAnnulusDeriv par.lam rn rn + planarRadialAmp 2 a1Q a2Q rn = 0 ∧
        planarRadialAmp 2 c1P c2P rp = planarRadialAmp 2 0 c2Ext rp +
          (radialPressureOuterDeriv par.dExt par.muDeath rn rq rp rp -
            radialPressureProlifDeriv par.muDeath rn rq rp +
            par.sigma * (((2 : ℝ) ^ 2 - 1) / rp ^ 2)) * 1 ∧
        planarRadialAmp 2 c1P c2P rq = planarRadialAmp 2 c1Q c2Q rq ∧
        planarRadialAmp 2 c1Q c2Q rn = planarRadialAmp 2 c1N 0 rn ∧
        deriv (planarRadialAmp 2 c1P c2P) rp +
            deriv (radialPressureProlifDeriv par.muDeath rn rq) rp * 1 =
          par.dExt * (deriv (planarRadialAmp 2 0 c2Ext) rp +
            deriv (radialPressureOuterDeriv par.dExt par.muDeath rn rq rp) rp * 1) ∧
        deriv (planarRadialAmp 2 c1P c2P) rq - deriv (planarRadialAmp 2 c1Q c2Q) rq =
          (deriv (radialPressureProlifDeriv par.muDeath rn rq) rq -
            deriv (radialPressureQuiescentDeriv par.muDeath rn) rq) * alphaQ ∧
        deriv (planarRadialAmp 2 c1Q c2Q) rn - deriv (planarRadialAmp 2 c1N 0) rn =
          (deriv (radialPressureQuiescentDeriv par.muDeath rn) rn -
            deriv (radialPressureNecroticDeriv par.muDeath) rn) * alphaN ∧
        dispersionRelation 2 par.dExt par.muDeath par.sigma rn rq rp <
          implicitDispersionRelation par.muDeath rn rq rp 1
            (deriv (planarRadialAmp 2 c1P c2P) rp) := by
  have hr_eq : standardStationaryRadii = (1 / 8, 1 / 4, 1 / 3) := standardStationaryRadii_def
  have hd0 : standardStationaryParams.dExt ≠ 0 := standardStationaryParams_isPositive.dExt_pos.ne'
  have hd1 : standardStationaryParams.dExt ≠ -1 :=
    ne_of_gt (by linarith [standardStationaryParams_isPositive.dExt_pos])
  have hlam : standardStationaryParams.lam ≠ 0 := standardStationaryParams_isPositive.lam_pos.ne'
  obtain ⟨a1Ext, a2Ext, a1P, a2P, a1Q, a2Q, a1N, alphaQ, alphaN,
    ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, _, _⟩ :=
    oxygen_perturbation_coefficients_exists (k := 2) (by norm_num) hlam
      (rn := 1 / 8) (rq := 1 / 4) (rp := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) 1
  obtain ⟨c2Ext, c1P, c2P, c1Q, c2Q, c1N, hp1, hp2, hp3, hp4, hp5, hp6⟩ :=
    pressure_perturbation_coefficients_core (k := 2) (by norm_num) hd1
      (dExt := standardStationaryParams.dExt) (muDeath := standardStationaryParams.muDeath)
      (sigma := standardStationaryParams.sigma) (rn := 1 / 8) (rq := 1 / 4) (rp := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (sQ := -1)
      (sN := -standardStationaryParams.muDeath) 1 alphaQ alphaN
  have hp5' : deriv (planarRadialAmp 2 c1P c2P) (1 / 4) -
      deriv (planarRadialAmp 2 c1Q c2Q) (1 / 4) =
      (deriv (radialPressureProlifDeriv standardStationaryParams.muDeath (1 / 8) (1 / 4)) (1 / 4) -
        deriv (radialPressureQuiescentDeriv standardStationaryParams.muDeath (1 / 8)) (1 / 4)) *
        alphaQ := by
    have h := radialPressure_secondDeriv_jump_rq standardStationaryParams.muDeath (1 / 8)
      (by norm_num : (1 / 4 : ℝ) ≠ 0)
    linear_combination hp5 + alphaQ * h
  have hp6' : deriv (planarRadialAmp 2 c1Q c2Q) (1 / 8) -
      deriv (planarRadialAmp 2 c1N 0) (1 / 8) =
      (deriv (radialPressureQuiescentDeriv standardStationaryParams.muDeath (1 / 8)) (1 / 8) -
        deriv (radialPressureNecroticDeriv standardStationaryParams.muDeath) (1 / 8)) * alphaN := by
    have h := radialPressure_secondDeriv_jump_rn standardStationaryParams.muDeath
      (by norm_num : (1 / 8 : ℝ) ≠ 0)
    linear_combination hp6 + alphaN * h
  have herr := (erratum_2_printed_deriv_jump_sign (k := 2) (by norm_num) hd0 hd1 hlam
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_ne_zero
    ho1 ho2 ho3 ho4 ho5 ho6 ho7 ho8 ho9 hp1 hp2 hp3 hp4 hp5' hp6').2
  have hdiff_pos : 0 < 2 * (standardStationaryParams.dExt / (1 + standardStationaryParams.dExt)) *
      innerPerturbationTerm 2 standardStationaryParams.muDeath (1 / 8) (1 / 4) (1 / 3) := by
    have hd_pos := standardStationaryParams_isPositive.dExt_pos
    have hi_pos := innerPerturbationTerm_pos (k := 2) (by norm_num)
      standardStationaryParams_isPositive.muDeath_nonneg (rn := 1 / 8) (rq := 1 / 4) (rp := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (div_pos hd_pos (by linarith))) hi_pos
  dsimp only
  rw [hr_eq]
  exact ⟨standardStationaryParams_isPositive,
    by simpa [hr_eq] using standardStationaryRadii_hasRadialOxygenEqs,
    by simpa [hr_eq] using standardStationaryRadii_stationary,
    a1Ext, a2Ext, a1P, a2P, a1Q, a2Q, a1N, alphaQ, alphaN, c2Ext, c1P, c2P, c1Q, c2Q, c1N,
    ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, hp1, hp2, hp3, hp4, hp5', hp6',
    by linarith [herr, hdiff_pos]⟩

end SourceErratum2

end Papers.arxiv_2309_07889

end
