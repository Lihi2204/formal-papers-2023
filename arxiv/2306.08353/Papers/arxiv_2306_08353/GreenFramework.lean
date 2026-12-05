module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Lee, Yun-Feng Lo, Jen-Ming Wu,
   Min-Hsiu Hsieh, "Characterizing First Arrival Position Channels: Noise Distribution and
   Capacity Analysis", arXiv:2306.08353 (v1), https://arxiv.org/abs/2306.08353. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.EuclideanExit
public import Papers.arxiv_2306_08353.DynkinFormula

import PaperLib.Probability.BrownianMotion.EuclideanHarmonicExit
import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Elliptic Dirichlet BVP and Dynkin–Green FAP Framework (`arXiv:2306.08353v1`, Section III-B)

This module formalizes Section III-B (`section3.tex`, lines 150–288) of Lee, Lo, Wu, and Hsieh
(`arXiv:2306.08353v1`) under standard Lean axioms (re-exporting the stopping-time Dynkin formula
and general-drift bounded-domain BVP from `Papers.arxiv_2306_08353.DynkinFormula`):

- Unconditional zero-drift ball harmonic boundary representation
  `integral_stopped_ball_eq_of_solvesEllipticDirichletBVP` (requiring `C²` only on the open ball),
- Absorbing half-space `channelHalfSpace d` exit analysis
  (`ae_firstExitTime_channelHalfSpace_lt_top`, `integral_firstExitTime_channelHalfSpace`,
  `integral_stopped_channelHalfSpace_eq_fapDensity`),
- Variational uniqueness (`eq_of_forall_integral_contDiff_hasCompactSupport_eq`) on continuous
  boundary kernels. The general open-domain elliptic Dirichlet BVP boundary representation
  (`integral_stopped_eq_of_solvesEllipticDirichletBVP`), the fundamental FAP density / elliptic
  Green normal-derivative relation (`fapDensity_eq_abs_greenNormalDeriv`), and its concrete 3D
  half-space BVP instantiation on `driftDiffusionGreen3D` are formalized in
  `Papers.arxiv_2306_08353.OpenDomainBVP`, `Papers.arxiv_2306_08353.Green3DPoissonExt`, and
  `Papers.arxiv_2306_08353.HalfSpaceGreenBVP`, while explicit 2D linear, 3D planar, and 3D
  exterior spherical Green kernels are formalized in `Papers.arxiv_2306_08353.HelmholtzGreen` and
  `Papers.arxiv_2306_08353.SphericalReceiver`.

## Main declarations

- `Papers.arxiv_2306_08353.integral_stopped_ball_eq_of_solvesEllipticDirichletBVP`
- `Papers.arxiv_2306_08353.ae_firstExitTime_channelHalfSpace_lt_top`,
  `Papers.arxiv_2306_08353.integral_firstExitTime_channelHalfSpace`,
  `Papers.arxiv_2306_08353.integral_stopped_channelHalfSpace_eq_fapDensity`
- `Papers.arxiv_2306_08353.eq_of_forall_integral_contDiff_hasCompactSupport_eq`

## Source correspondence

- `section3.tex`, lines 150–288 (elliptic Dirichlet BVP, Dynkin's formula, and stopped boundary
  expectation).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_08353

open Bornology Filter InformationTheory InnerProductSpace Laplacian Matrix MeasureTheory Metric
  ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Gradient Matrix NNReal RealInnerProductSpace Topology

/-! ### Section III-B & III-C: Elliptic Dirichlet BVP, Half-Space Exit & Green Uniqueness -/

section DynkinGreenFramework

private lemma exists_unit_volatility_brownian {D : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin D → ℝ≥0 → Ω → ℝ} (hB : IsIndepBrownian B P)
    {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) :
    ∃ B₁ : Fin D → ℝ≥0 → Ω → ℝ, IsIndepBrownian B₁ P ∧
      ∀ i t ω, σ₀ * B i t ω = B₁ i (⟨σ₀ ^ 2, sq_nonneg σ₀⟩ * t) ω := by
  let c2 : ℝ≥0 := ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
  rcases lt_trichotomy σ₀ 0 with hneg | rfl | hpos
  · have hpos' : 0 < (-σ₀)⁻¹ := inv_pos.mpr (neg_pos.mpr hneg)
    let c' : ℝ≥0 := ⟨((-σ₀)⁻¹) ^ 2, sq_nonneg ((-σ₀)⁻¹)⟩
    refine ⟨_, hB.neg.scale hpos', fun i t ω ↦ ?_⟩
    have hmul : c' * (c2 * t) = t := by
      ext; change ((-σ₀)⁻¹) ^ 2 * (σ₀ ^ 2 * (t : ℝ)) = (t : ℝ); field_simp [hσ₀]
    change σ₀ * B i t ω = ((-σ₀)⁻¹)⁻¹ * (-B i (c' * (c2 * t)) ω)
    rw [hmul, inv_inv, neg_mul_neg]
  · exact absurd rfl hσ₀
  · have hpos' : 0 < σ₀⁻¹ := inv_pos.mpr hpos
    let c' : ℝ≥0 := ⟨(σ₀⁻¹) ^ 2, sq_nonneg (σ₀⁻¹)⟩
    refine ⟨_, hB.scale hpos', fun i t ω ↦ ?_⟩
    have hmul : c' * (c2 * t) = t := by
      ext; change (σ₀⁻¹) ^ 2 * (σ₀ ^ 2 * (t : ℝ)) = (t : ℝ); field_simp [hσ₀]
    change σ₀ * B i t ω = (σ₀⁻¹)⁻¹ * B i (c' * (c2 * t)) ω
    rw [hmul, inv_inv]

private lemma firstExitTime_timeScale_lt_top_iff {Ω E : Type*} {X Y : ℝ≥0 → Ω → E}
    {U : Set E} {c : ℝ≥0} (hc : c ≠ 0) (hXY : ∀ t ω, X t ω = Y (c * t) ω) (ω : Ω) :
    firstExitTime X U ω < ⊤ ↔ firstExitTime Y U ω < ⊤ := by
  rw [firstExitTime_eq_hittingAfter, firstExitTime_eq_hittingAfter, lt_top_iff_ne_top,
    lt_top_iff_ne_top, Ne, Ne, hittingAfter_eq_top_iff, hittingAfter_eq_top_iff]
  refine not_congr ⟨fun h s _ hs ↦ ?_, fun h r _ hr ↦ ?_⟩
  · exact h (c⁻¹ * s) zero_le (by rwa [hXY, mul_inv_cancel_left₀ hc])
  · exact h (c * r) zero_le (by rwa [← hXY])

private lemma firstExitTime_timeScale_untopD {Ω E : Type*} {X Y : ℝ≥0 → Ω → E}
    {U : Set E} {c : ℝ≥0} (hc : 0 < c) (hXY : ∀ t ω, X t ω = Y (c * t) ω) (ω : Ω) :
    (firstExitTime Y U ω).untopD 0 = c * (firstExitTime X U ω).untopD 0 := by
  classical
  rw [firstExitTime_eq_hittingAfter, firstExitTime_eq_hittingAfter, hittingAfter_def,
    hittingAfter_def]
  let SX : Set ℝ≥0 := {r : ℝ≥0 | 0 ≤ r ∧ X r ω ∈ Uᶜ}
  let SY : Set ℝ≥0 := {s : ℝ≥0 | 0 ≤ s ∧ Y s ω ∈ Uᶜ}
  change (if ∃ j, j ∈ SY then ((sInf SY : ℝ≥0) : WithTop ℝ≥0) else ⊤).untopD 0 =
    c * (if ∃ j, j ∈ SX then ((sInf SX : ℝ≥0) : WithTop ℝ≥0) else ⊤).untopD 0
  have hex : (∃ j, j ∈ SY) ↔ (∃ j, j ∈ SX) :=
    ⟨fun ⟨s, hs⟩ ↦ ⟨c⁻¹ * s, ⟨zero_le, by rw [hXY, mul_inv_cancel_left₀ hc.ne']; exact hs.2⟩⟩,
     fun ⟨r, hr⟩ ↦ ⟨c * r, ⟨zero_le, by rw [← hXY]; exact hr.2⟩⟩⟩
  by_cases hX : ∃ j, j ∈ SX
  · have hY : ∃ j, j ∈ SY := hex.mpr hX
    simp only [hY, hX, ↓reduceIte]
    change sInf SY = c * sInf SX
    rcases hX with ⟨r₀, hr₀⟩
    rcases hY with ⟨s₀, hs₀⟩
    refine le_antisymm ?_ ?_
    · have hle : ∀ r ∈ SX, c⁻¹ * sInf SY ≤ r := fun r hr ↦ by
        have hcr : c * r ∈ SY := ⟨zero_le, by rw [← hXY]; exact hr.2⟩
        have h1 : sInf SY ≤ c * r := csInf_le ⟨0, fun _ _ ↦ zero_le⟩ hcr
        calc c⁻¹ * sInf SY ≤ c⁻¹ * (c * r) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
          _ = r := inv_mul_cancel_left₀ hc.ne' r
      have h2 : c⁻¹ * sInf SY ≤ sInf SX := le_csInf ⟨r₀, hr₀⟩ hle
      calc sInf SY = c * (c⁻¹ * sInf SY) := (mul_inv_cancel_left₀ hc.ne' _).symm
        _ ≤ c * sInf SX := mul_le_mul_of_nonneg_left h2 hc.le
    · have hle : ∀ s ∈ SY, c * sInf SX ≤ s := fun s hs ↦ by
        have hcs : c⁻¹ * s ∈ SX := ⟨zero_le, by rw [hXY, mul_inv_cancel_left₀ hc.ne']; exact hs.2⟩
        have h1 : sInf SX ≤ c⁻¹ * s := csInf_le ⟨0, fun _ _ ↦ zero_le⟩ hcs
        calc c * sInf SX ≤ c * (c⁻¹ * s) := mul_le_mul_of_nonneg_left h1 hc.le
          _ = s := mul_inv_cancel_left₀ hc.ne' s
      exact le_csInf ⟨s₀, hs₀⟩ hle
  · have hY : ¬ ∃ j, j ∈ SY := mt hex.mp hX
    simp [hY, hX]

/-- Unconditional stopping-time boundary representation on bounded Euclidean balls: for
`[NeZero D]`, `σ₀ ≠ 0`, `R > 0`, `x ∈ ball c R`, and `ϕ` of class `C²` on `ball c R` solving
`SolvesEllipticDirichletBVP (ball c R) 0 σ₀ g ϕ`, the stopped zero-drift isotropic Brownian motion
`X_t = x + σ₀ B_t` at `τ = firstExitTime X (ball c R)` satisfies `∫ ω, g (X ((τ ω).untopD 0) ω) ∂P`
`= ϕ x`. -/
theorem integral_stopped_ball_eq_of_solvesEllipticDirichletBVP {D : ℕ} [NeZero D] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : Fin D → ℝ≥0 → Ω → ℝ}
    (hB : IsIndepBrownian B P) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) {c x : EuclideanSpace ℝ (Fin D)}
    {R : ℝ} (hR : 0 < R) (hx : x ∈ Metric.ball c R) {g ϕ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hcd : ContDiffOn ℝ 2 ϕ (Metric.ball c R))
    (hBVP : SolvesEllipticDirichletBVP (Metric.ball c R) 0 σ₀ g ϕ) :
    ∫ ω, g (driftedIsotropicBrownian x 0 σ₀ B
      ((firstExitTime (driftedIsotropicBrownian x 0 σ₀ B) (Metric.ball c R) ω).untopD 0) ω) ∂P =
      ϕ x := by
  obtain ⟨B₁, hB₁, hscale⟩ := exists_unit_volatility_brownian hB hσ₀
  let c2 : ℝ≥0 := ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
  have hc2 : 0 < c2 := by exact_mod_cast sq_pos_of_ne_zero hσ₀
  let X := driftedIsotropicBrownian x 0 σ₀ B
  let Y := euclideanDisplacedProcess x B₁
  have hXY : ∀ t ω, X t ω = Y (c2 * t) ω := fun t ω ↦ by
    ext i
    simp [X, Y, driftedIsotropicBrownian_apply, euclideanDisplacedProcess_apply, hscale i t ω]
    rfl
  have hstop : ∀ ω, X ((firstExitTime X (Metric.ball c R) ω).untopD 0) ω =
      Y ((firstExitTime Y (Metric.ball c R) ω).untopD 0) ω := fun ω ↦ by
    rw [hXY, firstExitTime_timeScale_untopD hc2 hXY ω]
  simp_rw [show ∀ ω, driftedIsotropicBrownian x 0 σ₀ B
      ((firstExitTime (driftedIsotropicBrownian x 0 σ₀ B) (Metric.ball c R) ω).untopD 0) ω =
      Y ((firstExitTime Y (Metric.ball c R) ω).untopD 0) ω from hstop]
  have hharm : HarmonicOnNhd ϕ (Metric.ball c R) := by
    intro z hz
    have hcd_z : ContDiffAt ℝ 2 ϕ z := hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
    refine ⟨hcd_z, ?_⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    have hpde := hBVP.2.1 w hw
    rw [isotropicDiffusionOp_apply, inner_zero_left, add_zero, mul_eq_zero] at hpde
    rcases hpde with hσ0 | hlap
    · exact absurd hσ0 (div_ne_zero (pow_ne_zero 2 hσ₀) two_ne_zero)
    · exact hlap
  have hcl : ContinuousOn ϕ (Metric.closedBall c R) := by
    simpa only [closure_ball c hR.ne'] using hBVP.1
  have hdyn : ∫ ω, ϕ (Y ((firstExitTime Y (Metric.ball c R) ω).untopD 0) ω) ∂P = ϕ x :=
    hB₁.integral_stopped_ball_eq_of_harmonicOnNhd hR hx hcl hharm
  have hcont_Y : ∀ᵐ ω ∂P, Continuous (Y · ω) := by
    filter_upwards [ae_all_iff.mpr hB₁.ae_continuous] with ω hω
    exact continuous_euclideanDisplacedProcess x hω
  have h0_Y : ∀ᵐ ω ∂P, Y 0 ω = x := by
    filter_upwards [ae_all_iff.mpr fun i ↦
      (hB₁.toIsIndepPreBrownian.coord i).eval_zero_ae_eq_zero] with ω hω
    exact euclideanDisplacedProcess_zero_of_eq_zero x hω
  have hfin_Y : ∀ᵐ ω ∂P, firstExitTime Y (Metric.ball c R) ω < ⊤ :=
    hB₁.ae_firstExitTime_lt_top_of_isBounded x Metric.isBounded_ball
  rw [← hdyn]
  refine integral_congr_ae ?_
  filter_upwards [hcont_Y, h0_Y, hfin_Y] with ω hcont h0 hfin
  exact (hBVP.2.2 _
    (mem_frontier_of_firstExitTime_lt_top Metric.isOpen_ball hcont (h0 ▸ hx) hfin)).symm

private lemma mem_channelHalfSpace_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ channelHalfSpace d ↔ 0 < verticalPart x := Iff.rfl

private lemma firstExitTime_channelHalfSpace_eq_levelPassageTime {d : ℕ} {Ω : Type*}
    (xPar : EuclideanSpace ℝ (Fin d)) (lam : ℝ) (u : EuclideanSpace ℝ (Fin (d + 1)))
    (W : Fin (d + 1) → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    firstExitTime (driftedIsotropicBrownian (joinAmbient xPar lam) u (-1) W)
      (channelHalfSpace d) ω =
      levelPassageTime (driftedBrownian (-verticalPart u) 1 (W (Fin.last d))) lam ω := by
  classical
  have hiff (r : ℝ≥0) :
      driftedIsotropicBrownian (joinAmbient xPar lam) u (-1) W r ω ∈ (channelHalfSpace d)ᶜ ↔
        driftedBrownian (-verticalPart u) 1 (W (Fin.last d)) r ω ∈ Ici lam := by
    simp only [mem_compl_iff, mem_channelHalfSpace_iff, not_lt, mem_Ici,
      verticalPart_apply, driftedIsotropicBrownian_apply, driftedBrownian_apply]
    have hlast : joinAmbient xPar lam (Fin.last d) = lam := verticalPart_joinAmbient xPar lam
    rw [hlast]
    constructor <;> intro hle <;> linarith
  rw [firstExitTime_eq_hittingAfter, levelPassageTime_def, hittingAfter_def, hittingAfter_def]
  dsimp only
  simp_rw [hiff]

private lemma iIndepFun_continuousPaths {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P)
    (hcont : ∀ i ω, Continuous (W i · ω)) :
    iIndepFun (fun i ω ↦ (⟨fun t ↦ W i t ω, hcont i ω⟩ : C(ℝ≥0, ℝ))) P := by
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le hW.iIndepFun.iIndep fun i ↦ ?_
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_le_comap_pi (g := W i) t

private lemma integral_parallel_gaussian_slice {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P)
    (xPar uPar : EuclideanSpace ℝ (Fin d)) {s : ℝ≥0} (hs : 0 < (s : ℝ))
    {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk_cont : Continuous k) :
    ∫ ω, k (xPar + (s : ℝ) • uPar - WithLp.toLp 2 (fun j : Fin d ↦ W j s ω)) ∂P =
      ∫ y : EuclideanSpace ℝ (Fin d),
        k y * isotropicGaussianPDF (s : ℝ) ((y - xPar) - (s : ℝ) • uPar) := by
  let m : EuclideanSpace ℝ (Fin d) := xPar + (s : ℝ) • uPar
  have hstep1 : ∫ ω, k (m - WithLp.toLp 2 (fun j : Fin d ↦ W j s ω)) ∂P =
      ∫ z : Fin d → ℝ, k (m + √(s : ℝ) • WithLp.toLp 2 z)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
    have h := integral_driftedIsotropicBrownian_eq_pi_gaussian hW.neg xPar uPar 1 s hk_cont
    rw [one_mul] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ congr_arg k (PiLp.ext fun j ↦ ?_))
    simp [m, driftedIsotropicBrownian_apply, sub_eq_add_neg]
  rw [hstep1, TauCeti.Probability.pi_gaussianReal_eq_withDensity (Fin d),
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_prod_gaussianPDFReal _).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hmp : MeasurePreserving (@WithLp.toLp 2 (Fin d → ℝ))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) volume :=
    PiLp.volume_preserving_toLp (ι := Fin d)
  let eL := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp' : MeasurePreserving eL.symm volume
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) := hmp.symm eL
  have hstep2 : (∫ z : Fin d → ℝ,
        (ENNReal.ofReal (∏ i : Fin d, gaussianPDFReal 0 1 (z i))).toReal •
          k (m + √(s : ℝ) • WithLp.toLp 2 z)
          ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))) =
      ∫ w : EuclideanSpace ℝ (Fin d),
        k (m + √(s : ℝ) • w) * ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / 2)) := by
    rw [← hmp'.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (TauCeti.Probability.prod_gaussianPDFReal_pos (Fin d) _).le,
      TauCeti.Probability.prod_gaussianPDFReal_zero_one (Fin d) (eL.symm w), Fintype.card_fin]
    have hnorm : (∑ i : Fin d, (eL.symm w i) ^ 2) = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [eL]
    have heL : WithLp.toLp 2 (eL.symm w) = w := eL.apply_symm_apply w
    rw [hnorm, heL, mul_comm]
  rw [hstep2]
  have hR : 0 < √(s : ℝ) := sqrt_pos.mpr hs
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    k (m + z) * ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖(√(s : ℝ))⁻¹ • z‖ ^ 2 / 2))
  have hF_scale : (fun w : EuclideanSpace ℝ (Fin d) ↦
        k (m + √(s : ℝ) • w) * ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / 2))) =
      fun w ↦ F (√(s : ℝ) • w) := by
    ext w; dsimp only [F]; rw [inv_smul_smul₀ hR.ne']
  rw [hF_scale, (volume : Measure (EuclideanSpace ℝ (Fin d))).integral_comp_smul_of_nonneg F
    (√(s : ℝ)) (hR := hR.le), smul_eq_mul, ← integral_const_mul]
  have hF_pdf : (fun z : EuclideanSpace ℝ (Fin d) ↦
        (√(s : ℝ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹ * F z) =
      fun z ↦ k (m + z) * isotropicGaussianPDF (s : ℝ) z := by
    ext z
    dsimp only [F]
    rw [isotropicGaussianPDF_apply hs, finrank_euclideanSpace_fin]
    have hpow : (√(s : ℝ) ^ d)⁻¹ * (2 * π) ^ (-(d : ℝ) / 2) =
        (2 * π * (s : ℝ)) ^ (-(d : ℝ) / 2) := by
      rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hs.le, ← rpow_neg hs.le,
        mul_rpow (by positivity : 0 ≤ 2 * π) hs.le]
      ring_nf
    have hnorm_z : -‖(√(s : ℝ))⁻¹ • z‖ ^ 2 / 2 = -‖z‖ ^ 2 / (2 * (s : ℝ)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, mul_pow, inv_pow, sq_sqrt hs.le]
      ring
    rw [hnorm_z]
    calc (√(s : ℝ) ^ d)⁻¹ *
          (k (m + z) * ((2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * s))))
        = k (m + z) * (((√(s : ℝ) ^ d)⁻¹ * (2 * π) ^ (-(d : ℝ) / 2)) *
            Real.exp (-‖z‖ ^ 2 / (2 * s))) := by ring
      _ = k (m + z) * ((2 * π * s) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * s))) := by
            rw [hpow]
  rw [hF_pdf, ← integral_add_left_eq_self
    (fun y ↦ k y * isotropicGaussianPDF (s : ℝ) ((y - xPar) - (s : ℝ) • uPar)) m]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only [m]
  congr 2
  abel

private lemma exists_clean_halfSpace_reduction {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin (d + 1) → ℝ≥0 → Ω → ℝ} (hB : IsIndepBrownian B P)
    (xPar : EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin (d + 1))) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) :
    ∃ (W' : Fin (d + 1) → ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ),
      IsIndepBrownian W' P ∧ IsFilteredIndepPreBrownian ℱ W' P ∧
      (∀ i ω, Continuous (W' i · ω)) ∧ (∀ i ω, W' i 0 ω = 0) ∧
      (∀ i t, Measurable (W' i t)) ∧
      (∀ᵐ ω ∂P,
        let X := driftedIsotropicBrownian (joinAmbient xPar lam) v σ₀ B
        let u := normalizedDrift v σ₀
        let τ' := levelPassageTime (driftedBrownian (-verticalPart u) 1 (W' (Fin.last d))) lam
        (firstExitTime X (channelHalfSpace d) ω < ⊤ ↔ τ' ω < ⊤) ∧
        σ₀ ^ 2 * (((firstExitTime X (channelHalfSpace d) ω).untopD 0 : ℝ≥0) : ℝ) =
          (((τ' ω).untopD 0 : ℝ≥0) : ℝ) ∧
        X ((firstExitTime X (channelHalfSpace d) ω).untopD 0) ω =
          driftedIsotropicBrownian (joinAmbient xPar lam) u (-1) W' ((τ' ω).untopD 0) ω) := by
  obtain ⟨B₁, hB₁, hscale⟩ := exists_unit_volatility_brownian hB hσ₀
  let c2 : ℝ≥0 := ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
  have hc2 : 0 < c2 := by exact_mod_cast sq_pos_of_ne_zero hσ₀
  let u := normalizedDrift v σ₀
  let X := driftedIsotropicBrownian (joinAmbient xPar lam) v σ₀ B
  let Y := driftedIsotropicBrownian (joinAmbient xPar lam) u 1 B₁
  have hXY : ∀ t ω, X t ω = Y (c2 * t) ω := fun t ω ↦ by
    ext i
    simp only [X, Y, driftedIsotropicBrownian_apply, one_mul, hscale i t ω]
    rw [show u i = v i / σ₀ ^ 2 from normalizedDrift_apply v σ₀ i]
    congr 1; congr 1
    change (t : ℝ) * v i = (σ₀ ^ 2 * (t : ℝ)) * (v i / σ₀ ^ 2)
    field_simp [hσ₀]
  obtain ⟨W', ℱ, hW'_ind, hW'_filt, hW'_cont, hW'_zero, hW'_meas, hBW'⟩ :=
    hB₁.neg.exists_clean_filtered_version
  refine ⟨W', ℱ, hW'_ind, hW'_filt, hW'_cont, hW'_zero, hW'_meas, ?_⟩
  filter_upwards [hBW'] with ω hω
  let Y' := driftedIsotropicBrownian (joinAmbient xPar lam) u (-1) W'
  have hpath : ∀ t, Y t ω = Y' t ω := fun t ↦ by
    ext i; simp [Y, Y', driftedIsotropicBrownian_apply, ← hω i t]
  have htime : firstExitTime Y (channelHalfSpace d) ω =
      levelPassageTime (driftedBrownian (-verticalPart u) 1 (W' (Fin.last d))) lam ω := by
    rw [← firstExitTime_channelHalfSpace_eq_levelPassageTime xPar lam u W' ω]
    simp only [firstExitTime_apply]; simp_rw [hpath]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [firstExitTime_timeScale_lt_top_iff hc2.ne' hXY ω, htime]
  · rw [← htime, firstExitTime_timeScale_untopD hc2 hXY ω]; rfl
  · let τL := levelPassageTime (driftedBrownian (-verticalPart u) 1 (W' (Fin.last d))) lam
    change X ((firstExitTime X (channelHalfSpace d) ω).untopD 0) ω = Y' ((τL ω).untopD 0) ω
    rw [hXY, ← firstExitTime_timeScale_untopD hc2 hXY ω, hpath, htime]

/-- Almost-sure finiteness of the first arrival time on the absorbing half-space
`channelHalfSpace d`
when the vertical drift points strictly toward the receiver (`verticalPart v < 0`, `σ₀ ≠ 0`,
`lam > 0`). -/
theorem ae_firstExitTime_channelHalfSpace_lt_top {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin (d + 1) → ℝ≥0 → Ω → ℝ} (hB : IsIndepBrownian B P)
    (xPar : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    {v : EuclideanSpace ℝ (Fin (d + 1))} (hv : verticalPart v < 0) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) :
    ∀ᵐ ω ∂P, firstExitTime (driftedIsotropicBrownian (joinAmbient xPar lam) v σ₀ B)
      (channelHalfSpace d) ω < ⊤ := by
  obtain ⟨W', ℱ, hW'_ind, hW'_filt, hW'_cont, hW'_zero, hW'_meas, hred⟩ :=
    exists_clean_halfSpace_reduction hB xPar lam v hσ₀
  have := hW'_ind.toIsIndepPreBrownian.isProbabilityMeasure
  let u := normalizedDrift v σ₀
  have hu_vert : verticalPart u < 0 := by
    rw [verticalPart_apply, normalizedDrift_apply, ← verticalPart_apply]
    exact div_neg_of_neg_of_pos hv (sq_pos_of_ne_zero hσ₀)
  let τL := levelPassageTime (driftedBrownian (-verticalPart u) 1 (W' (Fin.last d))) lam
  have hτL_meas : Measurable τL :=
    measurable_levelPassageTime
      (fun t ↦ measurable_driftedBrownian _ 1 (fun s ↦ hW'_meas (Fin.last d) s) t)
      (fun ω ↦ continuous_driftedBrownian _ 1 (hW'_cont (Fin.last d) ω)) lam
  have hprob := (hW'_filt.coord_isFilteredPreBrownianReal (Fin.last d))
    |>.prob_levelPassageTime_driftedBrownian_lt_top (hW'_cont (Fin.last d))
      (hW'_zero (Fin.last d)) (neg_pos.mpr hu_vert).le hlam
  have hae_L : ∀ᵐ ω ∂P, τL ω < ⊤ :=
    ae_iff.mpr ((prob_compl_eq_zero_iff (measurableSet_lt hτL_meas measurable_const)).mpr hprob)
  filter_upwards [hred, hae_L] with ω hω hfin
  exact hω.1.mpr hfin

/-- Exact mean first arrival time `E^x[τ] = λ / (-v_D) < ∞` on `channelHalfSpace d` when
`verticalPart v < 0`, `σ₀ ≠ 0`, and `lam > 0`. -/
theorem integral_firstExitTime_channelHalfSpace {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : Fin (d + 1) → ℝ≥0 → Ω → ℝ} (hB : IsIndepBrownian B P)
    (xPar : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    {v : EuclideanSpace ℝ (Fin (d + 1))} (hv : verticalPart v < 0) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0) :
    ∫ ω, (((firstExitTime (driftedIsotropicBrownian (joinAmbient xPar lam) v σ₀ B)
      (channelHalfSpace d) ω).untopD 0 : ℝ≥0) : ℝ) ∂P = lam / (-verticalPart v) := by
  obtain ⟨W', ℱ, _, hW'_filt, hW'_cont, hW'_zero, _, hred⟩ :=
    exists_clean_halfSpace_reduction hB xPar lam v hσ₀
  let u := normalizedDrift v σ₀
  have hu_vert : verticalPart u < 0 := by
    rw [verticalPart_apply, normalizedDrift_apply, ← verticalPart_apply]
    exact div_neg_of_neg_of_pos hv (sq_pos_of_ne_zero hσ₀)
  have hmean := (hW'_filt.coord_isFilteredPreBrownianReal (Fin.last d))
    |>.integral_levelPassageTime_driftedBrownian (hW'_cont (Fin.last d))
      (hW'_zero (Fin.last d)) (neg_pos.mpr hu_vert) hlam
  have hae_eq : (fun ω ↦ (((levelPassageTime
        (driftedBrownian (-verticalPart u) 1 (W' (Fin.last d))) lam ω).untopD 0 : ℝ≥0) : ℝ)) =ᵐ[P]
      fun ω ↦ σ₀ ^ 2 * (((firstExitTime
        (driftedIsotropicBrownian (joinAmbient xPar lam) v σ₀ B)
        (channelHalfSpace d) ω).untopD 0 : ℝ≥0) : ℝ) := by
    filter_upwards [hred] with ω hω; exact hω.2.1.symm
  rw [integral_congr_ae hae_eq, integral_const_mul] at hmean
  have hu_val : -verticalPart u = (-verticalPart v) / σ₀ ^ 2 := by
    rw [verticalPart_apply, normalizedDrift_apply, ← verticalPart_apply]; ring
  rw [hu_val] at hmean
  have hσ2_ne : σ₀ ^ 2 ≠ 0 := pow_ne_zero 2 hσ₀
  calc ∫ ω, (((firstExitTime (driftedIsotropicBrownian (joinAmbient xPar lam) v σ₀ B)
        (channelHalfSpace d) ω).untopD 0 : ℝ≥0) : ℝ) ∂P
      = (σ₀ ^ 2)⁻¹ * (σ₀ ^ 2 *
          ∫ ω, (((firstExitTime (driftedIsotropicBrownian (joinAmbient xPar lam) v σ₀ B)
            (channelHalfSpace d) ω).untopD 0 : ℝ≥0) : ℝ) ∂P) := by field_simp [hσ2_ne]
    _ = (σ₀ ^ 2)⁻¹ * (lam / ((-verticalPart v) / σ₀ ^ 2)) := by rw [hmean]
    _ = lam / (-verticalPart v) := by field_simp [hσ2_ne, (neg_pos.mpr hv).ne']

private lemma integrable_bounded_hittingTime_prod {d : ℕ} (xPar : EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) {u : EuclideanSpace ℝ (Fin (d + 1))} (hu_ne : verticalPart u ≠ 0)
    {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk_cont : Continuous k) {C : ℝ}
    (hC : ∀ y, ‖k y‖ ≤ C) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      k p.2 * (hittingTimeKernel (verticalPart u) lam p.1 *
        isotropicGaussianPDF p.1 ((p.2 - xPar) - p.1 • parallelPart u)))
      (volume.prod volume) := by
  have hmeas_ht : Measurable (hittingTimeKernel (verticalPart u) lam) := by
    have heq : hittingTimeKernel (verticalPart u) lam =
        fun τ ↦ Real.exp (-(verticalPart u + |verticalPart u|) * lam) *
          inverseGaussianPDFReal (lam / |verticalPart u|) (lam ^ 2) τ :=
      funext (hittingTimeKernel_eq_exp_mul_inverseGaussianPDFReal hu_ne hlam)
    rw [heq]; exact (TauCeti.Probability.measurable_inverseGaussianPDFReal _ _).const_mul _
  have hmeas_gauss : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      isotropicGaussianPDF p.1 ((p.2 - xPar) - p.1 • parallelPart u)) := by
    let posFn : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      (2 * π * p.1) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖(p.2 - xPar) - p.1 • parallelPart u‖ ^ 2 / (2 * p.1))
    have hpos : Measurable posFn :=
      ((measurable_const.mul measurable_fst).pow_const _).mul
        (Real.measurable_exp.comp
          ((((measurable_snd.sub measurable_const).sub
            (measurable_fst.smul measurable_const)).norm.pow_const 2).neg.div
            (measurable_const.mul measurable_fst)))
    have hpw : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        isotropicGaussianPDF p.1 ((p.2 - xPar) - p.1 • parallelPart u)) =
        (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))).piecewise posFn 0 := by
      ext ⟨τ, y⟩
      by_cases hτ : 0 < τ
      · have hm : (τ, y) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) := ⟨hτ, trivial⟩
        simp [Set.piecewise_eq_of_mem _ _ _ hm, isotropicGaussianPDF_apply hτ, posFn]
      · have hm : (τ, y) ∉ Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) := fun h ↦ hτ h.1
        simp [Set.piecewise_eq_of_notMem _ _ _ hm, isotropicGaussianPDF_of_nonpos (not_lt.mp hτ)]
    rw [hpw]
    exact Measurable.piecewise (measurableSet_Ioi.prod MeasurableSet.univ) hpos measurable_const
  have hmeas_all : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      k p.2 * (hittingTimeKernel (verticalPart u) lam p.1 *
        isotropicGaussianPDF p.1 ((p.2 - xPar) - p.1 • parallelPart u))) :=
    (hk_cont.measurable.comp measurable_snd).mul ((hmeas_ht.comp measurable_fst).mul hmeas_gauss)
  have hdom_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      |C| * (hittingTimeKernel (verticalPart u) lam p.1 *
        isotropicGaussianPDF p.1 ((p.2 - xPar) - p.1 • parallelPart u))) :=
    measurable_const.mul ((hmeas_ht.comp measurable_fst).mul hmeas_gauss)
  have hdom_prod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      |C| * (hittingTimeKernel (verticalPart u) lam p.1 *
        isotropicGaussianPDF p.1 ((p.2 - xPar) - p.1 • parallelPart u)))
      (volume.prod volume) := by
    refine (integrable_prod_iff hdom_meas.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun τ ↦ ?_, ?_⟩
    · dsimp only
      exact (((integrable_isotropicGaussianPDF τ).comp_sub_right (τ • parallelPart u))
        |>.comp_sub_right xPar).const_mul _ |>.const_mul |C|
    · have hnorm_τ : (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin d),
          ‖|C| * (hittingTimeKernel (verticalPart u) lam τ *
            isotropicGaussianPDF τ ((y - xPar) - τ • parallelPart u))‖) =
          fun τ ↦ |C| * hittingTimeKernel (verticalPart u) lam τ := by
        ext τ
        have hnn : ∀ y : EuclideanSpace ℝ (Fin d),
            0 ≤ |C| * (hittingTimeKernel (verticalPart u) lam τ *
              isotropicGaussianPDF τ ((y - xPar) - τ • parallelPart u)) :=
          fun _ ↦ mul_nonneg (abs_nonneg C)
            (mul_nonneg (hittingTimeKernel_nonneg _ _ _) (isotropicGaussianPDF_nonneg _ _))
        simp_rw [Real.norm_of_nonneg (hnn _)]
        by_cases hτ : 0 < τ
        · rw [integral_const_mul, integral_const_mul,
            integral_sub_right_eq_self
              (fun n ↦ isotropicGaussianPDF τ (n - τ • parallelPart u)) xPar,
            integral_sub_right_eq_self (isotropicGaussianPDF τ),
            integral_isotropicGaussianPDF hτ, mul_one]
        · simp [hittingTimeKernel_of_nonpos (not_lt.mp hτ)]
      rw [hnorm_τ]; exact (integrable_hittingTimeKernel (verticalPart u) hlam).const_mul |C|
  refine hdom_prod.mono' hmeas_all.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  have hnn := mul_nonneg (hittingTimeKernel_nonneg (verticalPart u) lam p.1)
    (isotropicGaussianPDF_nonneg p.1 ((p.2 - xPar) - p.1 • parallelPart u))
  rw [norm_mul, Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right ((hC _).trans (le_abs_self C)) hnn

/-- Unconditional stopping-time boundary expectation on the FAP half-space `channelHalfSpace d`:
for `verticalPart v < 0`, `σ₀ ≠ 0`, `lam > 0`, and any bounded continuous observable `g`, the
stopped drift-diffusion `X_t = (xPar, lam) + t v + σ₀ B_t` at
`τ = firstExitTime X (channelHalfSpace d)` has boundary expectation
`∫ ω, g (X ((τ ω).untopD 0) ω) ∂P =`
`∫ y, g (joinAmbient y 0) * fapDensity d (v / σ₀²) lam (y - xPar)`. -/
theorem integral_stopped_channelHalfSpace_eq_fapDensity {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : Fin (d + 1) → ℝ≥0 → Ω → ℝ}
    (hB : IsIndepBrownian B P) (xPar : EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    {v : EuclideanSpace ℝ (Fin (d + 1))} (hv : verticalPart v < 0) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0)
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hg_cont : Continuous g)
    (hg_bdd : ∃ C, ∀ z, ‖g z‖ ≤ C) :
    ∫ ω, g (driftedIsotropicBrownian (joinAmbient xPar lam) v σ₀ B
      ((firstExitTime (driftedIsotropicBrownian (joinAmbient xPar lam) v σ₀ B)
        (channelHalfSpace d) ω).untopD 0) ω) ∂P =
      ∫ y : EuclideanSpace ℝ (Fin d),
        g (joinAmbient y 0) * fapDensity d (normalizedDrift v σ₀) lam (y - xPar) := by
  obtain ⟨C, hC⟩ := hg_bdd
  obtain ⟨W', ℱ, hW'_ind, hW'_filt, hW'_cont, hW'_zero, hW'_meas, hred⟩ :=
    exists_clean_halfSpace_reduction hB xPar lam v hσ₀
  have := hW'_ind.toIsIndepPreBrownian.isProbabilityMeasure
  let u := normalizedDrift v σ₀
  have hu_vert : verticalPart u < 0 := by
    rw [verticalPart_apply, normalizedDrift_apply, ← verticalPart_apply]
    exact div_neg_of_neg_of_pos hv (sq_pos_of_ne_zero hσ₀)
  have hu_ne : u ≠ 0 := fun h0 ↦ hu_vert.ne (by simp [h0])
  let τ' := levelPassageTime (driftedBrownian (-verticalPart u) 1 (W' (Fin.last d))) lam
  have hτ'_meas : Measurable τ' :=
    measurable_levelPassageTime
      (fun t ↦ measurable_driftedBrownian _ 1 (fun s ↦ hW'_meas (Fin.last d) s) t)
      (fun ω ↦ continuous_driftedBrownian _ 1 (hW'_cont (Fin.last d) ω)) lam
  have hprob := (hW'_filt.coord_isFilteredPreBrownianReal (Fin.last d))
    |>.prob_levelPassageTime_driftedBrownian_lt_top (hW'_cont (Fin.last d))
      (hW'_zero (Fin.last d)) (neg_pos.mpr hu_vert).le hlam
  have hae_fin : ∀ᵐ ω ∂P, τ' ω < ⊤ :=
    ae_iff.mpr ((prob_compl_eq_zero_iff (measurableSet_lt hτ'_meas measurable_const)).mpr hprob)
  let Γ : Fin (d + 1) → Ω → C(ℝ≥0, ℝ) := fun i ω ↦ ⟨fun t ↦ W' i t ω, hW'_cont i ω⟩
  have hΓ_meas : ∀ i, Measurable (Γ i) := fun i ↦
    ContinuousMap.measurable_iff_eval.mpr fun t ↦ hW'_meas i t
  let T_real : Ω → ℝ := fun ω ↦ (((τ' ω).untopD 0 : ℝ≥0) : ℝ)
  let Γ_par : Ω → Fin d → C(ℝ≥0, ℝ) := fun ω j ↦ Γ j.castSucc ω
  have hΓ_par_meas : Measurable Γ_par := Measurable.of_eval fun j ↦ hΓ_meas j.castSucc
  let hj0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) := fun y ↦ joinAmbient y 0
  have hj0_cont : Continuous hj0 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change Continuous fun a : EuclideanSpace ℝ (Fin d) ↦
        @Fin.snoc d (fun _ ↦ ℝ) (fun k : Fin d ↦ a.ofLp k) 0 (Fin.last d)
      simp only [Fin.snoc_last]; exact continuous_const
    · change Continuous fun a : EuclideanSpace ℝ (Fin d) ↦
        @Fin.snoc d (fun _ ↦ ℝ) (fun k : Fin d ↦ a.ofLp k) 0 j.castSucc
      simp only [Fin.snoc_castSucc]; exact PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j
  let Ψ : ℝ × (Fin d → C(ℝ≥0, ℝ)) → ℝ := fun p ↦
    g (hj0 (xPar + p.1 • parallelPart u - WithLp.toLp 2 (fun j : Fin d ↦ p.2 j p.1.toNNReal)))
  have hΨ_meas : Measurable Ψ := by
    have hev : Measurable (fun q : C(ℝ≥0, ℝ) × ℝ≥0 ↦ q.1 q.2) :=
      (continuous_eval : Continuous fun q : C(ℝ≥0, ℝ) × ℝ≥0 ↦ q.1 q.2).measurable
    refine (hg_cont.comp hj0_cont).measurable.comp ?_
    refine (measurable_const.add (measurable_fst.smul measurable_const)).sub ?_
    refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun j ↦ ?_)
    have hpair : Measurable (fun p : ℝ × (Fin d → C(ℝ≥0, ℝ)) ↦ (p.2 j, p.1.toNNReal)) :=
      ((measurable_pi_apply j).comp measurable_snd).prodMk
        (measurable_real_toNNReal.comp measurable_fst)
    exact hev.comp hpair
  have hae_Ψ : (fun ω ↦ g (driftedIsotropicBrownian (joinAmbient xPar lam) v σ₀ B
      ((firstExitTime (driftedIsotropicBrownian (joinAmbient xPar lam) v σ₀ B)
        (channelHalfSpace d) ω).untopD 0) ω)) =ᵐ[P] fun ω ↦ Ψ (T_real ω, Γ_par ω) := by
    filter_upwards [hred, hae_fin] with ω hω hfin
    have hspec := (levelPassageTime_spec_of_lt_top
      (continuous_driftedBrownian _ 1 (hW'_cont (Fin.last d) ω))
      (by simp [driftedBrownian_apply, hW'_zero (Fin.last d) ω, hlam.le]) hfin).1
    rw [driftedBrownian_apply] at hspec
    dsimp only [Ψ, hj0, T_real, Γ_par, Γ]
    rw [hω.2.2, Real.toNNReal_coe]
    let Y' := driftedIsotropicBrownian (joinAmbient xPar lam) u (-1) W'
    change g (Y' ((τ' ω).untopD 0) ω) = _
    congr 1; rw [← joinAmbient_parallelPart_verticalPart (Y' ((τ' ω).untopD 0) ω)]; congr 1
    · ext j
      have hj : joinAmbient xPar lam j.castSucc = xPar j := by
        rw [← parallelPart_apply, parallelPart_joinAmbient]
      simp [Y', driftedIsotropicBrownian_apply, hj, sub_eq_add_neg]
    · have hlast : joinAmbient xPar lam (Fin.last d) = lam := verticalPart_joinAmbient xPar lam
      have hv0 : verticalPart (Y' ((τ' ω).untopD 0) ω) =
          lam + (((τ' ω).untopD 0 : ℝ≥0) : ℝ) * verticalPart u -
            W' (Fin.last d) ((τ' ω).untopD 0) ω := by
        simp [Y', verticalPart_apply, driftedIsotropicBrownian_apply, hlast]; ring
      linarith
  rw [integral_congr_ae hae_Ψ]
  have hind_T_par : IndepFun T_real Γ_par P := by
    let S₁ : Finset (Fin (d + 1)) := {Fin.last d}
    let S₂ : Finset (Fin (d + 1)) := Finset.univ.image Fin.castSucc
    have hblock := (iIndepFun_continuousPaths hW'_ind.toIsIndepPreBrownian hW'_cont)
      |>.indepFun_finset S₁ S₂ (by simp [S₁, S₂]) hΓ_meas
    let φ₁ : (S₁ → C(ℝ≥0, ℝ)) → ℝ := fun γ ↦ (((levelPassageTime (driftedBrownian (-verticalPart u)
      1 (fun t (η : C(ℝ≥0, ℝ)) ↦ η t)) lam
      (γ ⟨Fin.last d, Finset.mem_singleton_self _⟩)).untopD 0 : ℝ≥0) : ℝ)
    let φ₂ : (S₂ → C(ℝ≥0, ℝ)) → (Fin d → C(ℝ≥0, ℝ)) := fun γ j ↦
      γ ⟨j.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    have hmL : Measurable (levelPassageTime
        (driftedBrownian (-verticalPart u) 1 (fun t (η : C(ℝ≥0, ℝ)) ↦ η t)) lam) :=
      measurable_levelPassageTime
        (fun t ↦ measurable_driftedBrownian _ 1 (fun s ↦ ContinuousMap.measurable_eval s) t)
        (fun η ↦ continuous_driftedBrownian _ 1 η.continuous) lam
    have hφ₁_meas : Measurable φ₁ :=
      NNReal.continuous_coe.measurable.comp ((hmL.untopD 0).comp (measurable_pi_apply _))
    have hφ₂_meas : Measurable φ₂ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    exact (hblock.comp hφ₁_meas hφ₂_meas).congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun _ ↦ rfl)
  have hT_meas : Measurable T_real := NNReal.continuous_coe.measurable.comp (hτ'_meas.untopD 0)
  have hmap_prod : P.map (fun ω ↦ (T_real ω, Γ_par ω)) = (P.map T_real).prod (P.map Γ_par) :=
    (indepFun_iff_map_prod_eq_prod_map_map hT_meas.aemeasurable hΓ_par_meas.aemeasurable).mp
      hind_T_par
  have hmap_T : P.map T_real = inverseGaussianMeasure (lam / |verticalPart u|) (lam ^ 2) := by
    rw [abs_of_neg hu_vert]
    exact ((hW'_filt.coord_isFilteredPreBrownianReal (Fin.last d))
      |>.hasLaw_levelPassageTime_driftedBrownian_inverseGaussianMeasure (hW'_cont (Fin.last d))
        (hW'_zero (Fin.last d)) (neg_pos.mpr hu_vert) hlam).map_eq
  have : IsProbabilityMeasure (P.map T_real) :=
    (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map Γ_par) :=
    (Measure.isProbabilityMeasure_map_iff hΓ_par_meas.aemeasurable).mpr inferInstance
  have hΨ_int : Integrable Ψ ((P.map T_real).prod (P.map Γ_par)) :=
    Integrable.of_bound hΨ_meas.aestronglyMeasurable C (ae_of_all _ fun _ ↦ hC _)
  rw [← integral_map (hT_meas.prodMk hΓ_par_meas).aemeasurable hΨ_meas.aestronglyMeasurable,
    hmap_prod, integral_prod Ψ hΨ_int, hmap_T,
    TauCeti.Probability.integral_inverseGaussianMeasure_eq]
  have hW_par : IsIndepPreBrownian (fun j : Fin d ↦ W' j.castSucc) P :=
    ⟨hW'_ind.toIsIndepPreBrownian.isProbabilityMeasure,
     fun j ↦ hW'_ind.toIsIndepPreBrownian.coord j.castSucc,
     iIndepFun.precomp (Fin.castSucc_injective d) hW'_ind.toIsIndepPreBrownian.iIndepFun⟩
  have hslice_eq (τ : ℝ) :
      inverseGaussianPDFReal (lam / |verticalPart u|) (lam ^ 2) τ •
          (∫ η, Ψ (τ, η) ∂P.map Γ_par) =
        ∫ y : EuclideanSpace ℝ (Fin d), g (joinAmbient y 0) *
          (hittingTimeKernel (verticalPart u) lam τ *
            isotropicGaussianPDF τ ((y - xPar) - τ • parallelPart u)) := by
    by_cases hτ : 0 < τ
    · have hht : hittingTimeKernel (verticalPart u) lam τ =
          inverseGaussianPDFReal (lam / |verticalPart u|) (lam ^ 2) τ := by
        rw [hittingTimeKernel_eq_exp_mul_inverseGaussianPDFReal hu_vert.ne hlam τ,
          abs_of_neg hu_vert]
        simp
      have hτ_nn : (τ.toNNReal : ℝ) = τ := Real.coe_toNNReal τ hτ.le
      have hτ_pos : 0 < (τ.toNNReal : ℝ) := by rwa [hτ_nn]
      have hmap_η : (∫ η, Ψ (τ, η) ∂P.map Γ_par) =
          ∫ ω, (g ∘ hj0) (xPar + (τ.toNNReal : ℝ) • parallelPart u -
            WithLp.toLp 2 (fun j : Fin d ↦ W' j.castSucc τ.toNNReal ω)) ∂P := by
        have hΨ_τ_meas : Measurable (fun η : Fin d → C(ℝ≥0, ℝ) ↦ Ψ (τ, η)) :=
          hΨ_meas.comp (measurable_const.prodMk measurable_id)
        rw [integral_map hΓ_par_meas.aemeasurable hΨ_τ_meas.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only [Ψ, hj0, Function.comp_apply, Γ_par, Γ]; rw [hτ_nn]; rfl
      rw [smul_eq_mul, ← hht, hmap_η,
        integral_parallel_gaussian_slice hW_par xPar (parallelPart u) hτ_pos
          (hg_cont.comp hj0_cont),
        hτ_nn, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [hj0, Function.comp_apply]; ring
    · have hle : τ ≤ 0 := not_lt.mp hτ
      rw [TauCeti.Probability.inverseGaussianPDFReal_of_nonpos hle, zero_smul,
        hittingTimeKernel_of_nonpos hle]
      simp
  simp_rw [hslice_eq]
  rw [integral_integral_swap (integrable_bounded_hittingTime_prod xPar hlam hu_vert.ne
    (hg_cont.comp hj0_cont) fun y ↦ hC (joinAmbient y 0))]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [integral_const_mul, ← fapDensity_eq_hittingTime_mixture d hu_ne hlam (y - xPar)]

/-- Fundamental lemma of the calculus of variations on `EuclideanSpace ℝ (Fin d)` for continuous
boundary kernels: if two continuous functions `f₁, f₂` have equal integrals against all smooth
compactly supported test functions `g` (`ContDiff ℝ (⊤ : ℕ∞) g`, `HasCompactSupport g`) with
respect to an open-positive Radon measure `μ`, then `f₁ = f₂`. -/
theorem eq_of_forall_integral_contDiff_hasCompactSupport_eq {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      ∫ y, f₁ y * g y ∂μ = ∫ y, f₂ y * g y ∂μ) :
    f₁ = f₂ := by
  have hle : ∀ {a b : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous a → Continuous b →
      (∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
        ∫ y, a y * g y ∂μ = ∫ y, b y * g y ∂μ) → ∀ y₀, a y₀ ≤ b y₀ := by
    intro a b ha hb hab y₀; by_contra hlt; push Not at hlt
    have hpos : 0 < a y₀ - b y₀ := sub_pos.mpr hlt
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const (ha.sub hb)) y₀ hpos
    let χ : ContDiffBump y₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    have ha_int : Integrable (fun y ↦ a y * χ y) μ :=
      (ha.mul χ.continuous).integrable_of_hasCompactSupport χ.hasCompactSupport.mul_left
    have hb_int : Integrable (fun y ↦ b y * χ y) μ :=
      (hb.mul χ.continuous).integrable_of_hasCompactSupport χ.hasCompactSupport.mul_left
    have hint_zero : ∫ y, (a y - b y) * χ y ∂μ = 0 := by
      rw [show (fun y ↦ (a y - b y) * χ y) = fun y ↦ a y * χ y - b y * χ y by ext y; ring,
        integral_sub ha_int hb_int, hab χ χ.contDiff χ.hasCompactSupport, sub_self]
    have hnn : 0 ≤ fun y ↦ (a y - b y) * χ y := fun y ↦ by
      change 0 ≤ (a y - b y) * χ y
      by_cases hy : y ∈ Metric.ball y₀ r
      · exact mul_nonneg (hball hy).le χ.nonneg
      · rw [χ.zero_of_le_dist (not_lt.mp (by simpa [Metric.mem_ball] using hy)), mul_zero]
    have hne0 : (a y₀ - b y₀) * χ y₀ ≠ 0 :=
      (mul_pos hpos (χ.pos_of_mem_ball (Metric.mem_ball_self hr))).ne'
    exact (((ha.sub hb).mul χ.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      χ.hasCompactSupport.mul_left hnn hne0).ne' hint_zero
  ext y; exact le_antisymm (hle hf₁ hf₂ h y) (hle hf₂ hf₁ (fun g hg hcs ↦ (h g hg hcs).symm) y)

end DynkinGreenFramework

end Papers.arxiv_2306_08353
end
