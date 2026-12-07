module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhong Ye, Xiang Huang, Hongsheng Liu,
   Bin Dong, "Meta-Auto-Decoder: A Meta-Learning Based Reduced Order Model for Solving
   Parametric Partial Differential Equations", arXiv:2302.08263,
   https://arxiv.org/abs/2302.08263v2, DOI: https://doi.org/10.1007/s42967-023-00293-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08263.PhysicsInformedLoss
public import Papers.arxiv_2302_08263.SinusoidalDecoder

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Visualization ODE Physics-Informed Loss and Evolutionary PDE Benchmarks

This module formalizes the physics-informed loss analysis of the visualization ordinary differential
equation and the two evolutionary PDE benchmarks—the 1D viscous Burgers equation and the 2D
transverse-electric (TE) time-domain Maxwell system—from Sections 3.2.1, 4.1, and 4.2 of Zhanhong
Ye, Xiang Huang, Hongsheng Liu, and Bin Dong, *Meta-Auto-Decoder: A Meta-Learning Based Reduced
Order Model for Solving Parametric Partial Differential Equations* (`arXiv:2302.08263v2`).

## Main declarations

* `Papers.arxiv_2302_08263.visOdeResidual`,
  `Papers.arxiv_2302_08263.visOdeBoundaryResidual`,
  `Papers.arxiv_2302_08263.piLoss_visOdeFun`, `Papers.arxiv_2302_08263.mcPiLoss_visOdeFun`,
  `Papers.arxiv_2302_08263.isExactDecoderScenario_visOdeSol`,
  `Papers.arxiv_2302_08263.exists_closedBall_zero_loss_visOdeSol`,
  `Papers.arxiv_2302_08263.exists_closedBall_zero_piLoss_visOdeSol`: visualization ODE residuals,
  zero losses, exact unit-ball decoder scenario in `C([-π, π], ℝ)`, and closed-ball zero-loss
  attainment.
* `Papers.arxiv_2302_08263.burgersResidual`, `Papers.arxiv_2302_08263.burgersBoundaryResidual`,
  `Papers.arxiv_2302_08263.coleHopfTransform`,
  `Papers.arxiv_2302_08263.burgersResidual_coleHopfTransform_eq_zero`,
  `Papers.arxiv_2302_08263.burgersHeatPotential`, `Papers.arxiv_2302_08263.burgersColeHopfFun`,
  `Papers.arxiv_2302_08263.burgersInitCond`, `Papers.arxiv_2302_08263.burgersColeHopfSol`,
  `Papers.arxiv_2302_08263.burgersLip`,
  `Papers.arxiv_2302_08263.isExactDecoderScenario_burgersColeHopfSol`,
  `Papers.arxiv_2302_08263.decoderWidth_range_burgersColeHopfSol`,
  `Papers.arxiv_2302_08263.burgersHeteroSol`,
  `Papers.arxiv_2302_08263.isCompact_range_burgersHeteroSol`: 1D viscous Burgers residuals,
  Cole–Hopf PDE theorem, positive 1-periodic family, zero $L^2$/$L^q$/Monte Carlo losses, zero
  $(1, 8\pi\nu)$-decoder width ($\nu = 0.01$), and compactness on $[10^{-3}, 10^{-1}] \times
  [-1, 1]$.
* `Papers.arxiv_2302_08263.maxwellTEResidual`, `Papers.arxiv_2302_08263.maxwellGaussPulse`,
  `Papers.arxiv_2302_08263.maxwellStandingFreq`, `Papers.arxiv_2302_08263.maxwellStandingWave`,
  `Papers.arxiv_2302_08263.maxwellPECBoundaryResidual`,
  `Papers.arxiv_2302_08263.maxwellTEResidual_maxwellStandingWave`,
  `Papers.arxiv_2302_08263.piLoss_maxwellStandingWave`,
  `Papers.arxiv_2302_08263.mcPiLoss_maxwellStandingWave`,
  `Papers.arxiv_2302_08263.maxwellDomain`, `Papers.arxiv_2302_08263.maxwellParamBox`,
  `Papers.arxiv_2302_08263.maxwellStandingWaveSol`,
  `Papers.arxiv_2302_08263.isCompact_image_maxwellStandingWaveSol`: 2D TE Maxwell PDE residual,
  smooth Gaussian pulse, exact cavity standing-wave family, zero physics-informed losses,
  compactness over `[1, 5]²`, and out-of-distribution evaluation at `(7, 7)`.

## Source correspondence

* `sn-article.tex` (`arXiv:2302.08263v2`):
  - `\label{sec:MAD_L}` (`lines 683–715`): `visOdeResidual`, `visOdeBoundaryResidual`,
    `piLoss_visOdeFun`, `mcPiLoss_visOdeFun`, `isExactDecoderScenario_visOdeSol`,
    `exists_closedBall_zero_loss_visOdeSol`, `exists_closedBall_zero_piLoss_visOdeSol`.
  - `\label{sec:burgers}` (`lines 802–963`, line 920): `burgersResidual`,
    `burgersBoundaryResidual`, `coleHopfTransform`, `burgersResidual_coleHopfTransform_eq_zero`,
    `burgersHeatPotential`, `burgersColeHopfFun`, `burgersInitCond`, `burgersColeHopfSol`,
    `lipschitzWith_burgersColeHopfSol`, `isCompact_range_burgersColeHopfSol`,
    `isExactDecoderScenario_burgersColeHopfSol`, `decoderWidth_range_burgersColeHopfSol`,
    `decoderWidth_range_burgersColeHopfSol_one_hundredth`, `burgersHeteroSol`,
    `continuous_burgersHeteroSol`, `isCompact_range_burgersHeteroSol`.
  - `\label{sec:maxwell}` (`lines 965–1062`):
    `maxwellTEResidual`, `maxwellGaussPulse`, `contDiff_maxwellGaussPulse`, `maxwellStandingFreq`,
    `maxwellStandingWave`, `maxwellPECBoundaryResidual`, `maxwellTEResidual_maxwellStandingWave`,
    `piLoss_maxwellStandingWave`, `mcPiLoss_maxwellStandingWave`, `maxwellStandingWaveSol`,
    `continuousOn_maxwellStandingWaveSol`, `isCompact_image_maxwellStandingWaveSol`,
    `maxwellOODParam_notMem_maxwellParamBox`, `maxwellStandingWaveSol_ood_nonconstant`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_08263

open MeasureTheory Set
open scoped NNReal

private lemma hasDerivAt_sin_const_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (c * t)) (c * Real.cos (c * x)) x :=
  ((Real.hasDerivAt_sin (c * x)).comp x
    (((hasDerivAt_id x).const_mul c).congr_deriv (mul_one c))).congr_deriv (by ring)
private lemma hasDerivAt_cos_const_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (c * t)) (-c * Real.sin (c * x)) x :=
  ((Real.hasDerivAt_cos (c * x)).comp x
    (((hasDerivAt_id x).const_mul c).congr_deriv (mul_one c))).congr_deriv (by ring)
private lemma hasDerivAt_exp_const_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * x)) x :=
  ((Real.hasDerivAt_exp (c * x)).comp x
    (((hasDerivAt_id x).const_mul c).congr_deriv (mul_one c))).congr_deriv (by ring)

/-! ### 1. Visualization ODE Physics-Informed Loss and Exact Decoder Scenario -/
section VisOdePhysicsInformed
/-- Interior residual `u'(x) - 2 (x - η) cos ((x - η) ^ 2)` of the visualization ODE. -/
noncomputable def visOdeResidual (η : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv u x - 2 * (x - η) * Real.cos ((x - η) ^ 2)
theorem visOdeResidual_def (η : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    visOdeResidual η u x = deriv u x - 2 * (x - η) * Real.cos ((x - η) ^ 2) := by rfl
/-- Two-endpoint Dirichlet boundary residual of the visualization ODE at `±π` (`true` for `+π`,
`false` for `-π`). -/
noncomputable def visOdeBoundaryResidual (η : ℝ) (u : ℝ → ℝ) (b : Bool) : ℝ :=
  if b then u Real.pi - Real.sin ((Real.pi - η) ^ 2)
  else u (-Real.pi) - Real.sin ((-Real.pi - η) ^ 2)
theorem visOdeBoundaryResidual_def (η : ℝ) (u : ℝ → ℝ) (b : Bool) :
    visOdeBoundaryResidual η u b = if b then u Real.pi - Real.sin ((Real.pi - η) ^ 2)
      else u (-Real.pi) - Real.sin ((-Real.pi - η) ^ 2) := by rfl
@[simp, grind =] theorem visOdeBoundaryResidual_true (η : ℝ) (u : ℝ → ℝ) :
    visOdeBoundaryResidual η u true = u Real.pi - Real.sin ((Real.pi - η) ^ 2) := by rfl
@[simp, grind =] theorem visOdeBoundaryResidual_false (η : ℝ) (u : ℝ → ℝ) :
    visOdeBoundaryResidual η u false = u (-Real.pi) - Real.sin ((-Real.pi - η) ^ 2) := by rfl
/-- Exact vanishing of the interior ODE residual on `visOdeFun η` at every `x : ℝ`. -/
@[simp, grind =] theorem visOdeResidual_visOdeFun (η x : ℝ) :
    visOdeResidual η (visOdeFun η) x = 0 := by
  rw [visOdeResidual_def, (hasDerivAt_visOdeFun η x).deriv, sub_self]
/-- Exact vanishing of the two-endpoint boundary residual on `visOdeFun η`. -/
@[simp, grind =] theorem visOdeBoundaryResidual_visOdeFun (η : ℝ) (b : Bool) :
    visOdeBoundaryResidual η (visOdeFun η) b = 0 := by
  cases b <;> simp [visOdeFun_pi, visOdeFun_neg_pi]
/-- Continuous $L^2$ physics-informed loss vanishes identically on `visOdeFun η`. -/
theorem piLoss_visOdeFun (η : ℝ) (μ_int : Measure ℝ) (μ_bc : Measure Bool) (w_bc : ℝ) :
    piLoss (visOdeResidual η) (visOdeBoundaryResidual η) μ_int μ_bc w_bc (visOdeFun η) = 0 :=
  piLoss_eq_zero_of_forall_zero μ_int μ_bc w_bc
    (visOdeResidual_visOdeFun η) (visOdeBoundaryResidual_visOdeFun η)
/-- Empirical Monte Carlo physics-informed loss vanishes identically on `visOdeFun η`. -/
theorem mcPiLoss_visOdeFun (η : ℝ) (w_bc : ℝ) {M_r M_bc : ℕ}
    (x_r : Fin M_r → ℝ) (x_bc : Fin M_bc → Bool) :
    mcPiLoss (visOdeResidual η) (visOdeBoundaryResidual η) w_bc x_r x_bc (visOdeFun η) = 0 :=
  mcPiLoss_eq_zero_of_forall_zero w_bc x_r x_bc
    (visOdeResidual_visOdeFun η) (visOdeBoundaryResidual_visOdeFun η)
/-- The visualization ODE solution operator `η ↦ visOdeSol η.1` on `visOdeParamSet = [0, 2]` into
`C([-π, π], ℝ)` satisfies `IsExactDecoderScenario` with dimension `1` and constant `visOdeLip`. -/
theorem isExactDecoderScenario_visOdeSol :
    IsExactDecoderScenario (fun η : visOdeParamSet ↦ visOdeSol η.1) 1 visOdeLip := by
  rw [isExactDecoderScenario_iff_range_subset]
  refine ⟨visOdeDecoder, lipschitzWith_visOdeDecoder, ?_⟩
  rw [image_visOdeDecoder_closedBall, visOdeManifold_def]; rintro _ ⟨η, rfl⟩; exact ⟨η.1, η.2, rfl⟩
/-- Instantiation of `IsExactDecoderScenario.exists_closedBall_zero_loss` for the visualization ODE
solution family under any nonnegative loss functional vanishing at `visOdeSol η.1`. -/
theorem exists_closedBall_zero_loss_visOdeSol {loss : C(visOdeDomain, ℝ) → ℝ}
    (hloss : ∀ u, 0 ≤ loss u) {η : visOdeParamSet} (hη : loss (visOdeSol η.1) = 0) :
    ∃ D : EuclideanSpace ℝ (Fin 1) → C(visOdeDomain, ℝ), LipschitzWith visOdeLip D ∧
      ∃ z_opt ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        IsMinOn (loss ∘ D) (Metric.closedBall 0 1) z_opt ∧ loss (D z_opt) = 0 :=
  isExactDecoderScenario_visOdeSol.exists_closedBall_zero_loss hloss hη
/-- Canonical clamping extension of `u : C(visOdeDomain, ℝ)` from `[-π, π]` to `ℝ`. -/
noncomputable def extendVisOdeDomain (u : C(visOdeDomain, ℝ)) (x : ℝ) : ℝ :=
  u ⟨max (-Real.pi) (min Real.pi x), mem_visOdeDomain.mpr
    ⟨le_max_left _ _, max_le (by linarith [Real.pi_pos]) (min_le_left _ _)⟩⟩
theorem extendVisOdeDomain_def (u : C(visOdeDomain, ℝ)) (x : ℝ) :
    extendVisOdeDomain u x = u ⟨max (-Real.pi) (min Real.pi x), mem_visOdeDomain.mpr
      ⟨le_max_left _ _, max_le (by linarith [Real.pi_pos]) (min_le_left _ _)⟩⟩ := by rfl
@[simp, grind =] theorem extendVisOdeDomain_apply_of_mem (u : C(visOdeDomain, ℝ)) {x : ℝ}
    (hx : x ∈ visOdeDomain) : extendVisOdeDomain u x = u ⟨x, hx⟩ := by
  have hx' := mem_visOdeDomain.mp hx
  have hclamp : max (-Real.pi) (min Real.pi x) = x := by rw [min_eq_right hx'.2, max_eq_right hx'.1]
  rw [extendVisOdeDomain_def]; exact congr_arg u (Subtype.ext hclamp)
/-- Concrete physics-informed instantiation of `IsExactDecoderScenario.exists_closedBall_zero_loss`
for the visualization ODE on `C(visOdeDomain, ℝ)` over the open interior `(-π, π)` and `Bool`. -/
theorem exists_closedBall_zero_piLoss_visOdeSol
    (μ_int : Measure (Set.Ioo (-Real.pi) Real.pi)) (μ_bc : Measure Bool)
    {w_bc : ℝ} (hw : 0 ≤ w_bc) (η : visOdeParamSet) :
    let L_op : C(visOdeDomain, ℝ) → Set.Ioo (-Real.pi) Real.pi → ℝ :=
      fun u x ↦ visOdeResidual η.1 (extendVisOdeDomain u) x.1
    let B_op : C(visOdeDomain, ℝ) → Bool → ℝ :=
      fun u b ↦ visOdeBoundaryResidual η.1 (extendVisOdeDomain u) b
    ∃ D : EuclideanSpace ℝ (Fin 1) → C(visOdeDomain, ℝ), LipschitzWith visOdeLip D ∧
      ∃ z_opt ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        IsMinOn (piLoss L_op B_op μ_int μ_bc w_bc ∘ D) (Metric.closedBall 0 1) z_opt ∧
          piLoss L_op B_op μ_int μ_bc w_bc (D z_opt) = 0 := by
  intro L_op B_op
  refine exists_closedBall_zero_loss_visOdeSol (η := η)
    (fun u ↦ piLoss_nonneg L_op B_op μ_int μ_bc hw u) ?_
  refine piLoss_eq_zero_of_forall_zero μ_int μ_bc w_bc (fun x ↦ ?_) (fun b ↦ ?_)
  · have hev : extendVisOdeDomain (visOdeSol η.1) =ᶠ[nhds x.1] visOdeFun η.1 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo (-Real.pi) Real.pi, isOpen_Ioo.mem_nhds x.2,
        fun y hy ↦ extendVisOdeDomain_apply_of_mem _ (mem_visOdeDomain.mpr ⟨hy.1.le, hy.2.le⟩)⟩
    dsimp only [L_op]
    rw [visOdeResidual_def, ((hasDerivAt_visOdeFun η.1 x.1).congr_of_eventuallyEq hev).deriv,
      sub_self]
  · have hpi : Real.pi ∈ visOdeDomain := mem_visOdeDomain.mpr ⟨by linarith [Real.pi_pos], le_rfl⟩
    have hnpi : -Real.pi ∈ visOdeDomain := mem_visOdeDomain.mpr ⟨le_rfl, by linarith [Real.pi_pos]⟩
    dsimp only [B_op]
    cases b <;> simp [extendVisOdeDomain_apply_of_mem _ hpi,
      extendVisOdeDomain_apply_of_mem _ hnpi, visOdeFun_pi, visOdeFun_neg_pi]

end VisOdePhysicsInformed

/-! ### 2. 1D Viscous Burgers' Equation and the Cole–Hopf Solution Manifold -/
section BurgersColeHopf
/-- Interior differential residual `u_t + u u_x - ν u_{xx}` of the 1D viscous Burgers equation for
`u : ℝ × ℝ → ℝ` at `p = (x, t)`. -/
noncomputable def burgersResidual (ν : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ u (p.1, t)) p.2 + u p * deriv (fun x ↦ u (x, p.2)) p.1 -
    ν * deriv (fun x ↦ deriv (fun y ↦ u (y, p.2)) x) p.1
theorem burgersResidual_def (ν : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersResidual ν u p = deriv (fun t ↦ u (p.1, t)) p.2 + u p * deriv (fun x ↦ u (x, p.2)) p.1 -
      ν * deriv (fun x ↦ deriv (fun y ↦ u (y, p.2)) x) p.1 := by rfl
/-- Combined initial and 1-periodic spatial boundary residual in `EuclideanSpace ℝ (Fin 3)` with
coordinates `u(x, 0) - u₀(x)`, `u(1, t) - u(0, t)`, and `u_x(1, t) - u_x(0, t)` at `p = (x, t)`. -/
noncomputable def burgersBoundaryResidual (u₀ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u (p.1, 0) - u₀ p.1, u (1, p.2) - u (0, p.2),
    deriv (fun x ↦ u (x, p.2)) 1 - deriv (fun x ↦ u (x, p.2)) 0]
theorem burgersBoundaryResidual_def (u₀ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersBoundaryResidual u₀ u p = WithLp.toLp 2 ![u (p.1, 0) - u₀ p.1, u (1, p.2) - u (0, p.2),
      deriv (fun x ↦ u (x, p.2)) 1 - deriv (fun x ↦ u (x, p.2)) 0] := by rfl
@[simp, grind =] theorem burgersBoundaryResidual_zero (u₀ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersBoundaryResidual u₀ u p 0 = u (p.1, 0) - u₀ p.1 := by rfl
@[simp, grind =] theorem burgersBoundaryResidual_one (u₀ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersBoundaryResidual u₀ u p 1 = u (1, p.2) - u (0, p.2) := by rfl
@[simp, grind =] theorem burgersBoundaryResidual_two (u₀ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    burgersBoundaryResidual u₀ u p 2 =
      deriv (fun x ↦ u (x, p.2)) 1 - deriv (fun x ↦ u (x, p.2)) 0 := by rfl
/-- One-dimensional Cole–Hopf transformation `u(x, t) = -2 ν φ_x(x, t) / φ(x, t)`. -/
noncomputable def coleHopfTransform (ν : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -2 * ν * deriv (fun x ↦ φ (x, p.2)) p.1 / φ p
theorem coleHopfTransform_def (ν : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    coleHopfTransform ν φ p = -2 * ν * deriv (fun x ↦ φ (x, p.2)) p.1 / φ p := by rfl

/-- Local neighborhood **Cole–Hopf PDE solution theorem**: if `φ` is nonvanishing at `p`, admits
spatial derivatives `φx`, `φxx` on `s ∈ nhds p` and derivatives `φxxx`, `φt`, `φxt` at `p`
satisfying `φt p = ν * φxx p` and `φxt p = ν * φxxx p`, then `coleHopfTransform ν φ` has zero
Burgers residual at `p`. -/
theorem burgersResidual_coleHopfTransform_eq_zero_nhds {ν : ℝ} {φ φx φxx φxxx φt φxt : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {s : Set (ℝ × ℝ)} (hs : s ∈ nhds p) (hφ : φ p ≠ 0)
    (hφx : ∀ q ∈ s, HasDerivAt (fun x ↦ φ (x, q.2)) (φx q) q.1)
    (hφxx : ∀ q ∈ s, HasDerivAt (fun x ↦ φx (x, q.2)) (φxx q) q.1)
    (hφxxx : HasDerivAt (fun x ↦ φxx (x, p.2)) (φxxx p) p.1)
    (hφt : HasDerivAt (fun t ↦ φ (p.1, t)) (φt p) p.2)
    (hφxt : HasDerivAt (fun t ↦ φx (p.1, t)) (φxt p) p.2)
    (hheat : φt p = ν * φxx p) (hheat_x : φxt p = ν * φxxx p) :
    burgersResidual ν (coleHopfTransform ν φ) p = 0 := by
  have hp_mem : p ∈ s := mem_of_mem_nhds hs
  have hup : coleHopfTransform ν φ p = -2 * ν * φx p / φ p := by
    rw [coleHopfTransform_def, (hφx p hp_mem).deriv]
  have ht_s : ∀ᶠ t in nhds p.2, (p.1, t) ∈ s :=
    (Continuous.tendsto (by fun_prop : Continuous fun t : ℝ ↦ (p.1, t)) p.2) hs
  have ht_ev : (fun t ↦ coleHopfTransform ν φ (p.1, t)) =ᶠ[nhds p.2]
      fun t ↦ -2 * ν * φx (p.1, t) / φ (p.1, t) :=
    ht_s.mono fun t ht ↦ by dsimp only; rw [coleHopfTransform_def, (hφx (p.1, t) ht).deriv]
  have hut := (((hφxt.const_mul (-2 * ν)).div hφt hφ)).congr_of_eventuallyEq ht_ev
  let Sx : Set ℝ := {x : ℝ | (x, p.2) ∈ s}
  let W : Set ℝ := interior Sx
  have hW_nhds : W ∈ nhds p.1 := interior_mem_nhds.mpr
    ((Continuous.tendsto (by fun_prop : Continuous fun x : ℝ ↦ (x, p.2)) p.1) hs)
  have hφ_x_ne : ∀ᶠ x in nhds p.1, φ (x, p.2) ≠ 0 := (hφx p hp_mem).continuousAt.eventually_ne hφ
  have hux_at : ∀ x ∈ W, φ (x, p.2) ≠ 0 → HasDerivAt (fun y ↦ coleHopfTransform ν φ (y, p.2))
      (-2 * ν * (φxx (x, p.2) / φ (x, p.2) - (φx (x, p.2) / φ (x, p.2)) ^ 2)) x := by
    intro x hxW hx_ne
    have hx_s : x ∈ Sx := interior_subset hxW
    have hy_ev : (fun y ↦ coleHopfTransform ν φ (y, p.2)) =ᶠ[nhds x]
        fun y ↦ -2 * ν * φx (y, p.2) / φ (y, p.2) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨W, isOpen_interior.mem_nhds hxW, fun y hy ↦ by
        have hy_s : y ∈ Sx := interior_subset hy
        dsimp only; rw [coleHopfTransform_def, (hφx (y, p.2) hy_s).deriv]⟩
    exact ((((hφxx (x, p.2) hx_s).const_mul (-2 * ν)).div (hφx (x, p.2) hx_s)
      hx_ne).congr_of_eventuallyEq hy_ev).congr_deriv (by field_simp [hx_ne]; ring)
  have hux_p := (hux_at p.1 (mem_of_mem_nhds hW_nhds) hφ).deriv
  have hux_ev : (fun x ↦ deriv (fun y ↦ coleHopfTransform ν φ (y, p.2)) x) =ᶠ[nhds p.1]
      fun x ↦ -2 * ν * (φxx (x, p.2) / φ (x, p.2) - (φx (x, p.2) / φ (x, p.2)) ^ 2) :=
    ((Filter.eventually_mem_set.mpr hW_nhds).and hφ_x_ne).mono fun x ⟨hxW, hx_ne⟩ ↦
      (hux_at x hxW hx_ne).deriv
  have hq1 : HasDerivAt (fun x ↦ φxx (x, p.2) / φ (x, p.2))
      ((φxxx p * φ p - φxx p * φx p) / φ p ^ 2) p.1 := hφxxx.div (hφx p hp_mem) hφ
  have hr : HasDerivAt (fun x ↦ φx (x, p.2) / φ (x, p.2))
      ((φxx p * φ p - φx p ^ 2) / φ p ^ 2) p.1 :=
    ((hφxx p hp_mem).div (hφx p hp_mem) hφ).congr_deriv (by ring)
  have huxx := ((hq1.sub (hr.pow 2)).const_mul (-2 * ν)).congr_of_eventuallyEq hux_ev
  rw [burgersResidual_def, hut.deriv, hup, hux_p, huxx.deriv, hheat, hheat_x]
  simp only [Prod.mk.eta, Nat.reduceSub, pow_one]; field_simp [hφ]; ring

/-- Global **Cole–Hopf PDE solution theorem**: if `φ : ℝ × ℝ → ℝ` has `φ p ≠ 0` and derivatives
`φx`, `φxx`, `φxxx`, `φt`, `φxt` satisfying `φt p = ν * φxx p` and `φxt p = ν * φxxx p`, then
`coleHopfTransform ν φ` satisfies the 1D viscous Burgers PDE at `p`. -/
theorem burgersResidual_coleHopfTransform_eq_zero {ν : ℝ} {φ φx φxx φxxx φt φxt : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hφ : φ p ≠ 0)
    (hφx : ∀ q : ℝ × ℝ, HasDerivAt (fun x ↦ φ (x, q.2)) (φx q) q.1)
    (hφxx : ∀ q : ℝ × ℝ, HasDerivAt (fun x ↦ φx (x, q.2)) (φxx q) q.1)
    (hφxxx : HasDerivAt (fun x ↦ φxx (x, p.2)) (φxxx p) p.1)
    (hφt : HasDerivAt (fun t ↦ φ (p.1, t)) (φt p) p.2)
    (hφxt : HasDerivAt (fun t ↦ φx (p.1, t)) (φxt p) p.2)
    (hheat : φt p = ν * φxx p) (hheat_x : φxt p = ν * φxxx p) :
    burgersResidual ν (coleHopfTransform ν φ) p = 0 :=
  burgersResidual_coleHopfTransform_eq_zero_nhds Filter.univ_mem hφ
    (fun q _ ↦ hφx q) (fun q _ ↦ hφxx q) hφxxx hφt hφxt hheat hheat_x

/-- Spatially 1-periodic heat potential `φ(x, t) = 2 + η exp(-4 π² ν t) cos(2 π x)`. -/
noncomputable def burgersHeatPotential (ν η : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 + η * Real.exp (-4 * Real.pi ^ 2 * ν * p.2) * Real.cos (2 * Real.pi * p.1)
theorem burgersHeatPotential_def (ν η : ℝ) (p : ℝ × ℝ) :
    burgersHeatPotential ν η p =
      2 + η * Real.exp (-4 * Real.pi ^ 2 * ν * p.2) * Real.cos (2 * Real.pi * p.1) := by rfl
/-- Exact 1D viscous Burgers solution family via the Cole–Hopf transform of
`burgersHeatPotential ν η`. -/
noncomputable def burgersColeHopfFun (ν η : ℝ) : ℝ × ℝ → ℝ :=
  coleHopfTransform ν (burgersHeatPotential ν η)
theorem burgersColeHopfFun_def (ν η : ℝ) :
    burgersColeHopfFun ν η = coleHopfTransform ν (burgersHeatPotential ν η) := by rfl
/-- Initial velocity profile `u₀(x) = burgersColeHopfFun ν η (x, 0)` at `t = 0`. -/
noncomputable def burgersInitCond (ν η : ℝ) (x : ℝ) : ℝ := burgersColeHopfFun ν η (x, 0)
theorem burgersInitCond_def (ν η : ℝ) (x : ℝ) :
    burgersInitCond ν η x = burgersColeHopfFun ν η (x, 0) := by rfl

private noncomputable def burgersPotX (ν η : ℝ) (q : ℝ × ℝ) : ℝ :=
  -2 * Real.pi * η * Real.exp (-4 * Real.pi ^ 2 * ν * q.2) * Real.sin (2 * Real.pi * q.1)
private noncomputable def burgersPotXX (ν η : ℝ) (q : ℝ × ℝ) : ℝ :=
  -4 * Real.pi ^ 2 * η * Real.exp (-4 * Real.pi ^ 2 * ν * q.2) * Real.cos (2 * Real.pi * q.1)
private noncomputable def burgersPotXXX (ν η : ℝ) (q : ℝ × ℝ) : ℝ :=
  8 * Real.pi ^ 3 * η * Real.exp (-4 * Real.pi ^ 2 * ν * q.2) * Real.sin (2 * Real.pi * q.1)
private noncomputable def burgersPotT (ν η : ℝ) (q : ℝ × ℝ) : ℝ :=
  -4 * Real.pi ^ 2 * ν * η * Real.exp (-4 * Real.pi ^ 2 * ν * q.2) * Real.cos (2 * Real.pi * q.1)
private noncomputable def burgersPotXT (ν η : ℝ) (q : ℝ × ℝ) : ℝ :=
  8 * Real.pi ^ 3 * ν * η * Real.exp (-4 * Real.pi ^ 2 * ν * q.2) * Real.sin (2 * Real.pi * q.1)
private lemma hasDerivAt_burgersHeatPotential_x (ν η : ℝ) (q : ℝ × ℝ) :
    HasDerivAt (fun x ↦ burgersHeatPotential ν η (x, q.2)) (burgersPotX ν η q) q.1 :=
  (((hasDerivAt_cos_const_mul (2 * Real.pi) q.1).const_mul
    (η * Real.exp (-4 * Real.pi ^ 2 * ν * q.2))).const_add 2).congr_deriv
    (by dsimp [burgersPotX]; ring)
private lemma hasDerivAt_burgersHeatPotential_xx (ν η : ℝ) (q : ℝ × ℝ) :
    HasDerivAt (fun x ↦ burgersPotX ν η (x, q.2)) (burgersPotXX ν η q) q.1 :=
  ((hasDerivAt_sin_const_mul (2 * Real.pi) q.1).const_mul
    (-2 * Real.pi * η * Real.exp (-4 * Real.pi ^ 2 * ν * q.2))).congr_deriv
    (by dsimp [burgersPotXX]; ring)
private lemma hasDerivAt_burgersHeatPotential_xxx (ν η : ℝ) (q : ℝ × ℝ) :
    HasDerivAt (fun x ↦ burgersPotXX ν η (x, q.2)) (burgersPotXXX ν η q) q.1 :=
  ((hasDerivAt_cos_const_mul (2 * Real.pi) q.1).const_mul
    (-4 * Real.pi ^ 2 * η * Real.exp (-4 * Real.pi ^ 2 * ν * q.2))).congr_deriv
    (by dsimp [burgersPotXXX]; ring)
private lemma hasDerivAt_burgersHeatPotential_t (ν η : ℝ) (q : ℝ × ℝ) :
    HasDerivAt (fun t ↦ burgersHeatPotential ν η (q.1, t)) (burgersPotT ν η q) q.2 :=
  ((((hasDerivAt_exp_const_mul (-4 * Real.pi ^ 2 * ν) q.2).const_mul η).mul_const
    (Real.cos (2 * Real.pi * q.1))).const_add 2).congr_deriv (by dsimp [burgersPotT]; ring)
private lemma hasDerivAt_burgersHeatPotential_xt (ν η : ℝ) (q : ℝ × ℝ) :
    HasDerivAt (fun t ↦ burgersPotX ν η (q.1, t)) (burgersPotXT ν η q) q.2 :=
  (((hasDerivAt_exp_const_mul (-4 * Real.pi ^ 2 * ν) q.2).const_mul
    (-2 * Real.pi * η)).mul_const (Real.sin (2 * Real.pi * q.1))).congr_deriv
    (by dsimp [burgersPotXT]; ring)

/-- Explicit trigonometric-exponential formula for `burgersColeHopfFun ν η p`. -/
theorem burgersColeHopfFun_eq (ν η : ℝ) (p : ℝ × ℝ) :
    burgersColeHopfFun ν η p =
      4 * Real.pi * ν * η * Real.exp (-4 * Real.pi ^ 2 * ν * p.2) * Real.sin (2 * Real.pi * p.1) /
        burgersHeatPotential ν η p := by
  rw [burgersColeHopfFun_def, coleHopfTransform_def,
    (hasDerivAt_burgersHeatPotential_x ν η p).deriv]; dsimp [burgersPotX]; ring
/-- Uniform lower bound `1 ≤ burgersHeatPotential ν η p` for `0 ≤ ν`, `0 ≤ p.2`, and `|η| ≤ 1`. -/
theorem one_le_burgersHeatPotential {ν η : ℝ} {p : ℝ × ℝ}
    (hν : 0 ≤ ν) (ht : 0 ≤ p.2) (hη : |η| ≤ 1) : 1 ≤ burgersHeatPotential ν η p := by
  have hexp_pos : 0 < Real.exp (-4 * Real.pi ^ 2 * ν * p.2) := Real.exp_pos _
  have hnn : 0 ≤ 4 * Real.pi ^ 2 * ν * p.2 := by positivity
  have hexp_le : Real.exp (-4 * Real.pi ^ 2 * ν * p.2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hprod_abs :
      |η * Real.exp (-4 * Real.pi ^ 2 * ν * p.2) * Real.cos (2 * Real.pi * p.1)| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_pos hexp_pos]
    calc
      |η| * Real.exp (-4 * Real.pi ^ 2 * ν * p.2) * |Real.cos (2 * Real.pi * p.1)|
          ≤ 1 * 1 * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ = 1 := by norm_num
  rw [burgersHeatPotential_def]; linarith [(abs_le.mp hprod_abs).1]
/-- Strict positivity guard `0 < burgersHeatPotential ν η p` for `0 ≤ ν`, `0 ≤ p.2`, `|η| ≤ 1`. -/
theorem burgersHeatPotential_pos {ν η : ℝ} {p : ℝ × ℝ}
    (hν : 0 ≤ ν) (ht : 0 ≤ p.2) (hη : |η| ≤ 1) : 0 < burgersHeatPotential ν η p :=
  lt_of_lt_of_le zero_lt_one (one_le_burgersHeatPotential hν ht hη)
/-- At every `p : ℝ × ℝ` where `burgersHeatPotential ν η p ≠ 0`, `burgersColeHopfFun ν η` satisfies
the 1D viscous Burgers PDE `burgersResidual ν (burgersColeHopfFun ν η) p = 0`. -/
theorem burgersResidual_burgersColeHopfFun_of_ne_zero {ν η : ℝ} {p : ℝ × ℝ}
    (hφ : burgersHeatPotential ν η p ≠ 0) : burgersResidual ν (burgersColeHopfFun ν η) p = 0 :=
  burgersResidual_coleHopfTransform_eq_zero hφ (hasDerivAt_burgersHeatPotential_x ν η)
    (hasDerivAt_burgersHeatPotential_xx ν η) (hasDerivAt_burgersHeatPotential_xxx ν η p)
    (hasDerivAt_burgersHeatPotential_t ν η p) (hasDerivAt_burgersHeatPotential_xt ν η p)
    (by dsimp [burgersPotT, burgersPotXX]; ring) (by dsimp [burgersPotXT, burgersPotXXX]; ring)
/-- Exact 1D viscous Burgers PDE satisfaction throughout `0 ≤ ν`, `0 ≤ p.2`, and `|η| ≤ 1`. -/
theorem burgersResidual_burgersColeHopfFun {ν η : ℝ} {p : ℝ × ℝ}
    (hν : 0 ≤ ν) (ht : 0 ≤ p.2) (hη : |η| ≤ 1) :
    burgersResidual ν (burgersColeHopfFun ν η) p = 0 :=
  burgersResidual_burgersColeHopfFun_of_ne_zero (burgersHeatPotential_pos hν ht hη).ne'
/-- Spatial 1-periodicity of `burgersHeatPotential ν η`. -/
theorem burgersHeatPotential_periodic (ν η : ℝ) (p : ℝ × ℝ) :
    burgersHeatPotential ν η (p.1 + 1, p.2) = burgersHeatPotential ν η p := by
  have harg : 2 * Real.pi * (p.1 + 1) = 2 * Real.pi * p.1 + 2 * Real.pi := by ring
  rw [burgersHeatPotential_def, burgersHeatPotential_def]; dsimp only
  rw [harg, Real.cos_add_two_pi]
/-- Spatial 1-periodicity `burgersColeHopfFun ν η (p.1 + 1, p.2) = burgersColeHopfFun ν η p`. -/
theorem burgersColeHopfFun_periodic (ν η : ℝ) (p : ℝ × ℝ) :
    burgersColeHopfFun ν η (p.1 + 1, p.2) = burgersColeHopfFun ν η p := by
  have harg : 2 * Real.pi * (p.1 + 1) = 2 * Real.pi * p.1 + 2 * Real.pi := by ring
  rw [burgersColeHopfFun_eq, burgersColeHopfFun_eq, burgersHeatPotential_periodic]; dsimp only
  rw [harg, Real.sin_add_two_pi]
/-- Exact vanishing of the combined initial and 1-periodic spatial boundary residual on
`burgersColeHopfFun ν η`. -/
@[simp, grind =] theorem burgersBoundaryResidual_burgersColeHopfFun (ν η : ℝ) (p : ℝ × ℝ) :
    burgersBoundaryResidual (burgersInitCond ν η) (burgersColeHopfFun ν η) p = 0 := by
  have hper_val : burgersColeHopfFun ν η (1, p.2) = burgersColeHopfFun ν η (0, p.2) := by
    simpa using burgersColeHopfFun_periodic ν η (0, p.2)
  have hshift : (fun x ↦ burgersColeHopfFun ν η (x + 1, p.2)) =
      fun x ↦ burgersColeHopfFun ν η (x, p.2) :=
    funext fun x ↦ burgersColeHopfFun_periodic ν η (x, p.2)
  have hper_deriv : deriv (fun x ↦ burgersColeHopfFun ν η (x, p.2)) 1 =
      deriv (fun x ↦ burgersColeHopfFun ν η (x, p.2)) 0 := by
    rw [show (1 : ℝ) = 0 + 1 by norm_num,
      ← deriv_comp_add_const (fun x ↦ burgersColeHopfFun ν η (x, p.2)) 1 0, hshift]
  ext i; fin_cases i <;> simp [burgersInitCond_def, hper_val, hper_deriv]

/-- Closed spatiotemporal benchmark domain `[0, 1] × [0, 1]` for the 1D viscous Burgers equation. -/
@[expose] def burgersDomain : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
theorem burgersDomain_def : burgersDomain = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by rfl
@[simp, grind =] theorem mem_burgersDomain {p : ℝ × ℝ} :
    p ∈ burgersDomain ↔ (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1) := by rfl
/-- Compactness of `burgersDomain = [0, 1] × [0, 1]`. -/
scoped instance instCompactSpaceBurgersDomain : CompactSpace burgersDomain :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
/-- Nonemptiness of `burgersDomain = [0, 1] × [0, 1]`. -/
scoped instance instNonemptyBurgersDomain : Nonempty burgersDomain :=
  ⟨⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩⟩
/-- Non-constancy of `burgersColeHopfFun ν η` on `burgersDomain` whenever `ν ≠ 0` and `η ≠ 0`. -/
theorem burgersColeHopfFun_nonconstant {ν η : ℝ} (hν : ν ≠ 0) (hη : η ≠ 0) :
    ∃ p₁ ∈ burgersDomain, ∃ p₂ ∈ burgersDomain,
      burgersColeHopfFun ν η p₁ ≠ burgersColeHopfFun ν η p₂ := by
  refine ⟨(1 / 4, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩⟩,
    (0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
  have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  have hval₁ : burgersColeHopfFun ν η (1 / 4, 0) = 2 * Real.pi * ν * η := by
    rw [burgersColeHopfFun_eq, burgersHeatPotential_def]; dsimp only
    rw [harg, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp only [mul_zero, mul_one, add_zero, Real.exp_zero]; ring
  have hval₂ : burgersColeHopfFun ν η (0, 0) = 0 := by rw [burgersColeHopfFun_eq]; simp
  rw [hval₁, hval₂]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hν) hη

/-- Vanishing of `piLoss` on `burgersColeHopfFun ν η` over `burgersDomain` for `0 ≤ ν`, `|η| ≤ 1`.
-/
theorem piLoss_burgersColeHopfFun {ν η : ℝ} (hν : 0 ≤ ν) (hη : |η| ≤ 1)
    (μ_int μ_bc : Measure burgersDomain) (w_bc : ℝ) :
    piLoss (fun u (p : burgersDomain) ↦ burgersResidual ν u p.1)
      (fun u (p : burgersDomain) ↦ burgersBoundaryResidual (burgersInitCond ν η) u p.1)
      μ_int μ_bc w_bc (burgersColeHopfFun ν η) = 0 :=
  piLoss_eq_zero_of_forall_zero μ_int μ_bc w_bc
    (fun p ↦ burgersResidual_burgersColeHopfFun hν p.2.2.1 hη)
    (fun p ↦ burgersBoundaryResidual_burgersColeHopfFun ν η p.1)
/-- Vanishing of `piLossLp` (`0 < q`) on `burgersColeHopfFun ν η` over `burgersDomain`. -/
theorem piLossLp_burgersColeHopfFun {q ν η : ℝ} (hq : 0 < q) (hν : 0 ≤ ν) (hη : |η| ≤ 1)
    (μ_int μ_bc : Measure burgersDomain) (w_bc : ℝ) :
    piLossLp q (fun u (p : burgersDomain) ↦ burgersResidual ν u p.1)
      (fun u (p : burgersDomain) ↦ burgersBoundaryResidual (burgersInitCond ν η) u p.1)
      μ_int μ_bc w_bc (burgersColeHopfFun ν η) = 0 :=
  piLossLp_eq_zero_of_forall_zero hq μ_int μ_bc w_bc
    (fun p ↦ burgersResidual_burgersColeHopfFun hν p.2.2.1 hη)
    (fun p ↦ burgersBoundaryResidual_burgersColeHopfFun ν η p.1)
/-- Vanishing of `mcPiLoss` on `burgersColeHopfFun ν η` over `burgersDomain`. -/
theorem mcPiLoss_burgersColeHopfFun {ν η : ℝ} (hν : 0 ≤ ν) (hη : |η| ≤ 1)
    (w_bc : ℝ) {M_r M_bc : ℕ} (x_r : Fin M_r → burgersDomain) (x_bc : Fin M_bc → burgersDomain) :
    mcPiLoss (fun u (p : burgersDomain) ↦ burgersResidual ν u p.1)
      (fun u (p : burgersDomain) ↦ burgersBoundaryResidual (burgersInitCond ν η) u p.1)
      w_bc x_r x_bc (burgersColeHopfFun ν η) = 0 :=
  mcPiLoss_eq_zero_of_forall_zero w_bc x_r x_bc
    (fun p ↦ burgersResidual_burgersColeHopfFun hν p.2.2.1 hη)
    (fun p ↦ burgersBoundaryResidual_burgersColeHopfFun ν η p.1)
/-- Joint continuity of the Cole–Hopf Burgers velocity field across `(ν, η, p)` on
`[0, ∞) × [-1, 1] × burgersDomain`. -/
theorem continuous_burgersColeHopfFun_joint :
    Continuous (fun r : {ν : ℝ // 0 ≤ ν} × Set.Icc (-1 : ℝ) 1 × burgersDomain ↦
      burgersColeHopfFun r.1.1 r.2.1.1 r.2.2.1) := by
  have hfn : (fun r : {ν : ℝ // 0 ≤ ν} × Set.Icc (-1 : ℝ) 1 × burgersDomain ↦
      burgersColeHopfFun r.1.1 r.2.1.1 r.2.2.1) =
      fun r ↦ (4 * Real.pi * r.1.1 * r.2.1.1 * Real.exp (-4 * Real.pi ^ 2 * r.1.1 * r.2.2.1.2) *
          Real.sin (2 * Real.pi * r.2.2.1.1)) /
        (2 + r.2.1.1 * Real.exp (-4 * Real.pi ^ 2 * r.1.1 * r.2.2.1.2) *
          Real.cos (2 * Real.pi * r.2.2.1.1)) :=
    funext fun r ↦ burgersColeHopfFun_eq r.1.1 r.2.1.1 r.2.2.1
  rw [hfn]
  exact Continuous.div (by fun_prop) (by fun_prop) fun r ↦
    (burgersHeatPotential_pos r.1.2 r.2.2.2.2.1 (abs_le.mpr r.2.1.2)).ne'

/-- Parametric Cole–Hopf Burgers solution operator mapping `η ∈ [-1, 1]` into `C(burgersDomain, ℝ)`
for `0 ≤ ν`. -/
noncomputable def burgersColeHopfSol (ν : ℝ) (hν : 0 ≤ ν)
    (η : Set.Icc (-1 : ℝ) 1) : C(burgersDomain, ℝ) :=
  ⟨fun p ↦ burgersColeHopfFun ν η.1 p.1,
    continuous_burgersColeHopfFun_joint.comp
      ((continuous_const : Continuous fun _ : burgersDomain ↦ (⟨ν, hν⟩ : {ν : ℝ // 0 ≤ ν})).prodMk
        (continuous_const.prodMk continuous_id))⟩
theorem burgersColeHopfSol_def (ν : ℝ) (hν : 0 ≤ ν) (η : Set.Icc (-1 : ℝ) 1) :
    burgersColeHopfSol ν hν η =
      ⟨fun p ↦ burgersColeHopfFun ν η.1 p.1,
        continuous_burgersColeHopfFun_joint.comp
          ((continuous_const : Continuous fun _ : burgersDomain ↦
            (⟨ν, hν⟩ : {ν : ℝ // 0 ≤ ν})).prodMk
            (continuous_const.prodMk continuous_id))⟩ := by rfl
@[simp, grind =] theorem burgersColeHopfSol_apply (ν : ℝ) (hν : 0 ≤ ν) (η : Set.Icc (-1 : ℝ) 1)
    (p : burgersDomain) : burgersColeHopfSol ν hν η p = burgersColeHopfFun ν η.1 p.1 := by rfl
/-- Explicit Lipschitz constant `Real.toNNReal (8 * π * ν)` of `burgersColeHopfSol ν hν` in `η`. -/
noncomputable def burgersLip (ν : ℝ) : ℝ≥0 := Real.toNNReal (8 * Real.pi * ν)
theorem burgersLip_def (ν : ℝ) : burgersLip ν = Real.toNNReal (8 * Real.pi * ν) := by rfl
@[simp, grind =] theorem coe_burgersLip {ν : ℝ} (hν : 0 ≤ ν) :
    (burgersLip ν : ℝ) = 8 * Real.pi * ν := Real.coe_toNNReal _ (by positivity)
/-- Explicit supremum-norm Lipschitz bound `‖u^{η₁} - u^{η₂}‖ ≤ 8 π ν |η₁ - η₂|` across
`η₁, η₂ ∈ [-1, 1]` on `C(burgersDomain, ℝ)`. -/
theorem norm_burgersColeHopfSol_sub_le (ν : ℝ) (hν : 0 ≤ ν) (η₁ η₂ : Set.Icc (-1 : ℝ) 1) :
    ‖burgersColeHopfSol ν hν η₁ - burgersColeHopfSol ν hν η₂‖ ≤
      8 * Real.pi * ν * |(η₁ : ℝ) - η₂| := by
  rw [(burgersColeHopfSol ν hν η₁ - burgersColeHopfSol ν hν η₂).norm_le (by positivity)]
  intro p; simp only [ContinuousMap.sub_apply, burgersColeHopfSol_apply, Real.norm_eq_abs]
  have ht : 0 ≤ p.1.2 := p.2.2.1
  have hφ₁_ge : 1 ≤ burgersHeatPotential ν η₁.1 p.1 :=
    one_le_burgersHeatPotential hν ht (abs_le.mpr η₁.2)
  have hφ₂_ge : 1 ≤ burgersHeatPotential ν η₂.1 p.1 :=
    one_le_burgersHeatPotential hν ht (abs_le.mpr η₂.2)
  have hφ₁_pos : 0 < burgersHeatPotential ν η₁.1 p.1 := lt_of_lt_of_le zero_lt_one hφ₁_ge
  have hφ₂_pos : 0 < burgersHeatPotential ν η₂.1 p.1 := lt_of_lt_of_le zero_lt_one hφ₂_ge
  set E : ℝ := Real.exp (-4 * Real.pi ^ 2 * ν * p.1.2)
  set s : ℝ := Real.sin (2 * Real.pi * p.1.1)
  have hE_pos : 0 < E := Real.exp_pos _
  have hnn : 0 ≤ 4 * Real.pi ^ 2 * ν * p.1.2 := by positivity
  have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hdiff : burgersColeHopfFun ν η₁.1 p.1 - burgersColeHopfFun ν η₂.1 p.1 =
      (8 * Real.pi * ν * E * s * ((η₁ : ℝ) - η₂)) /
        (burgersHeatPotential ν η₁.1 p.1 * burgersHeatPotential ν η₂.1 p.1) := by
    rw [burgersColeHopfFun_eq, burgersColeHopfFun_eq]
    dsimp only [E, s]; field_simp [hφ₁_pos.ne', hφ₂_pos.ne']
    rw [burgersHeatPotential_def, burgersHeatPotential_def]; ring
  have hnum_le : |8 * Real.pi * ν * E * s * ((η₁ : ℝ) - η₂)| ≤
      8 * Real.pi * ν * |(η₁ : ℝ) - η₂| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * Real.pi * ν),
      abs_of_pos hE_pos]
    calc 8 * Real.pi * ν * E * |s| * |(η₁ : ℝ) - η₂|
        ≤ 8 * Real.pi * ν * 1 * 1 * |(η₁ : ℝ) - η₂| := by gcongr; exact Real.abs_sin_le_one _
      _ = 8 * Real.pi * ν * |(η₁ : ℝ) - η₂| := by ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hφ₁_pos hφ₂_pos)]
  exact (div_le_self (abs_nonneg _) (by nlinarith)).trans hnum_le
/-- `burgersColeHopfSol ν hν` is `(burgersLip ν)`-Lipschitz on `[-1, 1]`. -/
theorem lipschitzWith_burgersColeHopfSol (ν : ℝ) (hν : 0 ≤ ν) :
    LipschitzWith (burgersLip ν) (burgersColeHopfSol ν hν) :=
  LipschitzWith.of_dist_le_mul fun η₁ η₂ ↦ by
    rw [dist_eq_norm, coe_burgersLip hν, Subtype.dist_eq, Real.dist_eq]
    exact norm_burgersColeHopfSol_sub_le ν hν η₁ η₂
/-- Compactness of `Set.range (burgersColeHopfSol ν hν)` in `C(burgersDomain, ℝ)`. -/
theorem isCompact_range_burgersColeHopfSol (ν : ℝ) (hν : 0 ≤ ν) :
    IsCompact (Set.range (burgersColeHopfSol ν hν)) := by
  have : CompactSpace (Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isCompact_range (lipschitzWith_burgersColeHopfSol ν hν).continuous
/-- Explicit unit-ball decoder `EuclideanSpace ℝ (Fin 1) → C(burgersDomain, ℝ)` clamping `z 0`. -/
noncomputable def burgersDecoder (ν : ℝ) (hν : 0 ≤ ν)
    (z : EuclideanSpace ℝ (Fin 1)) : C(burgersDomain, ℝ) :=
  burgersColeHopfSol ν hν
    ⟨max (-1) (min 1 (z 0)), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
theorem burgersDecoder_def (ν : ℝ) (hν : 0 ≤ ν) (z : EuclideanSpace ℝ (Fin 1)) :
    burgersDecoder ν hν z = burgersColeHopfSol ν hν
      ⟨max (-1) (min 1 (z 0)), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩ := by rfl
/-- `burgersDecoder ν hν` is `(burgersLip ν)`-Lipschitz. -/
theorem lipschitzWith_burgersDecoder (ν : ℝ) (hν : 0 ≤ ν) :
    LipschitzWith (burgersLip ν) (burgersDecoder ν hν) := by
  have hclamp : LipschitzWith 1 (fun r : ℝ ↦ max (-1) (min 1 r)) :=
    (LipschitzWith.id.const_min 1).const_max (-1)
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, coe_burgersLip hν, burgersDecoder_def, burgersDecoder_def]
  have ht : |max (-1) (min 1 (z₁ 0)) - max (-1) (min 1 (z₂ 0))| ≤ |z₁ 0 - z₂ 0| := by
    simpa [Real.dist_eq] using hclamp.dist_le_mul (z₁ 0) (z₂ 0)
  have hz : |z₁ 0 - z₂ 0| ≤ dist z₁ z₂ := by
    have hsq : ‖z₁ 0 - z₂ 0‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp
    simpa [dist_eq_norm, Real.norm_eq_abs] using
      nonneg_le_nonneg_of_sq_le_sq (norm_nonneg (z₁ - z₂)) (by simpa [sq] using hsq)
  exact (norm_burgersColeHopfSol_sub_le ν hν _ _).trans
    (mul_le_mul_of_nonneg_left (ht.trans hz) (by positivity))
/-- The Burgers Cole–Hopf solution operator satisfies `IsExactDecoderScenario` with dimension `1`
and Lipschitz constant `burgersLip ν`. -/
theorem isExactDecoderScenario_burgersColeHopfSol (ν : ℝ) (hν : 0 ≤ ν) :
    IsExactDecoderScenario (burgersColeHopfSol ν hν) 1 (burgersLip ν) := by
  rw [isExactDecoderScenario_iff_range_subset]
  refine ⟨burgersDecoder ν hν, lipschitzWith_burgersDecoder ν hν, ?_⟩
  rintro _ ⟨η, rfl⟩
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![η.1]
  have hz : z ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      simp only [z, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]; nlinarith [η.2.1, η.2.2]
    exact nonneg_le_nonneg_of_sq_le_sq zero_le_one (by simpa [sq] using hsq)
  have hclamp : max (-1) (min 1 (z 0)) = η.1 := by
    simp only [z, Matrix.cons_val_fin_one]; rw [min_eq_right η.2.2, max_eq_right η.2.1]
  exact ⟨z, hz, by rw [burgersDecoder_def]; exact congr_arg _ (Subtype.ext hclamp)⟩
/-- Vanishing of the $(1, 8\pi\nu)$-decoder width of `Set.range (burgersColeHopfSol ν hν)`. -/
theorem decoderWidth_range_burgersColeHopfSol (ν : ℝ) (hν : 0 ≤ ν) :
    Metric.decoderWidth (Set.range (burgersColeHopfSol ν hν)) 1 (burgersLip ν) = 0 :=
  (isExactDecoderScenario_burgersColeHopfSol ν hν).decoderWidth_range_eq_zero
/-- Specialization of `decoderWidth_range_burgersColeHopfSol` to `ν = 1 / 100` (`0.01`). -/
theorem decoderWidth_range_burgersColeHopfSol_one_hundredth :
    Metric.decoderWidth (Set.range (burgersColeHopfSol (1 / 100) (by norm_num))) 1
      (burgersLip (1 / 100)) = 0 :=
  decoderWidth_range_burgersColeHopfSol (1 / 100) (by norm_num)
/-- Zero-loss unit-ball decoder attainment for the Burgers Cole–Hopf solution family under any
nonnegative loss functional vanishing at `burgersColeHopfSol ν hν η`. -/
theorem exists_closedBall_zero_loss_burgersColeHopfSol (ν : ℝ) (hν : 0 ≤ ν)
    {loss : C(burgersDomain, ℝ) → ℝ} (hloss : ∀ u, 0 ≤ loss u)
    {η : Set.Icc (-1 : ℝ) 1} (hη : loss (burgersColeHopfSol ν hν η) = 0) :
    ∃ D : EuclideanSpace ℝ (Fin 1) → C(burgersDomain, ℝ), LipschitzWith (burgersLip ν) D ∧
      ∃ z_opt ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        IsMinOn (loss ∘ D) (Metric.closedBall 0 1) z_opt ∧ loss (D z_opt) = 0 :=
  (isExactDecoderScenario_burgersColeHopfSol ν hν).exists_closedBall_zero_loss hloss hη

/-- Heterogeneous Burgers parameter box `[1 / 1000, 1 / 10] × [-1, 1]` for `(ν, η)`. -/
@[expose] noncomputable def burgersHeteroParamSet : Set (ℝ × ℝ) :=
  Set.Icc (1 / 1000 : ℝ) (1 / 10) ×ˢ Set.Icc (-1 : ℝ) 1
theorem burgersHeteroParamSet_def :
    burgersHeteroParamSet = Set.Icc (1 / 1000 : ℝ) (1 / 10) ×ˢ Set.Icc (-1 : ℝ) 1 := by rfl
/-- Compactness of `burgersHeteroParamSet = [1 / 1000, 1 / 10] × [-1, 1]`. -/
scoped instance instCompactSpaceBurgersHeteroParamSet : CompactSpace burgersHeteroParamSet :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
/-- Nonemptiness of `burgersHeteroParamSet = [1 / 1000, 1 / 10] × [-1, 1]`. -/
scoped instance instNonemptyBurgersHeteroParamSet : Nonempty burgersHeteroParamSet :=
  ⟨⟨(1 / 100, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩⟩
/-- Heterogeneous Burgers solution operator mapping `(ν, η) ∈ [10⁻³, 10⁻¹] × [-1, 1]` into
`C(burgersDomain, ℝ)`. -/
noncomputable def burgersHeteroSol (θ : burgersHeteroParamSet) : C(burgersDomain, ℝ) :=
  burgersColeHopfSol θ.1.1 (by linarith [θ.2.1.1]) ⟨θ.1.2, θ.2.2⟩
theorem burgersHeteroSol_def (θ : burgersHeteroParamSet) :
    burgersHeteroSol θ = burgersColeHopfSol θ.1.1 (by linarith [θ.2.1.1]) ⟨θ.1.2, θ.2.2⟩ := by rfl
@[simp, grind =] theorem burgersHeteroSol_apply (θ : burgersHeteroParamSet) (p : burgersDomain) :
    burgersHeteroSol θ p = burgersColeHopfFun θ.1.1 θ.1.2 p.1 := by rfl
/-- Joint continuity of `burgersHeteroSol : burgersHeteroParamSet → C(burgersDomain, ℝ)`. -/
theorem continuous_burgersHeteroSol : Continuous burgersHeteroSol := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  let φ : burgersHeteroParamSet × burgersDomain →
      {ν : ℝ // 0 ≤ ν} × Set.Icc (-1 : ℝ) 1 × burgersDomain :=
    fun x ↦ (⟨x.1.1.1, by linarith [x.1.2.1.1]⟩, (⟨x.1.1.2, x.1.2.2⟩, x.2))
  exact continuous_burgersColeHopfFun_joint.comp
    ((Continuous.subtype_mk (by fun_prop) _).prodMk
      ((Continuous.subtype_mk (by fun_prop) _).prodMk continuous_snd) : Continuous φ)
/-- Compactness of `Set.range burgersHeteroSol` in `C(burgersDomain, ℝ)`. -/
theorem isCompact_range_burgersHeteroSol : IsCompact (Set.range burgersHeteroSol) :=
  isCompact_range continuous_burgersHeteroSol

end BurgersColeHopf

/-! ### 3. Time-Domain 2D TE Maxwell's Equations and Media Parameter Box -/
section MaxwellTE
/-- Three-component interior PDE residual of the time-domain 2D TE Maxwell system at `q = (x, y, t)`
for `F = (E_x, E_y, H_z) : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)` and source `J`. -/
noncomputable def maxwellTEResidual (ε₀ ε_r μ₀ μ_r : ℝ) (J : ℝ × ℝ × ℝ → ℝ)
    (F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![deriv (fun t ↦ F (q.1, q.2.1, t) 0) q.2.2 -
      (1 / (ε₀ * ε_r)) * deriv (fun y ↦ F (q.1, y, q.2.2) 2) q.2.1,
    deriv (fun t ↦ F (q.1, q.2.1, t) 1) q.2.2 +
      (1 / (ε₀ * ε_r)) * deriv (fun x ↦ F (x, q.2.1, q.2.2) 2) q.1,
    deriv (fun t ↦ F (q.1, q.2.1, t) 2) q.2.2 + (1 / (μ₀ * μ_r)) *
      (deriv (fun x ↦ F (x, q.2.1, q.2.2) 1) q.1 - deriv (fun y ↦ F (q.1, y, q.2.2) 0) q.2.1 + J q)]
theorem maxwellTEResidual_def (ε₀ ε_r μ₀ μ_r : ℝ) (J : ℝ × ℝ × ℝ → ℝ)
    (F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ × ℝ × ℝ) :
    maxwellTEResidual ε₀ ε_r μ₀ μ_r J F q = WithLp.toLp 2
      ![deriv (fun t ↦ F (q.1, q.2.1, t) 0) q.2.2 -
          (1 / (ε₀ * ε_r)) * deriv (fun y ↦ F (q.1, y, q.2.2) 2) q.2.1,
        deriv (fun t ↦ F (q.1, q.2.1, t) 1) q.2.2 +
          (1 / (ε₀ * ε_r)) * deriv (fun x ↦ F (x, q.2.1, q.2.2) 2) q.1,
        deriv (fun t ↦ F (q.1, q.2.1, t) 2) q.2.2 + (1 / (μ₀ * μ_r)) * (deriv
          (fun x ↦ F (x, q.2.1, q.2.2) 1) q.1 - deriv (fun y ↦ F (q.1, y, q.2.2) 0) q.2.1 + J q)] :=
  by rfl
@[simp, grind =] theorem maxwellTEResidual_zero (ε₀ ε_r μ₀ μ_r : ℝ) (J : ℝ × ℝ × ℝ → ℝ)
    (F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ × ℝ × ℝ) :
    maxwellTEResidual ε₀ ε_r μ₀ μ_r J F q 0 = deriv (fun t ↦ F (q.1, q.2.1, t) 0) q.2.2 -
      (1 / (ε₀ * ε_r)) * deriv (fun y ↦ F (q.1, y, q.2.2) 2) q.2.1 := by rfl
@[simp, grind =] theorem maxwellTEResidual_one (ε₀ ε_r μ₀ μ_r : ℝ) (J : ℝ × ℝ × ℝ → ℝ)
    (F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ × ℝ × ℝ) :
    maxwellTEResidual ε₀ ε_r μ₀ μ_r J F q 1 = deriv (fun t ↦ F (q.1, q.2.1, t) 1) q.2.2 +
      (1 / (ε₀ * ε_r)) * deriv (fun x ↦ F (x, q.2.1, q.2.2) 2) q.1 := by rfl
@[simp, grind =] theorem maxwellTEResidual_two (ε₀ ε_r μ₀ μ_r : ℝ) (J : ℝ × ℝ × ℝ → ℝ)
    (F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ × ℝ × ℝ) :
    maxwellTEResidual ε₀ ε_r μ₀ μ_r J F q 2 = deriv (fun t ↦ F (q.1, q.2.1, t) 2) q.2.2 +
      (1 / (μ₀ * μ_r)) * (deriv (fun x ↦ F (x, q.2.1, q.2.2) 1) q.1 -
        deriv (fun y ↦ F (q.1, y, q.2.2) 0) q.2.1 + J q) := by rfl

/-- Temporal Gaussian pulse envelope `exp (- ((t - d) / τ) ^ 2)` with delay `d` and width `τ`. -/
noncomputable def maxwellGaussPulse (d τ t : ℝ) : ℝ := Real.exp (-((t - d) / τ) ^ 2)
theorem maxwellGaussPulse_def (d τ t : ℝ) :
    maxwellGaussPulse d τ t = Real.exp (-((t - d) / τ) ^ 2) := by rfl
/-- Infinite smoothness (`C^∞`) of `maxwellGaussPulse d τ`. -/
theorem contDiff_maxwellGaussPulse (d τ : ℝ) : ContDiff ℝ ⊤ (maxwellGaussPulse d τ) := by
  rw [funext (maxwellGaussPulse_def d τ)]; fun_prop
/-- Strict positivity of `maxwellGaussPulse d τ t` at every time `t : ℝ`. -/
theorem maxwellGaussPulse_pos (d τ t : ℝ) : 0 < maxwellGaussPulse d τ t := Real.exp_pos _
/-- Unit upper bound `maxwellGaussPulse d τ t ≤ 1` at every time `t : ℝ`. -/
theorem maxwellGaussPulse_le_one (d τ t : ℝ) : maxwellGaussPulse d τ t ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
/-- Peak evaluation `maxwellGaussPulse d τ d = 1` at `t = d`. -/
@[simp, grind =] theorem maxwellGaussPulse_self (d τ : ℝ) : maxwellGaussPulse d τ d = 1 := by
  simp [maxwellGaussPulse_def]
/-- Strict off-peak decay `maxwellGaussPulse d τ t < 1` when `τ ≠ 0` and `t ≠ d`. -/
theorem maxwellGaussPulse_lt_one {d τ t : ℝ} (hτ : τ ≠ 0) (ht : t ≠ d) :
    maxwellGaussPulse d τ t < 1 :=
  Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr ht) hτ)))
/-- Resonant angular frequency `π √2 / √(ε₀ ε_r μ₀ μ_r)` of the `(1, 1)` 2D TE cavity mode. -/
noncomputable def maxwellStandingFreq (ε₀ μ₀ ε_r μ_r : ℝ) : ℝ :=
  Real.pi * Real.sqrt 2 / Real.sqrt (ε₀ * ε_r * μ₀ * μ_r)
theorem maxwellStandingFreq_def (ε₀ μ₀ ε_r μ_r : ℝ) : maxwellStandingFreq ε₀ μ₀ ε_r μ_r =
    Real.pi * Real.sqrt 2 / Real.sqrt (ε₀ * ε_r * μ₀ * μ_r) := by rfl
/-- Strict positivity of `maxwellStandingFreq ε₀ μ₀ ε_r μ_r` for positive media parameters. -/
theorem maxwellStandingFreq_pos {ε₀ μ₀ ε_r μ_r : ℝ}
    (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) (hεr : 0 < ε_r) (hμr : 0 < μ_r) :
    0 < maxwellStandingFreq ε₀ μ₀ ε_r μ_r :=
  div_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr zero_lt_two)) (Real.sqrt_pos.mpr (by positivity))
/-- Dispersion law `maxwellStandingFreq ε₀ μ₀ ε_r μ_r ^ 2 = 2 * π ^ 2 / (ε₀ * ε_r * μ₀ * μ_r)`. -/
theorem maxwellStandingFreq_sq {ε₀ μ₀ ε_r μ_r : ℝ}
    (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) (hεr : 0 < ε_r) (hμr : 0 < μ_r) :
    maxwellStandingFreq ε₀ μ₀ ε_r μ_r ^ 2 = 2 * Real.pi ^ 2 / (ε₀ * ε_r * μ₀ * μ_r) := by
  have hprod : 0 < ε₀ * ε_r * μ₀ * μ_r := by positivity
  rw [maxwellStandingFreq_def, div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hprod.le]
  ring
/-- Exact 2D TE Maxwell standing-wave solution `(E_x, E_y, H_z)` on `[0, 1]² × ℝ` with frequency
`maxwellStandingFreq ε₀ μ₀ ε_r μ_r`, zero initial electric field, and PEC boundary conditions. -/
noncomputable def maxwellStandingWave (ε₀ μ₀ ε_r μ_r : ℝ) (q : ℝ × ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let freq := maxwellStandingFreq ε₀ μ₀ ε_r μ_r
  let amp := Real.pi / (ε₀ * ε_r * freq)
  WithLp.toLp 2
    ![-amp * Real.cos (Real.pi * q.1) * Real.sin (Real.pi * q.2.1) * Real.sin (freq * q.2.2),
      amp * Real.sin (Real.pi * q.1) * Real.cos (Real.pi * q.2.1) * Real.sin (freq * q.2.2),
      Real.cos (Real.pi * q.1) * Real.cos (Real.pi * q.2.1) * Real.cos (freq * q.2.2)]
theorem maxwellStandingWave_def (ε₀ μ₀ ε_r μ_r : ℝ) (q : ℝ × ℝ × ℝ) :
    maxwellStandingWave ε₀ μ₀ ε_r μ_r q =
      let freq := maxwellStandingFreq ε₀ μ₀ ε_r μ_r
      let amp := Real.pi / (ε₀ * ε_r * freq)
      WithLp.toLp 2
        ![-amp * Real.cos (Real.pi * q.1) * Real.sin (Real.pi * q.2.1) * Real.sin (freq * q.2.2),
          amp * Real.sin (Real.pi * q.1) * Real.cos (Real.pi * q.2.1) * Real.sin (freq * q.2.2),
          Real.cos (Real.pi * q.1) * Real.cos (Real.pi * q.2.1) * Real.cos (freq * q.2.2)] := by rfl
@[simp, grind =] theorem maxwellStandingWave_zero (ε₀ μ₀ ε_r μ_r : ℝ) (q : ℝ × ℝ × ℝ) :
    maxwellStandingWave ε₀ μ₀ ε_r μ_r q 0 =
      -(Real.pi / (ε₀ * ε_r * maxwellStandingFreq ε₀ μ₀ ε_r μ_r)) * Real.cos (Real.pi * q.1) *
        Real.sin (Real.pi * q.2.1) * Real.sin (maxwellStandingFreq ε₀ μ₀ ε_r μ_r * q.2.2) := by rfl
@[simp, grind =] theorem maxwellStandingWave_one (ε₀ μ₀ ε_r μ_r : ℝ) (q : ℝ × ℝ × ℝ) :
    maxwellStandingWave ε₀ μ₀ ε_r μ_r q 1 =
      (Real.pi / (ε₀ * ε_r * maxwellStandingFreq ε₀ μ₀ ε_r μ_r)) * Real.sin (Real.pi * q.1) *
        Real.cos (Real.pi * q.2.1) * Real.sin (maxwellStandingFreq ε₀ μ₀ ε_r μ_r * q.2.2) := by rfl
@[simp, grind =] theorem maxwellStandingWave_two (ε₀ μ₀ ε_r μ_r : ℝ) (q : ℝ × ℝ × ℝ) :
    maxwellStandingWave ε₀ μ₀ ε_r μ_r q 2 = Real.cos (Real.pi * q.1) *
      Real.cos (Real.pi * q.2.1) * Real.cos (maxwellStandingFreq ε₀ μ₀ ε_r μ_r * q.2.2) := by rfl

/-- Exact satisfaction of the source-free 2D TE Maxwell system by `maxwellStandingWave` at every
`q : ℝ × ℝ × ℝ` whenever `0 < ε₀`, `0 < μ₀`, `0 < ε_r`, `0 < μ_r`. -/
theorem maxwellTEResidual_maxwellStandingWave {ε₀ μ₀ ε_r μ_r : ℝ}
    (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) (hεr : 0 < ε_r) (hμr : 0 < μ_r) (q : ℝ × ℝ × ℝ) :
    maxwellTEResidual ε₀ ε_r μ₀ μ_r (fun _ ↦ 0) (maxwellStandingWave ε₀ μ₀ ε_r μ_r) q = 0 := by
  set freq : ℝ := maxwellStandingFreq ε₀ μ₀ ε_r μ_r
  have hfreq : 0 < freq := maxwellStandingFreq_pos hε₀ hμ₀ hεr hμr
  have hfreq_sq := maxwellStandingFreq_sq hε₀ hμ₀ hεr hμr
  set A : ℝ := Real.pi / (ε₀ * ε_r * freq)
  have hEx_t := ((hasDerivAt_sin_const_mul freq q.2.2).const_mul
    (-A * Real.cos (Real.pi * q.1) * Real.sin (Real.pi * q.2.1))).deriv
  have hEy_t := ((hasDerivAt_sin_const_mul freq q.2.2).const_mul
    (A * Real.sin (Real.pi * q.1) * Real.cos (Real.pi * q.2.1))).deriv
  have hHz_t := ((hasDerivAt_cos_const_mul freq q.2.2).const_mul
    (Real.cos (Real.pi * q.1) * Real.cos (Real.pi * q.2.1))).deriv
  have hHz_y := (((hasDerivAt_cos_const_mul Real.pi q.2.1).const_mul
    (Real.cos (Real.pi * q.1))).mul_const (Real.cos (freq * q.2.2))).deriv
  have hHz_x := (((hasDerivAt_cos_const_mul Real.pi q.1).mul_const
    (Real.cos (Real.pi * q.2.1))).mul_const (Real.cos (freq * q.2.2))).deriv
  have hEy_x := ((((hasDerivAt_sin_const_mul Real.pi q.1).const_mul A).mul_const
    (Real.cos (Real.pi * q.2.1))).mul_const (Real.sin (freq * q.2.2))).deriv
  have hEx_y := (((hasDerivAt_sin_const_mul Real.pi q.2.1).const_mul
    (-A * Real.cos (Real.pi * q.1))).mul_const (Real.sin (freq * q.2.2))).deriv
  ext i; fin_cases i
  · change maxwellTEResidual ε₀ ε_r μ₀ μ_r (fun _ ↦ 0) (maxwellStandingWave ε₀ μ₀ ε_r μ_r) q 0 = 0
    rw [maxwellTEResidual_zero]
    change deriv (fun t ↦ -A * Real.cos (Real.pi * q.1) * Real.sin (Real.pi * q.2.1) *
        Real.sin (freq * t)) q.2.2 -
      (1 / (ε₀ * ε_r)) * deriv (fun y ↦ Real.cos (Real.pi * q.1) * Real.cos (Real.pi * y) *
        Real.cos (freq * q.2.2)) q.2.1 = 0
    rw [hEx_t, hHz_y]; dsimp only [A]; field_simp [hε₀.ne', hεr.ne', hfreq.ne']; ring
  · change maxwellTEResidual ε₀ ε_r μ₀ μ_r (fun _ ↦ 0) (maxwellStandingWave ε₀ μ₀ ε_r μ_r) q 1 = 0
    rw [maxwellTEResidual_one]
    change deriv (fun t ↦ A * Real.sin (Real.pi * q.1) * Real.cos (Real.pi * q.2.1) *
        Real.sin (freq * t)) q.2.2 +
      (1 / (ε₀ * ε_r)) * deriv (fun x ↦ Real.cos (Real.pi * x) * Real.cos (Real.pi * q.2.1) *
        Real.cos (freq * q.2.2)) q.1 = 0
    rw [hEy_t, hHz_x]; dsimp only [A]; field_simp [hε₀.ne', hεr.ne', hfreq.ne']; ring
  · change maxwellTEResidual ε₀ ε_r μ₀ μ_r (fun _ ↦ 0) (maxwellStandingWave ε₀ μ₀ ε_r μ_r) q 2 = 0
    rw [maxwellTEResidual_two]
    change deriv (fun t ↦ Real.cos (Real.pi * q.1) * Real.cos (Real.pi * q.2.1) *
        Real.cos (freq * t)) q.2.2 +
      (1 / (μ₀ * μ_r)) * (deriv (fun x ↦ A * Real.sin (Real.pi * x) * Real.cos (Real.pi * q.2.1) *
        Real.sin (freq * q.2.2)) q.1 -
        deriv (fun y ↦ -A * Real.cos (Real.pi * q.1) * Real.sin (Real.pi * y) *
          Real.sin (freq * q.2.2)) q.2.1 + 0) = 0
    rw [hHz_t, hEy_x, hEx_y]; dsimp only [A]
    have hdisp : ε₀ * ε_r * μ₀ * μ_r * freq ^ 2 = 2 * Real.pi ^ 2 := by
      rw [hfreq_sq]; field_simp [hε₀.ne', hμ₀.ne', hεr.ne', hμr.ne']
    field_simp [hε₀.ne', hμ₀.ne', hεr.ne', hμr.ne', hfreq.ne']
    linear_combination
      -Real.cos (Real.pi * q.1) * Real.cos (Real.pi * q.2.1) * Real.sin (freq * q.2.2) * hdisp

/-- Zero initial `E_x` component at `t = 0` for `maxwellStandingWave`. -/
theorem maxwellStandingWave_init_Ex (ε₀ μ₀ ε_r μ_r x y : ℝ) :
    maxwellStandingWave ε₀ μ₀ ε_r μ_r (x, y, 0) 0 = 0 := by simp
/-- Zero initial `E_y` component at `t = 0` for `maxwellStandingWave`. -/
theorem maxwellStandingWave_init_Ey (ε₀ μ₀ ε_r μ_r x y : ℝ) :
    maxwellStandingWave ε₀ μ₀ ε_r μ_r (x, y, 0) 1 = 0 := by simp
/-- Tangential PEC electric boundary condition `E_x(x, 0, t) = 0` on `y = 0`. -/
theorem maxwellStandingWave_pec_bottom (ε₀ μ₀ ε_r μ_r x t : ℝ) :
    maxwellStandingWave ε₀ μ₀ ε_r μ_r (x, 0, t) 0 = 0 := by simp
/-- Tangential PEC electric boundary condition `E_x(x, 1, t) = 0` on `y = 1`. -/
theorem maxwellStandingWave_pec_top (ε₀ μ₀ ε_r μ_r x t : ℝ) :
    maxwellStandingWave ε₀ μ₀ ε_r μ_r (x, 1, t) 0 = 0 := by simp
/-- Tangential PEC electric boundary condition `E_y(0, y, t) = 0` on `x = 0`. -/
theorem maxwellStandingWave_pec_left (ε₀ μ₀ ε_r μ_r y t : ℝ) :
    maxwellStandingWave ε₀ μ₀ ε_r μ_r (0, y, t) 1 = 0 := by simp
/-- Tangential PEC electric boundary condition `E_y(1, y, t) = 0` on `x = 1`. -/
theorem maxwellStandingWave_pec_right (ε₀ μ₀ ε_r μ_r y t : ℝ) :
    maxwellStandingWave ε₀ μ₀ ε_r μ_r (1, y, t) 1 = 0 := by simp

/-- Combined 6-component initial-electric and PEC tangential boundary residual on `[0, 1]² × ℝ`
in `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def maxwellPECBoundaryResidual
    (F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![F (q.1, q.2.1, 0) 0, F (q.1, q.2.1, 0) 1, F (q.1, 0, q.2.2) 0,
    F (q.1, 1, q.2.2) 0, F (0, q.2.1, q.2.2) 1, F (1, q.2.1, q.2.2) 1]
theorem maxwellPECBoundaryResidual_def
    (F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ × ℝ × ℝ) :
    maxwellPECBoundaryResidual F q = WithLp.toLp 2 ![F (q.1, q.2.1, 0) 0, F (q.1, q.2.1, 0) 1,
      F (q.1, 0, q.2.2) 0, F (q.1, 1, q.2.2) 0, F (0, q.2.1, q.2.2) 1,
      F (1, q.2.1, q.2.2) 1] := by rfl
/-- Exact vanishing of `maxwellPECBoundaryResidual` on `maxwellStandingWave` at every `q`. -/
@[simp, grind =] theorem maxwellPECBoundaryResidual_maxwellStandingWave (ε₀ μ₀ ε_r μ_r : ℝ)
    (q : ℝ × ℝ × ℝ) : maxwellPECBoundaryResidual (maxwellStandingWave ε₀ μ₀ ε_r μ_r) q = 0 := by
  ext i; fin_cases i <;> simp [maxwellPECBoundaryResidual_def]
/-- Vanishing of `piLoss` on `maxwellStandingWave` for `0 < ε₀`, `0 < μ₀`, `0 < ε_r`, `0 < μ_r`. -/
theorem piLoss_maxwellStandingWave {ε₀ μ₀ ε_r μ_r : ℝ}
    (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) (hεr : 0 < ε_r) (hμr : 0 < μ_r)
    (μ_int μ_bc : Measure (ℝ × ℝ × ℝ)) (w_bc : ℝ) :
    piLoss (maxwellTEResidual ε₀ ε_r μ₀ μ_r (fun _ ↦ 0)) maxwellPECBoundaryResidual
      μ_int μ_bc w_bc (maxwellStandingWave ε₀ μ₀ ε_r μ_r) = 0 :=
  piLoss_eq_zero_of_forall_zero μ_int μ_bc w_bc
    (maxwellTEResidual_maxwellStandingWave hε₀ hμ₀ hεr hμr)
    (maxwellPECBoundaryResidual_maxwellStandingWave ε₀ μ₀ ε_r μ_r)
/-- Vanishing of `mcPiLoss` on `maxwellStandingWave` for positive media parameters. -/
theorem mcPiLoss_maxwellStandingWave {ε₀ μ₀ ε_r μ_r : ℝ}
    (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) (hεr : 0 < ε_r) (hμr : 0 < μ_r) (w_bc : ℝ) {M_r M_bc : ℕ}
    (x_r : Fin M_r → ℝ × ℝ × ℝ) (x_bc : Fin M_bc → ℝ × ℝ × ℝ) :
    mcPiLoss (maxwellTEResidual ε₀ ε_r μ₀ μ_r (fun _ ↦ 0)) maxwellPECBoundaryResidual
      w_bc x_r x_bc (maxwellStandingWave ε₀ μ₀ ε_r μ_r) = 0 :=
  mcPiLoss_eq_zero_of_forall_zero w_bc x_r x_bc
    (maxwellTEResidual_maxwellStandingWave hε₀ hμ₀ hεr hμr)
    (maxwellPECBoundaryResidual_maxwellStandingWave ε₀ μ₀ ε_r μ_r)
/-- Closed spatiotemporal computational domain `[0, 1] × ([0, 1] × [0, T])` for 2D TE Maxwell. -/
@[expose] def maxwellDomain (T : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T)
theorem maxwellDomain_def (T : ℝ) :
    maxwellDomain T = Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T) := by rfl
@[simp, grind =] theorem mem_maxwellDomain {T : ℝ} {q : ℝ × ℝ × ℝ} :
    q ∈ maxwellDomain T ↔
      (0 ≤ q.1 ∧ q.1 ≤ 1) ∧ (0 ≤ q.2.1 ∧ q.2.1 ≤ 1) ∧ (0 ≤ q.2.2 ∧ q.2.2 ≤ T) := by rfl
/-- Compactness of `maxwellDomain T`. -/
scoped instance instCompactSpaceMaxwellDomain (T : ℝ) : CompactSpace (maxwellDomain T) :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
/-- Nonemptiness of `maxwellDomain T` whenever `0 ≤ T`. -/
theorem nonempty_maxwellDomain {T : ℝ} (hT : 0 ≤ T) : Nonempty (maxwellDomain T) :=
  ⟨⟨(0, 0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hT⟩⟩⟩⟩
/-- Non-constancy of `maxwellStandingWave ε₀ μ₀ ε_r μ_r` on `maxwellDomain T` for `0 ≤ T`. -/
theorem maxwellStandingWave_nonconstant (ε₀ μ₀ ε_r μ_r : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ q₁ ∈ maxwellDomain T, ∃ q₂ ∈ maxwellDomain T,
      maxwellStandingWave ε₀ μ₀ ε_r μ_r q₁ ≠ maxwellStandingWave ε₀ μ₀ ε_r μ_r q₂ := by
  refine ⟨(0, 0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hT⟩⟩,
    (1 / 2, 0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hT⟩⟩, ?_⟩
  intro heq
  have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
  have harg : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  simp only [maxwellStandingWave_two, mul_zero, Real.cos_zero, mul_one, harg,
    Real.cos_pi_div_two] at h2
  exact one_ne_zero h2

/-- Pre-training media parameter box `[1, 5] × [1, 5]` for `(ε_r, μ_r)`. -/
@[expose] def maxwellParamBox : Set (ℝ × ℝ) := Set.Icc (1 : ℝ) 5 ×ˢ Set.Icc (1 : ℝ) 5
theorem maxwellParamBox_def : maxwellParamBox = Set.Icc (1 : ℝ) 5 ×ˢ Set.Icc (1 : ℝ) 5 := by rfl
@[simp, grind =] theorem mem_maxwellParamBox {η : ℝ × ℝ} :
    η ∈ maxwellParamBox ↔ (1 ≤ η.1 ∧ η.1 ≤ 5) ∧ (1 ≤ η.2 ∧ η.2 ≤ 5) := by rfl
/-- Compactness of `maxwellParamBox = [1, 5] × [1, 5]`. -/
scoped instance instCompactSpaceMaxwellParamBox : CompactSpace maxwellParamBox :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
/-- Nonemptiness of `maxwellParamBox = [1, 5] × [1, 5]`. -/
scoped instance instNonemptyMaxwellParamBox : Nonempty maxwellParamBox :=
  ⟨⟨(1, 1), ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩⟩⟩
/-- Bundled 2D TE Maxwell standing-wave solution in `C(maxwellDomain T, EuclideanSpace ℝ (Fin 3))`
for media parameter `η = (ε_r, μ_r)`. -/
noncomputable def maxwellStandingWaveSol (ε₀ μ₀ T : ℝ) (η : ℝ × ℝ) :
    C(maxwellDomain T, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun q ↦ maxwellStandingWave ε₀ μ₀ η.1 η.2 q.1, by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> dsimp [maxwellStandingWave] <;> fun_prop⟩
theorem maxwellStandingWaveSol_def (ε₀ μ₀ T : ℝ) (η : ℝ × ℝ) :
    maxwellStandingWaveSol ε₀ μ₀ T η =
      ⟨fun q ↦ maxwellStandingWave ε₀ μ₀ η.1 η.2 q.1, by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
        fin_cases i <;> fun_prop⟩ := by rfl
@[simp, grind =] theorem maxwellStandingWaveSol_apply (ε₀ μ₀ T : ℝ) (η : ℝ × ℝ)
    (q : maxwellDomain T) :
    maxwellStandingWaveSol ε₀ μ₀ T η q = maxwellStandingWave ε₀ μ₀ η.1 η.2 q.1 := by rfl
/-- Continuity of `maxwellStandingWaveSol ε₀ μ₀ T` on `maxwellParamBox = [1, 5]²` when `0 < ε₀`
and `0 < μ₀`. -/
theorem continuousOn_maxwellStandingWaveSol {ε₀ μ₀ : ℝ} (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) (T : ℝ) :
    ContinuousOn (maxwellStandingWaveSol ε₀ μ₀ T) maxwellParamBox := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hpos : ∀ p : maxwellParamBox × maxwellDomain T, 0 < p.1.1.1 ∧ 0 < p.1.1.2 := fun p ↦
    ⟨lt_of_lt_of_le zero_lt_one p.1.2.1.1, lt_of_lt_of_le zero_lt_one p.1.2.2.1⟩
  have hω : Continuous (fun p : maxwellParamBox × maxwellDomain T ↦
      maxwellStandingFreq ε₀ μ₀ p.1.1.1 p.1.1.2) := by
    rw [show (fun p : maxwellParamBox × maxwellDomain T ↦
        maxwellStandingFreq ε₀ μ₀ p.1.1.1 p.1.1.2) =
        fun p ↦ Real.pi * Real.sqrt 2 / Real.sqrt (ε₀ * p.1.1.1 * μ₀ * p.1.1.2) from
      funext fun p ↦ maxwellStandingFreq_def ε₀ μ₀ p.1.1.1 p.1.1.2]
    exact Continuous.div continuous_const (Real.continuous_sqrt.comp (by fun_prop)) fun p ↦
      (Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos hε₀ (hpos p).1) hμ₀) (hpos p).2)).ne'
  have hA : Continuous (fun p : maxwellParamBox × maxwellDomain T ↦
      Real.pi / (ε₀ * p.1.1.1 * maxwellStandingFreq ε₀ μ₀ p.1.1.1 p.1.1.2)) :=
    Continuous.div continuous_const ((continuous_const.mul (by fun_prop)).mul hω) fun p ↦
      (mul_pos (mul_pos hε₀ (hpos p).1)
        (maxwellStandingFreq_pos hε₀ hμ₀ (hpos p).1 (hpos p).2)).ne'
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact ((hA.neg.mul (by fun_prop)).mul (by fun_prop)).mul
      (Real.continuous_sin.comp (hω.mul (by fun_prop)))
  · exact ((hA.mul (by fun_prop)).mul (by fun_prop)).mul
      (Real.continuous_sin.comp (hω.mul (by fun_prop)))
  · exact ((by fun_prop : Continuous fun p : maxwellParamBox × maxwellDomain T ↦
      Real.cos (Real.pi * p.2.1.1)).mul (by fun_prop)).mul
      (Real.continuous_cos.comp (hω.mul (by fun_prop)))

/-- Compactness of the `[1, 5]²` Maxwell standing-wave solution set in
`C(maxwellDomain T, EuclideanSpace ℝ (Fin 3))` when `0 < ε₀` and `0 < μ₀`. -/
theorem isCompact_image_maxwellStandingWaveSol {ε₀ μ₀ : ℝ}
    (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) (T : ℝ) :
    IsCompact (maxwellStandingWaveSol ε₀ μ₀ T '' maxwellParamBox) :=
  (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (continuousOn_maxwellStandingWaveSol hε₀ hμ₀ T)
/-- Out-of-distribution extrapolation media parameter `(7, 7)` lies outside `[1, 5]²`. -/
theorem maxwellOODParam_notMem_maxwellParamBox : ((7 : ℝ), (7 : ℝ)) ∉ maxwellParamBox := by
  norm_num [mem_maxwellParamBox]
/-- At the out-of-distribution parameter `(ε_r, μ_r) = (7, 7)`, `maxwellStandingWaveSol` is
non-constant on `maxwellDomain T` (`0 ≤ T`) and its underlying field satisfies the exact 2D TE
Maxwell PDE and PEC boundary conditions whenever `0 < ε₀` and `0 < μ₀`. -/
theorem maxwellStandingWaveSol_ood_nonconstant {ε₀ μ₀ T : ℝ}
    (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) (hT : 0 ≤ T) :
    (∃ q₁ q₂ : maxwellDomain T,
      maxwellStandingWaveSol ε₀ μ₀ T (7, 7) q₁ ≠ maxwellStandingWaveSol ε₀ μ₀ T (7, 7) q₂) ∧
      (∀ q : ℝ × ℝ × ℝ,
        maxwellTEResidual ε₀ 7 μ₀ 7 (fun _ ↦ 0) (maxwellStandingWave ε₀ μ₀ 7 7) q = 0 ∧
          maxwellPECBoundaryResidual (maxwellStandingWave ε₀ μ₀ 7 7) q = 0) := by
  refine ⟨?_, fun q ↦ ⟨maxwellTEResidual_maxwellStandingWave hε₀ hμ₀ (by norm_num) (by norm_num) q,
    maxwellPECBoundaryResidual_maxwellStandingWave ε₀ μ₀ 7 7 q⟩⟩
  obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := maxwellStandingWave_nonconstant ε₀ μ₀ 7 7 hT
  exact ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, hne⟩

end MaxwellTE

end Papers.arxiv_2302_08263
