module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Lee, Yun-Feng Lo, Jen-Ming Wu,
   Min-Hsiu Hsieh, "Characterizing First Arrival Position Channels: Noise Distribution and
   Capacity Analysis", arXiv:2306.08353 (v3), https://arxiv.org/abs/2306.08353. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08353.HelmholtzGreen
public import Papers.arxiv_2306_08353.OpenDomainBVP

import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# 3D Half-Space Poisson–Green Extension and Elliptic PDE Verification (`arXiv:2306.08353v3`)

This module defines the Poisson–Green boundary integral extension `driftDiffusionGreen3DPoissonExt`
and proves `C²` regularity and interior annihilation `isotropicDiffusionOp v σ₀ ϕ = 0` on
`channelHalfSpace 2` (`Appendix0.tex`, lines 243–316) under standard Lean axioms:

- **Boundary extension and kernel formula** (`driftDiffusionGreen3DPoissonExt`,
  `green3DKernelFormula`, `abs_greenNormalDeriv_eq_green3DKernelFormula`,
  `contDiffOn_green3DKernelFormula`),
- **Yukawa radial–vertical PDE verification** (`isotropicDiffusionOp_green3DKernelFormula_eq_zero`),
- **Differentiation under the compactly supported boundary integral**
  (`contDiffOn_and_pde_green3DIntegral`).

Uniform boundedness, boundary continuity, `SolvesEllipticDirichletBVP`, and the end-to-end
instantiation of `fapDensity_eq_abs_greenNormalDeriv` live in
`Papers.arxiv_2306_08353.HalfSpaceGreenBVP`.

## Main declarations

- `Papers.arxiv_2306_08353.driftDiffusionGreen3DPoissonExt`,
  `Papers.arxiv_2306_08353.driftDiffusionGreen3DPoissonExt_def`,
  `Papers.arxiv_2306_08353.green3DKernelFormula`,
  `Papers.arxiv_2306_08353.green3DKernelFormula_apply`,
  `Papers.arxiv_2306_08353.abs_greenNormalDeriv_eq_green3DKernelFormula`,
  `Papers.arxiv_2306_08353.contDiffOn_green3DKernelFormula`,
  `Papers.arxiv_2306_08353.contDiffOn_and_pde_green3DIntegral`

## Source correspondence

- `section3.tex`, lines 231–281; `Appendix0.tex`, lines 246–315 (3D half-space Green's function,
  normal derivative, and 3D FAP density). See `README.md#formalization-notes` §1 for the
  inward-drift requirement `verticalPart v < 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_08353

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti
open scoped BigOperators Gradient RealInnerProductSpace Topology

/-! ### 3D Planar Half-Space Poisson–Green Integral Smoothness and PDE Verification -/

section ConcreteHalfSpace3DPDE

/-- Half-space Dirichlet Poisson-Green extension on `ℝ³` formed by integrating boundary data `g`
against the outward normal derivative of `driftDiffusionGreen3D u` in `channelHalfSpace 2` and
extending by `g` on the complement `{x | verticalPart x ≤ 0}`. -/
def driftDiffusionGreen3DPoissonExt (u : EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if 0 < verticalPart x then
    ∫ yPar : EuclideanSpace ℝ (Fin 2),
      |greenNormalDeriv (driftDiffusionGreen3D u) (fun _ ↦ halfSpaceOutwardNormal 2)
        x (joinAmbient yPar 0)| * g (joinAmbient yPar 0)
  else g x

/-- Definitional unfolding of `driftDiffusionGreen3DPoissonExt`. -/
theorem driftDiffusionGreen3DPoissonExt_def (u : EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    driftDiffusionGreen3DPoissonExt u g x =
      if 0 < verticalPart x then
        ∫ yPar : EuclideanSpace ℝ (Fin 2),
          |greenNormalDeriv (driftDiffusionGreen3D u) (fun _ ↦ halfSpaceOutwardNormal 2)
            x (joinAmbient yPar 0)| * g (joinAmbient yPar 0)
      else g x := by rfl

/-- Explicit 3D half-space drift-diffusion normal-derivative Green kernel formula on
`channelHalfSpace 2 ×ˢ univ`. -/
def green3DKernelFormula (u : EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (verticalPart p.1 / (2 * π)) * Real.exp ⟪u, joinAmbient p.2 0 - p.1⟫_ℝ *
    Real.exp (-‖u‖ * ‖joinAmbient p.2 0 - p.1‖) *
    ((1 + ‖u‖ * ‖joinAmbient p.2 0 - p.1‖) / ‖joinAmbient p.2 0 - p.1‖ ^ 3)

/-- Pointwise unfolding of `green3DKernelFormula`. -/
theorem green3DKernelFormula_apply (u : EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) :
    green3DKernelFormula u p =
      (verticalPart p.1 / (2 * π)) * Real.exp ⟪u, joinAmbient p.2 0 - p.1⟫_ℝ *
        Real.exp (-‖u‖ * ‖joinAmbient p.2 0 - p.1‖) *
        ((1 + ‖u‖ * ‖joinAmbient p.2 0 - p.1‖) / ‖joinAmbient p.2 0 - p.1‖ ^ 3) := by rfl

/-- Identification of `|greenNormalDeriv (driftDiffusionGreen3D u) ...|` with
`green3DKernelFormula u` for `x ∈ channelHalfSpace 2`. -/
theorem abs_greenNormalDeriv_eq_green3DKernelFormula (u : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ channelHalfSpace 2)
    (yPar : EuclideanSpace ℝ (Fin 2)) :
    |greenNormalDeriv (driftDiffusionGreen3D u) (fun _ ↦ halfSpaceOutwardNormal 2)
        x (joinAmbient yPar 0)| = green3DKernelFormula u (x, yPar) := by
  have hx_eq : joinAmbient (parallelPart x) (verticalPart x) = x :=
    joinAmbient_parallelPart_verticalPart x
  have hpos : 0 < verticalPart x := hx
  conv_lhs => rw [← hx_eq]
  rw [abs_greenNormalDeriv_driftDiffusionGreen3D u hpos (parallelPart x) yPar, hx_eq]
  rfl

private lemma norm_joinAmbient_zero_sub_pos_of_mem_halfSpace
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ channelHalfSpace 2)
    (yPar : EuclideanSpace ℝ (Fin 2)) : 0 < ‖joinAmbient yPar 0 - x‖ := by
  have hx_eq := (joinAmbient_parallelPart_verticalPart x).symm
  rw [hx_eq]
  have hsub : joinAmbient yPar 0 - joinAmbient (parallelPart x) (verticalPart x) =
      joinAmbient (yPar - parallelPart x) (-verticalPart x) := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [PiLp.sub_apply]
      simp_rw [← verticalPart_apply, verticalPart_joinAmbient]
      ring
    · rw [PiLp.sub_apply, ← parallelPart_apply, ← parallelPart_apply, ← parallelPart_apply,
        parallelPart_joinAmbient, parallelPart_joinAmbient, parallelPart_joinAmbient]
      rfl
  rw [← sqrt_sq (norm_nonneg _), hsub, norm_sq_joinAmbient, neg_sq]
  have hz : 0 < verticalPart x := hx
  exact sqrt_pos.mpr (by positivity)

/-- Smoothness `C^∞` of `green3DKernelFormula u` on `channelHalfSpace 2 ×ˢ univ`. -/
theorem contDiffOn_green3DKernelFormula (u : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (green3DKernelFormula u)
      (channelHalfSpace 2 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro p hp
  let dMap : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) :=
    (joinAmbientZeroCLM 2).comp (ContinuousLinearMap.snd ℝ _ _) - ContinuousLinearMap.fst ℝ _ _
  have hd_eq (q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) :
      dMap q = joinAmbient q.2 0 - q.1 := by simp [dMap]
  have hr_pos_dMap : 0 < ‖dMap p‖ := by
    rw [hd_eq]; exact norm_joinAmbient_zero_sub_pos_of_mem_halfSpace hp.1 p.2
  have hr_pos : 0 < ‖joinAmbient p.2 0 - p.1‖ :=
    norm_joinAmbient_zero_sub_pos_of_mem_halfSpace hp.1 p.2
  have hd_norm_eq : (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦ ‖dMap q‖) =
      fun q ↦ ‖joinAmbient q.2 0 - q.1‖ := funext fun q ↦ by simp [hd_eq q]
  have hnorm_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q ↦ ‖joinAmbient q.2 0 - q.1‖) p := by
    rw [← hd_norm_eq]
    have hsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun q ↦ ‖dMap q‖ ^ 2) p :=
      (contDiff_norm_sq ℝ).contDiffAt.comp p dMap.contDiff.contDiffAt
    refine ((contDiffAt_sqrt (pow_ne_zero 2 hr_pos_dMap.ne')).comp p hsq).congr_of_eventuallyEq
      ?_
    exact Eventually.of_forall fun q ↦ (sqrt_sq (norm_nonneg _)).symm
  let vCLM : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (verticalPartCLM 2).comp (ContinuousLinearMap.fst ℝ _ _)
  have hv_eq : (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦ verticalPart q.1) =
      vCLM := funext fun q ↦ by simp [vCLM]
  have hv_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q ↦ verticalPart q.1) p :=
    hv_eq ▸ (vCLM.contDiff (n := (⊤ : ℕ∞))).contDiffAt
  have hinner_eq : (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
      ⟪u, joinAmbient q.2 0 - q.1⟫_ℝ) = (innerSL ℝ u).comp dMap :=
    funext fun q ↦ by simp [hd_eq q]
  have hexp1 : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q ↦ Real.exp ⟪u, joinAmbient q.2 0 - q.1⟫_ℝ) p :=
    Real.contDiff_exp.contDiffAt.comp p
      (hinner_eq ▸ ((innerSL ℝ u).comp dMap).contDiff.contDiffAt)
  have hexp2 : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q ↦ Real.exp (-‖u‖ * ‖joinAmbient q.2 0 - q.1‖)) p :=
    Real.contDiff_exp.contDiffAt.comp p (contDiffAt_const.mul hnorm_cd)
  have hquot : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q ↦ (1 + ‖u‖ * ‖joinAmbient q.2 0 - q.1‖) / ‖joinAmbient q.2 0 - q.1‖ ^ 3) p :=
    (contDiffAt_const.add (contDiffAt_const.mul hnorm_cd)).div (hnorm_cd.pow 3)
      (pow_ne_zero 3 hr_pos.ne')
  exact (((hv_cd.div_const (2 * π)).mul hexp1).mul hexp2 |>.mul hquot).contDiffWithinAt

private def yukawaNormalRadial (s r : ℝ) : ℝ :=
  Real.exp (-s * r) * (1 + s * r) / r ^ 3

private lemma hasDerivAt_yukawaNormalRadial (s : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (yukawaNormalRadial s)
      (-(Real.exp (-s * r) * (3 + 3 * s * r + s ^ 2 * r ^ 2)) / r ^ 4) r := by
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-s * t)) (-s * Real.exp (-s * r)) r :=
    ((Real.hasDerivAt_exp (-s * r)).comp r
      ((hasDerivAt_id r).const_mul (-s))).congr_deriv (by ring)
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + s * t) s r := by
    simpa [add_comm] using (((hasDerivAt_id r).const_mul s).add_const 1).congr_deriv (mul_one s)
  have hnum : HasDerivAt (fun t : ℝ ↦ Real.exp (-s * t) * (1 + s * t))
      (-s ^ 2 * r * Real.exp (-s * r)) r :=
    (he.mul hlin).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  refine (hnum.div hden (pow_ne_zero 3 hr.ne')).congr_deriv ?_
  field_simp [hr.ne']; ring

private lemma yukawaNormalRadial_ode (s : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (yukawaNormalRadial s)) r + 4 * deriv (yukawaNormalRadial s) r / r =
      s ^ 2 * yukawaNormalRadial s r := by
  have hev : deriv (yukawaNormalRadial s) =ᶠ[𝓝 r]
      fun t ↦ -(Real.exp (-s * t) * (3 + 3 * s * t + s ^ 2 * t ^ 2)) / t ^ 4 := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht using
      (hasDerivAt_yukawaNormalRadial s ht).deriv
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-s * t)) (-s * Real.exp (-s * r)) r :=
    ((Real.hasDerivAt_exp (-s * r)).comp r
      ((hasDerivAt_id r).const_mul (-s))).congr_deriv (by ring)
  have hpoly : HasDerivAt (fun t : ℝ ↦ 3 + 3 * s * t + s ^ 2 * t ^ 2)
      (3 * s + 2 * s ^ 2 * r) r := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 3 + 3 * s * t) (3 * s) r := by
      simpa [add_comm] using
        (((hasDerivAt_id r).const_mul (3 * s)).add_const 3).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun t : ℝ ↦ s ^ 2 * t ^ 2) (2 * s ^ 2 * r) r :=
      ((hasDerivAt_pow 2 r).const_mul (s ^ 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    exact h1.add h2
  have hnum : HasDerivAt (fun t : ℝ ↦ -(Real.exp (-s * t) * (3 + 3 * s * t + s ^ 2 * t ^ 2)))
      (Real.exp (-s * r) * (s ^ 2 * r + s ^ 3 * r ^ 2)) r :=
    (he.mul hpoly).neg.congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * r ^ 3) r := by
    simpa using hasDerivAt_pow 4 r
  have hquot := hnum.div hden (pow_ne_zero 4 hr.ne')
  change deriv (deriv (yukawaNormalRadial s)) r + 4 * deriv (yukawaNormalRadial s) r / r = _
  rw [hev.deriv_eq]
  change deriv ((fun t : ℝ ↦ -(Real.exp (-s * t) * (3 + 3 * s * t + s ^ 2 * t ^ 2))) /
      fun t : ℝ ↦ t ^ 4) r + 4 * deriv (yukawaNormalRadial s) r / r = _
  rw [hquot.deriv, (hasDerivAt_yukawaNormalRadial s hr).deriv, yukawaNormalRadial]
  field_simp [hr.ne']; ring

private lemma laplacian_vertical_mul_yukawaNormalRadial (s : ℝ)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) :
    Δ (fun z : EuclideanSpace ℝ (Fin 3) ↦ verticalPart z * yukawaNormalRadial s ‖z‖) w =
      s ^ 2 * (verticalPart w * yukawaNormalRadial s ‖w‖) := by
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let H := yukawaNormalRadial s
  have hH_cd : ContDiffAt ℝ 2 H ‖w‖ := by
    dsimp [H, yukawaNormalRadial]
    exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt.mul
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))).div
      (contDiffAt_id.pow 3) (pow_ne_zero 3 hr.ne')
  have hnorm_cd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖) w :=
    ((contDiffAt_sqrt (pow_ne_zero 2 hr.ne') (n := 2)).comp w
      (contDiff_norm_sq ℝ (n := 2)).contDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (sqrt_sq (norm_nonneg z)).symm)
  have hg_cd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 3) ↦ H ‖z‖) w := hH_cd.comp w hnorm_cd
  have hf_cd : ContDiffAt ℝ 2 (verticalPart : EuclideanSpace ℝ (Fin 3) → ℝ) w := by
    rw [← coe_verticalPartCLM 2]
    exact (verticalPartCLM 2).contDiff.contDiffAt
  have hf_lap : Δ (verticalPart : EuclideanSpace ℝ (Fin 3) → ℝ) w = 0 := by
    have hf1 : fderiv ℝ (verticalPart : EuclideanSpace ℝ (Fin 3) → ℝ) = fun _ ↦ verticalPartCLM 2 :=
      funext fun _ ↦ by rw [← coe_verticalPartCLM 2]; exact (verticalPartCLM 2).fderiv
    rw [TauCeti.laplacian_eq_traceL, hf1, fderiv_const_apply, map_zero]
  let e₃ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (Fin.last 2) 1
  have he3_inner (z : EuclideanSpace ℝ (Fin 3)) : ⟪e₃, z⟫_ℝ = verticalPart z := by
    simp [e₃, verticalPart_apply, PiLp.inner_apply, PiLp.single_apply]
  have hf_grad : ∇ (verticalPart : EuclideanSpace ℝ (Fin 3) → ℝ) w = e₃ := by
    have hinner : (verticalPart : EuclideanSpace ℝ (Fin 3) → ℝ) = fun z ↦ ⟪e₃, z⟫_ℝ :=
      funext fun z ↦ (he3_inner z).symm
    rw [hinner]
    exact (hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ e₃).hasFDerivAt).gradient
  have hg_grad : ∇ (fun z : EuclideanSpace ℝ (Fin 3) ↦ H ‖z‖) w =
      (deriv H ‖w‖ / ‖w‖) • w := by
    have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ H ‖z‖)
        ((deriv H ‖w‖ / ‖w‖) • innerSL ℝ w) w :=
      ((hasDerivAt_yukawaNormalRadial s hr |>.congr_deriv
        (hasDerivAt_yukawaNormalRadial s hr).deriv.symm).comp_hasFDerivAt w
        (TauCeti.hasFDerivAt_norm_of_ne hw)).congr_fderiv (by ext z; simp [div_eq_mul_inv]; ring)
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    refine hd.congr_fderiv ?_
    ext z; simp [smul_eq_mul]
  have hinner_e3 : ⟪e₃, (deriv H ‖w‖ / ‖w‖) • w⟫_ℝ =
      verticalPart w * (deriv H ‖w‖ / ‖w‖) := by
    rw [inner_smul_right, he3_inner w, mul_comm]
  rw [hf_cd.laplacian_fun_mul hg_cd, ContDiffAt.laplacian_comp_norm hH_cd hw,
    finrank_euclideanSpace_fin, hf_lap, mul_zero, add_zero, hf_grad, hg_grad, hinner_e3]
  have hode := yukawaNormalRadial_ode s hr
  dsimp only [H] at hode ⊢
  push_cast
  linear_combination verticalPart w * hode

private lemma isotropicDiffusionOp_green3DKernelFormula_eq_zero
    (v : EuclideanSpace ℝ (Fin 3)) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ channelHalfSpace 2)
    (yPar : EuclideanSpace ℝ (Fin 2)) :
    isotropicDiffusionOp v σ₀
      (fun z ↦ green3DKernelFormula (normalizedDrift v σ₀) (z, yPar)) x = 0 := by
  let u := normalizedDrift v σ₀
  let y₀ := joinAmbient yPar 0
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun w ↦ verticalPart w * yukawaNormalRadial ‖u‖ ‖w‖
  have hxy_ne : x - y₀ ≠ 0 := by
    rw [sub_ne_zero]; intro h
    have hv0 : verticalPart x = 0 := by rw [h, verticalPart_joinAmbient]
    have hpos : 0 < verticalPart x := hx
    linarith
  have hcd_F : ContDiffAt ℝ 2 (fun z ↦ green3DKernelFormula u (z, yPar)) x := by
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (green3DKernelFormula u) (x, yPar) :=
      (contDiffOn_green3DKernelFormula u).contDiffAt
        (((isOpen_channelHalfSpace 2).prod isOpen_univ).mem_nhds
          (⟨hx, mem_univ yPar⟩ : (x, yPar) ∈ channelHalfSpace 2 ×ˢ univ))
    exact (h1.of_le (WithTop.coe_le_coe.mpr le_top)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)
  have hgauge := helmholtzOp_driftFactor_mul_eq_isotropicDiffusionOp v hσ₀ hcd_F
  have hprod_eq : (fun z ↦ driftFactor u z * green3DKernelFormula u (z, yPar)) =
      fun z ↦ (Real.exp ⟪u, y₀⟫_ℝ / (2 * π)) • ψ (z + -y₀) := by
    ext z
    dsimp [green3DKernelFormula, ψ, yukawaNormalRadial, y₀]
    have hv_sub : verticalPart (z + -joinAmbient yPar 0) = verticalPart z := by
      rw [verticalPart_apply, PiLp.add_apply, PiLp.neg_apply, ← verticalPart_apply,
        ← verticalPart_apply, verticalPart_joinAmbient, neg_zero, add_zero]
    have hn_sub : ‖z + -joinAmbient yPar 0‖ = ‖joinAmbient yPar 0 - z‖ := by
      rw [← sub_eq_add_neg, norm_sub_rev]
    have hexp : Real.exp ⟪u, z⟫_ℝ * Real.exp ⟪u, joinAmbient yPar 0 - z⟫_ℝ =
        Real.exp ⟪u, joinAmbient yPar 0⟫_ℝ := by
      rw [← Real.exp_add]; congr 1; rw [inner_sub_right]; ring
    rw [driftFactor_apply, hv_sub, hn_sub]
    calc Real.exp ⟪u, z⟫_ℝ * (verticalPart z / (2 * π) * Real.exp ⟪u, joinAmbient yPar 0 - z⟫_ℝ *
          Real.exp (-‖u‖ * ‖joinAmbient yPar 0 - z‖) *
          ((1 + ‖u‖ * ‖joinAmbient yPar 0 - z‖) / ‖joinAmbient yPar 0 - z‖ ^ 3))
        = (Real.exp ⟪u, z⟫_ℝ * Real.exp ⟪u, joinAmbient yPar 0 - z⟫_ℝ) *
            (verticalPart z / (2 * π) * Real.exp (-‖u‖ * ‖joinAmbient yPar 0 - z‖) *
              ((1 + ‖u‖ * ‖joinAmbient yPar 0 - z‖) / ‖joinAmbient yPar 0 - z‖ ^ 3)) := by ring
      _ = Real.exp ⟪u, joinAmbient yPar 0⟫_ℝ / (2 * π) * (verticalPart z *
            (Real.exp (-‖u‖ * ‖joinAmbient yPar 0 - z‖) *
              (1 + ‖u‖ * ‖joinAmbient yPar 0 - z‖) / ‖joinAmbient yPar 0 - z‖ ^ 3)) := by
            rw [hexp]; ring
  have hcd_ψ : ContDiffAt ℝ 2 (fun z ↦ ψ (z + -y₀)) x := by
    have hr : 0 < ‖x - y₀‖ := norm_pos_iff.mpr hxy_ne
    have hH_cd : ContDiffAt ℝ 2 (yukawaNormalRadial ‖u‖) ‖x - y₀‖ :=
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt.mul
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))).div
        (contDiffAt_id.pow 3) (pow_ne_zero 3 hr.ne')
    have hnorm_cd : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖) (x - y₀) :=
      ((contDiffAt_sqrt (pow_ne_zero 2 hr.ne') (n := 2)).comp (x - y₀)
        (contDiff_norm_sq ℝ (n := 2)).contDiffAt).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ (sqrt_sq (norm_nonneg w)).symm)
    have hψ_at : ContDiffAt ℝ 2 ψ (x + -y₀) := by
      rw [← sub_eq_add_neg]
      have hv_cd : ContDiffAt ℝ 2 (verticalPart : EuclideanSpace ℝ (Fin 3) → ℝ) (x - y₀) := by
        rw [← coe_verticalPartCLM 2]
        exact (verticalPartCLM 2).contDiff.contDiffAt
      exact hv_cd.mul (hH_cd.comp (x - y₀) hnorm_cd)
    exact hψ_at.comp x (contDiffAt_id.add contDiffAt_const)
  have hhelm_zero : helmholtzOp ‖u‖ (fun z ↦ driftFactor u z * green3DKernelFormula u (z, yPar)) x =
      0 := by
    rw [hprod_eq, helmholtzOp_apply]
    change Δ ((Real.exp ⟪u, y₀⟫_ℝ / (2 * π)) • fun z ↦ ψ (z + -y₀)) x - _ = 0
    rw [InnerProductSpace.laplacian_smul _ hcd_ψ]
    have htr := congrFun (TauCeti.laplacian_comp_add_right ψ (-y₀)) x
    change _ • Δ (fun y ↦ ψ (y + -y₀)) x - _ = 0
    rw [htr, ← sub_eq_add_neg, laplacian_vertical_mul_yukawaNormalRadial ‖u‖ hxy_ne]
    simp only [ψ, smul_eq_mul]; ring
  rw [hhelm_zero] at hgauge
  exact (mul_eq_zero.mp hgauge.symm).resolve_left
    (mul_ne_zero (div_ne_zero two_ne_zero (pow_ne_zero 2 hσ₀)) (driftFactor_pos u x).ne')

/-- `C²` regularity and interior annihilation `isotropicDiffusionOp v σ₀ ϕ = 0` on
`channelHalfSpace 2` for `ϕ = driftDiffusionGreen3DPoissonExt (normalizedDrift v σ₀) g` with smooth
compactly supported `g ∈ C^∞_c(ℝ³)`. -/
theorem contDiffOn_and_pde_green3DIntegral
    (v : EuclideanSpace ℝ (Fin 3)) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_cs : HasCompactSupport g) :
    ContDiffOn ℝ 2 (driftDiffusionGreen3DPoissonExt (normalizedDrift v σ₀) g)
      (channelHalfSpace 2) ∧
    ∀ x ∈ channelHalfSpace 2,
      isotropicDiffusionOp v σ₀
        (driftDiffusionGreen3DPoissonExt (normalizedDrift v σ₀) g) x = 0 := by
  let u := normalizedDrift v σ₀
  let g₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun yPar ↦ g (joinAmbient yPar 0)
  have hj0_cont : Continuous (fun yPar : EuclideanSpace ℝ (Fin 2) ↦ joinAmbient yPar 0) := by
    rw [← coe_joinAmbientZeroCLM 2]
    exact (joinAmbientZeroCLM 2).continuous
  have hg₀_cont : Continuous g₀ := hg_cd.continuous.comp hj0_cont
  obtain ⟨R₀, hR₀⟩ := hg_cs.isCompact.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 1
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 R
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hg₀_zero_compl : ∀ yPar ∉ B, g₀ yPar = 0 := fun yPar hyPar ↦ by
    by_contra hne
    have hmem := mem_closedBall_zero_iff.mp (hR₀ (subset_tsupport g hne))
    rw [← sqrt_sq (norm_nonneg (joinAmbient yPar 0)), norm_sq_joinAmbient, zero_pow two_ne_zero,
      add_zero, sqrt_sq (norm_nonneg yPar)] at hmem
    exact hyPar (mem_closedBall_zero_iff.mpr (hmem.trans (le_max_left R₀ 1)))
  let α := ↥B
  have : CompactSpace α := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  let μ : Measure α := Measure.comap Subtype.val (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  let g_α : α → ℝ := fun y ↦ g₀ y.1
  have hg_α_int : Integrable g_α μ := by
    change Integrable (g₀ ∘ Subtype.val) (Measure.comap Subtype.val volume)
    rw [← integrableOn_iff_comap_subtypeVal hB_meas]
    exact hg₀_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  set W := channelHalfSpace 2 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2)))
  have hW : IsOpen W := (isOpen_channelHalfSpace 2).prod isOpen_univ
  have hUW : ∀ x ∈ channelHalfSpace 2, ∀ y : α, (x, y.1) ∈ W := fun x hx y ↦ ⟨hx, mem_univ y.1⟩
  let Φ : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ ∫ y : α, g_α y • green3DKernelFormula u (x, y.1) ∂μ
  have hΦ_eq : ∀ x ∈ channelHalfSpace 2,
      driftDiffusionGreen3DPoissonExt u g x = Φ x := fun x hx ↦ by
    have hpos : 0 < verticalPart x := hx
    rw [driftDiffusionGreen3DPoissonExt_def]
    simp only [hpos, ↓reduceIte]
    have hcongr : (fun yPar ↦ |greenNormalDeriv (driftDiffusionGreen3D u)
          (fun _ ↦ halfSpaceOutwardNormal 2) x (joinAmbient yPar 0)| * g (joinAmbient yPar 0)) =
        fun yPar ↦ g₀ yPar • green3DKernelFormula u (x, yPar) := by
      ext yPar
      rw [abs_greenNormalDeriv_eq_green3DKernelFormula u hx yPar, smul_eq_mul, mul_comm]
    rw [hcongr, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun yPar hyPar ↦ by simp [hg₀_zero_compl yPar hyPar]), ← integral_subtype_comap hB_meas]
  have hF_cd := contDiffOn_green3DKernelFormula u
  have hΦ_cd_top : ContDiffOn ℝ (⊤ : ℕ∞) Φ (channelHalfSpace 2) :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn hg_α_int continuous_subtype_val hW hF_cd hUW
  have hext_cd : ContDiffOn ℝ 2 (driftDiffusionGreen3DPoissonExt u g) (channelHalfSpace 2) :=
    (hΦ_cd_top.of_le (by simp)).congr hΦ_eq
  refine ⟨hext_cd, fun x₀ hx₀ ↦ ?_⟩
  have hev_ext : driftDiffusionGreen3DPoissonExt u g =ᶠ[𝓝 x₀] Φ :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨channelHalfSpace 2, (isOpen_channelHalfSpace 2).mem_nhds hx₀, hΦ_eq⟩
  have hlap_congr : Δ (driftDiffusionGreen3DPoissonExt u g) x₀ = Δ Φ x₀ :=
    (InnerProductSpace.laplacian_congr_nhds hev_ext).eq_of_nhds
  have hgrad_congr : ∇ (driftDiffusionGreen3DPoissonExt u g) x₀ = ∇ Φ x₀ :=
    ext_inner_right ℝ fun w ↦ by rw [inner_gradient_left, inner_gradient_left, hev_ext.fderiv_eq]
  rw [isotropicDiffusionOp_apply, hlap_congr, hgrad_congr]
  let D₁ : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
    fun p ↦ fderiv ℝ (fun z ↦ green3DKernelFormula u (z, p.2)) p.1
  have hD₁_cd : ContDiffOn ℝ (⊤ : ℕ∞) D₁ W :=
    ContDiffOn.fderiv_partial_of_isOpen (m := (⊤ : ℕ∞)) (by simpa using hF_cd) hW
  have hfd1_all : ∀ x ∈ channelHalfSpace 2,
      HasFDerivAt Φ (∫ y : α, g_α y • D₁ (x, y.1) ∂μ) x := fun x hx ↦
    TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hg_α_int continuous_subtype_val hW
      (hF_cd.of_le (by simp)) (hUW x hx)
  have hev_fd1 : fderiv ℝ Φ =ᶠ[𝓝 x₀] fun x ↦ ∫ y : α, g_α y • D₁ (x, y.1) ∂μ := by
    filter_upwards [(isOpen_channelHalfSpace 2).mem_nhds hx₀] with x hx using (hfd1_all x hx).fderiv
  have hfd2 : HasFDerivAt (fun x ↦ ∫ y : α, g_α y • D₁ (x, y.1) ∂μ)
      (∫ y : α, g_α y • fderiv ℝ (fun z ↦ D₁ (z, y.1)) x₀ ∂μ) x₀ :=
    TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hg_α_int continuous_subtype_val hW
      (hD₁_cd.of_le (by simp)) (hUW x₀ hx₀)
  have hfd2_eq : fderiv ℝ (fderiv ℝ Φ) x₀ =
      ∫ y : α, g_α y • fderiv ℝ (fun z ↦ D₁ (z, y.1)) x₀ ∂μ :=
    (hfd2.congr_of_eventuallyEq hev_fd1).fderiv
  have hgrad_val : ⟪v, ∇ Φ x₀⟫_ℝ = (fderiv ℝ Φ x₀) v := by
    rw [real_inner_comm, inner_gradient_left]
  let evV : (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hint_D₁ : Integrable (fun y : α ↦ g_α y • D₁ (x₀, y.1)) μ :=
    TauCeti.integrable_smul_of_continuousOn hg_α_int continuous_subtype_val hD₁_cd.continuousOn
      (hUW x₀ hx₀)
  have hD₂_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun z ↦ D₁ (z, p.2)) p.1) W :=
    (ContDiffOn.fderiv_partial_of_isOpen (m := 0)
      (by simpa using (hD₁_cd.of_le (by simp) : ContDiffOn ℝ 1 D₁ W)) hW).continuousOn
  have hD₂_at :
      Integrable (fun y : α ↦ g_α y • fderiv ℝ (fun z ↦ D₁ (z, y.1)) x₀) μ :=
    TauCeti.integrable_smul_of_continuousOn hg_α_int continuous_subtype_val hD₂_cont (hUW x₀ hx₀)
  have hdrift_int : ⟪v, ∇ Φ x₀⟫_ℝ = ∫ y : α, g_α y * ((D₁ (x₀, y.1)) v) ∂μ := by
    rw [hgrad_val, (hfd1_all x₀ hx₀).fderiv]
    change evV (∫ y : α, g_α y • D₁ (x₀, y.1) ∂μ) = _
    rw [← evV.integral_comp_comm hint_D₁]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [evV, map_smul, smul_eq_mul]
  have hlap_int : Δ Φ x₀ =
      ∫ y : α, g_α y * Δ (fun z ↦ green3DKernelFormula u (z, y.1)) x₀ ∂μ := by
    rw [TauCeti.laplacian_eq_traceL, hfd2_eq, ← TauCeti.traceL.integral_comp_comm hD₂_at]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hev_y : fderiv ℝ (fun z ↦ green3DKernelFormula u (z, y.1)) = fun z ↦ D₁ (z, y.1) := rfl
    simp [map_smul, smul_eq_mul, TauCeti.laplacian_eq_traceL, hev_y]
  have hint_d : Integrable (fun y : α ↦ g_α y * ((D₁ (x₀, y.1)) v)) μ := by
    simpa [evV, map_smul, smul_eq_mul] using evV.integrable_comp hint_D₁
  have hint_l : Integrable
      (fun y : α ↦ g_α y * Δ (fun z ↦ green3DKernelFormula u (z, y.1)) x₀) μ := by
    simpa [map_smul, smul_eq_mul, TauCeti.laplacian_eq_traceL] using
      TauCeti.traceL.integrable_comp hD₂_at
  rw [hdrift_int, hlap_int, ← integral_const_mul, ← integral_add (hint_l.const_mul _) hint_d]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
  change (σ₀ ^ 2 / 2) * (g_α y * Δ (fun z ↦ green3DKernelFormula u (z, y.1)) x₀) +
    g_α y * ((D₁ (x₀, y.1)) v) = 0
  have hpde : (σ₀ ^ 2 / 2) * Δ (fun z ↦ green3DKernelFormula u (z, y.1)) x₀ +
      ⟪v, ∇ (fun z ↦ green3DKernelFormula u (z, y.1)) x₀⟫_ℝ = 0 := by
    simpa only [isotropicDiffusionOp_apply] using
      isotropicDiffusionOp_green3DKernelFormula_eq_zero v hσ₀ hx₀ y.1
  have hgy : ⟪v, ∇ (fun z ↦ green3DKernelFormula u (z, y.1)) x₀⟫_ℝ = (D₁ (x₀, y.1)) v := by
    rw [real_inner_comm, inner_gradient_left]
  rw [hgy] at hpde
  linear_combination g_α y * hpde

end ConcreteHalfSpace3DPDE

end Papers.arxiv_2306_08353
end
