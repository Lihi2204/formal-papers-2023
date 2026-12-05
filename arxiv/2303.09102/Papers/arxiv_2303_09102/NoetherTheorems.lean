module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Dorodnitsyn, R. V. Kozlov, S. V.
   Meleshko, "Symmetries and first integrals for variational ODEs with delay", arXiv:2303.09102
   (v1), https://arxiv.org/abs/2303.09102v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09102.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Noether's Identity, Noether-Type Theorems, and Modified Invariance for Delay ODEs

Formalization of Noether's operator identity for second-order delay ordinary differential equations
(DODEs), the main Noether theorem yielding differential-difference conservation relations, the
translation-invariant special cases with vanishing flux, divergence-invariant extensions,
conversion criteria to homogeneous differential and difference first integrals, conditional first
integrals under difference or differential constraints, and the modified invariance condition with
shifted Lagrangian partials.

## Main declarations

- `differentiableAt_lagPartialV`, `differentiableAt_lagPartialVm`,
  `differentiableAt_noetherDensityC`: local differentiability of Lagrangian velocity partials and
  Noether conserved densities.
- `modifiedLagInvarianceExpr`, `lagInvarianceExpr_add_shiftDiffLag_eq_modified`,
  `modified_noether_identity_jet`: shifted-sum modified invariance expression and its operator
  identity.
- `noether_identity_jet`, `noether_identity_jet_one_sub_shift`, `noether_identity_detailed`,
  `noether_identity_curve_jet`, `noether_identity_curve`: Noether's operator identity on jet space
  and along `C²` trajectories.
- `noether_dode_jet`, `main_noether_dode`: Noether's theorem for locally extremal DODEs.
- `noether_indep_u_diff_first_integral_eq`, `noether_indep_u_diff_first_integral`,
  `noether_indep_t_diff_first_integral_eq`, `noether_indep_t_diff_first_integral`: translation
  invariance special cases with `P ≡ 0`.
- `divergence_noether_dode_jet`, `divergence_noether_dode`: divergence-invariant Noether extension.
- `diff_first_integral_of_dd_relation`, `diff_first_integral_on_of_dd_relation`,
  `noether_diff_first_integral_of_shift_eq_totalDerivBar`,
  `noether_diff_first_integral_on_of_shift_eq_totalDerivBar`,
  `divergence_noether_diff_first_integral_eq`, `divergence_noether_diff_first_integral`,
  `diffce_first_integral_of_dd_relation`,
  `noether_diffce_first_integral_of_totalDerivBar_eq_shift`,
  `divergence_noether_diffce_first_integral`: homogeneous differential and difference first
  integrals.
- `shiftDiffLag_noetherFluxP_eq_zero_iff`, `noether_diff_first_integral_of_difference_constraint`,
  `noether_diffce_first_integral_of_differential_constraint`: conditional first integrals under
  difference or differential constraints.
- `modified_noether_diff_first_integral_eq`, `modified_noether_diff_first_integral`,
  `modified_divergence_noether_diff_first_integral_eq`,
  `modified_divergence_noether_diff_first_integral`: differential first integrals from the modified
  invariance condition and its divergence generalization.

## Source correspondence

`arxiv2.tex` (`arXiv:2303.09102v1`):
- , , ,
- , ,
- , ,
- ,
- , ,
  ,
- , ,
  , ,


## Formalization Notes

None for the results formalized in this module.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2303_09102

/-! ### 1. Private jet projections and differentiability helpers -/

private def projLag : DiffIntJet →L[ℝ] LagJet :=
  ContinuousLinearMap.snd ℝ PtJet1 LagJet

private def projLagPlus : DiffIntJet →L[ℝ] LagJet :=
  (ContinuousLinearMap.fst ℝ PtJet1 LagJet).prod
    ((ContinuousLinearMap.fst ℝ PtJet1 PtJet1).comp
      (ContinuousLinearMap.snd ℝ PtJet1 LagJet))

private def projMidPt : DiffIntJet →L[ℝ] PtJet1 :=
  (ContinuousLinearMap.fst ℝ PtJet1 PtJet1).comp
    (ContinuousLinearMap.snd ℝ PtJet1 LagJet)

private def projMidBase : DiffIntJet →L[ℝ] (ℝ × ℝ) :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp projMidPt).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp projMidPt))

private def projMidVel : DiffIntJet →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp projMidPt)

private lemma projLag_apply (r : DiffIntJet) : projLag r = (r.2.1, r.2.2) := by rfl
private lemma projLagPlus_apply (r : DiffIntJet) : projLagPlus r = (r.1, r.2.1) := by rfl
private lemma projMidBase_apply (r : DiffIntJet) : projMidBase r = (r.2.1.1, r.2.1.2.1) := by rfl
private lemma projMidVel_apply (r : DiffIntJet) : projMidVel r = r.2.1.2.2 := by rfl

private lemma differentiableAt_fderiv_apply {L : LagJet → ℝ} {p : LagJet}
    (hL : ContDiffAt ℝ 2 L p) (v : LagJet) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ L y v) p :=
  (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp p
    ((hL.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

/-- Local differentiability of `lagPartialV L` at any point where `L` is twice continuously
differentiable. -/
theorem differentiableAt_lagPartialV {L : LagJet → ℝ} {p : LagJet}
    (hL : ContDiffAt ℝ 2 L p) : DifferentiableAt ℝ (lagPartialV L) p :=
  (differentiableAt_fderiv_apply hL ((0, 0, 1), (0, 0, 0))).congr_of_eventuallyEq
    (((hL.eventually (by norm_num)).mono fun _ hy ↦
      lagPartialV_eq_fderiv (hy.differentiableAt (by norm_num))))

/-- Local differentiability of `lagPartialVm L` at any point where `L` is twice continuously
differentiable. -/
theorem differentiableAt_lagPartialVm {L : LagJet → ℝ} {p : LagJet}
    (hL : ContDiffAt ℝ 2 L p) : DifferentiableAt ℝ (lagPartialVm L) p :=
  (differentiableAt_fderiv_apply hL ((0, 0, 0), (0, 0, 1))).congr_of_eventuallyEq
    (((hL.eventually (by norm_num)).mono fun _ hy ↦
      lagPartialVm_eq_fderiv (hy.differentiableAt (by norm_num))))

/-- Local differentiability of the combined momentum `∂L/∂u̇ + ∂L⁺/∂u̇` on `DiffIntJet`. -/
theorem differentiableAt_combinedMomentum {L : LagJet → ℝ} {r : DiffIntJet}
    (hL : ContDiffAt ℝ 2 L (r.2.1, r.2.2))
    (hLp : ContDiffAt ℝ 2 L (r.1, r.2.1)) :
    DifferentiableAt ℝ
      (fun w : DiffIntJet ↦ lagPartialV L (w.2.1, w.2.2) + lagPartialVm L (w.1, w.2.1)) r := by
  have h1 : DifferentiableAt ℝ (fun w : DiffIntJet ↦ lagPartialV L (w.2.1, w.2.2)) r :=
    (differentiableAt_lagPartialV hL).comp r projLag.differentiableAt
  have h2 : DifferentiableAt ℝ (fun w : DiffIntJet ↦ lagPartialVm L (w.1, w.2.1)) r :=
    (differentiableAt_lagPartialVm hLp).comp r projLagPlus.differentiableAt
  exact h1.fun_add h2

/-- Local differentiability of the Noether density `C` on `DiffIntJet`. -/
theorem differentiableAt_noetherDensityC {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    {r : DiffIntJet}
    (hL : ContDiffAt ℝ 2 L (r.2.1, r.2.2))
    (hLp : ContDiffAt ℝ 2 L (r.1, r.2.1))
    (hξ : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ xiCoeff X s.1 s.2) (r.2.1.1, r.2.1.2.1))
    (hη : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (r.2.1.1, r.2.1.2.1)) :
    DifferentiableAt ℝ (noetherDensityC X L) r := by
  have hxi : DifferentiableAt ℝ (fun w : DiffIntJet ↦ xiCoeff X w.2.1.1 w.2.1.2.1) r := by
    simpa [Function.comp_def, projMidBase_apply] using hξ.comp r projMidBase.differentiableAt
  have heta : DifferentiableAt ℝ (fun w : DiffIntJet ↦ etaCoeff X w.2.1.1 w.2.1.2.1) r := by
    simpa [Function.comp_def, projMidBase_apply] using hη.comp r projMidBase.differentiableAt
  have hvel : DifferentiableAt ℝ (fun w : DiffIntJet ↦ w.2.1.2.2) r :=
    projMidVel.differentiableAt
  have hLf : DifferentiableAt ℝ (fun w : DiffIntJet ↦ L (w.2.1, w.2.2)) r :=
    (hL.differentiableAt (by norm_num)).comp r projLag.differentiableAt
  have hM : DifferentiableAt ℝ
      (fun w : DiffIntJet ↦ lagPartialV L (w.2.1, w.2.2) + lagPartialVm L (w.1, w.2.1)) r :=
    differentiableAt_combinedMomentum hL hLp
  have hfun : noetherDensityC X L = fun w : DiffIntJet ↦
      xiCoeff X w.2.1.1 w.2.1.2.1 * L (w.2.1, w.2.2) +
        (etaCoeff X w.2.1.1 w.2.1.2.1 - w.2.1.2.2 * xiCoeff X w.2.1.1 w.2.1.2.1) *
          (lagPartialV L (w.2.1, w.2.2) + lagPartialVm L (w.1, w.2.1)) :=
    funext fun w ↦ noetherDensityC_def X L w
  rw [hfun]
  exact (hxi.fun_mul hLf).fun_add ((heta.fun_sub (hvel.fun_mul hxi)).fun_mul hM)

private lemma shiftDiffLag_dodeToDiffInt_eq_shiftDiff2 (P : LagJet → ℝ) (z : DODEJet) :
    shiftDiffLag P (dodeToDiffInt z) =
      shiftDiff2 (fun w : DiffceIntJet ↦ P (ptJet2To1 w.1, ptJet2To1 w.2)) z := by
  rw [shiftDiffLag_def, shiftDiff2_def, dodeToDiffInt_def]

/-- On an open preconnected time set `S`, vanishing of `D̄(I)` on `C²` solutions of `Δ = 0` implies
that `I` is constant along every `C²` solution, assuming differentiability of `I` only along
solutions. -/
theorem isDifferentialFirstIntegralOn_of_totalDerivBar_eq_zero_on_sol {Δ : DODEJet → ℝ}
    {τ : ℝ} {S : Set ℝ} (hS_open : IsOpen S) (hS_conn : IsPreconnected S) {I : DiffIntJet → ℝ}
    (hI_diff : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      DifferentiableAt ℝ I (curveDiffIntJet u τ t))
    (hD : SatisfiesDiffFirstIntegralEqOn Δ τ S I) :
    IsDifferentialFirstIntegralOn Δ τ S I := by
  rw [isDifferentialFirstIntegralOn_def]
  intro u hu hsol t₁ t₂ ht₁ ht₂
  have h0 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have h1 : Differentiable ℝ (deriv u) := hu.differentiable_deriv_two
  have hd : ∀ t ∈ S, HasDerivAt (fun s ↦ I (curveDiffIntJet u τ s)) 0 t := by
    intro t ht
    have hDt : totalDerivBar I (curveDODEJet u τ t) = 0 := by
      rw [satisfiesDiffFirstIntegralEqOn_def] at hD
      exact hD hu hsol t ht
    rw [← hDt]
    exact hasDerivAt_curveDiffIntJet_comp (h0 (t + τ)) (h1 (t + τ)) (h0 t) (h1 t)
      (h0 (t - τ)) (h1 (t - τ)) (hI_diff hu hsol t ht)
  exact hS_open.is_const_of_deriv_eq_zero hS_conn
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

/-! ### 2. Modified invariance expression and Noether's operator identity -/

/-- Shifted-sum modified Lagrangian invariance expression
`ξ(∂L/∂t + ∂L⁺/∂t) + η(∂L/∂u + ∂L⁺/∂u) + ζ₁(∂L/∂u̇ + ∂L⁺/∂u̇) + L D_t(ξ)` on `DODEJet`. -/
noncomputable def modifiedLagInvarianceExpr (X : Manifold.PointVectorField 1)
    (L : LagJet → ℝ) (z : DODEJet) : ℝ :=
  xiCoeff X z.2.1.1 z.2.1.2.1 *
    (lagPartialT L (dodeToLag z) + lagPartialTm L (dodeToLagPlus z)) +
  etaCoeff X z.2.1.1 z.2.1.2.1 *
    (lagPartialU L (dodeToLag z) + lagPartialUm L (dodeToLagPlus z)) +
  zeta1 X z.2.1.1 z.2.1.2.1 z.2.1.2.2.1 *
    (lagPartialV L (dodeToLag z) + lagPartialVm L (dodeToLagPlus z)) +
  L (dodeToLag z) *
    totalDerivPt1 (fun s ↦ xiCoeff X s.1 s.2) z.2.1.1 z.2.1.2.1 z.2.1.2.2.1

/-- Definitional unfolding lemma for `modifiedLagInvarianceExpr`. -/
lemma modifiedLagInvarianceExpr_def (X : Manifold.PointVectorField 1) (L : LagJet → ℝ)
    (z : DODEJet) :
    modifiedLagInvarianceExpr X L z =
      xiCoeff X z.2.1.1 z.2.1.2.1 *
        (lagPartialT L (dodeToLag z) + lagPartialTm L (dodeToLagPlus z)) +
      etaCoeff X z.2.1.1 z.2.1.2.1 *
        (lagPartialU L (dodeToLag z) + lagPartialUm L (dodeToLagPlus z)) +
      zeta1 X z.2.1.1 z.2.1.2.1 z.2.1.2.2.1 *
        (lagPartialV L (dodeToLag z) + lagPartialVm L (dodeToLagPlus z)) +
      L (dodeToLag z) *
        totalDerivPt1 (fun s ↦ xiCoeff X s.1 s.2) z.2.1.1 z.2.1.2.1 z.2.1.2.2.1 := by
  rfl

/-- Algebraic identification of the shifted-sum modified invariance expression with
`X(L) + L D_t(ξ) + (S₊ - 1) P`. -/
theorem lagInvarianceExpr_add_shiftDiffLag_eq_modified {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} {z : DODEJet} (hL : DifferentiableAt ℝ L (dodeToLag z)) :
    lagInvarianceExpr X L (dodeToLag z) +
      shiftDiffLag (noetherFluxP X L) (dodeToDiffInt z) =
      modifiedLagInvarianceExpr X L z := by
  rw [lagInvarianceExpr_def, prolongLag_eq_coord X hL, shiftDiffLag_def, noetherFluxP_def,
    noetherFluxP_def, modifiedLagInvarianceExpr_def, dodeToDiffInt_def, dodeToLag_def,
    dodeToLagPlus_def, ptJet2To1_def, ptJet2To1_def, ptJet2To1_def]
  ring

/-- Equivalent `(1 - S₊) P` presentation of the algebraic identification for the modified
invariance expression: `X(L) + L D_t(ξ) - (1 - S₊) P = modifiedLagInvarianceExpr X L z`. -/
theorem lagInvarianceExpr_sub_one_sub_shift_eq_modified {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} {z : DODEJet} (hL : DifferentiableAt ℝ L (dodeToLag z)) :
    lagInvarianceExpr X L (dodeToLag z) -
      (noetherFluxP X L (dodeToLag z) - noetherFluxP X L (dodeToLagPlus z)) =
      modifiedLagInvarianceExpr X L z := by
  have h := lagInvarianceExpr_add_shiftDiffLag_eq_modified (X := X) hL
  rw [shiftDiffLag_def, dodeToDiffInt_def] at h
  rw [← dodeToLagPlus_def, ← dodeToLag_def] at h
  linarith

/-- Shifted-sum Noether operator identity relating `modifiedLagInvarianceExpr` directly to the
locally extremal operator and the total derivative of `noetherDensityC`. -/
theorem modified_noether_identity_jet {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    {z : DODEJet}
    (hL : ContDiffAt ℝ 2 L (dodeToLag z))
    (hLp : ContDiffAt ℝ 2 L (dodeToLagPlus z))
    (hξ : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ xiCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1))
    (hη : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1)) :
    modifiedLagInvarianceExpr X L z =
      locallyExtremalExpr X L z + totalDerivBar (noetherDensityC X L) z := by
  let r₀ : DiffIntJet := dodeToDiffInt z
  let M : DiffIntJet → ℝ :=
    fun r ↦ lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)
  let fξ : ℝ × ℝ → ℝ := fun s ↦ xiCoeff X s.1 s.2
  let fη : ℝ × ℝ → ℝ := fun s ↦ etaCoeff X s.1 s.2
  have hrlag : projLag r₀ = dodeToLag z := by
    simp [r₀, projLag_apply, dodeToDiffInt_def, dodeToLag_def]
  have hrbase : projMidBase r₀ = (z.2.1.1, z.2.1.2.1) := by
    simp [r₀, projMidBase_apply, dodeToDiffInt_def, ptJet2To1_def]
  have hr1 : r₀.2.1.1 = z.2.1.1 := by simp [r₀, dodeToDiffInt_def, ptJet2To1_def]
  have hr2 : r₀.2.1.2.1 = z.2.1.2.1 := by simp [r₀, dodeToDiffInt_def, ptJet2To1_def]
  have hr3 : r₀.2.1.2.2 = z.2.1.2.2.1 := by simp [r₀, dodeToDiffInt_def, ptJet2To1_def]
  have hL_at : ContDiffAt ℝ 2 L (r₀.2.1, r₀.2.2) := by
    simpa [r₀, dodeToDiffInt_def, dodeToLag_def] using hL
  have hLp_at : ContDiffAt ℝ 2 L (r₀.1, r₀.2.1) := by
    simpa [r₀, dodeToDiffInt_def, dodeToLagPlus_def] using hLp
  have hfL : HasFDerivAt (fun r : DiffIntJet ↦ L (r.2.1, r.2.2))
      ((fderiv ℝ L (dodeToLag z)).comp projLag) r₀ := by
    have hL' : HasFDerivAt L (fderiv ℝ L (dodeToLag z)) (projLag r₀) := by
      rw [hrlag]; exact (hL.differentiableAt (by norm_num)).hasFDerivAt
    simpa [Function.comp_def, projLag_apply] using hL'.comp r₀ projLag.hasFDerivAt
  have hfM : HasFDerivAt M (fderiv ℝ M r₀) r₀ :=
    (differentiableAt_combinedMomentum hL_at hLp_at).hasFDerivAt
  have hfvel : HasFDerivAt (fun r : DiffIntJet ↦ r.2.1.2.2) projMidVel r₀ := projMidVel.hasFDerivAt
  have hfxi : HasFDerivAt (fun r : DiffIntJet ↦ fξ (r.2.1.1, r.2.1.2.1))
      ((fderiv ℝ fξ (z.2.1.1, z.2.1.2.1)).comp projMidBase) r₀ := by
    have hξ' : HasFDerivAt fξ (fderiv ℝ fξ (z.2.1.1, z.2.1.2.1)) (projMidBase r₀) := by
      rw [hrbase]; exact hξ.hasFDerivAt
    simpa [Function.comp_def, projMidBase_apply] using hξ'.comp r₀ projMidBase.hasFDerivAt
  have hfeta : HasFDerivAt (fun r : DiffIntJet ↦ fη (r.2.1.1, r.2.1.2.1))
      ((fderiv ℝ fη (z.2.1.1, z.2.1.2.1)).comp projMidBase) r₀ := by
    have hη' : HasFDerivAt fη (fderiv ℝ fη (z.2.1.1, z.2.1.2.1)) (projMidBase r₀) := by
      rw [hrbase]; exact hη.hasFDerivAt
    simpa [Function.comp_def, projMidBase_apply] using hη'.comp r₀ projMidBase.hasFDerivAt
  have hH_fd := (hfvel.fun_mul hfM).fun_sub hfL
  have hC_fd := (hfxi.fun_mul hfL).fun_add ((hfeta.fun_sub (hfvel.fun_mul hfxi)).fun_mul hfM)
  have hH_bar : totalDerivBar (fun r ↦ r.2.1.2.2 * M r - L (r.2.1, r.2.2)) z =
      z.2.1.2.2.1 * totalDerivBar M z + M r₀ * z.2.1.2.2.2 -
        fderiv ℝ L (dodeToLag z) (dtTangent1 z.2.1, dtTangent1 z.2.2) := by
    rw [totalDerivBar_def, hH_fd.fderiv]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      projLag_apply, projMidVel_apply, hr3]
    have hvv : (dtTangent1 z.2.1).2.2 = z.2.1.2.2.2 := by simp [dtTangent1_def]
    rw [hvv, ← totalDerivBar_def M z]
  have hC_bar : totalDerivBar (noetherDensityC X L) z =
      fξ (z.2.1.1, z.2.1.2.1) *
        fderiv ℝ L (dodeToLag z) (dtTangent1 z.2.1, dtTangent1 z.2.2) +
      L (dodeToLag z) * totalDerivPt1 fξ z.2.1.1 z.2.1.2.1 z.2.1.2.2.1 +
      ((fη (z.2.1.1, z.2.1.2.1) - z.2.1.2.2.1 * fξ (z.2.1.1, z.2.1.2.1)) *
        totalDerivBar M z +
       M r₀ * (totalDerivPt1 fη z.2.1.1 z.2.1.2.1 z.2.1.2.2.1 -
         (z.2.1.2.2.1 * totalDerivPt1 fξ z.2.1.1 z.2.1.2.1 z.2.1.2.2.1 +
          fξ (z.2.1.1, z.2.1.2.1) * z.2.1.2.2.2))) := by
    have hC_fun : noetherDensityC X L = fun r : DiffIntJet ↦
        fξ (r.2.1.1, r.2.1.2.1) * L (r.2.1, r.2.2) +
          (fη (r.2.1.1, r.2.1.2.1) - r.2.1.2.2 * fξ (r.2.1.1, r.2.1.2.1)) * M r :=
      funext fun r ↦ noetherDensityC_def X L r
    rw [totalDerivBar_def, hC_fun, hC_fd.fderiv]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      projLag_apply, projMidBase_apply, projMidVel_apply, hr1, hr2, hr3]
    have hrlag' : (r₀.2.1, r₀.2.2) = dodeToLag z := hrlag
    have hv1 : (dtTangent1 z.2.1).1 = 1 := by simp [dtTangent1_def]
    have hv2 : (dtTangent1 z.2.1).2.1 = z.2.1.2.2.1 := by simp [dtTangent1_def]
    have hv3 : (dtTangent1 z.2.1).2.2 = z.2.1.2.2.2 := by simp [dtTangent1_def]
    rw [hrlag', hv1, hv2, hv3, ← totalDerivPt1_def, ← totalDerivPt1_def, ← totalDerivBar_def M z]
  have hMr₀ : M r₀ = lagPartialV L (dodeToLag z) + lagPartialVm L (dodeToLagPlus z) := by
    simp [M, r₀, dodeToDiffInt_def, dodeToLag_def, dodeToLagPlus_def]
  rw [locallyExtremalExpr_def, horizVarDeriv_def, elsgoltsDeriv_def]
  change modifiedLagInvarianceExpr X L z =
    fξ (z.2.1.1, z.2.1.2.1) *
      (lagPartialT L (dodeToLag z) + lagPartialTm L (dodeToLagPlus z) +
        totalDerivBar (fun r ↦ r.2.1.2.2 * M r - L (r.2.1, r.2.2)) z) +
    fη (z.2.1.1, z.2.1.2.1) *
      (lagPartialU L (dodeToLag z) + lagPartialUm L (dodeToLagPlus z) - totalDerivBar M z) +
    totalDerivBar (noetherDensityC X L) z
  rw [hH_bar, hC_bar, hMr₀, modifiedLagInvarianceExpr_def, zeta1_eq_totalDerivPt1]
  dsimp only [fξ, fη]
  ring

/-- Pointwise Noether operator identity on the 3-point 2-jet space `DODEJet`:
`X(L) + L D_t(ξ) = ξ δL/δt + η δL/δu_{(E)} + D̄(C) - (S₊ - 1) P`. -/
theorem noether_identity_jet {X : Manifold.PointVectorField 1} {L : LagJet → ℝ} {z : DODEJet}
    (hL : ContDiffAt ℝ 2 L (dodeToLag z))
    (hLp : ContDiffAt ℝ 2 L (dodeToLagPlus z))
    (hξ : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ xiCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1))
    (hη : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1)) :
    lagInvarianceExpr X L (dodeToLag z) =
      locallyExtremalExpr X L z +
        totalDerivBar (noetherDensityC X L) z -
        shiftDiffLag (noetherFluxP X L) (dodeToDiffInt z) := by
  have h1 := lagInvarianceExpr_add_shiftDiffLag_eq_modified (X := X)
    (hL.differentiableAt (by norm_num))
  have h2 := modified_noether_identity_jet hL hLp hξ hη
  linarith

/-- Pointwise Noether operator identity written with the explicit `(1 - S₊) P` flux term:
`X(L) + L D_t(ξ) = ξ δL/δt + η δL/δu_{(E)} + D̄(C) + (P - S₊ P)`. -/
theorem noether_identity_jet_one_sub_shift {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    {z : DODEJet}
    (hL : ContDiffAt ℝ 2 L (dodeToLag z))
    (hLp : ContDiffAt ℝ 2 L (dodeToLagPlus z))
    (hξ : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ xiCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1))
    (hη : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1)) :
    lagInvarianceExpr X L (dodeToLag z) =
      locallyExtremalExpr X L z +
        totalDerivBar (noetherDensityC X L) z +
        (noetherFluxP X L (dodeToLag z) - noetherFluxP X L (dodeToLagPlus z)) := by
  have h := noether_identity_jet hL hLp hξ hη
  rw [shiftDiffLag_def, dodeToDiffInt_def] at h
  rw [← dodeToLagPlus_def, ← dodeToLag_def] at h
  linarith

/-- Detailed coordinate expansion of Noether's operator identity on `DODEJet`. -/
theorem noether_identity_detailed {X : Manifold.PointVectorField 1} {L : LagJet → ℝ} {z : DODEJet}
    (hL : ContDiffAt ℝ 2 L (dodeToLag z))
    (hLp : ContDiffAt ℝ 2 L (dodeToLagPlus z))
    (hξ : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ xiCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1))
    (hη : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1)) :
    let p := dodeToLag z
    let pp := dodeToLagPlus z
    let q := z.2.1
    let qm := z.2.2
    let Dξ := totalDerivPt1 (fun s ↦ xiCoeff X s.1 s.2)
    let Dη := totalDerivPt1 (fun s ↦ etaCoeff X s.1 s.2)
    xiCoeff X q.1 q.2.1 * lagPartialT L p +
      xiCoeff X qm.1 qm.2.1 * lagPartialTm L p +
      etaCoeff X q.1 q.2.1 * lagPartialU L p +
      etaCoeff X qm.1 qm.2.1 * lagPartialUm L p +
      (Dη q.1 q.2.1 q.2.2.1 - q.2.2.1 * Dξ q.1 q.2.1 q.2.2.1) * lagPartialV L p +
      (Dη qm.1 qm.2.1 qm.2.2.1 - qm.2.2.1 * Dξ qm.1 qm.2.1 qm.2.2.1) * lagPartialVm L p +
      L p * Dξ q.1 q.2.1 q.2.2.1 =
    xiCoeff X q.1 q.2.1 *
        (lagPartialT L p + lagPartialTm L pp +
          totalDerivBar (fun r ↦
            r.2.1.2.2 * lagPartialV L (r.2.1, r.2.2) +
              r.2.1.2.2 * lagPartialVm L (r.1, r.2.1) - L (r.2.1, r.2.2)) z) +
      etaCoeff X q.1 q.2.1 *
        (lagPartialU L p + lagPartialUm L pp -
          totalDerivBar (fun r ↦
            lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) z) +
      totalDerivBar (fun r ↦
        xiCoeff X r.2.1.1 r.2.1.2.1 * L (r.2.1, r.2.2) +
          (etaCoeff X r.2.1.1 r.2.1.2.1 - r.2.1.2.2 * xiCoeff X r.2.1.1 r.2.1.2.1) *
            (lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1))) z +
      ((xiCoeff X qm.1 qm.2.1 * lagPartialTm L p +
        etaCoeff X qm.1 qm.2.1 * lagPartialUm L p +
        (Dη qm.1 qm.2.1 qm.2.2.1 - qm.2.2.1 * Dξ qm.1 qm.2.1 qm.2.2.1) * lagPartialVm L p) -
       (xiCoeff X q.1 q.2.1 * lagPartialTm L pp +
        etaCoeff X q.1 q.2.1 * lagPartialUm L pp +
        (Dη q.1 q.2.1 q.2.2.1 - q.2.2.1 * Dξ q.1 q.2.1 q.2.2.1) * lagPartialVm L pp)) := by
  have h := noether_identity_jet_one_sub_shift hL hLp hξ hη
  have hfunH : (fun r : DiffIntJet ↦
      r.2.1.2.2 * (lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) -
        L (r.2.1, r.2.2)) =
      fun r : DiffIntJet ↦
        r.2.1.2.2 * lagPartialV L (r.2.1, r.2.2) +
          r.2.1.2.2 * lagPartialVm L (r.1, r.2.1) - L (r.2.1, r.2.2) :=
    funext fun r ↦ by ring
  have hfunC : noetherDensityC X L = fun r : DiffIntJet ↦
      xiCoeff X r.2.1.1 r.2.1.2.1 * L (r.2.1, r.2.2) +
        (etaCoeff X r.2.1.1 r.2.1.2.1 - r.2.1.2.2 * xiCoeff X r.2.1.1 r.2.1.2.1) *
          (lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) :=
    funext fun r ↦ noetherDensityC_def X L r
  rw [lagInvarianceExpr_def, prolongLag_eq_coord X (hL.differentiableAt (by norm_num)),
    locallyExtremalExpr_def, horizVarDeriv_def, elsgoltsDeriv_def, hfunH, hfunC,
    noetherFluxP_def, noetherFluxP_def] at h
  dsimp only
  simp only [dodeToLag_def, dodeToLagPlus_def, ptJet2To1_def, zeta1_eq_totalDerivPt1] at h ⊢
  exact h

/-- Trajectory-jet specialization of Noether's identity along any curve `u : ℝ → ℝ` with constant
delay `τ`. -/
theorem noether_identity_curve_jet {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    {u : ℝ → ℝ} {τ t : ℝ}
    (hL : ContDiffAt ℝ 2 L (curveLagJet u τ t))
    (hLp : ContDiffAt ℝ 2 L (curveLagJet u τ (t + τ)))
    (hξ : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ xiCoeff X s.1 s.2) (t, u t))
    (hη : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (t, u t)) :
    lagInvarianceExpr X L (curveLagJet u τ t) =
      locallyExtremalExpr X L (curveDODEJet u τ t) +
        totalDerivBar (noetherDensityC X L) (curveDODEJet u τ t) -
        (noetherFluxP X L (curveLagJet u τ (t + τ)) - noetherFluxP X L (curveLagJet u τ t)) := by
  have h := noether_identity_jet (z := curveDODEJet u τ t)
    (by simpa using hL) (by simpa using hLp)
    (by simpa [curveDODEJet_def, curveJet2_def] using hξ)
    (by simpa [curveDODEJet_def, curveJet2_def] using hη)
  simpa using h

/-- Trajectory form of Noether's identity along any `C²` curve `u : ℝ → ℝ` with constant delay
`τ`, identifying `D̄(C)` with the ordinary time derivative `d/dt (C ∘ j¹u)`. -/
theorem noether_identity_curve {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    {u : ℝ → ℝ} {τ t : ℝ} (hu : ContDiff ℝ 2 u)
    (hL : ContDiffAt ℝ 2 L (curveLagJet u τ t))
    (hLp : ContDiffAt ℝ 2 L (curveLagJet u τ (t + τ)))
    (hξ : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ xiCoeff X s.1 s.2) (t, u t))
    (hη : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (t, u t)) :
    lagInvarianceExpr X L (curveLagJet u τ t) =
      locallyExtremalExpr X L (curveDODEJet u τ t) +
        deriv (fun s ↦ noetherDensityC X L (curveDiffIntJet u τ s)) t -
        (noetherFluxP X L (curveLagJet u τ (t + τ)) - noetherFluxP X L (curveLagJet u τ t)) := by
  have h0 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have h1 : Differentiable ℝ (deriv u) := hu.differentiable_deriv_two
  have hC_diff : DifferentiableAt ℝ (noetherDensityC X L) (curveDiffIntJet u τ t) :=
    differentiableAt_noetherDensityC
      (by simpa [curveDiffIntJet_def, curveLagJet_def] using hL)
      (by simpa [curveDiffIntJet_def, curveLagJet_def] using hLp)
      (by simpa [curveDiffIntJet_def, curveJet1_def] using hξ)
      (by simpa [curveDiffIntJet_def, curveJet1_def] using hη)
  have hder : deriv (fun s ↦ noetherDensityC X L (curveDiffIntJet u τ s)) t =
      totalDerivBar (noetherDensityC X L) (curveDODEJet u τ t) :=
    (hasDerivAt_curveDiffIntJet_comp (h0 (t + τ)) (h1 (t + τ)) (h0 t) (h1 t)
      (h0 (t - τ)) (h1 (t - τ)) hC_diff).deriv
  rw [hder]
  exact noether_identity_curve_jet hL hLp hξ hη

/-! ### 3. Version of Noether's theorem for DODEs and vanishing-flux examples -/

/-- Jet-level Noether theorem for DODEs: on any jet point where both Lagrangian invariance and
the locally extremal equation vanish, `D̄(C) = (S₊ - 1) P`. -/
theorem noether_dode_jet {X : Manifold.PointVectorField 1} {L : LagJet → ℝ} {z : DODEJet}
    (hL : ContDiffAt ℝ 2 L (dodeToLag z))
    (hLp : ContDiffAt ℝ 2 L (dodeToLagPlus z))
    (hξ : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ xiCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1))
    (hη : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1))
    (hinv : lagInvarianceExpr X L (dodeToLag z) = 0)
    (hext : locallyExtremalExpr X L z = 0) :
    totalDerivBar (noetherDensityC X L) z =
      shiftDiffLag (noetherFluxP X L) (dodeToDiffInt z) := by
  have h := noether_identity_jet hL hLp hξ hη
  linarith

/-- Trajectory version of Noether's theorem for DODEs: invariance of the delay functional along a
`C²` solution of the locally extremal equation yields the differential-difference relation
`D̄(C) = (S₊ - 1) P` and its ordinary time-derivative form at every `t ∈ S`. -/
theorem main_noether_dode {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    {τ : ℝ} {S : Set ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hsol : IsDODESolutionOn (locallyExtremalExpr X L) τ S u)
    (hinv : ∀ t ∈ S, lagInvarianceExpr X L (curveLagJet u τ t) = 0)
    (hL : ∀ t ∈ S, ContDiffAt ℝ 2 L (curveLagJet u τ t))
    (hLp : ∀ t ∈ S, ContDiffAt ℝ 2 L (curveLagJet u τ (t + τ)))
    (hξ : ∀ t ∈ S, DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ xiCoeff X s.1 s.2) (t, u t))
    (hη : ∀ t ∈ S, DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (t, u t)) :
    ∀ t ∈ S,
      totalDerivBar (noetherDensityC X L) (curveDODEJet u τ t) =
        shiftDiffLag (noetherFluxP X L) (curveDiffIntJet u τ t) ∧
      deriv (fun s ↦ noetherDensityC X L (curveDiffIntJet u τ s)) t =
        noetherFluxP X L (curveLagJet u τ (t + τ)) - noetherFluxP X L (curveLagJet u τ t) := by
  intro t ht
  have hext : locallyExtremalExpr X L (curveDODEJet u τ t) = 0 :=
    (isDODESolutionOn_iff _ _ _ _).mp hsol t ht
  have h1 := noether_identity_curve_jet (hL t ht) (hLp t ht) (hξ t ht) (hη t ht)
  have h2 := noether_identity_curve hu (hL t ht) (hLp t ht) (hξ t ht) (hη t ht)
  rw [hinv t ht, hext, zero_add] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [shiftDiffLag_curve]
    linarith
  · linarith

section VanishingFluxExamples

private lemma lagPartialU_eq_zero_of_indep_u {L : LagJet → ℝ}
    (hL : ∀ t tm u₁ u₂ um₁ um₂ v vm,
      L ((t, u₁, v), (tm, um₁, vm)) = L ((t, u₂, v), (tm, um₂, vm)))
    (p : LagJet) : lagPartialU L p = 0 := by
  rw [lagPartialU_def]
  have hc : (fun y ↦ L ((p.1.1, y, p.1.2.2), p.2)) =
      fun _ ↦ L ((p.1.1, p.1.2.1, p.1.2.2), p.2) :=
    funext fun y ↦ hL p.1.1 p.2.1 y p.1.2.1 p.2.2.1 p.2.2.1 p.1.2.2 p.2.2.2
  rw [hc, deriv_const]

private lemma lagPartialUm_eq_zero_of_indep_u {L : LagJet → ℝ}
    (hL : ∀ t tm u₁ u₂ um₁ um₂ v vm,
      L ((t, u₁, v), (tm, um₁, vm)) = L ((t, u₂, v), (tm, um₂, vm)))
    (p : LagJet) : lagPartialUm L p = 0 := by
  rw [lagPartialUm_def]
  have hc : (fun y ↦ L (p.1, (p.2.1, y, p.2.2.2))) =
      fun _ ↦ L (p.1, (p.2.1, p.2.2.1, p.2.2.2)) :=
    funext fun y ↦ hL p.1.1 p.2.1 p.1.2.1 p.1.2.1 y p.2.2.1 p.1.2.2 p.2.2.2
  rw [hc, deriv_const]

private lemma lagPartialT_eq_zero_of_indep_t {L : LagJet → ℝ}
    (hL : ∀ t₁ t₂ tm₁ tm₂ u um v vm,
      L ((t₁, u, v), (tm₁, um, vm)) = L ((t₂, u, v), (tm₂, um, vm)))
    (p : LagJet) : lagPartialT L p = 0 := by
  rw [lagPartialT_def]
  have hc : (fun s ↦ L ((s, p.1.2.1, p.1.2.2), p.2)) =
      fun _ ↦ L ((p.1.1, p.1.2.1, p.1.2.2), p.2) :=
    funext fun s ↦ hL s p.1.1 p.2.1 p.2.1 p.1.2.1 p.2.2.1 p.1.2.2 p.2.2.2
  rw [hc, deriv_const]

private lemma lagPartialTm_eq_zero_of_indep_t {L : LagJet → ℝ}
    (hL : ∀ t₁ t₂ tm₁ tm₂ u um v vm,
      L ((t₁, u, v), (tm₁, um, vm)) = L ((t₂, u, v), (tm₂, um, vm)))
    (p : LagJet) : lagPartialTm L p = 0 := by
  rw [lagPartialTm_def]
  have hc : (fun s ↦ L (p.1, (s, p.2.2.1, p.2.2.2))) =
      fun _ ↦ L (p.1, (p.2.1, p.2.2.1, p.2.2.2)) :=
    funext fun s ↦ hL p.1.1 p.1.1 s p.2.1 p.1.2.1 p.2.2.1 p.1.2.2 p.2.2.2
  rw [hc, deriv_const]

private lemma xiCoeff_coordBasis (t u : ℝ) :
    xiCoeff (Manifold.PointVectorField.coordBasis (0 : Fin 1)) t u = 0 := by
  rw [xiCoeff_def, Manifold.PointVectorField.coordBasis_xi]

private lemma etaCoeff_coordBasis (t u : ℝ) :
    etaCoeff (Manifold.PointVectorField.coordBasis (0 : Fin 1)) t u = 1 := by
  rw [etaCoeff_def, Manifold.PointVectorField.coordBasis_eta, Pi.single_eq_same]

private lemma zeta1_coordBasis (t u v : ℝ) :
    zeta1 (Manifold.PointVectorField.coordBasis (0 : Fin 1)) t u v = 0 := by
  rw [zeta1_eq_totalDerivPt1]
  simp only [etaCoeff_coordBasis, xiCoeff_coordBasis, totalDerivPt1_const, mul_zero, sub_self]

private lemma xiCoeff_paramTrans (t u : ℝ) :
    xiCoeff (Manifold.PointVectorField.paramTrans 1) t u = 1 := by
  rw [xiCoeff_def, Manifold.PointVectorField.paramTrans_xi]

private lemma etaCoeff_paramTrans (t u : ℝ) :
    etaCoeff (Manifold.PointVectorField.paramTrans 1) t u = 0 := by
  rw [etaCoeff_def, Manifold.PointVectorField.paramTrans_eta]
  rfl

private lemma zeta1_paramTrans (t u v : ℝ) :
    zeta1 (Manifold.PointVectorField.paramTrans 1) t u v = 0 := by
  rw [zeta1_eq_totalDerivPt1]
  simp only [etaCoeff_paramTrans, xiCoeff_paramTrans, totalDerivPt1_const, mul_zero, sub_self]

/-- Dependent-variable translation invariance for a delay Lagrangian independent of `u` and `u⁻`:
vanishing invariance expression, vanishing flux `P ≡ 0`, locally extremal operator equal to the
Elsgolts derivative, and density `C = ∂L/∂u̇ + ∂L⁺/∂u̇`. -/
theorem noether_data_indep_u {L : LagJet → ℝ}
    (hL : ∀ t tm u₁ u₂ um₁ um₂ v vm,
      L ((t, u₁, v), (tm, um₁, vm)) = L ((t, u₂, v), (tm, um₂, vm))) :
    let X := Manifold.PointVectorField.coordBasis (0 : Fin 1)
    (∀ p : LagJet, lagInvarianceExpr X L p = 0) ∧
    (∀ p : LagJet, noetherFluxP X L p = 0) ∧
    (∀ z : DODEJet, locallyExtremalExpr X L z = elsgoltsDeriv L z) ∧
    (∀ r : DiffIntJet,
      noetherDensityC X L r = lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) := by
  dsimp only
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun z ↦ ?_, fun r ↦ ?_⟩
  · rw [lagInvarianceExpr_def]
    have hDξ : totalDerivPt1
        (fun s ↦ xiCoeff (Manifold.PointVectorField.coordBasis (0 : Fin 1)) s.1 s.2)
        p.1.1 p.1.2.1 p.1.2.2 = 0 := by
      simp only [xiCoeff_coordBasis, totalDerivPt1_const]
    rw [hDξ, mul_zero, add_zero]
    by_cases hdiff : DifferentiableAt ℝ L p
    · rw [prolongLag_eq_coord _ hdiff, xiCoeff_coordBasis, xiCoeff_coordBasis,
        etaCoeff_coordBasis, etaCoeff_coordBasis, zeta1_coordBasis, zeta1_coordBasis,
        lagPartialU_eq_zero_of_indep_u hL, lagPartialUm_eq_zero_of_indep_u hL]
      ring
    · rw [prolongLag_def, fderiv_zero_of_not_differentiableAt hdiff]
      rfl
  · rw [noetherFluxP_def, xiCoeff_coordBasis, etaCoeff_coordBasis, zeta1_coordBasis,
      lagPartialUm_eq_zero_of_indep_u hL]
    ring
  · rw [locallyExtremalExpr_def, xiCoeff_coordBasis, etaCoeff_coordBasis]
    ring
  · rw [noetherDensityC_def, xiCoeff_coordBasis, etaCoeff_coordBasis]
    ring

/-- Infinitesimal conservation `D̄(∂L/∂u̇ + ∂L⁺/∂u̇) = 0` on solutions of the Elsgolts equation when
`L` is independent of `u` and `u⁻`. -/
theorem noether_indep_u_diff_first_integral_eq {L : LagJet → ℝ} {τ : ℝ} {S : Set ℝ}
    (hL_smooth : ContDiff ℝ 2 L)
    (hL_indep : ∀ t tm u₁ u₂ um₁ um₂ v vm,
      L ((t, u₁, v), (tm, um₁, vm)) = L ((t, u₂, v), (tm, um₂, vm))) :
    SatisfiesDiffFirstIntegralEqOn (elsgoltsDeriv L) τ S
      (fun r ↦ lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) := by
  have ⟨hinv, hP, hext, hC⟩ := noether_data_indep_u hL_indep
  rw [satisfiesDiffFirstIntegralEqOn_def]
  intro u _ hsol t ht
  have hfun : noetherDensityC (Manifold.PointVectorField.coordBasis (0 : Fin 1)) L =
      fun r ↦ lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1) := funext hC
  rw [← hfun]
  have h := noether_dode_jet (X := Manifold.PointVectorField.coordBasis (0 : Fin 1))
    (z := curveDODEJet u τ t) hL_smooth.contDiffAt hL_smooth.contDiffAt
    (by simp only [xiCoeff_coordBasis]; exact differentiableAt_const _)
    (by simp only [etaCoeff_coordBasis]; exact differentiableAt_const _)
    (hinv _)
    (by rw [hext]; exact (isDODESolutionOn_iff _ _ _ _).mp hsol t ht)
  rw [h, shiftDiffLag_def, hP, hP, sub_self]

/-- On an open preconnected time set `S`, `I = ∂L/∂u̇ + ∂L⁺/∂u̇` is a differential first integral of
the Elsgolts equation whenever `L` is `C²` and independent of `u` and `u⁻`. -/
theorem noether_indep_u_diff_first_integral {L : LagJet → ℝ} {τ : ℝ} {S : Set ℝ}
    (hS_open : IsOpen S) (hS_conn : IsPreconnected S)
    (hL_smooth : ContDiff ℝ 2 L)
    (hL_indep : ∀ t tm u₁ u₂ um₁ um₂ v vm,
      L ((t, u₁, v), (tm, um₁, vm)) = L ((t, u₂, v), (tm, um₂, vm))) :
    IsDifferentialFirstIntegralOn (elsgoltsDeriv L) τ S
      (fun r ↦ lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) :=
  isDifferentialFirstIntegralOn_of_totalDerivBar_eq_zero hS_open hS_conn
    (fun _ _ _ _ ↦ differentiableAt_combinedMomentum hL_smooth.contDiffAt hL_smooth.contDiffAt)
    (noether_indep_u_diff_first_integral_eq hL_smooth hL_indep)

/-- Independent-variable translation invariance for an autonomous delay Lagrangian independent of
`t` and `t⁻`: vanishing invariance expression, vanishing flux `P ≡ 0`, locally extremal operator
equal to the horizontally variational derivative, and density `C = L - u̇ ∂L/∂u̇ - u̇ ∂L⁺/∂u̇`. -/
theorem noether_data_indep_t {L : LagJet → ℝ}
    (hL : ∀ t₁ t₂ tm₁ tm₂ u um v vm,
      L ((t₁, u, v), (tm₁, um, vm)) = L ((t₂, u, v), (tm₂, um, vm))) :
    let X := Manifold.PointVectorField.paramTrans 1
    (∀ p : LagJet, lagInvarianceExpr X L p = 0) ∧
    (∀ p : LagJet, noetherFluxP X L p = 0) ∧
    (∀ z : DODEJet, locallyExtremalExpr X L z = horizVarDeriv L z) ∧
    (∀ r : DiffIntJet,
      noetherDensityC X L r =
        L (r.2.1, r.2.2) - r.2.1.2.2 * lagPartialV L (r.2.1, r.2.2) -
          r.2.1.2.2 * lagPartialVm L (r.1, r.2.1)) := by
  dsimp only
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun z ↦ ?_, fun r ↦ ?_⟩
  · rw [lagInvarianceExpr_def]
    have hDξ : totalDerivPt1
        (fun s ↦ xiCoeff (Manifold.PointVectorField.paramTrans 1) s.1 s.2)
        p.1.1 p.1.2.1 p.1.2.2 = 0 := by
      simp only [xiCoeff_paramTrans, totalDerivPt1_const]
    rw [hDξ, mul_zero, add_zero]
    by_cases hdiff : DifferentiableAt ℝ L p
    · rw [prolongLag_eq_coord _ hdiff, xiCoeff_paramTrans, xiCoeff_paramTrans,
        etaCoeff_paramTrans, etaCoeff_paramTrans, zeta1_paramTrans, zeta1_paramTrans,
        lagPartialT_eq_zero_of_indep_t hL, lagPartialTm_eq_zero_of_indep_t hL]
      ring
    · rw [prolongLag_def, fderiv_zero_of_not_differentiableAt hdiff]
      rfl
  · rw [noetherFluxP_def, xiCoeff_paramTrans, etaCoeff_paramTrans, zeta1_paramTrans,
      lagPartialTm_eq_zero_of_indep_t hL]
    ring
  · rw [locallyExtremalExpr_def, xiCoeff_paramTrans, etaCoeff_paramTrans]
    ring
  · rw [noetherDensityC_def, xiCoeff_paramTrans, etaCoeff_paramTrans]
    ring

/-- Infinitesimal conservation `D̄(L - u̇ ∂L/∂u̇ - u̇ ∂L⁺/∂u̇) = 0` on solutions of the horizontally
variational equation when `L` is independent of `t` and `t⁻`. -/
theorem noether_indep_t_diff_first_integral_eq {L : LagJet → ℝ} {τ : ℝ} {S : Set ℝ}
    (hL_smooth : ContDiff ℝ 2 L)
    (hL_indep : ∀ t₁ t₂ tm₁ tm₂ u um v vm,
      L ((t₁, u, v), (tm₁, um, vm)) = L ((t₂, u, v), (tm₂, um, vm))) :
    SatisfiesDiffFirstIntegralEqOn (horizVarDeriv L) τ S
      (fun r ↦ L (r.2.1, r.2.2) - r.2.1.2.2 * lagPartialV L (r.2.1, r.2.2) -
        r.2.1.2.2 * lagPartialVm L (r.1, r.2.1)) := by
  have ⟨hinv, hP, hext, hC⟩ := noether_data_indep_t hL_indep
  rw [satisfiesDiffFirstIntegralEqOn_def]
  intro u _ hsol t ht
  have hfun : noetherDensityC (Manifold.PointVectorField.paramTrans 1) L =
      fun r ↦ L (r.2.1, r.2.2) - r.2.1.2.2 * lagPartialV L (r.2.1, r.2.2) -
        r.2.1.2.2 * lagPartialVm L (r.1, r.2.1) := funext hC
  rw [← hfun]
  have h := noether_dode_jet (X := Manifold.PointVectorField.paramTrans 1)
    (z := curveDODEJet u τ t) hL_smooth.contDiffAt hL_smooth.contDiffAt
    (by simp only [xiCoeff_paramTrans]; exact differentiableAt_const _)
    (by simp only [etaCoeff_paramTrans]; exact differentiableAt_const _)
    (hinv _)
    (by rw [hext]; exact (isDODESolutionOn_iff _ _ _ _).mp hsol t ht)
  rw [h, shiftDiffLag_def, hP, hP, sub_self]

/-- On an open preconnected time set `S`, `I = L - u̇ ∂L/∂u̇ - u̇ ∂L⁺/∂u̇` is a differential first
integral of the horizontally variational equation whenever `L` is `C²` and independent of `t` and
`t⁻`. -/
theorem noether_indep_t_diff_first_integral {L : LagJet → ℝ} {τ : ℝ} {S : Set ℝ}
    (hS_open : IsOpen S) (hS_conn : IsPreconnected S)
    (hL_smooth : ContDiff ℝ 2 L)
    (hL_indep : ∀ t₁ t₂ tm₁ tm₂ u um v vm,
      L ((t₁, u, v), (tm₁, um, vm)) = L ((t₂, u, v), (tm₂, um, vm))) :
    IsDifferentialFirstIntegralOn (horizVarDeriv L) τ S
      (fun r ↦ L (r.2.1, r.2.2) - r.2.1.2.2 * lagPartialV L (r.2.1, r.2.2) -
        r.2.1.2.2 * lagPartialVm L (r.1, r.2.1)) := by
  have ⟨_, _, _, hC⟩ := noether_data_indep_t hL_indep
  have hfun : noetherDensityC (Manifold.PointVectorField.paramTrans 1) L =
      fun r ↦ L (r.2.1, r.2.2) - r.2.1.2.2 * lagPartialV L (r.2.1, r.2.2) -
        r.2.1.2.2 * lagPartialVm L (r.1, r.2.1) := funext hC
  refine isDifferentialFirstIntegralOn_of_totalDerivBar_eq_zero hS_open hS_conn ?_
    (noether_indep_t_diff_first_integral_eq hL_smooth hL_indep)
  intro u _ t _
  rw [← hfun]
  exact differentiableAt_noetherDensityC hL_smooth.contDiffAt hL_smooth.contDiffAt
    (by simp only [xiCoeff_paramTrans]; exact differentiableAt_const _)
    (by simp only [etaCoeff_paramTrans]; exact differentiableAt_const _)

end VanishingFluxExamples

/-! ### 4. Divergence-invariant extension and homogeneous first integrals -/

/-- Jet-level divergence-invariant Noether theorem: if
`X(L) + L D_t(ξ) = D̄(V) + (1 - S₊) W` on a jet point where the locally extremal equation holds,
then `D̄(C - V) = (S₊ - 1)(P - W)`. -/
theorem divergence_noether_dode_jet {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    {V : DiffIntJet → ℝ} {W : DiffceIntJet → ℝ} {z : DODEJet}
    (hL : ContDiffAt ℝ 2 L (dodeToLag z))
    (hLp : ContDiffAt ℝ 2 L (dodeToLagPlus z))
    (hξ : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ xiCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1))
    (hη : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1))
    (hV : DifferentiableAt ℝ V (dodeToDiffInt z))
    (hdiv : lagInvarianceExpr X L (dodeToLag z) = totalDerivBar V z - shiftDiff2 W z)
    (hext : locallyExtremalExpr X L z = 0) :
    totalDerivBar (fun r ↦ noetherDensityC X L r - V r) z =
      shiftDiff2 (fun w ↦ noetherFluxP X L (ptJet2To1 w.1, ptJet2To1 w.2) - W w) z := by
  have hC_diff : DifferentiableAt ℝ (noetherDensityC X L) (dodeToDiffInt z) :=
    differentiableAt_noetherDensityC
      (by simpa [dodeToDiffInt_def, dodeToLag_def] using hL)
      (by simpa [dodeToDiffInt_def, dodeToLagPlus_def] using hLp)
      (by simpa [dodeToDiffInt_def, ptJet2To1_def] using hξ)
      (by simpa [dodeToDiffInt_def, ptJet2To1_def] using hη)
  have hnid := noether_identity_jet hL hLp hξ hη
  rw [totalDerivBar_sub hC_diff hV, shiftDiff2_def]
  have hshift : shiftDiffLag (noetherFluxP X L) (dodeToDiffInt z) - shiftDiff2 W z =
      (noetherFluxP X L (ptJet2To1 z.1, ptJet2To1 z.2.1) - W (z.1, z.2.1)) -
        (noetherFluxP X L (ptJet2To1 z.2.1, ptJet2To1 z.2.2) - W (z.2.1, z.2.2)) := by
    rw [shiftDiffLag_def, shiftDiff2_def, dodeToDiffInt_def]
    ring
  linarith

/-- Trajectory form of the divergence-invariant Noether theorem along a `C²` solution of the
locally extremal equation. -/
theorem divergence_noether_dode {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    {V : DiffIntJet → ℝ} {W : DiffceIntJet → ℝ} {τ : ℝ} {S : Set ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hsol : IsDODESolutionOn (locallyExtremalExpr X L) τ S u)
    (hdiv : ∀ t ∈ S, lagInvarianceExpr X L (curveLagJet u τ t) =
      totalDerivBar V (curveDODEJet u τ t) - shiftDiff2 W (curveDODEJet u τ t))
    (hL : ∀ t ∈ S, ContDiffAt ℝ 2 L (curveLagJet u τ t))
    (hLp : ∀ t ∈ S, ContDiffAt ℝ 2 L (curveLagJet u τ (t + τ)))
    (hξ : ∀ t ∈ S, DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ xiCoeff X s.1 s.2) (t, u t))
    (hη : ∀ t ∈ S, DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (t, u t))
    (hV : ∀ t ∈ S, DifferentiableAt ℝ V (curveDiffIntJet u τ t)) :
    ∀ t ∈ S,
      totalDerivBar (fun r ↦ noetherDensityC X L r - V r) (curveDODEJet u τ t) =
        shiftDiff2 (fun w ↦ noetherFluxP X L (ptJet2To1 w.1, ptJet2To1 w.2) - W w)
          (curveDODEJet u τ t) ∧
      deriv (fun s ↦ noetherDensityC X L (curveDiffIntJet u τ s) - V (curveDiffIntJet u τ s)) t =
        (noetherFluxP X L (curveLagJet u τ (t + τ)) - W (curveDiffceIntJet u τ (t + τ))) -
          (noetherFluxP X L (curveLagJet u τ t) - W (curveDiffceIntJet u τ t)) := by
  have h0 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have h1 : Differentiable ℝ (deriv u) := hu.differentiable_deriv_two
  intro t ht
  have hjet := divergence_noether_dode_jet (z := curveDODEJet u τ t)
    (by simpa using hL t ht) (by simpa using hLp t ht)
    (by simpa [curveDODEJet_def, curveJet2_def] using hξ t ht)
    (by simpa [curveDODEJet_def, curveJet2_def] using hη t ht)
    (by simpa using hV t ht)
    (by simpa using hdiv t ht)
    ((isDODESolutionOn_iff _ _ _ _).mp hsol t ht)
  refine ⟨hjet, ?_⟩
  have hC_diff : DifferentiableAt ℝ (noetherDensityC X L) (curveDiffIntJet u τ t) :=
    differentiableAt_noetherDensityC
      (by simpa [curveDiffIntJet_def, curveLagJet_def] using hL t ht)
      (by simpa [curveDiffIntJet_def, curveLagJet_def] using hLp t ht)
      (by simpa [curveDiffIntJet_def, curveJet1_def] using hξ t ht)
      (by simpa [curveDiffIntJet_def, curveJet1_def] using hη t ht)
  have hder := (hasDerivAt_curveDiffIntJet_comp (h0 (t + τ)) (h1 (t + τ)) (h0 t) (h1 t)
    (h0 (t - τ)) (h1 (t - τ)) (hC_diff.fun_sub (hV t ht))).deriv
  rw [hder, hjet, shiftDiff2_curve]
  simp only [curveDiffceIntJet_def, ptJet2To1_curveJet2, curveLagJet_def]

/-- General conversion of a differential-difference relation `D̄(C₀) = (S₊ - 1) J₀` into an
infinitesimal differential conservation law `D̄(C₀ - V) = 0` whenever `(S₊ - 1) J₀ = D̄(V)` on
solutions of `Δ = 0`. -/
theorem diff_first_integral_of_dd_relation {Δ : DODEJet → ℝ} {C₀ V : DiffIntJet → ℝ}
    {J₀ : DiffceIntJet → ℝ} {τ : ℝ} {S : Set ℝ}
    (hdd : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      totalDerivBar C₀ (curveDODEJet u τ t) = shiftDiff2 J₀ (curveDODEJet u τ t))
    (hconv : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      shiftDiff2 J₀ (curveDODEJet u τ t) = totalDerivBar V (curveDODEJet u τ t))
    (hC₀ : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      DifferentiableAt ℝ C₀ (curveDiffIntJet u τ t))
    (hV : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      DifferentiableAt ℝ V (curveDiffIntJet u τ t)) :
    SatisfiesDiffFirstIntegralEqOn Δ τ S (fun r ↦ C₀ r - V r) := by
  rw [satisfiesDiffFirstIntegralEqOn_def]
  intro u hu hsol t ht
  rw [totalDerivBar_sub (by simpa using hC₀ hu hsol t ht) (by simpa using hV hu hsol t ht),
    hdd hu hsol t ht, hconv hu hsol t ht, sub_self]

/-- On an open preconnected time set `S`, a differential-difference relation
`D̄(C₀) = (S₊ - 1) J₀` together with `(S₊ - 1) J₀ = D̄(V)` yields the differential first integral
`I = C₀ - V`. -/
theorem diff_first_integral_on_of_dd_relation {Δ : DODEJet → ℝ} {C₀ V : DiffIntJet → ℝ}
    {J₀ : DiffceIntJet → ℝ} {τ : ℝ} {S : Set ℝ}
    (hS_open : IsOpen S) (hS_conn : IsPreconnected S)
    (hdd : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      totalDerivBar C₀ (curveDODEJet u τ t) = shiftDiff2 J₀ (curveDODEJet u τ t))
    (hconv : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      shiftDiff2 J₀ (curveDODEJet u τ t) = totalDerivBar V (curveDODEJet u τ t))
    (hC₀ : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      DifferentiableAt ℝ C₀ (curveDiffIntJet u τ t))
    (hV : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      DifferentiableAt ℝ V (curveDiffIntJet u τ t)) :
    IsDifferentialFirstIntegralOn Δ τ S (fun r ↦ C₀ r - V r) :=
  isDifferentialFirstIntegralOn_of_totalDerivBar_eq_zero_on_sol hS_open hS_conn
    (fun _ hu hsol t ht ↦ (hC₀ hu hsol t ht).fun_sub (hV hu hsol t ht))
    (diff_first_integral_of_dd_relation hdd hconv hC₀ hV)

/-- Infinitesimal homogeneous differential first integral `D̄(C - V) = 0` obtained when
`D̄(C) = (S₊ - 1) P` and `(S₊ - 1) P = D̄(V)` on `C²` solutions of `Δ = 0`. -/
theorem noether_diff_first_integral_of_shift_eq_totalDerivBar {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} {Δ : DODEJet → ℝ} {V : DiffIntJet → ℝ} {τ : ℝ} {S : Set ℝ}
    (hdd : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      totalDerivBar (noetherDensityC X L) (curveDODEJet u τ t) =
        shiftDiffLag (noetherFluxP X L) (curveDiffIntJet u τ t))
    (hconv : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      shiftDiffLag (noetherFluxP X L) (curveDiffIntJet u τ t) =
        totalDerivBar V (curveDODEJet u τ t))
    (hC : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      DifferentiableAt ℝ (noetherDensityC X L) (curveDiffIntJet u τ t))
    (hV : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      DifferentiableAt ℝ V (curveDiffIntJet u τ t)) :
    SatisfiesDiffFirstIntegralEqOn Δ τ S (fun r ↦ noetherDensityC X L r - V r) :=
  diff_first_integral_of_dd_relation
    (J₀ := fun w ↦ noetherFluxP X L (ptJet2To1 w.1, ptJet2To1 w.2))
    (fun _ hu hsol t ht ↦ by
      rw [← shiftDiffLag_dodeToDiffInt_eq_shiftDiff2, dodeToDiffInt_curveDODEJet]
      exact hdd hu hsol t ht)
    (fun _ hu hsol t ht ↦ by
      rw [← shiftDiffLag_dodeToDiffInt_eq_shiftDiff2, dodeToDiffInt_curveDODEJet]
      exact hconv hu hsol t ht)
    hC hV

/-- Homogeneous differential first integral `I = C - V` on an open preconnected set `S` when
`D̄(C) = (S₊ - 1) P` and `(S₊ - 1) P = D̄(V)` on `C²` solutions of `Δ = 0`. -/
theorem noether_diff_first_integral_on_of_shift_eq_totalDerivBar {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} {Δ : DODEJet → ℝ} {V : DiffIntJet → ℝ} {τ : ℝ} {S : Set ℝ}
    (hS_open : IsOpen S) (hS_conn : IsPreconnected S)
    (hdd : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      totalDerivBar (noetherDensityC X L) (curveDODEJet u τ t) =
        shiftDiffLag (noetherFluxP X L) (curveDiffIntJet u τ t))
    (hconv : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      shiftDiffLag (noetherFluxP X L) (curveDiffIntJet u τ t) =
        totalDerivBar V (curveDODEJet u τ t))
    (hC : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      DifferentiableAt ℝ (noetherDensityC X L) (curveDiffIntJet u τ t))
    (hV : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      DifferentiableAt ℝ V (curveDiffIntJet u τ t)) :
    IsDifferentialFirstIntegralOn Δ τ S (fun r ↦ noetherDensityC X L r - V r) :=
  isDifferentialFirstIntegralOn_of_totalDerivBar_eq_zero_on_sol hS_open hS_conn
    (fun _ hu hsol t ht ↦ (hC hu hsol t ht).fun_sub (hV hu hsol t ht))
    (noether_diff_first_integral_of_shift_eq_totalDerivBar hdd hconv hC hV)

/-- Divergence-generalized infinitesimal differential first integral `D̄((C - V₀) - V₁) = 0` when
`D̄(C - V₀) = (S₊ - 1)(P - W₀)` and `(S₊ - 1)(P - W₀) = D̄(V₁)` on solutions of `Δ = 0`. -/
theorem divergence_noether_diff_first_integral_eq {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} {Δ : DODEJet → ℝ} {V₀ V₁ : DiffIntJet → ℝ} {W₀ : DiffceIntJet → ℝ}
    {τ : ℝ} {S : Set ℝ}
    (hdd : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      totalDerivBar (fun r ↦ noetherDensityC X L r - V₀ r) (curveDODEJet u τ t) =
        shiftDiff2 (fun w ↦ noetherFluxP X L (ptJet2To1 w.1, ptJet2To1 w.2) - W₀ w)
          (curveDODEJet u τ t))
    (hconv : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      shiftDiff2 (fun w ↦ noetherFluxP X L (ptJet2To1 w.1, ptJet2To1 w.2) - W₀ w)
        (curveDODEJet u τ t) = totalDerivBar V₁ (curveDODEJet u τ t))
    (hCV₀ : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      DifferentiableAt ℝ (fun r ↦ noetherDensityC X L r - V₀ r) (curveDiffIntJet u τ t))
    (hV₁ : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      DifferentiableAt ℝ V₁ (curveDiffIntJet u τ t)) :
    SatisfiesDiffFirstIntegralEqOn Δ τ S
      (fun r ↦ (noetherDensityC X L r - V₀ r) - V₁ r) :=
  diff_first_integral_of_dd_relation hdd hconv hCV₀ hV₁

/-- Divergence-generalized differential first integral `I = (C - V₀) - V₁` on an open preconnected
set `S`. -/
theorem divergence_noether_diff_first_integral {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} {Δ : DODEJet → ℝ} {V₀ V₁ : DiffIntJet → ℝ} {W₀ : DiffceIntJet → ℝ}
    {τ : ℝ} {S : Set ℝ}
    (hS_open : IsOpen S) (hS_conn : IsPreconnected S)
    (hdd : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      totalDerivBar (fun r ↦ noetherDensityC X L r - V₀ r) (curveDODEJet u τ t) =
        shiftDiff2 (fun w ↦ noetherFluxP X L (ptJet2To1 w.1, ptJet2To1 w.2) - W₀ w)
          (curveDODEJet u τ t))
    (hconv : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      shiftDiff2 (fun w ↦ noetherFluxP X L (ptJet2To1 w.1, ptJet2To1 w.2) - W₀ w)
        (curveDODEJet u τ t) = totalDerivBar V₁ (curveDODEJet u τ t))
    (hCV₀ : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      DifferentiableAt ℝ (fun r ↦ noetherDensityC X L r - V₀ r) (curveDiffIntJet u τ t))
    (hV₁ : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      DifferentiableAt ℝ V₁ (curveDiffIntJet u τ t)) :
    IsDifferentialFirstIntegralOn Δ τ S
      (fun r ↦ (noetherDensityC X L r - V₀ r) - V₁ r) :=
  diff_first_integral_on_of_dd_relation hS_open hS_conn hdd hconv hCV₀ hV₁

/-- General conversion of a differential-difference relation `D̄(C₀) = (S₊ - 1) J₀` into a
difference first integral `J = J₀ - W` whenever `D̄(C₀) = (S₊ - 1) W` on solutions of `Δ = 0`. -/
theorem diffce_first_integral_of_dd_relation {Δ : DODEJet → ℝ} {C₀ : DiffIntJet → ℝ}
    {J₀ W : DiffceIntJet → ℝ} {τ : ℝ} {S : Set ℝ}
    (hdd : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      totalDerivBar C₀ (curveDODEJet u τ t) = shiftDiff2 J₀ (curveDODEJet u τ t))
    (hconv : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      totalDerivBar C₀ (curveDODEJet u τ t) = shiftDiff2 W (curveDODEJet u τ t)) :
    IsDifferenceFirstIntegralOn Δ τ S (fun w ↦ J₀ w - W w) := by
  rw [isDifferenceFirstIntegralOn_def]
  intro u hu hsol t ht
  have h1 := hdd hu hsol t ht
  have h2 := hconv hu hsol t ht
  rw [shiftDiff2_def] at h1 h2 ⊢
  linarith

/-- Homogeneous difference first integral `J = P - W` obtained when `D̄(C) = (S₊ - 1) P` and
`D̄(C) = (S₊ - 1) W` on `C²` solutions of `Δ = 0`. -/
theorem noether_diffce_first_integral_of_totalDerivBar_eq_shift {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} {Δ : DODEJet → ℝ} {W : DiffceIntJet → ℝ} {τ : ℝ} {S : Set ℝ}
    (hdd : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      totalDerivBar (noetherDensityC X L) (curveDODEJet u τ t) =
        shiftDiffLag (noetherFluxP X L) (curveDiffIntJet u τ t))
    (hconv : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      totalDerivBar (noetherDensityC X L) (curveDODEJet u τ t) =
        shiftDiff2 W (curveDODEJet u τ t)) :
    IsDifferenceFirstIntegralOn Δ τ S
      (fun w ↦ noetherFluxP X L (ptJet2To1 w.1, ptJet2To1 w.2) - W w) :=
  diffce_first_integral_of_dd_relation
    (J₀ := fun w ↦ noetherFluxP X L (ptJet2To1 w.1, ptJet2To1 w.2))
    (fun _ hu hsol t ht ↦ by
      rw [← shiftDiffLag_dodeToDiffInt_eq_shiftDiff2, dodeToDiffInt_curveDODEJet]
      exact hdd hu hsol t ht)
    hconv

/-- Divergence-generalized difference first integral `J = (P - W₀) - W₁` when
`D̄(C - V₀) = (S₊ - 1)(P - W₀)` and `D̄(C - V₀) = (S₊ - 1) W₁` on solutions of `Δ = 0`. -/
theorem divergence_noether_diffce_first_integral {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} {Δ : DODEJet → ℝ} {V₀ : DiffIntJet → ℝ} {W₀ W₁ : DiffceIntJet → ℝ}
    {τ : ℝ} {S : Set ℝ}
    (hdd : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      totalDerivBar (fun r ↦ noetherDensityC X L r - V₀ r) (curveDODEJet u τ t) =
        shiftDiff2 (fun w ↦ noetherFluxP X L (ptJet2To1 w.1, ptJet2To1 w.2) - W₀ w)
          (curveDODEJet u τ t))
    (hconv : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn Δ τ S u → ∀ t ∈ S,
      totalDerivBar (fun r ↦ noetherDensityC X L r - V₀ r) (curveDODEJet u τ t) =
        shiftDiff2 W₁ (curveDODEJet u τ t)) :
    IsDifferenceFirstIntegralOn Δ τ S
      (fun w ↦ (noetherFluxP X L (ptJet2To1 w.1, ptJet2To1 w.2) - W₀ w) - W₁ w) :=
  diffce_first_integral_of_dd_relation hdd hconv

/-! ### 5. Conditional first integrals under difference or differential constraints -/

/-- Six-term coordinate expansion of the difference constraint `(S₊ - 1) P = 0` on `DiffIntJet`:
`ξ ∂L⁺/∂t + η ∂L⁺/∂u + ζ₁ ∂L⁺/∂u̇ = ξ⁻ ∂L/∂t⁻ + η⁻ ∂L/∂u⁻ + ζ₁⁻ ∂L/∂u̇⁻`. -/
theorem shiftDiffLag_noetherFluxP_eq_zero_iff (X : Manifold.PointVectorField 1) (L : LagJet → ℝ)
    (r : DiffIntJet) :
    shiftDiffLag (noetherFluxP X L) r = 0 ↔
      xiCoeff X r.2.1.1 r.2.1.2.1 * lagPartialTm L (r.1, r.2.1) +
        etaCoeff X r.2.1.1 r.2.1.2.1 * lagPartialUm L (r.1, r.2.1) +
        zeta1 X r.2.1.1 r.2.1.2.1 r.2.1.2.2 * lagPartialVm L (r.1, r.2.1) =
      xiCoeff X r.2.2.1 r.2.2.2.1 * lagPartialTm L (r.2.1, r.2.2) +
        etaCoeff X r.2.2.1 r.2.2.2.1 * lagPartialUm L (r.2.1, r.2.2) +
        zeta1 X r.2.2.1 r.2.2.2.1 r.2.2.2.2 * lagPartialVm L (r.2.1, r.2.2) := by
  rw [shiftDiffLag_def, sub_eq_zero, noetherFluxP_def, noetherFluxP_def]

/-- Conditional differential first integral under the difference constraint `(S₊ - 1) P = 0`:
if `D̄(C) = (S₊ - 1) P` holds on `C²` solutions of the locally extremal equation, then on every
constrained `C²` solution satisfying `(S₊ - 1) P = 0`, we have `D̄(C) = 0` pointwise and `C` is
constant on open preconnected `S`. -/
theorem noether_diff_first_integral_of_difference_constraint {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} {τ : ℝ} {S : Set ℝ} {u : ℝ → ℝ}
    (hS_open : IsOpen S) (hS_conn : IsPreconnected S)
    (hdd : ∀ ⦃v : ℝ → ℝ⦄, ContDiff ℝ 2 v → IsDODESolutionOn (locallyExtremalExpr X L) τ S v →
      ∀ t ∈ S, totalDerivBar (noetherDensityC X L) (curveDODEJet v τ t) =
        shiftDiffLag (noetherFluxP X L) (curveDiffIntJet v τ t))
    (hu : ContDiff ℝ 2 u)
    (hsol : IsDODESolutionOn (locallyExtremalExpr X L) τ S u)
    (hcon : ∀ t ∈ S, shiftDiffLag (noetherFluxP X L) (curveDiffIntJet u τ t) = 0)
    (hC_diff : ∀ t ∈ S, DifferentiableAt ℝ (noetherDensityC X L) (curveDiffIntJet u τ t)) :
    (∀ t ∈ S, totalDerivBar (noetherDensityC X L) (curveDODEJet u τ t) = 0) ∧
      ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ S → t₂ ∈ S →
        noetherDensityC X L (curveDiffIntJet u τ t₁) =
          noetherDensityC X L (curveDiffIntJet u τ t₂) := by
  have hbar : ∀ t ∈ S, totalDerivBar (noetherDensityC X L) (curveDODEJet u τ t) = 0 := by
    intro t ht
    rw [hdd hu hsol t ht, hcon t ht]
  refine ⟨hbar, ?_⟩
  have h0 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have h1 : Differentiable ℝ (deriv u) := hu.differentiable_deriv_two
  have hd : ∀ t ∈ S,
      HasDerivAt (fun s ↦ noetherDensityC X L (curveDiffIntJet u τ s)) 0 t := by
    intro t ht
    rw [← hbar t ht]
    exact hasDerivAt_curveDiffIntJet_comp (h0 (t + τ)) (h1 (t + τ)) (h0 t) (h1 t)
      (h0 (t - τ)) (h1 (t - τ)) (hC_diff t ht)
  intro t₁ t₂ ht₁ ht₂
  exact hS_open.is_const_of_deriv_eq_zero hS_conn
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

/-- Conditional difference first integral under the differential constraint `C = const`:
if `D̄(C) = (S₊ - 1) P` holds on `C²` solutions of the locally extremal equation on an open set `S`,
then on every constrained `C²` solution along which `C` is constant on `S`, the difference relation
`(S₊ - 1) P = 0` holds at every `t ∈ S`. -/
theorem noether_diffce_first_integral_of_differential_constraint {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} {τ : ℝ} {S : Set ℝ} {u : ℝ → ℝ}
    (hS_open : IsOpen S)
    (hdd : ∀ ⦃v : ℝ → ℝ⦄, ContDiff ℝ 2 v → IsDODESolutionOn (locallyExtremalExpr X L) τ S v →
      ∀ t ∈ S, totalDerivBar (noetherDensityC X L) (curveDODEJet v τ t) =
        shiftDiffLag (noetherFluxP X L) (curveDiffIntJet v τ t))
    (hu : ContDiff ℝ 2 u)
    (hsol : IsDODESolutionOn (locallyExtremalExpr X L) τ S u)
    (hcon : ∃ c : ℝ, ∀ t ∈ S, noetherDensityC X L (curveDiffIntJet u τ t) = c)
    (hC_diff : ∀ t ∈ S, DifferentiableAt ℝ (noetherDensityC X L) (curveDiffIntJet u τ t)) :
    ∀ t ∈ S, shiftDiffLag (noetherFluxP X L) (curveDiffIntJet u τ t) = 0 ∧
      noetherFluxP X L (curveLagJet u τ (t + τ)) = noetherFluxP X L (curveLagJet u τ t) := by
  rcases hcon with ⟨c, hc⟩
  have h0 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have h1 : Differentiable ℝ (deriv u) := hu.differentiable_deriv_two
  intro t ht
  have hev : (fun s ↦ noetherDensityC X L (curveDiffIntJet u τ s)) =ᶠ[𝓝 t] fun _ ↦ c :=
    eventually_of_mem (hS_open.mem_nhds ht) hc
  have hd0 : HasDerivAt (fun s ↦ noetherDensityC X L (curveDiffIntJet u τ s)) 0 t :=
    (hasDerivAt_const t c).congr_of_eventuallyEq hev
  have hd1 : HasDerivAt (fun s ↦ noetherDensityC X L (curveDiffIntJet u τ s))
      (totalDerivBar (noetherDensityC X L) (curveDODEJet u τ t)) t :=
    hasDerivAt_curveDiffIntJet_comp (h0 (t + τ)) (h1 (t + τ)) (h0 t) (h1 t)
      (h0 (t - τ)) (h1 (t - τ)) (hC_diff t ht)
  have hbar : totalDerivBar (noetherDensityC X L) (curveDODEJet u τ t) = 0 := hd1.unique hd0
  have hshift : shiftDiffLag (noetherFluxP X L) (curveDiffIntJet u τ t) = 0 := by
    rw [← hdd hu hsol t ht, hbar]
  refine ⟨hshift, ?_⟩
  rw [shiftDiffLag_curve, sub_eq_zero] at hshift
  exact hshift

/-! ### 6. Modified invariance condition and its divergence corollary -/

/-- Infinitesimal conservation `D̄(C - V) = 0` on solutions of the locally extremal equation when
the modified divergence condition `X(L) + L D_t(ξ) - (1 - S₊) P = D̄(V)` holds on solutions. -/
theorem modified_divergence_noether_diff_first_integral_eq {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} {V : DiffIntJet → ℝ} {τ : ℝ} {S : Set ℝ}
    (hmod : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, modifiedLagInvarianceExpr X L (curveDODEJet u τ t) =
        totalDerivBar V (curveDODEJet u τ t))
    (hL : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, ContDiffAt ℝ 2 L (curveLagJet u τ t))
    (hLp : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, ContDiffAt ℝ 2 L (curveLagJet u τ (t + τ)))
    (hξ : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ xiCoeff X s.1 s.2) (t, u t))
    (hη : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (t, u t))
    (hV : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, DifferentiableAt ℝ V (curveDiffIntJet u τ t)) :
    SatisfiesDiffFirstIntegralEqOn (locallyExtremalExpr X L) τ S
      (fun r ↦ noetherDensityC X L r - V r) := by
  rw [satisfiesDiffFirstIntegralEqOn_def]
  intro u hu hsol t ht
  have hid := modified_noether_identity_jet (z := curveDODEJet u τ t)
    (by simpa using hL hu hsol t ht)
    (by simpa using hLp hu hsol t ht)
    (by simpa [curveDODEJet_def, curveJet2_def] using hξ hu hsol t ht)
    (by simpa [curveDODEJet_def, curveJet2_def] using hη hu hsol t ht)
  have hC_diff : DifferentiableAt ℝ (noetherDensityC X L) (curveDiffIntJet u τ t) :=
    differentiableAt_noetherDensityC
      (by simpa [curveDiffIntJet_def, curveLagJet_def] using hL hu hsol t ht)
      (by simpa [curveDiffIntJet_def, curveLagJet_def] using hLp hu hsol t ht)
      (by simpa [curveDiffIntJet_def, curveJet1_def] using hξ hu hsol t ht)
      (by simpa [curveDiffIntJet_def, curveJet1_def] using hη hu hsol t ht)
  have hext : locallyExtremalExpr X L (curveDODEJet u τ t) = 0 :=
    (isDODESolutionOn_iff _ _ _ _).mp hsol t ht
  have hm := hmod hu hsol t ht
  rw [totalDerivBar_sub (by simpa using hC_diff) (by simpa using hV hu hsol t ht)]
  linarith

/-- On an open preconnected time set `S`, the modified divergence invariance condition
`X(L) + L D_t(ξ) - (1 - S₊) P = D̄(V)` yields the differential first integral `I = C - V` on
solutions of the locally extremal equation. -/
theorem modified_divergence_noether_diff_first_integral {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} {V : DiffIntJet → ℝ} {τ : ℝ} {S : Set ℝ}
    (hS_open : IsOpen S) (hS_conn : IsPreconnected S)
    (hmod : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, modifiedLagInvarianceExpr X L (curveDODEJet u τ t) =
        totalDerivBar V (curveDODEJet u τ t))
    (hL : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, ContDiffAt ℝ 2 L (curveLagJet u τ t))
    (hLp : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, ContDiffAt ℝ 2 L (curveLagJet u τ (t + τ)))
    (hξ : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ xiCoeff X s.1 s.2) (t, u t))
    (hη : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (t, u t))
    (hV : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, DifferentiableAt ℝ V (curveDiffIntJet u τ t)) :
    IsDifferentialFirstIntegralOn (locallyExtremalExpr X L) τ S
      (fun r ↦ noetherDensityC X L r - V r) :=
  isDifferentialFirstIntegralOn_of_totalDerivBar_eq_zero_on_sol hS_open hS_conn
    (fun _ hu hsol t ht ↦ (differentiableAt_noetherDensityC
      (by simpa [curveDiffIntJet_def, curveLagJet_def] using hL hu hsol t ht)
      (by simpa [curveDiffIntJet_def, curveLagJet_def] using hLp hu hsol t ht)
      (by simpa [curveDiffIntJet_def, curveJet1_def] using hξ hu hsol t ht)
      (by simpa [curveDiffIntJet_def, curveJet1_def] using hη hu hsol t ht)).fun_sub
      (hV hu hsol t ht))
    (modified_divergence_noether_diff_first_integral_eq hmod hL hLp hξ hη hV)

/-- Infinitesimal conservation `D̄(C) = 0` on solutions of the locally extremal equation when the
modified invariance condition `X(L) + L D_t(ξ) - (1 - S₊) P = 0` holds on solutions. -/
theorem modified_noether_diff_first_integral_eq {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} {τ : ℝ} {S : Set ℝ}
    (hmod : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, modifiedLagInvarianceExpr X L (curveDODEJet u τ t) = 0)
    (hL : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, ContDiffAt ℝ 2 L (curveLagJet u τ t))
    (hLp : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, ContDiffAt ℝ 2 L (curveLagJet u τ (t + τ)))
    (hξ : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ xiCoeff X s.1 s.2) (t, u t))
    (hη : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (t, u t)) :
    SatisfiesDiffFirstIntegralEqOn (locallyExtremalExpr X L) τ S (noetherDensityC X L) := by
  have h := modified_divergence_noether_diff_first_integral_eq (V := fun _ ↦ 0)
    (fun _ hu hsol t ht ↦ by rw [totalDerivBar_const]; exact hmod hu hsol t ht)
    hL hLp hξ hη (fun _ _ _ _ _ ↦ differentiableAt_const 0)
  simpa only [sub_zero] using h

/-- On an open preconnected time set `S`, the modified invariance condition yields the differential
first integral `I = C` on solutions of the locally extremal equation. -/
theorem modified_noether_diff_first_integral {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} {τ : ℝ} {S : Set ℝ}
    (hS_open : IsOpen S) (hS_conn : IsPreconnected S)
    (hmod : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, modifiedLagInvarianceExpr X L (curveDODEJet u τ t) = 0)
    (hL : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, ContDiffAt ℝ 2 L (curveLagJet u τ t))
    (hLp : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, ContDiffAt ℝ 2 L (curveLagJet u τ (t + τ)))
    (hξ : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ xiCoeff X s.1 s.2) (t, u t))
    (hη : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (locallyExtremalExpr X L) τ S u →
      ∀ t ∈ S, DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (t, u t)) :
    IsDifferentialFirstIntegralOn (locallyExtremalExpr X L) τ S (noetherDensityC X L) := by
  have h := modified_divergence_noether_diff_first_integral hS_open hS_conn (V := fun _ ↦ 0)
    (fun _ hu hsol t ht ↦ by rw [totalDerivBar_const]; exact hmod hu hsol t ht)
    hL hLp hξ hη (fun _ _ _ _ _ ↦ differentiableAt_const 0)
  simpa only [sub_zero] using h

end Papers.arxiv_2303_09102
