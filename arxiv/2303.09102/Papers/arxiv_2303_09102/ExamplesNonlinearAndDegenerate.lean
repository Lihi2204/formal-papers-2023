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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2303_09102.DelayUniformity
public import Papers.arxiv_2303_09102.NoetherTheorems

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Time-Dependent, Nonlinear, and Degenerate Delay Lagrangian Examples

Formalization of three variational delay ODE applications from Dorodnitsyn–Kozlov–Meleshko
(`arXiv:2303.09102v1`) proved under standard Lean axioms: a time-dependent Lagrangian with power-law
delay classification `α ∈ {0, 1}`, a nonlinear `SL(2)`-invariant Lagrangian with conditional
first integrals, and a degenerate first-order Lagrangian with divergence symmetry and difference
first integrals, together with compiling counterexamples and repairs for five source discrepancies.

## Main declarations

- `timeDepLag`, `timeDepLagDom`, `timeDepDODEDom`, `timeDepX1`, `timeDepX2`, `timeDepI1`,
  `timeDepI2`, `preservesUniformDelay_Ioi_timeDepX2_iff`, `elsgoltsDeriv_timeDepLag`,
  `horizVarDeriv_timeDepLag`, `isDifferentialFirstIntegralOn_timeDepI1`,
  `isDifferentialFirstIntegralOn_timeDepI2`, `isDODESymmetryOn_timeDepX1`,
  `isDODESymmetryOn_timeDepX2_zero`, `isDODESymmetryOn_timeDepX2_one`: time-dependent delay
  Lagrangian `(t⁻)^α u̇ u̇⁻`, delay uniformity iff `α ∈ {0, 1}`, conserved densities, and DODE
  symmetries on `0 < t⁺, t, t⁻`.
- `nonlinLag`, `nonlinLagDom`, `nonlinDiffIntDom`, `nonlinDODEDom`, `nonlinX1`–`nonlinX4`,
  `areLinearlyConnectedOn_nonlin`, `elsgoltsDeriv_nonlinLag`, `nonlin_dd_relations_elsgolts`,
  `nonlin_conditional_diff_first_integral`, `nonlinI4`, `horizVarDeriv_nonlinLag`,
  `nonlinI4_const_on_horiz_sol`: nonlinear Lagrangian `u̇ u̇⁻ / (u - u⁻)²`, linearly connected
  `∂_u, u ∂_u, u² ∂_u`, Noether fluxes and conditional integrals, and horizontal invariant `I_4`.
- `degenLag`, `degenLagDom`, `degenDODEDom`, `degenX1`–`degenX4`,
  `elsgoltsDeriv_degenLag_const_delay_iff`, `horizVarDeriv_degenLag_const_delay_iff`,
  `degenI1`, `degenI1Tilde`, `isDifferentialFirstIntegralOn_degenI1`, `degenJ1Repaired`,
  `degenJ1TildeRepaired`, `isDifferenceFirstIntegralOn_degenJ1Repaired`, `degenV2`, `degenW2`,
  `degenX2_dd_relations`, `degenJ3`, `degenJ3Tilde`, `isDifferenceFirstIntegralOn_degenJ3`,
  `locallyExtremalExpr_degenX4_const_delay_iff`, `degenX4_dd_relations`: degenerate Lagrangian
  `(u - u⁻)/(t - t⁻) u̇`, reduced Elsgolts/horizontal equations, difference and differential first
  integrals, divergence identity for `t ∂_u`, and `2t ∂_t + u ∂_u` conservation.

## Source correspondence

`arxiv2.tex` (`arXiv:2303.09102v1`):
- Time-dependent DODE: , , ,
  ,
- Nonlinear DODE: , , ,
  ,
- Degenerate Lagrangian: , ,
  , , , ,


## Formalization Notes

Five discrepancies in `arXiv:2303.09102v1` have compiling counterexamples and proved repairs
(see `README.md#formalization-notes`):
- `noetherDensityC_timeDepX2_ne_timeDepI2`: refutes `C_2 = I_2`; repaired by
  `noetherDensityC_timeDepX2_timeDepLag` (`C_2 = -I_2`) and
  `isDifferentialFirstIntegralOn_timeDepI2`.
- `nonlinPaper_dd_counterexamples`: refutes the factor-of-2 printed fluxes `nonlinP2Paper` and
  `nonlinP3Paper`; repaired by `noetherFluxP_nonlin_elsgolts` and `nonlin_dd_relations_elsgolts`
  (with `shiftDiffLag_nonlinPaper_eq_zero_iff` showing equivalence of zero constraints).
- `noetherDensityC_nonlinX4_ne_nonlinI4`: refutes `C_4 = I_4`; repaired by
  `noetherDensityC_nonlinX4_nonlinLag` (`C_4 = -I_4`) and `nonlinI4_const_on_horiz_sol`.
- `degenHorizEqPaper_counterexample`: refutes the printed `\dot{u} - u^-` numerator in
  `degenHorizEqPaper`; repaired by `horizVarDeriv_degenLag` and
  `horizVarDeriv_degenLag_const_delay_iff` (`u - u⁻`).
- `not_isDifferenceFirstIntegralOn_degenJ1Paper`: refutes `degenJ1Paper` and `degenJ1TildePaper`;
  repaired by `isDifferenceFirstIntegralOn_degenJ1Repaired` for `degenJ1Repaired` and
  `degenJ1TildeRepaired`.
-/

public section
open Filter Topology
open scoped ContDiff
namespace Papers.arxiv_2303_09102

/-! ### 1. Private calculus and projection helpers -/
private lemma hd_lin (a b : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s * b) b 0 := by
  simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
private lemma hd_add1 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 :=
  (hasDerivAt_id' (0 : ℝ)).const_add t
private lemma hd_rpow (a α : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (a + s) ^ α) (α * a ^ (α - 1)) 0 := by
  simpa only [add_zero, Function.comp_def, mul_one] using (Real.hasDerivAt_rpow_const (x := a + 0)
    (p := α) (Or.inl (by simpa using ha))).comp 0 (hd_add1 a)
private lemma fderiv_eq_of_hd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x dx : E} {γ : ℝ → E} {d : ℝ} (hγ0 : γ 0 = x) (hf : DifferentiableAt ℝ f x)
    (hγ : HasDerivAt γ dx 0) (hd : HasDerivAt (fun s ↦ f (γ s)) d 0) : fderiv ℝ f x dx = d := by
  subst hγ0; exact (hf.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).unique hd
private lemma totalDerivPt1_of_hd {A : ℝ × ℝ → ℝ} {t u v d : ℝ} (hA : DifferentiableAt ℝ A (t, u))
    (hd : HasDerivAt (fun s ↦ A (t + s, u + s * v)) d 0) : totalDerivPt1 A t u v = d := by
  rw [totalDerivPt1_def]; exact fderiv_eq_of_hd (by simp) hA ((hd_add1 t).prodMk (hd_lin u v)) hd
private def pt1Tan (q : PtJet2) (s : ℝ) : PtJet1 :=
  (q.1 + s, q.2.1 + s * q.2.2.1, q.2.2.1 + s * q.2.2.2)
private lemma hd_pt1Tan (q : PtJet2) : HasDerivAt (pt1Tan q) (dtTangent1 q) 0 := by
  rw [dtTangent1_def]
  exact (hd_add1 q.1).prodMk ((hd_lin q.2.1 q.2.2.1).prodMk (hd_lin q.2.2.1 q.2.2.2))
private def barCurve (z : DODEJet) (s : ℝ) : DiffIntJet :=
  (pt1Tan z.1 s, pt1Tan z.2.1 s, pt1Tan z.2.2 s)
private lemma totalDerivBar_of_hd {I : DiffIntJet → ℝ} {z : DODEJet} {d : ℝ}
    (hI : DifferentiableAt ℝ I (dodeToDiffInt z))
    (hd : HasDerivAt (fun s ↦ I (barCurve z s)) d 0) : totalDerivBar I z = d := by
  rw [totalDerivBar_def]
  exact fderiv_eq_of_hd (by simp [pt1Tan, dodeToDiffInt_def, ptJet2To1_def]) hI
    ((hd_pt1Tan z.1).prodMk ((hd_pt1Tan z.2.1).prodMk (hd_pt1Tan z.2.2))) hd
private def pt2Lin (q dq : PtJet2) (s : ℝ) : PtJet2 :=
  (q.1 + s * dq.1, q.2.1 + s * dq.2.1, q.2.2.1 + s * dq.2.2.1, q.2.2.2 + s * dq.2.2.2)
private lemma hd_pt2Lin (q dq : PtJet2) : HasDerivAt (pt2Lin q dq) dq 0 :=
  (hd_lin q.1 dq.1).prodMk ((hd_lin q.2.1 dq.2.1).prodMk
    ((hd_lin q.2.2.1 dq.2.2.1).prodMk (hd_lin q.2.2.2 dq.2.2.2)))
private lemma fderiv_dode_of_hd {Δ : DODEJet → ℝ} {z dz : DODEJet} {d : ℝ}
    (hΔ : DifferentiableAt ℝ Δ z) (hd : HasDerivAt
      (fun s ↦ Δ (pt2Lin z.1 dz.1 s, pt2Lin z.2.1 dz.2.1 s, pt2Lin z.2.2 dz.2.2 s)) d 0) :
    fderiv ℝ Δ z dz = d :=
  fderiv_eq_of_hd (by simp [pt2Lin]) hΔ
    ((hd_pt2Lin z.1 dz.1).prodMk ((hd_pt2Lin z.2.1 dz.2.1).prodMk (hd_pt2Lin z.2.2 dz.2.2))) hd
private lemma zeta1_of_hd {X : Manifold.PointVectorField 1} {ξ η : ℝ × ℝ → ℝ}
    (hξf : ∀ t u, xiCoeff X t u = ξ (t, u)) (hηf : ∀ t u, etaCoeff X t u = η (t, u))
    {t u v dξ dη : ℝ} (hξ : DifferentiableAt ℝ ξ (t, u)) (hη : DifferentiableAt ℝ η (t, u))
    (hdξ : HasDerivAt (fun s ↦ ξ (t + s, u + s * v)) dξ 0)
    (hdη : HasDerivAt (fun s ↦ η (t + s, u + s * v)) dη 0) : zeta1 X t u v = dη - v * dξ := by
  rw [zeta1_eq_totalDerivPt1, show (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) = η from
      funext fun s ↦ hηf s.1 s.2, show (fun s : ℝ × ℝ ↦ xiCoeff X s.1 s.2) = ξ from
      funext fun s ↦ hξf s.1 s.2, totalDerivPt1_of_hd hη hdη, totalDerivPt1_of_hd hξ hdξ]

section CLMProj
open ContinuousLinearMap (fst snd)
private abbrev pT : PtJet1 →L[ℝ] ℝ := fst ℝ ℝ (ℝ × ℝ)
private abbrev pU : PtJet1 →L[ℝ] ℝ := (fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))
private abbrev pV : PtJet1 →L[ℝ] ℝ := (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))
private abbrev lQ : LagJet →L[ℝ] PtJet1 := fst ℝ PtJet1 PtJet1
private abbrev lQm : LagJet →L[ℝ] PtJet1 := snd ℝ PtJet1 PtJet1
private abbrev dP1 : DiffIntJet →L[ℝ] PtJet1 := fst ℝ PtJet1 (PtJet1 × PtJet1)
private abbrev dP0 : DiffIntJet →L[ℝ] PtJet1 := (fst ℝ _ _).comp (snd ℝ PtJet1 _)
private abbrev dPm : DiffIntJet →L[ℝ] PtJet1 := (snd ℝ _ _).comp (snd ℝ PtJet1 _)
private abbrev qV : PtJet2 →L[ℝ] ℝ := (fst ℝ _ _).comp ((snd ℝ ℝ _).comp (snd ℝ ℝ _))
private abbrev qA : PtJet2 →L[ℝ] ℝ := (snd ℝ _ _).comp ((snd ℝ ℝ _).comp (snd ℝ ℝ _))
private abbrev z1 : DODEJet →L[ℝ] PtJet2 := fst ℝ PtJet2 (PtJet2 × PtJet2)
private abbrev z0 : DODEJet →L[ℝ] PtJet2 := (fst ℝ _ _).comp (snd ℝ PtJet2 _)
private abbrev zm : DODEJet →L[ℝ] PtJet2 := (snd ℝ _ _).comp (snd ℝ PtJet2 _)
private abbrev zT : PtJet2 →L[ℝ] ℝ := fst ℝ ℝ (ℝ × ℝ × ℝ)
end CLMProj

private lemma diffAt_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] ℝ) (x : E) : DifferentiableAt ℝ (fun y ↦ f y) x := f.differentiableAt
private lemma diffAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hx : g x ≠ 0) : DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hx)
private lemma diffAt_rpow_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ) {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hx : f x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f y ^ p) x :=
  (Real.hasDerivAt_rpow_const (Or.inl hx)).differentiableAt.comp x hf
private lemma totalDerivBar_clm_div_dt (L : DiffIntJet →L[ℝ] ℝ) {z : DODEJet} {d : ℝ}
    (hm : z.2.1.1 ≠ z.2.2.1) (hdv : L (dtTangent1 z.1, dtTangent1 z.2.1, dtTangent1 z.2.2) = d) :
    totalDerivBar (fun r ↦ L r / (r.2.1.1 - r.2.2.1)) z = d / (z.2.1.1 - z.2.2.1) := by
  have hdiff := diffAt_fun_div (diffAt_clm L (dodeToDiffInt z))
    (diffAt_clm (pT.comp dP0 - pT.comp dPm) (dodeToDiffInt z))
    (by simp [dodeToDiffInt_def, ptJet2To1_def, sub_ne_zero.mpr hm])
  have hL : HasDerivAt (fun s ↦ L (barCurve z s)) d 0 := hdv ▸ L.hasFDerivAt.comp_hasDerivAt 0
    ((hd_pt1Tan z.1).prodMk ((hd_pt1Tan z.2.1).prodMk (hd_pt1Tan z.2.2)))
  exact totalDerivBar_of_hd hdiff
    (by simpa only [barCurve, pt1Tan, add_sub_add_right_eq_sub] using hL.div_const _)
private lemma noether_curve {X : Manifold.PointVectorField 1} {L : LagJet → ℝ} {D : Set LagJet}
    {τ t : ℝ} {u : ℝ → ℝ} (hL : ∀ p ∈ D, ContDiffAt ℝ 2 L p) (h1 : curveLagJet u τ t ∈ D)
    (h2 : curveLagJet u τ (t + τ) ∈ D)
    (hξ : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ xiCoeff X s.1 s.2) (t, u t))
    (hη : DifferentiableAt ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (t, u t))
    (hinv : lagInvarianceExpr X L (curveLagJet u τ t) = 0)
    (hext : locallyExtremalExpr X L (curveDODEJet u τ t) = 0) :
    totalDerivBar (noetherDensityC X L) (curveDODEJet u τ t) =
      shiftDiffLag (noetherFluxP X L) (curveDiffIntJet u τ t) := by
  simpa [dodeToDiffInt_curveDODEJet] using noether_dode_jet
    (by simpa using hL _ h1) (by simpa using hL _ h2)
    (by simpa [curveDODEJet_def, curveJet2_def] using hξ)
    (by simpa [curveDODEJet_def, curveJet2_def] using hη) (by simpa using hinv) hext
private lemma const_of_totalDerivBar_zero {I : DiffIntJet → ℝ} {τ : ℝ} {S : Set ℝ} {u : ℝ → ℝ}
    (hS_open : IsOpen S) (hS_conn : IsPreconnected S) (hu : ContDiff ℝ 2 u)
    (hI : ∀ t ∈ S, DifferentiableAt ℝ I (curveDiffIntJet u τ t))
    (hbar : ∀ t ∈ S, totalDerivBar I (curveDODEJet u τ t) = 0)
    ⦃t₁ t₂ : ℝ⦄ (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) :
    I (curveDiffIntJet u τ t₁) = I (curveDiffIntJet u τ t₂) := by
  have h0 := hu.differentiable (by norm_num); have h1 := hu.differentiable_deriv_two
  have hd : ∀ t ∈ S, HasDerivAt (fun s ↦ I (curveDiffIntJet u τ s)) 0 t := fun t ht ↦
    (hbar t ht) ▸ hasDerivAt_curveDiffIntJet_comp (h0 (t + τ)) (h1 (t + τ)) (h0 t) (h1 t)
      (h0 (t - τ)) (h1 (t - τ)) (hI t ht)
  exact hS_open.is_const_of_deriv_eq_zero hS_conn
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

/-! ### 2. DODE with time-dependent coefficients -/
/-- Time-dependent delay Lagrangian `L = (t⁻)^α u̇ u̇⁻`. -/
noncomputable def timeDepLag (α : ℝ) (p : LagJet) : ℝ := p.2.1 ^ α * (p.1.2.2 * p.2.2.2)
lemma timeDepLag_def (α : ℝ) (p : LagJet) :
    timeDepLag α p = p.2.1 ^ α * (p.1.2.2 * p.2.2.2) := by rfl
/-- Positive-time domain `{p | 0 < t ∧ 0 < t⁻}` for `timeDepLag`. -/
abbrev timeDepLagDom : Set LagJet := {p : LagJet | 0 < p.1.1 ∧ 0 < p.2.1}
/-- Positive-time three-point domain `{z | 0 < t⁺ ∧ 0 < t ∧ 0 < t⁻}` for `timeDepLag`. -/
abbrev timeDepDODEDom : Set DODEJet := {z : DODEJet | 0 < z.1.1 ∧ 0 < z.2.1.1 ∧ 0 < z.2.2.1}
private lemma isOpen_timeDepDODEDom : IsOpen timeDepDODEDom :=
  (isOpen_Ioi.preimage (zT.comp z1).continuous).inter ((isOpen_Ioi.preimage
    (zT.comp z0).continuous).inter (isOpen_Ioi.preimage (zT.comp zm).continuous))
/-- Dependent-variable translation generator `X_1 = ∂_u`. -/
def timeDepX1 : Manifold.PointVectorField 1 := Manifold.PointVectorField.coordBasis (0 : Fin 1)
/-- Time-power scaling generator `X_2 = t^α ∂_t`. -/
noncomputable def timeDepX2 (α : ℝ) : Manifold.PointVectorField 1 :=
  mkProjectableSymmetry (fun t ↦ t ^ α) (fun _ _ ↦ 0)
lemma timeDepX1_def : timeDepX1 = Manifold.PointVectorField.coordBasis (0 : Fin 1) := by rfl
lemma timeDepX2_def (α : ℝ) :
    timeDepX2 α = mkProjectableSymmetry (fun t ↦ t ^ α) (fun _ _ ↦ 0) := by rfl
@[simp] lemma xiCoeff_timeDepX1 (t u : ℝ) : xiCoeff timeDepX1 t u = 0 := by
  rw [timeDepX1_def, xiCoeff_def, Manifold.PointVectorField.coordBasis_xi]
@[simp] lemma etaCoeff_timeDepX1 (t u : ℝ) : etaCoeff timeDepX1 t u = 1 := by
  rw [timeDepX1_def, etaCoeff_def, Manifold.PointVectorField.coordBasis_eta, Pi.single_eq_same]
@[simp] lemma zeta1_timeDepX1 (t u v : ℝ) : zeta1 timeDepX1 t u v = 0 := by
  rw [timeDepX1_def, zeta1_def, Manifold.PointVectorField.prolong1Coeff_coordBasis]
@[simp] lemma xiCoeff_timeDepX2 (α t u : ℝ) : xiCoeff (timeDepX2 α) t u = t ^ α := by
  rw [timeDepX2_def, xiCoeff_mkProjectableSymmetry]
@[simp] lemma etaCoeff_timeDepX2 (α t u : ℝ) : etaCoeff (timeDepX2 α) t u = 0 := by
  rw [timeDepX2_def, etaCoeff_mkProjectableSymmetry]
lemma zeta1_timeDepX2 {α t u v : ℝ} (ht : t ≠ 0) :
    zeta1 (timeDepX2 α) t u v = -(v * (α * t ^ (α - 1))) := by
  rw [zeta1_of_hd (xiCoeff_timeDepX2 α) (etaCoeff_timeDepX2 α) (diffAt_rpow_fun α
    differentiableAt_fst ht) (differentiableAt_const 0) (hd_rpow t α ht) (hasDerivAt_const 0 0)]
  ring
/-- `timeDepLag α` is `C²` at any `LagJet` point `p` with nonzero delayed time `p.2.1 ≠ 0`. -/
theorem contDiffAt_timeDepLag {α : ℝ} {p : LagJet} (hp : p.2.1 ≠ 0) :
    ContDiffAt ℝ 2 (timeDepLag α) p := by
  rw [funext (timeDepLag_def α)]
  exact ((Real.contDiffAt_rpow_const_of_ne hp).comp p (pT.comp lQm).contDiff.contDiffAt).mul
    ((pV.comp lQ).contDiff.contDiffAt.mul (pV.comp lQm).contDiff.contDiffAt)
private lemma lpV_td (α : ℝ) (p : LagJet) : lagPartialV (timeDepLag α) p = p.2.1 ^ α * p.2.2.2
  := by rw [lagPartialV_def]; simp only [timeDepLag_def]; simpa only [one_mul] using
    (((hasDerivAt_id' p.1.2.2).mul_const p.2.2.2).const_mul _).deriv
private lemma lpVm_td (α : ℝ) (p : LagJet) : lagPartialVm (timeDepLag α) p = p.2.1 ^ α * p.1.2.2
  := by rw [lagPartialVm_def]; simp only [timeDepLag_def]; simpa only [mul_one, mul_left_comm]
    using (((hasDerivAt_id' p.2.2.2).const_mul p.1.2.2).const_mul (p.2.1 ^ α)).deriv
private lemma lpTm_td {α : ℝ} {p : LagJet} (hp : p.2.1 ≠ 0) :
    lagPartialTm (timeDepLag α) p = α * p.2.1 ^ (α - 1) * (p.1.2.2 * p.2.2.2) := by
  rw [lagPartialTm_def]; simp only [timeDepLag_def]
  exact ((Real.hasDerivAt_rpow_const (Or.inl hp)).mul_const (p.1.2.2 * p.2.2.2)).deriv
private lemma timeDepLag_indep_u (α : ℝ) : ∀ t tm u₁ u₂ um₁ um₂ v vm,
    timeDepLag α ((t, u₁, v), (tm, um₁, vm)) = timeDepLag α ((t, u₂, v), (tm, um₂, vm)) :=
  fun _ _ _ _ _ _ _ _ ↦ rfl
/-- `timeDepLag α` is globally infinitesimally invariant under `timeDepX1` (`∂_u`). -/
theorem lagInvarianceExpr_timeDepX1_timeDepLag (α : ℝ) (p : LagJet) :
    lagInvarianceExpr timeDepX1 (timeDepLag α) p = 0 :=
  (noether_data_indep_u (timeDepLag_indep_u α)).1 p
/-- `timeDepLag α` is infinitesimally invariant under `timeDepX2 α` on `timeDepLagDom`. -/
theorem lagInvarianceExpr_timeDepX2_timeDepLag {α : ℝ} {p : LagJet} (hp : p ∈ timeDepLagDom) :
    lagInvarianceExpr (timeDepX2 α) (timeDepLag α) p = 0 := by
  have hL := (contDiffAt_timeDepLag (α := α) hp.2.ne').differentiableAt (by norm_num)
  have hD := totalDerivPt1_of_hd (u := p.1.2.1) (v := p.1.2.2)
    (diffAt_rpow_fun α differentiableAt_fst hp.1.ne') (hd_rpow p.1.1 α hp.1.ne')
  rw [lagInvarianceExpr_def, prolongLag_eq_coord _ hL,
    show (fun s : ℝ × ℝ ↦ xiCoeff (timeDepX2 α) s.1 s.2) = fun s ↦ s.1 ^ α from
      funext fun s ↦ xiCoeff_timeDepX2 α s.1 s.2, hD, timeDepLag_def, xiCoeff_timeDepX2,
    xiCoeff_timeDepX2, etaCoeff_timeDepX2, etaCoeff_timeDepX2, zeta1_timeDepX2 hp.1.ne',
    zeta1_timeDepX2 hp.2.ne', lagPartialT_def, lpTm_td hp.2.ne', lpV_td, lpVm_td]
  simp only [timeDepLag_def, deriv_const]; ring
/-- When `α = 0`, `timeDepLag 0` is globally invariant under `timeDepX2 0` (`∂_t`). -/
theorem lagInvarianceExpr_timeDepX2_zero_global (p : LagJet) :
    lagInvarianceExpr (timeDepX2 0) (timeDepLag 0) p = 0 := by
  rw [show timeDepX2 0 = Manifold.PointVectorField.paramTrans 1 from by
    ext s x i <;> simp [timeDepX2_def, mkProjectableSymmetry_def, mkPointSymmetry_def]]
  exact (noether_data_indep_t fun _ _ _ _ _ _ _ _ ↦ by simp [timeDepLag_def]).1 p

/-- On `Set.Ioi τ` (`τ > 0`), `t^α ∂_t` preserves uniform delay iff `α = 0` or `α = 1`. -/
theorem preservesUniformDelay_Ioi_timeDepX2_iff {τ α : ℝ} (hτ : 0 < τ) :
    (∀ t ∈ Set.Ioi τ, ∀ s ∈ Set.Ioi τ, t ^ α - (t - τ) ^ α = s ^ α - (s - τ) ^ α) ↔
      α = 0 ∨ α = 1 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) t _ s _ <;> simp⟩
  have h2 : 2 * τ ∈ Set.Ioi τ := show τ < 2 * τ by linarith
  have hev : ∀ᶠ x in 𝓝 (2 * τ), x ^ α - (x - τ) ^ α = (2 * τ) ^ α - (2 * τ - τ) ^ α :=
    eventually_of_mem (isOpen_Ioi.mem_nhds h2) fun x hx ↦ h x hx (2 * τ) h2
  have hd := ((Real.hasDerivAt_rpow_const (x := 2 * τ) (p := α) (Or.inl (by linarith))).fun_sub
    (by simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (x := 2 * τ - τ) (p := α)
      (Or.inl (by linarith))).comp (2 * τ) ((hasDerivAt_id' (2 * τ)).sub_const τ))).deriv
  rw [(hasDerivAt_const (2 * τ) _).congr_of_eventuallyEq hev |>.deriv,
    show 2 * τ - τ = τ by ring] at hd
  by_cases hα : α = 0
  · exact Or.inl hα
  · right
    have heq : (2 * τ) ^ (α - 1) = τ ^ (α - 1) := by
      rcases mul_eq_zero.mp (by linarith : α * ((2 * τ) ^ (α - 1) - τ ^ (α - 1)) = 0) with
        hz | hz <;> [exact absurd hz hα; linarith]
    rw [Real.mul_rpow (by positivity) (by positivity)] at heq
    have hlog := congrArg Real.log (mul_right_cancel₀ (Real.rpow_pos_of_pos hτ (α - 1)).ne'
      (by simpa using heq) : (2 : ℝ) ^ (α - 1) = 1)
    rw [Real.log_one, Real.log_rpow zero_lt_two (α - 1)] at hlog
    rcases mul_eq_zero.mp hlog with hm | hm <;>
      [linarith; exact absurd hm (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- Conserved density `I_1 = (t⁻)^α u̇⁻ + t^α u̇⁺` for `(t⁻)^α u̇ u̇⁻`. -/
noncomputable def timeDepI1 (α : ℝ) (r : DiffIntJet) : ℝ :=
  r.2.2.1 ^ α * r.2.2.2.2 + r.2.1.1 ^ α * r.1.2.2
lemma timeDepI1_def (α : ℝ) (r : DiffIntJet) :
    timeDepI1 α r = r.2.2.1 ^ α * r.2.2.2.2 + r.2.1.1 ^ α * r.1.2.2 := by rfl
private lemma diffAt_timeDepI1 {α : ℝ} {r : DiffIntJet} (ht : r.2.1.1 ≠ 0) (htm : r.2.2.1 ≠ 0) :
    DifferentiableAt ℝ (timeDepI1 α) r := by
  rw [funext (timeDepI1_def α)]
  exact ((diffAt_rpow_fun α (diffAt_clm (pT.comp dPm) r) htm).fun_mul
    (diffAt_clm (pV.comp dPm) r)).fun_add
    ((diffAt_rpow_fun α (diffAt_clm (pT.comp dP0) r) ht).fun_mul (diffAt_clm (pV.comp dP1) r))
private lemma totalDerivBar_timeDepI1 {α : ℝ} {z : DODEJet} (ht : z.2.1.1 ≠ 0)
    (htm : z.2.2.1 ≠ 0) : totalDerivBar (timeDepI1 α) z =
      α * z.2.2.1 ^ (α - 1) * z.2.2.2.2.1 + z.2.2.1 ^ α * z.2.2.2.2.2 +
      α * z.2.1.1 ^ (α - 1) * z.1.2.2.1 + z.2.1.1 ^ α * z.1.2.2.2 := by
  refine totalDerivBar_of_hd (diffAt_timeDepI1 (by simpa [dodeToDiffInt_def, ptJet2To1_def] using
    ht) (by simpa [dodeToDiffInt_def, ptJet2To1_def] using htm)) ?_
  simp only [timeDepI1_def, barCurve, pt1Tan]
  exact (((hd_rpow z.2.2.1 α htm).fun_mul (hd_lin z.2.2.2.2.1 z.2.2.2.2.2)).fun_add
    ((hd_rpow z.2.1.1 α ht).fun_mul (hd_lin z.1.2.2.1 z.1.2.2.2))).congr_deriv
    (by simp only [add_zero, zero_mul]; ring)
/-- Coordinate formula for `elsgoltsDeriv (timeDepLag α)` when `0 < z.2.1.1` and `0 < z.2.2.1`. -/
theorem elsgoltsDeriv_timeDepLag {α : ℝ} {z : DODEJet} (ht : 0 < z.2.1.1) (htm : 0 < z.2.2.1) :
    elsgoltsDeriv (timeDepLag α) z = -α * z.2.2.1 ^ (α - 1) * z.2.2.2.2.1 - z.2.2.1 ^ α *
      z.2.2.2.2.2 - α * z.2.1.1 ^ (α - 1) * z.1.2.2.1 - z.2.1.1 ^ α * z.1.2.2.2 := by
  rw [elsgoltsDeriv_def, show (fun r : DiffIntJet ↦ lagPartialV (timeDepLag α) (r.2.1, r.2.2) +
    lagPartialVm (timeDepLag α) (r.1, r.2.1)) = timeDepI1 α from funext fun r ↦ by
      simp only [lpV_td, lpVm_td, timeDepI1_def], lagPartialU_def, lagPartialUm_def,
    totalDerivBar_timeDepI1 ht.ne' htm.ne']
  simp only [timeDepLag_def, deriv_const]; ring
/-- The Noether flux `noetherFluxP timeDepX1 (timeDepLag α)` vanishes identically. -/
theorem noetherFluxP_timeDepX1_timeDepLag (α : ℝ) (p : LagJet) :
    noetherFluxP timeDepX1 (timeDepLag α) p = 0 :=
  (noether_data_indep_u (timeDepLag_indep_u α)).2.1 p
/-- The Noether density `noetherDensityC timeDepX1 (timeDepLag α)` equals `timeDepI1 α`. -/
theorem noetherDensityC_timeDepX1_timeDepLag (α : ℝ) (r : DiffIntJet) :
    noetherDensityC timeDepX1 (timeDepLag α) r = timeDepI1 α r := by
  simpa only [timeDepX1_def, lpV_td, lpVm_td, timeDepI1_def] using
    (noether_data_indep_u (timeDepLag_indep_u α)).2.2.2 r
/-- For `0 < τ`, `timeDepI1 α` is a differential first integral of `elsgoltsDeriv` on `Ioi τ`. -/
theorem isDifferentialFirstIntegralOn_timeDepI1 {α τ : ℝ} (hτ : 0 < τ) :
    IsDifferentialFirstIntegralOn (elsgoltsDeriv (timeDepLag α)) τ (Set.Ioi τ) (timeDepI1 α) := by
  refine isDifferentialFirstIntegralOn_of_totalDerivBar_eq_zero isOpen_Ioi isPreconnected_Ioi
    (fun u _ t ht ↦ diffAt_timeDepI1 (by simpa [curveDiffIntJet_def, curveJet1_def] using
      (lt_trans hτ ht).ne') (by simpa [curveDiffIntJet_def, curveJet1_def] using
      (sub_pos.mpr ht).ne')) ((satisfiesDiffFirstIntegralEqOn_def _ _ _ _).mpr fun u _ hsol t ht
      ↦ ?_)
  have ht0 : 0 < (curveDODEJet u τ t).2.1.1 := by
    simpa [curveDODEJet_def, curveJet2_def] using lt_trans hτ ht
  have htm0 : 0 < (curveDODEJet u τ t).2.2.1 := by
    simpa [curveDODEJet_def, curveJet2_def] using sub_pos.mpr ht
  have h0 := (isDODESolutionOn_iff _ _ _ _).mp hsol t ht
  rw [elsgoltsDeriv_timeDepLag ht0 htm0] at h0
  rw [totalDerivBar_timeDepI1 ht0.ne' htm0.ne']; linarith

/-- Conserved quantity `I_2 = t^{2α} u̇⁺ u̇` for `(t⁻)^α u̇ u̇⁻`. -/
noncomputable def timeDepI2 (α : ℝ) (r : DiffIntJet) : ℝ :=
  r.2.1.1 ^ (2 * α) * r.1.2.2 * r.2.1.2.2
lemma timeDepI2_def (α : ℝ) (r : DiffIntJet) :
    timeDepI2 α r = r.2.1.1 ^ (2 * α) * r.1.2.2 * r.2.1.2.2 := by rfl
private lemma diffAt_t_rpow_vv (β : ℝ) {r : DiffIntJet} (ht : r.2.1.1 ≠ 0) :
    DifferentiableAt ℝ (fun w : DiffIntJet ↦ w.2.1.1 ^ β * w.1.2.2 * w.2.1.2.2) r :=
  ((diffAt_rpow_fun β (diffAt_clm (pT.comp dP0) r) ht).fun_mul
    (diffAt_clm (pV.comp dP1) r)).fun_mul (diffAt_clm (pV.comp dP0) r)
private lemma totalDerivBar_t_rpow_vv (β : ℝ) {z : DODEJet} (ht : z.2.1.1 ≠ 0) :
    totalDerivBar (fun r : DiffIntJet ↦ r.2.1.1 ^ β * r.1.2.2 * r.2.1.2.2) z =
      β * z.2.1.1 ^ (β - 1) * (z.1.2.2.1 * z.2.1.2.2.1) +
      z.2.1.1 ^ β * z.1.2.2.2 * z.2.1.2.2.1 + z.2.1.1 ^ β * z.1.2.2.1 * z.2.1.2.2.2 := by
  refine totalDerivBar_of_hd
    (diffAt_t_rpow_vv β (by simpa [dodeToDiffInt_def, ptJet2To1_def] using ht)) ?_
  simp only [barCurve, pt1Tan]
  exact (((hd_rpow z.2.1.1 β ht).fun_mul (hd_lin z.1.2.2.1 z.1.2.2.2)).fun_mul
    (hd_lin z.2.1.2.2.1 z.2.1.2.2.2)).congr_deriv (by simp only [add_zero, zero_mul]; ring)
/-- Coordinate formula for `horizVarDeriv (timeDepLag α)` when `0 < z.2.1.1`. -/
theorem horizVarDeriv_timeDepLag {α : ℝ} {z : DODEJet} (ht : 0 < z.2.1.1) :
    horizVarDeriv (timeDepLag α) z = 2 * α * z.2.1.1 ^ (α - 1) * (z.1.2.2.1 * z.2.1.2.2.1) +
      z.2.1.1 ^ α * z.1.2.2.2 * z.2.1.2.2.1 + z.2.1.1 ^ α * z.1.2.2.1 * z.2.1.2.2.2 := by
  rw [horizVarDeriv_def, show (fun r : DiffIntJet ↦ r.2.1.2.2 * (lagPartialV (timeDepLag α)
      (r.2.1, r.2.2) + lagPartialVm (timeDepLag α) (r.1, r.2.1)) - timeDepLag α (r.2.1, r.2.2)) =
      fun r : DiffIntJet ↦ r.2.1.1 ^ α * r.1.2.2 * r.2.1.2.2 from funext fun r ↦ by
      simp only [lpV_td, lpVm_td, timeDepLag_def]; ring,
    totalDerivBar_t_rpow_vv α ht.ne', lagPartialT_def,
    lpTm_td (by simpa [dodeToLagPlus_def, ptJet2To1_def] using ht.ne')]
  simp only [timeDepLag_def, deriv_const, dodeToLagPlus_def, ptJet2To1_def]; ring
/-- The Noether flux `noetherFluxP (timeDepX2 α) (timeDepLag α)` vanishes for `0 < p.2.1`. -/
theorem noetherFluxP_timeDepX2_timeDepLag {α : ℝ} {p : LagJet} (htm : 0 < p.2.1) :
    noetherFluxP (timeDepX2 α) (timeDepLag α) p = 0 := by
  rw [noetherFluxP_def, xiCoeff_timeDepX2, etaCoeff_timeDepX2, zeta1_timeDepX2 htm.ne',
    lpTm_td htm.ne', lagPartialUm_def, lpVm_td]; simp only [timeDepLag_def, deriv_const]; ring
/-- For `0 < r.2.1.1`, `noetherDensityC (timeDepX2 α) (timeDepLag α)` equals `-timeDepI2 α`. -/
theorem noetherDensityC_timeDepX2_timeDepLag {α : ℝ} {r : DiffIntJet} (ht : 0 < r.2.1.1) :
    noetherDensityC (timeDepX2 α) (timeDepLag α) r = -timeDepI2 α r := by
  rw [noetherDensityC_def, xiCoeff_timeDepX2, etaCoeff_timeDepX2, timeDepLag_def, lpV_td, lpVm_td,
    timeDepI2_def, show r.2.1.1 ^ (2 * α) = r.2.1.1 ^ α * r.2.1.1 ^ α by
      rw [← Real.rpow_add ht, two_mul]]; ring
/-- Counterexample in `0 < t⁺, t, t⁻` refuting `C_2 = I_2` (true relation: `C_2 = -I_2`). -/
theorem noetherDensityC_timeDepX2_ne_timeDepI2 (α : ℝ) :
    ∃ r : DiffIntJet, 0 < r.1.1 ∧ 0 < r.2.1.1 ∧ 0 < r.2.2.1 ∧ noetherDensityC (timeDepX2 α)
      (timeDepLag α) r = -timeDepI2 α r ∧ noetherDensityC (timeDepX2 α) (timeDepLag α) r ≠
      timeDepI2 α r := by
  refine ⟨((3, 0, 1), (2, 0, 1), (1, 0, 1)), by norm_num, by norm_num, by norm_num,
    noetherDensityC_timeDepX2_timeDepLag (by norm_num), ?_⟩
  rw [noetherDensityC_timeDepX2_timeDepLag (by norm_num), timeDepI2_def]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos (by norm_num) (2 * α)
  simp only [mul_one]; linarith
/-- For `0 < τ`, `timeDepI2 α` is a differential first integral of `horizVarDeriv` on `Ioi τ`. -/
theorem isDifferentialFirstIntegralOn_timeDepI2 {α τ : ℝ} (hτ : 0 < τ) :
    IsDifferentialFirstIntegralOn (horizVarDeriv (timeDepLag α)) τ (Set.Ioi τ) (timeDepI2 α) := by
  refine isDifferentialFirstIntegralOn_of_totalDerivBar_eq_zero isOpen_Ioi isPreconnected_Ioi
    (fun u _ t ht ↦ diffAt_t_rpow_vv (2 * α)
      (by simpa [curveDiffIntJet_def, curveJet1_def] using (lt_trans hτ ht).ne'))
    ((satisfiesDiffFirstIntegralEqOn_def _ _ _ _).mpr fun u _ hsol t ht ↦ ?_)
  have ht0 : 0 < (curveDODEJet u τ t).2.1.1 := by
    simpa [curveDODEJet_def, curveJet2_def] using lt_trans hτ ht
  have h0 := (isDODESolutionOn_iff _ _ _ _).mp hsol t ht
  rw [horizVarDeriv_timeDepLag ht0] at h0
  rw [funext (timeDepI2_def α), totalDerivBar_t_rpow_vv (2 * α) ht0.ne',
    show (curveDODEJet u τ t).2.1.1 ^ (2 * α - 1) = (curveDODEJet u τ t).2.1.1 ^ α *
      (curveDODEJet u τ t).2.1.1 ^ (α - 1) by rw [← Real.rpow_add ht0]; congr 1; ring,
    show (curveDODEJet u τ t).2.1.1 ^ (2 * α) = (curveDODEJet u τ t).2.1.1 ^ α *
      (curveDODEJet u τ t).2.1.1 ^ α by rw [← Real.rpow_add ht0, two_mul]]
  linear_combination (curveDODEJet u τ t).2.1.1 ^ α * h0

private lemma diffAt_els_td {α : ℝ} {z : DODEJet} (hz : z ∈ timeDepDODEDom) :
    DifferentiableAt ℝ (elsgoltsDeriv (timeDepLag α)) z :=
  (((((diffAt_rpow_fun (α - 1) (diffAt_clm (zT.comp zm) z) hz.2.2.ne').const_mul
      (-α)).fun_mul (diffAt_clm (qV.comp zm) z)).fun_sub ((diffAt_rpow_fun α (diffAt_clm (zT.comp
      zm) z) hz.2.2.ne').fun_mul (diffAt_clm (qA.comp zm) z))).fun_sub (((diffAt_rpow_fun (α - 1)
      (diffAt_clm (zT.comp z0) z) hz.2.1.ne').const_mul α).fun_mul (diffAt_clm (qV.comp z1) z))
    |>.fun_sub ((diffAt_rpow_fun α (diffAt_clm (zT.comp z0) z) hz.2.1.ne').fun_mul
      (diffAt_clm (qA.comp z1) z))).congr_of_eventuallyEq (eventually_of_mem
    (isOpen_timeDepDODEDom.mem_nhds hz) fun _ hw ↦ elsgoltsDeriv_timeDepLag hw.2.1 hw.2.2)
private lemma diffAt_hor_td {α : ℝ} {z : DODEJet} (hz : z ∈ timeDepDODEDom) :
    DifferentiableAt ℝ (horizVarDeriv (timeDepLag α)) z := by
  have ht0 := diffAt_rpow_fun α (diffAt_clm (zT.comp z0) z) hz.2.1.ne'
  exact ((((diffAt_rpow_fun (α - 1) (diffAt_clm (zT.comp z0) z) hz.2.1.ne').const_mul
      (2 * α)).fun_mul ((diffAt_clm (qV.comp z1) z).fun_mul (diffAt_clm (qV.comp z0) z))).fun_add
    ((ht0.fun_mul (diffAt_clm (qA.comp z1) z)).fun_mul (diffAt_clm (qV.comp z0) z)) |>.fun_add
    ((ht0.fun_mul (diffAt_clm (qV.comp z1) z)).fun_mul (diffAt_clm (qA.comp z0)
      z))).congr_of_eventuallyEq (eventually_of_mem (isOpen_timeDepDODEDom.mem_nhds hz)
      fun _ hw ↦ horizVarDeriv_timeDepLag hw.2.1)
private lemma symmOn_of_const_chi2 {X : Manifold.PointVectorField 1} {Δ : DODEJet → ℝ} {τ : ℝ}
    {c : PtJet2} (hχ : ∀ q, chi2 X q = c) (hdiff : ∀ z ∈ timeDepDODEDom, DifferentiableAt ℝ Δ z)
    (hev : ∀ z ∈ timeDepDODEDom,
      (fun s : ℝ ↦ Δ (pt2Lin z.1 c s, pt2Lin z.2.1 c s, pt2Lin z.2.2 c s)) =ᶠ[𝓝 0]
        fun _ ↦ Δ z) :
    IsDODESymmetryOn timeDepDODEDom τ X Δ := by
  rw [isDODESymmetryOn_iff]; intro z hz _ _ _; rw [prolongDODE_def, hχ, hχ, hχ]
  exact fderiv_dode_of_hd (hdiff z hz) ((hasDerivAt_const 0 (Δ z)).congr_of_eventuallyEq (hev z hz))
private lemma add_nhds {x : ℝ} (hx : 0 < x) : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < x + s :=
  (continuousAt_const.add continuousAt_id).eventually (isOpen_Ioi.mem_nhds (by simpa using hx))
private lemma scale_nhds {x : ℝ} (hx : 0 < x) : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < x + s * x :=
  (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).eventually
    (isOpen_Ioi.mem_nhds (by simpa using hx))
private lemma chi2_tdX1 (q : PtJet2) : chi2 timeDepX1 q = (0, 1, 0, 0) := by
  rw [chi2_def, xiCoeff_def, etaCoeff_def, zeta1_def, zeta2_def, timeDepX1_def]
  simp [Manifold.PointVectorField.prolong2Coeff_coordBasis]
private lemma chi2_tdX2_0 (q : PtJet2) : chi2 (timeDepX2 0) q = (1, 0, 0, 0) := by
  rw [chi2_def, xiCoeff_def, etaCoeff_def, zeta1_def, zeta2_def,
    show timeDepX2 0 = Manifold.PointVectorField.paramTrans 1 from by
      ext s x i <;> simp [timeDepX2_def, mkProjectableSymmetry_def, mkPointSymmetry_def]]; simp
private lemma chi2_tdX2_1 (q : PtJet2) :
    chi2 (timeDepX2 1) q = (q.1, 0, -q.2.2.1, -2 * q.2.2.2) := by
  rw [chi2_def, xiCoeff_def, etaCoeff_def, zeta1_def, zeta2_def,
    show timeDepX2 1 = Manifold.PointVectorField.paramScale 1 from by
      ext s x i <;> simp [timeDepX2_def, mkProjectableSymmetry_def, mkPointSymmetry_def]]; simp
/-- `timeDepX1` is a symmetry on `timeDepDODEDom` of `elsgoltsDeriv` and `horizVarDeriv`. -/
theorem isDODESymmetryOn_timeDepX1 (α τ : ℝ) :
    IsDODESymmetryOn timeDepDODEDom τ timeDepX1 (elsgoltsDeriv (timeDepLag α)) ∧
      IsDODESymmetryOn timeDepDODEDom τ timeDepX1 (horizVarDeriv (timeDepLag α)) :=
  ⟨symmOn_of_const_chi2 chi2_tdX1 (fun _ ↦ diffAt_els_td) fun z hz ↦ Eventually.of_forall
    fun s ↦ by
      simp only [pt2Lin, mul_one, mul_zero, add_zero]
      rw [elsgoltsDeriv_timeDepLag (z := ((z.1.1, z.1.2.1 + s, z.1.2.2.1, z.1.2.2.2),
        (z.2.1.1, z.2.1.2.1 + s, z.2.1.2.2.1, z.2.1.2.2.2),
        (z.2.2.1, z.2.2.2.1 + s, z.2.2.2.2.1, z.2.2.2.2.2))) hz.2.1 hz.2.2,
        elsgoltsDeriv_timeDepLag hz.2.1 hz.2.2],
   symmOn_of_const_chi2 chi2_tdX1 (fun _ ↦ diffAt_hor_td) fun z hz ↦ Eventually.of_forall
    fun s ↦ by
      simp only [pt2Lin, mul_one, mul_zero, add_zero]
      rw [horizVarDeriv_timeDepLag (z := ((z.1.1, z.1.2.1 + s, z.1.2.2.1, z.1.2.2.2),
        (z.2.1.1, z.2.1.2.1 + s, z.2.1.2.2.1, z.2.1.2.2.2),
        (z.2.2.1, z.2.2.2.1 + s, z.2.2.2.2.1, z.2.2.2.2.2))) hz.2.1,
        horizVarDeriv_timeDepLag hz.2.1]⟩
/-- For `α = 0`, `timeDepX2 0` is a symmetry on `timeDepDODEDom` of both variational equations. -/
theorem isDODESymmetryOn_timeDepX2_zero (τ : ℝ) :
    IsDODESymmetryOn timeDepDODEDom τ (timeDepX2 0) (elsgoltsDeriv (timeDepLag 0)) ∧
      IsDODESymmetryOn timeDepDODEDom τ (timeDepX2 0) (horizVarDeriv (timeDepLag 0)) :=
  ⟨symmOn_of_const_chi2 chi2_tdX2_0 (fun _ ↦ diffAt_els_td) fun z hz ↦ by
    filter_upwards [add_nhds hz.2.1, add_nhds hz.2.2] with s h1 h2
    simp only [pt2Lin, mul_one, mul_zero, add_zero]
    rw [elsgoltsDeriv_timeDepLag (by simpa using h1) (by simpa using h2),
      elsgoltsDeriv_timeDepLag hz.2.1 hz.2.2]
    simp,
   symmOn_of_const_chi2 chi2_tdX2_0 (fun _ ↦ diffAt_hor_td) fun z hz ↦ by
    filter_upwards [add_nhds hz.2.1] with s h1
    simp only [pt2Lin, mul_one, mul_zero, add_zero]
    rw [horizVarDeriv_timeDepLag (by simpa using h1), horizVarDeriv_timeDepLag hz.2.1]
    simp⟩
/-- For `α = 1`, `timeDepX2 1` is a symmetry on `timeDepDODEDom` of both variational equations. -/
theorem isDODESymmetryOn_timeDepX2_one (τ : ℝ) :
    IsDODESymmetryOn timeDepDODEDom τ (timeDepX2 1) (elsgoltsDeriv (timeDepLag 1)) ∧
      IsDODESymmetryOn timeDepDODEDom τ (timeDepX2 1) (horizVarDeriv (timeDepLag 1)) := by
  refine ⟨?_, ?_⟩ <;> (rw [isDODESymmetryOn_iff]; intro z hz _ _ hzero; rw [prolongDODE_def,
    chi2_tdX2_1, chi2_tdX2_1, chi2_tdX2_1])
  · rw [elsgoltsDeriv_timeDepLag hz.2.1 hz.2.2] at hzero
    simp only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul] at hzero
    refine fderiv_dode_of_hd (diffAt_els_td hz) (((((hd_lin 1 (-1)).mul_const
      (-z.2.2.2.2.1 - z.1.2.2.1)).fun_add (((hd_lin 1 1).fun_mul (hd_lin 1 (-2))).mul_const
      (-z.2.2.1 * z.2.2.2.2.2 - z.2.1.1 * z.1.2.2.2))).congr_of_eventuallyEq ?_).congr_deriv
      (by linarith))
    filter_upwards [scale_nhds hz.2.1, scale_nhds hz.2.2] with s hs1 hs2
    simp only [pt2Lin] at hs1 hs2 ⊢; rw [elsgoltsDeriv_timeDepLag hs1 hs2]
    simp only [sub_self, Real.rpow_zero, Real.rpow_one]; ring
  · rw [horizVarDeriv_timeDepLag hz.2.1] at hzero
    simp only [sub_self, Real.rpow_zero, Real.rpow_one, mul_one] at hzero
    refine fderiv_dode_of_hd (diffAt_hor_td hz) ((((((hd_lin 1 (-1)).fun_pow 2).mul_const
      (2 * (z.1.2.2.1 * z.2.1.2.2.1))).fun_add ((((hd_lin 1 1).fun_mul (hd_lin 1 (-1))).fun_mul
      (hd_lin 1 (-2))).mul_const (z.2.1.1 * z.1.2.2.2 * z.2.1.2.2.1 + z.2.1.1 * z.1.2.2.1 *
      z.2.1.2.2.2))).congr_of_eventuallyEq ?_).congr_deriv (by
        simp only [zero_mul, one_mul, mul_one, add_zero, one_pow, Nat.reduceSub, Nat.cast_ofNat]
        linarith))
    filter_upwards [scale_nhds hz.2.1] with s hs1
    simp only [pt2Lin] at hs1 ⊢; rw [horizVarDeriv_timeDepLag hs1]
    simp only [sub_self, Real.rpow_zero, Real.rpow_one]; ring

/-! ### 3. Nonlinear DODE -/
/-- Nonlinear delay Lagrangian `L = u̇ u̇⁻ / (u - u⁻)²`. -/
noncomputable def nonlinLag (p : LagJet) : ℝ := (p.1.2.2 * p.2.2.2) / (p.1.2.1 - p.2.2.1) ^ 2
lemma nonlinLag_def (p : LagJet) :
    nonlinLag p = (p.1.2.2 * p.2.2.2) / (p.1.2.1 - p.2.2.1) ^ 2 := by rfl
/-- Non-collision domain `{p | u ≠ u⁻}` for `nonlinLag`. -/
abbrev nonlinLagDom : Set LagJet := {p : LagJet | p.1.2.1 ≠ p.2.2.1}
/-- Non-collision first-integral domain `{r | u⁺ ≠ u ∧ u ≠ u⁻}` for `nonlinLag`. -/
abbrev nonlinDiffIntDom : Set DiffIntJet :=
  {r : DiffIntJet | r.1.2.1 ≠ r.2.1.2.1 ∧ r.2.1.2.1 ≠ r.2.2.2.1}
/-- Non-collision three-point domain `{z | u⁺ ≠ u ∧ u ≠ u⁻}` for `nonlinLag`. -/
abbrev nonlinDODEDom : Set DODEJet := {z : DODEJet | z.1.2.1 ≠ z.2.1.2.1 ∧ z.2.1.2.1 ≠ z.2.2.2.1}
/-- Dependent-variable translation generator `X_1 = ∂_u`. -/
abbrev nonlinX1 : Manifold.PointVectorField 1 := timeDepX1
/-- Dependent-variable scaling generator `X_2 = u ∂_u`. -/
def nonlinX2 : Manifold.PointVectorField 1 := mkProjectableSymmetry (fun _ ↦ 0) (fun _ u ↦ u)
/-- Projective generator `X_3 = u² ∂_u`. -/
def nonlinX3 : Manifold.PointVectorField 1 := mkProjectableSymmetry (fun _ ↦ 0) (fun _ u ↦ u ^ 2)
/-- Independent-variable translation generator `X_4 = ∂_t`. -/
def nonlinX4 : Manifold.PointVectorField 1 := Manifold.PointVectorField.paramTrans 1
lemma nonlinX2_def : nonlinX2 = mkProjectableSymmetry (fun _ ↦ 0) (fun _ u ↦ u) := by rfl
lemma nonlinX3_def : nonlinX3 = mkProjectableSymmetry (fun _ ↦ 0) (fun _ u ↦ u ^ 2) := by rfl
lemma nonlinX4_def : nonlinX4 = Manifold.PointVectorField.paramTrans 1 := by rfl
@[simp] lemma xiCoeff_nonlinX2 (t u : ℝ) : xiCoeff nonlinX2 t u = 0 := by
  rw [nonlinX2_def, xiCoeff_mkProjectableSymmetry]
@[simp] lemma etaCoeff_nonlinX2 (t u : ℝ) : etaCoeff nonlinX2 t u = u := by
  rw [nonlinX2_def, etaCoeff_mkProjectableSymmetry]
@[simp] lemma zeta1_nonlinX2 (t u v : ℝ) : zeta1 nonlinX2 t u v = v := by
  rw [zeta1_of_hd xiCoeff_nonlinX2 etaCoeff_nonlinX2 (differentiableAt_const 0)
    differentiableAt_snd (hasDerivAt_const 0 0) (hd_lin u v)]; ring
@[simp] lemma xiCoeff_nonlinX3 (t u : ℝ) : xiCoeff nonlinX3 t u = 0 := by
  rw [nonlinX3_def, xiCoeff_mkProjectableSymmetry]
@[simp] lemma etaCoeff_nonlinX3 (t u : ℝ) : etaCoeff nonlinX3 t u = u ^ 2 := by
  rw [nonlinX3_def, etaCoeff_mkProjectableSymmetry]
@[simp] lemma zeta1_nonlinX3 (t u v : ℝ) : zeta1 nonlinX3 t u v = 2 * u * v := by
  rw [zeta1_of_hd xiCoeff_nonlinX3 etaCoeff_nonlinX3 (differentiableAt_const 0)
    (differentiableAt_snd.fun_pow 2) (hasDerivAt_const 0 0)
    (by simpa [mul_assoc] using (hd_lin u v).fun_pow 2)]; ring
@[simp] lemma xiCoeff_nonlinX4 (t u : ℝ) : xiCoeff nonlinX4 t u = 1 := by
  rw [nonlinX4_def, xiCoeff_def, Manifold.PointVectorField.paramTrans_xi]
@[simp] lemma etaCoeff_nonlinX4 (t u : ℝ) : etaCoeff nonlinX4 t u = 0 := by
  rw [nonlinX4_def, etaCoeff_def, Manifold.PointVectorField.paramTrans_eta]; rfl
@[simp] lemma zeta1_nonlinX4 (t u v : ℝ) : zeta1 nonlinX4 t u v = 0 := by
  rw [nonlinX4_def, zeta1_def, Manifold.PointVectorField.prolong1Coeff_paramTrans]

/-- `nonlinX1`, `nonlinX2`, and `nonlinX3` are pairwise linearly connected on `u ≠ 0`. -/
theorem areLinearlyConnectedOn_nonlin :
    AreLinearlyConnectedOn {p : ℝ × ℝ | p.2 ≠ 0} nonlinX1 nonlinX2 ∧
      AreLinearlyConnectedOn {p : ℝ × ℝ | p.2 ≠ 0} nonlinX1 nonlinX3 ∧
      AreLinearlyConnectedOn {p : ℝ × ℝ | p.2 ≠ 0} nonlinX2 nonlinX3 :=
  ⟨(areLinearlyConnectedOn_def _ _ _).mpr ⟨fun _ u ↦ u, fun _ hp ↦ hp, fun _ _ ↦ by simp⟩,
   (areLinearlyConnectedOn_def _ _ _).mpr ⟨fun _ u ↦ u ^ 2, fun _ hp ↦ pow_ne_zero 2 hp,
     fun _ _ ↦ by simp⟩,
   (areLinearlyConnectedOn_def _ _ _).mpr ⟨fun _ u ↦ u, fun _ hp ↦ hp,
     fun _ _ ↦ by simp [pow_two]⟩⟩
/-- `nonlinLag` is `C²` at every point `p ∈ nonlinLagDom` (`u ≠ u⁻`). -/
theorem contDiffAt_nonlinLag {p : LagJet} (hp : p ∈ nonlinLagDom) :
    ContDiffAt ℝ 2 nonlinLag p := by
  rw [funext nonlinLag_def]
  exact ((pV.comp lQ).contDiff.contDiffAt.mul (pV.comp lQm).contDiff.contDiffAt).div
    (((pU.comp lQ).contDiff.contDiffAt.sub (pU.comp lQm).contDiff.contDiffAt).pow 2)
    (pow_ne_zero 2 (sub_ne_zero.mpr hp))
private lemma lpV_nl (p : LagJet) : lagPartialV nonlinLag p = p.2.2.2 / (p.1.2.1 - p.2.2.1) ^ 2
  := by rw [lagPartialV_def]; simp only [nonlinLag_def]; simpa only [one_mul] using
    (((hasDerivAt_id' p.1.2.2).mul_const p.2.2.2).div_const _).deriv
private lemma lpVm_nl (p : LagJet) : lagPartialVm nonlinLag p = p.1.2.2 / (p.1.2.1 - p.2.2.1) ^ 2
  := by rw [lagPartialVm_def]; simp only [nonlinLag_def]; simpa only [mul_one] using
    (((hasDerivAt_id' p.2.2.2).const_mul p.1.2.2).div_const _).deriv
private lemma lpU_nl {p : LagJet} (hp : p ∈ nonlinLagDom) :
    lagPartialU nonlinLag p = -(2 * p.1.2.2 * p.2.2.2) / (p.1.2.1 - p.2.2.1) ^ 3 := by
  rw [lagPartialU_def]; simp only [nonlinLag_def]; have hne := sub_ne_zero.mpr hp
  rw [((hasDerivAt_const p.1.2.1 (p.1.2.2 * p.2.2.2)).fun_div
    (((hasDerivAt_id' p.1.2.1).sub_const p.2.2.1).fun_pow 2) (pow_ne_zero 2 hne)).deriv]
  field_simp [hne]; ring
private lemma lpUm_nl {p : LagJet} (hp : p ∈ nonlinLagDom) :
    lagPartialUm nonlinLag p = 2 * p.1.2.2 * p.2.2.2 / (p.1.2.1 - p.2.2.1) ^ 3 := by
  rw [lagPartialUm_def]; simp only [nonlinLag_def]; have hne := sub_ne_zero.mpr hp
  rw [((hasDerivAt_const p.2.2.1 (p.1.2.2 * p.2.2.2)).fun_div
    (((hasDerivAt_id' p.2.2.1).const_sub p.1.2.1).fun_pow 2) (pow_ne_zero 2 hne)).deriv]
  field_simp [hne]; ring
private lemma nonlinLag_indep_t : ∀ t₁ t₂ tm₁ tm₂ u um v vm,
    nonlinLag ((t₁, u, v), (tm₁, um, vm)) = nonlinLag ((t₂, u, v), (tm₂, um, vm)) :=
  fun _ _ _ _ _ _ _ _ ↦ rfl

/-- `nonlinLag` is infinitesimally invariant under `nonlinX1`–`nonlinX3` on `nonlinLagDom`. -/
theorem lagInvarianceExpr_nonlinX1_to_X3 {p : LagJet} (hp : p ∈ nonlinLagDom) :
    lagInvarianceExpr nonlinX1 nonlinLag p = 0 ∧ lagInvarianceExpr nonlinX2 nonlinLag p = 0 ∧
      lagInvarianceExpr nonlinX3 nonlinLag p = 0 := by
  have hL := (contDiffAt_nonlinLag hp).differentiableAt (by norm_num)
  have hne := sub_ne_zero.mpr hp
  refine ⟨?_, ?_, ?_⟩ <;> (
    rw [lagInvarianceExpr_def, prolongLag_eq_coord _ hL]
    simp only [xiCoeff_timeDepX1, etaCoeff_timeDepX1, zeta1_timeDepX1, xiCoeff_nonlinX2,
      etaCoeff_nonlinX2, zeta1_nonlinX2, xiCoeff_nonlinX3, etaCoeff_nonlinX3, zeta1_nonlinX3,
      totalDerivPt1_const, lagPartialT_def, lagPartialTm_def, nonlinLag_def, deriv_const,
      lpU_nl hp, lpUm_nl hp, lpV_nl, lpVm_nl]; field_simp [hne]; ring)
/-- `nonlinLag` is globally infinitesimally invariant under `nonlinX4` (`∂_t`). -/
theorem lagInvarianceExpr_nonlinX4_nonlinLag (p : LagJet) :
    lagInvarianceExpr nonlinX4 nonlinLag p = 0 :=
  (noether_data_indep_t nonlinLag_indep_t).1 p

/-- Coordinate formula for `elsgoltsDeriv nonlinLag` on `z ∈ nonlinDODEDom`. -/
theorem elsgoltsDeriv_nonlinLag {z : DODEJet} (hz : z ∈ nonlinDODEDom) :
    elsgoltsDeriv nonlinLag z = -(2 * z.2.1.2.2.1 * z.2.2.2.2.1) / (z.2.1.2.1 - z.2.2.2.1) ^ 3 +
      2 * z.1.2.2.1 * z.2.1.2.2.1 / (z.1.2.1 - z.2.1.2.1) ^ 3 -
      totalDerivBar (fun r ↦ r.2.2.2.2 / (r.2.1.2.1 - r.2.2.2.1) ^ 2 +
        r.1.2.2 / (r.1.2.1 - r.2.1.2.1) ^ 2) z := by
  rw [elsgoltsDeriv_def, show (fun r : DiffIntJet ↦ lagPartialV nonlinLag (r.2.1, r.2.2) +
      lagPartialVm nonlinLag (r.1, r.2.1)) = fun r : DiffIntJet ↦ r.2.2.2.2 /
      (r.2.1.2.1 - r.2.2.2.1) ^ 2 + r.1.2.2 / (r.1.2.1 - r.2.1.2.1) ^ 2 from funext fun r ↦ by
      simp only [lpV_nl, lpVm_nl],
    lpU_nl (by simpa [dodeToLag_def, ptJet2To1_def] using hz.2),
    lpUm_nl (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hz.1)]
  simp [dodeToLag_def, dodeToLagPlus_def, ptJet2To1_def]
private lemma hd_vel_div_sq (v a u du m dm : ℝ) (hne : u - m ≠ 0) :
    HasDerivAt (fun s ↦ (v + s * a) / ((u + s * du) - (m + s * dm)) ^ 2)
      ((a * (u - m) - 2 * v * (du - dm)) / (u - m) ^ 3) 0 :=
  ((hd_lin v a).fun_div (((hd_lin u du).fun_sub (hd_lin m dm)).fun_pow 2)
    (by simpa using pow_ne_zero 2 hne)).congr_deriv
    (by simp only [add_zero, zero_mul, Nat.reduceSub, Nat.cast_ofNat]; field_simp [hne])
private lemma totalDerivBar_nonlinC1 {z : DODEJet} (hz : z ∈ nonlinDODEDom) :
    totalDerivBar (fun r : DiffIntJet ↦ r.2.2.2.2 / (r.2.1.2.1 - r.2.2.2.1) ^ 2 +
      r.1.2.2 / (r.1.2.1 - r.2.1.2.1) ^ 2) z =
      (z.2.2.2.2.2 / (z.2.1.2.1 - z.2.2.2.1) ^ 2 -
        2 * z.2.2.2.2.1 * (z.2.1.2.2.1 - z.2.2.2.2.1) / (z.2.1.2.1 - z.2.2.2.1) ^ 3) +
      (z.1.2.2.2 / (z.1.2.1 - z.2.1.2.1) ^ 2 -
        2 * z.1.2.2.1 * (z.1.2.2.1 - z.2.1.2.2.1) / (z.1.2.1 - z.2.1.2.1) ^ 3) := by
  have h1 := sub_ne_zero.mpr hz.1; have h2 := sub_ne_zero.mpr hz.2
  have hdiff : DifferentiableAt ℝ (fun r : DiffIntJet ↦ r.2.2.2.2 / (r.2.1.2.1 - r.2.2.2.1) ^ 2 +
      r.1.2.2 / (r.1.2.1 - r.2.1.2.1) ^ 2) (dodeToDiffInt z) :=
    (diffAt_fun_div (diffAt_clm (pV.comp dPm) _)
      ((diffAt_clm (pU.comp dP0 - pU.comp dPm) _).fun_pow 2)
      (pow_ne_zero 2 (by simp [dodeToDiffInt_def, ptJet2To1_def, h2]))).fun_add
    (diffAt_fun_div (diffAt_clm (pV.comp dP1) _)
      ((diffAt_clm (pU.comp dP1 - pU.comp dP0) _).fun_pow 2)
      (pow_ne_zero 2 (by simp [dodeToDiffInt_def, ptJet2To1_def, h1])))
  have hd := (hd_vel_div_sq z.2.2.2.2.1 z.2.2.2.2.2 z.2.1.2.1 z.2.1.2.2.1 z.2.2.2.1 z.2.2.2.2.1
    h2).fun_add (hd_vel_div_sq z.1.2.2.1 z.1.2.2.2 z.1.2.1 z.1.2.2.1 z.2.1.2.1 z.2.1.2.2.1 h1)
  exact totalDerivBar_of_hd hdiff
    (by simpa only [barCurve, pt1Tan] using hd.congr_deriv (by field_simp [h1, h2]))

/-- Noether conserved densities `C_1`, `C_2`, and `C_3` of `nonlinLag` for `X_1`–`X_3`. -/
theorem noetherDensityC_nonlin_elsgolts (r : DiffIntJet) :
    noetherDensityC nonlinX1 nonlinLag r =
        r.2.2.2.2 / (r.2.1.2.1 - r.2.2.2.1) ^ 2 + r.1.2.2 / (r.1.2.1 - r.2.1.2.1) ^ 2 ∧
      noetherDensityC nonlinX2 nonlinLag r = r.2.1.2.1 *
        (r.2.2.2.2 / (r.2.1.2.1 - r.2.2.2.1) ^ 2 + r.1.2.2 / (r.1.2.1 - r.2.1.2.1) ^ 2) ∧
      noetherDensityC nonlinX3 nonlinLag r = r.2.1.2.1 ^ 2 *
        (r.2.2.2.2 / (r.2.1.2.1 - r.2.2.2.1) ^ 2 + r.1.2.2 / (r.1.2.1 - r.2.1.2.1) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [noetherDensityC_def, xiCoeff_timeDepX1, etaCoeff_timeDepX1,
    xiCoeff_nonlinX2, etaCoeff_nonlinX2, xiCoeff_nonlinX3, etaCoeff_nonlinX3, lpV_nl, lpVm_nl] <;>
    ring
/-- Fluxes `P_1`, `P_2`, and `P_3` for `nonlinLag`, repairing the factor-of-2 typos in `P_2`,
`P_3`. -/
theorem noetherFluxP_nonlin_elsgolts {p : LagJet} (hp : p ∈ nonlinLagDom) :
    noetherFluxP nonlinX1 nonlinLag p = 2 * p.1.2.2 * p.2.2.2 / (p.1.2.1 - p.2.2.1) ^ 3 ∧
      noetherFluxP nonlinX2 nonlinLag p =
        (p.1.2.1 + p.2.2.1) * p.1.2.2 * p.2.2.2 / (p.1.2.1 - p.2.2.1) ^ 3 ∧
      noetherFluxP nonlinX3 nonlinLag p =
        2 * p.1.2.1 * p.2.2.1 * p.1.2.2 * p.2.2.2 / (p.1.2.1 - p.2.2.1) ^ 3 := by
  have hne := sub_ne_zero.mpr hp
  refine ⟨?_, ?_, ?_⟩ <;> simp only [noetherFluxP_def, xiCoeff_timeDepX1, etaCoeff_timeDepX1,
    zeta1_timeDepX1, xiCoeff_nonlinX2, etaCoeff_nonlinX2, zeta1_nonlinX2, xiCoeff_nonlinX3,
    etaCoeff_nonlinX3, zeta1_nonlinX3, lpUm_nl hp, lpVm_nl] <;> (field_simp [hne]; ring)
/-- Printed source flux formula for `X_2` carrying an extraneous factor of `2`. -/
noncomputable def nonlinP2Paper (p : LagJet) : ℝ :=
  (p.1.2.1 + p.2.2.1) * (2 * p.1.2.2 * p.2.2.2 / (p.1.2.1 - p.2.2.1) ^ 3)
/-- Printed source flux formula for `X_3` carrying an extraneous factor of `2`. -/
noncomputable def nonlinP3Paper (p : LagJet) : ℝ :=
  2 * p.1.2.1 * p.2.2.1 * (2 * p.1.2.2 * p.2.2.2 / (p.1.2.1 - p.2.2.1) ^ 3)
lemma nonlinP2Paper_def (p : LagJet) : nonlinP2Paper p =
    (p.1.2.1 + p.2.2.1) * (2 * p.1.2.2 * p.2.2.2 / (p.1.2.1 - p.2.2.1) ^ 3) := by rfl
lemma nonlinP3Paper_def (p : LagJet) : nonlinP3Paper p =
    2 * p.1.2.1 * p.2.2.1 * (2 * p.1.2.2 * p.2.2.2 / (p.1.2.1 - p.2.2.1) ^ 3) := by rfl

/-- Noether identities for `nonlinX1`–`nonlinX3` along `elsgoltsDeriv` on `nonlinDODEDom`. -/
theorem nonlin_dd_relations_elsgolts {τ : ℝ} {S : Set ℝ} {u : ℝ → ℝ}
    (hsol : IsDODESolutionOn (elsgoltsDeriv nonlinLag) τ S u)
    (hdom : ∀ t ∈ S, curveDODEJet u τ t ∈ nonlinDODEDom) (t : ℝ) (ht : t ∈ S) :
    totalDerivBar (noetherDensityC nonlinX1 nonlinLag) (curveDODEJet u τ t) =
        shiftDiffLag (noetherFluxP nonlinX1 nonlinLag) (curveDiffIntJet u τ t) ∧
    totalDerivBar (noetherDensityC nonlinX2 nonlinLag) (curveDODEJet u τ t) =
        shiftDiffLag (noetherFluxP nonlinX2 nonlinLag) (curveDiffIntJet u τ t) ∧
    totalDerivBar (noetherDensityC nonlinX3 nonlinLag) (curveDODEJet u τ t) =
        shiftDiffLag (noetherFluxP nonlinX3 nonlinLag) (curveDiffIntJet u τ t) := by
  have hz := hdom t ht; have h0 := (isDODESolutionOn_iff _ _ _ _).mp hsol t ht
  have hl : curveLagJet u τ t ∈ nonlinLagDom := by
    simpa [curveDODEJet_def, curveLagJet_def, curveJet2_def, curveJet1_def] using hz.2
  have hlp : curveLagJet u τ (t + τ) ∈ nonlinLagDom := by
    simpa [curveDODEJet_def, curveLagJet_def, curveJet2_def, curveJet1_def] using hz.1
  refine ⟨noether_curve (fun _ ↦ contDiffAt_nonlinLag) hl hlp (by simp) (by simp)
      (lagInvarianceExpr_nonlinX1_to_X3 hl).1
      (by rw [locallyExtremalExpr_def, xiCoeff_timeDepX1, h0]; ring),
    noether_curve (fun _ ↦ contDiffAt_nonlinLag) hl hlp (by simp)
      (by simp only [etaCoeff_nonlinX2]; exact differentiableAt_snd)
      (lagInvarianceExpr_nonlinX1_to_X3 hl).2.1
      (by rw [locallyExtremalExpr_def, xiCoeff_nonlinX2, h0]; ring),
    noether_curve (fun _ ↦ contDiffAt_nonlinLag) hl hlp (by simp)
      (by simp only [etaCoeff_nonlinX3]; exact (differentiableAt_snd (𝕜 := ℝ)).fun_pow 2)
      (lagInvarianceExpr_nonlinX1_to_X3 hl).2.2
      (by rw [locallyExtremalExpr_def, xiCoeff_nonlinX3, h0]; ring)⟩

/-- For `τ ≠ 0`, `u(t) = t` lies in `nonlinDODEDom` and solves `elsgoltsDeriv nonlinLag`. -/
theorem isDODESolutionOn_id_nonlin_elsgolts {τ : ℝ} (hτ : τ ≠ 0) :
    IsDODESolutionOn (elsgoltsDeriv nonlinLag) τ Set.univ id ∧
      ∀ t : ℝ, curveDODEJet id τ t ∈ nonlinDODEDom := by
  have hdom : ∀ t : ℝ, curveDODEJet id τ t ∈ nonlinDODEDom := fun t ↦ by
    simp only [curveDODEJet_def, curveJet2_def, id_eq]
    exact ⟨fun h ↦ hτ (by linarith), fun h ↦ hτ (by linarith)⟩
  refine ⟨(isDODESolutionOn_iff _ _ _ _).mpr fun t _ ↦ ?_, hdom⟩
  have hz := hdom t; rw [elsgoltsDeriv_nonlinLag hz, totalDerivBar_nonlinC1 hz]
  simp only [curveDODEJet_def, curveJet2_def, id_eq, deriv_id', deriv_const']; ring
private lemma curveLagJet_id_mem_nonlin {τ : ℝ} (hτ : τ ≠ 0) (s : ℝ) :
    curveLagJet id τ s ∈ nonlinLagDom := by
  simp only [curveLagJet_def, curveJet1_def, id_eq]; exact fun h ↦ hτ (by linarith)
/-- Counterexample (`u(t) = t`, `τ ≠ 0`) refuting `nonlinP2Paper` and `nonlinP3Paper`. -/
theorem nonlinPaper_dd_counterexamples {τ : ℝ} (hτ : τ ≠ 0) (t : ℝ) :
    totalDerivBar (noetherDensityC nonlinX2 nonlinLag) (curveDODEJet id τ t) ≠
        shiftDiffLag nonlinP2Paper (curveDiffIntJet id τ t) ∧
      totalDerivBar (noetherDensityC nonlinX3 nonlinLag) (curveDODEJet id τ 1) ≠
        shiftDiffLag nonlinP3Paper (curveDiffIntJet id τ 1) := by
  have hsol := isDODESolutionOn_id_nonlin_elsgolts hτ
  have hdd := fun s ↦ nonlin_dd_relations_elsgolts hsol.1 (fun x _ ↦ hsol.2 x) s (Set.mem_univ s)
  refine ⟨?_, ?_⟩
  · rw [(hdd t).2.1, shiftDiffLag_curve, shiftDiffLag_curve, (noetherFluxP_nonlin_elsgolts
      (curveLagJet_id_mem_nonlin hτ (t + τ))).2.1, (noetherFluxP_nonlin_elsgolts
      (curveLagJet_id_mem_nonlin hτ t)).2.1, nonlinP2Paper_def, nonlinP2Paper_def]
    simp only [curveLagJet_def, curveJet1_def, id_eq, deriv_id']; intro heq
    rw [show t + τ - (t + τ - τ) = τ by ring, show t - (t - τ) = τ by ring] at heq
    field_simp [hτ] at heq; ring_nf at heq; exact hτ (by linarith)
  · rw [(hdd 1).2.2, shiftDiffLag_curve, shiftDiffLag_curve, (noetherFluxP_nonlin_elsgolts
      (curveLagJet_id_mem_nonlin hτ (1 + τ))).2.2, (noetherFluxP_nonlin_elsgolts
      (curveLagJet_id_mem_nonlin hτ 1)).2.2, nonlinP3Paper_def, nonlinP3Paper_def]
    simp only [curveLagJet_def, curveJet1_def, id_eq, deriv_id']; intro heq
    rw [show 1 + τ - (1 + τ - τ) = τ by ring, show 1 - (1 - τ) = τ by ring] at heq
    field_simp [hτ] at heq; ring_nf at heq; exact hτ (by linarith)

/-- Conditional differential first integrals for `nonlinX1`–`nonlinX3` on `nonlinDODEDom`. -/
theorem nonlin_conditional_diff_first_integral {X : Manifold.PointVectorField 1}
    (hX : X = nonlinX1 ∨ X = nonlinX2 ∨ X = nonlinX3)
    {τ : ℝ} {S : Set ℝ} {u : ℝ → ℝ} (hS_open : IsOpen S) (hS_conn : IsPreconnected S)
    (hu : ContDiff ℝ 2 u) (hsol : IsDODESolutionOn (elsgoltsDeriv nonlinLag) τ S u)
    (hdom : ∀ t ∈ S, curveDODEJet u τ t ∈ nonlinDODEDom)
    (hcon : ∀ t ∈ S, shiftDiffLag (noetherFluxP X nonlinLag) (curveDiffIntJet u τ t) = 0) :
    (∀ t ∈ S, totalDerivBar (noetherDensityC X nonlinLag) (curveDODEJet u τ t) = 0) ∧
      ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ S → t₂ ∈ S →
        noetherDensityC X nonlinLag (curveDiffIntJet u τ t₁) =
          noetherDensityC X nonlinLag (curveDiffIntJet u τ t₂) := by
  have hbar : ∀ t ∈ S, totalDerivBar (noetherDensityC X nonlinLag) (curveDODEJet u τ t) = 0 := by
    intro t ht; rw [← hcon t ht]
    rcases hX with rfl | rfl | rfl
    · exact (nonlin_dd_relations_elsgolts hsol hdom t ht).1
    · exact (nonlin_dd_relations_elsgolts hsol hdom t ht).2.1
    · exact (nonlin_dd_relations_elsgolts hsol hdom t ht).2.2
  refine ⟨hbar, const_of_totalDerivBar_zero hS_open hS_conn hu (fun t ht ↦ ?_) hbar⟩
  have hr : curveDiffIntJet u τ t ∈ nonlinDiffIntDom := by
    simpa [curveDODEJet_def, curveDiffIntJet_def, curveJet2_def, curveJet1_def] using hdom t ht
  exact differentiableAt_noetherDensityC (contDiffAt_nonlinLag hr.2) (contDiffAt_nonlinLag hr.1)
    (by rcases hX with rfl | rfl | rfl <;> simp)
    (by rcases hX with rfl | rfl | rfl
        · simp [etaCoeff_timeDepX1]
        · simp only [etaCoeff_nonlinX2]; exact differentiableAt_snd
        · simp only [etaCoeff_nonlinX3]; exact (differentiableAt_snd (𝕜 := ℝ)).fun_pow 2)
/-- On `nonlinDiffIntDom`, vanishing of the printed fluxes agrees with the repaired fluxes. -/
theorem shiftDiffLag_nonlinPaper_eq_zero_iff {r : DiffIntJet} (hr : r ∈ nonlinDiffIntDom) :
    (shiftDiffLag nonlinP2Paper r = 0 ↔ shiftDiffLag (noetherFluxP nonlinX2 nonlinLag) r = 0) ∧
      (shiftDiffLag nonlinP3Paper r = 0 ↔ shiftDiffLag (noetherFluxP nonlinX3 nonlinLag) r = 0) :=
  ⟨by rw [show shiftDiffLag nonlinP2Paper r = 2 * shiftDiffLag (noetherFluxP nonlinX2 nonlinLag) r
        by simp only [shiftDiffLag_def, nonlinP2Paper_def,
            (noetherFluxP_nonlin_elsgolts (p := (r.1, r.2.1)) hr.1).2.1,
            (noetherFluxP_nonlin_elsgolts (p := (r.2.1, r.2.2)) hr.2).2.1]; ring,
        mul_eq_zero]; simp,
   by rw [show shiftDiffLag nonlinP3Paper r = 2 * shiftDiffLag (noetherFluxP nonlinX3 nonlinLag) r
        by simp only [shiftDiffLag_def, nonlinP3Paper_def,
            (noetherFluxP_nonlin_elsgolts (p := (r.1, r.2.1)) hr.1).2.2,
            (noetherFluxP_nonlin_elsgolts (p := (r.2.1, r.2.2)) hr.2).2.2]; ring,
        mul_eq_zero]; simp⟩

/-- Horizontal first integral `I_4 = u̇ u̇⁺ / (u⁺ - u)²` for `nonlinLag`. -/
noncomputable def nonlinI4 (r : DiffIntJet) : ℝ := r.2.1.2.2 * r.1.2.2 / (r.1.2.1 - r.2.1.2.1) ^ 2
lemma nonlinI4_def (r : DiffIntJet) :
    nonlinI4 r = r.2.1.2.2 * r.1.2.2 / (r.1.2.1 - r.2.1.2.1) ^ 2 := by rfl
/-- The horizontal variational derivative `horizVarDeriv nonlinLag` equals `D̄ I_4`. -/
theorem horizVarDeriv_nonlinLag (z : DODEJet) :
    horizVarDeriv nonlinLag z = totalDerivBar nonlinI4 z := by
  rw [horizVarDeriv_def, show (fun r : DiffIntJet ↦ r.2.1.2.2 * (lagPartialV nonlinLag
      (r.2.1, r.2.2) + lagPartialVm nonlinLag (r.1, r.2.1)) - nonlinLag (r.2.1, r.2.2)) =
      nonlinI4 from funext fun r ↦ by
      simp only [lpV_nl, lpVm_nl, nonlinLag_def, nonlinI4_def]; ring,
    lagPartialT_def, lagPartialTm_def]
  simp only [nonlinLag_def, deriv_const]; ring
/-- The Noether flux `noetherFluxP nonlinX4 nonlinLag` vanishes identically. -/
theorem noetherFluxP_nonlinX4_nonlinLag (p : LagJet) : noetherFluxP nonlinX4 nonlinLag p = 0 :=
  (noether_data_indep_t nonlinLag_indep_t).2.1 p
/-- The Noether density `noetherDensityC nonlinX4 nonlinLag` equals `-nonlinI4`. -/
theorem noetherDensityC_nonlinX4_nonlinLag (r : DiffIntJet) :
    noetherDensityC nonlinX4 nonlinLag r = -nonlinI4 r := by
  have h := (noether_data_indep_t nonlinLag_indep_t).2.2.2 r; rw [← nonlinX4_def] at h
  rw [h, nonlinLag_def, lpV_nl, lpVm_nl, nonlinI4_def]; ring
/-- Counterexample in `nonlinDiffIntDom` refuting `C_4 = I_4` (true relation: `C_4 = -I_4`). -/
theorem noetherDensityC_nonlinX4_ne_nonlinI4 :
    ∃ r : DiffIntJet, r ∈ nonlinDiffIntDom ∧ noetherDensityC nonlinX4 nonlinLag r = -nonlinI4 r ∧
      noetherDensityC nonlinX4 nonlinLag r ≠ nonlinI4 r := by
  refine ⟨((0, 1, 1), (0, 0, 1), (0, -1, 0)), ⟨by norm_num, by norm_num⟩,
    noetherDensityC_nonlinX4_nonlinLag _, ?_⟩
  rw [noetherDensityC_nonlinX4_nonlinLag, nonlinI4_def]; norm_num
/-- `nonlinI4` satisfies the total-derivative equation along `horizVarDeriv nonlinLag = 0`. -/
theorem satisfiesDiffFirstIntegralEqOn_nonlinI4 (τ : ℝ) (S : Set ℝ) :
    SatisfiesDiffFirstIntegralEqOn (horizVarDeriv nonlinLag) τ S nonlinI4 :=
  (satisfiesDiffFirstIntegralEqOn_def _ _ _ _).mpr fun u _ hsol t ht ↦ by
    rw [← horizVarDeriv_nonlinLag]; exact (isDODESolutionOn_iff _ _ _ _).mp hsol t ht
/-- `nonlinI4` is constant on connected `C²` solutions of `horizVarDeriv` with `u⁺ ≠ u`. -/
theorem nonlinI4_const_on_horiz_sol {τ : ℝ} {S : Set ℝ} (hS_open : IsOpen S)
    (hS_conn : IsPreconnected S) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hdom : ∀ t ∈ S, u (t + τ) ≠ u t)
    (hsol : IsDODESolutionOn (horizVarDeriv nonlinLag) τ S u)
    ⦃t₁ t₂ : ℝ⦄ (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) :
    nonlinI4 (curveDiffIntJet u τ t₁) = nonlinI4 (curveDiffIntJet u τ t₂) :=
  const_of_totalDerivBar_zero hS_open hS_conn hu (fun t ht ↦ by
    rw [funext nonlinI4_def]
    exact diffAt_fun_div ((diffAt_clm (pV.comp dP0) _).fun_mul (diffAt_clm (pV.comp dP1) _))
      ((diffAt_clm (pU.comp dP1 - pU.comp dP0) _).fun_pow 2)
      (pow_ne_zero 2 (sub_ne_zero.mpr (by
        simpa [curveDiffIntJet_def, curveJet1_def] using hdom t ht))))
    (fun t ht ↦ by
      rw [← horizVarDeriv_nonlinLag]; exact (isDODESolutionOn_iff _ _ _ _).mp hsol t ht) ht₁ ht₂

/-! ### 4. Degenerate Lagrangian function -/
/-- Degenerate delay Lagrangian `L = (u - u⁻)/(t - t⁻) u̇`. -/
noncomputable def degenLag (p : LagJet) : ℝ := (p.1.2.1 - p.2.2.1) / (p.1.1 - p.2.1) * p.1.2.2
lemma degenLag_def (p : LagJet) :
    degenLag p = (p.1.2.1 - p.2.2.1) / (p.1.1 - p.2.1) * p.1.2.2 := by rfl
/-- Non-degenerate time domain `{p | t ≠ t⁻}` for `degenLag`. -/
abbrev degenLagDom : Set LagJet := {p : LagJet | p.1.1 ≠ p.2.1}
/-- Non-degenerate three-point domain `{z | t⁺ ≠ t ∧ t ≠ t⁻}` for `degenLag`. -/
abbrev degenDODEDom : Set DODEJet := {z : DODEJet | z.1.1 ≠ z.2.1.1 ∧ z.2.1.1 ≠ z.2.2.1}
private lemma degen_cd_p (u : ℝ → ℝ) (τ t : ℝ) :
    (curveDODEJet u τ t).1.1 - (curveDODEJet u τ t).2.1.1 = τ := by
  simp [curveDODEJet_def, curveJet2_def]
private lemma degen_cd_m (u : ℝ → ℝ) (τ t : ℝ) :
    (curveDODEJet u τ t).2.1.1 - (curveDODEJet u τ t).2.2.1 = τ := by
  simp [curveDODEJet_def, curveJet2_def]
/-- `degenLag` is `C²` at every point `p ∈ degenLagDom` (`t ≠ t⁻`). -/
theorem contDiffAt_degenLag {p : LagJet} (hp : p ∈ degenLagDom) : ContDiffAt ℝ 2 degenLag p := by
  rw [funext degenLag_def]
  exact (((pU.comp lQ).contDiff.contDiffAt.sub (pU.comp lQm).contDiff.contDiffAt).div
    ((pT.comp lQ).contDiff.contDiffAt.sub (pT.comp lQm).contDiff.contDiffAt)
    (sub_ne_zero.mpr hp)).mul (pV.comp lQ).contDiff.contDiffAt
private lemma lpT_dg {p : LagJet} (hp : p ∈ degenLagDom) :
    lagPartialT degenLag p = -(p.1.2.1 - p.2.2.1) / (p.1.1 - p.2.1) ^ 2 * p.1.2.2 := by
  rw [lagPartialT_def]; simp only [degenLag_def]; have hne := sub_ne_zero.mpr hp
  rw [(((hasDerivAt_const p.1.1 (p.1.2.1 - p.2.2.1)).fun_div
    ((hasDerivAt_id' p.1.1).sub_const p.2.1) hne).mul_const p.1.2.2).deriv]
  field_simp [hne]; ring
private lemma lpTm_dg {p : LagJet} (hp : p ∈ degenLagDom) :
    lagPartialTm degenLag p = (p.1.2.1 - p.2.2.1) / (p.1.1 - p.2.1) ^ 2 * p.1.2.2 := by
  rw [lagPartialTm_def]; simp only [degenLag_def]; have hne := sub_ne_zero.mpr hp
  rw [(((hasDerivAt_const p.2.1 (p.1.2.1 - p.2.2.1)).fun_div
    ((hasDerivAt_id' p.2.1).const_sub p.1.1) hne).mul_const p.1.2.2).deriv]
  field_simp [hne]; ring
private lemma lpU_dg (p : LagJet) : lagPartialU degenLag p = p.1.2.2 / (p.1.1 - p.2.1) := by
  rw [lagPartialU_def]; simp only [degenLag_def]
  convert ((((hasDerivAt_id' p.1.2.1).sub_const p.2.2.1).div_const _).mul_const p.1.2.2).deriv
    using 1; ring
private lemma lpUm_dg (p : LagJet) : lagPartialUm degenLag p = -p.1.2.2 / (p.1.1 - p.2.1) := by
  rw [lagPartialUm_def]; simp only [degenLag_def]
  convert ((((hasDerivAt_id' p.2.2.1).const_sub p.1.2.1).div_const _).mul_const p.1.2.2).deriv
    using 1; ring
private lemma lpV_dg (p : LagJet) : lagPartialV degenLag p = (p.1.2.1 - p.2.2.1) / (p.1.1 - p.2.1)
  := by rw [lagPartialV_def]; simp only [degenLag_def]; simp [((hasDerivAt_id' p.1.2.2).const_mul
    ((p.1.2.1 - p.2.2.1) / (p.1.1 - p.2.1))).deriv]
private lemma lpVm_dg (p : LagJet) : lagPartialVm degenLag p = 0 := by
  rw [lagPartialVm_def]; simp [degenLag_def]

/-- Coordinate formula for `elsgoltsDeriv degenLag` on `z ∈ degenDODEDom`. -/
theorem elsgoltsDeriv_degenLag {z : DODEJet} (hz : z ∈ degenDODEDom) :
    elsgoltsDeriv degenLag z = -z.1.2.2.1 / (z.1.1 - z.2.1.1) + z.2.2.2.2.1 / (z.2.1.1 - z.2.2.1)
  := by
  rw [elsgoltsDeriv_def, show (fun r : DiffIntJet ↦ lagPartialV degenLag (r.2.1, r.2.2) +
      lagPartialVm degenLag (r.1, r.2.1)) = fun r : DiffIntJet ↦ (pU.comp dP0 - pU.comp dPm) r /
      (r.2.1.1 - r.2.2.1) from funext fun r ↦ by simp [lpV_dg, lpVm_dg],
    totalDerivBar_clm_div_dt (d := z.2.1.2.2.1 - z.2.2.2.2.1) _ hz.2 (by simp [dtTangent1_def]),
    lpU_dg, lpUm_dg]
  simp only [dodeToLag_def, dodeToLagPlus_def, ptJet2To1_def]; ring
/-- On constant delay `τ ≠ 0`, `elsgoltsDeriv degenLag = 0` reduces to `u̇⁺ = u̇⁻`. -/
theorem elsgoltsDeriv_degenLag_const_delay_iff {z : DODEJet} {τ : ℝ} (hτ : τ ≠ 0)
    (hp : z.1.1 - z.2.1.1 = τ) (hm : z.2.1.1 - z.2.2.1 = τ) :
    elsgoltsDeriv degenLag z = 0 ↔ z.1.2.2.1 = z.2.2.2.2.1 := by
  rw [elsgoltsDeriv_degenLag ⟨fun h ↦ hτ (by linarith), fun h ↦ hτ (by linarith)⟩, hp, hm,
    show -z.1.2.2.1 / τ + z.2.2.2.2.1 / τ = (z.2.2.2.2.1 - z.1.2.2.1) / τ by ring,
    div_eq_zero_iff, or_iff_left hτ, sub_eq_zero, eq_comm]
private lemma degen_cd_els {τ t : ℝ} {u : ℝ → ℝ} (hτ : τ ≠ 0) {S : Set ℝ}
    (hsol : IsDODESolutionOn (elsgoltsDeriv degenLag) τ S u) (ht : t ∈ S) :
    deriv u (t + τ) = deriv u (t - τ) := by
  simpa [curveDODEJet_def, curveJet2_def] using (elsgoltsDeriv_degenLag_const_delay_iff hτ
    (degen_cd_p u τ t) (degen_cd_m u τ t)).mp ((isDODESolutionOn_iff _ _ _ _).mp hsol t ht)
/-- Repaired `δL/δt` (`u - u⁻`, not `\dot{u} - u^-` as printed in ). -/
theorem horizVarDeriv_degenLag {z : DODEJet} (hz : z ∈ degenDODEDom) :
    horizVarDeriv degenLag z = -z.2.1.2.2.1 * (z.2.1.2.1 - z.2.2.2.1) / (z.2.1.1 - z.2.2.1) ^ 2 +
      z.1.2.2.1 * (z.1.2.1 - z.2.1.2.1) / (z.1.1 - z.2.1.1) ^ 2 := by
  rw [horizVarDeriv_def, show (fun r : DiffIntJet ↦ r.2.1.2.2 * (lagPartialV degenLag
      (r.2.1, r.2.2) + lagPartialVm degenLag (r.1, r.2.1)) - degenLag (r.2.1, r.2.2)) = 0 from
      funext fun r ↦ by simp only [lpV_dg, lpVm_dg, degenLag_def, Pi.zero_apply]; ring,
    totalDerivBar_zero, lpT_dg (by simpa [dodeToLag_def, ptJet2To1_def] using hz.2),
    lpTm_dg (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hz.1)]
  simp only [dodeToLag_def, dodeToLagPlus_def, ptJet2To1_def]; ring
/-- On constant delay `τ ≠ 0`, `horizVarDeriv degenLag = 0` gives `(u⁺ - u)u̇⁺ = (u - u⁻)u̇`. -/
theorem horizVarDeriv_degenLag_const_delay_iff {z : DODEJet} {τ : ℝ} (hτ : τ ≠ 0)
    (hp : z.1.1 - z.2.1.1 = τ) (hm : z.2.1.1 - z.2.2.1 = τ) :
    horizVarDeriv degenLag z = 0 ↔
      (z.1.2.1 - z.2.1.2.1) * z.1.2.2.1 = (z.2.1.2.1 - z.2.2.2.1) * z.2.1.2.2.1 := by
  rw [horizVarDeriv_degenLag ⟨fun h ↦ hτ (by linarith), fun h ↦ hτ (by linarith)⟩, hp, hm,
    show -z.2.1.2.2.1 * (z.2.1.2.1 - z.2.2.2.1) / τ ^ 2 +
        z.1.2.2.1 * (z.1.2.1 - z.2.1.2.1) / τ ^ 2 =
      ((z.1.2.1 - z.2.1.2.1) * z.1.2.2.1 - (z.2.1.2.1 - z.2.2.2.1) * z.2.1.2.2.1) / τ ^ 2 by ring,
    div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hτ), sub_eq_zero]
/-- Printed source horizontal equation with `\dot{u} - u^-` typo. -/
def degenHorizEqPaper (z : DODEJet) : ℝ :=
  (z.1.2.1 - z.2.1.2.1) * z.1.2.2.1 - (z.2.1.2.2.1 - z.2.2.2.1) * z.2.1.2.2.1
lemma degenHorizEqPaper_def (z : DODEJet) : degenHorizEqPaper z =
    (z.1.2.1 - z.2.1.2.1) * z.1.2.2.1 - (z.2.1.2.2.1 - z.2.2.2.1) * z.2.1.2.2.1 := by rfl
/-- Counterexample (`u(t) = t`, `τ ≠ 0`) refuting the printed `\dot{u} - u^-` equation. -/
theorem degenHorizEqPaper_counterexample {τ : ℝ} (hτ : τ ≠ 0) :
    IsDODESolutionOn (horizVarDeriv degenLag) τ Set.univ id ∧
      degenHorizEqPaper (curveDODEJet id τ 0) ≠ 0 := by
  refine ⟨(isDODESolutionOn_iff _ _ _ _).mpr fun t _ ↦ ?_,
    by simp [degenHorizEqPaper, curveDODEJet_def, curveJet2_def]⟩
  rw [horizVarDeriv_degenLag_const_delay_iff hτ (degen_cd_p id τ t) (degen_cd_m id τ t)]
  simp [curveDODEJet_def, curveJet2_def]

/-- Dependent-variable translation generator `X_1 = ∂_u` for `degenLag`. -/
abbrev degenX1 : Manifold.PointVectorField 1 := timeDepX1
/-- Time-proportional dependent-variable shift generator `X_2 = t ∂_u`. -/
def degenX2 : Manifold.PointVectorField 1 := mkProjectableSymmetry (fun _ ↦ 0) (fun t _ ↦ t)
/-- Independent-variable translation generator `X_3 = ∂_t` for `degenLag`. -/
abbrev degenX3 : Manifold.PointVectorField 1 := nonlinX4
/-- Joint scaling generator `X_4 = 2t ∂_t + u ∂_u`. -/
def degenX4 : Manifold.PointVectorField 1 := mkPointSymmetry (fun t _ ↦ 2 * t) (fun _ u ↦ u)
lemma degenX2_def : degenX2 = mkProjectableSymmetry (fun _ ↦ 0) (fun t _ ↦ t) := by rfl
lemma degenX4_def : degenX4 = mkPointSymmetry (fun t _ ↦ 2 * t) (fun _ u ↦ u) := by rfl
@[simp] lemma xiCoeff_degenX2 (t u : ℝ) : xiCoeff degenX2 t u = 0 := by
  rw [degenX2_def, xiCoeff_mkProjectableSymmetry]
@[simp] lemma etaCoeff_degenX2 (t u : ℝ) : etaCoeff degenX2 t u = t := by
  rw [degenX2_def, etaCoeff_mkProjectableSymmetry]
@[simp] lemma zeta1_degenX2 (t u v : ℝ) : zeta1 degenX2 t u v = 1 := by
  rw [zeta1_of_hd xiCoeff_degenX2 etaCoeff_degenX2 (differentiableAt_const 0)
    differentiableAt_fst (hasDerivAt_const 0 0) (hd_add1 t)]; ring
@[simp] lemma xiCoeff_degenX4 (t u : ℝ) : xiCoeff degenX4 t u = 2 * t := by
  rw [degenX4_def, xiCoeff_mkPointSymmetry]
@[simp] lemma etaCoeff_degenX4 (t u : ℝ) : etaCoeff degenX4 t u = u := by
  rw [degenX4_def, etaCoeff_mkPointSymmetry]
@[simp] lemma zeta1_degenX4 (t u v : ℝ) : zeta1 degenX4 t u v = -v := by
  rw [zeta1_of_hd xiCoeff_degenX4 etaCoeff_degenX4 (differentiableAt_fst.const_mul 2)
    differentiableAt_snd (by simpa using (hd_add1 t).const_mul 2) (hd_lin u v)]; ring

/-- `degenLag` is infinitesimally invariant under `degenX1` (`∂_u`) on `degenLagDom`. -/
theorem lagInvarianceExpr_degenX1_degenLag {p : LagJet} (hp : p ∈ degenLagDom) :
    lagInvarianceExpr degenX1 degenLag p = 0 := by
  have hL := (contDiffAt_degenLag hp).differentiableAt (by norm_num)
  rw [lagInvarianceExpr_def, prolongLag_eq_coord _ hL, xiCoeff_timeDepX1, xiCoeff_timeDepX1,
    etaCoeff_timeDepX1, etaCoeff_timeDepX1, zeta1_timeDepX1, zeta1_timeDepX1, lpU_dg, lpUm_dg]
  simp only [xiCoeff_timeDepX1, totalDerivPt1_const]; ring
/-- The Noether density `noetherDensityC degenX1 degenLag` equals `(u - u⁻) / (t - t⁻)`. -/
theorem noetherDensityC_degenX1_degenLag (r : DiffIntJet) :
    noetherDensityC degenX1 degenLag r = (r.2.1.2.1 - r.2.2.2.1) / (r.2.1.1 - r.2.2.1) := by
  rw [noetherDensityC_def, xiCoeff_timeDepX1, etaCoeff_timeDepX1, lpV_dg, lpVm_dg]; ring
/-- The Noether flux `noetherFluxP degenX1 degenLag` equals `-u̇ / (t - t⁻)`. -/
theorem noetherFluxP_degenX1_degenLag (p : LagJet) :
    noetherFluxP degenX1 degenLag p = -p.1.2.2 / (p.1.1 - p.2.1) := by
  rw [noetherFluxP_def, xiCoeff_timeDepX1, etaCoeff_timeDepX1, zeta1_timeDepX1, lpUm_dg, lpVm_dg]
  ring
/-- Constant-delay reduced density `\tilde{C}_1 = u - u⁻` for `X_1`. -/
def degenC1Tilde (r : DiffIntJet) : ℝ := r.2.1.2.1 - r.2.2.2.1
/-- Constant-delay reduced flux `\tilde{P}_1 = -u̇` for `X_1`. -/
def degenP1Tilde (p : LagJet) : ℝ := -p.1.2.2
/-- Differential first integral `I_1 = (u⁺ - u⁻) / (t - t⁻)` for `elsgoltsDeriv degenLag`. -/
noncomputable def degenI1 (r : DiffIntJet) : ℝ := (r.1.2.1 - r.2.2.2.1) / (r.2.1.1 - r.2.2.1)
/-- Constant-delay reduced differential first integral `\tilde{I}_1 = u⁺ - u⁻`. -/
def degenI1Tilde (r : DiffIntJet) : ℝ := r.1.2.1 - r.2.2.2.1
lemma degenC1Tilde_def (r : DiffIntJet) : degenC1Tilde r = r.2.1.2.1 - r.2.2.2.1 := by rfl
lemma degenP1Tilde_def (p : LagJet) : degenP1Tilde p = -p.1.2.2 := by rfl
lemma degenI1_def (r : DiffIntJet) :
    degenI1 r = (r.1.2.1 - r.2.2.2.1) / (r.2.1.1 - r.2.2.1) := by rfl
lemma degenI1Tilde_def (r : DiffIntJet) : degenI1Tilde r = r.1.2.1 - r.2.2.2.1 := by rfl
private lemma curveLagJet_mem_degen {u : ℝ → ℝ} {τ : ℝ} (hτ : τ ≠ 0) (s : ℝ) :
    curveLagJet u τ s ∈ degenLagDom := by
  simp only [curveLagJet_def, curveJet1_def]; intro h; exact hτ (by linarith)
/-- Full and reduced Noether identities for `degenX1` on `elsgoltsDeriv degenLag` (`τ ≠ 0`). -/
theorem degenX1_dd_relations {τ : ℝ} {S : Set ℝ} {u : ℝ → ℝ} (hτ : τ ≠ 0)
    (hsol : IsDODESolutionOn (elsgoltsDeriv degenLag) τ S u) (t : ℝ) (ht : t ∈ S) :
    totalDerivBar (noetherDensityC degenX1 degenLag) (curveDODEJet u τ t) =
        shiftDiffLag (noetherFluxP degenX1 degenLag) (curveDiffIntJet u τ t) ∧
      totalDerivBar degenC1Tilde (curveDODEJet u τ t) =
        shiftDiffLag degenP1Tilde (curveDiffIntJet u τ t) := by
  have hbar : totalDerivBar degenC1Tilde (curveDODEJet u τ t) = deriv u t - deriv u (t - τ) := by
    rw [show degenC1Tilde = fun r : DiffIntJet ↦ (pU.comp dP0 - pU.comp dPm) r from rfl,
      totalDerivBar_def, (pU.comp dP0 - pU.comp dPm).fderiv]
    simp [curveDODEJet_def, curveJet2_def, dtTangent1_def]
  refine ⟨noether_curve (fun _ ↦ contDiffAt_degenLag) (curveLagJet_mem_degen hτ t)
    (curveLagJet_mem_degen hτ (t + τ)) (by simp) (by simp)
    (lagInvarianceExpr_degenX1_degenLag (curveLagJet_mem_degen hτ t))
    (by rw [locallyExtremalExpr_def, xiCoeff_timeDepX1, etaCoeff_timeDepX1,
      (isDODESolutionOn_iff _ _ _ _).mp hsol t ht]; ring), ?_⟩
  rw [hbar, shiftDiffLag_curve, degenP1Tilde, degenP1Tilde]
  simp only [curveLagJet_def, curveJet1_def, degen_cd_els hτ hsol ht]; ring
/-- For `τ ≠ 0`, `(S_+ - 1) P_1` equals `D̄ (-(u⁺ - u) / (t - t⁻))` on constant-delay jets. -/
theorem shiftDiffLag_degenP1_eq_totalDerivBar {z : DODEJet} {τ : ℝ} (hτ : τ ≠ 0)
    (hp : z.1.1 - z.2.1.1 = τ) (hm : z.2.1.1 - z.2.2.1 = τ) :
    shiftDiffLag (noetherFluxP degenX1 degenLag) (dodeToDiffInt z) =
      totalDerivBar (fun r ↦ -(r.1.2.1 - r.2.1.2.1) / (r.2.1.1 - r.2.2.1)) z := by
  rw [show (fun r : DiffIntJet ↦ -(r.1.2.1 - r.2.1.2.1) / (r.2.1.1 - r.2.2.1)) =
      fun r ↦ (-(pU.comp dP1 - pU.comp dP0)) r / (r.2.1.1 - r.2.2.1) from rfl,
    totalDerivBar_clm_div_dt (d := -(z.1.2.2.1 - z.2.1.2.2.1)) _ (fun h ↦ hτ (by linarith))
      (by simp [dtTangent1_def]),
    shiftDiffLag_def, noetherFluxP_degenX1_degenLag, noetherFluxP_degenX1_degenLag]
  simp only [dodeToDiffInt_def, ptJet2To1_def, hp, hm]; ring
/-- For `τ ≠ 0`, `degenI1` and `degenI1Tilde` are differential first integrals. -/
theorem isDifferentialFirstIntegralOn_degenI1 {τ : ℝ} (hτ : τ ≠ 0) :
    IsDifferentialFirstIntegralOn (elsgoltsDeriv degenLag) τ Set.univ degenI1 ∧
      IsDifferentialFirstIntegralOn (elsgoltsDeriv degenLag) τ Set.univ degenI1Tilde := by
  have h1 : IsDifferentialFirstIntegralOn (elsgoltsDeriv degenLag) τ Set.univ degenI1 := by
    refine isDifferentialFirstIntegralOn_of_totalDerivBar_eq_zero isOpen_univ isPreconnected_univ
      (fun u _ t _ ↦ diffAt_fun_div (diffAt_clm (pU.comp dP1 - pU.comp dPm) _)
        (diffAt_clm (pT.comp dP0 - pT.comp dPm) _)
        (by simp [curveDiffIntJet_def, curveJet1_def, hτ]))
      ((satisfiesDiffFirstIntegralEqOn_def _ _ _ _).mpr fun u _ hsol t ht ↦ ?_)
    have hne : (curveDODEJet u τ t).2.1.1 ≠ (curveDODEJet u τ t).2.2.1 := by
      simp only [curveDODEJet_def, curveJet2_def]; intro h; exact hτ (by linarith)
    rw [show degenI1 = fun r : DiffIntJet ↦ (pU.comp dP1 - pU.comp dPm) r / (r.2.1.1 - r.2.2.1)
        from rfl, totalDerivBar_clm_div_dt (d := 0) _ hne
        (by simp [dtTangent1_def, curveDODEJet_def, curveJet2_def, degen_cd_els hτ hsol ht]),
      zero_div]
  refine ⟨h1, ?_⟩
  rw [isDifferentialFirstIntegralOn_def] at h1 ⊢; intro u hu hsol t₁ t₂ ht₁ ht₂
  have h := h1 hu hsol ht₁ ht₂
  simp only [degenI1, curveDiffIntJet_def, curveJet1_def, sub_sub_cancel, degenI1Tilde] at h ⊢
  exact (div_left_inj₀ hτ).mp h

/-- Repaired difference first integral `J_1 = -(u̇ + u̇⁻) / (t - t⁻)` for `degenLag`. -/
noncomputable def degenJ1Repaired (w : DiffceIntJet) : ℝ :=
  -(w.1.2.2.1 + w.2.2.2.1) / (w.1.1 - w.2.1)
/-- Repaired reduced difference first integral `\tilde{J}_1 = u̇ + u̇⁻` for `degenLag`. -/
def degenJ1TildeRepaired (w : DiffceIntJet) : ℝ := w.1.2.2.1 + w.2.2.2.1
/-- Printed source difference formula `J_1 = (u̇ - u̇⁻) / (t - t⁻)` with sign error. -/
noncomputable def degenJ1Paper (w : DiffceIntJet) : ℝ := (w.1.2.2.1 - w.2.2.2.1) / (w.1.1 - w.2.1)
/-- Printed source reduced formula `\tilde{J}_1 = u̇ - u̇⁻` with sign error. -/
def degenJ1TildePaper (w : DiffceIntJet) : ℝ := w.1.2.2.1 - w.2.2.2.1
lemma degenJ1Repaired_def (w : DiffceIntJet) :
    degenJ1Repaired w = -(w.1.2.2.1 + w.2.2.2.1) / (w.1.1 - w.2.1) := by rfl
lemma degenJ1TildeRepaired_def (w : DiffceIntJet) :
    degenJ1TildeRepaired w = w.1.2.2.1 + w.2.2.2.1 := by rfl
lemma degenJ1Paper_def (w : DiffceIntJet) :
    degenJ1Paper w = (w.1.2.2.1 - w.2.2.2.1) / (w.1.1 - w.2.1) := by rfl
lemma degenJ1TildePaper_def (w : DiffceIntJet) :
    degenJ1TildePaper w = w.1.2.2.1 - w.2.2.2.1 := by rfl
/-- For `τ ≠ 0`, `D̄ C_1` equals `(S_+ - 1) (u̇⁻ / (t - t⁻))` on constant-delay jets. -/
theorem totalDerivBar_degenC1_eq_shiftDiff {z : DODEJet} {τ : ℝ} (hτ : τ ≠ 0)
    (hp : z.1.1 - z.2.1.1 = τ) (hm : z.2.1.1 - z.2.2.1 = τ) :
    totalDerivBar (noetherDensityC degenX1 degenLag) z =
      shiftDiff2 (fun w : DiffceIntJet ↦ w.2.2.2.1 / (w.1.1 - w.2.1)) z := by
  rw [show noetherDensityC degenX1 degenLag =
      fun r : DiffIntJet ↦ (pU.comp dP0 - pU.comp dPm) r / (r.2.1.1 - r.2.2.1) from
      funext noetherDensityC_degenX1_degenLag,
    totalDerivBar_clm_div_dt (d := z.2.1.2.2.1 - z.2.2.2.2.1) _ (fun h ↦ hτ (by linarith))
      (by simp [dtTangent1_def]), shiftDiff2_def, hp, hm]; ring
/-- For `τ ≠ 0`, `degenJ1Repaired` and `degenJ1TildeRepaired` are difference first integrals. -/
theorem isDifferenceFirstIntegralOn_degenJ1Repaired {τ : ℝ} (hτ : τ ≠ 0) :
    IsDifferenceFirstIntegralOn (elsgoltsDeriv degenLag) τ Set.univ degenJ1Repaired ∧
      IsDifferenceFirstIntegralOn (elsgoltsDeriv degenLag) τ Set.univ degenJ1TildeRepaired := by
  refine ⟨?_, ?_⟩ <;>
    (rw [isDifferenceFirstIntegralOn_def]; intro u _ hsol t ht;
      simp only [shiftDiff2_def, degenJ1Repaired, degenJ1TildeRepaired, curveDODEJet_def,
        curveJet2_def, add_sub_cancel_left]; rw [degen_cd_els hτ hsol ht]; ring)
/-- Counterexample trajectory `u(t) = sin(π t / τ)` solving `elsgoltsDeriv degenLag = 0`. -/
noncomputable def degenJ1Counterexample (τ t : ℝ) : ℝ := Real.sin (Real.pi * t / τ)
lemma degenJ1Counterexample_def (τ t : ℝ) :
    degenJ1Counterexample τ t = Real.sin (Real.pi * t / τ) := by rfl
private lemma deriv_degenJ1Counterexample (τ t : ℝ) :
    deriv (degenJ1Counterexample τ) t = (Real.pi / τ) * Real.cos (Real.pi * t / τ) := by
  have heq : degenJ1Counterexample τ = Real.sin ∘ fun s ↦ (Real.pi / τ) * s := by
    funext s; simp only [degenJ1Counterexample, Function.comp_apply]; congr 1; ring
  have h2 := (Real.hasDerivAt_sin ((Real.pi / τ) * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul (Real.pi / τ))
  rw [heq, h2.deriv, show Real.pi / τ * t = Real.pi * t / τ by ring]; ring
/-- For `0 < τ`, `sin(π t / τ)` refutes `degenJ1Paper` and `degenJ1TildePaper`. -/
theorem not_isDifferenceFirstIntegralOn_degenJ1Paper {τ : ℝ} (hτ : 0 < τ) :
    ¬ IsDifferenceFirstIntegralOn (elsgoltsDeriv degenLag) τ Set.univ degenJ1Paper ∧
      ¬ IsDifferenceFirstIntegralOn (elsgoltsDeriv degenLag) τ Set.univ degenJ1TildePaper := by
  have hτ0 := hτ.ne'
  have hcd : ContDiff ℝ 2 (degenJ1Counterexample τ) := by
    rw [show degenJ1Counterexample τ = fun t ↦ Real.sin ((Real.pi / τ) * t) from
      funext fun t ↦ by simp only [degenJ1Counterexample]; congr 1; ring]
    exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hsol : IsDODESolutionOn (elsgoltsDeriv degenLag) τ Set.univ (degenJ1Counterexample τ) := by
    rw [isDODESolutionOn_iff]; intro t _
    rw [elsgoltsDeriv_degenLag_const_delay_iff hτ0 (degen_cd_p _ τ t) (degen_cd_m _ τ t)]
    simp only [curveDODEJet_def, curveJet2_def, deriv_degenJ1Counterexample]
    rw [show Real.pi * (t + τ) / τ = Real.pi * t / τ + Real.pi by field_simp [hτ0],
      show Real.pi * (t - τ) / τ = Real.pi * t / τ - Real.pi by field_simp [hτ0],
      Real.cos_add_pi, Real.cos_sub_pi]
  have hp : Real.pi * (0 + τ) / τ = Real.pi := by field_simp [hτ0]; ring
  have hm : Real.pi * (0 - τ) / τ = -Real.pi := by field_simp [hτ0]; ring
  refine ⟨fun hJ ↦ ?_, fun hJ ↦ ?_⟩ <;>
    (have h0 := (isDifferenceFirstIntegralOn_def _ _ _ _).mp hJ hcd hsol 0 (Set.mem_univ 0);
     simp only [shiftDiff2_def, degenJ1Paper, degenJ1TildePaper, curveDODEJet_def, curveJet2_def,
       deriv_degenJ1Counterexample, add_sub_cancel_left, hp, hm, mul_zero, zero_div, Real.cos_pi,
       Real.cos_zero, Real.cos_neg] at h0; field_simp [hτ0] at h0)
  · exact (mul_pos Real.pi_pos hτ).ne' (by linarith)
  · exact Real.pi_pos.ne' (by linarith)

/-- Differential divergence potential `V_2 = u` for `X_2`. -/
def degenV2 (r : DiffIntJet) : ℝ := r.2.1.2.1
/-- Difference divergence potential `W_2 = -u⁻ / (t - t⁻)` for `X_2`. -/
noncomputable def degenW2 (w : DiffceIntJet) : ℝ := -w.2.2.1 / (w.1.1 - w.2.1)
/-- Reduced divergence conserved density `\tilde{C}_2 = t⁻ u - t u⁻` for `X_2`. -/
def degenC2Tilde (r : DiffIntJet) : ℝ := r.2.2.1 * r.2.1.2.1 - r.2.1.1 * r.2.2.2.1
/-- Reduced divergence flux `\tilde{P}_2 = u⁻ - t⁻ u̇` for `X_2`. -/
def degenP2Tilde (w : DiffceIntJet) : ℝ := w.2.2.1 - w.2.1 * w.1.2.2.1
lemma degenV2_def (r : DiffIntJet) : degenV2 r = r.2.1.2.1 := by rfl
lemma degenW2_def (w : DiffceIntJet) : degenW2 w = -w.2.2.1 / (w.1.1 - w.2.1) := by rfl
lemma degenC2Tilde_def (r : DiffIntJet) :
    degenC2Tilde r = r.2.2.1 * r.2.1.2.1 - r.2.1.1 * r.2.2.2.1 := by rfl
lemma degenP2Tilde_def (w : DiffceIntJet) : degenP2Tilde w = w.2.2.1 - w.2.1 * w.1.2.2.1 := by rfl
/-- Divergence-adjusted Noether density `C_2 - V_2` (`r.2.1.1 ≠ r.2.2.1`) and flux `P_2 - W_2`. -/
theorem degenX2_noether_formulas {r : DiffIntJet} (hr : r.2.1.1 ≠ r.2.2.1) (w : DiffceIntJet) :
    noetherDensityC degenX2 degenLag r - degenV2 r =
        (r.2.2.1 * r.2.1.2.1 - r.2.1.1 * r.2.2.2.1) / (r.2.1.1 - r.2.2.1) ∧
      noetherFluxP degenX2 degenLag (ptJet2To1 w.1, ptJet2To1 w.2) - degenW2 w =
        (w.2.2.1 - w.2.1 * w.1.2.2.1) / (w.1.1 - w.2.1) := by
  refine ⟨?_, ?_⟩ <;> simp only [noetherDensityC_def, noetherFluxP_def, degenV2_def, degenW2_def,
    xiCoeff_degenX2, etaCoeff_degenX2, zeta1_degenX2, lpV_dg, lpVm_dg, lpUm_dg, ptJet2To1_def]
  · field_simp [sub_ne_zero.mpr hr]; ring
  · ring
/-- Variational divergence expression for `degenX2` (`t ∂_u`) on `degenLag` over `degenLagDom`. -/
theorem lagInvarianceExpr_degenX2_degenLag {p : LagJet} (hp : p ∈ degenLagDom) :
    lagInvarianceExpr degenX2 degenLag p = p.1.2.2 + (p.1.2.1 - p.2.2.1) / (p.1.1 - p.2.1) := by
  have hL := (contDiffAt_degenLag hp).differentiableAt (by norm_num)
  rw [lagInvarianceExpr_def, prolongLag_eq_coord _ hL, xiCoeff_degenX2, xiCoeff_degenX2,
    etaCoeff_degenX2, etaCoeff_degenX2, zeta1_degenX2, zeta1_degenX2, lpU_dg, lpUm_dg, lpV_dg,
    lpVm_dg]
  simp only [xiCoeff_degenX2, totalDerivPt1_const]; field_simp [sub_ne_zero.mpr hp]; ring
/-- For `τ ≠ 0`, `degenX2` invariance decomposes as `D̄ degenV2 - (S_+ - 1) degenW2`. -/
theorem lagInvarianceExpr_degenX2_eq_divergence {z : DODEJet} {τ : ℝ} (hτ : τ ≠ 0)
    (hp : z.1.1 - z.2.1.1 = τ) (hm : z.2.1.1 - z.2.2.1 = τ) :
    lagInvarianceExpr degenX2 degenLag (dodeToLag z) =
      totalDerivBar degenV2 z - shiftDiff2 degenW2 z := by
  have hlag : dodeToLag z ∈ degenLagDom := by
    simp only [dodeToLag_def, ptJet2To1_def]; intro h; exact hτ (by linarith)
  have hbarV : totalDerivBar degenV2 z = z.2.1.2.2.1 :=
    totalDerivBar_of_hd (pU.comp dP0).differentiableAt (hd_lin z.2.1.2.1 z.2.1.2.2.1)
  rw [lagInvarianceExpr_degenX2_degenLag hlag, hbarV, shiftDiff2_def, degenW2, degenW2]
  simp only [dodeToLag_def, ptJet2To1_def, hp, hm]; ring
/-- Full and reduced divergence Noether identities for `degenX2` on `elsgoltsDeriv` (`τ ≠ 0`). -/
theorem degenX2_dd_relations {τ : ℝ} {S : Set ℝ} {u : ℝ → ℝ} (hτ : τ ≠ 0)
    (hsol : IsDODESolutionOn (elsgoltsDeriv degenLag) τ S u) (t : ℝ) (ht : t ∈ S) :
    totalDerivBar (fun r ↦ noetherDensityC degenX2 degenLag r - degenV2 r) (curveDODEJet u τ t) =
        shiftDiff2 (fun w ↦ noetherFluxP degenX2 degenLag (ptJet2To1 w.1, ptJet2To1 w.2) -
          degenW2 w) (curveDODEJet u τ t) ∧
      totalDerivBar degenC2Tilde (curveDODEJet u τ t) =
        shiftDiff2 degenP2Tilde (curveDODEJet u τ t) := by
  have hext : locallyExtremalExpr degenX2 degenLag (curveDODEJet u τ t) = 0 := by
    rw [locallyExtremalExpr_def, xiCoeff_degenX2, etaCoeff_degenX2,
      (isDODESolutionOn_iff _ _ _ _).mp hsol t ht]; ring
  have hdiv := divergence_noether_dode_jet
    (by simpa using contDiffAt_degenLag (curveLagJet_mem_degen hτ t))
    (by simpa using contDiffAt_degenLag (curveLagJet_mem_degen hτ (t + τ)))
    (by simp [xiCoeff_degenX2]) (by simp only [etaCoeff_degenX2]; exact differentiableAt_fst)
    (by rw [dodeToDiffInt_curveDODEJet]; exact (pU.comp dP0).differentiableAt)
    (lagInvarianceExpr_degenX2_eq_divergence hτ (degen_cd_p u τ t) (degen_cd_m u τ t)) hext
  refine ⟨by simpa using hdiv, ?_⟩
  have hdiffC : DifferentiableAt ℝ degenC2Tilde (curveDiffIntJet u τ t) :=
    ((pT.comp dPm).differentiableAt.fun_mul (pU.comp dP0).differentiableAt).fun_sub
      ((pT.comp dP0).differentiableAt.fun_mul (pU.comp dPm).differentiableAt)
  have hd : HasDerivAt (fun s : ℝ ↦ degenC2Tilde (barCurve (curveDODEJet u τ t) s))
      (u t + (t - τ) * deriv u t - u (t - τ) - t * deriv u (t - τ)) 0 := by
    simp only [degenC2Tilde, barCurve, pt1Tan, curveDODEJet_def, curveJet2_def]
    exact (((hd_add1 (t - τ)).fun_mul (hd_lin (u t) (deriv u t))).fun_sub
      ((hd_add1 t).fun_mul (hd_lin (u (t - τ)) (deriv u (t - τ))))).congr_deriv (by ring)
  rw [totalDerivBar_of_hd (by simpa [dodeToDiffInt_curveDODEJet] using hdiffC) hd,
    shiftDiff2_def, degenP2Tilde, degenP2Tilde]
  simp only [curveDODEJet_def, curveJet2_def, degen_cd_els hτ hsol ht]; ring

/-- `degenLag` is infinitesimally invariant under `degenX3` (`∂_t`) on `degenLagDom`. -/
theorem lagInvarianceExpr_degenX3_degenLag {p : LagJet} (hp : p ∈ degenLagDom) :
    lagInvarianceExpr degenX3 degenLag p = 0 := by
  have hL := (contDiffAt_degenLag hp).differentiableAt (by norm_num)
  rw [lagInvarianceExpr_def, prolongLag_eq_coord _ hL, xiCoeff_nonlinX4, xiCoeff_nonlinX4,
    etaCoeff_nonlinX4, etaCoeff_nonlinX4, zeta1_nonlinX4, zeta1_nonlinX4, lpT_dg hp, lpTm_dg hp]
  simp only [xiCoeff_nonlinX4, totalDerivPt1_const]; ring
/-- The Noether density `noetherDensityC degenX3 degenLag` vanishes identically. -/
theorem noetherDensityC_degenX3_degenLag (r : DiffIntJet) :
    noetherDensityC degenX3 degenLag r = 0 := by
  rw [noetherDensityC_def, xiCoeff_nonlinX4, etaCoeff_nonlinX4, degenLag_def, lpV_dg, lpVm_dg]
  ring
/-- On `degenLagDom`, `noetherFluxP degenX3 degenLag` equals `u̇ (u - u⁻) / (t - t⁻)²`. -/
theorem noetherFluxP_degenX3_degenLag {p : LagJet} (hp : p ∈ degenLagDom) :
    noetherFluxP degenX3 degenLag p = p.1.2.2 * (p.1.2.1 - p.2.2.1) / (p.1.1 - p.2.1) ^ 2 := by
  rw [noetherFluxP_def, xiCoeff_nonlinX4, etaCoeff_nonlinX4, zeta1_nonlinX4, lpTm_dg hp]; ring
/-- Difference first integral `J_3 = u̇ (u - u⁻) / (t - t⁻)²` for `horizVarDeriv degenLag`. -/
noncomputable def degenJ3 (w : DiffceIntJet) : ℝ :=
  w.1.2.2.1 * (w.1.2.1 - w.2.2.1) / (w.1.1 - w.2.1) ^ 2
/-- Reduced difference first integral `\tilde{J}_3 = u̇ (u - u⁻)` for `horizVarDeriv degenLag`. -/
def degenJ3Tilde (w : DiffceIntJet) : ℝ := w.1.2.2.1 * (w.1.2.1 - w.2.2.1)
lemma degenJ3_def (w : DiffceIntJet) :
    degenJ3 w = w.1.2.2.1 * (w.1.2.1 - w.2.2.1) / (w.1.1 - w.2.1) ^ 2 := by rfl
lemma degenJ3Tilde_def (w : DiffceIntJet) :
    degenJ3Tilde w = w.1.2.2.1 * (w.1.2.1 - w.2.2.1) := by rfl
/-- For `τ ≠ 0`, `degenJ3` and `degenJ3Tilde` are difference first integrals of `horizVarDeriv`. -/
theorem isDifferenceFirstIntegralOn_degenJ3 {τ : ℝ} (hτ : τ ≠ 0) :
    IsDifferenceFirstIntegralOn (horizVarDeriv degenLag) τ Set.univ degenJ3 ∧
      IsDifferenceFirstIntegralOn (horizVarDeriv degenLag) τ Set.univ degenJ3Tilde := by
  refine ⟨?_, ?_⟩ <;>
    (rw [isDifferenceFirstIntegralOn_def]; intro u _ hsol t ht
     have hz := (horizVarDeriv_degenLag_const_delay_iff hτ
       (degen_cd_p u τ t) (degen_cd_m u τ t)).mp ((isDODESolutionOn_iff _ _ _ _).mp hsol t ht)
     simp only [curveDODEJet_def, curveJet2_def] at hz
     simp only [shiftDiff2_def, degenJ3, degenJ3Tilde, curveDODEJet_def, curveJet2_def,
       add_sub_cancel_left])
  · rw [show t - (t - τ) = τ by ring, show deriv u (t + τ) * (u (t + τ) - u t) / τ ^ 2 -
        deriv u t * (u t - u (t - τ)) / τ ^ 2 =
      ((u (t + τ) - u t) * deriv u (t + τ) - (u t - u (t - τ)) * deriv u t) / τ ^ 2 by ring,
      hz, sub_self, zero_div]
  · linear_combination hz

/-- `degenLag` is infinitesimally invariant under `degenX4` (`2t ∂_t + u ∂_u`) on `degenLagDom`. -/
theorem lagInvarianceExpr_degenX4_degenLag {p : LagJet} (hp : p ∈ degenLagDom) :
    lagInvarianceExpr degenX4 degenLag p = 0 := by
  have hL := (contDiffAt_degenLag hp).differentiableAt (by norm_num)
  have hD : totalDerivPt1 (fun s : ℝ × ℝ ↦ 2 * s.1) p.1.1 p.1.2.1 p.1.2.2 = 2 :=
    totalDerivPt1_of_hd ((differentiableAt_fst (𝕜 := ℝ)).const_mul 2)
      (by simpa using (hd_add1 p.1.1).const_mul 2)
  rw [lagInvarianceExpr_def, prolongLag_eq_coord _ hL,
    show (fun s : ℝ × ℝ ↦ xiCoeff degenX4 s.1 s.2) = fun s ↦ 2 * s.1 from
      funext fun s ↦ xiCoeff_degenX4 s.1 s.2,
    hD, degenLag_def, xiCoeff_degenX4, xiCoeff_degenX4, etaCoeff_degenX4, etaCoeff_degenX4,
    zeta1_degenX4, zeta1_degenX4, lpT_dg hp, lpTm_dg hp, lpU_dg, lpUm_dg, lpV_dg, lpVm_dg]
  field_simp [sub_ne_zero.mpr hp]; ring
/-- Coordinate formula for `locallyExtremalExpr degenX4 degenLag` on `z ∈ degenDODEDom`. -/
theorem locallyExtremalExpr_degenX4_degenLag {z : DODEJet} (hz : z ∈ degenDODEDom) :
    locallyExtremalExpr degenX4 degenLag z =
      2 * z.2.1.1 * (-z.2.1.2.2.1 * (z.2.1.2.1 - z.2.2.2.1) / (z.2.1.1 - z.2.2.1) ^ 2 +
        z.1.2.2.1 * (z.1.2.1 - z.2.1.2.1) / (z.1.1 - z.2.1.1) ^ 2) +
      z.2.1.2.1 * (-z.1.2.2.1 / (z.1.1 - z.2.1.1) + z.2.2.2.2.1 / (z.2.1.1 - z.2.2.1)) := by
  rw [locallyExtremalExpr_def, xiCoeff_degenX4, etaCoeff_degenX4,
    horizVarDeriv_degenLag hz, elsgoltsDeriv_degenLag hz]
/-- On constant delay `τ ≠ 0`, `locallyExtremalExpr degenX4 degenLag = 0` clears denominators. -/
theorem locallyExtremalExpr_degenX4_const_delay_iff {z : DODEJet} {τ : ℝ} (hτ : τ ≠ 0)
    (hp : z.1.1 - z.2.1.1 = τ) (hm : z.2.1.1 - z.2.2.1 = τ) :
    locallyExtremalExpr degenX4 degenLag z = 0 ↔
      (2 * z.2.1.1 * (z.1.2.1 - z.2.1.2.1) - τ * z.2.1.2.1) * z.1.2.2.1 -
        2 * z.2.1.1 * (z.2.1.2.1 - z.2.2.2.1) * z.2.1.2.2.1 +
        τ * z.2.1.2.1 * z.2.2.2.2.1 = 0 := by
  rw [locallyExtremalExpr_degenX4_degenLag ⟨fun h ↦ hτ (by linarith), fun h ↦ hτ (by linarith)⟩,
    hp, hm, show 2 * z.2.1.1 * (-z.2.1.2.2.1 * (z.2.1.2.1 - z.2.2.2.1) / τ ^ 2 +
        z.1.2.2.1 * (z.1.2.1 - z.2.1.2.1) / τ ^ 2) +
        z.2.1.2.1 * (-z.1.2.2.1 / τ + z.2.2.2.2.1 / τ) =
      ((2 * z.2.1.1 * (z.1.2.1 - z.2.1.2.1) - τ * z.2.1.2.1) * z.1.2.2.1 -
        2 * z.2.1.1 * (z.2.1.2.1 - z.2.2.2.1) * z.2.1.2.2.1 +
        τ * z.2.1.2.1 * z.2.2.2.2.1) / τ ^ 2 by field_simp [hτ]; ring,
    div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hτ)]
/-- The Noether density `noetherDensityC degenX4 degenLag` equals `u (u - u⁻) / (t - t⁻)`. -/
theorem noetherDensityC_degenX4_degenLag (r : DiffIntJet) :
    noetherDensityC degenX4 degenLag r =
      r.2.1.2.1 * (r.2.1.2.1 - r.2.2.2.1) / (r.2.1.1 - r.2.2.1) := by
  rw [noetherDensityC_def, xiCoeff_degenX4, etaCoeff_degenX4, degenLag_def, lpV_dg, lpVm_dg]; ring
/-- Coordinate formula for `noetherFluxP degenX4 degenLag` on `p ∈ degenLagDom`. -/
theorem noetherFluxP_degenX4_degenLag {p : LagJet} (hp : p ∈ degenLagDom) :
    noetherFluxP degenX4 degenLag p =
      2 * p.2.1 * p.1.2.2 * (p.1.2.1 - p.2.2.1) / (p.1.1 - p.2.1) ^ 2 -
        p.2.2.1 * p.1.2.2 / (p.1.1 - p.2.1) := by
  rw [noetherFluxP_def, xiCoeff_degenX4, etaCoeff_degenX4, zeta1_degenX4, lpTm_dg hp, lpUm_dg,
    lpVm_dg]; ring
/-- Constant-delay reduced conserved density `\tilde{C}_4 = u (u - u⁻)` for `X_4`. -/
def degenC4Tilde (r : DiffIntJet) : ℝ := r.2.1.2.1 * (r.2.1.2.1 - r.2.2.2.1)
/-- Constant-delay reduced flux `\tilde{P}_4 = u̇ (2 t⁻ u - t⁻ u⁻ - t u⁻)/(t - t⁻)` for `X_4`. -/
noncomputable def degenP4Tilde (p : LagJet) : ℝ :=
  p.1.2.2 * (2 * p.2.1 * p.1.2.1 - p.2.1 * p.2.2.1 - p.1.1 * p.2.2.1) / (p.1.1 - p.2.1)
lemma degenC4Tilde_def (r : DiffIntJet) :
    degenC4Tilde r = r.2.1.2.1 * (r.2.1.2.1 - r.2.2.2.1) := by rfl
lemma degenP4Tilde_def (p : LagJet) : degenP4Tilde p =
    p.1.2.2 * (2 * p.2.1 * p.1.2.1 - p.2.1 * p.2.2.1 - p.1.1 * p.2.2.1) / (p.1.1 - p.2.1) := by
  rfl
/-- Full and reduced Noether identities for `degenX4` on `locallyExtremalExpr` (`τ ≠ 0`). -/
theorem degenX4_dd_relations {τ : ℝ} {S : Set ℝ} {u : ℝ → ℝ} (hτ : τ ≠ 0)
    (hsol : IsDODESolutionOn (locallyExtremalExpr degenX4 degenLag) τ S u) (t : ℝ) (ht : t ∈ S) :
    totalDerivBar (noetherDensityC degenX4 degenLag) (curveDODEJet u τ t) =
        shiftDiffLag (noetherFluxP degenX4 degenLag) (curveDiffIntJet u τ t) ∧
      totalDerivBar degenC4Tilde (curveDODEJet u τ t) =
        shiftDiffLag degenP4Tilde (curveDiffIntJet u τ t) := by
  have hlag := curveLagJet_mem_degen (u := u) hτ t
  refine ⟨noether_curve (fun _ ↦ contDiffAt_degenLag) hlag (curveLagJet_mem_degen (u := u) hτ
    (t + τ)) (by rw [show (fun p : ℝ × ℝ ↦ xiCoeff degenX4 p.1 p.2) = fun p ↦ 2 * p.1 from
      funext fun p ↦ xiCoeff_degenX4 p.1 p.2]; exact (differentiableAt_fst (𝕜 := ℝ)).const_mul 2)
    (by rw [show (fun p : ℝ × ℝ ↦ etaCoeff degenX4 p.1 p.2) = Prod.snd from
      funext fun p ↦ etaCoeff_degenX4 p.1 p.2]; exact differentiableAt_snd)
    (lagInvarianceExpr_degenX4_degenLag hlag) ((isDODESolutionOn_iff _ _ _ _).mp hsol t ht), ?_⟩
  have hdiffC : DifferentiableAt ℝ degenC4Tilde (curveDiffIntJet u τ t) :=
    (pU.comp dP0).differentiableAt.fun_mul
      ((pU.comp dP0).differentiableAt.fun_sub (pU.comp dPm).differentiableAt)
  have hd : HasDerivAt (fun s : ℝ ↦
      (u t + s * deriv u t) * (u t + s * deriv u t - (u (t - τ) + s * deriv u (t - τ))))
      (deriv u t * (u t - u (t - τ)) + u t * (deriv u t - deriv u (t - τ))) 0 := by
    have h1 := hd_lin (u t) (deriv u t)
    exact (h1.fun_mul (h1.fun_sub (hd_lin (u (t - τ)) (deriv u (t - τ))))).congr_deriv (by ring)
  have heq := (locallyExtremalExpr_degenX4_const_delay_iff hτ (degen_cd_p u τ t)
    (degen_cd_m u τ t)).mp ((isDODESolutionOn_iff _ _ _ _).mp hsol t ht)
  simp only [curveDODEJet_def, curveJet2_def] at heq
  rw [totalDerivBar_of_hd (by simpa [dodeToDiffInt_curveDODEJet] using hdiffC)
      (by simpa only [degenC4Tilde, barCurve, pt1Tan, curveDODEJet_def, curveJet2_def] using hd),
    shiftDiffLag_curve]
  simp only [degenP4Tilde, curveLagJet_def, curveJet1_def, add_sub_cancel_left,
    add_sub_cancel_right]
  rw [show t - (t - τ) = τ by ring]; field_simp [hτ]; linear_combination -heq

end Papers.arxiv_2303_09102
