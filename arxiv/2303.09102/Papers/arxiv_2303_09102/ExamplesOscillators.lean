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

public import Papers.arxiv_2303_09102.DelayUniformity
public import Papers.arxiv_2303_09102.NoetherTheorems

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Delay Oscillator Examples

Formalization of the two linear delay-oscillator applications illustrating Noether's theorem,
divergence invariance, differential first integrals, integration-free step recurrences for
initial value problems, symmetry admission and rejection across Elsgolts and horizontally
variational equations, non-divergence scaling symmetries, and modified invariance with shifted
partials, proved under standard Lean axioms.

## Main declarations

- `oscX1`, `oscX2`, `oscX3`, `oscX4`, `areLinearlyConnectedOn_oscX1_oscX2`: the four Lie point
  symmetry generators `cos t ∂_u`, `sin t ∂_u`, `∂_t`, `u ∂_u` and linear connectedness of `X_1`,
  `X_2`.
- `osc1Lag`, `isNonDegenerateDelayLagrangian_osc1Lag`, `elsgoltsDeriv_osc1Lag`,
  `horizVarDeriv_osc1Lag`: Lagrangian `L = u̇ u̇⁻ - u u⁻` of the first linear delay oscillator and
  its Elsgolts and horizontally variational equations.
- `osc1C1`, `osc1P1`, `osc1I1`, `osc1C2`, `osc1P2`, `osc1I2`, `osc1_dd_relation_X1`,
  `osc1_dd_relation_X2`, `isDifferentialFirstIntegralOn_osc1I1`,
  `isDifferentialFirstIntegralOn_osc1I2`: divergence-invariance Noether quantities and
  differential first integrals `I_1`, `I_2` for `osc1Lag`.
- `osc1_position_sum_of_first_integrals`, `osc1_shifted_recurrence_of_constants`, `osc1InitA`,
  `osc1InitB`, `osc1_ivp_shifted_recurrence`, `osc1_ivp_step1`, `osc1_ivp_step2`,
  `osc1_ivp_step_nat`, `osc1_unrotated_init_counterexample`: algebraic elimination, integration-free
  step recurrences, and counterexample to unrotated initial constants.
- `osc1I3`, `isDifferentialFirstIntegralOn_osc1I3`,
  `not_isDifferentialFirstIntegralOn_elsgolts_osc1I3`, `isDODESymmetry_oscX1_elsgolts_osc1Lag`,
  `not_isDODESymmetry_oscX2_horiz_osc1Lag`, `lagInvarianceExpr_oscX4_osc1Lag`,
  `not_exists_divergence_two_mul_osc1Lag_curve`, `not_exists_divergence_two_mul_osc1Lag_jet`:
  horizontal invariant `I_3`, symmetry admissions and rejections, scaling identity, and
  non-divergence of `2 * osc1Lag`.
- `osc2Lag`, `elsgoltsDeriv_osc2Lag`, `horizVarDeriv_osc2Lag`, `osc2I1`, `osc2I2`,
  `isDifferentialFirstIntegralOn_osc2I1`, `isDifferentialFirstIntegralOn_osc2I2`,
  `osc2_ivp_shifted_recurrence`, `osc2I3Minus`, `osc2I3Plus`,
  `isDifferentialFirstIntegralOn_osc2I3Minus`, `not_isDifferentialFirstIntegralOn_osc2I3Plus`:
  second linear delay oscillator, modified invariance first integrals, IVP recurrence, and `I_3`
  sign resolution.

## Source correspondence

`arxiv2.tex` (`arXiv:2303.09102v1`):
- , ,
- ,
- , ,
- ,

## Formalization Notes

- Initial constants for Oscillator 1: `osc1_unrotated_init_counterexample`
  refutes the unrotated formulas `osc1InitAPaper` and `osc1InitBPaper` at `τ = π / 4`, repaired
  by `osc1InitA` and `osc1InitB` in `osc1_ivp_shifted_recurrence` (see
  `README.md#formalization-notes`).
- Sign of `I_3` for Oscillator 2:
  `not_isDifferentialFirstIntegralOn_osc2I3Plus` refutes the `+` branch `osc2I3Plus` at `τ = 2π`,
  while `osc2I3Minus` is proved conserved in `isDifferentialFirstIntegralOn_osc2I3Minus` (see
  `README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2303_09102

/-! ### 1. Private directional-derivative and prolongation helpers -/

private lemma hd_lin (a b : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s * b) b 0 := by
  simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a
private lemma hd_id (t : ℝ) : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 :=
  (hasDerivAt_id' (0 : ℝ)).const_add t
private lemma hd_sin (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.sin (t + s)) (Real.cos t) 0 := by
  convert (hd_id t).sin using 1; simp
private lemma hd_cos (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.cos (t + s)) (-Real.sin t) 0 := by
  convert (hd_id t).cos using 1; simp
private lemma fderiv_apply_hd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x dx : E} {γ : ℝ → E} {d : ℝ} (hγ0 : γ 0 = x) (hf : DifferentiableAt ℝ f x)
    (hγ : HasDerivAt γ dx 0) (hd : HasDerivAt (fun s : ℝ ↦ f (γ s)) d 0) :
    fderiv ℝ f x dx = d := by
  subst hγ0; exact (hf.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).unique hd

private lemma totalDerivPt1_hd {A : ℝ × ℝ → ℝ} {t u v d : ℝ} (hA : DifferentiableAt ℝ A (t, u))
    (hd : HasDerivAt (fun s : ℝ ↦ A (t + s, u + s * v)) d 0) : totalDerivPt1 A t u v = d := by
  rw [totalDerivPt1_def]; exact fderiv_apply_hd (by simp) hA ((hd_id t).prodMk (hd_lin u v)) hd

private lemma totalDerivBar_hd {I : DiffIntJet → ℝ} {z : DODEJet} {d : ℝ}
    (hI : DifferentiableAt ℝ I (dodeToDiffInt z))
    (hd : HasDerivAt (fun s : ℝ ↦ I
      ((z.1.1 + s, z.1.2.1 + s * z.1.2.2.1, z.1.2.2.1 + s * z.1.2.2.2),
       (z.2.1.1 + s, z.2.1.2.1 + s * z.2.1.2.2.1, z.2.1.2.2.1 + s * z.2.1.2.2.2),
       (z.2.2.1 + s, z.2.2.2.1 + s * z.2.2.2.2.1, z.2.2.2.2.1 + s * z.2.2.2.2.2))) d 0) :
    totalDerivBar I z = d := by
  rw [totalDerivBar_def]
  refine fderiv_apply_hd (by simp [dodeToDiffInt_def, ptJet2To1_def]) hI ?_ hd
  have hp (q : PtJet2) : HasDerivAt (fun s : ℝ ↦ (q.1 + s, q.2.1 + s * q.2.2.1,
      q.2.2.1 + s * q.2.2.2)) (dtTangent1 q) 0 := by
    rw [dtTangent1_def]
    exact (hd_id q.1).prodMk ((hd_lin q.2.1 q.2.2.1).prodMk (hd_lin q.2.2.1 q.2.2.2))
  exact (hp z.1).prodMk ((hp z.2.1).prodMk (hp z.2.2))

private lemma fderiv_dode_hd {Δ : DODEJet → ℝ} {z dz : DODEJet} {d : ℝ}
    (hΔ : DifferentiableAt ℝ Δ z)
    (hd : HasDerivAt (fun s : ℝ ↦ Δ
      ((z.1.1 + s * dz.1.1, z.1.2.1 + s * dz.1.2.1,
        z.1.2.2.1 + s * dz.1.2.2.1, z.1.2.2.2 + s * dz.1.2.2.2),
       (z.2.1.1 + s * dz.2.1.1, z.2.1.2.1 + s * dz.2.1.2.1,
        z.2.1.2.2.1 + s * dz.2.1.2.2.1, z.2.1.2.2.2 + s * dz.2.1.2.2.2),
       (z.2.2.1 + s * dz.2.2.1, z.2.2.2.1 + s * dz.2.2.2.1,
        z.2.2.2.2.1 + s * dz.2.2.2.2.1, z.2.2.2.2.2 + s * dz.2.2.2.2.2))) d 0) :
    fderiv ℝ Δ z dz = d := by
  have hp (q dq : PtJet2) : HasDerivAt (fun s : ℝ ↦ (q.1 + s * dq.1, q.2.1 + s * dq.2.1,
      q.2.2.1 + s * dq.2.2.1, q.2.2.2 + s * dq.2.2.2)) dq 0 := (hd_lin q.1 dq.1).prodMk
    ((hd_lin q.2.1 dq.2.1).prodMk ((hd_lin q.2.2.1 dq.2.2.1).prodMk (hd_lin q.2.2.2 dq.2.2.2)))
  exact fderiv_apply_hd (by simp) hΔ
    ((hp z.1 dz.1).prodMk ((hp z.2.1 dz.2.1).prodMk (hp z.2.2 dz.2.2))) hd

private lemma fin1_const' (x : Fin 1 → ℝ) : x = fun _ ↦ x 0 :=
  funext fun i ↦ congrArg x (Subsingleton.elim i 0)

private lemma zeta2_ptJet1_hd (X : Manifold.PointVectorField 1) {t u v a d : ℝ}
    (hξ : xiCoeff X = fun _ _ ↦ 0)
    (hζ : DifferentiableAt ℝ (fun q : PtJet1 ↦ zeta1 X q.1 q.2.1 q.2.2) (t, u, v))
    (hd : HasDerivAt (fun s : ℝ ↦ zeta1 X (t + s) (u + s * v) (v + s * a)) d 0) :
    zeta2 X t u v a = d := by
  let e : (ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ)) ≃L[ℝ] PtJet1 :=
    ContinuousLinearEquiv.refl ℝ ℝ |>.prodCongr ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
      |>.prodCongr (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ))
  have h1 : (fun q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ X.prolong1Coeff q.1 q.2.1 q.2.2 0) =
      (fun r : PtJet1 ↦ zeta1 X r.1 r.2.1 r.2.2) ∘ e :=
    funext fun q ↦ by simp [e, zeta1_def, ← fin1_const' q.2.1, ← fin1_const' q.2.2]
  have h2 : (fun p : ℝ × (Fin 1 → ℝ) ↦ X.xi p.1 p.2) = fun p ↦ xiCoeff X p.1 (p.2 0) :=
    funext fun p ↦ by simp [xiCoeff_def, ← fin1_const' p.2]
  rw [zeta2_def, Manifold.PointVectorField.prolong2Coeff_def, Manifold.totalDeriv2_def, h1,
    e.comp_right_fderiv, h2, totalDeriv1_fin1_eq_totalDerivPt1]
  have hz : totalDerivPt1 (fun s ↦ xiCoeff X s.1 s.2) t u v = 0 := by simp [hξ]
  change fderiv ℝ (fun q : PtJet1 ↦ zeta1 X q.1 q.2.1 q.2.2) (t, u, v) (1, v, a) -
    a * totalDerivPt1 (fun s ↦ xiCoeff X s.1 s.2) t u v = d
  rw [hz, mul_zero, sub_zero]
  exact fderiv_apply_hd (by simp) hζ ((hd_id t).prodMk ((hd_lin u v).prodMk (hd_lin v a))) hd

private lemma contDiff_one_deriv {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (deriv u) :=
  (hu.of_le (by norm_num : ((1 : ℕ∞) + 1 : WithTop ℕ∞) ≤ 2)).deriv'

private lemma continuous_curveJet2 {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (curveJet2 u) := by
  have hdu := contDiff_one_deriv hu; rw [funext (curveJet2_def u)]
  exact continuous_id'.prodMk (hu.continuous.prodMk (hdu.continuous.prodMk
    (hdu.continuous_deriv le_rfl)))

/-! ### 2. Point symmetry generators `X_1, X_2, X_3, X_4` and linear connectedness -/

/-- Vertical cosine symmetry generator `X_1 = cos t ∂_u`. -/
noncomputable def oscX1 : Manifold.PointVectorField 1 :=
  mkProjectableSymmetry (fun _ ↦ 0) (fun t _ ↦ Real.cos t)
/-- Vertical sine symmetry generator `X_2 = sin t ∂_u`. -/
noncomputable def oscX2 : Manifold.PointVectorField 1 :=
  mkProjectableSymmetry (fun _ ↦ 0) (fun t _ ↦ Real.sin t)
/-- Autonomous time-translation symmetry generator `X_3 = ∂_t`. -/
def oscX3 : Manifold.PointVectorField 1 := Manifold.PointVectorField.paramTrans 1
/-- Dependent-variable scaling symmetry generator `X_4 = u ∂_u`. -/
def oscX4 : Manifold.PointVectorField 1 := mkProjectableSymmetry (fun _ ↦ 0) (fun _ u ↦ u)

lemma oscX1_def : oscX1 = mkProjectableSymmetry (fun _ ↦ 0) (fun t _ ↦ Real.cos t) := by rfl
lemma oscX2_def : oscX2 = mkProjectableSymmetry (fun _ ↦ 0) (fun t _ ↦ Real.sin t) := by rfl
lemma oscX3_def : oscX3 = Manifold.PointVectorField.paramTrans 1 := by rfl
lemma oscX4_def : oscX4 = mkProjectableSymmetry (fun _ ↦ 0) (fun _ u ↦ u) := by rfl

@[simp] lemma xiCoeff_oscX1 (t u : ℝ) : xiCoeff oscX1 t u = 0 := by simp [oscX1_def]
@[simp] lemma etaCoeff_oscX1 (t u : ℝ) : etaCoeff oscX1 t u = Real.cos t := by simp [oscX1_def]
@[simp] lemma xiCoeff_oscX2 (t u : ℝ) : xiCoeff oscX2 t u = 0 := by simp [oscX2_def]
@[simp] lemma etaCoeff_oscX2 (t u : ℝ) : etaCoeff oscX2 t u = Real.sin t := by simp [oscX2_def]
@[simp] lemma xiCoeff_oscX3 (t u : ℝ) : xiCoeff oscX3 t u = 1 := by
  rw [oscX3_def, xiCoeff_def, Manifold.PointVectorField.paramTrans_xi]
@[simp] lemma etaCoeff_oscX3 (t u : ℝ) : etaCoeff oscX3 t u = 0 := by
  rw [oscX3_def, etaCoeff_def, Manifold.PointVectorField.paramTrans_eta]; rfl
@[simp] lemma xiCoeff_oscX4 (t u : ℝ) : xiCoeff oscX4 t u = 0 := by simp [oscX4_def]
@[simp] lemma etaCoeff_oscX4 (t u : ℝ) : etaCoeff oscX4 t u = u := by simp [oscX4_def]

@[simp] lemma zeta1_oscX1 (t u v : ℝ) : zeta1 oscX1 t u v = -Real.sin t := by
  rw [zeta1_eq_totalDerivPt1]; simp only [etaCoeff_oscX1, xiCoeff_oscX1, totalDerivPt1_const,
    mul_zero, sub_zero]; exact totalDerivPt1_hd (by fun_prop) (hd_cos t)
@[simp] lemma zeta1_oscX2 (t u v : ℝ) : zeta1 oscX2 t u v = Real.cos t := by
  rw [zeta1_eq_totalDerivPt1]; simp only [etaCoeff_oscX2, xiCoeff_oscX2, totalDerivPt1_const,
    mul_zero, sub_zero]; exact totalDerivPt1_hd (by fun_prop) (hd_sin t)
@[simp] lemma zeta1_oscX3 (t u v : ℝ) : zeta1 oscX3 t u v = 0 := by
  rw [oscX3_def, zeta1_def, Manifold.PointVectorField.prolong1Coeff_paramTrans]
@[simp] lemma zeta1_oscX4 (t u v : ℝ) : zeta1 oscX4 t u v = v := by
  rw [zeta1_eq_totalDerivPt1]; simp only [etaCoeff_oscX4, xiCoeff_oscX4, totalDerivPt1_const,
    mul_zero, sub_zero]; exact totalDerivPt1_hd (by fun_prop) (hd_lin u v)
@[simp] lemma zeta2_oscX1 (t u v a : ℝ) : zeta2 oscX1 t u v a = -Real.cos t :=
  zeta2_ptJet1_hd oscX1 (by ext; simp) (by simp only [zeta1_oscX1]; fun_prop)
    (by simp only [zeta1_oscX1]; exact (hd_sin t).fun_neg)
@[simp] lemma zeta2_oscX2 (t u v a : ℝ) : zeta2 oscX2 t u v a = -Real.sin t :=
  zeta2_ptJet1_hd oscX2 (by ext; simp) (by simp only [zeta1_oscX2]; fun_prop)
    (by simp only [zeta1_oscX2]; exact hd_cos t)
@[simp] lemma zeta2_oscX3 (t u v a : ℝ) : zeta2 oscX3 t u v a = 0 := by
  rw [oscX3_def, zeta2_def, Manifold.PointVectorField.prolong2Coeff_paramTrans]
@[simp] lemma zeta2_oscX4 (t u v a : ℝ) : zeta2 oscX4 t u v a = a :=
  zeta2_ptJet1_hd oscX4 (by ext; simp) (by simp only [zeta1_oscX4]; fun_prop)
    (by simp only [zeta1_oscX4]; exact hd_lin v a)

/-- Linear connectedness `X_2 = (tan t) X_1` on `{p | cos p.1 ≠ 0 ∧ sin p.1 ≠ 0}`. -/
theorem areLinearlyConnectedOn_oscX1_oscX2 :
    AreLinearlyConnectedOn {p : ℝ × ℝ | Real.cos p.1 ≠ 0 ∧ Real.sin p.1 ≠ 0} oscX1 oscX2 := by
  rw [areLinearlyConnectedOn_def]; exact ⟨fun t _ ↦ Real.sin t / Real.cos t,
    fun p hp ↦ div_ne_zero hp.2 hp.1, fun p hp ↦ by simp [div_mul_cancel₀ _ hp.1]⟩

/-! ### 3. Linear oscillator 1: Lagrangian, Elsgolts equation, and divergence symmetries -/

/-- Delay Lagrangian `L = u̇ u̇⁻ - u u⁻` of the first linear delay oscillator. -/
def osc1Lag (p : LagJet) : ℝ := p.1.2.2 * p.2.2.2 - p.1.2.1 * p.2.2.1
lemma osc1Lag_def (p : LagJet) : osc1Lag p = p.1.2.2 * p.2.2.2 - p.1.2.1 * p.2.2.1 := by rfl
@[simp] lemma osc1Lag_mk (t u v tm um vm : ℝ) :
    osc1Lag ((t, u, v), (tm, um, vm)) = v * vm - u * um := by rfl
/-- Smoothness (`ContDiff ℝ n`) of `osc1Lag` on `LagJet` for any `n : WithTop ℕ∞`. -/
theorem contDiff_osc1Lag {n : WithTop ℕ∞} : ContDiff ℝ n osc1Lag := by
  rw [funext osc1Lag_def]; fun_prop
/-- Global Fréchet differentiability of `osc1Lag` on `LagJet`. -/
theorem differentiable_osc1Lag : Differentiable ℝ osc1Lag := by rw [funext osc1Lag_def]; fun_prop

@[simp] lemma lagPartialT_osc1Lag (p : LagJet) : lagPartialT osc1Lag p = 0 := by
  rw [lagPartialT_def]; simp [osc1Lag_def]
@[simp] lemma lagPartialTm_osc1Lag (p : LagJet) : lagPartialTm osc1Lag p = 0 := by
  rw [lagPartialTm_def]; simp [osc1Lag_def]
@[simp] lemma lagPartialU_osc1Lag (p : LagJet) : lagPartialU osc1Lag p = -p.2.2.1 := by
  simp only [lagPartialU_def, osc1Lag_def]; rw [((hasDerivAt_const p.1.2.1 _).fun_sub
    ((hasDerivAt_id' p.1.2.1).mul_const p.2.2.1)).deriv]; ring
@[simp] lemma lagPartialUm_osc1Lag (p : LagJet) : lagPartialUm osc1Lag p = -p.1.2.1 := by
  simp only [lagPartialUm_def, osc1Lag_def]; rw [((hasDerivAt_const p.2.2.1 _).fun_sub
    ((hasDerivAt_id' p.2.2.1).const_mul p.1.2.1)).deriv]; ring
@[simp] lemma lagPartialV_osc1Lag (p : LagJet) : lagPartialV osc1Lag p = p.2.2.2 := by
  simp only [lagPartialV_def, osc1Lag_def]
  rw [(((hasDerivAt_id' p.1.2.2).mul_const p.2.2.2).sub_const _).deriv]; ring
@[simp] lemma lagPartialVm_osc1Lag (p : LagJet) : lagPartialVm osc1Lag p = p.1.2.2 := by
  simp only [lagPartialVm_def, osc1Lag_def]
  rw [(((hasDerivAt_id' p.2.2.2).const_mul p.1.2.2).sub_const _).deriv]; ring

/-- `osc1Lag` is a genuine nondegenerate first-order single-delay Lagrangian. -/
theorem isNonDegenerateDelayLagrangian_osc1Lag : IsNonDegenerateDelayLagrangian osc1Lag := by
  rw [isNonDegenerateDelayLagrangian_def]
  exact ⟨⟨((0, 0, 1), (0, 0, 1)), by simp⟩, ⟨((0, 0, 1), (0, 0, 1)), by simp⟩⟩

/-- Explicit Elsgolts equation `δL/δu_{(E)} = -u⁻ - u⁺ - ü⁻ - ü⁺` for `osc1Lag`. -/
theorem elsgoltsDeriv_osc1Lag (z : DODEJet) :
    elsgoltsDeriv osc1Lag z = -z.2.2.2.1 - z.1.2.1 - z.2.2.2.2.2 - z.1.2.2.2 := by
  rw [elsgoltsDeriv_def]; simp only [lagPartialU_osc1Lag, lagPartialUm_osc1Lag,
    lagPartialV_osc1Lag, lagPartialVm_osc1Lag, dodeToLag_def, dodeToLagPlus_def, ptJet2To1_def]
  rw [totalDerivBar_hd (by fun_prop)
    ((hd_lin z.2.2.2.2.1 z.2.2.2.2.2).fun_add (hd_lin z.1.2.2.1 z.1.2.2.2))]; ring

/-- Locally extremal evaluation of `oscX1` on `osc1Lag` (`cos t · δL/δu_{(E)}`). -/
theorem locallyExtremalExpr_oscX1_osc1Lag (z : DODEJet) :
    locallyExtremalExpr oscX1 osc1Lag z = Real.cos z.2.1.1 * elsgoltsDeriv osc1Lag z := by
  simp [locallyExtremalExpr_def]
/-- Locally extremal evaluation of `oscX2` on `osc1Lag` (`sin t · δL/δu_{(E)}`). -/
theorem locallyExtremalExpr_oscX2_osc1Lag (z : DODEJet) :
    locallyExtremalExpr oscX2 osc1Lag z = Real.sin z.2.1.1 * elsgoltsDeriv osc1Lag z := by
  simp [locallyExtremalExpr_def]

/-- Divergence potential `V_1 = -sin t⁻ u - sin t u⁻` for `X_1` on `osc1Lag`. -/
noncomputable def osc1DivV1 (r : DiffIntJet) : ℝ :=
  -Real.sin r.2.2.1 * r.2.1.2.1 - Real.sin r.2.1.1 * r.2.2.2.1
/-- Divergence-corrected Noether density `C_1 = C_{X_1} - V_1` for `osc1Lag`. -/
noncomputable def osc1C1 (r : DiffIntJet) : ℝ := noetherDensityC oscX1 osc1Lag r - osc1DivV1 r
/-- Noether difference flux `P_1 = P_{X_1}` for `osc1Lag`. -/
noncomputable def osc1P1 (p : LagJet) : ℝ := noetherFluxP oscX1 osc1Lag p
/-- First differential invariant `I_1 = cos t (u̇⁺ + u̇⁻) + sin t (u⁺ + u⁻)` of `osc1Lag`. -/
noncomputable def osc1I1 (r : DiffIntJet) : ℝ :=
  Real.cos r.2.1.1 * (r.1.2.2 + r.2.2.2.2) + Real.sin r.2.1.1 * (r.1.2.1 + r.2.2.2.1)

lemma osc1DivV1_def (r : DiffIntJet) :
    osc1DivV1 r = -Real.sin r.2.2.1 * r.2.1.2.1 - Real.sin r.2.1.1 * r.2.2.2.1 := by rfl
lemma osc1C1_def (r : DiffIntJet) :
    osc1C1 r = noetherDensityC oscX1 osc1Lag r - osc1DivV1 r := by rfl
lemma osc1P1_def (p : LagJet) : osc1P1 p = noetherFluxP oscX1 osc1Lag p := by rfl
lemma osc1I1_def (r : DiffIntJet) : osc1I1 r = Real.cos r.2.1.1 * (r.1.2.2 + r.2.2.2.2) +
    Real.sin r.2.1.1 * (r.1.2.1 + r.2.2.2.1) := by rfl

/-- Expanded coordinate formula for the divergence-corrected Noether density `osc1C1`. -/
theorem osc1C1_eq (r : DiffIntJet) : osc1C1 r = Real.cos r.2.1.1 * (r.1.2.2 + r.2.2.2.2) +
    Real.sin r.2.2.1 * r.2.1.2.1 + Real.sin r.2.1.1 * r.2.2.2.1 := by
  rw [osc1C1_def, noetherDensityC_def, osc1DivV1_def]
  simp only [xiCoeff_oscX1, etaCoeff_oscX1, lagPartialV_osc1Lag, lagPartialVm_osc1Lag]; ring
/-- Expanded coordinate formula `-cos t⁻ * u - sin t⁻ * u̇` for the Noether flux `osc1P1`. -/
theorem osc1P1_eq (p : LagJet) :
    osc1P1 p = -Real.cos p.2.1 * p.1.2.1 - Real.sin p.2.1 * p.1.2.2 := by
  rw [osc1P1_def, noetherFluxP_def]; simp only [xiCoeff_oscX1, etaCoeff_oscX1, zeta1_oscX1,
    lagPartialTm_osc1Lag, lagPartialUm_osc1Lag, lagPartialVm_osc1Lag]; ring

/-- Divergence invariance identity for `oscX1` on `osc1Lag` with potential `osc1DivV1`. -/
theorem lagInvarianceExpr_oscX1_osc1Lag_eq_totalDerivBar (z : DODEJet) :
    lagInvarianceExpr oscX1 osc1Lag (dodeToLag z) = totalDerivBar osc1DivV1 z := by
  rw [lagInvarianceExpr_def, prolongLag_eq_coord oscX1 (differentiable_osc1Lag _)]
  simp only [xiCoeff_oscX1, etaCoeff_oscX1, zeta1_oscX1, totalDerivPt1_const, lagPartialU_osc1Lag,
    lagPartialUm_osc1Lag, lagPartialV_osc1Lag, lagPartialVm_osc1Lag, dodeToLag_def, ptJet2To1_def]
  symm; rw [funext osc1DivV1_def]; refine totalDerivBar_hd (by fun_prop) ?_
  convert ((hd_sin z.2.2.1).fun_neg.fun_mul (hd_lin z.2.1.2.1 z.2.1.2.2.1)).fun_sub
    ((hd_sin z.2.1.1).fun_mul (hd_lin z.2.2.2.1 z.2.2.2.2.1)) using 1; ring_nf

/-- Shifted flux `(S₊ - 1) osc1P1` as a total derivative `totalDerivBar` on `DODEJet`. -/
theorem shiftDiffLag_osc1P1_eq_totalDerivBar (z : DODEJet) :
    shiftDiffLag osc1P1 (dodeToDiffInt z) =
      totalDerivBar (fun r ↦ -Real.sin r.2.1.1 * r.1.2.1 + Real.sin r.2.2.1 * r.2.1.2.1) z := by
  rw [shiftDiffLag_def, osc1P1_eq, osc1P1_eq]; simp only [dodeToDiffInt_def, ptJet2To1_def]
  symm; refine totalDerivBar_hd (by fun_prop) ?_
  convert ((hd_sin z.2.1.1).fun_neg.fun_mul (hd_lin z.1.2.1 z.1.2.2.1)).fun_add
    ((hd_sin z.2.2.1).fun_mul (hd_lin z.2.1.2.1 z.2.1.2.2.1)) using 1; ring_nf

/-- Divergence potential `V_2 = cos t⁻ u + cos t u⁻` for `X_2` on `osc1Lag`. -/
noncomputable def osc1DivV2 (r : DiffIntJet) : ℝ :=
  Real.cos r.2.2.1 * r.2.1.2.1 + Real.cos r.2.1.1 * r.2.2.2.1
/-- Divergence-corrected Noether density `C_2 = C_{X_2} - V_2` for `osc1Lag`. -/
noncomputable def osc1C2 (r : DiffIntJet) : ℝ := noetherDensityC oscX2 osc1Lag r - osc1DivV2 r
/-- Noether difference flux `P_2 = P_{X_2}` for `osc1Lag`. -/
noncomputable def osc1P2 (p : LagJet) : ℝ := noetherFluxP oscX2 osc1Lag p
/-- Second differential invariant `I_2 = sin t (u̇⁺ + u̇⁻) - cos t (u⁺ + u⁻)` of `osc1Lag`. -/
noncomputable def osc1I2 (r : DiffIntJet) : ℝ :=
  Real.sin r.2.1.1 * (r.1.2.2 + r.2.2.2.2) - Real.cos r.2.1.1 * (r.1.2.1 + r.2.2.2.1)

lemma osc1DivV2_def (r : DiffIntJet) :
    osc1DivV2 r = Real.cos r.2.2.1 * r.2.1.2.1 + Real.cos r.2.1.1 * r.2.2.2.1 := by rfl
lemma osc1C2_def (r : DiffIntJet) :
    osc1C2 r = noetherDensityC oscX2 osc1Lag r - osc1DivV2 r := by rfl
lemma osc1P2_def (p : LagJet) : osc1P2 p = noetherFluxP oscX2 osc1Lag p := by rfl
lemma osc1I2_def (r : DiffIntJet) : osc1I2 r = Real.sin r.2.1.1 * (r.1.2.2 + r.2.2.2.2) -
    Real.cos r.2.1.1 * (r.1.2.1 + r.2.2.2.1) := by rfl

/-- Expanded coordinate formula for the divergence-corrected Noether density `osc1C2`. -/
theorem osc1C2_eq (r : DiffIntJet) : osc1C2 r = Real.sin r.2.1.1 * (r.1.2.2 + r.2.2.2.2) -
    Real.cos r.2.2.1 * r.2.1.2.1 - Real.cos r.2.1.1 * r.2.2.2.1 := by
  rw [osc1C2_def, noetherDensityC_def, osc1DivV2_def]
  simp only [xiCoeff_oscX2, etaCoeff_oscX2, lagPartialV_osc1Lag, lagPartialVm_osc1Lag]; ring
/-- Expanded coordinate formula `-sin t⁻ * u + cos t⁻ * u̇` for the Noether flux `osc1P2`. -/
theorem osc1P2_eq (p : LagJet) :
    osc1P2 p = -Real.sin p.2.1 * p.1.2.1 + Real.cos p.2.1 * p.1.2.2 := by
  rw [osc1P2_def, noetherFluxP_def]; simp only [xiCoeff_oscX2, etaCoeff_oscX2, zeta1_oscX2,
    lagPartialTm_osc1Lag, lagPartialUm_osc1Lag, lagPartialVm_osc1Lag]; ring

/-- Divergence invariance identity for `oscX2` on `osc1Lag` with potential `osc1DivV2`. -/
theorem lagInvarianceExpr_oscX2_osc1Lag_eq_totalDerivBar (z : DODEJet) :
    lagInvarianceExpr oscX2 osc1Lag (dodeToLag z) = totalDerivBar osc1DivV2 z := by
  rw [lagInvarianceExpr_def, prolongLag_eq_coord oscX2 (differentiable_osc1Lag _)]
  simp only [xiCoeff_oscX2, etaCoeff_oscX2, zeta1_oscX2, totalDerivPt1_const, lagPartialU_osc1Lag,
    lagPartialUm_osc1Lag, lagPartialV_osc1Lag, lagPartialVm_osc1Lag, dodeToLag_def, ptJet2To1_def]
  symm; rw [funext osc1DivV2_def]; refine totalDerivBar_hd (by fun_prop) ?_
  convert ((hd_cos z.2.2.1).fun_mul (hd_lin z.2.1.2.1 z.2.1.2.2.1)).fun_add
    ((hd_cos z.2.1.1).fun_mul (hd_lin z.2.2.2.1 z.2.2.2.2.1)) using 1; ring_nf

/-- Shifted flux `(S₊ - 1) osc1P2` as a total derivative `totalDerivBar` on `DODEJet`. -/
theorem shiftDiffLag_osc1P2_eq_totalDerivBar (z : DODEJet) :
    shiftDiffLag osc1P2 (dodeToDiffInt z) =
      totalDerivBar (fun r ↦ Real.cos r.2.1.1 * r.1.2.1 - Real.cos r.2.2.1 * r.2.1.2.1) z := by
  rw [shiftDiffLag_def, osc1P2_eq, osc1P2_eq]; simp only [dodeToDiffInt_def, ptJet2To1_def]
  symm; refine totalDerivBar_hd (by fun_prop) ?_
  convert ((hd_cos z.2.1.1).fun_mul (hd_lin z.1.2.1 z.1.2.2.1)).fun_sub
    ((hd_cos z.2.2.1).fun_mul (hd_lin z.2.1.2.1 z.2.1.2.2.1)) using 1; ring_nf

private lemma osc1_noether_core {X : Manifold.PointVectorField 1} {V₀ V₁ I : DiffIntJet → ℝ}
    (hξ : ∀ p : ℝ × ℝ, xiCoeff X p.1 p.2 = 0)
    (hη : Differentiable ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2))
    (hV₀ : Differentiable ℝ V₀) (hV₁ : Differentiable ℝ V₁)
    (hdiv : ∀ z : DODEJet, lagInvarianceExpr X osc1Lag (dodeToLag z) = totalDerivBar V₀ z)
    (hflux : ∀ z : DODEJet, shiftDiffLag (noetherFluxP X osc1Lag) (dodeToDiffInt z) =
      totalDerivBar V₁ z)
    (hI : ∀ r : DiffIntJet, (noetherDensityC X osc1Lag r - V₀ r) - V₁ r = I r) (τ : ℝ) :
    (∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (elsgoltsDeriv osc1Lag) τ Set.univ u →
      ∀ t : ℝ, totalDerivBar (fun r ↦ noetherDensityC X osc1Lag r - V₀ r) (curveDODEJet u τ t) =
        shiftDiffLag (noetherFluxP X osc1Lag) (curveDiffIntJet u τ t)) ∧
    SatisfiesDiffFirstIntegralEqOn (elsgoltsDeriv osc1Lag) τ Set.univ I ∧
    IsDifferentialFirstIntegralOn (elsgoltsDeriv osc1Lag) τ Set.univ I := by
  have hdd : ∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u →
      IsDODESolutionOn (elsgoltsDeriv osc1Lag) τ Set.univ u → ∀ t : ℝ,
        totalDerivBar (fun r ↦ noetherDensityC X osc1Lag r - V₀ r) (curveDODEJet u τ t) =
          shiftDiffLag (noetherFluxP X osc1Lag) (curveDiffIntJet u τ t) := by
    intro u hu hsol t
    have hext : IsDODESolutionOn (locallyExtremalExpr X osc1Lag) τ Set.univ u := by
      rw [isDODESolutionOn_iff] at hsol ⊢
      intro s hs; rw [locallyExtremalExpr_def, hξ (_, _), hsol s hs]; ring
    simpa [shiftDiff2_def, shiftDiffLag_def, curveDODEJet_def, curveDiffIntJet_def] using
      (divergence_noether_dode (W := fun _ ↦ 0) hu hext
        (fun s _ ↦ by simpa [shiftDiff2_def] using hdiv (curveDODEJet u τ s))
        (fun _ _ ↦ contDiff_osc1Lag.contDiffAt) (fun _ _ ↦ contDiff_osc1Lag.contDiffAt)
        (fun _ _ ↦ by rw [funext hξ]; exact differentiableAt_const 0)
        (fun _ _ ↦ hη _) (fun _ _ ↦ hV₀ _) t (mem_univ t)).1
  have hC : Differentiable ℝ (fun r ↦ noetherDensityC X osc1Lag r - V₀ r) := fun r ↦
    (differentiableAt_noetherDensityC contDiff_osc1Lag.contDiffAt contDiff_osc1Lag.contDiffAt
      (by rw [funext hξ]; exact differentiableAt_const 0) (hη _)).fun_sub (hV₀ r)
  have hsat : SatisfiesDiffFirstIntegralEqOn (elsgoltsDeriv osc1Lag) τ Set.univ I := by
    rw [← funext hI]; exact divergence_noether_diff_first_integral_eq (W₀ := fun _ ↦ 0)
      (fun u hu hsol t _ ↦ by simpa [shiftDiff2_def, shiftDiffLag_def, curveDODEJet_def,
        curveDiffIntJet_def] using hdd hu hsol t)
      (fun u _ _ t _ ↦ by
        have hx := hflux (curveDODEJet u τ t)
        rw [dodeToDiffInt_curveDODEJet, shiftDiffLag_def, curveDiffIntJet_def] at hx
        rw [shiftDiff2_def, curveDODEJet_def, ptJet2To1_curveJet2, ptJet2To1_curveJet2,
          ptJet2To1_curveJet2, sub_zero]
        simpa [curveDODEJet_def] using hx)
      (fun u _ _ t _ ↦ hC (curveDiffIntJet u τ t))
      (fun u _ _ t _ ↦ hV₁ (curveDiffIntJet u τ t))
  exact ⟨hdd, hsat, isDifferentialFirstIntegralOn_of_totalDerivBar_eq_zero isOpen_univ
    isPreconnected_univ (fun _ _ _ _ ↦ by rw [← funext hI]; exact (hC _).fun_sub (hV₁ _)) hsat⟩

private lemma osc1_X1_noether (τ : ℝ) :
    (∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (elsgoltsDeriv osc1Lag) τ Set.univ u →
      ∀ t : ℝ, totalDerivBar (fun r ↦ noetherDensityC oscX1 osc1Lag r - osc1DivV1 r)
        (curveDODEJet u τ t) = shiftDiffLag (noetherFluxP oscX1 osc1Lag)
          (curveDiffIntJet u τ t)) ∧
    SatisfiesDiffFirstIntegralEqOn (elsgoltsDeriv osc1Lag) τ Set.univ osc1I1 ∧
    IsDifferentialFirstIntegralOn (elsgoltsDeriv osc1Lag) τ Set.univ osc1I1 :=
  osc1_noether_core (X := oscX1) (V₀ := osc1DivV1)
    (V₁ := fun r : DiffIntJet ↦ -Real.sin r.2.1.1 * r.1.2.1 + Real.sin r.2.2.1 * r.2.1.2.1)
    (fun _ ↦ xiCoeff_oscX1 _ _) (by simp only [etaCoeff_oscX1]; fun_prop)
    (by rw [funext osc1DivV1_def]; fun_prop) (by fun_prop)
    lagInvarianceExpr_oscX1_osc1Lag_eq_totalDerivBar
    (fun z ↦ by simpa [funext osc1P1_def] using shiftDiffLag_osc1P1_eq_totalDerivBar z)
    (fun r ↦ by rw [← osc1C1_def, osc1C1_eq, osc1I1_def]; ring) τ

private lemma osc1_X2_noether (τ : ℝ) :
    (∀ ⦃u : ℝ → ℝ⦄, ContDiff ℝ 2 u → IsDODESolutionOn (elsgoltsDeriv osc1Lag) τ Set.univ u →
      ∀ t : ℝ, totalDerivBar (fun r ↦ noetherDensityC oscX2 osc1Lag r - osc1DivV2 r)
        (curveDODEJet u τ t) = shiftDiffLag (noetherFluxP oscX2 osc1Lag)
          (curveDiffIntJet u τ t)) ∧
    SatisfiesDiffFirstIntegralEqOn (elsgoltsDeriv osc1Lag) τ Set.univ osc1I2 ∧
    IsDifferentialFirstIntegralOn (elsgoltsDeriv osc1Lag) τ Set.univ osc1I2 :=
  osc1_noether_core (X := oscX2) (V₀ := osc1DivV2)
    (V₁ := fun r : DiffIntJet ↦ Real.cos r.2.1.1 * r.1.2.1 - Real.cos r.2.2.1 * r.2.1.2.1)
    (fun _ ↦ xiCoeff_oscX2 _ _) (by simp only [etaCoeff_oscX2]; fun_prop)
    (by rw [funext osc1DivV2_def]; fun_prop) (by fun_prop)
    lagInvarianceExpr_oscX2_osc1Lag_eq_totalDerivBar
    (fun z ↦ by simpa [funext osc1P2_def] using shiftDiffLag_osc1P2_eq_totalDerivBar z)
    (fun r ↦ by rw [← osc1C2_def, osc1C2_eq, osc1I2_def]; ring) τ

/-- Differential-difference relation `D̄(osc1C1) = (S₊ - 1) osc1P1` along global `C²` solutions
of `elsgoltsDeriv osc1Lag = 0`. -/
theorem osc1_dd_relation_X1 {τ : ℝ} {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hsol : IsDODESolutionOn (elsgoltsDeriv osc1Lag) τ Set.univ u) (t : ℝ) :
    totalDerivBar osc1C1 (curveDODEJet u τ t) = shiftDiffLag osc1P1 (curveDiffIntJet u τ t) := by
  simpa [funext osc1C1_def, funext osc1P1_def] using (osc1_X1_noether τ).1 hu hsol t
/-- Infinitesimal conservation `D̄(osc1I1) = 0` along global `C²` solutions of
`elsgoltsDeriv osc1Lag = 0` for any delay `τ`. -/
theorem satisfiesDiffFirstIntegralEqOn_osc1I1 (τ : ℝ) :
    SatisfiesDiffFirstIntegralEqOn (elsgoltsDeriv osc1Lag) τ Set.univ osc1I1 :=
  (osc1_X1_noether τ).2.1
/-- `I_1 = cos t (u̇⁺ + u̇⁻) + sin t (u⁺ + u⁻)` is a differential first integral of `osc1Lag`. -/
theorem isDifferentialFirstIntegralOn_osc1I1 (τ : ℝ) :
    IsDifferentialFirstIntegralOn (elsgoltsDeriv osc1Lag) τ Set.univ osc1I1 :=
  (osc1_X1_noether τ).2.2

/-- Differential-difference relation `D̄(osc1C2) = (S₊ - 1) osc1P2` along global `C²` solutions
of `elsgoltsDeriv osc1Lag = 0`. -/
theorem osc1_dd_relation_X2 {τ : ℝ} {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hsol : IsDODESolutionOn (elsgoltsDeriv osc1Lag) τ Set.univ u) (t : ℝ) :
    totalDerivBar osc1C2 (curveDODEJet u τ t) = shiftDiffLag osc1P2 (curveDiffIntJet u τ t) := by
  simpa [funext osc1C2_def, funext osc1P2_def] using (osc1_X2_noether τ).1 hu hsol t
/-- Infinitesimal conservation `D̄(osc1I2) = 0` along global `C²` solutions of
`elsgoltsDeriv osc1Lag = 0` for any delay `τ`. -/
theorem satisfiesDiffFirstIntegralEqOn_osc1I2 (τ : ℝ) :
    SatisfiesDiffFirstIntegralEqOn (elsgoltsDeriv osc1Lag) τ Set.univ osc1I2 :=
  (osc1_X2_noether τ).2.1
/-- `I_2 = sin t (u̇⁺ + u̇⁻) - cos t (u⁺ + u⁻)` is a differential first integral of `osc1Lag`. -/
theorem isDifferentialFirstIntegralOn_osc1I2 (τ : ℝ) :
    IsDifferentialFirstIntegralOn (elsgoltsDeriv osc1Lag) τ Set.univ osc1I2 :=
  (osc1_X2_noether τ).2.2

/-! ### 4. Algebraic elimination and integration-free step recurrence for Oscillator 1 -/

/-- Algebraic velocity elimination: `I_1 = A, I_2 = B` imply `u⁺ + u⁻ = A sin t - B cos t`. -/
theorem osc1_position_sum_of_first_integrals {r : DiffIntJet} {A B : ℝ}
    (h1 : osc1I1 r = A) (h2 : osc1I2 r = B) :
    r.1.2.1 + r.2.2.2.1 = A * Real.sin r.2.1.1 - B * Real.cos r.2.1.1 := by
  rw [← h1, ← h2, osc1I1_def, osc1I2_def]
  linear_combination -(r.1.2.1 + r.2.2.2.1) * Real.sin_sq_add_cos_sq r.2.1.1

/-- Shifted global recurrence `u(t) + u(t - 2τ) = A sin(t - τ) - B cos(t - τ)`. -/
theorem osc1_shifted_recurrence_of_constants {τ t₀ A B : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hsol : IsDODESolutionOn (elsgoltsDeriv osc1Lag) τ Set.univ u)
    (hA : osc1I1 (curveDiffIntJet u τ t₀) = A) (hB : osc1I2 (curveDiffIntJet u τ t₀) = B)
    (t : ℝ) : u t + u (t - 2 * τ) = A * Real.sin (t - τ) - B * Real.cos (t - τ) := by
  have h1 : osc1I1 (curveDiffIntJet u τ (t - τ)) = A := by
    rw [(isDifferentialFirstIntegralOn_def _ _ _ _).mp (isDifferentialFirstIntegralOn_osc1I1 τ)
      hu hsol (mem_univ (t - τ)) (mem_univ t₀), hA]
  have h2 : osc1I2 (curveDiffIntJet u τ (t - τ)) = B := by
    rw [(isDifferentialFirstIntegralOn_def _ _ _ _).mp (isDifferentialFirstIntegralOn_osc1I2 τ)
      hu hsol (mem_univ (t - τ)) (mem_univ t₀), hB]
  simpa [curveDiffIntJet_def, curveJet1_def, show t - τ + τ = t by ring,
    show t - τ - τ = t - 2 * τ by ring] using osc1_position_sum_of_first_integrals h1 h2

/-- Exact value of `A = I_1(-τ)` determined by initial history `φ` on `[-2τ, 0]`. -/
noncomputable def osc1InitA (φ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  Real.cos τ * (deriv φ 0 + deriv φ (-2 * τ)) - Real.sin τ * (φ 0 + φ (-2 * τ))
/-- Exact value of `B = I_2(-τ)` determined by initial history `φ` on `[-2τ, 0]`. -/
noncomputable def osc1InitB (φ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  -Real.sin τ * (deriv φ 0 + deriv φ (-2 * τ)) - Real.cos τ * (φ 0 + φ (-2 * τ))
/-- Unrotated constant `φ'(0) + φ'(-2τ)` printed in the source text (`cos τ = 1, sin τ = 0`). -/
noncomputable def osc1InitAPaper (φ : ℝ → ℝ) (τ : ℝ) : ℝ := deriv φ 0 + deriv φ (-2 * τ)
/-- Unrotated constant `-φ(0) - φ(-2τ)` printed in the source text (`cos τ = 1, sin τ = 0`). -/
noncomputable def osc1InitBPaper (φ : ℝ → ℝ) (τ : ℝ) : ℝ := -φ 0 - φ (-2 * τ)

lemma osc1InitA_def (φ : ℝ → ℝ) (τ : ℝ) : osc1InitA φ τ =
    Real.cos τ * (deriv φ 0 + deriv φ (-2 * τ)) - Real.sin τ * (φ 0 + φ (-2 * τ)) := by rfl
lemma osc1InitB_def (φ : ℝ → ℝ) (τ : ℝ) : osc1InitB φ τ =
    -Real.sin τ * (deriv φ 0 + deriv φ (-2 * τ)) - Real.cos τ * (φ 0 + φ (-2 * τ)) := by rfl
lemma osc1InitAPaper_def (φ : ℝ → ℝ) (τ : ℝ) :
    osc1InitAPaper φ τ = deriv φ 0 + deriv φ (-2 * τ) := by rfl
lemma osc1InitBPaper_def (φ : ℝ → ℝ) (τ : ℝ) :
    osc1InitBPaper φ τ = -φ 0 - φ (-2 * τ) := by rfl

/-- Agreement of `osc1InitA`, `osc1InitB` with the unrotated constants `osc1InitAPaper`,
`osc1InitBPaper` when `cos τ = 1` and `sin τ = 0`. -/
theorem osc1Init_eq_paper_of_trig {φ : ℝ → ℝ} {τ : ℝ}
    (hc : Real.cos τ = 1) (hs : Real.sin τ = 0) :
    osc1InitA φ τ = osc1InitAPaper φ τ ∧ osc1InitB φ τ = osc1InitBPaper φ τ := by
  simp [osc1InitA_def, osc1InitB_def, osc1InitAPaper_def, osc1InitBPaper_def, hc, hs]; ring

/-- Shifted global recurrence determined directly by initial data `φ` on `[-2τ, 0]`. -/
theorem osc1_ivp_shifted_recurrence {φ u : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hu : ContDiff ℝ 2 u)
    (hsol : IsDODESolutionOn (elsgoltsDeriv osc1Lag) τ Set.univ u)
    (hinit : ∀ s ∈ Set.Icc (-2 * τ) 0, u s = φ s ∧ deriv u s = deriv φ s) (t : ℝ) :
    u t + u (t - 2 * τ) =
      osc1InitA φ τ * Real.sin (t - τ) - osc1InitB φ τ * Real.cos (t - τ) := by
  have h0 := hinit 0 ⟨by linarith, le_rfl⟩; have hm := hinit (-2 * τ) ⟨le_rfl, by linarith⟩
  refine osc1_shifted_recurrence_of_constants (t₀ := -τ) hu hsol ?_ ?_ t
  · rw [osc1I1_def, osc1InitA_def, curveDiffIntJet_def]
    simp only [curveJet1_def, show -τ + τ = 0 by ring, show -τ - τ = -2 * τ by ring,
      Real.cos_neg, Real.sin_neg]; rw [h0.1, h0.2, hm.1, hm.2]; ring
  · rw [osc1I2_def, osc1InitB_def, curveDiffIntJet_def]
    simp only [curveJet1_def, show -τ + τ = 0 by ring, show -τ - τ = -2 * τ by ring,
      Real.cos_neg, Real.sin_neg]; rw [h0.1, h0.2, hm.1, hm.2]

/-- First-step integration-free solution formula on `[0, 2τ]`. -/
theorem osc1_ivp_step1 {φ u : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hu : ContDiff ℝ 2 u)
    (hsol : IsDODESolutionOn (elsgoltsDeriv osc1Lag) τ Set.univ u)
    (hinit : ∀ s ∈ Set.Icc (-2 * τ) 0, u s = φ s ∧ deriv u s = deriv φ s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * τ)) : u t =
      osc1InitA φ τ * Real.sin (t - τ) - osc1InitB φ τ * Real.cos (t - τ) - φ (t - 2 * τ) := by
  have hrec := osc1_ivp_shifted_recurrence hτ hu hsol hinit t
  rw [(hinit (t - 2 * τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩).1] at hrec; linarith

/-- Second-step integration-free solution formula on `[2τ, 4τ]`. -/
theorem osc1_ivp_step2 {φ u : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hu : ContDiff ℝ 2 u)
    (hsol : IsDODESolutionOn (elsgoltsDeriv osc1Lag) τ Set.univ u)
    (hinit : ∀ s ∈ Set.Icc (-2 * τ) 0, u s = φ s ∧ deriv u s = deriv φ s)
    {t : ℝ} (ht : t ∈ Set.Icc (2 * τ) (4 * τ)) :
    u t = osc1InitA φ τ * Real.sin (t - τ) - osc1InitB φ τ * Real.cos (t - τ) -
      osc1InitA φ τ * Real.sin (t - 3 * τ) + osc1InitB φ τ * Real.cos (t - 3 * τ) +
      φ (t - 4 * τ) := by
  have hrec := osc1_ivp_shifted_recurrence hτ hu hsol hinit t
  have h1 := osc1_ivp_step1 hτ hu hsol hinit (t := t - 2 * τ)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [show t - 2 * τ - τ = t - 3 * τ by ring, show t - 2 * τ - 2 * τ = t - 4 * τ by ring] at h1
  linarith

private lemma alt_trig_sum_succ (A B τ t : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 2), (-1 : ℝ) ^ j *
        (A * Real.sin (t - (2 * (j : ℝ) + 1) * τ) - B * Real.cos (t - (2 * (j : ℝ) + 1) * τ))) =
      (A * Real.sin (t - τ) - B * Real.cos (t - τ)) -
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j *
          (A * Real.sin (t - 2 * τ - (2 * (j : ℝ) + 1) * τ) -
            B * Real.cos (t - 2 * τ - (2 * (j : ℝ) + 1) * τ)) := by
  rw [Finset.sum_range_succ' _ (k + 1)]
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, pow_zero]
  have htail : ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (j + 1) *
      (A * Real.sin (t - (2 * ↑(j + 1) + 1) * τ) - B * Real.cos (t - (2 * ↑(j + 1) + 1) * τ)) =
      -(∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j *
        (A * Real.sin (t - 2 * τ - (2 * (j : ℝ) + 1) * τ) -
          B * Real.cos (t - 2 * τ - (2 * (j : ℝ) + 1) * τ))) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show t - (2 * ↑(j + 1) + 1) * τ = t - 2 * τ - (2 * (j : ℝ) + 1) * τ by push_cast; ring,
      pow_succ]; ring
  rw [htail]; ring

/-- General `k`-step closed-form integration-free recurrence on `[2kτ, 2(k + 1)τ]` (`k : ℕ`). -/
theorem osc1_ivp_step_nat {φ u : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hu : ContDiff ℝ 2 u)
    (hsol : IsDODESolutionOn (elsgoltsDeriv osc1Lag) τ Set.univ u)
    (hinit : ∀ s ∈ Set.Icc (-2 * τ) 0, u s = φ s ∧ deriv u s = deriv φ s)
    (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (2 * (k : ℝ) * τ) (2 * ((k : ℝ) + 1) * τ)) :
    u t = (∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (osc1InitA φ τ * Real.sin (t - (2 * (j : ℝ) + 1) * τ) -
          osc1InitB φ τ * Real.cos (t - (2 * (j : ℝ) + 1) * τ))) +
      (-1 : ℝ) ^ (k + 1) * φ (t - 2 * ((k : ℝ) + 1) * τ) := by
  induction k generalizing t with
  | zero =>
    have h1 := osc1_ivp_step1 hτ hu hsol hinit (by simpa using ht)
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, pow_zero, one_mul,
      zero_add, mul_zero, pow_one, neg_one_mul]
    rw [show t - 2 * 1 * τ = t - 2 * τ by ring]; linarith
  | succ k ih =>
    have hrec := osc1_ivp_shifted_recurrence hτ hu hsol hinit t
    have hprev := ih (t := t - 2 * τ)
      (by push_cast at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [alt_trig_sum_succ,
      show t - 2 * (↑(k + 1) + 1) * τ = t - 2 * τ - 2 * ((k : ℝ) + 1) * τ by push_cast; ring,
      pow_succ (-1 : ℝ) (k + 1)]; linarith

private lemma deriv2_cos (s : ℝ) : deriv (deriv Real.cos) s = -Real.cos s := by
  rw [show deriv Real.cos = fun r ↦ -Real.sin r from funext fun _ ↦ Real.deriv_cos]
  exact (Real.hasDerivAt_sin s).fun_neg.deriv

/-- `Real.cos` is a global solution of `elsgoltsDeriv osc1Lag = 0` for any delay `τ`. -/
theorem isDODESolutionOn_cos_elsgolts_osc1Lag (τ : ℝ) :
    IsDODESolutionOn (elsgoltsDeriv osc1Lag) τ Set.univ Real.cos := by
  rw [isDODESolutionOn_iff]; intro t _
  simp only [elsgoltsDeriv_osc1Lag, curveDODEJet_def, curveJet2_def, deriv2_cos]; ring

/-- Counterexample at `τ = π / 4 > 0` refuting `osc1InitAPaper` and `osc1InitBPaper`. -/
theorem osc1_unrotated_init_counterexample :
    let τ := Real.pi / 4; let u := Real.cos
    0 < τ ∧ ContDiff ℝ ∞ u ∧ IsDODESolutionOn (elsgoltsDeriv osc1Lag) τ Set.univ u ∧
      SatisfiesTwoDelayIVP u 0 τ u ∧ u 0 + u (0 - 2 * τ) ≠
        osc1InitAPaper u τ * Real.sin (0 - τ) - osc1InitBPaper u τ * Real.cos (0 - τ) := by
  dsimp only; refine ⟨by positivity, Real.contDiff_cos, isDODESolutionOn_cos_elsgolts_osc1Lag _,
    (satisfiesTwoDelayIVP_iff _ _ _ _).mpr fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun heq ↦ ?_⟩
  rw [osc1InitAPaper_def, osc1InitBPaper_def, Real.deriv_cos, Real.deriv_cos,
    show (0 : ℝ) - 2 * (Real.pi / 4) = -(Real.pi / 2) by ring,
    show -2 * (Real.pi / 4) = -(Real.pi / 2) by ring,
    show (0 : ℝ) - Real.pi / 4 = -(Real.pi / 4) by ring] at heq
  simp only [Real.cos_zero, Real.cos_neg, Real.cos_pi_div_two, Real.sin_zero, Real.sin_neg,
    Real.sin_pi_div_two, Real.sin_pi_div_four, Real.cos_pi_div_four] at heq; linarith

/-! ### 5. Horizontal equation, `I_3`, symmetry admissions, and non-divergence of `2 L` -/

/-- Horizontally variational equation `δL/δt = ü u̇⁺ + u̇ ü⁺ + u̇ u⁻ + u u̇⁻` for `osc1Lag`. -/
theorem horizVarDeriv_osc1Lag (z : DODEJet) :
    horizVarDeriv osc1Lag z = z.2.1.2.2.2 * z.1.2.2.1 + z.2.1.2.2.1 * z.1.2.2.2 +
      z.2.1.2.2.1 * z.2.2.2.1 + z.2.1.2.1 * z.2.2.2.2.1 := by
  have heq : horizVarDeriv osc1Lag z =
      totalDerivBar (fun r : DiffIntJet ↦ r.2.1.2.2 * r.1.2.2 + r.2.1.2.1 * r.2.2.2.1) z := by
    rw [horizVarDeriv_def]; simp only [lagPartialT_osc1Lag, lagPartialTm_osc1Lag, zero_add]
    congr 1; funext r; simp only [lagPartialV_osc1Lag, lagPartialVm_osc1Lag, osc1Lag_def]; ring
  rw [heq]; refine totalDerivBar_hd (by fun_prop) ?_
  convert ((hd_lin z.2.1.2.2.1 z.2.1.2.2.2).fun_mul (hd_lin z.1.2.2.1 z.1.2.2.2)).fun_add
    ((hd_lin z.2.1.2.1 z.2.1.2.2.1).fun_mul (hd_lin z.2.2.2.1 z.2.2.2.2.1)) using 1
  simp only [zero_mul, add_zero]; ring

/-- Conserved quantity `I_3 = C_3 = -u̇ u̇⁺ - u u⁻` associated with `X_3 = ∂_t` for `osc1Lag`. -/
def osc1I3 (r : DiffIntJet) : ℝ := -r.2.1.2.2 * r.1.2.2 - r.2.1.2.1 * r.2.2.2.1
lemma osc1I3_def (r : DiffIntJet) :
    osc1I3 r = -r.2.1.2.2 * r.1.2.2 - r.2.1.2.1 * r.2.2.2.1 := by rfl

/-- Time-translation invariance `X_3(osc1Lag) + osc1Lag · D_t(ξ_3) = 0` on `LagJet`. -/
theorem lagInvarianceExpr_oscX3_osc1Lag (p : LagJet) : lagInvarianceExpr oscX3 osc1Lag p = 0 :=
  (noether_data_indep_t (L := osc1Lag) (fun _ _ _ _ _ _ _ _ ↦ rfl)).1 p
/-- Vanishing of the Noether difference flux `noetherFluxP oscX3 osc1Lag` on `LagJet`. -/
theorem noetherFluxP_oscX3_osc1Lag (p : LagJet) : noetherFluxP oscX3 osc1Lag p = 0 :=
  (noether_data_indep_t (L := osc1Lag) (fun _ _ _ _ _ _ _ _ ↦ rfl)).2.1 p
/-- Identification of the Noether density `noetherDensityC oscX3 osc1Lag` with `osc1I3`. -/
theorem noetherDensityC_oscX3_osc1Lag (r : DiffIntJet) :
    noetherDensityC oscX3 osc1Lag r = osc1I3 r := by
  rw [oscX3_def, (noether_data_indep_t (L := osc1Lag) (fun _ _ _ _ _ _ _ _ ↦ rfl)).2.2.2 r]
  simp only [osc1Lag_def, lagPartialV_osc1Lag, lagPartialVm_osc1Lag, osc1I3_def]; ring

/-- `I_3 = -u̇ u̇⁺ - u u⁻` is a differential first integral of `horizVarDeriv osc1Lag = 0`. -/
theorem isDifferentialFirstIntegralOn_osc1I3 (τ : ℝ) :
    IsDifferentialFirstIntegralOn (horizVarDeriv osc1Lag) τ Set.univ osc1I3 := by
  have h := noether_indep_t_diff_first_integral isOpen_univ isPreconnected_univ
    (L := osc1Lag) (τ := τ) contDiff_osc1Lag (fun _ _ _ _ _ _ _ _ ↦ rfl)
  have heq : (fun r : DiffIntJet ↦ osc1Lag (r.2.1, r.2.2) -
      r.2.1.2.2 * lagPartialV osc1Lag (r.2.1, r.2.2) -
      r.2.1.2.2 * lagPartialVm osc1Lag (r.1, r.2.1)) = osc1I3 := by
    funext r; simp only [osc1Lag_def, lagPartialV_osc1Lag, lagPartialVm_osc1Lag, osc1I3_def]; ring
  rwa [heq] at h

private lemma deriv_cos_linear (c t : ℝ) :
    deriv (fun s ↦ Real.cos (c * s)) t = -c * Real.sin (c * t) ∧
      deriv (deriv (fun s ↦ Real.cos (c * s))) t = -c ^ 2 * Real.cos (c * t) := by
  have hd : ∀ s, HasDerivAt (fun r ↦ Real.cos (c * r)) (-c * Real.sin (c * s)) s := fun s ↦ by
    convert ((hasDerivAt_id' s).const_mul c).cos using 1; ring
  exact ⟨(hd t).deriv, by
    rw [funext fun s ↦ (hd s).deriv, ((((hasDerivAt_id' t).const_mul c).sin).const_mul (-c)).deriv]
    ring⟩

/-- For every `τ ≠ 0`, `I_3` fails to be a differential first integral of
`elsgoltsDeriv osc1Lag`. -/
theorem not_isDifferentialFirstIntegralOn_elsgolts_osc1I3 {τ : ℝ} (hτ : τ ≠ 0) :
    ¬ IsDifferentialFirstIntegralOn (elsgoltsDeriv osc1Lag) τ Set.univ osc1I3 := by
  rw [isDifferentialFirstIntegralOn_def]; intro hI
  let c : ℝ := Real.pi / (2 * τ); let u : ℝ → ℝ := fun t ↦ Real.cos (c * t)
  have hsol : IsDODESolutionOn (elsgoltsDeriv osc1Lag) τ Set.univ u := by
    rw [isDODESolutionOn_iff]; intro t _
    simp only [elsgoltsDeriv_osc1Lag, curveDODEJet_def, curveJet2_def, u, (deriv_cos_linear c _).2]
    rw [show c * (t + τ) = c * t + Real.pi / 2 by dsimp [c]; field_simp [hτ],
      show c * (t - τ) = c * t - Real.pi / 2 by dsimp [c]; field_simp [hτ],
      Real.cos_add_pi_div_two, Real.cos_sub_pi_div_two]; ring
  have heq := hI (by dsimp [u]; fun_prop) hsol (mem_univ (0 : ℝ)) (mem_univ (τ / 2))
  simp only [osc1I3_def, curveDiffIntJet_def, curveJet1_def, u, (deriv_cos_linear c _).1] at heq
  rw [show c * (0 + τ) = Real.pi / 2 by dsimp [c]; field_simp [hτ]; ring,
    show c * 0 = 0 by ring,
    show c * (0 - τ) = -(Real.pi / 2) by dsimp [c]; field_simp [hτ]; ring,
    show c * (τ / 2) = Real.pi / 4 by dsimp [c]; field_simp [hτ]; ring,
    show c * (τ / 2 + τ) = Real.pi - Real.pi / 4 by dsimp [c]; field_simp [hτ]; ring,
    show c * (τ / 2 - τ) = -(Real.pi / 4) by dsimp [c]; field_simp [hτ]; ring,
    Real.sin_pi_sub] at heq
  simp only [Real.sin_zero, Real.cos_zero, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two,
    Real.sin_pi_div_four, Real.cos_pi_div_four] at heq
  nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), show 0 < c ^ 2 + 1 by positivity]

private lemma fderiv_elsgolts_osc1Lag (z dz : DODEJet) :
    fderiv ℝ (elsgoltsDeriv osc1Lag) z dz = -dz.2.2.2.1 - dz.1.2.1 - dz.2.2.2.2.2 - dz.1.2.2.2 := by
  rw [funext elsgoltsDeriv_osc1Lag]; exact fderiv_dode_hd (by fun_prop)
    (((hd_lin z.2.2.2.1 dz.2.2.2.1).fun_neg.fun_sub (hd_lin z.1.2.1 dz.1.2.1)).fun_sub
      (hd_lin z.2.2.2.2.2 dz.2.2.2.2.2) |>.fun_sub (hd_lin z.1.2.2.2 dz.1.2.2.2))

private lemma fderiv_horiz_osc1Lag (z dz : DODEJet) :
    fderiv ℝ (horizVarDeriv osc1Lag) z dz =
      dz.2.1.2.2.2 * z.1.2.2.1 + z.2.1.2.2.2 * dz.1.2.2.1 +
        dz.2.1.2.2.1 * z.1.2.2.2 + z.2.1.2.2.1 * dz.1.2.2.2 +
        dz.2.1.2.2.1 * z.2.2.2.1 + z.2.1.2.2.1 * dz.2.2.2.1 +
        dz.2.1.2.1 * z.2.2.2.2.1 + z.2.1.2.1 * dz.2.2.2.2.1 := by
  rw [funext horizVarDeriv_osc1Lag]; refine fderiv_dode_hd (by fun_prop) ?_
  convert (((hd_lin z.2.1.2.2.2 dz.2.1.2.2.2).fun_mul (hd_lin z.1.2.2.1 dz.1.2.2.1)).fun_add
      ((hd_lin z.2.1.2.2.1 dz.2.1.2.2.1).fun_mul (hd_lin z.1.2.2.2 dz.1.2.2.2))).fun_add
      ((hd_lin z.2.1.2.2.1 dz.2.1.2.2.1).fun_mul (hd_lin z.2.2.2.1 dz.2.2.2.1)) |>.fun_add
      ((hd_lin z.2.1.2.1 dz.2.1.2.1).fun_mul (hd_lin z.2.2.2.2.1 dz.2.2.2.2.1)) using 1
  simp only [zero_mul, add_zero]; ring

/-- `oscX1` is a global Lie point symmetry of `elsgoltsDeriv osc1Lag = 0` for any delay `τ`. -/
theorem isDODESymmetry_oscX1_elsgolts_osc1Lag (τ : ℝ) :
    IsDODESymmetry τ oscX1 (elsgoltsDeriv osc1Lag) := by
  rw [isDODESymmetry_iff]; intro z _ _ _
  rw [prolongDODE_def, fderiv_elsgolts_osc1Lag]; simp [chi2_def]; ring
/-- `oscX2` is a global Lie point symmetry of `elsgoltsDeriv osc1Lag = 0` for any delay `τ`. -/
theorem isDODESymmetry_oscX2_elsgolts_osc1Lag (τ : ℝ) :
    IsDODESymmetry τ oscX2 (elsgoltsDeriv osc1Lag) := by
  rw [isDODESymmetry_iff]; intro z _ _ _
  rw [prolongDODE_def, fderiv_elsgolts_osc1Lag]; simp [chi2_def]; ring
/-- `oscX3` is a global Lie point symmetry of `elsgoltsDeriv osc1Lag = 0` for any delay `τ`. -/
theorem isDODESymmetry_oscX3_elsgolts_osc1Lag (τ : ℝ) :
    IsDODESymmetry τ oscX3 (elsgoltsDeriv osc1Lag) := by
  rw [isDODESymmetry_iff]; intro z _ _ _
  rw [prolongDODE_def, fderiv_elsgolts_osc1Lag]; simp [chi2_def]
/-- `oscX4` is a global Lie point symmetry of `elsgoltsDeriv osc1Lag = 0` for any delay `τ`. -/
theorem isDODESymmetry_oscX4_elsgolts_osc1Lag (τ : ℝ) :
    IsDODESymmetry τ oscX4 (elsgoltsDeriv osc1Lag) := by
  rw [isDODESymmetry_iff]; intro z _ _ hz; rw [prolongDODE_def, fderiv_elsgolts_osc1Lag]
  simp only [chi2_def, etaCoeff_oscX4, zeta2_oscX4]; rwa [elsgoltsDeriv_osc1Lag] at hz
/-- `oscX3` is a global Lie point symmetry of `horizVarDeriv osc1Lag = 0` for any delay `τ`. -/
theorem isDODESymmetry_oscX3_horiz_osc1Lag (τ : ℝ) :
    IsDODESymmetry τ oscX3 (horizVarDeriv osc1Lag) := by
  rw [isDODESymmetry_iff]; intro z _ _ _
  rw [prolongDODE_def, fderiv_horiz_osc1Lag]; simp [chi2_def]
/-- `oscX4` is a global Lie point symmetry of `horizVarDeriv osc1Lag = 0` for any delay `τ`. -/
theorem isDODESymmetry_oscX4_horiz_osc1Lag (τ : ℝ) :
    IsDODESymmetry τ oscX4 (horizVarDeriv osc1Lag) := by
  rw [isDODESymmetry_iff]; intro z _ _ hz; rw [prolongDODE_def, fderiv_horiz_osc1Lag]
  simp only [chi2_def, etaCoeff_oscX4, zeta1_oscX4, zeta2_oscX4]
  rw [horizVarDeriv_osc1Lag] at hz; linarith
/-- `oscX1` is not a Lie point symmetry of `horizVarDeriv osc1Lag = 0` for any delay `τ`. -/
theorem not_isDODESymmetry_oscX1_horiz_osc1Lag (τ : ℝ) :
    ¬ IsDODESymmetry τ oscX1 (horizVarDeriv osc1Lag) := by
  rw [isDODESymmetry_iff]; intro hsym
  let z : DODEJet := ((τ, 0, 1, 0), (0, 0, 0, 0), (-τ, 0, 0, 0))
  have h := hsym z (by simp [z]) (by simp [z]) (by simp [horizVarDeriv_osc1Lag, z])
  rw [prolongDODE_def, fderiv_horiz_osc1Lag] at h; simp [chi2_def, z] at h
/-- `oscX2` is not a Lie point symmetry of `horizVarDeriv osc1Lag = 0` for any delay `τ`. -/
theorem not_isDODESymmetry_oscX2_horiz_osc1Lag (τ : ℝ) :
    ¬ IsDODESymmetry τ oscX2 (horizVarDeriv osc1Lag) := by
  rw [isDODESymmetry_iff]; intro hsym
  let z : DODEJet :=
    ((Real.pi / 2 + τ, 0, 1, 0), (Real.pi / 2, 0, 0, 0), (Real.pi / 2 - τ, 0, 0, 0))
  have h := hsym z (by simp [z]) (by simp [z]) (by simp [horizVarDeriv_osc1Lag, z])
  rw [prolongDODE_def, fderiv_horiz_osc1Lag] at h; simp [chi2_def, z] at h

/-- Under `X_4 = u ∂_u`, the delay Lagrangian scales homogeneously: `X_4 L + L D_t(ξ_4) = 2 L`. -/
theorem lagInvarianceExpr_oscX4_osc1Lag (p : LagJet) :
    lagInvarianceExpr oscX4 osc1Lag p = 2 * osc1Lag p := by
  rw [lagInvarianceExpr_def, prolongLag_eq_coord oscX4 (differentiable_osc1Lag p)]
  simp only [xiCoeff_oscX4, etaCoeff_oscX4, zeta1_oscX4, totalDerivPt1_const, lagPartialU_osc1Lag,
    lagPartialUm_osc1Lag, lagPartialV_osc1Lag, lagPartialVm_osc1Lag, osc1Lag_def]; ring

private lemma bump_zero_outer (f : ContDiffBump (0 : ℝ)) (hr : f.rOut = 2) {s : ℝ}
    (hs : s ≤ -3 ∨ 3 ≤ s) : f s = 0 ∧ deriv f s = 0 ∧ deriv (deriv f) s = 0 := by
  have hlt : 2 < |s| := by
    rcases hs with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hev : (f : ℝ → ℝ) =ᶠ[𝓝 s] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hlt] with y hy
    exact f.zero_of_le_dist (by rw [hr, Real.dist_eq, sub_zero]; exact hy.le)
  have hd := hev.deriv.trans (Eventually.of_forall fun x ↦ deriv_const x (0 : ℝ))
  exact ⟨hev.eq_of_nhds, hd.eq_of_nhds,
    (hd.deriv.trans (Eventually.of_forall fun x ↦ deriv_const x (0 : ℝ))).eq_of_nhds⟩

/-- Along `C²` trajectories, `2 * osc1Lag` cannot be represented as `D̄(V) - (S₊ - 1) W`. -/
theorem not_exists_divergence_two_mul_osc1Lag_curve (τ : ℝ) :
    ¬ ∃ (V : DiffIntJet → ℝ) (W : DiffceIntJet → ℝ),
      Differentiable ℝ V ∧ Continuous W ∧ ∀ (u : ℝ → ℝ), ContDiff ℝ 2 u → ∀ t : ℝ,
        2 * osc1Lag (curveLagJet u τ t) =
          totalDerivBar V (curveDODEJet u τ t) - shiftDiff2 W (curveDODEJet u τ t) := by
  rintro ⟨V, W, hV, hW, hdiv⟩
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let uP : ℝ → ℝ := fun t ↦ 1 + f t; let uM : ℝ → ℝ := fun t ↦ 1 - f t
  let A : ℝ := -2 * |τ| - 5; let B : ℝ := 2 * |τ| + 5
  have huP : ContDiff ℝ 2 uP := contDiff_const.add f.contDiff
  have huM : ContDiff ℝ 2 uM := contDiff_const.sub f.contDiff
  have hdP : ∀ x : ℝ, deriv uP x = deriv (f : ℝ → ℝ) x := fun _ ↦ deriv_const_add (1 : ℝ)
  have hdM : ∀ x : ℝ, deriv uM x = -deriv (f : ℝ → ℝ) x := fun x ↦ by
    simpa only [zero_sub] using ((hasDerivAt_const x (1 : ℝ)).fun_sub
      ((f.contDiffAt (n := 1)).differentiableAt one_ne_zero).hasDerivAt).deriv
  have hjet2 : ∀ {s : ℝ}, s ≤ -3 ∨ 3 ≤ s → curveJet2 uP s = curveJet2 uM s := fun {s} hs ↦ by
    obtain ⟨hf0, hdf0, hddf0⟩ := bump_zero_outer f rfl hs
    have hddP : deriv (deriv uP) s = 0 := by rw [funext hdP, hddf0]
    have hddM : deriv (deriv uM) s = 0 := by
      rw [funext hdM, show (fun x ↦ -deriv (f : ℝ → ℝ) x) = -(deriv (f : ℝ → ℝ)) from rfl,
        deriv.neg, hddf0, neg_zero]
    rw [curveJet2_def, curveJet2_def, hdP, hdM, hddP, hddM]; simp [uP, uM, hf0, hdf0]
  have hjet1 : ∀ {s : ℝ}, s ≤ -3 ∨ 3 ≤ s → curveJet1 uP s = curveJet1 uM s := fun hs ↦ by
    simpa only [ptJet2To1_curveJet2] using congrArg ptJet2To1 (hjet2 hs)
  have hint : ∀ (u : ℝ → ℝ), ContDiff ℝ 2 u →
      Continuous (fun t ↦ 2 * osc1Lag (curveLagJet u τ t)) ∧
      ∫ t in A..B, 2 * osc1Lag (curveLagJet u τ t) =
        (V (curveDiffIntJet u τ B) - V (curveDiffIntJet u τ A)) -
          ((∫ t in B..(B + τ), W (curveDiffceIntJet u τ t)) -
            (∫ t in A..(A + τ), W (curveDiffceIntJet u τ t))) := fun u hu ↦ by
    have h0 := hu.differentiable (by norm_num)
    have h1 := (contDiff_one_deriv hu).differentiable one_ne_zero
    have hcj2 := continuous_curveJet2 hu
    have hcL : Continuous (fun t ↦ 2 * osc1Lag (curveLagJet u τ t)) := by
      have hdu := hu.continuous_deriv one_le_two; have hu_c := hu.continuous
      simp only [osc1Lag_def, curveLagJet_def, curveJet1_def]; fun_prop
    let g : ℝ → ℝ := fun t ↦ W (curveDiffceIntJet u τ t)
    have hg : Continuous g := hW.comp (by
      rw [funext (curveDiffceIntJet_def u τ)]
      exact hcj2.prodMk (hcj2.comp (continuous_id'.sub continuous_const)))
    have hg_sh : Continuous (fun x ↦ g (x + τ)) := hg.comp (by fun_prop)
    have hcs : Continuous (fun t ↦ shiftDiff2 W (curveDODEJet u τ t)) := by
      rw [funext (shiftDiff2_curve W u τ)]; exact hg_sh.sub hg
    have hcb : Continuous (fun t ↦ totalDerivBar V (curveDODEJet u τ t)) := by
      have heq : (fun t ↦ totalDerivBar V (curveDODEJet u τ t)) =
          fun t ↦ 2 * osc1Lag (curveLagJet u τ t) + shiftDiff2 W (curveDODEJet u τ t) :=
        funext fun t ↦ by linarith [hdiv u hu t]
      rw [heq]
      exact hcL.add hcs
    have hbar := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_curveDiffIntJet_comp (h0 (t + τ)) (h1 (t + τ)) (h0 t) (h1 t)
        (h0 (t - τ)) (h1 (t - τ)) (hV _)) (hcb.intervalIntegrable A B)
    have hsh : ∫ t in A..B, shiftDiff2 W (curveDODEJet u τ t) =
        (∫ t in B..(B + τ), g t) - (∫ t in A..(A + τ), g t) := by
      rw [funext (shiftDiff2_curve W u τ)]; change ∫ x in A..B, (g (x + τ) - g x) = _
      rw [intervalIntegral.integral_sub (hg_sh.intervalIntegrable A B)
        (hg.intervalIntegrable A B), intervalIntegral.integral_comp_add_right]
      linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hg.intervalIntegrable A (A + τ)) (hg.intervalIntegrable (A + τ) (B + τ)),
        intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hg.intervalIntegrable A B) (hg.intervalIntegrable B (B + τ))]
    refine ⟨hcL, ?_⟩; rw [funext (hdiv u hu), intervalIntegral.integral_sub
      (hcb.intervalIntegrable A B) (hcs.intervalIntegrable A B), hbar, hsh]
  have hW_eq : ∀ {a : ℝ}, (∀ s ∈ Set.uIcc a (a + τ), s ≤ -3 ∨ 3 ≤ s) →
      (∀ s ∈ Set.uIcc a (a + τ), s - τ ≤ -3 ∨ 3 ≤ s - τ) →
      ∫ s in a..(a + τ), W (curveDiffceIntJet uP τ s) =
        ∫ s in a..(a + τ), W (curveDiffceIntJet uM τ s) := fun hs hsm ↦
    intervalIntegral.integral_congr fun s hsu ↦ by
      rw [curveDiffceIntJet_def, curveDiffceIntJet_def, hjet2 (hs s hsu), hjet2 (hsm s hsu)]
  have hDiff_eq : ∀ {t : ℝ}, t ≤ -3 - |τ| ∨ 3 + |τ| ≤ t →
      curveDiffIntJet uP τ t = curveDiffIntJet uM τ t := fun {t} ht ↦ by
    have h1 := neg_abs_le τ; have h2 := le_abs_self τ
    have hlt : ∀ d, -|τ| ≤ d → d ≤ |τ| → t + d ≤ -3 ∨ 3 ≤ t + d := fun d hd1 hd2 ↦ by
      rcases ht with h | h <;> [left; right] <;> linarith
    have hp := hjet1 (hlt τ h1 h2)
    have h0 := hjet1 (hlt 0 (by linarith [abs_nonneg τ]) (abs_nonneg τ))
    have hm := hjet1 (hlt (-τ) (by linarith) (by linarith))
    simp only [add_zero] at h0
    rw [curveDiffIntJet_def, curveDiffIntJet_def, hp, h0, show t - τ = t + -τ by ring, hm]
  have hWA := hW_eq (a := A)
    (fun s hs ↦ Or.inl (by
      have hτa := le_abs_self τ; have hnn := abs_nonneg τ
      rcases Set.mem_uIcc.mp hs with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp only [A] at * <;> linarith))
    (fun s hs ↦ Or.inl (by
      have h1 := neg_abs_le τ; have h2 := le_abs_self τ; have hnn := abs_nonneg τ
      rcases Set.mem_uIcc.mp hs with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp only [A] at * <;> linarith))
  have hWB := hW_eq (a := B)
    (fun s hs ↦ Or.inr (by
      have h1 := neg_abs_le τ; have hnn := abs_nonneg τ
      rcases Set.mem_uIcc.mp hs with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp only [B] at * <;> linarith))
    (fun s hs ↦ Or.inr (by
      have h1 := neg_abs_le τ; have h2 := le_abs_self τ; have hnn := abs_nonneg τ
      rcases Set.mem_uIcc.mp hs with ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp only [B] at * <;> linarith))
  obtain ⟨hcP, hintP⟩ := hint uP huP; obtain ⟨hcM, hintM⟩ := hint uM huM
  have heq : ∫ t in A..B, 2 * osc1Lag (curveLagJet uP τ t) =
      ∫ t in A..B, 2 * osc1Lag (curveLagJet uM τ t) := by
    rw [hintP, hintM, hDiff_eq (Or.inr (by have := abs_nonneg τ; dsimp only [B]; linarith)),
      hDiff_eq (Or.inl (by have := abs_nonneg τ; dsimp only [A]; linarith)), hWA, hWB]
  have hpt : ∀ t : ℝ, 2 * osc1Lag (curveLagJet uP τ t) - 2 * osc1Lag (curveLagJet uM τ t) =
      -4 * (f t + f (t - τ)) := fun t ↦ by
    simp only [osc1Lag_def, curveLagJet_def, curveJet1_def, hdP, hdM, uP, uM]; ring
  have hzero : ∫ t in A..B, (f t + f (t - τ)) = 0 := by
    have hs := intervalIntegral.integral_sub (μ := volume) (hcP.intervalIntegrable A B)
      (hcM.intervalIntegrable A B)
    rw [heq, sub_self, funext hpt, intervalIntegral.integral_const_mul] at hs; linarith
  have hpos : 0 < ∫ t in A..B, (f t + f (t - τ)) :=
    intervalIntegral.integral_pos (by have := abs_nonneg τ; dsimp only [A, B]; linarith)
      (f.continuous.add (f.continuous.comp (continuous_id'.sub continuous_const))).continuousOn
      (fun t _ ↦ add_nonneg (f.nonneg' t) (f.nonneg' (t - τ)))
      ⟨0, ⟨by have := abs_nonneg τ; dsimp only [A]; linarith,
          by have := abs_nonneg τ; dsimp only [B]; linarith⟩, by
        linarith [f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le),
          f.nonneg' (0 - τ)]⟩
  linarith

/-- On the constant-delay locus of `DODEJet`, `2 * osc1Lag` cannot be written as a divergence. -/
theorem not_exists_divergence_two_mul_osc1Lag_jet (τ : ℝ) :
    ¬ ∃ (V : DiffIntJet → ℝ) (W : DiffceIntJet → ℝ), Differentiable ℝ V ∧ Continuous W ∧
      ∀ z : DODEJet, z.1.1 - z.2.1.1 = τ → z.2.1.1 - z.2.2.1 = τ →
        2 * osc1Lag (dodeToLag z) = totalDerivBar V z - shiftDiff2 W z := by
  rintro ⟨V, W, hV, hW, hjet⟩
  exact not_exists_divergence_two_mul_osc1Lag_curve τ ⟨V, W, hV, hW, fun u _ t ↦ by
    simpa using hjet (curveDODEJet u τ t)
      (by simp [curveDODEJet_def, curveJet2_def]) (by simp [curveDODEJet_def, curveJet2_def])⟩

/-! ### 6. Appendix A.1: Linear oscillator 2, modified symmetries, and `I_3` sign resolution -/

/-- Delay Lagrangian `L = (u̇ + u̇⁻)² / 2 - (u + u⁻)² / 2` of the second oscillator. -/
noncomputable def osc2Lag (p : LagJet) : ℝ :=
  (p.1.2.2 + p.2.2.2) ^ 2 / 2 - (p.1.2.1 + p.2.2.1) ^ 2 / 2
lemma osc2Lag_def (p : LagJet) :
    osc2Lag p = (p.1.2.2 + p.2.2.2) ^ 2 / 2 - (p.1.2.1 + p.2.2.1) ^ 2 / 2 := by rfl
@[simp] lemma osc2Lag_mk (t u v tm um vm : ℝ) :
    osc2Lag ((t, u, v), (tm, um, vm)) = (v + vm) ^ 2 / 2 - (u + um) ^ 2 / 2 := by rfl
/-- Smoothness (`ContDiff ℝ n`) of `osc2Lag` on `LagJet` for any `n : WithTop ℕ∞`. -/
theorem contDiff_osc2Lag {n : WithTop ℕ∞} : ContDiff ℝ n osc2Lag := by
  rw [funext osc2Lag_def]; fun_prop

@[simp] lemma lagPartialT_osc2Lag (p : LagJet) : lagPartialT osc2Lag p = 0 := by
  rw [lagPartialT_def]; simp [osc2Lag_def]
@[simp] lemma lagPartialTm_osc2Lag (p : LagJet) : lagPartialTm osc2Lag p = 0 := by
  rw [lagPartialTm_def]; simp [osc2Lag_def]
@[simp] lemma lagPartialU_osc2Lag (p : LagJet) :
    lagPartialU osc2Lag p = -(p.1.2.1 + p.2.2.1) := by
  simp only [lagPartialU_def, osc2Lag_def]; rw [((hasDerivAt_const p.1.2.1 _).fun_sub
    ((((hasDerivAt_id' p.1.2.1).add_const p.2.2.1).fun_pow 2).div_const 2)).deriv]; norm_num
@[simp] lemma lagPartialUm_osc2Lag (p : LagJet) :
    lagPartialUm osc2Lag p = -(p.1.2.1 + p.2.2.1) := by
  simp only [lagPartialUm_def, osc2Lag_def]; rw [((hasDerivAt_const p.2.2.1 _).fun_sub
    ((((hasDerivAt_id' p.2.2.1).const_add p.1.2.1).fun_pow 2).div_const 2)).deriv]; norm_num
@[simp] lemma lagPartialV_osc2Lag (p : LagJet) : lagPartialV osc2Lag p = p.1.2.2 + p.2.2.2 := by
  simp only [lagPartialV_def, osc2Lag_def]; rw [((((hasDerivAt_id' p.1.2.2).add_const
    p.2.2.2).fun_pow 2).div_const 2 |>.sub_const _).deriv]; norm_num
@[simp] lemma lagPartialVm_osc2Lag (p : LagJet) : lagPartialVm osc2Lag p = p.1.2.2 + p.2.2.2 := by
  simp only [lagPartialVm_def, osc2Lag_def]; rw [((((hasDerivAt_id' p.2.2.2).const_add
    p.1.2.2).fun_pow 2).div_const 2 |>.sub_const _).deriv]; norm_num

/-- `osc2Lag` is a genuine nondegenerate first-order single-delay Lagrangian. -/
theorem isNonDegenerateDelayLagrangian_osc2Lag : IsNonDegenerateDelayLagrangian osc2Lag := by
  rw [isNonDegenerateDelayLagrangian_def]
  exact ⟨⟨((0, 0, 1), (0, 0, 0)), by simp⟩, ⟨((0, 0, 1), (0, 0, 0)), by simp⟩⟩

/-- Explicit Elsgolts equation `δL/δu_{(E)} = -ü⁺ - 2ü - ü⁻ - u⁺ - 2u - u⁻` for `osc2Lag`. -/
theorem elsgoltsDeriv_osc2Lag (z : DODEJet) :
    elsgoltsDeriv osc2Lag z =
      -z.1.2.2.2 - 2 * z.2.1.2.2.2 - z.2.2.2.2.2 - z.1.2.1 - 2 * z.2.1.2.1 - z.2.2.2.1 := by
  rw [elsgoltsDeriv_def]; simp only [lagPartialU_osc2Lag, lagPartialUm_osc2Lag,
    lagPartialV_osc2Lag, lagPartialVm_osc2Lag, dodeToLag_def, dodeToLagPlus_def, ptJet2To1_def]
  rw [totalDerivBar_hd (by fun_prop)
    (((hd_lin z.2.1.2.2.1 z.2.1.2.2.2).fun_add (hd_lin z.2.2.2.2.1 z.2.2.2.2.2)).fun_add
      ((hd_lin z.1.2.2.1 z.1.2.2.2).fun_add (hd_lin z.2.1.2.2.1 z.2.1.2.2.2)))]; ring

/-- Explicit horizontally variational equation for `osc2Lag`. -/
theorem horizVarDeriv_osc2Lag (z : DODEJet) :
    horizVarDeriv osc2Lag z =
      z.2.1.2.2.1 * z.1.2.2.2 + z.1.2.2.1 * z.2.1.2.2.2 + 3 * z.2.1.2.2.1 * z.2.1.2.2.2 -
        z.2.2.2.2.1 * z.2.2.2.2.2 + (z.2.1.2.1 + z.2.2.2.1) * (z.2.1.2.2.1 + z.2.2.2.2.1) := by
  have heq : horizVarDeriv osc2Lag z = totalDerivBar (fun r : DiffIntJet ↦
      r.1.2.2 * r.2.1.2.2 + (3 / 2 : ℝ) * r.2.1.2.2 ^ 2 -
        (1 / 2 : ℝ) * r.2.2.2.2 ^ 2 + (r.2.1.2.1 + r.2.2.2.1) ^ 2 / 2) z := by
    rw [horizVarDeriv_def]; simp only [lagPartialT_osc2Lag, lagPartialTm_osc2Lag, zero_add]
    congr 1; funext r; simp only [lagPartialV_osc2Lag, lagPartialVm_osc2Lag, osc2Lag_def]; ring
  rw [heq]; refine totalDerivBar_hd (by fun_prop) ?_
  convert (((hd_lin z.1.2.2.1 z.1.2.2.2).fun_mul (hd_lin z.2.1.2.2.1 z.2.1.2.2.2)).fun_add
      (((hd_lin z.2.1.2.2.1 z.2.1.2.2.2).fun_pow 2).const_mul (3 / 2 : ℝ)) |>.fun_sub
      (((hd_lin z.2.2.2.2.1 z.2.2.2.2.2).fun_pow 2).const_mul (1 / 2 : ℝ))).fun_add
      ((((hd_lin z.2.1.2.1 z.2.1.2.2.1).fun_add
        (hd_lin z.2.2.2.1 z.2.2.2.2.1)).fun_pow 2).div_const 2) using 1
  simp only [zero_mul, add_zero]; ring

/-- Modified divergence potential `V = -sin t (u⁺ + 2u + u⁻)` for `X_1` on `osc2Lag`. -/
noncomputable def osc2V1 (r : DiffIntJet) : ℝ :=
  -Real.sin r.2.1.1 * (r.1.2.1 + 2 * r.2.1.2.1 + r.2.2.2.1)
/-- First differential invariant `I_1` of `osc2Lag`. -/
noncomputable def osc2I1 (r : DiffIntJet) : ℝ :=
  Real.cos r.2.1.1 * (r.1.2.2 + 2 * r.2.1.2.2 + r.2.2.2.2) +
    Real.sin r.2.1.1 * (r.1.2.1 + 2 * r.2.1.2.1 + r.2.2.2.1)
/-- Modified divergence potential `V = cos t (u⁺ + 2u + u⁻)` for `X_2` on `osc2Lag`. -/
noncomputable def osc2V2 (r : DiffIntJet) : ℝ :=
  Real.cos r.2.1.1 * (r.1.2.1 + 2 * r.2.1.2.1 + r.2.2.2.1)
/-- Second differential invariant `I_2` of `osc2Lag`. -/
noncomputable def osc2I2 (r : DiffIntJet) : ℝ :=
  Real.sin r.2.1.1 * (r.1.2.2 + 2 * r.2.1.2.2 + r.2.2.2.2) -
    Real.cos r.2.1.1 * (r.1.2.1 + 2 * r.2.1.2.1 + r.2.2.2.1)

lemma osc2V1_def (r : DiffIntJet) :
    osc2V1 r = -Real.sin r.2.1.1 * (r.1.2.1 + 2 * r.2.1.2.1 + r.2.2.2.1) := by rfl
lemma osc2I1_def (r : DiffIntJet) : osc2I1 r = Real.cos r.2.1.1 * (r.1.2.2 + 2 * r.2.1.2.2 +
    r.2.2.2.2) + Real.sin r.2.1.1 * (r.1.2.1 + 2 * r.2.1.2.1 + r.2.2.2.1) := by rfl
lemma osc2V2_def (r : DiffIntJet) :
    osc2V2 r = Real.cos r.2.1.1 * (r.1.2.1 + 2 * r.2.1.2.1 + r.2.2.2.1) := by rfl
lemma osc2I2_def (r : DiffIntJet) : osc2I2 r = Real.sin r.2.1.1 * (r.1.2.2 + 2 * r.2.1.2.2 +
    r.2.2.2.2) - Real.cos r.2.1.1 * (r.1.2.1 + 2 * r.2.1.2.1 + r.2.2.2.1) := by rfl

/-- Modified divergence invariance of `oscX1` on `osc2Lag` with potential `osc2V1`. -/
theorem modifiedLagInvarianceExpr_oscX1_osc2Lag (z : DODEJet) :
    modifiedLagInvarianceExpr oscX1 osc2Lag z = totalDerivBar osc2V1 z := by
  rw [modifiedLagInvarianceExpr_def]; simp only [xiCoeff_oscX1, etaCoeff_oscX1, zeta1_oscX1,
    totalDerivPt1_const, lagPartialU_osc2Lag, lagPartialUm_osc2Lag, lagPartialV_osc2Lag,
    lagPartialVm_osc2Lag, dodeToLag_def, dodeToLagPlus_def, ptJet2To1_def]
  symm; rw [funext osc2V1_def]; refine totalDerivBar_hd (by fun_prop) ?_
  convert (hd_sin z.2.1.1).fun_neg.fun_mul (((hd_lin z.1.2.1 z.1.2.2.1).fun_add
    ((hd_lin z.2.1.2.1 z.2.1.2.2.1).const_mul 2)).fun_add (hd_lin z.2.2.2.1 z.2.2.2.2.1))
    using 1; ring_nf

/-- Modified divergence invariance of `oscX2` on `osc2Lag` with potential `osc2V2`. -/
theorem modifiedLagInvarianceExpr_oscX2_osc2Lag (z : DODEJet) :
    modifiedLagInvarianceExpr oscX2 osc2Lag z = totalDerivBar osc2V2 z := by
  rw [modifiedLagInvarianceExpr_def]; simp only [xiCoeff_oscX2, etaCoeff_oscX2, zeta1_oscX2,
    totalDerivPt1_const, lagPartialU_osc2Lag, lagPartialUm_osc2Lag, lagPartialV_osc2Lag,
    lagPartialVm_osc2Lag, dodeToLag_def, dodeToLagPlus_def, ptJet2To1_def]
  symm; rw [funext osc2V2_def]; refine totalDerivBar_hd (by fun_prop) ?_
  convert (hd_cos z.2.1.1).fun_mul (((hd_lin z.1.2.1 z.1.2.2.1).fun_add
    ((hd_lin z.2.1.2.1 z.2.1.2.2.1).const_mul 2)).fun_add (hd_lin z.2.2.2.1 z.2.2.2.2.1))
    using 1; ring_nf

private lemma osc2_mod_noether_bridge {X : Manifold.PointVectorField 1} {V I : DiffIntJet → ℝ}
    (hξ : ∀ p : ℝ × ℝ, xiCoeff X p.1 p.2 = 0)
    (hη : Differentiable ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2))
    (hV : Differentiable ℝ V) (hI_diff : Differentiable ℝ I)
    (hmod : ∀ z : DODEJet, modifiedLagInvarianceExpr X osc2Lag z = totalDerivBar V z)
    (hI : ∀ r : DiffIntJet, noetherDensityC X osc2Lag r - V r = I r) (τ : ℝ) :
    IsDifferentialFirstIntegralOn (elsgoltsDeriv osc2Lag) τ Set.univ I := by
  have hloc := modified_divergence_noether_diff_first_integral_eq (X := X) (L := osc2Lag) (V := V)
    (τ := τ) (S := Set.univ) (fun u _ _ t _ ↦ hmod (curveDODEJet u τ t))
    (fun _ _ _ _ _ ↦ contDiff_osc2Lag.contDiffAt) (fun _ _ _ _ _ ↦ contDiff_osc2Lag.contDiffAt)
    (fun _ _ _ _ _ ↦ by rw [funext hξ]; exact differentiableAt_const 0)
    (fun _ _ _ _ _ ↦ hη _) (fun _ _ _ _ _ ↦ hV _)
  rw [funext hI] at hloc
  refine isDifferentialFirstIntegralOn_of_totalDerivBar_eq_zero isOpen_univ
    isPreconnected_univ (fun _ _ _ _ ↦ hI_diff _) ?_
  rw [satisfiesDiffFirstIntegralEqOn_def] at hloc ⊢; intro u hu hsol t ht; refine hloc hu ?_ t ht
  rw [isDODESolutionOn_iff] at hsol ⊢
  intro s hs; rw [locallyExtremalExpr_def, hξ (_, _), hsol s hs]; ring

/-- `I_1` is a differential first integral of `elsgoltsDeriv osc2Lag = 0` on `ℝ`. -/
theorem isDifferentialFirstIntegralOn_osc2I1 (τ : ℝ) :
    IsDifferentialFirstIntegralOn (elsgoltsDeriv osc2Lag) τ Set.univ osc2I1 :=
  osc2_mod_noether_bridge (X := oscX1) (fun _ ↦ xiCoeff_oscX1 _ _)
    (by simp only [etaCoeff_oscX1]; fun_prop) (by rw [funext osc2V1_def]; fun_prop)
    (by rw [funext osc2I1_def]; fun_prop) modifiedLagInvarianceExpr_oscX1_osc2Lag
    (fun r ↦ by
      rw [noetherDensityC_def, osc2V1_def, osc2I1_def]
      simp only [xiCoeff_oscX1, etaCoeff_oscX1, lagPartialV_osc2Lag, lagPartialVm_osc2Lag]
      ring) τ

/-- `I_2` is a differential first integral of `elsgoltsDeriv osc2Lag = 0` on `ℝ`. -/
theorem isDifferentialFirstIntegralOn_osc2I2 (τ : ℝ) :
    IsDifferentialFirstIntegralOn (elsgoltsDeriv osc2Lag) τ Set.univ osc2I2 :=
  osc2_mod_noether_bridge (X := oscX2) (fun _ ↦ xiCoeff_oscX2 _ _)
    (by simp only [etaCoeff_oscX2]; fun_prop) (by rw [funext osc2V2_def]; fun_prop)
    (by rw [funext osc2I2_def]; fun_prop) modifiedLagInvarianceExpr_oscX2_osc2Lag
    (fun r ↦ by
      rw [noetherDensityC_def, osc2V2_def, osc2I2_def]
      simp only [xiCoeff_oscX2, etaCoeff_oscX2, lagPartialV_osc2Lag, lagPartialVm_osc2Lag]
      ring) τ

/-- Algebraic velocity elimination for `osc2Lag`: `osc2I1 r = A` and `osc2I2 r = B` imply
`u⁺ + 2 u + u⁻ = A sin t - B cos t`. -/
theorem osc2_position_sum_of_first_integrals {r : DiffIntJet} {A B : ℝ}
    (h1 : osc2I1 r = A) (h2 : osc2I2 r = B) :
    r.1.2.1 + 2 * r.2.1.2.1 + r.2.2.2.1 = A * Real.sin r.2.1.1 - B * Real.cos r.2.1.1 := by
  rw [← h1, ← h2, osc2I1_def, osc2I2_def]
  linear_combination -(r.1.2.1 + 2 * r.2.1.2.1 + r.2.2.2.1) * Real.sin_sq_add_cos_sq r.2.1.1

/-- Shifted recurrence `u(t) + 2 u(t - τ) + u(t - 2τ) = A sin(t - τ) - B cos(t - τ)` along global
`C²` solutions of `elsgoltsDeriv osc2Lag = 0` with constants `A`, `B` at `t₀`. -/
theorem osc2_shifted_recurrence_of_constants {τ t₀ A B : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hsol : IsDODESolutionOn (elsgoltsDeriv osc2Lag) τ Set.univ u)
    (hA : osc2I1 (curveDiffIntJet u τ t₀) = A) (hB : osc2I2 (curveDiffIntJet u τ t₀) = B)
    (t : ℝ) :
    u t + 2 * u (t - τ) + u (t - 2 * τ) = A * Real.sin (t - τ) - B * Real.cos (t - τ) := by
  have h1 : osc2I1 (curveDiffIntJet u τ (t - τ)) = A := by
    rw [(isDifferentialFirstIntegralOn_def _ _ _ _).mp (isDifferentialFirstIntegralOn_osc2I1 τ)
      hu hsol (mem_univ (t - τ)) (mem_univ t₀), hA]
  have h2 : osc2I2 (curveDiffIntJet u τ (t - τ)) = B := by
    rw [(isDifferentialFirstIntegralOn_def _ _ _ _).mp (isDifferentialFirstIntegralOn_osc2I2 τ)
      hu hsol (mem_univ (t - τ)) (mem_univ t₀), hB]
  simpa [curveDiffIntJet_def, curveJet1_def, show t - τ + τ = t by ring,
    show t - τ - τ = t - 2 * τ by ring] using osc2_position_sum_of_first_integrals h1 h2

/-- Initial constant `A = I_1(-τ)` for `osc2Lag` determined by history `φ` on `[-2τ, 0]`. -/
noncomputable def osc2InitA (φ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  Real.cos τ * (deriv φ 0 + 2 * deriv φ (-τ) + deriv φ (-2 * τ)) -
    Real.sin τ * (φ 0 + 2 * φ (-τ) + φ (-2 * τ))
/-- Initial constant `B = I_2(-τ)` for `osc2Lag` determined by history `φ` on `[-2τ, 0]`. -/
noncomputable def osc2InitB (φ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  -Real.sin τ * (deriv φ 0 + 2 * deriv φ (-τ) + deriv φ (-2 * τ)) -
    Real.cos τ * (φ 0 + 2 * φ (-τ) + φ (-2 * τ))

lemma osc2InitA_def (φ : ℝ → ℝ) (τ : ℝ) : osc2InitA φ τ =
    Real.cos τ * (deriv φ 0 + 2 * deriv φ (-τ) + deriv φ (-2 * τ)) -
      Real.sin τ * (φ 0 + 2 * φ (-τ) + φ (-2 * τ)) := by rfl
lemma osc2InitB_def (φ : ℝ → ℝ) (τ : ℝ) : osc2InitB φ τ =
    -Real.sin τ * (deriv φ 0 + 2 * deriv φ (-τ) + deriv φ (-2 * τ)) -
      Real.cos τ * (φ 0 + 2 * φ (-τ) + φ (-2 * τ)) := by rfl

/-- Shifted global recurrence for `osc2Lag` determined by initial data `φ` on `[-2τ, 0]`. -/
theorem osc2_ivp_shifted_recurrence {φ u : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hu : ContDiff ℝ 2 u)
    (hsol : IsDODESolutionOn (elsgoltsDeriv osc2Lag) τ Set.univ u)
    (hinit : ∀ s ∈ Set.Icc (-2 * τ) 0, u s = φ s ∧ deriv u s = deriv φ s) (t : ℝ) :
    u t + 2 * u (t - τ) + u (t - 2 * τ) =
      osc2InitA φ τ * Real.sin (t - τ) - osc2InitB φ τ * Real.cos (t - τ) := by
  have h0 := hinit 0 ⟨by linarith, le_rfl⟩; have h1 := hinit (-τ) ⟨by linarith, by linarith⟩
  have hm := hinit (-2 * τ) ⟨le_rfl, by linarith⟩
  refine osc2_shifted_recurrence_of_constants (t₀ := -τ) hu hsol ?_ ?_ t
  · rw [osc2I1_def, osc2InitA_def, curveDiffIntJet_def]
    simp only [curveJet1_def, show -τ + τ = 0 by ring, show -τ - τ = -2 * τ by ring,
      Real.cos_neg, Real.sin_neg]; rw [h0.1, h0.2, h1.1, h1.2, hm.1, hm.2]; ring
  · rw [osc2I2_def, osc2InitB_def, curveDiffIntJet_def]
    simp only [curveJet1_def, show -τ + τ = 0 by ring, show -τ - τ = -2 * τ by ring,
      Real.cos_neg, Real.sin_neg]; rw [h0.1, h0.2, h1.1, h1.2, hm.1, hm.2]

/-- Repaired `-` branch `I_3⁻ = -u̇⁺ u̇ - 3/2 u̇² + 1/2 (u̇⁻)² - (u + u⁻)² / 2` for `osc2Lag`. -/
noncomputable def osc2I3Minus (r : DiffIntJet) : ℝ :=
  -r.1.2.2 * r.2.1.2.2 - (3 / 2 : ℝ) * r.2.1.2.2 ^ 2 +
    (1 / 2 : ℝ) * r.2.2.2.2 ^ 2 - (r.2.1.2.1 + r.2.2.2.1) ^ 2 / 2
/-- Refuted `+` branch `I_3⁺` corresponding to the `+` sign in the printed `+-` formula. -/
noncomputable def osc2I3Plus (r : DiffIntJet) : ℝ :=
  -r.1.2.2 * r.2.1.2.2 - (3 / 2 : ℝ) * r.2.1.2.2 ^ 2 +
    (1 / 2 : ℝ) * r.2.2.2.2 ^ 2 + (r.2.1.2.1 + r.2.2.2.1) ^ 2 / 2

lemma osc2I3Minus_def (r : DiffIntJet) :
    osc2I3Minus r = -r.1.2.2 * r.2.1.2.2 - (3 / 2 : ℝ) * r.2.1.2.2 ^ 2 +
      (1 / 2 : ℝ) * r.2.2.2.2 ^ 2 - (r.2.1.2.1 + r.2.2.2.1) ^ 2 / 2 := by rfl
lemma osc2I3Plus_def (r : DiffIntJet) :
    osc2I3Plus r = -r.1.2.2 * r.2.1.2.2 - (3 / 2 : ℝ) * r.2.1.2.2 ^ 2 +
      (1 / 2 : ℝ) * r.2.2.2.2 ^ 2 + (r.2.1.2.1 + r.2.2.2.1) ^ 2 / 2 := by rfl

/-- Exact modified invariance of `osc2Lag` under the time-translation generator `oscX3`. -/
theorem modifiedLagInvarianceExpr_oscX3_osc2Lag (z : DODEJet) :
    modifiedLagInvarianceExpr oscX3 osc2Lag z = 0 := by rw [modifiedLagInvarianceExpr_def]; simp

/-- Identification of the Noether density `C_{X_3}` for `osc2Lag` with the minus branch
`osc2I3Minus`. -/
theorem noetherDensityC_oscX3_osc2Lag_eq_osc2I3Minus (r : DiffIntJet) :
    noetherDensityC oscX3 osc2Lag r = osc2I3Minus r := by
  rw [noetherDensityC_def, osc2I3Minus_def]
  simp only [xiCoeff_oscX3, etaCoeff_oscX3, osc2Lag_def, lagPartialV_osc2Lag,
    lagPartialVm_osc2Lag]; ring

/-- `osc2I3Minus` is a differential first integral of `horizVarDeriv osc2Lag = 0` on `ℝ`. -/
theorem isDifferentialFirstIntegralOn_osc2I3Minus (τ : ℝ) :
    IsDifferentialFirstIntegralOn (horizVarDeriv osc2Lag) τ Set.univ osc2I3Minus := by
  have h := modified_noether_diff_first_integral isOpen_univ isPreconnected_univ (X := oscX3)
    (L := osc2Lag) (τ := τ)
    (fun u _ _ t _ ↦ modifiedLagInvarianceExpr_oscX3_osc2Lag (curveDODEJet u τ t))
    (fun _ _ _ _ _ ↦ contDiff_osc2Lag.contDiffAt) (fun _ _ _ _ _ ↦ contDiff_osc2Lag.contDiffAt)
    (fun _ _ _ _ _ ↦ by simp only [xiCoeff_oscX3]; exact differentiableAt_const 1)
    (fun _ _ _ _ _ ↦ by simp only [etaCoeff_oscX3]; exact differentiableAt_const 0)
  have hloc : locallyExtremalExpr oscX3 osc2Lag = horizVarDeriv osc2Lag := by
    funext z; simp [locallyExtremalExpr_def]
  rwa [funext noetherDensityC_oscX3_osc2Lag_eq_osc2I3Minus, hloc] at h

/-- `Real.cos` is a global solution of `horizVarDeriv osc2Lag = 0` at delay `τ = 2π`. -/
theorem isDODESolutionOn_cos_horiz_osc2Lag :
    IsDODESolutionOn (horizVarDeriv osc2Lag) (2 * Real.pi) Set.univ Real.cos := by
  rw [isDODESolutionOn_iff]; intro t _
  simp only [horizVarDeriv_osc2Lag, curveDODEJet_def, curveJet2_def, Real.deriv_cos, deriv2_cos,
    Real.cos_add_two_pi, Real.cos_sub_two_pi, Real.sin_add_two_pi, Real.sin_sub_two_pi]; ring

/-- Counterexample refuting `osc2I3Plus` at positive delay `τ = 2π > 0` via `u(t) = cos t`. -/
theorem not_isDifferentialFirstIntegralOn_osc2I3Plus :
    0 < 2 * Real.pi ∧
      ¬ IsDifferentialFirstIntegralOn (horizVarDeriv osc2Lag) (2 * Real.pi) Set.univ
        osc2I3Plus := by
  refine ⟨by positivity, ?_⟩; rw [isDifferentialFirstIntegralOn_def]; intro hI
  have heq := hI Real.contDiff_cos isDODESolutionOn_cos_horiz_osc2Lag
    (mem_univ (0 : ℝ)) (mem_univ (Real.pi / 2))
  simp only [osc2I3Plus_def, curveDiffIntJet_def, curveJet1_def, Real.deriv_cos,
    Real.cos_add_two_pi, Real.cos_sub_two_pi, Real.sin_add_two_pi, Real.sin_sub_two_pi,
    Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two] at heq
  norm_num at heq

end Papers.arxiv_2303_09102
