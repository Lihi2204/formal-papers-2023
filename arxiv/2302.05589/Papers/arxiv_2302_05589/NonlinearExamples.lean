module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir A. Dorodnitsyn, Roman V. Kozlov,
   Sergey V. Meleshko, "Lagrangian formalism and Noether-type theorems for second-order delay
   ODEs", arXiv:2302.05589 (arXiv:2302.05589v1), https://arxiv.org/abs/2302.05589v1, DOI:
   https://doi.org/10.1088/1751-8121/ace5f6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05589.NoetherTheorems

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nonlinear Delay Oscillators and Rational-Velocity Delay ODEs

Delay variational equations, Noether reductions, smooth intended-domain counterexamples, and sharp
repairs for Section 8 (Subsections 3, 4, 6) of `arXiv:2302.05589v1` under standard Lean axioms.

## Main declarations
- **Subsection 8.3**: `coupledOscLag`, `isDelayLagInvariant_paramTrans_coupledOscLag`,
  `delayDiffTerm_paramTrans_coupledOscLag`, `delayNoetherCharge_paramTrans_coupledOscLag`,
  `horizCurve_coupledOscLag`, `nonlinearOsc1_noether_conservation`, `nonlinearOsc1_cos_pi_witness`.
- **Subsection 8.4**: `transPlusCosGen`, `delayLagInvarianceExpr_transPlusCosGen_coupledOscLag`,
  `localExtremalCurve_transPlusCosGen_coupledOscLag`, `exists_nonlinearOsc2_printedExtremal_false`,
  `delayDiffTerm_sub_shift_transPlusCosGen_coupledOscLag`,
  `exists_nonlinearOsc2_printedDiffIntegral_false`, `nonlinearOsc2_unconditional_first_integral`,
  `nonlinearOsc2_conditional_first_integral`.
- **Subsection 8.6**: `rationalDelayLag`, `quadStateGen`, `contDiffAt_rationalDelayLag`,
  `delayLagInvarianceExpr_rationalDelayLag_generators`, `rationalMomMag`,
  `delayMomentumSum_rationalDelayLag`, `elsgoltsCurve_rationalDelayLag`,
  `elsgoltsCurve_rationalDelayLag_exp`, `rationalDode_case1_stateTrans`,
  `rationalDode_case1_id_witness`, `rationalDode_case2_stateScale`,
  `rationalDode_case2_flux_denom_ne`, `exists_rationalDode_case2_printed_false`,
  `rationalDode_case3_quadState`, `exists_rationalDode_case3_printedDiff_false`,
  `rationalDode_case4_paramTrans`, `exists_rationalDode_case4_printed_false`.

## Source correspondence
`main.tex` (`arXiv:2302.05589v1`, Section 8): `\label{horizont1}`
(lines 1456–1476); Subsection 8.4 (lines 1483–1524, eqs. 1497–1521); `\label{Lag3}`,
`\label{diffInt}` (lines 1616–1720).

## Formalization notes
- **Subsection 8.4 (lines 1503 & 1508)**: `exists_nonlinearOsc2_printedExtremal_false` refutes
  line 1503; `exists_nonlinearOsc2_printedDiffIntegral_false` refutes `+ u⁺ cos t` in line 1508.
- **Subsection 8.6 (`\label{dif4}`–`\label{diffInt}`)**: Case 2 flux `-(u² - (u⁻)²) / (u̇ u̇⁻)` and
  charge `-u · rationalMomMag` (`rationalDode_case2_flux_denom_ne`,
  `exists_rationalDode_case2_printed_false`); Case 3 flux `-2 u u⁻ (u - u⁻) / (u̇ u̇⁻)`
  (`exists_rationalDode_case3_printedDiff_false`); Case 4 charge numerator `(u⁺ - u)²`
  (`exists_rationalDode_case4_printed_false`).
-/
public section
open Filter Manifold Set Topology
open scoped ContDiff
namespace Papers.arxiv_2302_05589

private abbrev DelayJet := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
private theorem contDiff_deriv_of_two {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (deriv u) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) u from hu)).2.2
private lemma deriv_cos_eq : deriv Real.cos = fun s ↦ -Real.sin s :=
  funext fun s ↦ (Real.hasDerivAt_cos s).deriv
private lemma deriv_deriv_cos_eq : deriv (deriv Real.cos) = fun s ↦ -Real.cos s := by
  rw [deriv_cos_eq]; ext s; exact (Real.hasDerivAt_sin s).neg.deriv
private lemma hda_sub {f : ℝ → ℝ} {τ t : ℝ} (hf : DifferentiableAt ℝ f (t - τ)) :
    HasDerivAt (fun s ↦ f (s - τ)) (deriv f (t - τ)) t := by
  simpa [Function.comp_def] using hf.hasDerivAt.comp_of_eq t ((hasDerivAt_id t).sub_const τ) rfl
private lemma hda_add {f : ℝ → ℝ} {τ t : ℝ} (hf : DifferentiableAt ℝ f (t + τ)) :
    HasDerivAt (fun s ↦ f (s + τ)) (deriv f (t + τ)) t := by
  simpa [Function.comp_def] using hf.hasDerivAt.comp_of_eq t ((hasDerivAt_id t).add_const τ) rfl
private lemma planarTotalDeriv1_cos_fst (t u v : ℝ) :
    planarTotalDeriv1 (fun p : ℝ × ℝ ↦ Real.cos p.1) t u v = -Real.sin t := by
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Real.cos p.1) (t, u) :=
    (Real.differentiable_cos.comp differentiable_fst) (t, u)
  rw [planarTotalDeriv1_eq hd, planarPartialT_def, planarPartialU_def]; dsimp only
  rw [(Real.hasDerivAt_cos t).deriv, deriv_const]; ring
private lemma planarTotalDeriv1_sq_snd (t u v : ℝ) :
    planarTotalDeriv1 (fun p : ℝ × ℝ ↦ p.2 ^ 2) t u v = 2 * u * v := by
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2 ^ 2) (t, u) := (differentiable_snd.pow 2) (t, u)
  have hu2 : deriv (fun w : ℝ ↦ w ^ 2) u = 2 * u :=
    (((hasDerivAt_id u).pow 2).congr_deriv (by simp [mul_comm])).deriv
  rw [planarTotalDeriv1_eq hd, planarPartialT_def, planarPartialU_def]; dsimp only
  rw [deriv_const, hu2]; ring
private lemma nhds_three_ne {u : ℝ → ℝ} {τ t : ℝ} (hm : ContinuousAt (deriv u) (t - τ))
    (h0 : ContinuousAt (deriv u) t) (hp : ContinuousAt (deriv u) (t + τ))
    (hvm : deriv u (t - τ) ≠ 0) (hv : deriv u t ≠ 0) (hvp : deriv u (t + τ) ≠ 0) :
    ∀ᶠ s in 𝓝 t, deriv u (s - τ) ≠ 0 ∧ deriv u s ≠ 0 ∧ deriv u (s + τ) ≠ 0 :=
  ((ContinuousAt.comp (g := deriv u) (f := fun s ↦ s - τ) hm
      (continuous_id.sub continuous_const).continuousAt).eventually_ne hvm).and
    ((h0.eventually_ne hv).and ((ContinuousAt.comp (g := deriv u) (f := fun s ↦ s + τ) hp
      (continuous_id.add continuous_const).continuousAt).eventually_ne hvp))

/-! ### 1. Nonlinear Oscillator 1: Time-Translation Horizontal Extremal Equation -/

/-- Coupled delay oscillator Lagrangian `u u⁻ - u̇ u̇⁻` on delay 1-jets. -/
def coupledOscLag (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  q.2.2.1 * q.2.2.2.1 - q.2.2.2.2.1 * q.2.2.2.2.2
lemma coupledOscLag_def (t tm u um v vm : ℝ) :
    coupledOscLag (t, tm, u, um, v, vm) = u * um - v * vm := by rfl
private lemma contDiff_coupledOscLag : ContDiff ℝ ⊤ coupledOscLag := by
  unfold coupledOscLag; fun_prop
private lemma lagPartialT_coupledOscLag : lagPartialT coupledOscLag = 0 := by
  ext ⟨t, tm, u, um, v, vm⟩; simp [lagPartialT_def, coupledOscLag]
private lemma lagPartialTm_coupledOscLag : lagPartialTm coupledOscLag = 0 := by
  ext ⟨t, tm, u, um, v, vm⟩; simp [lagPartialTm_def, coupledOscLag]
private lemma lagPartialU_coupledOscLag (q : DelayJet) : lagPartialU coupledOscLag q = q.2.2.2.1 :=
  let ⟨_, _, u, um, v, vm⟩ := q; by rw [lagPartialU_def]; exact
    (((hasDerivAt_id u).mul_const um).sub_const (v * vm) |>.congr_deriv (one_mul um)).deriv
private lemma lagPartialUm_coupledOscLag (q : DelayJet) : lagPartialUm coupledOscLag q = q.2.2.1 :=
  let ⟨_, _, u, um, v, vm⟩ := q; by rw [lagPartialUm_def]; exact
    (((hasDerivAt_id um).const_mul u).sub_const (v * vm) |>.congr_deriv (mul_one u)).deriv
private lemma lagPartialV_coupledOscLag (q : DelayJet) :
    lagPartialV coupledOscLag q = -q.2.2.2.2.2 :=
  let ⟨_, _, u, um, v, vm⟩ := q; by rw [lagPartialV_def]; exact
    ((((hasDerivAt_id v).mul_const vm).const_sub (u * um)).congr_deriv (by ring)).deriv
private lemma lagPartialVm_coupledOscLag (q : DelayJet) :
    lagPartialVm coupledOscLag q = -q.2.2.2.2.1 :=
  let ⟨_, _, u, um, v, vm⟩ := q; by rw [lagPartialVm_def]; exact
    ((((hasDerivAt_id vm).const_mul v).const_sub (u * um)).congr_deriv (by ring)).deriv
private lemma delayMomentumSum_coupledOscLag (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    delayMomentumSum coupledOscLag τ u t = -(deriv u (t - τ) + deriv u (t + τ)) := by
  rw [delayMomentumSum_def, lagPartialV_coupledOscLag, lagPartialVm_coupledOscLag,
    delayJet1_def, delayJet1_def]; ring
private lemma elsgoltsCurve_coupledOscLag {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (τ t : ℝ) :
    elsgoltsCurve coupledOscLag τ u t =
      deriv (deriv u) (t + τ) + deriv (deriv u) (t - τ) + u (t + τ) + u (t - τ) := by
  have hdu := (contDiff_deriv_of_two hu).differentiable one_ne_zero
  have hd : HasDerivAt (fun s ↦ -(deriv u (s - τ) + deriv u (s + τ)))
      (-(deriv (deriv u) (t - τ) + deriv (deriv u) (t + τ))) t :=
    ((hda_sub (hdu (t - τ))).add (hda_add (hdu (t + τ)))).neg
  rw [elsgoltsCurve_def, lagPartialU_coupledOscLag, lagPartialUm_coupledOscLag,
    funext (delayMomentumSum_coupledOscLag τ u), hd.deriv, delayJet1_def, delayJet1_def]; ring
/-- Strict invariance of `coupledOscLag` under `PlanarVectorField.paramTrans`. -/
theorem isDelayLagInvariant_paramTrans_coupledOscLag :
    PlanarVectorField.paramTrans.IsDelayLagInvariant coupledOscLag := by
  rw [PlanarVectorField.isDelayLagInvariant_iff]; rintro ⟨t, tm, u, um, v, vm⟩
  simp [PlanarVectorField.delayLagInvarianceExpr_def, PlanarVectorField.prolongDelayLag_def,
    lagPartialT_coupledOscLag, lagPartialTm_coupledOscLag]
/-- Identical vanishing of `delayDiffTerm` for `paramTrans` and `coupledOscLag`. -/
@[simp] theorem delayDiffTerm_paramTrans_coupledOscLag (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    delayDiffTerm PlanarVectorField.paramTrans coupledOscLag τ u t = 0 := by
  simp [delayDiffTerm_def, lagPartialTm_coupledOscLag]
/-- Explicit formula `u̇ u̇⁺ + u u⁻` for the Noether charge of `paramTrans` and `coupledOscLag`. -/
theorem delayNoetherCharge_paramTrans_coupledOscLag (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    delayNoetherCharge PlanarVectorField.paramTrans coupledOscLag τ u t =
      deriv u t * deriv u (t + τ) + u t * u (t - τ) := by
  rw [delayNoetherCharge_def, delayMomentumSum_coupledOscLag, delayJet1_def]
  simp only [PlanarVectorField.paramTrans_xi, PlanarVectorField.paramTrans_eta, coupledOscLag]; ring
/-- Explicit second-order formula for `horizCurve coupledOscLag τ u t` along a `C²` curve `u`. -/
theorem horizCurve_coupledOscLag {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (τ t : ℝ) :
    horizCurve coupledOscLag τ u t = -(deriv (deriv u) t * deriv u (t + τ) +
      deriv (deriv u) (t + τ) * deriv u t + deriv u t * u (t - τ) + deriv u (t - τ) * u t) := by
  have hu_d := (hu.of_le (by norm_num)).differentiable one_ne_zero
  have hdu_d := (contDiff_deriv_of_two hu).differentiable one_ne_zero
  have hid := noether_operator_identity_curve_of_contDiff PlanarVectorField.paramTrans τ t
    (contDiff_coupledOscLag.of_le le_top) hu contDiff_const contDiff_const
  have hinv := (PlanarVectorField.isDelayLagInvariant_iff _ _).mp
    isDelayLagInvariant_paramTrans_coupledOscLag (delayJet1 u τ t)
  have hdQ : HasDerivAt (fun s ↦ deriv u s * deriv u (s + τ) + u s * u (s - τ))
      ((deriv (deriv u) t * deriv u (t + τ) + deriv u t * deriv (deriv u) (t + τ)) +
        (deriv u t * u (t - τ) + u t * deriv u (t - τ))) t :=
    ((hdu_d t).hasDerivAt.mul (hda_add (hdu_d (t + τ)))).add
      ((hu_d t).hasDerivAt.mul (hda_sub (hu_d (t - τ))))
  rw [hinv, localExtremalCurve_def, shiftPlus_def, delayDiffTerm_paramTrans_coupledOscLag,
    delayDiffTerm_paramTrans_coupledOscLag,
    funext (delayNoetherCharge_paramTrans_coupledOscLag τ u), hdQ.deriv] at hid
  simp only [PlanarVectorField.paramTrans_xi, PlanarVectorField.paramTrans_eta, one_mul, zero_mul,
    add_zero, sub_self] at hid; linarith
/-- Conservation of `u̇(t) u̇(t + τ) + u(t) u(t - τ)` on any convex `S` for `C²` solutions. -/
theorem nonlinearOsc1_noether_conservation {S : Set ℝ} (hS : Convex ℝ S) {τ : ℝ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hsol : ∀ t ∈ S, deriv (deriv u) t * deriv u (t + τ) +
      deriv (deriv u) (t + τ) * deriv u t + deriv u t * u (t - τ) + deriv u (t - τ) * u t = 0) :
    (∀ t ∈ S, deriv (fun s ↦ deriv u s * deriv u (s + τ) + u s * u (s - τ)) t = 0) ∧
      ∃ A₀ : ℝ, ∀ t ∈ S, deriv u t * deriv u (t + τ) + u t * u (t - τ) = A₀ := by
  obtain ⟨hd, A₀, hA₀⟩ := noether_temporal_horiz hS (contDiff_coupledOscLag.of_le le_top) hu
    contDiff_const (fun _ _ ↦ rfl) isDelayLagInvariant_paramTrans_coupledOscLag
    (fun t ht ↦ by rw [horizCurve_coupledOscLag hu, hsol t ht, neg_zero])
    (fun _ _ ↦ by simp [lagPartialTm_coupledOscLag])
  have hfn (s : ℝ) : PlanarVectorField.paramTrans.xi s (u s) * coupledOscLag (delayJet1 u τ s) -
      deriv u s * PlanarVectorField.paramTrans.xi s (u s) * delayMomentumSum coupledOscLag τ u s =
      deriv u s * deriv u (s + τ) + u s * u (s - τ) := by
    rw [← delayNoetherCharge_paramTrans_coupledOscLag, delayNoetherCharge_def]; simp; ring
  rw [funext hfn] at hd; exact ⟨hd, A₀, fun t ht ↦ (hfn t).symm.trans (hA₀ t ht)⟩
/-- Smooth non-constant solution witness (`u = cos`, `τ = π`) with constant Noether charge `-1`. -/
theorem nonlinearOsc1_cos_pi_witness :
    0 < Real.pi ∧ ContDiff ℝ ⊤ Real.cos ∧ ¬ (∃ c : ℝ, ∀ t : ℝ, Real.cos t = c) ∧
      (∀ t : ℝ, horizCurve coupledOscLag Real.pi Real.cos t = 0) ∧ (∀ t : ℝ,
        delayNoetherCharge PlanarVectorField.paramTrans coupledOscLag Real.pi Real.cos t = -1) := by
  refine ⟨Real.pi_pos, Real.contDiff_cos, fun ⟨c, hc⟩ ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · linarith [hc 0, hc Real.pi, Real.cos_zero, Real.cos_pi]
  · rw [horizCurve_coupledOscLag (Real.contDiff_cos.of_le le_top), deriv_deriv_cos_eq, deriv_cos_eq]
    simp only [Real.sin_add_pi, Real.sin_sub_pi, Real.cos_add_pi, Real.cos_sub_pi]; ring
  · rw [delayNoetherCharge_paramTrans_coupledOscLag, deriv_cos_eq]
    simp only [Real.sin_add_pi, Real.cos_sub_pi]; nlinarith [Real.sin_sq_add_cos_sq t]
/-! ### 2. Nonlinear Oscillator 2: Combined Translation-Cosine Symmetry -/
/-- Combined time-translation and vertical cosine point generator `∂_t + cos t ∂_u`. -/
noncomputable def transPlusCosGen : PlanarVectorField :=
  PlanarVectorField.paramTrans + PlanarVectorField.vertical (fun t _ ↦ Real.cos t)
@[simp] lemma transPlusCosGen_xi (t u : ℝ) : transPlusCosGen.xi t u = 1 := by simp [transPlusCosGen]
@[simp] lemma transPlusCosGen_eta (t u : ℝ) : transPlusCosGen.eta t u = Real.cos t := by
  simp [transPlusCosGen]
private lemma prolong1_transPlusCosGen (t u v : ℝ) :
    transPlusCosGen.prolong1 t u v = -Real.sin t := by
  rw [PlanarVectorField.prolong1_def,
    show (fun p : ℝ × ℝ ↦ transPlusCosGen.eta p.1 p.2) = fun p ↦ Real.cos p.1 by ext p; simp,
    show (fun p : ℝ × ℝ ↦ transPlusCosGen.xi p.1 p.2) = fun _ ↦ 1 by ext p; simp,
    planarTotalDeriv1_cos_fst, planarTotalDeriv1_const]; ring
private lemma contDiff_transPlusCosGen_xi :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ transPlusCosGen.xi p.1 p.2) := by
  simp only [transPlusCosGen_xi]; exact contDiff_const
private lemma contDiff_transPlusCosGen_eta :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ transPlusCosGen.eta p.1 p.2) := by
  simp only [transPlusCosGen_eta]; exact Real.contDiff_cos.comp contDiff_fst
private lemma hda_sin_sub (τ t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (s - τ)) (Real.cos (t - τ)) t := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_sin (t - τ)).comp_of_eq t ((hasDerivAt_id t).sub_const τ) rfl
private lemma charge_transPlusCosGen (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    delayNoetherCharge transPlusCosGen coupledOscLag τ u t = u t * u (t - τ) +
      deriv u t * deriv u (t + τ) - Real.cos t * (deriv u (t - τ) + deriv u (t + τ)) := by
  rw [delayNoetherCharge_def, delayMomentumSum_coupledOscLag, delayJet1_def]
  simp only [transPlusCosGen_xi, transPlusCosGen_eta, coupledOscLag]; ring
private noncomputable def osc2DivA (u : ℝ → ℝ) (τ s : ℝ) : ℝ :=
  u (s - τ) * Real.sin s + u s * Real.sin (s - τ)
private lemma diff_osc2DivA {u : ℝ → ℝ} (hu : Differentiable ℝ u) (τ : ℝ) :
    Differentiable ℝ (osc2DivA u τ) := by unfold osc2DivA; fun_prop
/-- Divergence-invariance identity for `coupledOscLag` under `transPlusCosGen`. -/
theorem delayLagInvarianceExpr_transPlusCosGen_coupledOscLag {u : ℝ → ℝ} {τ t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hum : DifferentiableAt ℝ u (t - τ)) :
    transPlusCosGen.delayLagInvarianceExpr coupledOscLag (delayJet1 u τ t) =
      u (t - τ) * Real.cos t + u t * Real.cos (t - τ) +
        deriv u (t - τ) * Real.sin t + deriv u t * Real.sin (t - τ) ∧
    transPlusCosGen.delayLagInvarianceExpr coupledOscLag (delayJet1 u τ t) =
      deriv (fun s ↦ u (s - τ) * Real.sin s + u s * Real.sin (s - τ)) t := by
  have hd_A : HasDerivAt (fun s ↦ u (s - τ) * Real.sin s + u s * Real.sin (s - τ))
      ((deriv u (t - τ) * Real.sin t + u (t - τ) * Real.cos t) +
        (deriv u t * Real.sin (t - τ) + u t * Real.cos (t - τ))) t :=
    ((hda_sub hum).mul (Real.hasDerivAt_sin t)).add (hu.hasDerivAt.mul (hda_sin_sub τ t))
  refine (and_iff_left_of_imp fun h ↦ by rw [h, hd_A.deriv]; ring).mpr ?_
  rw [delayJet1_def, PlanarVectorField.delayLagInvarianceExpr_def,
    PlanarVectorField.prolongDelayLag_def,
    show (fun p : ℝ × ℝ ↦ transPlusCosGen.xi p.1 p.2) = fun _ ↦ 1 by ext p; simp,
    planarTotalDeriv1_const, lagPartialT_coupledOscLag, lagPartialTm_coupledOscLag,
    lagPartialU_coupledOscLag, lagPartialUm_coupledOscLag, lagPartialV_coupledOscLag,
    lagPartialVm_coupledOscLag, prolong1_transPlusCosGen, prolong1_transPlusCosGen]
  simp only [transPlusCosGen_eta, Pi.zero_apply]; ring
/-- Second-order local extremal expression for `transPlusCosGen` and `coupledOscLag`. -/
theorem localExtremalCurve_transPlusCosGen_coupledOscLag {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (τ t : ℝ) : localExtremalCurve transPlusCosGen coupledOscLag τ u t =
      -(deriv (deriv u) t * deriv u (t + τ) + deriv (deriv u) (t + τ) * deriv u t +
        deriv u t * u (t - τ) + deriv u (t - τ) * u t) +
      Real.cos t * (deriv (deriv u) (t + τ) + deriv (deriv u) (t - τ) + u (t + τ) + u (t - τ)) := by
  rw [localExtremalCurve_def, transPlusCosGen_xi, transPlusCosGen_eta,
    horizCurve_coupledOscLag hu, elsgoltsCurve_coupledOscLag hu]; ring
/-- Non-vanishing of `sin t (u̇⁺ + u̇⁻) + cos t (u⁻ + u⁺)` at `t = 0` on `u = cos`, `τ = π`. -/
theorem exists_nonlinearOsc2_printedExtremal_false : 0 < Real.pi ∧ ContDiff ℝ ⊤ Real.cos ∧
    (∀ t : ℝ, localExtremalCurve transPlusCosGen coupledOscLag Real.pi Real.cos t = 0) ∧
    Real.sin 0 * (deriv Real.cos (0 + Real.pi) + deriv Real.cos (0 - Real.pi)) +
      Real.cos 0 * (Real.cos (0 - Real.pi) + Real.cos (0 + Real.pi)) = -2 := by
  refine ⟨Real.pi_pos, Real.contDiff_cos, fun t ↦ ?_,
    by rw [deriv_cos_eq]; simp [Real.cos_pi]; norm_num⟩
  rw [localExtremalCurve_transPlusCosGen_coupledOscLag (Real.contDiff_cos.of_le le_top),
    deriv_deriv_cos_eq, deriv_cos_eq]
  simp only [Real.sin_add_pi, Real.sin_sub_pi, Real.cos_add_pi, Real.cos_sub_pi]; ring
/-- Difference-flux formula for `transPlusCosGen` and `coupledOscLag`. -/
theorem delayDiffTerm_sub_shift_transPlusCosGen_coupledOscLag {u : ℝ → ℝ} {τ t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hup : DifferentiableAt ℝ u (t + τ)) :
    delayDiffTerm transPlusCosGen coupledOscLag τ u t =
      u t * Real.cos (t - τ) + deriv u t * Real.sin (t - τ) ∧
    delayDiffTerm transPlusCosGen coupledOscLag τ u t -
        shiftPlus τ (delayDiffTerm transPlusCosGen coupledOscLag τ u) t =
      u t * Real.cos (t - τ) + deriv u t * Real.sin (t - τ) -
        u (t + τ) * Real.cos t - deriv u (t + τ) * Real.sin t ∧
    delayDiffTerm transPlusCosGen coupledOscLag τ u t -
        shiftPlus τ (delayDiffTerm transPlusCosGen coupledOscLag τ u) t =
      -deriv (fun s ↦ u (s + τ) * Real.sin s - u s * Real.sin (s - τ)) t := by
  have hterm (s : ℝ) : delayDiffTerm transPlusCosGen coupledOscLag τ u s =
      u s * Real.cos (s - τ) + deriv u s * Real.sin (s - τ) := by
    rw [delayDiffTerm_def, lagPartialTm_coupledOscLag, lagPartialUm_coupledOscLag,
      lagPartialVm_coupledOscLag, prolong1_transPlusCosGen, delayJet1_def]
    simp only [transPlusCosGen_eta, Pi.zero_apply]; ring
  have hd : HasDerivAt (fun s ↦ u (s + τ) * Real.sin s - u s * Real.sin (s - τ))
      ((deriv u (t + τ) * Real.sin t + u (t + τ) * Real.cos t) -
        (deriv u t * Real.sin (t - τ) + u t * Real.cos (t - τ))) t :=
    ((hda_add hup).mul (Real.hasDerivAt_sin t)).sub (hu.hasDerivAt.mul (hda_sin_sub τ t))
  refine ⟨hterm t, (and_iff_left_of_imp fun h ↦ by rw [h, hd.deriv]; ring).mpr ?_⟩
  rw [shiftPlus_def, hterm t, hterm (t + τ), add_sub_cancel_right]; ring
/-- Non-vanishing of `u cos t⁻ + u̇ sin t⁻ + u⁺ cos t - u̇⁺ sin t` at `0` on `u = cos`, `τ = π`. -/
theorem exists_nonlinearOsc2_printedDiffIntegral_false : 0 < Real.pi ∧ ContDiff ℝ ⊤ Real.cos ∧
    (∀ t : ℝ, localExtremalCurve transPlusCosGen coupledOscLag Real.pi Real.cos t = 0) ∧
    (∀ t : ℝ, deriv (fun s ↦ Real.cos (s + Real.pi) * Real.sin s -
      Real.cos s * Real.sin (s - Real.pi)) t = 0) ∧
    (∀ t : ℝ, delayDiffTerm transPlusCosGen coupledOscLag Real.pi Real.cos t -
      shiftPlus Real.pi (delayDiffTerm transPlusCosGen coupledOscLag Real.pi Real.cos) t = 0) ∧
    Real.cos 0 * Real.cos (0 - Real.pi) + deriv Real.cos 0 * Real.sin (0 - Real.pi) +
      Real.cos (0 + Real.pi) * Real.cos 0 - deriv Real.cos (0 + Real.pi) * Real.sin 0 = -2 := by
  have hrel : (fun s ↦ Real.cos (s + Real.pi) * Real.sin s -
      Real.cos s * Real.sin (s - Real.pi)) = fun _ ↦ 0 := by
    ext s; simp [Real.cos_add_pi, Real.sin_sub_pi]
  have hd_cos := Real.differentiable_cos
  refine ⟨Real.pi_pos, Real.contDiff_cos, exists_nonlinearOsc2_printedExtremal_false.2.2.1,
    fun t ↦ by rw [hrel, deriv_const], fun t ↦ ?_,
    by rw [deriv_cos_eq]; simp [Real.cos_pi]; norm_num⟩
  rw [(delayDiffTerm_sub_shift_transPlusCosGen_coupledOscLag (hd_cos t)
    (hd_cos (t + Real.pi))).2.2, hrel, deriv_const, neg_zero]
/-- Unconditional differential first integral on convex `S` for `C²` solutions. -/
theorem nonlinearOsc2_unconditional_first_integral {S : Set ℝ} (hS : Convex ℝ S) {τ : ℝ}
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hext : ∀ t ∈ S, localExtremalCurve transPlusCosGen coupledOscLag τ u t = 0) :
    ∃ B₀ : ℝ, ∀ t ∈ S, deriv u t * deriv u (t + τ) + u t * u (t - τ) -
      Real.cos t * (deriv u (t + τ) + deriv u (t - τ)) -
      Real.sin t * (u (t - τ) + u (t + τ)) = B₀ := by
  let C : ℝ → ℝ := fun s ↦ u s * Real.sin (s - τ) - u (s + τ) * Real.sin s
  have hu_d : Differentiable ℝ u := (hu.of_le (by norm_num)).differentiable one_ne_zero
  have hL2 : ContDiff ℝ 2 coupledOscLag := contDiff_coupledOscLag.of_le le_top
  obtain ⟨B₀, hB₀⟩ := noether_unconditional_first_integral (A := osc2DivA u τ) (C := C) hS
    (fun _ _ ↦ hL2.contDiffAt) (fun _ _ ↦ hL2.contDiffAt) hu contDiff_transPlusCosGen_xi
    contDiff_transPlusCosGen_eta (fun t _ ↦ diff_osc2DivA hu_d τ t)
    (fun t _ ↦ (by unfold C; fun_prop : Differentiable ℝ C) t)
    (fun t _ ↦ (delayLagInvarianceExpr_transPlusCosGen_coupledOscLag (hu_d t) (hu_d (t - τ))).2)
    (fun t _ ↦ by
      rw [show C = -(fun s ↦ u (s + τ) * Real.sin s - u s * Real.sin (s - τ)) by ext s; simp [C],
        deriv.neg]
      exact (delayDiffTerm_sub_shift_transPlusCosGen_coupledOscLag (hu_d t) (hu_d (t + τ))).2.2)
    hext; exact ⟨B₀, fun t ht ↦ by
    have h := hB₀ t ht; rw [charge_transPlusCosGen] at h; dsimp [osc2DivA, C] at h; linarith⟩
/-- Conditional Bessel-Hagen differential first integral on convex `S` for `C²` solutions. -/
theorem nonlinearOsc2_conditional_first_integral {S : Set ℝ} (hS : Convex ℝ S) {τ : ℝ}
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hext : ∀ t ∈ S, localExtremalCurve transPlusCosGen coupledOscLag τ u t = 0) :
    let J : ℝ → ℝ := fun t ↦ deriv u t * deriv u (t + τ) + u t * u (t - τ) -
      Real.cos t * (deriv u (t + τ) + deriv u (t - τ)) - u t * Real.sin (t - τ) -
      u (t - τ) * Real.sin t;
    ((∀ t ∈ S, u t * Real.cos (t - τ) + deriv u t * Real.sin (t - τ) =
        u (t + τ) * Real.cos t + deriv u (t + τ) * Real.sin t) → ∃ C₀ : ℝ, ∀ t ∈ S, J t = C₀) ∧
    (∀ A₀ : ℝ, (∀ t ∈ S, u (t + τ) * Real.sin t - u t * Real.sin (t - τ) = A₀) →
      ∃ C₀ : ℝ, ∀ t ∈ S, J t = C₀) := by
  intro J; have hu_d : Differentiable ℝ u := (hu.of_le (by norm_num)).differentiable one_ne_zero
  have hL2 : ContDiff ℝ 2 coupledOscLag := contDiff_coupledOscLag.of_le le_top
  refine ⟨fun hdiff ↦ ?_, fun A₀ hA₀ ↦ ?_⟩
  · obtain ⟨C₀, hC₀⟩ := noether_divergence_invariance (A := osc2DivA u τ) hS
      (fun _ _ ↦ hL2.contDiffAt) (fun _ _ ↦ hL2.contDiffAt) hu contDiff_transPlusCosGen_xi
      contDiff_transPlusCosGen_eta (fun t _ ↦ diff_osc2DivA hu_d τ t)
      (fun t _ ↦ (delayLagInvarianceExpr_transPlusCosGen_coupledOscLag (hu_d t) (hu_d (t - τ))).2)
      hext fun t ht ↦ by
        rw [← delayDiffTerm_shift_eq,
          (delayDiffTerm_sub_shift_transPlusCosGen_coupledOscLag (hu_d t) (hu_d (t + τ))).1,
          (delayDiffTerm_sub_shift_transPlusCosGen_coupledOscLag
            (hu_d (t + τ)) (hu_d (t + τ + τ))).1, add_sub_cancel_right]; exact hdiff t ht
    exact ⟨C₀, fun t ht ↦ by
      have h := hC₀ t ht; rw [charge_transPlusCosGen] at h; dsimp [osc2DivA, J] at h ⊢; linarith⟩
  · obtain ⟨B₀, hB₀⟩ := nonlinearOsc2_unconditional_first_integral hS hu hext
    exact ⟨B₀ + A₀, fun t ht ↦ by dsimp [J]; linarith [hB₀ t ht, hA₀ t ht]⟩
/-! ### 3. Rational-Velocity Nonlinear Delay ODEs -/
/-- Rational-velocity delay Lagrangian `(u - u⁻)² / (u̇ u̇⁻)` on delay 1-jets. -/
noncomputable def rationalDelayLag (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (q.2.2.1 - q.2.2.2.1) ^ 2 / (q.2.2.2.2.1 * q.2.2.2.2.2)
lemma rationalDelayLag_def (t tm u um v vm : ℝ) :
    rationalDelayLag (t, tm, u, um, v, vm) = (u - um) ^ 2 / (v * vm) := by rfl
/-- Quadratic vertical state-symmetry generator `u² ∂_u`. -/
def quadStateGen : PlanarVectorField := PlanarVectorField.vertical (fun _ u ↦ u ^ 2)
@[simp] lemma quadStateGen_xi (t u : ℝ) : quadStateGen.xi t u = 0 := by simp [quadStateGen]
@[simp] lemma quadStateGen_eta (t u : ℝ) : quadStateGen.eta t u = u ^ 2 := by simp [quadStateGen]
/-- Twice continuous differentiability of `rationalDelayLag` on nonvanishing velocities. -/
theorem contDiffAt_rationalDelayLag {q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ}
    (hv : q.2.2.2.2.1 ≠ 0) (hvm : q.2.2.2.2.2 ≠ 0) : ContDiffAt ℝ 2 rationalDelayLag q :=
  (by fun_prop : ContDiff ℝ 2 (fun p : DelayJet ↦ (p.2.2.1 - p.2.2.2.1) ^ 2)).contDiffAt.div
    (by fun_prop : ContDiff ℝ 2 (fun p : DelayJet ↦ p.2.2.2.2.1 * p.2.2.2.2.2)).contDiffAt
    (mul_ne_zero hv hvm)
private lemma contDiffAt_rat_jet {u : ℝ → ℝ} {τ s : ℝ} (hv : deriv u s ≠ 0)
    (hvm : deriv u (s - τ) ≠ 0) : ContDiffAt ℝ 2 rationalDelayLag (delayJet1 u τ s) := by
  rw [delayJet1_def]; exact contDiffAt_rationalDelayLag hv hvm
private lemma contDiffAt_rat_jet_shift {u : ℝ → ℝ} {τ s : ℝ} (hvp : deriv u (s + τ) ≠ 0)
    (hv : deriv u s ≠ 0) : ContDiffAt ℝ 2 rationalDelayLag (delayJet1 u τ (s + τ)) := by
  rw [delayJet1_def, add_sub_cancel_right]; exact contDiffAt_rationalDelayLag hvp hv
private lemma prolong1_quadStateGen_eq (t u v : ℝ) : quadStateGen.prolong1 t u v = 2 * u * v := by
  rw [PlanarVectorField.prolong1_def,
    show (fun p : ℝ × ℝ ↦ quadStateGen.eta p.1 p.2) = fun p ↦ p.2 ^ 2 from rfl,
    show (fun p : ℝ × ℝ ↦ quadStateGen.xi p.1 p.2) = fun _ ↦ 0 from rfl,
    planarTotalDeriv1_sq_snd, planarTotalDeriv1_const]; ring
private lemma lagPartialT_rat : lagPartialT rationalDelayLag = 0 := by
  ext ⟨t, tm, u, um, v, vm⟩; simp [lagPartialT_def, rationalDelayLag]
private lemma lagPartialTm_rat : lagPartialTm rationalDelayLag = 0 := by
  ext ⟨t, tm, u, um, v, vm⟩; simp [lagPartialTm_def, rationalDelayLag]
private lemma lagPartialU_rat (t tm u um v vm : ℝ) :
    lagPartialU rationalDelayLag (t, tm, u, um, v, vm) = 2 * (u - um) / (v * vm) := by
  rw [lagPartialU_def]; exact (((((hasDerivAt_id u).sub_const um).pow 2).div_const
    (v * vm)).congr_deriv (by norm_num)).deriv
private lemma lagPartialUm_rat (t tm u um v vm : ℝ) :
    lagPartialUm rationalDelayLag (t, tm, u, um, v, vm) = -2 * (u - um) / (v * vm) := by
  rw [lagPartialUm_def]; exact (((((hasDerivAt_const um u).sub (hasDerivAt_id um)).pow 2).div_const
    (v * vm)).congr_deriv (by norm_num)).deriv
private lemma lagPartialV_rat {v vm : ℝ} (hv : v ≠ 0) (hvm : vm ≠ 0) (t tm u um : ℝ) :
    lagPartialV rationalDelayLag (t, tm, u, um, v, vm) = -(u - um) ^ 2 / (v ^ 2 * vm) := by
  rw [lagPartialV_def, show (fun s : ℝ ↦ rationalDelayLag (t, tm, u, um, s, vm)) =
    fun s ↦ ((u - um) ^ 2 * vm⁻¹) * s⁻¹ from funext fun _ ↦ by simp only [rationalDelayLag]; ring]
  exact (((hasDerivAt_inv hv).const_mul ((u - um) ^ 2 * vm⁻¹)).congr_deriv
    (by field_simp [hv, hvm])).deriv
private lemma lagPartialVm_rat {v vm : ℝ} (hv : v ≠ 0) (hvm : vm ≠ 0) (t tm u um : ℝ) :
    lagPartialVm rationalDelayLag (t, tm, u, um, v, vm) = -(u - um) ^ 2 / (v * vm ^ 2) := by
  rw [lagPartialVm_def, show (fun s : ℝ ↦ rationalDelayLag (t, tm, u, um, v, s)) =
    fun s ↦ ((u - um) ^ 2 * v⁻¹) * s⁻¹ from funext fun _ ↦ by simp only [rationalDelayLag]; ring]
  exact (((hasDerivAt_inv hvm).const_mul ((u - um) ^ 2 * v⁻¹)).congr_deriv
    (by field_simp [hv, hvm])).deriv
private lemma invExpr_rat_eq (X : PlanarVectorField) {t tm u um v vm : ℝ} (hv : v ≠ 0)
    (hvm : vm ≠ 0) : X.delayLagInvarianceExpr rationalDelayLag (t, tm, u, um, v, vm) =
      X.eta t u * (2 * (u - um) / (v * vm)) + X.eta tm um * (-2 * (u - um) / (v * vm)) +
        X.prolong1 t u v * (-(u - um) ^ 2 / (v ^ 2 * vm)) +
        X.prolong1 tm um vm * (-(u - um) ^ 2 / (v * vm ^ 2)) +
        rationalDelayLag (t, tm, u, um, v, vm) *
          planarTotalDeriv1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) t u v := by
  rw [PlanarVectorField.delayLagInvarianceExpr_def, PlanarVectorField.prolongDelayLag_def,
    lagPartialT_rat, lagPartialTm_rat, lagPartialU_rat, lagPartialUm_rat, lagPartialV_rat hv hvm,
    lagPartialVm_rat hv hvm]; simp only [Pi.zero_apply]; ring
private lemma diffTerm_vert_rat {X : PlanarVectorField} (hξ : ∀ s w, X.xi s w = 0)
    {w : ℝ → ℝ} {δ s : ℝ} (hv : deriv w s ≠ 0) (hvm : deriv w (s - δ) ≠ 0) :
    delayDiffTerm X rationalDelayLag δ w s =
      X.eta (s - δ) (w (s - δ)) * (-2 * (w s - w (s - δ)) / (deriv w s * deriv w (s - δ))) +
        X.prolong1 (s - δ) (w (s - δ)) (deriv w (s - δ)) *
          (-(w s - w (s - δ)) ^ 2 / (deriv w s * deriv w (s - δ) ^ 2)) := by
  rw [delayDiffTerm_def, delayJet1_def, lagPartialTm_rat, lagPartialUm_rat, lagPartialVm_rat hv hvm,
    hξ]; simp
/-- Infinitesimal invariance of `rationalDelayLag` under all four Lie point generators. -/
theorem delayLagInvarianceExpr_rationalDelayLag_generators {q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ}
    (hv : q.2.2.2.2.1 ≠ 0) (hvm : q.2.2.2.2.2 ≠ 0) :
    PlanarVectorField.stateTrans.delayLagInvarianceExpr rationalDelayLag q = 0 ∧
    PlanarVectorField.stateScale.delayLagInvarianceExpr rationalDelayLag q = 0 ∧
    quadStateGen.delayLagInvarianceExpr rationalDelayLag q = 0 ∧
    PlanarVectorField.paramTrans.delayLagInvarianceExpr rationalDelayLag q = 0 := by
  rcases q with ⟨t, tm, u, um, v, vm⟩; dsimp only at hv hvm
  have h0 := planarTotalDeriv1_const (0 : ℝ) t u v; have h1 := planarTotalDeriv1_const (1 : ℝ) t u v
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [invExpr_rat_eq _ hv hvm]
  · simp only [PlanarVectorField.stateTrans_xi, PlanarVectorField.stateTrans_eta,
      PlanarVectorField.prolong1_stateTrans, h0]; field_simp [hv, hvm]; ring
  · simp only [PlanarVectorField.stateScale_xi, PlanarVectorField.stateScale_eta,
      PlanarVectorField.prolong1_stateScale, h0]; field_simp [hv, hvm]; ring
  · rw [prolong1_quadStateGen_eq, prolong1_quadStateGen_eq]
    simp only [quadStateGen_xi, quadStateGen_eta, h0]; field_simp [hv, hvm]; ring
  · simp [PlanarVectorField.paramTrans_xi, PlanarVectorField.paramTrans_eta, h1]
/-- Unsigned canonical momentum sum `(u - u⁻)² / (u̇² u̇⁻) + (u⁺ - u)² / (u̇² u̇⁺)`. -/
noncomputable def rationalMomMag (u : ℝ → ℝ) (τ t : ℝ) : ℝ :=
  (u t - u (t - τ)) ^ 2 / (deriv u t ^ 2 * deriv u (t - τ)) +
    (u (t + τ) - u t) ^ 2 / (deriv u t ^ 2 * deriv u (t + τ))
lemma rationalMomMag_def (u : ℝ → ℝ) (τ t : ℝ) :
    rationalMomMag u τ t = (u t - u (t - τ)) ^ 2 / (deriv u t ^ 2 * deriv u (t - τ)) +
      (u (t + τ) - u t) ^ 2 / (deriv u t ^ 2 * deriv u (t + τ)) := by rfl
/-- Identification of `delayMomentumSum rationalDelayLag τ u t` with `-rationalMomMag u τ t`. -/
theorem delayMomentumSum_rationalDelayLag {u : ℝ → ℝ} {τ t : ℝ}
    (hvm : deriv u (t - τ) ≠ 0) (hv : deriv u t ≠ 0) (hvp : deriv u (t + τ) ≠ 0) :
    delayMomentumSum rationalDelayLag τ u t = -rationalMomMag u τ t := by
  rw [delayMomentumSum_def, delayJet1_def, delayJet1_def, add_sub_cancel_right,
    lagPartialV_rat hv hvm, lagPartialVm_rat hvp hv, rationalMomMag_def]; field_simp [hvm, hv, hvp]
  ring
private theorem elsgoltsCurve_rat_of_contAt {u : ℝ → ℝ} {τ t : ℝ}
    (hm : ContinuousAt (deriv u) (t - τ)) (h0 : ContinuousAt (deriv u) t)
    (hp : ContinuousAt (deriv u) (t + τ)) (hvm : deriv u (t - τ) ≠ 0) (hv : deriv u t ≠ 0)
    (hvp : deriv u (t + τ) ≠ 0) : elsgoltsCurve rationalDelayLag τ u t =
      2 * (u t - u (t - τ)) / (deriv u t * deriv u (t - τ)) -
        2 * (u (t + τ) - u t) / (deriv u t * deriv u (t + τ)) + deriv (rationalMomMag u τ) t := by
  have hev : delayMomentumSum rationalDelayLag τ u =ᶠ[𝓝 t] -(rationalMomMag u τ) :=
    (nhds_three_ne hm h0 hp hvm hv hvp).mono fun s ⟨h1, h2, h3⟩ ↦
      delayMomentumSum_rationalDelayLag h1 h2 h3
  rw [elsgoltsCurve_def, delayJet1_def, delayJet1_def, add_sub_cancel_right, lagPartialU_rat,
    lagPartialUm_rat, hev.deriv_eq, deriv.neg]; field_simp [hvm, hv, hvp]; ring
/-- Explicit formula for `elsgoltsCurve rationalDelayLag τ u t` along a `C²` curve `u`. -/
theorem elsgoltsCurve_rationalDelayLag {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) {τ t : ℝ}
    (hvm : deriv u (t - τ) ≠ 0) (hv : deriv u t ≠ 0) (hvp : deriv u (t + τ) ≠ 0) :
    elsgoltsCurve rationalDelayLag τ u t = 2 * (u t - u (t - τ)) / (deriv u t * deriv u (t - τ)) -
      2 * (u (t + τ) - u t) / (deriv u t * deriv u (t + τ)) + deriv (rationalMomMag u τ) t := by
  have hc := (contDiff_deriv_of_two hu).continuous
  exact elsgoltsCurve_rat_of_contAt hc.continuousAt hc.continuousAt hc.continuousAt hvm hv hvp
private lemma rationalMomMag_exp (τ s : ℝ) : rationalMomMag Real.exp τ s =
    2 * (Real.exp τ - 1) * (1 - Real.exp (-τ)) * Real.exp (-s) := by
  rw [rationalMomMag_def, Real.deriv_exp, Real.exp_sub, Real.exp_add, Real.exp_neg, Real.exp_neg]
  field_simp [(Real.exp_pos s).ne', (Real.exp_pos τ).ne']; ring
private lemma hasDerivAt_rationalMomMag_exp (τ t : ℝ) : HasDerivAt (rationalMomMag Real.exp τ)
    (-2 * (Real.exp τ - 1) * (1 - Real.exp (-τ)) * Real.exp (-t)) t := by
  rw [funext (rationalMomMag_exp τ)]
  have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
    (hasDerivAt_id t).neg.exp.congr_deriv (by simp)
  exact (he.const_mul (2 * (Real.exp τ - 1) * (1 - Real.exp (-τ)))).congr_deriv (by ring)
private theorem rat_vert_master {X : PlanarVectorField} {F : (ℝ → ℝ) → ℝ → ℝ → ℝ} {c : ℝ}
    (hξ : ∀ s w, X.xi s w = 0) (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hinv : ∀ {q : DelayJet}, q.2.2.2.2.1 ≠ 0 → q.2.2.2.2.2 ≠ 0 →
      X.delayLagInvarianceExpr rationalDelayLag q = 0)
    (hF : ∀ w τ s, deriv w s ≠ 0 → deriv w (s - τ) ≠ 0 →
      delayDiffTerm X rationalDelayLag τ w s = c * F w s (s - τ)) {u : ℝ → ℝ} {τ : ℝ} :
    (∀ t, deriv u (t - τ) ≠ 0 → deriv u t ≠ 0 → deriv u (t + τ) ≠ 0 →
      delayNoetherCharge X rationalDelayLag τ u t = -X.eta t (u t) * rationalMomMag u τ t) ∧
    (ContDiff ℝ 2 u → ∀ t, deriv u (t - τ) ≠ 0 → deriv u t ≠ 0 → deriv u (t + τ) ≠ 0 →
      X.eta t (u t) ≠ 0 → F u t (t - τ) = F u (t + τ) t →
      (deriv (fun s ↦ X.eta s (u s) * rationalMomMag u τ s) t = 0 ↔
        elsgoltsCurve rationalDelayLag τ u t = 0)) ∧ (∀ {S : Set ℝ}, Convex ℝ S → ContDiff ℝ 2 u →
      (∀ t ∈ S, deriv u (t - τ) ≠ 0 ∧ deriv u t ≠ 0 ∧ deriv u (t + τ) ≠ 0) →
      (∀ t ∈ S, elsgoltsCurve rationalDelayLag τ u t = 0) →
      (∀ t ∈ S, F u t (t - τ) = F u (t + τ) t) →
      ∃ A₀ : ℝ, ∀ t ∈ S, X.eta t (u t) * rationalMomMag u τ t = A₀) := by
  have hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) := by
    simpa [hξ] using (contDiff_const : ContDiff ℝ 1 fun _ : ℝ × ℝ ↦ (0 : ℝ))
  have hd_eq {t : ℝ} (hvm : deriv u (t - τ) ≠ 0) (hv : deriv u t ≠ 0) (hvp : deriv u (t + τ) ≠ 0)
      (hFt : F u t (t - τ) = F u (t + τ) t) :
      delayDiffTerm X rationalDelayLag τ u t = delayDiffTerm X rationalDelayLag τ u (t + τ) := by
    rw [hF u τ t hv hvm, hF u τ (t + τ) hvp (by simpa using hv), add_sub_cancel_right, hFt]
  have hQ {t : ℝ} (hvm : deriv u (t - τ) ≠ 0) (hv : deriv u t ≠ 0) (hvp : deriv u (t + τ) ≠ 0) :
      delayNoetherCharge X rationalDelayLag τ u t = -X.eta t (u t) * rationalMomMag u τ t := by
    rw [delayNoetherCharge_def, delayMomentumSum_rationalDelayLag hvm hv hvp, hξ]; ring
  refine ⟨fun _ ↦ hQ, fun hu t hvm hv hvp heta_ne hFt ↦ ?_, fun {S} hS hu hne hels hFt ↦ ?_⟩
  · have hc_d := (contDiff_deriv_of_two hu).continuous
    have hev : delayNoetherCharge X rationalDelayLag τ u =ᶠ[𝓝 t]
        -(fun s ↦ X.eta s (u s) * rationalMomMag u τ s) :=
      (nhds_three_ne hc_d.continuousAt hc_d.continuousAt hc_d.continuousAt hvm hv hvp).mono
        fun s ⟨h1, h2, h3⟩ ↦ by change _ = -(X.eta s (u s) * _); rw [hQ h1 h2 h3]; ring
    have hid := noether_operator_identity_curve X (contDiffAt_rat_jet hv hvm)
      (contDiffAt_rat_jet_shift hvp hv) hu hxi heta
    rw [show X.delayLagInvarianceExpr rationalDelayLag (delayJet1 u τ t) = 0 by
      rw [delayJet1_def]; exact hinv hv hvm, localExtremalCurve_def, hξ, zero_mul, zero_add,
      hev.deriv_eq, deriv.neg, shiftPlus_def, ← hd_eq hvm hv hvp hFt, sub_self, add_zero] at hid
    have hb : X.eta t (u t) * elsgoltsCurve rationalDelayLag τ u t =
        deriv (fun s ↦ X.eta s (u s) * rationalMomMag u τ s) t := by linarith
    exact ⟨fun h0 ↦ (mul_eq_zero.mp (hb.trans h0)).resolve_left heta_ne,
      fun he0 ↦ by rw [← hb, he0, mul_zero]⟩
  · obtain ⟨B₀, hB₀⟩ := delay_noether_const_on_at (X := X) hS
      (fun t ht ↦ contDiffAt_rat_jet (hne t ht).2.1 (hne t ht).1)
      (fun t ht ↦ contDiffAt_rat_jet_shift (hne t ht).2.2 (hne t ht).2.1)
      hu hxi heta (fun t ht ↦ by rw [delayJet1_def]; exact hinv (hne t ht).2.1 (hne t ht).1)
      (fun t ht ↦ by simp [localExtremalCurve_def, hξ, hels t ht]) fun t ht ↦ by
        rw [← delayDiffTerm_shift_eq]
        exact hd_eq (hne t ht).1 (hne t ht).2.1 (hne t ht).2.2 (hFt t ht)
    exact ⟨-B₀, fun t ht ↦ by linarith [hB₀ t ht, hQ (hne t ht).1 (hne t ht).2.1 (hne t ht).2.2]⟩
/-- Positive-velocity smooth solution witness: `Real.exp` solves `elsgoltsCurve = 0` everywhere. -/
theorem elsgoltsCurve_rationalDelayLag_exp :
    ContDiff ℝ ⊤ Real.exp ∧ (∀ s : ℝ, 0 < deriv Real.exp s) ∧
      ∀ τ t : ℝ, elsgoltsCurve rationalDelayLag τ Real.exp t = 0 := by
  refine ⟨Real.contDiff_exp, fun s ↦ by rw [Real.deriv_exp]; exact Real.exp_pos s, fun τ t ↦ ?_⟩
  have hne (s : ℝ) : deriv Real.exp s ≠ 0 := by rw [Real.deriv_exp]; exact (Real.exp_pos s).ne'
  rw [elsgoltsCurve_rationalDelayLag (Real.contDiff_exp.of_le le_top)
      (hne (t - τ)) (hne t) (hne (t + τ)), (hasDerivAt_rationalMomMag_exp τ t).deriv,
    Real.deriv_exp, Real.exp_sub, Real.exp_add, Real.exp_neg, Real.exp_neg]
  field_simp [(Real.exp_pos t).ne', (Real.exp_pos τ).ne']; ring
/-- State-translation (`∂_u`) Noether reduction for `rationalDelayLag`. -/
theorem rationalDode_case1_stateTrans {u : ℝ → ℝ} {τ : ℝ} :
    (∀ t, deriv u t ≠ 0 → deriv u (t - τ) ≠ 0 →
      delayDiffTerm PlanarVectorField.stateTrans rationalDelayLag τ u t =
        -2 * (u t - u (t - τ)) / (deriv u t * deriv u (t - τ))) ∧
    (ContDiff ℝ 2 u → ∀ t, deriv u (t - τ) ≠ 0 → deriv u t ≠ 0 → deriv u (t + τ) ≠ 0 →
      (u t - u (t - τ)) / (deriv u t * deriv u (t - τ)) =
        (u (t + τ) - u t) / (deriv u t * deriv u (t + τ)) →
      (deriv (rationalMomMag u τ) t = 0 ↔ elsgoltsCurve rationalDelayLag τ u t = 0)) ∧
    (∀ {S : Set ℝ}, Convex ℝ S → ContDiff ℝ 2 u →
      (∀ t ∈ S, deriv u (t - τ) ≠ 0 ∧ deriv u t ≠ 0 ∧ deriv u (t + τ) ≠ 0) →
      (∀ t ∈ S, elsgoltsCurve rationalDelayLag τ u t = 0) →
      (∀ t ∈ S, (u t - u (t - τ)) / (deriv u t * deriv u (t - τ)) =
        (u (t + τ) - u t) / (deriv u t * deriv u (t + τ))) →
      ∃ A₀ : ℝ, ∀ t ∈ S, rationalMomMag u τ t = A₀) := by
  have hdt (w : ℝ → ℝ) (δ s : ℝ) (hv : deriv w s ≠ 0) (hvm : deriv w (s - δ) ≠ 0) :
      delayDiffTerm PlanarVectorField.stateTrans rationalDelayLag δ w s =
        -2 * (w s - w (s - δ)) / (deriv w s * deriv w (s - δ)) := by
    rw [diffTerm_vert_rat (fun _ _ ↦ rfl) hv hvm]; simp
  have hm := rat_vert_master (X := PlanarVectorField.stateTrans) (c := -2)
    (F := fun w a b ↦ (w a - w b) / (deriv w a * deriv w b)) (fun _ _ ↦ rfl) contDiff_const
    (fun hv hvm ↦ (delayLagInvarianceExpr_rationalDelayLag_generators hv hvm).1)
    (fun w δ s hv hvm ↦ by rw [hdt w δ s hv hvm]; ring) (u := u) (τ := τ)
  refine ⟨hdt u τ, fun hu t hvm hv hvp hF ↦ ?_, fun hS hu hne hels hF ↦ ?_⟩
  · simpa using hm.2.1 hu t hvm hv hvp one_ne_zero (by simpa [mul_comm] using hF)
  · simpa using hm.2.2 hS hu hne hels fun t ht ↦ by simpa [mul_comm] using hF t ht
/-- Unit-velocity linear solution witness `u = id` at `τ = 1` for `rationalDelayLag`. -/
theorem rationalDode_case1_id_witness : ContDiff ℝ ⊤ (id : ℝ → ℝ) ∧
    (∀ s : ℝ, deriv (id : ℝ → ℝ) s = 1) ∧ (∀ t : ℝ, elsgoltsCurve rationalDelayLag 1 id t = 0) ∧
    (∀ t : ℝ, rationalMomMag id 1 t = 2) := by
  have hid_d (s : ℝ) : deriv (id : ℝ → ℝ) s = 1 := (hasDerivAt_id s).deriv
  have hrm (s : ℝ) : rationalMomMag id 1 s = 2 := by
    rw [rationalMomMag_def, hid_d, hid_d, hid_d]; simp; norm_num
  refine ⟨contDiff_id, hid_d, fun t ↦ ?_, hrm⟩
  rw [elsgoltsCurve_rationalDelayLag (contDiff_id.of_le le_top) (by rw [hid_d]; norm_num)
    (by rw [hid_d]; norm_num) (by rw [hid_d]; norm_num), funext hrm, deriv_const, hid_d, hid_d,
    hid_d]; simp
/-- State-scaling (`u ∂_u`) Noether reduction for `rationalDelayLag`. -/
theorem rationalDode_case2_stateScale {u : ℝ → ℝ} {τ : ℝ} :
    (∀ t, deriv u t ≠ 0 → deriv u (t - τ) ≠ 0 →
      delayDiffTerm PlanarVectorField.stateScale rationalDelayLag τ u t =
        -(u (t - τ) * (2 * (u t - u (t - τ)) / (deriv u t * deriv u (t - τ))) +
          (u t - u (t - τ)) ^ 2 / (deriv u t * deriv u (t - τ))) ∧
      delayDiffTerm PlanarVectorField.stateScale rationalDelayLag τ u t =
        -(u t ^ 2 - u (t - τ) ^ 2) / (deriv u t * deriv u (t - τ))) ∧
    (∀ t, deriv u (t - τ) ≠ 0 → deriv u t ≠ 0 → deriv u (t + τ) ≠ 0 →
      delayNoetherCharge PlanarVectorField.stateScale rationalDelayLag τ u t =
        -u t * rationalMomMag u τ t) ∧
    (ContDiff ℝ 2 u → ∀ t, deriv u (t - τ) ≠ 0 → deriv u t ≠ 0 → deriv u (t + τ) ≠ 0 → u t ≠ 0 →
      (u t ^ 2 - u (t - τ) ^ 2) / (deriv u t * deriv u (t - τ)) =
        (u (t + τ) ^ 2 - u t ^ 2) / (deriv u (t + τ) * deriv u t) →
      (deriv (fun s ↦ u s * rationalMomMag u τ s) t = 0 ↔
        elsgoltsCurve rationalDelayLag τ u t = 0)) ∧ (∀ {S : Set ℝ}, Convex ℝ S → ContDiff ℝ 2 u →
      (∀ t ∈ S, deriv u (t - τ) ≠ 0 ∧ deriv u t ≠ 0 ∧ deriv u (t + τ) ≠ 0) →
      (∀ t ∈ S, elsgoltsCurve rationalDelayLag τ u t = 0) →
      (∀ t ∈ S, (u t ^ 2 - u (t - τ) ^ 2) / (deriv u t * deriv u (t - τ)) =
        (u (t + τ) ^ 2 - u t ^ 2) / (deriv u (t + τ) * deriv u t)) →
      ∃ A₀ : ℝ, ∀ t ∈ S, u t * rationalMomMag u τ t = A₀) := by
  have hdt2 (w : ℝ → ℝ) (δ s : ℝ) (hv : deriv w s ≠ 0) (hvm : deriv w (s - δ) ≠ 0) :
      delayDiffTerm PlanarVectorField.stateScale rationalDelayLag δ w s =
        -(w s ^ 2 - w (s - δ) ^ 2) / (deriv w s * deriv w (s - δ)) := by
    rw [diffTerm_vert_rat (fun _ _ ↦ rfl) hv hvm]; simp; field_simp [hv, hvm]; ring
  have hm := rat_vert_master (X := PlanarVectorField.stateScale) (c := -1)
    (F := fun w a b ↦ (w a ^ 2 - w b ^ 2) / (deriv w a * deriv w b)) (fun _ _ ↦ rfl) contDiff_snd
    (fun hv hvm ↦ (delayLagInvarianceExpr_rationalDelayLag_generators hv hvm).2.1)
    (fun w δ s hv hvm ↦ by rw [hdt2 w δ s hv hvm]; ring) (u := u) (τ := τ)
  exact ⟨fun t hv hvm ↦ ⟨by rw [hdt2 u τ t hv hvm]; field_simp [hv, hvm]; ring,
    hdt2 u τ t hv hvm⟩, hm.1, hm.2.1, hm.2.2⟩
/-- Discrepancy at `t = 0`, `τ = 1` on `u(s) = 2 s` for the `stateScale` flux denominator. -/
theorem rationalDode_case2_flux_denom_ne : let u : ℝ → ℝ := fun s ↦ 2 * s;
    -delayDiffTerm PlanarVectorField.stateScale rationalDelayLag 1 u 0 = -1 ∧
      u (0 - 1) * (2 * (u 0 - u (0 - 1)) / (deriv u 0 ^ 2 * deriv u (0 - 1))) +
        (u 0 - u (0 - 1)) ^ 2 / (deriv u 0 * deriv u (0 - 1)) = 0 := by
  intro u; have hdu (s : ℝ) : deriv u s = 2 :=
    (((hasDerivAt_id s).const_mul 2).congr_deriv (mul_one 2)).deriv
  rw [(rationalDode_case2_stateScale.1 0 (by rw [hdu]; norm_num) (by rw [hdu]; norm_num)).2,
    hdu 0, hdu (0 - 1)]; dsimp [u]; norm_num
/-- Non-constancy of `rationalMomMag Real.exp 1` despite `Real.exp` solving `elsgoltsCurve = 0` and
both difference relations while `exp t * rationalMomMag Real.exp 1 t` is constant. -/
theorem exists_rationalDode_case2_printed_false : ContDiff ℝ ⊤ Real.exp ∧
    (∀ s : ℝ, 0 < deriv Real.exp s) ∧ (∀ t : ℝ, elsgoltsCurve rationalDelayLag 1 Real.exp t = 0) ∧
    (∀ t : ℝ, (Real.exp t ^ 2 - Real.exp (t - 1) ^ 2) /
        (deriv Real.exp t * deriv Real.exp (t - 1)) =
      (Real.exp (t + 1) ^ 2 - Real.exp t ^ 2) / (deriv Real.exp (t + 1) * deriv Real.exp t)) ∧
    (∀ t : ℝ, Real.exp (t - 1) * (2 * (Real.exp t - Real.exp (t - 1)) /
        (deriv Real.exp t ^ 2 * deriv Real.exp (t - 1))) +
        (Real.exp t - Real.exp (t - 1)) ^ 2 / (deriv Real.exp t * deriv Real.exp (t - 1)) =
      Real.exp t * (2 * (Real.exp (t + 1) - Real.exp t) /
        (deriv Real.exp t ^ 2 * deriv Real.exp (t + 1))) +
        (Real.exp (t + 1) - Real.exp t) ^ 2 / (deriv Real.exp t * deriv Real.exp (t + 1))) ∧
    (∀ t : ℝ, Real.exp t * rationalMomMag Real.exp 1 t =
      2 * (Real.exp 1 - 1) * (1 - Real.exp (-1))) ∧ deriv (rationalMomMag Real.exp 1) 0 ≠ 0 := by
  have hd0 : deriv (rationalMomMag Real.exp 1) 0 = -2 * (Real.exp 1 - 1) * (1 - Real.exp (-1)) := by
    simpa using (hasDerivAt_rationalMomMag_exp 1 0).deriv
  refine ⟨Real.contDiff_exp, elsgoltsCurve_rationalDelayLag_exp.2.1,
    elsgoltsCurve_rationalDelayLag_exp.2.2 1, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
    by rw [hd0]; nlinarith [Real.one_lt_exp_iff.mpr zero_lt_one,
      Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]⟩
  · rw [Real.deriv_exp, Real.exp_sub, Real.exp_add]
    field_simp [(Real.exp_pos t).ne', (Real.exp_pos 1).ne']
  · rw [Real.deriv_exp, Real.exp_sub, Real.exp_add]
    field_simp [(Real.exp_pos t).ne', (Real.exp_pos 1).ne']
  · rw [rationalMomMag_exp, Real.exp_neg t]; field_simp [(Real.exp_pos t).ne']
/-- Quadratic state-symmetry (`u² ∂_u`) Noether reduction for `rationalDelayLag`. -/
theorem rationalDode_case3_quadState {u : ℝ → ℝ} {τ : ℝ} :
    (∀ t, deriv u t ≠ 0 → deriv u (t - τ) ≠ 0 →
      delayDiffTerm quadStateGen rationalDelayLag τ u t =
        -2 * u t * u (t - τ) * (u t - u (t - τ)) / (deriv u t * deriv u (t - τ))) ∧
    (∀ t, deriv u (t - τ) ≠ 0 → deriv u t ≠ 0 → deriv u (t + τ) ≠ 0 →
      delayNoetherCharge quadStateGen rationalDelayLag τ u t = -u t ^ 2 * rationalMomMag u τ t) ∧
    (ContDiff ℝ 2 u → ∀ t, deriv u (t - τ) ≠ 0 → deriv u t ≠ 0 → deriv u (t + τ) ≠ 0 → u t ≠ 0 →
      u t * u (t - τ) * (u t - u (t - τ)) / (deriv u t * deriv u (t - τ)) =
        u (t + τ) * u t * (u (t + τ) - u t) / (deriv u (t + τ) * deriv u t) →
      (deriv (fun s ↦ u s ^ 2 * rationalMomMag u τ s) t = 0 ↔
        elsgoltsCurve rationalDelayLag τ u t = 0)) ∧ (∀ {S : Set ℝ}, Convex ℝ S → ContDiff ℝ 2 u →
      (∀ t ∈ S, deriv u (t - τ) ≠ 0 ∧ deriv u t ≠ 0 ∧ deriv u (t + τ) ≠ 0) →
      (∀ t ∈ S, elsgoltsCurve rationalDelayLag τ u t = 0) →
      (∀ t ∈ S, u t * u (t - τ) * (u t - u (t - τ)) / (deriv u t * deriv u (t - τ)) =
        u (t + τ) * u t * (u (t + τ) - u t) / (deriv u (t + τ) * deriv u t)) →
      ∃ A₀ : ℝ, ∀ t ∈ S, u t ^ 2 * rationalMomMag u τ t = A₀) := by
  have hdt (w : ℝ → ℝ) (δ s : ℝ) (hv : deriv w s ≠ 0) (hvm : deriv w (s - δ) ≠ 0) :
      delayDiffTerm quadStateGen rationalDelayLag δ w s =
        -2 * w s * w (s - δ) * (w s - w (s - δ)) / (deriv w s * deriv w (s - δ)) := by
    rw [diffTerm_vert_rat (fun _ _ ↦ by simp) hv hvm, prolong1_quadStateGen_eq]
    simp only [quadStateGen_eta]; field_simp [hv, hvm]; ring
  have hm := rat_vert_master (X := quadStateGen) (c := -2)
    (F := fun w a b ↦ w a * w b * (w a - w b) / (deriv w a * deriv w b)) (fun _ _ ↦ by simp)
    (by simp only [quadStateGen_eta]; exact contDiff_snd.pow 2)
    (fun hv hvm ↦ (delayLagInvarianceExpr_rationalDelayLag_generators hv hvm).2.2.1)
    (fun w δ s hv hvm ↦ by rw [hdt w δ s hv hvm]; ring) (u := u) (τ := τ)
  exact ⟨hdt u τ, hm.1,
    fun hu t hvm hv hvp hut hF ↦ hm.2.1 hu t hvm hv hvp (pow_ne_zero 2 hut) hF, hm.2.2⟩
/-- Failure of `(u⁻)² (u - u⁻) / u̇⁻ + u⁻ (u - u⁻) / u̇⁻ = u² (u⁺ - u) / u̇ + u (u⁺ - u) / u̇` at
`t = 2` on `u(s) = s⁻¹`, `τ = 1`, where `elsgoltsCurve = 0` and `(1 - S₊) delayDiffTerm = 0`. -/
theorem exists_rationalDode_case3_printedDiff_false : let u : ℝ → ℝ := fun s ↦ s⁻¹;
    (∀ s > (0 : ℝ), ContDiffAt ℝ ⊤ u s ∧ deriv u s < 0) ∧
      (∀ t ∈ Ioi (1 : ℝ), elsgoltsCurve rationalDelayLag 1 u t = 0 ∧
        delayDiffTerm quadStateGen rationalDelayLag 1 u t =
          shiftPlus 1 (delayDiffTerm quadStateGen rationalDelayLag 1 u) t ∧
        deriv (fun s ↦ u s ^ 2 * rationalMomMag u 1 s) t = 0) ∧
      u (2 - 1) ^ 2 * (u 2 - u (2 - 1)) / deriv u (2 - 1) +
        u (2 - 1) * (u 2 - u (2 - 1)) / deriv u (2 - 1) = 1 ∧
      u 2 ^ 2 * (u (2 + 1) - u 2) / deriv u 2 + u 2 * (u (2 + 1) - u 2) / deriv u 2 = 1 / 2 := by
  intro u; have hdu (s : ℝ) (hs : s ≠ 0) : deriv u s = -(s ^ 2)⁻¹ := (hasDerivAt_inv hs).deriv
  have hdu_ne (s : ℝ) (hs : 0 < s) : deriv u s ≠ 0 := by
    rw [hdu s hs.ne']; exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hs.ne'))
  have hdu_cont (s : ℝ) (hs : 0 < s) : ContinuousAt (deriv u) s := by
    have hev : deriv u =ᶠ[𝓝 s] fun r ↦ -(r ^ 2)⁻¹ :=
      (eventually_gt_nhds hs).mono fun r hr ↦ hdu r hr.ne'
    exact ContinuousAt.congr ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hs.ne')).neg hev.symm
  have hrm (s : ℝ) (hs : s ∈ Ioi (1 : ℝ)) : rationalMomMag u 1 s = -2 * s ^ 2 := by
    have hs0 := lt_trans zero_lt_one hs; have hsm := sub_pos.mpr hs
    have hsp : 0 < s + 1 := by linarith
    rw [rationalMomMag_def, hdu s hs0.ne', hdu (s - 1) hsm.ne', hdu (s + 1) hsp.ne']
    dsimp [u]; field_simp [hs0.ne', hsm.ne', hsp.ne']; ring
  refine ⟨fun s hs ↦ ⟨contDiffAt_id.inv hs.ne', by
    rw [hdu s hs.ne']; exact neg_neg_of_pos (inv_pos.mpr (pow_pos hs 2))⟩, fun t ht ↦ ?_,
    by rw [hdu (2 - 1) (by norm_num)]; dsimp [u]; norm_num,
    by rw [hdu 2 (by norm_num)]; dsimp [u]; norm_num⟩
  have ht0 := lt_trans zero_lt_one ht; have htm := sub_pos.mpr ht
  have htp : 0 < t + 1 := by linarith
  have hev_rm : rationalMomMag u 1 =ᶠ[𝓝 t] fun s ↦ -2 * s ^ 2 := (eventually_gt_nhds ht).mono hrm
  have hd_rm : deriv (rationalMomMag u 1) t = -4 * t := by rw [hev_rm.deriv_eq]; exact
    ((((hasDerivAt_id t).pow 2).const_mul (-2)).congr_deriv (by norm_num; ring)).deriv
  have hev_c : (fun s ↦ u s ^ 2 * rationalMomMag u 1 s) =ᶠ[𝓝 t] fun _ ↦ -2 :=
    (eventually_gt_nhds ht).mono fun s hs ↦ by
      change u s ^ 2 * rationalMomMag u 1 s = -2; rw [hrm s hs]; dsimp [u]
      field_simp [(lt_trans zero_lt_one hs).ne']
  refine ⟨?_, ?_, by rw [hev_c.deriv_eq, deriv_const]⟩
  · rw [elsgoltsCurve_rat_of_contAt (hdu_cont (t - 1) htm) (hdu_cont t ht0) (hdu_cont (t + 1) htp)
      (hdu_ne (t - 1) htm) (hdu_ne t ht0) (hdu_ne (t + 1) htp), hd_rm, hdu (t - 1) htm.ne',
      hdu t ht0.ne', hdu (t + 1) htp.ne']; dsimp [u]; field_simp [ht0.ne', htm.ne', htp.ne']; ring
  · rw [shiftPlus_def, rationalDode_case3_quadState.1 t (hdu_ne t ht0) (hdu_ne (t - 1) htm),
      rationalDode_case3_quadState.1 (t + 1) (hdu_ne (t + 1) htp) (by simpa using hdu_ne t ht0),
      add_sub_cancel_right, hdu (t - 1) htm.ne', hdu t ht0.ne', hdu (t + 1) htp.ne']
    dsimp [u]; field_simp [ht0.ne', htm.ne', htp.ne']; ring
/-- Time-translation (`∂_t`) horizontal extremal equation and Noether integral. -/
theorem rationalDode_case4_paramTrans {u : ℝ → ℝ} {τ : ℝ} :
    (∀ t, delayDiffTerm PlanarVectorField.paramTrans rationalDelayLag τ u t = 0) ∧
    (∀ t, deriv u (t - τ) ≠ 0 → deriv u t ≠ 0 → deriv u (t + τ) ≠ 0 →
      delayNoetherCharge PlanarVectorField.paramTrans rationalDelayLag τ u t =
        2 * (u t - u (t - τ)) ^ 2 / (deriv u t * deriv u (t - τ)) +
          (u (t + τ) - u t) ^ 2 / (deriv u t * deriv u (t + τ))) ∧
    (ContDiff ℝ 2 u → ∀ t, deriv u (t - τ) ≠ 0 → deriv u t ≠ 0 → deriv u (t + τ) ≠ 0 →
      horizCurve rationalDelayLag τ u t =
        -deriv (delayNoetherCharge PlanarVectorField.paramTrans rationalDelayLag τ u) t ∧
      (horizCurve rationalDelayLag τ u t = 0 ↔
        deriv (delayNoetherCharge PlanarVectorField.paramTrans rationalDelayLag τ u) t = 0)) ∧
    (∀ {S : Set ℝ}, Convex ℝ S → ContDiff ℝ 2 u →
      (∀ t ∈ S, deriv u (t - τ) ≠ 0 ∧ deriv u t ≠ 0 ∧ deriv u (t + τ) ≠ 0) →
      (∀ t ∈ S, horizCurve rationalDelayLag τ u t = 0) →
      ∃ A₀ : ℝ, ∀ t ∈ S, 2 * (u t - u (t - τ)) ^ 2 / (deriv u t * deriv u (t - τ)) +
        (u (t + τ) - u t) ^ 2 / (deriv u t * deriv u (t + τ)) = A₀) := by
  have hdt (s : ℝ) : delayDiffTerm PlanarVectorField.paramTrans rationalDelayLag τ u s = 0 := by
    simp [delayDiffTerm_def, lagPartialTm_rat]
  have hQ {t : ℝ} (hvm : deriv u (t - τ) ≠ 0) (hv : deriv u t ≠ 0) (hvp : deriv u (t + τ) ≠ 0) :
      delayNoetherCharge PlanarVectorField.paramTrans rationalDelayLag τ u t =
        2 * (u t - u (t - τ)) ^ 2 / (deriv u t * deriv u (t - τ)) +
          (u (t + τ) - u t) ^ 2 / (deriv u t * deriv u (t + τ)) := by
    rw [delayNoetherCharge_def, delayMomentumSum_rationalDelayLag hvm hv hvp,
      rationalMomMag_def, delayJet1_def, rationalDelayLag_def]
    simp only [PlanarVectorField.paramTrans_xi, PlanarVectorField.paramTrans_eta]
    field_simp [hvm, hv, hvp]; ring
  refine ⟨hdt, fun _ ↦ hQ, fun hu t hvm hv hvp ↦ (and_iff_left_of_imp fun h ↦ by
    rw [h, neg_eq_zero]).mpr ?_, fun {S} hS hu hne hh ↦ ?_⟩
  · have hid := noether_operator_identity_curve PlanarVectorField.paramTrans
      (contDiffAt_rat_jet hv hvm) (contDiffAt_rat_jet_shift hvp hv) hu contDiff_const contDiff_const
    rw [show PlanarVectorField.paramTrans.delayLagInvarianceExpr rationalDelayLag
      (delayJet1 u τ t) = 0 by rw [delayJet1_def]; exact
        (delayLagInvarianceExpr_rationalDelayLag_generators hv hvm).2.2.2,
      localExtremalCurve_def, shiftPlus_def, hdt, hdt] at hid
    simp only [PlanarVectorField.paramTrans_xi, PlanarVectorField.paramTrans_eta, one_mul,
      zero_mul, add_zero, sub_self] at hid; linarith
  · obtain ⟨A₀, hA₀⟩ := delay_noether_const_on_at (X := PlanarVectorField.paramTrans) hS
      (fun t ht ↦ contDiffAt_rat_jet (hne t ht).2.1 (hne t ht).1)
      (fun t ht ↦ contDiffAt_rat_jet_shift (hne t ht).2.2 (hne t ht).2.1) hu contDiff_const
      contDiff_const (fun t ht ↦ by rw [delayJet1_def]; exact
        (delayLagInvarianceExpr_rationalDelayLag_generators (hne t ht).2.1 (hne t ht).1).2.2.2)
      (fun t ht ↦ by simp [localExtremalCurve_def, hh t ht])
      (fun t _ ↦ by rw [← delayDiffTerm_shift_eq, hdt, hdt])
    exact ⟨A₀, fun t ht ↦ (hQ (hne t ht).1 (hne t ht).2.1 (hne t ht).2.2).symm.trans (hA₀ t ht)⟩
/-- Non-constancy of `2 (u - u⁻)² / (u̇ u̇⁻) + (u⁺ - u) / (u̇ u̇⁺)` on `u = exp`, `τ = 1`. -/
theorem exists_rationalDode_case4_printed_false :
    let I_pr : ℝ → ℝ := fun s ↦ 2 * (Real.exp s - Real.exp (s - 1)) ^ 2 /
      (deriv Real.exp s * deriv Real.exp (s - 1)) +
      (Real.exp (s + 1) - Real.exp s) / (deriv Real.exp s * deriv Real.exp (s + 1));
    ContDiff ℝ ⊤ Real.exp ∧ (∀ s : ℝ, 0 < deriv Real.exp s) ∧
      (∀ t : ℝ, delayNoetherCharge PlanarVectorField.paramTrans rationalDelayLag 1 Real.exp t =
        3 * Real.exp 1 * (1 - Real.exp (-1)) ^ 2) ∧
      (∀ t : ℝ, horizCurve rationalDelayLag 1 Real.exp t = 0) ∧
      deriv I_pr 0 = -(1 - Real.exp (-1)) ∧ deriv I_pr 0 ≠ 0 := by
  intro I_pr; have hne (s : ℝ) : deriv Real.exp s ≠ 0 := by
    rw [Real.deriv_exp]; exact (Real.exp_pos s).ne'
  have hQ (s : ℝ) : delayNoetherCharge PlanarVectorField.paramTrans rationalDelayLag 1 Real.exp s =
      3 * Real.exp 1 * (1 - Real.exp (-1)) ^ 2 := by
    rw [rationalDode_case4_paramTrans.2.1 s (hne (s - 1)) (hne s) (hne (s + 1)),
      Real.deriv_exp, Real.exp_sub, Real.exp_add, Real.exp_neg]
    field_simp [(Real.exp_pos s).ne', (Real.exp_pos 1).ne']; ring
  have hpr : I_pr = fun s ↦ 2 * Real.exp 1 * (1 - Real.exp (-1)) ^ 2 +
      (1 - Real.exp (-1)) * Real.exp (-s) := by
    ext s; dsimp [I_pr]; rw [Real.deriv_exp, Real.exp_sub, Real.exp_add, Real.exp_neg, Real.exp_neg]
    field_simp [(Real.exp_pos s).ne', (Real.exp_pos 1).ne']
  have hd : deriv I_pr 0 = -(1 - Real.exp (-1)) := by
    rw [hpr]; have he0 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-1) 0 :=
      (hasDerivAt_id (0 : ℝ)).neg.exp.congr_deriv (by simp)
    exact (((he0.const_mul (1 - Real.exp (-1))).const_add _).congr_deriv (by ring)).deriv
  refine ⟨Real.contDiff_exp, elsgoltsCurve_rationalDelayLag_exp.2.1, hQ, fun t ↦ ?_, hd,
    by rw [hd]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]⟩
  rw [(rationalDode_case4_paramTrans.2.2.1 (Real.contDiff_exp.of_le le_top) t
    (hne (t - 1)) (hne t) (hne (t + 1))).1, funext hQ, deriv_const, neg_zero]
end Papers.arxiv_2302_05589
