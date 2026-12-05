module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregorio García-Valladares, Carlos A.
   Plata, Antonio Prados, Alessandro Manacorda, "Optimal resetting strategies for search
   processes in heterogeneous environments", arXiv:2305.14245 (v2),
   https://arxiv.org/abs/2305.14245v2, DOI: https://doi.org/10.1088/1367-2630/ad06da. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14245.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Non-Equilibrium Stationary State and Spatial Moment Generating Function

Formalization of Section 2 and Appendix B of García-Valladares et al. (`arXiv:2305.14245v2`),
establishing the normalization, regularity, piecewise Fokker-Planck equation, and probability
flux balance of the non-equilibrium stationary state $P_s(x)$, as well as the solution of the
Appendix B boundary-value problem and $C^1$ matching for the quenched spatial moment generating
function $\phi_+(s \mid x_0)$.

## Source correspondence

- `draft-njp-3.tex` (`arXiv:2305.14245v2`), Section 2 (eqs.
  `eq:r-piece`–`eq:sol_P_s`), Section 3 (eqs. `eq:GMF`, `eq:GMF-sol`, `eq:zeta`), and Appendix B
  (`ap:Lap-sol`, eqs. `eq:ap-bc-FPT1`–`eq:ap-sol-GMF3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_14245

open Filter MeasureTheory Set Topology

/-! ### Section 2: Non-Equilibrium Stationary State -/

/-- The non-equilibrium stationary density $P_s(x)$ is everywhere non-negative for
$\alpha_+, \alpha_- > 0$. -/
theorem stationaryState_nonneg {αPlus αMinus xr x : ℝ}
    (hαPlus : 0 < αPlus) (hαMinus : 0 < αMinus) :
    0 ≤ stationaryState αPlus αMinus xr x := by
  by_cases hx : xr ≤ x
  · rw [stationaryState_of_ge hx]; positivity
  · rw [stationaryState_of_lt (not_le.mp hx)]; positivity

/-- The stationary density $P_s(x)$ is globally continuous on $\mathbb{R}$. -/
theorem stationaryState_continuous {αPlus αMinus xr : ℝ} :
    Continuous (stationaryState αPlus αMinus xr) := by
  have h1 : Continuous fun x : ℝ ↦
      (αPlus * αMinus / (αPlus + αMinus)) * Real.exp (-αPlus * (x - xr)) := by fun_prop
  have h2 : Continuous fun x : ℝ ↦
      (αPlus * αMinus / (αPlus + αMinus)) * Real.exp (αMinus * (x - xr)) := by fun_prop
  have hp : Continuous fun x : ℝ ↦
      if xr ≤ x then (αPlus * αMinus / (αPlus + αMinus)) * Real.exp (-αPlus * (x - xr))
      else (αPlus * αMinus / (αPlus + αMinus)) * Real.exp (αMinus * (x - xr)) := by
    refine Continuous.if (p := fun x : ℝ ↦ xr ≤ x) (fun x hx ↦ ?_) h1 h2
    change x ∈ frontier (Ici xr) at hx
    rw [frontier_Ici] at hx
    simp [mem_singleton_iff.mp hx]
  refine hp.congr fun x ↦ ?_
  by_cases hx : xr ≤ x
  · simp [hx]
  · simp [stationaryState_of_lt (not_le.mp hx), hx]

/-- Pointwise continuity of the stationary density $P_s$ at every $x \in \mathbb{R}$. -/
theorem stationaryState_continuousAt {αPlus αMinus xr x : ℝ} :
    ContinuousAt (stationaryState αPlus αMinus xr) x :=
  stationaryState_continuous.continuousAt

/-- First derivative of $P_s(x)$ on $(x_r, \infty)$: $P_s'(x) = -\alpha_+ P_s(x)$. -/
theorem hasDerivAt_stationaryState_of_gt {αPlus αMinus xr x : ℝ} (hx : xr < x) :
    HasDerivAt (stationaryState αPlus αMinus xr)
      (-αPlus * stationaryState αPlus αMinus xr x) x := by
  set c := αPlus * αMinus / (αPlus + αMinus)
  have hlin : HasDerivAt (fun y : ℝ ↦ -αPlus * (y - xr)) (-αPlus) x := by
    simpa using ((hasDerivAt_id x).sub_const xr).const_mul (-αPlus)
  have heq : stationaryState αPlus αMinus xr =ᶠ[𝓝 x]
      fun y ↦ c * Real.exp (-αPlus * (y - xr)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy; exact stationaryState_of_ge (le_of_lt hy)
  refine (((hlin.exp).const_mul c).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [stationaryState_of_ge hx.le]; dsimp only [c]; ring

/-- First derivative of $P_s(x)$ on $(-\infty, x_r)$: $P_s'(x) = \alpha_- P_s(x)$. -/
theorem hasDerivAt_stationaryState_of_lt {αPlus αMinus xr x : ℝ} (hx : x < xr) :
    HasDerivAt (stationaryState αPlus αMinus xr)
      (αMinus * stationaryState αPlus αMinus xr x) x := by
  set c := αPlus * αMinus / (αPlus + αMinus)
  have hlin : HasDerivAt (fun y : ℝ ↦ αMinus * (y - xr)) αMinus x := by
    simpa using ((hasDerivAt_id x).sub_const xr).const_mul αMinus
  have heq : stationaryState αPlus αMinus xr =ᶠ[𝓝 x]
      fun y ↦ c * Real.exp (αMinus * (y - xr)) := by
    filter_upwards [Iio_mem_nhds hx] with y hy; exact stationaryState_of_lt hy
  refine (((hlin.exp).const_mul c).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [stationaryState_of_lt hx]; dsimp only [c]; ring

/-- Second derivative of $P_s(x)$ on $(x_r, \infty)$: $P_s''(x) = \alpha_+^2 P_s(x)$. -/
theorem hasDerivAt_deriv_stationaryState_of_gt {αPlus αMinus xr x : ℝ} (hx : xr < x) :
    HasDerivAt (deriv (stationaryState αPlus αMinus xr))
      (αPlus ^ 2 * stationaryState αPlus αMinus xr x) x := by
  have heq : deriv (stationaryState αPlus αMinus xr) =ᶠ[𝓝 x]
      fun y ↦ -αPlus * stationaryState αPlus αMinus xr y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy; exact (hasDerivAt_stationaryState_of_gt hy).deriv
  refine ((hasDerivAt_stationaryState_of_gt hx).const_mul (-αPlus)).congr_of_eventuallyEq heq
    |>.congr_deriv (by ring)

/-- Second derivative of $P_s(x)$ on $(-\infty, x_r)$: $P_s''(x) = \alpha_-^2 P_s(x)$. -/
theorem hasDerivAt_deriv_stationaryState_of_lt {αPlus αMinus xr x : ℝ} (hx : x < xr) :
    HasDerivAt (deriv (stationaryState αPlus αMinus xr))
      (αMinus ^ 2 * stationaryState αPlus αMinus xr x) x := by
  have heq : deriv (stationaryState αPlus αMinus xr) =ᶠ[𝓝 x]
      fun y ↦ αMinus * stationaryState αPlus αMinus xr y := by
    filter_upwards [Iio_mem_nhds hx] with y hy; exact (hasDerivAt_stationaryState_of_lt hy).deriv
  refine ((hasDerivAt_stationaryState_of_lt hx).const_mul αMinus).congr_of_eventuallyEq heq
    |>.congr_deriv (by ring)

/-- Stationary Fokker-Planck equation on $(x_r, \infty)$ with $r_+ = D \alpha_+^2$. -/
theorem stationaryState_fokkerPlanck_of_gt {D αPlus αMinus xr x : ℝ} (hx : xr < x) :
    D * deriv (deriv (stationaryState αPlus αMinus xr)) x -
      (D * αPlus ^ 2) * stationaryState αPlus αMinus xr x = 0 := by
  rw [(hasDerivAt_deriv_stationaryState_of_gt hx).deriv]; ring

/-- Stationary Fokker-Planck equation on $(-\infty, x_r)$ with $r_- = D \alpha_-^2$. -/
theorem stationaryState_fokkerPlanck_of_lt {D αPlus αMinus xr x : ℝ} (hx : x < xr) :
    D * deriv (deriv (stationaryState αPlus αMinus xr)) x -
      (D * αMinus ^ 2) * stationaryState αPlus αMinus xr x = 0 := by
  rw [(hasDerivAt_deriv_stationaryState_of_lt hx).deriv]; ring

private lemma stationaryState_eq_left {αPlus αMinus xr x : ℝ} (hx : x ≤ xr) :
    stationaryState αPlus αMinus xr x =
      (αPlus * αMinus / (αPlus + αMinus)) * Real.exp (αMinus * (x - xr)) := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · exact stationaryState_of_lt hlt
  · simp

private lemma integrableOn_stationaryState_Iic {αPlus αMinus xr : ℝ} (hαMinus : 0 < αMinus) :
    IntegrableOn (stationaryState αPlus αMinus xr) (Iic xr) := by
  set c := αPlus * αMinus / (αPlus + αMinus)
  have hint : IntegrableOn (fun x : ℝ ↦ (c * Real.exp (-αMinus * xr)) * Real.exp (αMinus * x))
      (Iic xr) := (integrableOn_exp_mul_Iic hαMinus xr).const_mul _
  refine hint.congr_fun (fun x hx ↦ ?_) measurableSet_Iic
  rw [stationaryState_eq_left (mem_Iic.mp hx)]
  have h1 : Real.exp (αMinus * (x - xr)) = Real.exp (-αMinus * xr) * Real.exp (αMinus * x) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1]; ring

private lemma integrableOn_stationaryState_Ioi {αPlus αMinus xr : ℝ} (hαPlus : 0 < αPlus) :
    IntegrableOn (stationaryState αPlus αMinus xr) (Ioi xr) := by
  set c := αPlus * αMinus / (αPlus + αMinus)
  have hint : IntegrableOn (fun x : ℝ ↦ (c * Real.exp (αPlus * xr)) * Real.exp ((-αPlus) * x))
      (Ioi xr) := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hαPlus) xr).const_mul _
  refine hint.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  rw [stationaryState_of_ge (le_of_lt (mem_Ioi.mp hx))]
  have h1 : Real.exp (-αPlus * (x - xr)) = Real.exp (αPlus * xr) * Real.exp ((-αPlus) * x) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1]; ring

private lemma integral_stationaryState_Iic {αPlus αMinus xr : ℝ} (hαMinus : 0 < αMinus) :
    ∫ x in Iic xr, stationaryState αPlus αMinus xr x = αPlus / (αPlus + αMinus) := by
  set c := αPlus * αMinus / (αPlus + αMinus)
  have hanti : ∀ x ∈ Iic xr,
      HasDerivAt (fun y : ℝ ↦ (c / αMinus) * Real.exp (αMinus * (y - xr)))
        (c * Real.exp (αMinus * (x - xr))) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ ↦ αMinus * (y - xr)) αMinus x := by
      simpa using ((hasDerivAt_id x).sub_const xr).const_mul αMinus
    refine ((hlin.exp).const_mul (c / αMinus)).congr_deriv ?_; field_simp [hαMinus.ne']
  have htend : Tendsto (fun y : ℝ ↦ (c / αMinus) * Real.exp (αMinus * (y - xr))) atBot (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ αMinus * (y - xr)) atBot atBot :=
      Tendsto.const_mul_atBot hαMinus (tendsto_id.atBot_add tendsto_const_nhds)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (c / αMinus)
  have hint_exp : IntegrableOn (fun x : ℝ ↦ c * Real.exp (αMinus * (x - xr))) (Iic xr) :=
    (integrableOn_stationaryState_Iic hαMinus).congr_fun
      (fun x hx ↦ stationaryState_eq_left (mem_Iic.mp hx)) measurableSet_Iic
  have heq : ∫ x in Iic xr, stationaryState αPlus αMinus xr x =
      ∫ x in Iic xr, c * Real.exp (αMinus * (x - xr)) :=
    setIntegral_congr_fun measurableSet_Iic fun x hx ↦ stationaryState_eq_left (mem_Iic.mp hx)
  rw [heq, integral_Iic_of_hasDerivAt_of_tendsto' hanti hint_exp htend]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero, c]; field_simp [hαMinus.ne']

private lemma integral_stationaryState_Ioi {αPlus αMinus xr : ℝ} (hαPlus : 0 < αPlus) :
    ∫ x in Ioi xr, stationaryState αPlus αMinus xr x = αMinus / (αPlus + αMinus) := by
  set c := αPlus * αMinus / (αPlus + αMinus)
  have hanti : ∀ x ∈ Ici xr,
      HasDerivAt (fun y : ℝ ↦ -(c / αPlus) * Real.exp (-αPlus * (y - xr)))
        (c * Real.exp (-αPlus * (x - xr))) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ ↦ -αPlus * (y - xr)) (-αPlus) x := by
      simpa using ((hasDerivAt_id x).sub_const xr).const_mul (-αPlus)
    refine ((hlin.exp).const_mul (-(c / αPlus))).congr_deriv ?_; field_simp [hαPlus.ne']
  have htend : Tendsto (fun y : ℝ ↦ -(c / αPlus) * Real.exp (-αPlus * (y - xr))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ (-αPlus) * (y - xr)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hαPlus)
        (tendsto_id.atTop_add tendsto_const_nhds)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(c / αPlus))
  have hint_exp : IntegrableOn (fun x : ℝ ↦ c * Real.exp (-αPlus * (x - xr))) (Ioi xr) :=
    (integrableOn_stationaryState_Ioi hαPlus).congr_fun
      (fun x hx ↦ stationaryState_of_ge (le_of_lt (mem_Ioi.mp hx))) measurableSet_Ioi
  have heq : ∫ x in Ioi xr, stationaryState αPlus αMinus xr x =
      ∫ x in Ioi xr, c * Real.exp (-αPlus * (x - xr)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      stationaryState_of_ge (le_of_lt (mem_Ioi.mp hx))
  rw [heq, integral_Ioi_of_hasDerivAt_of_tendsto' hanti hint_exp htend]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg, c]
  field_simp [hαPlus.ne']

/-- Integrability of the stationary density $P_s(x)$ over $\mathbb{R}$. -/
theorem integrable_stationaryState {αPlus αMinus xr : ℝ}
    (hαPlus : 0 < αPlus) (hαMinus : 0 < αMinus) :
    Integrable (stationaryState αPlus αMinus xr) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact (integrableOn_stationaryState_Iic hαMinus).union (integrableOn_stationaryState_Ioi hαPlus)

/-- Unit probability normalization $\int_{-\infty}^{\infty} P_s(x)\,dx = 1$ for
$\alpha_+, \alpha_- > 0$. -/
theorem integral_stationaryState {αPlus αMinus xr : ℝ}
    (hαPlus : 0 < αPlus) (hαMinus : 0 < αMinus) :
    (∫ x : ℝ, stationaryState αPlus αMinus xr x) = 1 := by
  have hsplit := integral_add_compl (measurableSet_Iic (a := xr))
    (integrable_stationaryState (xr := xr) hαPlus hαMinus)
  rw [compl_Iic, integral_stationaryState_Iic hαMinus,
    integral_stationaryState_Ioi hαPlus] at hsplit
  have hsum : αPlus + αMinus ≠ 0 := by linarith
  rw [← hsplit]; field_simp [hsum]

/-- Probability current jump balance at the resetting position $x = x_r$:
$D\,[P_s'(x_r^+) - P_s'(x_r^-)] + \int_{-\infty}^{\infty} r(y) P_s(y)\,dy = 0$. -/
theorem stationaryState_jump_balance {D αPlus αMinus xr : ℝ}
    (hαPlus : 0 < αPlus) (hαMinus : 0 < αMinus) :
    D * (derivWithin (stationaryState αPlus αMinus xr) (Ioi xr) xr -
      derivWithin (stationaryState αPlus αMinus xr) (Iio xr) xr) +
      ∫ y : ℝ, resetRate (D * αPlus ^ 2) (D * αMinus ^ 2) xr y *
        stationaryState αPlus αMinus xr y = 0 := by
  set c := αPlus * αMinus / (αPlus + αMinus)
  have hdr : derivWithin (stationaryState αPlus αMinus xr) (Ioi xr) xr = -αPlus * c := by
    have hlin : HasDerivAt (fun y : ℝ ↦ -αPlus * (y - xr)) (-αPlus) xr := by
      simpa using ((hasDerivAt_id xr).sub_const xr).const_mul (-αPlus)
    have h1 : HasDerivAt (fun y : ℝ ↦ c * Real.exp (-αPlus * (y - xr))) (-αPlus * c) xr := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hlin.exp).const_mul c
    exact (h1.hasDerivWithinAt.congr (fun y hy ↦ stationaryState_of_ge (le_of_lt hy))
      (by simp [c])).derivWithin (uniqueDiffWithinAt_Ioi xr)
  have hdl : derivWithin (stationaryState αPlus αMinus xr) (Iio xr) xr = αMinus * c := by
    have hlin : HasDerivAt (fun y : ℝ ↦ αMinus * (y - xr)) αMinus xr := by
      simpa using ((hasDerivAt_id xr).sub_const xr).const_mul αMinus
    have h1 : HasDerivAt (fun y : ℝ ↦ c * Real.exp (αMinus * (y - xr))) (αMinus * c) xr := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hlin.exp).const_mul c
    exact (h1.hasDerivWithinAt.congr (fun y hy ↦ stationaryState_of_lt hy)
      (by simp [c])).derivWithin (uniqueDiffWithinAt_Iio xr)
  set g : ℝ → ℝ := fun y ↦
    resetRate (D * αPlus ^ 2) (D * αMinus ^ 2) xr y * stationaryState αPlus αMinus xr y
  have hgIio : IntegrableOn g (Iio xr) :=
    IntegrableOn.congr_fun
      (((integrableOn_stationaryState_Iic (αPlus := αPlus) hαMinus).mono_set
        Iio_subset_Iic_self).const_mul (D * αMinus ^ 2))
      (fun y hy ↦ by simp [g, resetRate_of_lt (mem_Iio.mp hy)]) measurableSet_Iio
  have hgIoi : IntegrableOn g (Ioi xr) :=
    IntegrableOn.congr_fun
      ((integrableOn_stationaryState_Ioi (αMinus := αMinus) hαPlus).const_mul (D * αPlus ^ 2))
      (fun y hy ↦ by simp [g, resetRate_of_gt (mem_Ioi.mp hy)]) measurableSet_Ioi
  have hIntIic : ∫ y in Iic xr, g y = D * αMinus * c := by
    rw [← setIntegral_congr_set Iio_ae_eq_Iic]
    have heq : ∫ y in Iio xr, g y =
        ∫ y in Iio xr, (D * αMinus ^ 2) * stationaryState αPlus αMinus xr y :=
      setIntegral_congr_fun measurableSet_Iio fun y hy ↦ by
        simp [g, resetRate_of_lt (mem_Iio.mp hy)]
    rw [heq, setIntegral_congr_set Iio_ae_eq_Iic, integral_const_mul,
      integral_stationaryState_Iic hαMinus]
    dsimp only [c]; field_simp [hαMinus.ne']
  have hIntIoi : ∫ y in Ioi xr, g y = D * αPlus * c := by
    have heq : ∫ y in Ioi xr, g y =
        ∫ y in Ioi xr, (D * αPlus ^ 2) * stationaryState αPlus αMinus xr y :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        simp [g, resetRate_of_gt (mem_Ioi.mp hy)]
    rw [heq, integral_const_mul, integral_stationaryState_Ioi hαPlus]
    dsimp only [c]; field_simp [hαPlus.ne']
  have hgInt : Integrable g := by
    rw [← integrableOn_univ, ← Iic_union_Ioi]
    exact (hgIio.congr_set_ae Iio_ae_eq_Iic.symm).union hgIoi
  have hIntTot : ∫ y : ℝ, g y = D * (αPlus + αMinus) * c := by
    have hsplit := integral_add_compl (measurableSet_Iic (a := xr)) hgInt
    rw [compl_Iic, hIntIic, hIntIoi] at hsplit; linarith
  rw [hdr, hdl]; change D * (-αPlus * c - αMinus * c) + ∫ y : ℝ, g y = 0; rw [hIntTot]; ring

/-! ### Section 3 & Appendix B: Linear System and Spatial MGF -/

private lemma mgfPlusOrigin_eq_mul_div {αPlus αMinus s : ℝ}
    (hsPlus : 0 < s + αPlus ^ 2) (hsMinus : 0 < s + αMinus ^ 2) :
    let lp := Real.sqrt (s + αPlus ^ 2)
    let lm := Real.sqrt (s + αMinus ^ 2)
    mgfPlusOrigin αPlus αMinus s =
      lp ^ 2 * lm / (lm * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * Real.sinh lp) := by
  intro lp lm
  have hlp2 : lp ^ 2 = s + αPlus ^ 2 := Real.sq_sqrt hsPlus.le
  have hlp : lp ≠ 0 := (Real.sqrt_pos.mpr hsPlus).ne'
  have hlm : lm ≠ 0 := (Real.sqrt_pos.mpr hsMinus).ne'
  rw [mgfPlusOrigin_def]
  change ((αPlus ^ 2 + s * Real.cosh lp) / (s + αPlus ^ 2) + (s * Real.sinh lp) / (lp * lm))⁻¹ = _
  rw [← hlp2]
  have hsum : (αPlus ^ 2 + s * Real.cosh lp) / lp ^ 2 + (s * Real.sinh lp) / (lp * lm) =
      (lm * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * Real.sinh lp) / (lp ^ 2 * lm) := by
    field_simp [hlp, hlm]
  rw [hsum, inv_div]

/-- Unique solution of the Appendix B linear system (`ap:Lap-sol`, `eq:ap-sys1`–`eq:ap-sys4`) for
the branch coefficients $(A, B, C)$ and origin moment generating function $\phi_+(s \mid 0)$. -/
theorem ap_linear_system_iff {αPlus αMinus s A B C φ₀ : ℝ}
    (hs : -min (αPlus ^ 2) (αMinus ^ 2) < s)
    (hdenom :
      let lp := Real.sqrt (s + αPlus ^ 2)
      let lm := Real.sqrt (s + αMinus ^ 2)
      lm * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * Real.sinh lp ≠ 0) :
    let lp := Real.sqrt (s + αPlus ^ 2)
    let lm := Real.sqrt (s + αMinus ^ 2)
    (1 = A * Real.exp lp + B * Real.exp (-lp) + (αPlus ^ 2 / lp ^ 2) * φ₀ ∧
      φ₀ = A + B + (αPlus ^ 2 / lp ^ 2) * φ₀ ∧
      φ₀ = C + (αMinus ^ 2 / lm ^ 2) * φ₀ ∧
      lm * C = lp * (A - B)) ↔
    (let denom := lm * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * Real.sinh lp
     A = s * (lm + lp) / (2 * denom) ∧
     B = s * (lm - lp) / (2 * denom) ∧
     C = s * lp ^ 2 / (lm * denom) ∧
     φ₀ = mgfPlusOrigin αPlus αMinus s) := by
  intro lp lm
  have hsPlus : 0 < s + αPlus ^ 2 := by have := min_le_left (αPlus ^ 2) (αMinus ^ 2); linarith
  have hsMinus : 0 < s + αMinus ^ 2 := by have := min_le_right (αPlus ^ 2) (αMinus ^ 2); linarith
  have hlp2 : lp ^ 2 = s + αPlus ^ 2 := Real.sq_sqrt hsPlus.le
  have hlm2 : lm ^ 2 = s + αMinus ^ 2 := Real.sq_sqrt hsMinus.le
  have hlp : lp ≠ 0 := (Real.sqrt_pos.mpr hsPlus).ne'
  have hlm : lm ≠ 0 := (Real.sqrt_pos.mpr hsMinus).ne'
  have horig := mgfPlusOrigin_eq_mul_div hsPlus hsMinus
  dsimp only at hdenom horig
  set denom := lm * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * Real.sinh lp
  have hexp_combo :
      A * Real.exp lp + B * Real.exp (-lp) =
        (A + B) * Real.cosh lp + (A - B) * Real.sinh lp := by
    have hneg : Real.exp (-lp) = Real.cosh lp - Real.sinh lp := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [← Real.cosh_add_sinh lp, hneg]; ring
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hAB : A + B = s * φ₀ / lp ^ 2 := by
      have h2' := congrArg (fun z ↦ lp ^ 2 * z) h2
      field_simp [hlp] at h2' ⊢; rw [hlp2] at h2' ⊢; linarith
    have hC : C = s * φ₀ / lm ^ 2 := by
      have h3' := congrArg (fun z ↦ lm ^ 2 * z) h3
      field_simp [hlm] at h3' ⊢; rw [hlm2] at h3' ⊢; linarith
    have hABdiff : A - B = s * φ₀ / (lp * lm) := by
      have h4' : lp * (A - B) = lm * (s * φ₀ / lm ^ 2) := by rw [← h4, hC]
      field_simp [hlp, hlm] at h4' ⊢; linarith
    have hφ : φ₀ = lp ^ 2 * lm / denom := by
      rw [hexp_combo, hAB, hABdiff] at h1
      have h1' := congrArg (fun z ↦ lp ^ 2 * lm * z) h1
      field_simp [hlp, hlm] at h1'; field_simp [hdenom]; dsimp only [denom]; linarith
    refine ⟨?_, ?_, ?_, hφ.trans horig.symm⟩
    · have hA2 : 2 * A = (A + B) + (A - B) := by ring
      rw [hAB, hABdiff, hφ] at hA2; field_simp [hlp, hlm, hdenom] at hA2 ⊢; linarith
    · have hB2 : 2 * B = (A + B) - (A - B) := by ring
      rw [hAB, hABdiff, hφ] at hB2; field_simp [hlp, hlm, hdenom] at hB2 ⊢; linarith
    · rw [hC, hφ]; field_simp [hlp, hlm, hdenom]
  · rintro ⟨hA, hB, hC, hφ⟩
    rw [horig] at hφ
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hexp_combo, hA, hB, hφ]; field_simp [hlp, hlm, hdenom]; dsimp only [denom]
      rw [hlp2]; ring
    · rw [hA, hB, hφ]; field_simp [hlp, hdenom]; rw [hlp2]; ring
    · rw [hC, hφ]; field_simp [hlm, hdenom]; rw [hlm2]; ring
    · rw [hA, hB, hC]; field_simp [hlp, hlm, hdenom]; ring

/-- At the resetting origin $x_0 = 0$, $\phi_+(s \mid 0)$ agrees with `mgfPlusOrigin`. -/
theorem mgfPlusSpatial_zero (αPlus αMinus s : ℝ) :
    mgfPlusSpatial αPlus αMinus s 0 = mgfPlusOrigin αPlus αMinus s := by
  simp [mgfPlusRight_def]

/-- Absorbing boundary condition at the target $x_0 = +1$: $\phi_+(s \mid 1) = 1$. -/
theorem mgfPlusSpatial_one {αPlus αMinus s : ℝ}
    (hs : -min (αPlus ^ 2) (αMinus ^ 2) < s)
    (hdenom :
      let lp := Real.sqrt (s + αPlus ^ 2)
      let lm := Real.sqrt (s + αMinus ^ 2)
      lm * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * Real.sinh lp ≠ 0) :
    mgfPlusSpatial αPlus αMinus s 1 = 1 := by
  have hsPlus : 0 < s + αPlus ^ 2 := by have := min_le_left (αPlus ^ 2) (αMinus ^ 2); linarith
  have hsMinus : 0 < s + αMinus ^ 2 := by have := min_le_right (αPlus ^ 2) (αMinus ^ 2); linarith
  have hlp2 : Real.sqrt (s + αPlus ^ 2) ^ 2 = s + αPlus ^ 2 := Real.sq_sqrt hsPlus.le
  rw [mgfPlusSpatial_of_nonneg zero_le_one, mgfPlusRight_def,
    mgfPlusOrigin_eq_mul_div hsPlus hsMinus]
  simp only [mul_one] at hdenom ⊢
  set lp := Real.sqrt (s + αPlus ^ 2)
  set lm := Real.sqrt (s + αMinus ^ 2)
  set denom := lm * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * Real.sinh lp
  field_simp [hdenom]; dsimp only [denom]; rw [hlp2]; ring

private lemma hasDerivAt_mgfPlusRight (αPlus αMinus s x₀ : ℝ) :
    let lp := Real.sqrt (s + αPlus ^ 2)
    let lm := Real.sqrt (s + αMinus ^ 2)
    let denom := lm * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * Real.sinh lp
    HasDerivAt (mgfPlusRight αPlus αMinus s)
      (s * (lm * (Real.sinh (lp * x₀) * lp) + lp * (Real.cosh (lp * x₀) * lp)) / denom) x₀ := by
  intro lp lm denom
  have hfn : mgfPlusRight αPlus αMinus s = fun y ↦
      mgfPlusOrigin αPlus αMinus s +
        s * (lm * (Real.cosh (lp * y) - 1) + lp * Real.sinh (lp * y)) / denom :=
    funext (mgfPlusRight_def αPlus αMinus s)
  have hlin : HasDerivAt (fun y : ℝ ↦ lp * y) lp x₀ := by
    simpa using (hasDerivAt_id x₀).const_mul lp
  have hcosh : HasDerivAt (fun y : ℝ ↦ Real.cosh (lp * y) - 1) (Real.sinh (lp * x₀) * lp) x₀ :=
    ((Real.hasDerivAt_cosh (lp * x₀)).comp x₀ hlin).sub_const 1
  have hsinh : HasDerivAt (fun y : ℝ ↦ Real.sinh (lp * y)) (Real.cosh (lp * x₀) * lp) x₀ :=
    (Real.hasDerivAt_sinh (lp * x₀)).comp x₀ hlin
  rw [hfn]
  simpa [div_eq_mul_inv] using
    ((((hcosh.const_mul lm).add (hsinh.const_mul lp)).const_mul s).div_const denom).const_add
      (mgfPlusOrigin αPlus αMinus s)

private lemma hasDerivAt_mgfPlusLeft (αPlus αMinus s x₀ : ℝ) :
    let lp := Real.sqrt (s + αPlus ^ 2)
    let lm := Real.sqrt (s + αMinus ^ 2)
    let denom := lm ^ 2 * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * lm * Real.sinh lp
    HasDerivAt (mgfPlusLeft αPlus αMinus s)
      (lp ^ 2 * s * (Real.exp (lm * x₀) * lm) / denom) x₀ := by
  intro lp lm denom
  have hfn : mgfPlusLeft αPlus αMinus s = fun y ↦
      mgfPlusOrigin αPlus αMinus s + lp ^ 2 * s * (Real.exp (lm * y) - 1) / denom :=
    funext (mgfPlusLeft_def αPlus αMinus s)
  have hlin : HasDerivAt (fun y : ℝ ↦ lm * y) lm x₀ := by
    simpa using (hasDerivAt_id x₀).const_mul lm
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (lm * y) - 1) (Real.exp (lm * x₀) * lm) x₀ :=
    (hlin.exp).sub_const 1
  rw [hfn]
  simpa [div_eq_mul_inv] using
    ((hexp.const_mul (lp ^ 2 * s)).div_const denom).const_add (mgfPlusOrigin αPlus αMinus s)

/-- Reflecting boundary condition at $-\infty$: $\lim_{x_0 \to -\infty} \partial_{x_0}
\phi_+(s \mid x_0) = 0$. -/
theorem tendsto_deriv_mgfPlusSpatial_atBot {αPlus αMinus s : ℝ}
    (hs : -min (αPlus ^ 2) (αMinus ^ 2) < s) :
    Tendsto (deriv (mgfPlusSpatial αPlus αMinus s)) atBot (𝓝 0) := by
  have hsMinus : 0 < s + αMinus ^ 2 := by have := min_le_right (αPlus ^ 2) (αMinus ^ 2); linarith
  set lp := Real.sqrt (s + αPlus ^ 2)
  set lm := Real.sqrt (s + αMinus ^ 2)
  set denom := lm ^ 2 * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * lm * Real.sinh lp
  have hlm : 0 < lm := Real.sqrt_pos.mpr hsMinus
  have htend : Tendsto (fun x₀ : ℝ ↦ lp ^ 2 * s * (Real.exp (lm * x₀) * lm) / denom)
      atBot (𝓝 0) := by
    have h1 : Tendsto (fun x₀ : ℝ ↦ lm * x₀) atBot atBot := Tendsto.const_mul_atBot hlm tendsto_id
    simpa using (((Real.tendsto_exp_atBot.comp h1).mul_const lm).const_mul (lp ^ 2 * s)).div_const
      denom
  refine htend.congr' ?_
  filter_upwards [Iio_mem_atBot (0 : ℝ)] with x₀ hx₀
  have heq : mgfPlusSpatial αPlus αMinus s =ᶠ[𝓝 x₀] mgfPlusLeft αPlus αMinus s := by
    filter_upwards [Iio_mem_nhds hx₀] with y hy; exact mgfPlusSpatial_of_neg hy
  rw [heq.deriv_eq, (hasDerivAt_mgfPlusLeft αPlus αMinus s x₀).deriv]

/-- Global continuity of the spatial moment generating function $\phi_+(s \mid x_0)$. -/
theorem continuous_mgfPlusSpatial (αPlus αMinus s : ℝ) :
    Continuous (mgfPlusSpatial αPlus αMinus s) := by
  have hR : Continuous (mgfPlusRight αPlus αMinus s) :=
    continuous_iff_continuousAt.mpr fun x₀ ↦
      (hasDerivAt_mgfPlusRight αPlus αMinus s x₀).continuousAt
  have hL : Continuous (mgfPlusLeft αPlus αMinus s) :=
    continuous_iff_continuousAt.mpr fun x₀ ↦ (hasDerivAt_mgfPlusLeft αPlus αMinus s x₀).continuousAt
  have hp : Continuous fun x : ℝ ↦
      if 0 ≤ x then mgfPlusRight αPlus αMinus s x else mgfPlusLeft αPlus αMinus s x := by
    refine Continuous.if (p := fun x : ℝ ↦ 0 ≤ x) (fun x hx ↦ ?_) hR hL
    change x ∈ frontier (Ici (0 : ℝ)) at hx
    rw [frontier_Ici] at hx; rw [mem_singleton_iff.mp hx]
    simp [mgfPlusRight_def, mgfPlusLeft_def]
  refine hp.congr fun x ↦ ?_
  by_cases hx : 0 ≤ x
  · simp [hx]
  · simp [mgfPlusSpatial_of_neg (not_le.mp hx), hx]

/-- Differentiability of $\phi_+(s \mid x_0)$ at the resetting point $x_0 = 0$. -/
theorem hasDerivAt_mgfPlusSpatial_zero {αPlus αMinus s : ℝ}
    (hs : -min (αPlus ^ 2) (αMinus ^ 2) < s) :
    let lp := Real.sqrt (s + αPlus ^ 2)
    let lm := Real.sqrt (s + αMinus ^ 2)
    let denom := lm * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * Real.sinh lp
    HasDerivAt (mgfPlusSpatial αPlus αMinus s) (s * lp ^ 2 / denom) 0 := by
  intro lp lm denom
  have hsMinus : 0 < s + αMinus ^ 2 := by have := min_le_right (αPlus ^ 2) (αMinus ^ 2); linarith
  have hlm : lm ≠ 0 := (Real.sqrt_pos.mpr hsMinus).ne'
  have hR0 : HasDerivWithinAt (mgfPlusSpatial αPlus αMinus s) (s * lp ^ 2 / denom) (Ici 0) 0 := by
    have h0 : HasDerivWithinAt (mgfPlusRight αPlus αMinus s) _ (Ici 0) 0 :=
      (hasDerivAt_mgfPlusRight αPlus αMinus s 0).hasDerivWithinAt
    refine (h0.congr (fun y hy ↦ mgfPlusSpatial_of_nonneg hy)
      (mgfPlusSpatial_of_nonneg le_rfl)).congr_deriv ?_
    simp only [mul_zero, Real.sinh_zero, zero_mul, Real.cosh_zero, one_mul, zero_add]; ring
  have hL0 : HasDerivWithinAt (mgfPlusSpatial αPlus αMinus s) (s * lp ^ 2 / denom) (Iic 0) 0 := by
    have h0 : HasDerivWithinAt (mgfPlusLeft αPlus αMinus s) _ (Iic 0) 0 :=
      (hasDerivAt_mgfPlusLeft αPlus αMinus s 0).hasDerivWithinAt
    have hval0 : mgfPlusSpatial αPlus αMinus s 0 = mgfPlusLeft αPlus αMinus s 0 := by
      simp [mgfPlusRight_def, mgfPlusLeft_def]
    refine (h0.congr (fun y hy ↦ ?_) hval0).congr_deriv ?_
    · rcases lt_or_eq_of_le (mem_Iic.mp hy) with hlt | rfl
      · exact mgfPlusSpatial_of_neg hlt
      · exact hval0
    · simp only [mul_zero, Real.exp_zero, one_mul]
      have hdenL : lm ^ 2 * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * lm * Real.sinh lp =
          lm * denom := by dsimp only [denom]; ring
      rw [hdenL]
      calc lp ^ 2 * s * lm / (lm * denom) = (lm * (s * lp ^ 2)) / (lm * denom) := by ring
        _ = s * lp ^ 2 / denom := mul_div_mul_left _ _ hlm
  rw [← hasDerivWithinAt_univ, ← Ici_union_Iic]
  exact hR0.union hL0

/-- Global differentiability of $\phi_+(s \mid x_0)$ on $\mathbb{R}$. -/
theorem differentiable_mgfPlusSpatial {αPlus αMinus s : ℝ}
    (hs : -min (αPlus ^ 2) (αMinus ^ 2) < s) :
    Differentiable ℝ (mgfPlusSpatial αPlus αMinus s) := by
  intro x₀
  rcases lt_trichotomy x₀ 0 with hlt | rfl | hgt
  · have heq : mgfPlusSpatial αPlus αMinus s =ᶠ[𝓝 x₀] mgfPlusLeft αPlus αMinus s := by
      filter_upwards [Iio_mem_nhds hlt] with y hy; exact mgfPlusSpatial_of_neg hy
    exact (hasDerivAt_mgfPlusLeft αPlus αMinus s x₀).differentiableAt.congr_of_eventuallyEq heq
  · exact (hasDerivAt_mgfPlusSpatial_zero hs).differentiableAt
  · have heq : mgfPlusSpatial αPlus αMinus s =ᶠ[𝓝 x₀] mgfPlusRight αPlus αMinus s := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy; exact mgfPlusSpatial_of_nonneg (le_of_lt hy)
    exact (hasDerivAt_mgfPlusRight αPlus αMinus s x₀).differentiableAt.congr_of_eventuallyEq heq

/-- Value of the spatial derivative $\partial_{x_0} \phi_+(s \mid 0)$ at the resetting point. -/
theorem deriv_mgfPlusSpatial_zero {αPlus αMinus s : ℝ}
    (hs : -min (αPlus ^ 2) (αMinus ^ 2) < s) :
    let lp := Real.sqrt (s + αPlus ^ 2)
    let lm := Real.sqrt (s + αMinus ^ 2)
    let denom := lm * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * Real.sinh lp
    deriv (mgfPlusSpatial αPlus αMinus s) 0 = s * lp ^ 2 / denom :=
  (hasDerivAt_mgfPlusSpatial_zero hs).deriv

/-- Second spatial derivative of $\phi_+(s \mid x_0)$ on $(0, \infty)$. -/
theorem hasDerivAt_deriv_mgfPlusSpatial_pos (αPlus αMinus s : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    let lp := Real.sqrt (s + αPlus ^ 2)
    let lm := Real.sqrt (s + αMinus ^ 2)
    let denom := lm * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * Real.sinh lp
    HasDerivAt (deriv (mgfPlusSpatial αPlus αMinus s))
      (s * lp ^ 2 * (lm * Real.cosh (lp * x₀) + lp * Real.sinh (lp * x₀)) / denom) x₀ := by
  intro lp lm denom
  have heq : deriv (mgfPlusSpatial αPlus αMinus s) =ᶠ[𝓝 x₀]
      fun y : ℝ ↦
        s * (lm * (Real.sinh (lp * y) * lp) + lp * (Real.cosh (lp * y) * lp)) / denom := by
    filter_upwards [Ioi_mem_nhds hx₀] with y hy
    have hloc : mgfPlusSpatial αPlus αMinus s =ᶠ[𝓝 y] mgfPlusRight αPlus αMinus s := by
      filter_upwards [Ioi_mem_nhds hy] with z hz; exact mgfPlusSpatial_of_nonneg (le_of_lt hz)
    rw [hloc.deriv_eq, (hasDerivAt_mgfPlusRight αPlus αMinus s y).deriv]
  have hlin : HasDerivAt (fun y : ℝ ↦ lp * y) lp x₀ := by
    simpa using (hasDerivAt_id x₀).const_mul lp
  have hsinh : HasDerivAt (fun y : ℝ ↦ Real.sinh (lp * y) * lp)
      (Real.cosh (lp * x₀) * lp * lp) x₀ :=
    ((Real.hasDerivAt_sinh (lp * x₀)).comp x₀ hlin).mul_const lp
  have hcosh : HasDerivAt (fun y : ℝ ↦ Real.cosh (lp * y) * lp)
      (Real.sinh (lp * x₀) * lp * lp) x₀ :=
    ((Real.hasDerivAt_cosh (lp * x₀)).comp x₀ hlin).mul_const lp
  have hd := (((hsinh.const_mul lm).add (hcosh.const_mul lp)).const_mul s).div_const denom
  refine (hd.congr_of_eventuallyEq heq).congr_deriv (by ring)

/-- Second spatial derivative of $\phi_+(s \mid x_0)$ on $(-\infty, 0)$. -/
theorem hasDerivAt_deriv_mgfPlusSpatial_neg (αPlus αMinus s : ℝ) {x₀ : ℝ} (hx₀ : x₀ < 0) :
    let lp := Real.sqrt (s + αPlus ^ 2)
    let lm := Real.sqrt (s + αMinus ^ 2)
    let denom := lm ^ 2 * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * lm * Real.sinh lp
    HasDerivAt (deriv (mgfPlusSpatial αPlus αMinus s))
      (lp ^ 2 * s * lm ^ 2 * Real.exp (lm * x₀) / denom) x₀ := by
  intro lp lm denom
  have heq : deriv (mgfPlusSpatial αPlus αMinus s) =ᶠ[𝓝 x₀]
      fun y : ℝ ↦ lp ^ 2 * s * (Real.exp (lm * y) * lm) / denom := by
    filter_upwards [Iio_mem_nhds hx₀] with y hy
    have hloc : mgfPlusSpatial αPlus αMinus s =ᶠ[𝓝 y] mgfPlusLeft αPlus αMinus s := by
      filter_upwards [Iio_mem_nhds hy] with z hz; exact mgfPlusSpatial_of_neg hz
    rw [hloc.deriv_eq, (hasDerivAt_mgfPlusLeft αPlus αMinus s y).deriv]
  have hlin : HasDerivAt (fun y : ℝ ↦ lm * y) lm x₀ := by
    simpa using (hasDerivAt_id x₀).const_mul lm
  have hd := (((hlin.exp).mul_const lm).const_mul (lp ^ 2 * s)).div_const denom
  refine (hd.congr_of_eventuallyEq heq).congr_deriv (by ring)

/-- Backward Laplace differential equation (`eq:GMF`) on $(0, \infty)$. -/
theorem mgfPlusSpatial_ode_pos {αPlus αMinus s x₀ : ℝ}
    (hs : -min (αPlus ^ 2) (αMinus ^ 2) < s) (hx₀ : 0 < x₀) :
    s * mgfPlusSpatial αPlus αMinus s x₀ =
      deriv (deriv (mgfPlusSpatial αPlus αMinus s)) x₀ -
        (dimensionlessRate αPlus αMinus x₀) ^ 2 *
          (mgfPlusSpatial αPlus αMinus s x₀ - mgfPlusSpatial αPlus αMinus s 0) := by
  have hsPlus : 0 < s + αPlus ^ 2 := by have := min_le_left (αPlus ^ 2) (αMinus ^ 2); linarith
  have hsMinus : 0 < s + αMinus ^ 2 := by have := min_le_right (αPlus ^ 2) (αMinus ^ 2); linarith
  have hlp2 : Real.sqrt (s + αPlus ^ 2) ^ 2 = s + αPlus ^ 2 := Real.sq_sqrt hsPlus.le
  rw [(hasDerivAt_deriv_mgfPlusSpatial_pos αPlus αMinus s hx₀).deriv,
    dimensionlessRate_of_pos hx₀, mgfPlusSpatial_zero,
    mgfPlusSpatial_of_nonneg (le_of_lt hx₀), mgfPlusRight_def,
    mgfPlusOrigin_eq_mul_div hsPlus hsMinus]
  simp only []
  set lp := Real.sqrt (s + αPlus ^ 2)
  set lm := Real.sqrt (s + αMinus ^ 2)
  set denom := lm * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * Real.sinh lp
  have hmul :
      s * (lp ^ 2 * lm + s * (lm * (Real.cosh (lp * x₀) - 1) + lp * Real.sinh (lp * x₀))) =
        s * lp ^ 2 * (lm * Real.cosh (lp * x₀) + lp * Real.sinh (lp * x₀)) -
          αPlus ^ 2 * (s * (lm * (Real.cosh (lp * x₀) - 1) + lp * Real.sinh (lp * x₀))) := by
    rw [hlp2]; ring
  calc s * (lp ^ 2 * lm / denom +
          s * (lm * (Real.cosh (lp * x₀) - 1) + lp * Real.sinh (lp * x₀)) / denom)
      = s * (lp ^ 2 * lm +
          s * (lm * (Real.cosh (lp * x₀) - 1) + lp * Real.sinh (lp * x₀))) / denom := by ring
    _ = (s * lp ^ 2 * (lm * Real.cosh (lp * x₀) + lp * Real.sinh (lp * x₀)) -
          αPlus ^ 2 * (s * (lm * (Real.cosh (lp * x₀) - 1) + lp * Real.sinh (lp * x₀)))) /
          denom := by rw [hmul]
    _ = s * lp ^ 2 * (lm * Real.cosh (lp * x₀) + lp * Real.sinh (lp * x₀)) / denom -
          αPlus ^ 2 * (lp ^ 2 * lm / denom +
            s * (lm * (Real.cosh (lp * x₀) - 1) + lp * Real.sinh (lp * x₀)) / denom -
            lp ^ 2 * lm / denom) := by ring

/-- Backward Laplace differential equation (`eq:GMF`) on $(-\infty, 0)$. -/
theorem mgfPlusSpatial_ode_neg {αPlus αMinus s x₀ : ℝ}
    (hs : -min (αPlus ^ 2) (αMinus ^ 2) < s) (hx₀ : x₀ < 0) :
    s * mgfPlusSpatial αPlus αMinus s x₀ =
      deriv (deriv (mgfPlusSpatial αPlus αMinus s)) x₀ -
        (dimensionlessRate αPlus αMinus x₀) ^ 2 *
          (mgfPlusSpatial αPlus αMinus s x₀ - mgfPlusSpatial αPlus αMinus s 0) := by
  have hsPlus : 0 < s + αPlus ^ 2 := by have := min_le_left (αPlus ^ 2) (αMinus ^ 2); linarith
  have hsMinus : 0 < s + αMinus ^ 2 := by have := min_le_right (αPlus ^ 2) (αMinus ^ 2); linarith
  have hlm : Real.sqrt (s + αMinus ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsMinus).ne'
  have hlm2 : Real.sqrt (s + αMinus ^ 2) ^ 2 = s + αMinus ^ 2 := Real.sq_sqrt hsMinus.le
  rw [(hasDerivAt_deriv_mgfPlusSpatial_neg αPlus αMinus s hx₀).deriv,
    dimensionlessRate_of_neg hx₀, mgfPlusSpatial_zero,
    mgfPlusSpatial_of_neg hx₀, mgfPlusLeft_def,
    mgfPlusOrigin_eq_mul_div hsPlus hsMinus]
  simp only []
  set lp := Real.sqrt (s + αPlus ^ 2)
  set lm := Real.sqrt (s + αMinus ^ 2)
  set denom := lm * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * Real.sinh lp
  have hdenL : lm ^ 2 * (αPlus ^ 2 + s * Real.cosh lp) + s * lp * lm * Real.sinh lp =
      lm * denom := by dsimp only [denom]; ring
  rw [hdenL]
  have hmul :
      s * (lp ^ 2 * lm ^ 2 + lp ^ 2 * s * (Real.exp (lm * x₀) - 1)) =
        lp ^ 2 * s * lm ^ 2 * Real.exp (lm * x₀) -
          αMinus ^ 2 * (lp ^ 2 * s * (Real.exp (lm * x₀) - 1)) := by
    rw [hlm2]; ring
  calc s * (lp ^ 2 * lm / denom + lp ^ 2 * s * (Real.exp (lm * x₀) - 1) / (lm * denom))
      = s * (lp ^ 2 * lm ^ 2 + lp ^ 2 * s * (Real.exp (lm * x₀) - 1)) / (lm * denom) := by
          field_simp [hlm]
    _ = (lp ^ 2 * s * lm ^ 2 * Real.exp (lm * x₀) -
          αMinus ^ 2 * (lp ^ 2 * s * (Real.exp (lm * x₀) - 1))) / (lm * denom) := by rw [hmul]
    _ = lp ^ 2 * s * lm ^ 2 * Real.exp (lm * x₀) / (lm * denom) -
          αMinus ^ 2 * (lp ^ 2 * lm / denom +
            lp ^ 2 * s * (Real.exp (lm * x₀) - 1) / (lm * denom) -
            lp ^ 2 * lm / denom) := by ring

/-- Normalization of the quenched moment generating function $\phi_+(0 \mid 0) = 1$. -/
theorem mgfPlusOrigin_zero {αPlus αMinus : ℝ} (hαPlus : 0 < αPlus) :
    mgfPlusOrigin αPlus αMinus 0 = 1 := by
  rw [mgfPlusOrigin_def]
  simp only [zero_add, zero_mul, add_zero, zero_div]
  rw [div_self (pow_ne_zero 2 hαPlus.ne'), inv_one]

/-- Normalization $\phi_-(0 \mid 0) = 1$ for the left target. -/
theorem mgfMinusOrigin_zero {αPlus αMinus : ℝ} (hαMinus : 0 < αMinus) :
    mgfMinusOrigin αPlus αMinus 0 = 1 := by
  rw [mgfMinusOrigin_apply]
  exact mgfPlusOrigin_zero hαMinus

/-- Normalization $\phi(0 \mid 0) = 1$ for the disorder-averaged moment generating function. -/
theorem mgfEnsembleOrigin_zero (p : ℝ) {αPlus αMinus : ℝ}
    (hαPlus : 0 < αPlus) (hαMinus : 0 < αMinus) :
    mgfEnsembleOrigin p αPlus αMinus 0 = 1 := by
  rw [mgfEnsembleOrigin_apply, mgfPlusOrigin_zero hαPlus, mgfPlusOrigin_zero hαMinus]
  ring

/-- Quotient representation $\phi_+(s \mid 0) = (s + \alpha_+^2)(s + \alpha_-^2) /
\zeta(s, \alpha_+, \alpha_-)$ away from the branch points $s = -\alpha_\pm^2$. -/
theorem mgfPlusOrigin_eq_div_zetaDenom {αPlus αMinus s : ℝ}
    (hsPlus : s + αPlus ^ 2 ≠ 0) (hsMinus : s + αMinus ^ 2 ≠ 0) :
    mgfPlusOrigin αPlus αMinus s =
      (s + αPlus ^ 2) * (s + αMinus ^ 2) / zetaDenom αPlus αMinus s := by
  rw [zetaDenom_def, div_div_cancel₀ (mul_ne_zero hsPlus hsMinus)]

/-! ### Vanishing Stationary Current at Infinity (`eq:free-bc`) and Spatial Moment Equation
(`eq:taus`) -/

/-- Vanishing probability current at $+\infty$ (`eq:free-bc`) for the stationary density:
$\lim_{x \to +\infty} P_s'(x) = 0$ when $\alpha_+ > 0$. -/
theorem tendsto_deriv_stationaryState_atTop {αPlus αMinus xr : ℝ} (hαPlus : 0 < αPlus) :
    Tendsto (deriv (stationaryState αPlus αMinus xr)) atTop (𝓝 0) := by
  set c := αPlus * αMinus / (αPlus + αMinus)
  have htend : Tendsto (fun x : ℝ ↦ -αPlus * (c * Real.exp (-αPlus * (x - xr))))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun x : ℝ ↦ (-αPlus) * (x - xr)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hαPlus)
        (tendsto_id.atTop_add tendsto_const_nhds)
    simpa using ((Real.tendsto_exp_atBot.comp hlin).const_mul c).const_mul (-αPlus)
  refine htend.congr' ?_
  filter_upwards [Ioi_mem_atTop xr] with x hx
  rw [(hasDerivAt_stationaryState_of_gt hx).deriv, stationaryState_of_ge hx.le]

/-- Vanishing probability current at $-\infty$ (`eq:free-bc`) for the stationary density:
$\lim_{x \to -\infty} P_s'(x) = 0$ when $\alpha_- > 0$. -/
theorem tendsto_deriv_stationaryState_atBot {αPlus αMinus xr : ℝ} (hαMinus : 0 < αMinus) :
    Tendsto (deriv (stationaryState αPlus αMinus xr)) atBot (𝓝 0) := by
  set c := αPlus * αMinus / (αPlus + αMinus)
  have htend : Tendsto (fun x : ℝ ↦ αMinus * (c * Real.exp (αMinus * (x - xr))))
      atBot (𝓝 0) := by
    have hlin : Tendsto (fun x : ℝ ↦ αMinus * (x - xr)) atBot atBot :=
      Tendsto.const_mul_atBot hαMinus (tendsto_id.atBot_add tendsto_const_nhds)
    simpa using ((Real.tendsto_exp_atBot.comp hlin).const_mul c).const_mul αMinus
  refine htend.congr' ?_
  filter_upwards [Iio_mem_atBot xr] with x hx
  rw [(hasDerivAt_stationaryState_of_lt hx).deriv, stationaryState_of_lt hx]

/-- Normalization of the spatial moment generating function $\phi_+(0 \mid x_0) = 1$ for every
initial position $x_0 \in \mathbb{R}$, giving $\tau_+^{(0)}(x_0) = 1$ (`eq:taus`). -/
theorem mgfPlusSpatial_zero_s {αPlus αMinus : ℝ} (hαPlus : 0 < αPlus) (x₀ : ℝ) :
    mgfPlusSpatial αPlus αMinus 0 x₀ = 1 := by
  by_cases hx : 0 ≤ x₀
  · rw [mgfPlusSpatial_of_nonneg hx, mgfPlusRight_def, mgfPlusOrigin_zero hαPlus]
    simp
  · rw [mgfPlusSpatial_of_neg (not_le.mp hx), mgfPlusLeft_def, mgfPlusOrigin_zero hαPlus]
    simp

/-- Spatial quenched mean first passage time $\tau_+^{(1)}(x_0)$ to $x_T = +1$ starting from
$x_0 \in \mathbb{R}$, solving the $n = 1$ moment differential equation (`eq:taus`). -/
def mfptPlusSpatial (αPlus αMinus x₀ : ℝ) : ℝ :=
  if 0 ≤ x₀ then
    mfptPlus αPlus αMinus -
      ((Real.cosh (αPlus * x₀) - 1) / αPlus ^ 2 +
        Real.sinh (αPlus * x₀) / (αPlus * αMinus))
  else
    mfptPlus αPlus αMinus - (Real.exp (αMinus * x₀) - 1) / αMinus ^ 2

theorem mfptPlusSpatial_def (αPlus αMinus x₀ : ℝ) :
    mfptPlusSpatial αPlus αMinus x₀ =
      if 0 ≤ x₀ then
        mfptPlus αPlus αMinus -
          ((Real.cosh (αPlus * x₀) - 1) / αPlus ^ 2 +
            Real.sinh (αPlus * x₀) / (αPlus * αMinus))
      else
        mfptPlus αPlus αMinus - (Real.exp (αMinus * x₀) - 1) / αMinus ^ 2 := by
  rfl

@[simp]
theorem mfptPlusSpatial_of_nonneg {αPlus αMinus x₀ : ℝ} (hx : 0 ≤ x₀) :
    mfptPlusSpatial αPlus αMinus x₀ =
      mfptPlus αPlus αMinus -
        ((Real.cosh (αPlus * x₀) - 1) / αPlus ^ 2 +
          Real.sinh (αPlus * x₀) / (αPlus * αMinus)) := by
  simp [mfptPlusSpatial, hx]

@[simp]
theorem mfptPlusSpatial_of_neg {αPlus αMinus x₀ : ℝ} (hx : x₀ < 0) :
    mfptPlusSpatial αPlus αMinus x₀ =
      mfptPlus αPlus αMinus - (Real.exp (αMinus * x₀) - 1) / αMinus ^ 2 := by
  simp [mfptPlusSpatial, not_le.mpr hx]

/-- At the resetting origin $x_0 = 0$, $\tau_+^{(1)}(0) = F_1(\alpha_+, \alpha_-)$. -/
theorem mfptPlusSpatial_zero (αPlus αMinus : ℝ) :
    mfptPlusSpatial αPlus αMinus 0 = mfptPlus αPlus αMinus := by
  simp

/-- Absorbing boundary condition at the target $x_0 = +1$: $\tau_+^{(1)}(1) = 0$. -/
theorem mfptPlusSpatial_one {αPlus αMinus : ℝ} (hPlus : αPlus ≠ 0) (hMinus : αMinus ≠ 0) :
    mfptPlusSpatial αPlus αMinus 1 = 0 := by
  rw [mfptPlusSpatial_of_nonneg zero_le_one, mfptPlus_def]
  simp only [mul_one]
  field_simp [hPlus, hMinus]
  ring

private lemma hasDerivAt_mfptPlusSpatial_right {αPlus αMinus : ℝ}
    (hPlus : αPlus ≠ 0) (hMinus : αMinus ≠ 0) (x₀ : ℝ) :
    HasDerivAt
      (fun y ↦ mfptPlus αPlus αMinus -
        ((Real.cosh (αPlus * y) - 1) / αPlus ^ 2 +
          Real.sinh (αPlus * y) / (αPlus * αMinus)))
      (-(Real.sinh (αPlus * x₀) / αPlus + Real.cosh (αPlus * x₀) / αMinus)) x₀ := by
  have hlin : HasDerivAt (fun y ↦ αPlus * y) αPlus x₀ := by
    simpa using (hasDerivAt_id x₀).const_mul αPlus
  have hc := (((Real.hasDerivAt_cosh _).comp x₀ hlin).sub_const 1).div_const (αPlus ^ 2)
  have hs := ((Real.hasDerivAt_sinh _).comp x₀ hlin).div_const (αPlus * αMinus)
  refine ((hasDerivAt_const x₀ (mfptPlus αPlus αMinus)).sub (hc.add hs)).congr_deriv ?_
  field_simp [hPlus, hMinus]
  ring

private lemma hasDerivAt_mfptPlusSpatial_left {αPlus αMinus : ℝ}
    (hMinus : αMinus ≠ 0) (x₀ : ℝ) :
    HasDerivAt
      (fun y ↦ mfptPlus αPlus αMinus - (Real.exp (αMinus * y) - 1) / αMinus ^ 2)
      (-Real.exp (αMinus * x₀) / αMinus) x₀ := by
  have hlin : HasDerivAt (fun y ↦ αMinus * y) αMinus x₀ := by
    simpa using (hasDerivAt_id x₀).const_mul αMinus
  have he := ((hlin.exp).sub_const 1).div_const (αMinus ^ 2)
  refine ((hasDerivAt_const x₀ (mfptPlus αPlus αMinus)).sub he).congr_deriv ?_
  field_simp [hMinus]
  ring

/-- Global $C^1$ differentiability of the spatial MFPT $\tau_+^{(1)}(x_0)$ across $x_0 = 0$. -/
theorem differentiable_mfptPlusSpatial {αPlus αMinus : ℝ}
    (hPlus : αPlus ≠ 0) (hMinus : αMinus ≠ 0) :
    Differentiable ℝ (mfptPlusSpatial αPlus αMinus) := by
  intro x₀
  rcases lt_trichotomy x₀ 0 with hlt | rfl | hgt
  · have heq : mfptPlusSpatial αPlus αMinus =ᶠ[𝓝 x₀]
        fun y ↦ mfptPlus αPlus αMinus - (Real.exp (αMinus * y) - 1) / αMinus ^ 2 := by
      filter_upwards [Iio_mem_nhds hlt] with y hy; exact mfptPlusSpatial_of_neg hy
    exact (hasDerivAt_mfptPlusSpatial_left hMinus x₀).differentiableAt.congr_of_eventuallyEq heq
  · have hR : HasDerivWithinAt (mfptPlusSpatial αPlus αMinus) (-αMinus⁻¹) (Ici 0) 0 := by
      have h0 : HasDerivWithinAt
          (fun y ↦ mfptPlus αPlus αMinus -
            ((Real.cosh (αPlus * y) - 1) / αPlus ^ 2 +
              Real.sinh (αPlus * y) / (αPlus * αMinus)))
          (-(Real.sinh (αPlus * 0) / αPlus + Real.cosh (αPlus * 0) / αMinus)) (Ici 0) 0 :=
        (hasDerivAt_mfptPlusSpatial_right (αPlus := αPlus) hPlus hMinus 0).hasDerivWithinAt
      refine (h0.congr (fun y hy ↦ mfptPlusSpatial_of_nonneg hy)
        (mfptPlusSpatial_of_nonneg le_rfl)).congr_deriv ?_
      simp
    have hL : HasDerivWithinAt (mfptPlusSpatial αPlus αMinus) (-αMinus⁻¹) (Iic 0) 0 := by
      have h0 : HasDerivWithinAt
          (fun y ↦ mfptPlus αPlus αMinus - (Real.exp (αMinus * y) - 1) / αMinus ^ 2)
          (-Real.exp (αMinus * 0) / αMinus) (Iic 0) 0 :=
        (hasDerivAt_mfptPlusSpatial_left (αPlus := αPlus) hMinus 0).hasDerivWithinAt
      have hv0 : mfptPlusSpatial αPlus αMinus 0 =
          mfptPlus αPlus αMinus - (Real.exp (αMinus * 0) - 1) / αMinus ^ 2 := by simp
      refine (h0.congr (fun y hy ↦ ?_) hv0).congr_deriv ?_
      · rcases lt_or_eq_of_le (mem_Iic.mp hy) with hy_lt | rfl
        · exact mfptPlusSpatial_of_neg hy_lt
        · exact hv0
      · simp [div_eq_mul_inv]
    have hunion : HasDerivAt (mfptPlusSpatial αPlus αMinus) (-αMinus⁻¹) 0 := by
      rw [← hasDerivWithinAt_univ, ← Ici_union_Iic]
      exact hR.union hL
    exact hunion.differentiableAt
  · have heq : mfptPlusSpatial αPlus αMinus =ᶠ[𝓝 x₀]
        fun y ↦ mfptPlus αPlus αMinus -
          ((Real.cosh (αPlus * y) - 1) / αPlus ^ 2 +
            Real.sinh (αPlus * y) / (αPlus * αMinus)) := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy; exact mfptPlusSpatial_of_nonneg (le_of_lt hy)
    exact (hasDerivAt_mfptPlusSpatial_right hPlus hMinus x₀).differentiableAt.congr_of_eventuallyEq
      heq

/-- Reflecting boundary condition at $-\infty$ for the spatial MFPT:
$\lim_{x_0 \to -\infty} \partial_{x_0} \tau_+^{(1)}(x_0) = 0$. -/
theorem tendsto_deriv_mfptPlusSpatial_atBot {αPlus αMinus : ℝ} (hMinus : 0 < αMinus) :
    Tendsto (deriv (mfptPlusSpatial αPlus αMinus)) atBot (𝓝 0) := by
  have htend : Tendsto (fun x₀ : ℝ ↦ -Real.exp (αMinus * x₀) / αMinus) atBot (𝓝 0) := by
    have h1 : Tendsto (fun x₀ : ℝ ↦ αMinus * x₀) atBot atBot :=
      Tendsto.const_mul_atBot hMinus tendsto_id
    simpa using ((Real.tendsto_exp_atBot.comp h1).neg).div_const αMinus
  refine htend.congr' ?_
  filter_upwards [Iio_mem_atBot (0 : ℝ)] with x₀ hx₀
  have heq : mfptPlusSpatial αPlus αMinus =ᶠ[𝓝 x₀]
      fun y ↦ mfptPlus αPlus αMinus - (Real.exp (αMinus * y) - 1) / αMinus ^ 2 := by
    filter_upwards [Iio_mem_nhds hx₀] with y hy; exact mfptPlusSpatial_of_neg hy
  rw [heq.deriv_eq, (hasDerivAt_mfptPlusSpatial_left hMinus.ne' x₀).deriv]

/-- Moment differential equation (`eq:taus` for $n = 1$) on $(0, \infty)$:
$-1 = \partial_{x_0}^2 \tau_+^{(1)}(x_0) - \alpha(x_0)^2 [\tau_+^{(1)}(x_0) - \tau_+^{(1)}(0)]$. -/
theorem mfptPlusSpatial_ode_pos {αPlus αMinus x₀ : ℝ}
    (hPlus : αPlus ≠ 0) (hMinus : αMinus ≠ 0) (hx₀ : 0 < x₀) :
    -1 = deriv (deriv (mfptPlusSpatial αPlus αMinus)) x₀ -
      (dimensionlessRate αPlus αMinus x₀) ^ 2 *
        (mfptPlusSpatial αPlus αMinus x₀ - mfptPlusSpatial αPlus αMinus 0) := by
  have hd1 : deriv (mfptPlusSpatial αPlus αMinus) =ᶠ[𝓝 x₀]
      fun y ↦ -(Real.sinh (αPlus * y) / αPlus + Real.cosh (αPlus * y) / αMinus) := by
    filter_upwards [Ioi_mem_nhds hx₀] with y hy
    have hloc : mfptPlusSpatial αPlus αMinus =ᶠ[𝓝 y]
        fun z ↦ mfptPlus αPlus αMinus -
          ((Real.cosh (αPlus * z) - 1) / αPlus ^ 2 +
            Real.sinh (αPlus * z) / (αPlus * αMinus)) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz; exact mfptPlusSpatial_of_nonneg (le_of_lt hz)
    rw [hloc.deriv_eq, (hasDerivAt_mfptPlusSpatial_right hPlus hMinus y).deriv]
  have hlin : HasDerivAt (fun y ↦ αPlus * y) αPlus x₀ := by
    simpa using (hasDerivAt_id x₀).const_mul αPlus
  have hd2 : HasDerivAt (deriv (mfptPlusSpatial αPlus αMinus))
      (-(Real.cosh (αPlus * x₀) + (αPlus / αMinus) * Real.sinh (αPlus * x₀))) x₀ := by
    have hs := ((Real.hasDerivAt_sinh _).comp x₀ hlin).div_const αPlus
    have hc := ((Real.hasDerivAt_cosh _).comp x₀ hlin).div_const αMinus
    refine ((hs.add hc).neg.congr_of_eventuallyEq hd1).congr_deriv ?_
    field_simp [hPlus, hMinus]
  rw [hd2.deriv, dimensionlessRate_of_pos hx₀, mfptPlusSpatial_of_nonneg hx₀.le,
    mfptPlusSpatial_zero]
  field_simp [hPlus, hMinus]
  ring

/-- Moment differential equation (`eq:taus` for $n = 1$) on $(-\infty, 0)$:
$-1 = \partial_{x_0}^2 \tau_+^{(1)}(x_0) - \alpha(x_0)^2 [\tau_+^{(1)}(x_0) - \tau_+^{(1)}(0)]$. -/
theorem mfptPlusSpatial_ode_neg {αPlus αMinus x₀ : ℝ}
    (hMinus : αMinus ≠ 0) (hx₀ : x₀ < 0) :
    -1 = deriv (deriv (mfptPlusSpatial αPlus αMinus)) x₀ -
      (dimensionlessRate αPlus αMinus x₀) ^ 2 *
        (mfptPlusSpatial αPlus αMinus x₀ - mfptPlusSpatial αPlus αMinus 0) := by
  have hd1 : deriv (mfptPlusSpatial αPlus αMinus) =ᶠ[𝓝 x₀]
      fun y ↦ -Real.exp (αMinus * y) / αMinus := by
    filter_upwards [Iio_mem_nhds hx₀] with y hy
    have hloc : mfptPlusSpatial αPlus αMinus =ᶠ[𝓝 y]
        fun z ↦ mfptPlus αPlus αMinus - (Real.exp (αMinus * z) - 1) / αMinus ^ 2 := by
      filter_upwards [Iio_mem_nhds hy] with z hz; exact mfptPlusSpatial_of_neg hz
    rw [hloc.deriv_eq, (hasDerivAt_mfptPlusSpatial_left hMinus y).deriv]
  have hlin : HasDerivAt (fun y ↦ αMinus * y) αMinus x₀ := by
    simpa using (hasDerivAt_id x₀).const_mul αMinus
  have hd2 : HasDerivAt (deriv (mfptPlusSpatial αPlus αMinus))
      (-Real.exp (αMinus * x₀)) x₀ := by
    refine ((((hlin.exp).neg).div_const αMinus).congr_of_eventuallyEq hd1).congr_deriv ?_
    field_simp [hMinus]
  rw [hd2.deriv, dimensionlessRate_of_neg hx₀, mfptPlusSpatial_of_neg hx₀,
    mfptPlusSpatial_zero]
  field_simp [hMinus]
  ring

end Papers.arxiv_2305_14245
