module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Tayyebi, Denis Vettoretti, Adolfo Anta, and
Florian Dörfler, "Grid-Forming Hybrid Angle Control: Behavior, Stability, Variants and
Verification", arXiv:2307.09398, https://arxiv.org/abs/2307.09398. Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2307_09398.ClosedLoopEquilibria
public import Papers.arxiv_2307_09398.ConverterDynamics

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Weak Grid Connection, Power-Based Approximation, and HAC Variants

This module formalizes the weak-grid extension, power-based approximation, and control variants of
grid-forming hybrid angle control (HAC):

1. **Series grid impedance merging**: eliminating the intermediate point of common coupling (PCC)
   voltage between the converter output filter $(L, R)$ and the series equivalent grid impedance
   $(L_g, R_g)$ yields merged parameters $(L + L_g, R + R_g)$ in both three-phase $abc$-coordinates
   and rotating $dq$-coordinates.
2. **Power-based HAC approximation**: under a dominantly inductive grid and regulated ac voltage
   magnitudes, substituting the linearized power-angle relation $\delta \approx \alpha p$ yields an
   approximate dual-port HAC law with effective droop gain
   $\bar{\kappa}_{\mathrm{ac}} = \alpha \kappa_{\mathrm{ac}} / 2$. We establish exact first-order
   (small-signal) Fréchet-derivative equivalence at the reference operating point, a quantitative
   cubic approximation error bound, and exact derivative matching at $\delta = 0$ under the
   nonlinear lossless inductive power-angle curve.
3. **Control variants**: the generic coupled multi-variable control architecture on a product of
   normed vector spaces (instantiated explicitly on the five-dimensional closed-loop HAC system),
   the inverse-tangent angle and power HAC variants (with global ac frequency-deviation boundedness,
   small-signal slope matching, strict monotonicity, and unique angle equilibrium), and the
   energy-like quadratic dc HAC variant.

## Main declarations

* **Weak grid series impedance merging**:
  - `HybridAngleControl.GridConnectedConverter.mergeGridImpedance`: merges series grid inductance
    and resistance $(L_g, R_g)$ into a `GridConnectedConverter`.
  - `HybridAngleControl.weakGrid_series_impedance_merge`: eliminates the intermediate PCC voltage
    in three-phase $abc$-coordinates.
  - `HybridAngleControl.weakGrid_closedLoop_dq_merge`: eliminates the intermediate PCC voltage in
    rotating $dq$-coordinates to recover `closedLoopField (p.mergeGridImpedance lG rG)`.
* **Power-based HAC approximation and small-signal equivalence**:
  - `HybridAngleControl.powerAngleGain`, `HybridAngleControl.inductiveActivePower`,
    `HybridAngleControl.sin_eq_powerAngleGain_mul_power`: lossless inductive power-angle relation.
  - `HybridAngleControl.approxHacAcGain`, `HybridAngleControl.approxHacFrequency`,
    `HybridAngleControl.approxHacFrequency_tradeoff`: approximate HAC law and its trade-off form.
  - `HybridAngleControl.smallSignal_hac_approx_equiv`: exact value and Fréchet-derivative agreement
    between exact and power-based approximate HAC at $(v_{\mathrm{dc},r}, p_r)$.
  - `HybridAngleControl.approxHacFrequency_error_le`: quantitative cubic approximation error bound.
  - `HybridAngleControl.approxHacFrequency_inductivePower_hasDerivAt_zero`: matching $\delta = 0$
    derivatives under the nonlinear inductive active-power curve.
* **Control variants**:
  - `HybridAngleControl.multivariableField`, `HybridAngleControl.hasDerivAt_multivariableField_iff`:
    coupled dc/ac multi-variable closed-loop architecture on product normed vector spaces.
  - `HybridAngleControl.stateSplitEquiv`,
    `HybridAngleControl.closedLoopField_eq_multivariableField`: explicit instantiation of
    `closedLoopField p` as a `multivariableField` with $\kappa_{\mathrm{ac}\to\mathrm{dc}} = 0$.
  - `HybridAngleControl.arctanAngleHacFrequency`, `HybridAngleControl.arctanPowerHacFrequency`,
    `HybridAngleControl.arctanPowerHacFrequency_eq_omega0_at_ref`,
    `HybridAngleControl.arctanPowerHacFrequency_bounded_ac_term`,
    `HybridAngleControl.arctanPowerHacFrequency_hasDerivAt_power`,
    `HybridAngleControl.arctanPowerHacFrequency_strictAnti_power`,
    `HybridAngleControl.arctanAngleHacFrequency_strictAnti_angle`,
    `HybridAngleControl.arctanAngleHacFrequency_eq_omega0_iff_at_vDcRef`:
    inverse-tangent HAC variants and their global and local properties.
  - `HybridAngleControl.energyLikeHacFrequency`,
    `HybridAngleControl.energyLikeHacFrequency_eq_omega0_at_ref`,
    `HybridAngleControl.dcPotentialEnergy_sub_eq`,
    `HybridAngleControl.energyLikeHacFrequency_ge_of_vDc_ne`,
    `HybridAngleControl.energyLikeHacFrequency_hasDerivAt_vDcRef`:
    energy-like quadratic dc HAC variant and dc-link potential energy expansion.

## Source correspondence

Formalizes Section 4 (`TSG-sec: weak grid`) of `arXiv:2307.09398`:
- Section 4.1 ("Grid impedance consideration"): `GridConnectedConverter.mergeGridImpedance`,
  `weakGrid_series_impedance_merge`, `weakGrid_closedLoop_dq_merge`.
- Section 4.2 ("Power-based control approximation",
  `TSG-eq:approximation 1`–`TSG-eq: approximation 4`): `powerAngleGain`, `inductiveActivePower`,
  `sin_eq_powerAngleGain_mul_power`, `approxHacAcGain`, `approxHacFrequency`,
  `approxHacFrequency_tradeoff`, `smallSignal_hac_approx_equiv`, `approxHacFrequency_error_le`,
  `approxHacFrequency_inductivePower_hasDerivAt_zero`.
- Section 4.4 ("Control variants and extensions"): `multivariableField`,
  `closedLoopField_eq_multivariableField`, `arctanAngleHacFrequency`, `arctanPowerHacFrequency`,
  `energyLikeHacFrequency`, and their structural properties.

## Formalization Notes

None.
-/

@[expose] public section

namespace HybridAngleControl

/-! ### Weak Grid Series Impedance Merging -/

namespace GridConnectedConverter

/-- Merge a series equivalent grid impedance `(lG, rG)` into the output filter inductance and
resistance of a grid-connected converter. -/
noncomputable def mergeGridImpedance (p : GridConnectedConverter) (lG rG : ℝ) :
    GridConnectedConverter :=
  { p with inductance := p.inductance + lG, resistance := p.resistance + rG }

lemma mergeGridImpedance_def (p : GridConnectedConverter) (lG rG : ℝ) :
    p.mergeGridImpedance lG rG =
      { p with inductance := p.inductance + lG, resistance := p.resistance + rG } := rfl

@[simp] lemma mergeGridImpedance_cDc (p : GridConnectedConverter) (lG rG : ℝ) :
    (p.mergeGridImpedance lG rG).cDc = p.cDc := rfl

@[simp] lemma mergeGridImpedance_gDc (p : GridConnectedConverter) (lG rG : ℝ) :
    (p.mergeGridImpedance lG rG).gDc = p.gDc := rfl

@[simp] lemma mergeGridImpedance_inductance (p : GridConnectedConverter) (lG rG : ℝ) :
    (p.mergeGridImpedance lG rG).inductance = p.inductance + lG := rfl

@[simp] lemma mergeGridImpedance_resistance (p : GridConnectedConverter) (lG rG : ℝ) :
    (p.mergeGridImpedance lG rG).resistance = p.resistance + rG := rfl

@[simp] lemma mergeGridImpedance_omega0 (p : GridConnectedConverter) (lG rG : ℝ) :
    (p.mergeGridImpedance lG rG).omega0 = p.omega0 := rfl

@[simp] lemma mergeGridImpedance_vGd (p : GridConnectedConverter) (lG rG : ℝ) :
    (p.mergeGridImpedance lG rG).vGd = p.vGd := rfl

@[simp] lemma mergeGridImpedance_vDcRef (p : GridConnectedConverter) (lG rG : ℝ) :
    (p.mergeGridImpedance lG rG).vDcRef = p.vDcRef := rfl

@[simp] lemma mergeGridImpedance_deltaRef (p : GridConnectedConverter) (lG rG : ℝ) :
    (p.mergeGridImpedance lG rG).deltaRef = p.deltaRef := rfl

@[simp] lemma mergeGridImpedance_modAmp (p : GridConnectedConverter) (lG rG : ℝ) :
    (p.mergeGridImpedance lG rG).modAmp = p.modAmp := rfl

@[simp] lemma mergeGridImpedance_kP (p : GridConnectedConverter) (lG rG : ℝ) :
    (p.mergeGridImpedance lG rG).kP = p.kP := rfl

@[simp] lemma mergeGridImpedance_kI (p : GridConnectedConverter) (lG rG : ℝ) :
    (p.mergeGridImpedance lG rG).kI = p.kI := rfl

@[simp] lemma mergeGridImpedance_kDc (p : GridConnectedConverter) (lG rG : ℝ) :
    (p.mergeGridImpedance lG rG).kDc = p.kDc := rfl

@[simp] lemma mergeGridImpedance_kAc (p : GridConnectedConverter) (lG rG : ℝ) :
    (p.mergeGridImpedance lG rG).kAc = p.kAc := rfl

end GridConnectedConverter

/-- Eliminating the intermediate PCC voltage `vPcc` from the series connection of the converter
output filter `(L, R)` and the equivalent grid impedance `(lG, rG)` in three-phase `abc`
coordinates yields the merged RL dynamics `(L + lG) • d(i_abc)/dt = v_s - (R + rG) • i_abc - v_g`.
-/
theorem weakGrid_series_impedance_merge {L R lG rG t : ℝ}
    {iAbc : ℝ → EuclideanSpace ℝ (Fin 3)} {iDot vS vPcc vG : EuclideanSpace ℝ (Fin 3)}
    (hi : HasDerivAt iAbc iDot t)
    (hFilter : L • iDot = vS - R • iAbc t - vPcc)
    (hGrid : lG • iDot = vPcc - rG • iAbc t - vG) :
    HasDerivAt (fun s ↦ (L + lG) • iAbc s) (vS - (R + rG) • iAbc t - vG) t ∧
      (L + lG) • iDot = vS - (R + rG) • iAbc t - vG := by
  have heq : (L + lG) • iDot = vS - (R + rG) • iAbc t - vG := by
    rw [add_smul, add_smul, hFilter, hGrid]
    abel
  refine ⟨?_, heq⟩
  rw [← heq]
  exact hi.const_smul (L + lG)

/-- Eliminating the intermediate PCC voltage `(vPccD, vPccQ)` from the coupled rotating
`dq`-coordinate equations of the output filter `(L, R)` and series grid impedance `(lG, rG)`
recovers `closedLoopField (p.mergeGridImpedance lG rG)` whenever `p.inductance + lG ≠ 0`. -/
theorem weakGrid_closedLoop_dq_merge (p : GridConnectedConverter) {lG rG : ℝ}
    (hL : p.inductance + lG ≠ 0) (x : EuclideanSpace ℝ (Fin 5))
    {iDDot iQDot vPccD vPccQ : ℝ}
    (hFilterD : p.inductance * iDDot =
      p.modAmp * x 2 * Real.cos (x 0) - p.resistance * x 3 -
        p.inductance * p.omega0 * x 4 - vPccD)
    (hFilterQ : p.inductance * iQDot =
      p.modAmp * x 2 * Real.sin (x 0) - p.resistance * x 4 +
        p.inductance * p.omega0 * x 3 - vPccQ)
    (hGridD : lG * iDDot = vPccD - rG * x 3 - lG * p.omega0 * x 4 - p.vGd)
    (hGridQ : lG * iQDot = vPccQ - rG * x 4 + lG * p.omega0 * x 3) :
    mkState (closedLoopField p x 0) (closedLoopField p x 1) (closedLoopField p x 2) iDDot iQDot =
      closedLoopField (p.mergeGridImpedance lG rG) x := by
  rw [closedLoopField_def (p.mergeGridImpedance lG rG), mkState_eq_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [closedLoopField_zero, GridConnectedConverter.mergeGridImpedance_kDc,
      GridConnectedConverter.mergeGridImpedance_vDcRef,
      GridConnectedConverter.mergeGridImpedance_kAc,
      GridConnectedConverter.mergeGridImpedance_deltaRef]
  · simp only [closedLoopField_one, GridConnectedConverter.mergeGridImpedance_vDcRef]
  · simp only [closedLoopField_two, GridConnectedConverter.mergeGridImpedance_kP,
      GridConnectedConverter.mergeGridImpedance_vDcRef,
      GridConnectedConverter.mergeGridImpedance_kI,
      GridConnectedConverter.mergeGridImpedance_gDc,
      GridConnectedConverter.mergeGridImpedance_modAmp,
      GridConnectedConverter.mergeGridImpedance_cDc]
  · simp only [GridConnectedConverter.mergeGridImpedance_modAmp,
      GridConnectedConverter.mergeGridImpedance_resistance,
      GridConnectedConverter.mergeGridImpedance_inductance,
      GridConnectedConverter.mergeGridImpedance_omega0,
      GridConnectedConverter.mergeGridImpedance_vGd]
    rw [eq_div_iff hL]
    linarith
  · simp only [GridConnectedConverter.mergeGridImpedance_modAmp,
      GridConnectedConverter.mergeGridImpedance_resistance,
      GridConnectedConverter.mergeGridImpedance_inductance,
      GridConnectedConverter.mergeGridImpedance_omega0]
    rw [eq_div_iff hL]
    linarith

/-! ### Power-Based HAC Approximation and Small-Signal Equivalence -/

/-- Linearized power-to-angle sensitivity factor $\alpha = (L + L_g) \omega_0 / (|v_s| |v_g|)$
under dominantly inductive grid impedance and regulated ac voltage magnitudes. -/
noncomputable def powerAngleGain (lTotal ω₀ vSMag vGMag : ℝ) : ℝ :=
  lTotal * ω₀ / (vSMag * vGMag)

/-- Definitional equation for `powerAngleGain`. -/
theorem powerAngleGain_def (lTotal ω₀ vSMag vGMag : ℝ) :
    powerAngleGain lTotal ω₀ vSMag vGMag = lTotal * ω₀ / (vSMag * vGMag) :=
  rfl

/-- Active power $p(\delta) = \frac{|v_s| |v_g|}{(L + L_g)\omega_0} \sin \delta$ transferred
across a lossless inductive ac interconnection. -/
noncomputable def inductiveActivePower (lTotal ω₀ vSMag vGMag δ : ℝ) : ℝ :=
  vSMag * vGMag / (lTotal * ω₀) * Real.sin δ

/-- Definitional equation for `inductiveActivePower`. -/
theorem inductiveActivePower_def (lTotal ω₀ vSMag vGMag δ : ℝ) :
    inductiveActivePower lTotal ω₀ vSMag vGMag δ =
      vSMag * vGMag / (lTotal * ω₀) * Real.sin δ :=
  rfl

/-- Exact lossless inductive power-angle identity $\sin \delta = \alpha \, p(\delta)$ for nonzero
total reactance $(L + L_g) \omega_0$ and nonzero ac voltage magnitude product $|v_s| |v_g|$. -/
theorem sin_eq_powerAngleGain_mul_power {lTotal ω₀ vSMag vGMag : ℝ}
    (hX : lTotal * ω₀ ≠ 0) (hV : vSMag * vGMag ≠ 0) (δ : ℝ) :
    Real.sin δ =
      powerAngleGain lTotal ω₀ vSMag vGMag *
        inductiveActivePower lTotal ω₀ vSMag vGMag δ := by
  rw [powerAngleGain_def, inductiveActivePower_def]
  have hmul :
      lTotal * ω₀ / (vSMag * vGMag) * (vSMag * vGMag / (lTotal * ω₀) * Real.sin δ) =
        ((lTotal * ω₀) / (lTotal * ω₀)) * ((vSMag * vGMag) / (vSMag * vGMag)) * Real.sin δ := by
    ring
  rw [hmul, div_self hX, div_self hV, one_mul, one_mul]

/-- Effective ac power-droop gain $\bar{\kappa}_{\mathrm{ac}} = \alpha \kappa_{\mathrm{ac}} / 2$
in the power-based HAC approximation. -/
noncomputable def approxHacAcGain (α kAc : ℝ) : ℝ :=
  α * kAc / 2

/-- Definitional equation for `approxHacAcGain`. -/
theorem approxHacAcGain_def (α kAc : ℝ) :
    approxHacAcGain α kAc = α * kAc / 2 :=
  rfl

/-- Power-based approximate hybrid angle control frequency law
$\omega = \omega_0 + \kappa_{\mathrm{dc}}(v_{\mathrm{dc}} - v_{\mathrm{dc},r})
- \bar{\kappa}_{\mathrm{ac}}(p - p_r)$. -/
noncomputable def approxHacFrequency (ω₀ kDc kAcBar vDcRef pRef vDc p : ℝ) : ℝ :=
  ω₀ + kDc * (vDc - vDcRef) - kAcBar * (p - pRef)

/-- Definitional equation for `approxHacFrequency`. -/
theorem approxHacFrequency_def (ω₀ kDc kAcBar vDcRef pRef vDc p : ℝ) :
    approxHacFrequency ω₀ kDc kAcBar vDcRef pRef vDc p =
      ω₀ + kDc * (vDc - vDcRef) - kAcBar * (p - pRef) :=
  rfl

/-- Trade-off form $\Delta \omega = \kappa_{\mathrm{dc}} \Delta v_{\mathrm{dc}}
- \bar{\kappa}_{\mathrm{ac}} \Delta p$ of the power-based approximate HAC law. -/
theorem approxHacFrequency_tradeoff (ω₀ kDc kAcBar vDcRef pRef vDc p : ℝ) :
    approxHacFrequency ω₀ kDc kAcBar vDcRef pRef vDc p - ω₀ =
      kDc * (vDc - vDcRef) - kAcBar * (p - pRef) := by
  rw [approxHacFrequency_def]
  ring

/-- Exact first-order (small-signal) equivalence at $(v_{\mathrm{dc},r}, p_r)$: under
$\delta(p) = \alpha p$ and $\delta_r = \alpha p_r$, the exact HAC law and its power-based
approximation have the same nominal value $\omega_0$ and the same Fréchet derivative
$(h_1, h_2) \mapsto \kappa_{\mathrm{dc}} h_1 - \bar{\kappa}_{\mathrm{ac}} h_2$. -/
theorem smallSignal_hac_approx_equiv (ω₀ kDc kAc α vDcRef pRef : ℝ) :
    let L : ℝ × ℝ →L[ℝ] ℝ :=
      kDc • ContinuousLinearMap.fst ℝ ℝ ℝ -
        approxHacAcGain α kAc • ContinuousLinearMap.snd ℝ ℝ ℝ
    (∀ h : ℝ × ℝ, L h = kDc * h.1 - approxHacAcGain α kAc * h.2) ∧
    hacFrequency ω₀ kDc kAc vDcRef (α * pRef) vDcRef (α * pRef) = ω₀ ∧
    approxHacFrequency ω₀ kDc (approxHacAcGain α kAc) vDcRef pRef vDcRef pRef = ω₀ ∧
    HasFDerivAt
      (fun u : ℝ × ℝ ↦ hacFrequency ω₀ kDc kAc vDcRef (α * pRef) u.1 (α * u.2))
      L (vDcRef, pRef) ∧
    HasFDerivAt
      (fun u : ℝ × ℝ ↦
        approxHacFrequency ω₀ kDc (approxHacAcGain α kAc) vDcRef pRef u.1 u.2)
      L (vDcRef, pRef) := by
  set L : ℝ × ℝ →L[ℝ] ℝ :=
    kDc • ContinuousLinearMap.fst ℝ ℝ ℝ -
      approxHacAcGain α kAc • ContinuousLinearMap.snd ℝ ℝ ℝ with hL_def
  have hfst : HasFDerivAt (fun u : ℝ × ℝ ↦ u.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (vDcRef, pRef) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun u : ℝ × ℝ ↦ u.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (vDcRef, pRef) :=
    hasFDerivAt_snd
  have hdc : HasFDerivAt (fun u : ℝ × ℝ ↦ ω₀ + kDc * (u.1 - vDcRef))
      (kDc • ContinuousLinearMap.fst ℝ ℝ ℝ) (vDcRef, pRef) := by
    have h0 := (hasFDerivAt_const ω₀ (vDcRef, pRef)).add
      ((hfst.sub_const vDcRef).const_mul kDc)
    rw [zero_add] at h0
    exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hExactDeriv : HasFDerivAt
      (fun u : ℝ × ℝ ↦ hacFrequency ω₀ kDc kAc vDcRef (α * pRef) u.1 (α * u.2))
      L (vDcRef, pRef) := by
    have harg : HasFDerivAt (fun u : ℝ × ℝ ↦ (α * u.2 - α * pRef) / 2)
        ((α / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (vDcRef, pRef) := by
      have h1 : HasFDerivAt (fun u : ℝ × ℝ ↦ (α * u.2 - α * pRef) * (1 / 2 : ℝ))
          ((1 / 2 : ℝ) • (α • ContinuousLinearMap.snd ℝ ℝ ℝ)) (vDcRef, pRef) :=
        ((hsnd.const_mul α).sub_const (α * pRef)).mul_const (1 / 2 : ℝ)
      have hL1 : (1 / 2 : ℝ) • (α • ContinuousLinearMap.snd ℝ ℝ ℝ) =
          (α / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        rw [smul_smul]
        congr 1
        ring
      rw [hL1] at h1
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
      ring
    have hsin : HasFDerivAt (fun u : ℝ × ℝ ↦ Real.sin ((α * u.2 - α * pRef) / 2))
        ((α / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (vDcRef, pRef) := by
      have hcomp := (Real.hasDerivAt_sin ((α * pRef - α * pRef) / 2)).comp_hasFDerivAt
        (vDcRef, pRef) harg
      have hzero : (α * pRef - α * pRef) / 2 = 0 := by ring
      rw [hzero, Real.cos_zero, one_smul] at hcomp
      exact hcomp
    have hac : HasFDerivAt (fun u : ℝ × ℝ ↦ kAc * Real.sin ((α * u.2 - α * pRef) / 2))
        (approxHacAcGain α kAc • ContinuousLinearMap.snd ℝ ℝ ℝ) (vDcRef, pRef) := by
      have hmul := hsin.const_mul kAc
      have hL2 : kAc • ((α / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
          approxHacAcGain α kAc • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        rw [approxHacAcGain_def, smul_smul]
        congr 1
        ring
      rw [hL2] at hmul
      exact hmul
    have hsub := hdc.sub hac
    rw [← hL_def] at hsub
    refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [hacFrequency_def]
  have hApproxDeriv : HasFDerivAt
      (fun u : ℝ × ℝ ↦
        approxHacFrequency ω₀ kDc (approxHacAcGain α kAc) vDcRef pRef u.1 u.2)
      L (vDcRef, pRef) := by
    have hac : HasFDerivAt (fun u : ℝ × ℝ ↦ approxHacAcGain α kAc * (u.2 - pRef))
        (approxHacAcGain α kAc • ContinuousLinearMap.snd ℝ ℝ ℝ) (vDcRef, pRef) :=
      (hsnd.sub_const pRef).const_mul (approxHacAcGain α kAc)
    have hsub := hdc.sub hac
    rw [← hL_def] at hsub
    refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [approxHacFrequency_def]
  refine ⟨?_, ?_, ?_, hExactDeriv, hApproxDeriv⟩
  · intro h
    simp [hL_def]
  · rw [hacFrequency_def]
    simp
  · rw [approxHacFrequency_def]
    simp

/-- Quantitative cubic error bound between exact HAC (under $\delta = \alpha p$ and
$\delta_r = \alpha p_r$) and its power-based approximation. -/
theorem approxHacFrequency_error_le (ω₀ kDc kAc α vDcRef pRef vDc p : ℝ) :
    |hacFrequency ω₀ kDc kAc vDcRef (α * pRef) vDc (α * p) -
      approxHacFrequency ω₀ kDc (approxHacAcGain α kAc) vDcRef pRef vDc p| ≤
      |kAc| * |α * (p - pRef)| ^ 3 / 48 := by
  have heq :
      hacFrequency ω₀ kDc kAc vDcRef (α * pRef) vDc (α * p) -
        approxHacFrequency ω₀ kDc (approxHacAcGain α kAc) vDcRef pRef vDc p =
      hacFrequency ω₀ 0 kAc vDcRef (α * pRef) vDc (α * pRef + α * (p - pRef)) -
        (ω₀ - (kAc * α / 2) * (p - pRef)) := by
    rw [hacFrequency_def, hacFrequency_def, approxHacFrequency_def, approxHacAcGain_def]
    have harg : α * pRef + α * (p - pRef) = α * p := by ring
    rw [harg]
    ring
  rw [heq]
  exact pureAc_hacFrequency_droop_error_le ω₀ kAc vDcRef (α * pRef) vDc α pRef p

/-- At $\delta = 0$ with reference angle $\delta_r = 0$, substituting the nonlinear lossless
inductive active power $p(\delta)$ into the approximate HAC law yields the same derivative
$-\kappa_{\mathrm{ac}} / 2$ with respect to $\delta$ as the exact HAC law. -/
theorem approxHacFrequency_inductivePower_hasDerivAt_zero
    {lTotal ω₀ vSMag vGMag : ℝ} (hX : lTotal * ω₀ ≠ 0) (hV : vSMag * vGMag ≠ 0)
    (kDc kAc vDcRef vDc : ℝ) :
    HasDerivAt
      (fun δ ↦ approxHacFrequency ω₀ kDc
        (approxHacAcGain (powerAngleGain lTotal ω₀ vSMag vGMag) kAc) vDcRef 0 vDc
        (inductiveActivePower lTotal ω₀ vSMag vGMag δ))
      (-(kAc / 2)) 0 ∧
    HasDerivAt
      (fun δ ↦ hacFrequency ω₀ kDc kAc vDcRef 0 vDc δ)
      (-(kAc / 2)) 0 := by
  constructor
  · have hfn :
        (fun δ ↦ approxHacFrequency ω₀ kDc
          (approxHacAcGain (powerAngleGain lTotal ω₀ vSMag vGMag) kAc) vDcRef 0 vDc
          (inductiveActivePower lTotal ω₀ vSMag vGMag δ)) =
        (fun δ ↦ ω₀ + kDc * (vDc - vDcRef) - (kAc / 2) * Real.sin δ) := by
      ext δ
      rw [approxHacFrequency_def, approxHacAcGain_def, sub_zero]
      have hmul :
          powerAngleGain lTotal ω₀ vSMag vGMag * kAc / 2 *
            inductiveActivePower lTotal ω₀ vSMag vGMag δ =
          (kAc / 2) *
            (powerAngleGain lTotal ω₀ vSMag vGMag *
              inductiveActivePower lTotal ω₀ vSMag vGMag δ) := by ring
      rw [hmul, ← sin_eq_powerAngleGain_mul_power hX hV δ]
    rw [hfn]
    have hd : HasDerivAt (fun δ ↦ ω₀ + kDc * (vDc - vDcRef) - (kAc / 2) * Real.sin δ)
        (0 - (kAc / 2) * Real.cos 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (ω₀ + kDc * (vDc - vDcRef))).sub
        ((Real.hasDerivAt_sin 0).const_mul (kAc / 2))
    simpa only [Real.cos_zero, mul_one, zero_sub] using hd
  · have harg : HasDerivAt (fun δ : ℝ ↦ (δ - 0) / 2) (1 / 2) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).sub_const (0 : ℝ)).div_const 2
    have hsin : HasDerivAt (fun δ : ℝ ↦ Real.sin ((δ - 0) / 2))
        (Real.cos ((0 - 0) / 2) * (1 / 2)) 0 :=
      harg.sin
    have hd := (hasDerivAt_const (0 : ℝ) (ω₀ + kDc * (vDc - vDcRef))).sub (hsin.const_mul kAc)
    have hval : 0 - kAc * (Real.cos ((0 - 0) / 2) * (1 / 2)) = -(kAc / 2) := by
      rw [sub_self, zero_div, Real.cos_zero]
      ring
    rw [hval] at hd
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun δ ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [hacFrequency_def]

/-! ### Variant 1: Fully Multi-Variable Control Architecture -/

section Multivariable

variable {E_dc E_ac : Type*} [NormedAddCommGroup E_dc] [NormedSpace ℝ E_dc]
  [NormedAddCommGroup E_ac] [NormedSpace ℝ E_ac]

/-- Generic fully multi-variable closed-loop vector field coupling dc states `E_dc` and ac states
`E_ac` through internal controllers `g11`, `g22` and cross-subsystem couplings `g12`, `g21`. -/
def multivariableField
    (fDc : E_dc → E_ac → E_dc) (fAc : E_dc → E_ac → E_ac)
    (g11 : E_dc → E_dc) (g12 : E_ac → E_dc)
    (g21 : E_dc → E_ac) (g22 : E_ac → E_ac)
    (kDc kAcToDc kDcToAc kAc : ℝ) (x : E_dc × E_ac) : E_dc × E_ac :=
  (fDc x.1 x.2 + kDc • g11 x.1 + kAcToDc • g12 x.2,
    fAc x.1 x.2 + kDcToAc • g21 x.1 + kAc • g22 x.2)

/-- Definitional equation for `multivariableField`. -/
theorem multivariableField_def
    (fDc : E_dc → E_ac → E_dc) (fAc : E_dc → E_ac → E_ac)
    (g11 : E_dc → E_dc) (g12 : E_ac → E_dc)
    (g21 : E_dc → E_ac) (g22 : E_ac → E_ac)
    (kDc kAcToDc kDcToAc kAc : ℝ) (x : E_dc × E_ac) :
    multivariableField fDc fAc g11 g12 g21 g22 kDc kAcToDc kDcToAc kAc x =
      (fDc x.1 x.2 + kDc • g11 x.1 + kAcToDc • g12 x.2,
        fAc x.1 x.2 + kDcToAc • g21 x.1 + kAc • g22 x.2) :=
  rfl

@[simp]
theorem multivariableField_fst
    (fDc : E_dc → E_ac → E_dc) (fAc : E_dc → E_ac → E_ac)
    (g11 : E_dc → E_dc) (g12 : E_ac → E_dc)
    (g21 : E_dc → E_ac) (g22 : E_ac → E_ac)
    (kDc kAcToDc kDcToAc kAc : ℝ) (x : E_dc × E_ac) :
    (multivariableField fDc fAc g11 g12 g21 g22 kDc kAcToDc kDcToAc kAc x).1 =
      fDc x.1 x.2 + kDc • g11 x.1 + kAcToDc • g12 x.2 :=
  rfl

@[simp]
theorem multivariableField_snd
    (fDc : E_dc → E_ac → E_dc) (fAc : E_dc → E_ac → E_ac)
    (g11 : E_dc → E_dc) (g12 : E_ac → E_dc)
    (g21 : E_dc → E_ac) (g22 : E_ac → E_ac)
    (kDc kAcToDc kDcToAc kAc : ℝ) (x : E_dc × E_ac) :
    (multivariableField fDc fAc g11 g12 g21 g22 kDc kAcToDc kDcToAc kAc x).2 =
      fAc x.1 x.2 + kDcToAc • g21 x.1 + kAc • g22 x.2 :=
  rfl

/-- A trajectory `(xDc, xAc)` solves the product ODE driven by `multivariableField` at time `t` if
and only if `xDc` and `xAc` satisfy the coupled dc and ac subsystem differential equations. -/
theorem hasDerivAt_multivariableField_iff
    {fDc : E_dc → E_ac → E_dc} {fAc : E_dc → E_ac → E_ac}
    {g11 : E_dc → E_dc} {g12 : E_ac → E_dc}
    {g21 : E_dc → E_ac} {g22 : E_ac → E_ac}
    {kDc kAcToDc kDcToAc kAc t : ℝ}
    {xDc : ℝ → E_dc} {xAc : ℝ → E_ac} :
    HasDerivAt (fun s ↦ (xDc s, xAc s))
      (multivariableField fDc fAc g11 g12 g21 g22 kDc kAcToDc kDcToAc kAc (xDc t, xAc t)) t ↔
      HasDerivAt xDc
        (fDc (xDc t) (xAc t) + kDc • g11 (xDc t) + kAcToDc • g12 (xAc t)) t ∧
      HasDerivAt xAc
        (fAc (xDc t) (xAc t) + kDcToAc • g21 (xDc t) + kAc • g22 (xAc t)) t := by
  constructor
  · intro h
    exact ⟨(ContinuousLinearMap.fst ℝ E_dc E_ac).hasFDerivAt.comp_hasDerivAt t h,
      (ContinuousLinearMap.snd ℝ E_dc E_ac).hasFDerivAt.comp_hasDerivAt t h⟩
  · rintro ⟨hDc, hAc⟩
    exact hDc.prodMk hAc

end Multivariable

/-- Continuous linear equivalence splitting the five-dimensional converter state
$(\delta, \zeta, v_{\mathrm{dc}}, i_d, i_q) \in \mathbb{R}^5$ into dc states
$(\zeta, v_{\mathrm{dc}}) \in \mathbb{R}^2$ and ac states
$(\delta, i_d, i_q) \in \mathbb{R}^3$. -/
noncomputable def stateSplitEquiv :
    EuclideanSpace ℝ (Fin 5) ≃L[ℝ] (ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ ((x 1, x 2), (x 0, x 3, x 4))
      invFun := fun y ↦ mkState y.2.1 y.1.1 y.1.2 y.2.2.1 y.2.2.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ mkState_eta x
      right_inv := fun _ ↦ rfl }

/-- Definitional equation for `stateSplitEquiv`. -/
theorem stateSplitEquiv_def (x : EuclideanSpace ℝ (Fin 5)) :
    stateSplitEquiv x = ((x 1, x 2), (x 0, x 3, x 4)) :=
  rfl

@[simp]
theorem stateSplitEquiv_apply (x : EuclideanSpace ℝ (Fin 5)) :
    stateSplitEquiv x = ((x 1, x 2), (x 0, x 3, x 4)) :=
  rfl

@[simp]
theorem stateSplitEquiv_symm_apply (y : (ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    stateSplitEquiv.symm y = mkState y.2.1 y.1.1 y.1.2 y.2.2.1 y.2.2.2 :=
  rfl

/-- Under `stateSplitEquiv`, the five-dimensional closed-loop HAC vector field `closedLoopField p`
is an exact instance of `multivariableField` on `E_dc = ℝ × ℝ` and `E_ac = ℝ × ℝ × ℝ`, with
zero ac-to-dc coupling ($\kappa_{\mathrm{ac}\to\mathrm{dc}} = 0$), dc-to-ac coupling gain
$\kappa_{\mathrm{dc}\to\mathrm{ac}} = \kappa_{\mathrm{dc}}$, and ac gain
$\kappa_{\mathrm{ac}}$. -/
theorem closedLoopField_eq_multivariableField (p : GridConnectedConverter)
    (x : EuclideanSpace ℝ (Fin 5)) :
    stateSplitEquiv (closedLoopField p x) =
      multivariableField
        (fun xDc xAc ↦
          (0,
            (-p.gDc * xDc.2 -
              p.modAmp * (xAc.2.1 * Real.cos xAc.1 + xAc.2.2 * Real.sin xAc.1)) / p.cDc))
        (fun xDc xAc ↦
          (0,
            (p.modAmp * xDc.2 * Real.cos xAc.1 - p.resistance * xAc.2.1 -
              p.inductance * p.omega0 * xAc.2.2 - p.vGd) / p.inductance,
            (p.modAmp * xDc.2 * Real.sin xAc.1 - p.resistance * xAc.2.2 +
              p.inductance * p.omega0 * xAc.2.1) / p.inductance))
        (fun xDc ↦ (xDc.2 - p.vDcRef, (-p.kP * (xDc.2 - p.vDcRef) - p.kI * xDc.1) / p.cDc))
        (fun _ ↦ 0)
        (fun xDc ↦ (xDc.2 - p.vDcRef, 0, 0))
        (fun xAc ↦ (-Real.sin ((xAc.1 - p.deltaRef) / 2), 0, 0))
        1 0 p.kDc p.kAc
        (stateSplitEquiv x) := by
  ext
  · simp only [stateSplitEquiv_apply, multivariableField_fst, closedLoopField_one,
      Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
    ring
  · simp only [stateSplitEquiv_apply, multivariableField_fst, closedLoopField_two,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
    ring
  · simp only [stateSplitEquiv_apply, multivariableField_snd, closedLoopField_zero,
      Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring
  · simp only [stateSplitEquiv_apply, multivariableField_snd, closedLoopField_three,
      Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    ring
  · simp only [stateSplitEquiv_apply, multivariableField_snd, closedLoopField_four,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring

/-! ### Variant 2: Inverse Tangent (Arctan) HAC Variants -/

/-- Inverse-tangent angle-based HAC frequency law replacing the sinusoidal ac synchronization
term with $\tan^{-1}(\delta - \delta_r)$. -/
noncomputable def arctanAngleHacFrequency (ω₀ kDc kAc vDcRef δRef vDc δ : ℝ) : ℝ :=
  ω₀ + kDc * (vDc - vDcRef) - kAc * Real.arctan (δ - δRef)

/-- Definitional equation for `arctanAngleHacFrequency`. -/
theorem arctanAngleHacFrequency_def (ω₀ kDc kAc vDcRef δRef vDc δ : ℝ) :
    arctanAngleHacFrequency ω₀ kDc kAc vDcRef δRef vDc δ =
      ω₀ + kDc * (vDc - vDcRef) - kAc * Real.arctan (δ - δRef) :=
  rfl

/-- Inverse-tangent power-based hybrid angle control frequency law
$\omega = \omega_0 + \kappa_{\mathrm{dc}}(v_{\mathrm{dc}} - v_{\mathrm{dc},r})
- \kappa_{\mathrm{ac},1} \tan^{-1}(\kappa_{\mathrm{ac},2}(p - p_r))$. -/
noncomputable def arctanPowerHacFrequency (ω₀ kDc kAc₁ kAc₂ vDcRef pRef vDc p : ℝ) : ℝ :=
  ω₀ + kDc * (vDc - vDcRef) - kAc₁ * Real.arctan (kAc₂ * (p - pRef))

/-- Definitional equation for `arctanPowerHacFrequency`. -/
theorem arctanPowerHacFrequency_def (ω₀ kDc kAc₁ kAc₂ vDcRef pRef vDc p : ℝ) :
    arctanPowerHacFrequency ω₀ kDc kAc₁ kAc₂ vDcRef pRef vDc p =
      ω₀ + kDc * (vDc - vDcRef) - kAc₁ * Real.arctan (kAc₂ * (p - pRef)) :=
  rfl

/-- At the reference operating point $(v_{\mathrm{dc},r}, p_r)$, `arctanPowerHacFrequency`
evaluates to the nominal frequency $\omega_0$. -/
theorem arctanPowerHacFrequency_eq_omega0_at_ref (ω₀ kDc kAc₁ kAc₂ vDcRef pRef : ℝ) :
    arctanPowerHacFrequency ω₀ kDc kAc₁ kAc₂ vDcRef pRef vDcRef pRef = ω₀ := by
  rw [arctanPowerHacFrequency_def]
  simp

/-- For nonzero gain $\kappa_{\mathrm{ac},1}$, the ac frequency deviation term of the arctan
power-based HAC law is globally bounded strictly by $|\kappa_{\mathrm{ac},1}| \cdot \pi / 2$. -/
theorem arctanPowerHacFrequency_bounded_ac_term {kAc₁ : ℝ} (hkAc₁ : kAc₁ ≠ 0)
    (kAc₂ pRef p : ℝ) :
    |kAc₁ * Real.arctan (kAc₂ * (p - pRef))| < |kAc₁| * (Real.pi / 2) := by
  have hatan : |Real.arctan (kAc₂ * (p - pRef))| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  rw [abs_mul]
  exact mul_lt_mul_of_pos_left hatan (abs_pos.mpr hkAc₁)

/-- At $p = p_r$, the derivative of `arctanPowerHacFrequency` with respect to active power $p$
equals $-(\kappa_{\mathrm{ac},1} \kappa_{\mathrm{ac},2})$, matching linear power-frequency droop
with effective slope $\kappa_{\mathrm{ac},1} \kappa_{\mathrm{ac},2}$. -/
theorem arctanPowerHacFrequency_hasDerivAt_power (ω₀ kDc kAc₁ kAc₂ vDcRef pRef vDc : ℝ) :
    HasDerivAt
      (fun p ↦ arctanPowerHacFrequency ω₀ kDc kAc₁ kAc₂ vDcRef pRef vDc p)
      (-(kAc₁ * kAc₂)) pRef := by
  have hlin : HasDerivAt (fun p : ℝ ↦ kAc₂ * (p - pRef)) kAc₂ pRef := by
    simpa only [mul_one] using ((hasDerivAt_id' pRef).sub_const pRef).const_mul kAc₂
  have hatan : HasDerivAt (fun p : ℝ ↦ Real.arctan (kAc₂ * (p - pRef)))
      (1 / (1 + (kAc₂ * (pRef - pRef)) ^ 2) * kAc₂) pRef :=
    hlin.arctan
  have hd := (hasDerivAt_const pRef (ω₀ + kDc * (vDc - vDcRef))).sub (hatan.const_mul kAc₁)
  have hval : 0 - kAc₁ * (1 / (1 + (kAc₂ * (pRef - pRef)) ^ 2) * kAc₂) = -(kAc₁ * kAc₂) := by
    rw [sub_self, mul_zero]
    norm_num
  rw [hval] at hd
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [arctanPowerHacFrequency_def]

/-- For strictly positive gains $\kappa_{\mathrm{ac},1}, \kappa_{\mathrm{ac},2} > 0$,
`arctanPowerHacFrequency` is strictly antitone in active power $p$. -/
theorem arctanPowerHacFrequency_strictAnti_power {kAc₁ kAc₂ : ℝ} (hk₁ : 0 < kAc₁) (hk₂ : 0 < kAc₂)
    (ω₀ kDc vDcRef pRef vDc : ℝ) :
    StrictAnti (fun p ↦ arctanPowerHacFrequency ω₀ kDc kAc₁ kAc₂ vDcRef pRef vDc p) := by
  intro p₁ p₂ hlt
  simp only [arctanPowerHacFrequency_def]
  have harg : kAc₂ * (p₁ - pRef) < kAc₂ * (p₂ - pRef) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right hlt pRef) hk₂
  have hatan : Real.arctan (kAc₂ * (p₁ - pRef)) < Real.arctan (kAc₂ * (p₂ - pRef)) :=
    Real.arctan_strictMono harg
  nlinarith

/-- For strictly positive gain $\kappa_{\mathrm{ac}} > 0$, `arctanAngleHacFrequency` is strictly
antitone in the relative angle $\delta$. -/
theorem arctanAngleHacFrequency_strictAnti_angle {kAc : ℝ} (hkAc : 0 < kAc)
    (ω₀ kDc vDcRef δRef vDc : ℝ) :
    StrictAnti (fun δ ↦ arctanAngleHacFrequency ω₀ kDc kAc vDcRef δRef vDc δ) := by
  intro δ₁ δ₂ hlt
  simp only [arctanAngleHacFrequency_def]
  have hatan : Real.arctan (δ₁ - δRef) < Real.arctan (δ₂ - δRef) :=
    Real.arctan_strictMono (sub_lt_sub_right hlt δRef)
  nlinarith

/-- For nonzero ac gain $\kappa_{\mathrm{ac}}$ and $v_{\mathrm{dc}} = v_{\mathrm{dc},r}$,
`arctanAngleHacFrequency` equals $\omega_0$ if and only if $\delta = \delta_r$, eliminating the
$2\pi$-periodic multiplicity of zeros of the sinusoidal synchronization term. -/
theorem arctanAngleHacFrequency_eq_omega0_iff_at_vDcRef {kAc : ℝ} (hkAc : kAc ≠ 0)
    (ω₀ kDc vDcRef δRef δ : ℝ) :
    arctanAngleHacFrequency ω₀ kDc kAc vDcRef δRef vDcRef δ = ω₀ ↔ δ = δRef := by
  rw [arctanAngleHacFrequency_def]
  constructor
  · intro h
    have hmul : kAc * Real.arctan (δ - δRef) = 0 := by linarith
    have hatan : Real.arctan (δ - δRef) = 0 := (mul_eq_zero.mp hmul).resolve_left hkAc
    have hsub : δ - δRef = 0 := Real.arctan_strictMono.injective (by simpa using hatan)
    linarith
  · rintro rfl
    simp

/-! ### Variant 3: Energy-Like (Quadratic DC) HAC Variant -/

/-- Energy-like HAC frequency law replacing the linear dc voltage deviation with the quadratic
term $(v_{\mathrm{dc}} - v_{\mathrm{dc},r})^2$. -/
noncomputable def energyLikeHacFrequency (ω₀ kDc kAc vDcRef δRef vDc δ : ℝ) : ℝ :=
  ω₀ + kDc * (vDc - vDcRef) ^ 2 - kAc * Real.sin ((δ - δRef) / 2)

/-- Definitional equation for `energyLikeHacFrequency`. -/
theorem energyLikeHacFrequency_def (ω₀ kDc kAc vDcRef δRef vDc δ : ℝ) :
    energyLikeHacFrequency ω₀ kDc kAc vDcRef δRef vDc δ =
      ω₀ + kDc * (vDc - vDcRef) ^ 2 - kAc * Real.sin ((δ - δRef) / 2) :=
  rfl

/-- At the reference operating point $(v_{\mathrm{dc},r}, \delta_r)$, `energyLikeHacFrequency`
evaluates to the nominal frequency $\omega_0$. -/
theorem energyLikeHacFrequency_eq_omega0_at_ref (ω₀ kDc kAc vDcRef δRef : ℝ) :
    energyLikeHacFrequency ω₀ kDc kAc vDcRef δRef vDcRef δRef = ω₀ := by
  rw [energyLikeHacFrequency_def]
  simp

/-- Expansion of the dc-link potential energy deviation around $v_{\mathrm{dc},r}$ into quadratic
and linear terms in $v_{\mathrm{dc}} - v_{\mathrm{dc},r}$. -/
theorem dcPotentialEnergy_sub_eq (cDc vDcRef vDc : ℝ) :
    dcPotentialEnergy cDc vDc - dcPotentialEnergy cDc vDcRef =
      (cDc / 2) * (vDc - vDcRef) ^ 2 + cDc * vDcRef * (vDc - vDcRef) := by
  rw [dcPotentialEnergy_def, dcPotentialEnergy_def]
  ring

/-- For strictly positive gain $\kappa_{\mathrm{dc}} > 0$, the quadratic dc term in
`energyLikeHacFrequency` is everywhere nonnegative and strictly positive whenever
$v_{\mathrm{dc}} \neq v_{\mathrm{dc},r}$. -/
theorem energyLikeHacFrequency_ge_of_vDc_ne {kDc : ℝ} (hkDc : 0 < kDc)
    (ω₀ kAc vDcRef δRef vDc δ : ℝ) :
    0 ≤ kDc * (vDc - vDcRef) ^ 2 ∧
      energyLikeHacFrequency ω₀ kDc kAc vDcRef δRef vDcRef δ ≤
        energyLikeHacFrequency ω₀ kDc kAc vDcRef δRef vDc δ ∧
      (vDc ≠ vDcRef →
        0 < kDc * (vDc - vDcRef) ^ 2 ∧
        energyLikeHacFrequency ω₀ kDc kAc vDcRef δRef vDcRef δ <
          energyLikeHacFrequency ω₀ kDc kAc vDcRef δRef vDc δ) := by
  have hnonneg : 0 ≤ kDc * (vDc - vDcRef) ^ 2 := by positivity
  refine ⟨hnonneg, ?_, ?_⟩
  · rw [energyLikeHacFrequency_def, energyLikeHacFrequency_def]
    linarith
  · intro hne
    have hsub : vDc - vDcRef ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < kDc * (vDc - vDcRef) ^ 2 := mul_pos hkDc (sq_pos_of_ne_zero hsub)
    refine ⟨hpos, ?_⟩
    rw [energyLikeHacFrequency_def, energyLikeHacFrequency_def]
    linarith

/-- The derivative of `energyLikeHacFrequency` with respect to $v_{\mathrm{dc}}$ vanishes at the
reference voltage $v_{\mathrm{dc}} = v_{\mathrm{dc},r}$. -/
theorem energyLikeHacFrequency_hasDerivAt_vDcRef (ω₀ kDc kAc vDcRef δRef δ : ℝ) :
    HasDerivAt (fun vDc ↦ energyLikeHacFrequency ω₀ kDc kAc vDcRef δRef vDc δ) 0 vDcRef := by
  have hsq : HasDerivAt (fun vDc : ℝ ↦ (vDc - vDcRef) ^ 2)
      (2 * (vDcRef - vDcRef) ^ (2 - 1) * 1) vDcRef :=
    ((hasDerivAt_id' vDcRef).sub_const vDcRef).pow 2
  have hd :=
    ((hasDerivAt_const vDcRef ω₀).add (hsq.const_mul kDc)).sub
      (hasDerivAt_const vDcRef (kAc * Real.sin ((δ - δRef) / 2)))
  have hval : 0 + kDc * (2 * (vDcRef - vDcRef) ^ (2 - 1) * 1) - 0 = 0 := by
    norm_num
  rw [hval] at hd
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun vDc ↦ ?_)
  dsimp only [Pi.sub_apply, Pi.add_apply]
  rw [energyLikeHacFrequency_def]

end HybridAngleControl

end
