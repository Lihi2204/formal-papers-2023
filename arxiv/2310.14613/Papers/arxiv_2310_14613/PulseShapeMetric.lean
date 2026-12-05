module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Borisevich, "Optimal Modulation
   Current for Gain-Switching Lasers", arXiv:2310.14613 (v1), https://arxiv.org/abs/2310.14613.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Optical Pulse Shape Metric

Formalization of Section 3 (Sections 3.1 and 3.2) of Alex Borisevich,
*Optimal Modulation Current for Gain-Switching Lasers* (`arXiv:2310.14613v1`), covering:

- Continuous-time optical pulse shape metric $\rho[f]$ on $[0, T]$ and on $\mathbb{R}$,
  defined as peak amplitude normalized by pulse energy ($\|f\|_\infty / \|f\|_1$).
- Discrete-time optical pulse shape metric $\rho[y]$ for uniformly sampled signals.
- Elementary properties of $\rho$: Dirac-delta limit $\rho[\delta_\varepsilon] \to \infty$,
  rectangular pulse value $\rho[1_{[0, T]}] = 1 / T$, strict monotonicity in peak amplitude at
  fixed energy, and strict antitonicity in energy at fixed peak amplitude.
- System-response properties for non-negative signals: scale invariance $\rho[k \cdot f] = \rho[f]$,
  Young's $L^\infty$ convolution bound $\|h * f\|_\infty \le \|f\|_\infty \|h\|_1$,
  Fubini's $L^1$ convolution identity $\|h * f\|_1 = \|f\|_1 \|h\|_1$, the LTI pulse-degradation
  inequality $\rho[h * f] \le \rho[f]$, and preservation of $\rho$-optimality under LTI filtering.

All theorems are proved under standard Lean axioms.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2310_14613

public section

/-! ## Definitions of the Optical Pulse Shape Metric -/

/-- Continuous-time optical pulse shape metric $\rho[f]$ on $[0, T]$, defined as the ratio of
the peak amplitude $\sup_{t \in [0, T]} f(t)$ to the pulse energy $\int_0^T f(t)\,dt$. -/
noncomputable def pulseMetricOn (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  (sSup (f '' Icc 0 T)) / ∫ t in (0 : ℝ)..T, f t

/-- Unapplied definitional equation for `pulseMetricOn`. -/
theorem pulseMetricOn_def :
    pulseMetricOn = fun f T ↦ (sSup (f '' Icc 0 T)) / ∫ t in (0 : ℝ)..T, f t := by
  unfold pulseMetricOn
  rfl

/-- Definitional simplification for `pulseMetricOn`. -/
@[simp]
theorem pulseMetricOn_apply (f : ℝ → ℝ) (T : ℝ) :
    pulseMetricOn f T = (sSup (f '' Icc 0 T)) / ∫ t in (0 : ℝ)..T, f t := by
  unfold pulseMetricOn
  rfl

/-- Discrete-time optical pulse shape metric $\rho[y]$ for uniformly sampled signal values
$y_0, \dots, y_{n-1}$ with sampling interval $\Delta T$. -/
noncomputable def discretePulseMetric {n : ℕ} [NeZero n] (y : Fin n → ℝ) (ΔT : ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty y) / (ΔT * ∑ k : Fin n, y k)

/-- Unapplied definitional equation for `discretePulseMetric`. -/
theorem discretePulseMetric_def {n : ℕ} [NeZero n] :
    discretePulseMetric (n := n) =
      fun y ΔT ↦ (Finset.univ.sup' Finset.univ_nonempty y) / (ΔT * ∑ k : Fin n, y k) := by
  unfold discretePulseMetric
  rfl

/-- Definitional simplification for `discretePulseMetric`. -/
@[simp]
theorem discretePulseMetric_apply {n : ℕ} [NeZero n] (y : Fin n → ℝ) (ΔT : ℝ) :
    discretePulseMetric y ΔT =
      (Finset.univ.sup' Finset.univ_nonempty y) / (ΔT * ∑ k : Fin n, y k) := by
  unfold discretePulseMetric
  rfl

/-- Essential-supremum / $L^1$-norm optical pulse shape metric
$\rho[f] = \|f\|_\infty / \|f\|_1$ on $\mathbb{R}$ with respect to Lebesgue measure. -/
noncomputable def pulseMetric (f : ℝ → ℝ) : ℝ :=
  (eLpNorm f ⊤ volume).toReal / (eLpNorm f 1 volume).toReal

/-- Unapplied definitional equation for `pulseMetric`. -/
theorem pulseMetric_def :
    pulseMetric = fun f ↦ (eLpNorm f ⊤ volume).toReal / (eLpNorm f 1 volume).toReal := by
  unfold pulseMetric
  rfl

/-- Definitional simplification for `pulseMetric`. -/
@[simp]
theorem pulseMetric_apply (f : ℝ → ℝ) :
    pulseMetric f = (eLpNorm f ⊤ volume).toReal / (eLpNorm f 1 volume).toReal := by
  unfold pulseMetric
  rfl

/-- Unit-amplitude rectangular pulse supported on $[0, T]$. -/
noncomputable def rectPulse (T : ℝ) (t : ℝ) : ℝ :=
  indicator (Icc 0 T) (fun _ ↦ (1 : ℝ)) t

/-- Unapplied definitional equation for `rectPulse`. -/
theorem rectPulse_def (T : ℝ) :
    rectPulse T = indicator (Icc 0 T) (fun _ ↦ (1 : ℝ)) := by
  unfold rectPulse
  rfl

/-- Definitional simplification for `rectPulse`. -/
@[simp]
theorem rectPulse_apply (T : ℝ) (t : ℝ) :
    rectPulse T t = indicator (Icc 0 T) (fun _ ↦ (1 : ℝ)) t := by
  unfold rectPulse
  rfl

/-- Unit-area rectangular Dirac-delta approximation of width $\varepsilon$ and height
$1 / \varepsilon$ supported on $[0, \varepsilon]$. -/
noncomputable def deltaApproxPulse (ε : ℝ) (t : ℝ) : ℝ :=
  indicator (Icc 0 ε) (fun _ ↦ (1 / ε : ℝ)) t

/-- Unapplied definitional equation for `deltaApproxPulse`. -/
theorem deltaApproxPulse_def (ε : ℝ) :
    deltaApproxPulse ε = indicator (Icc 0 ε) (fun _ ↦ (1 / ε : ℝ)) := by
  unfold deltaApproxPulse
  rfl

/-- Definitional simplification for `deltaApproxPulse`. -/
@[simp]
theorem deltaApproxPulse_apply (ε : ℝ) (t : ℝ) :
    deltaApproxPulse ε t = indicator (Icc 0 ε) (fun _ ↦ (1 / ε : ℝ)) t := by
  unfold deltaApproxPulse
  rfl

/-! ## Private Helper Lemmas -/

private theorem sSup_image_mul_left_of_pos {S : Set ℝ} (hS : S.Nonempty) {k : ℝ} (hk : 0 < k) :
    sSup ((fun x ↦ k * x) '' S) = k * sSup S := by
  by_cases hBdd : BddAbove S
  · have hBdd' : BddAbove ((fun x ↦ k * x) '' S) := by
      rcases hBdd with ⟨b, hb⟩
      refine ⟨k * b, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (hb hx) hk.le
    refine le_antisymm ?_ ?_
    · refine csSup_le (hS.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hBdd hx) hk.le
    · rw [← le_div_iff₀' hk]
      refine csSup_le hS fun x hx ↦ ?_
      rw [le_div_iff₀' hk]
      exact le_csSup hBdd' ⟨x, hx, rfl⟩
  · have hNotBdd' : ¬ BddAbove ((fun x ↦ k * x) '' S) := by
      rintro ⟨b, hb⟩
      refine hBdd ⟨b / k, fun x hx ↦ ?_⟩
      rw [le_div_iff₀' hk]
      exact hb ⟨x, hx, rfl⟩
    rw [Real.sSup_of_not_bddAbove hNotBdd', Real.sSup_of_not_bddAbove hBdd, mul_zero]

private theorem eLpNorm_one_toReal_eq_integral {g : ℝ → ℝ} (hg : Integrable g volume)
    (hg_nonneg : ∀ t, 0 ≤ g t) :
    (eLpNorm g 1 volume).toReal = ∫ t, g t := by
  rw [eLpNorm_one_eq_lintegral_eNorm]
  · have h_eq : (fun t ↦ ‖g t‖ₑ) = fun t ↦ ENNReal.ofReal (g t) :=
      funext fun t ↦ Real.eNorm_of_nonneg (hg_nonneg t)
    have hint : ∫ t, g t = (∫⁻ t, ENNReal.ofReal (g t) ∂volume).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nonneg) hg.aestronglyMeasurable
    rw [h_eq, hint]
  · exact hg.aestronglyMeasurable

private theorem convolution_nonneg {u v : ℝ → ℝ} (hu : ∀ t, 0 ≤ u t) (hv : ∀ t, 0 ≤ v t) (x : ℝ) :
    0 ≤ MeasureTheory.convolution u v (ContinuousLinearMap.mul ℝ ℝ) volume x := by
  rw [MeasureTheory.convolution_mul]
  exact integral_nonneg fun t ↦ mul_nonneg (hu t) (hv (x - t))

private theorem convolution_assoc_ae {u v w : ℝ → ℝ} (hu : Integrable u volume)
    (hv : Integrable v volume) (hw : Integrable w volume) :
    MeasureTheory.convolution
      (MeasureTheory.convolution u v (ContinuousLinearMap.mul ℝ ℝ) volume)
      w (ContinuousLinearMap.mul ℝ ℝ) volume =ᵐ[volume]
    MeasureTheory.convolution u
      (MeasureTheory.convolution v w (ContinuousLinearMap.mul ℝ ℝ) volume)
      (ContinuousLinearMap.mul ℝ ℝ) volume := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hL : ∀ (x y z : ℝ), L (L x y) z = L x (L y z) := fun x y z ↦ by simp [L, mul_assoc]
  have huv : ∀ᵐ y ∂volume, ConvolutionExistsAt u v y L volume := hu.ae_convolution_exists L hv
  have hvw : ∀ᵐ x ∂volume, ConvolutionExistsAt (fun x ↦ ‖v x‖) (fun x ↦ ‖w x‖) x L volume :=
    hv.norm.ae_convolution_exists L hw.norm
  have hvw_int :
      Integrable (MeasureTheory.convolution (fun x ↦ ‖v x‖) (fun x ↦ ‖w x‖) L volume) volume :=
    hv.norm.integrable_convolution L hw.norm
  have huvw :
      ∀ᵐ x₀ ∂volume,
        ConvolutionExistsAt (fun x ↦ ‖u x‖)
          (MeasureTheory.convolution (fun x ↦ ‖v x‖) (fun x ↦ ‖w x‖) L volume) x₀ L volume :=
    hu.norm.ae_convolution_exists L hvw_int
  filter_upwards [huvw] with x₀ hx₀
  exact MeasureTheory.convolution_assoc L L L L hL
    hu.aestronglyMeasurable hv.aestronglyMeasurable hw.aestronglyMeasurable huv hvw hx₀

private theorem convolution_left_comm_ae {u v w : ℝ → ℝ} (hu : Integrable u volume)
    (hv : Integrable v volume) (hw : Integrable w volume) :
    MeasureTheory.convolution u
      (MeasureTheory.convolution v w (ContinuousLinearMap.mul ℝ ℝ) volume)
      (ContinuousLinearMap.mul ℝ ℝ) volume =ᵐ[volume]
    MeasureTheory.convolution v
      (MeasureTheory.convolution u w (ContinuousLinearMap.mul ℝ ℝ) volume)
      (ContinuousLinearMap.mul ℝ ℝ) volume := by
  have hsymm :
      MeasureTheory.convolution u v (ContinuousLinearMap.mul ℝ ℝ) volume =
        MeasureTheory.convolution v u (ContinuousLinearMap.mul ℝ ℝ) volume :=
    MeasureTheory.convolution_symm (ContinuousLinearMap.mul ℝ ℝ) (by ext; simp)
  refine (convolution_assoc_ae hu hv hw).symm.trans ?_
  rw [hsymm]
  exact convolution_assoc_ae hv hu hw

private theorem pulseMetric_congr_ae {f₁ f₂ : ℝ → ℝ} (h : f₁ =ᵐ[volume] f₂) :
    pulseMetric f₁ = pulseMetric f₂ := by
  simp only [pulseMetric_apply, eLpNorm_congr_ae h]

/-! ## Mathematical Properties of $\rho$ (Section 3.1) -/

/-- For a unit-amplitude rectangular pulse of finite duration $T > 0$, the shape metric equals
$\rho[1_{[0, T]}] = 1 / T$. -/
theorem pulseMetricOn_rectPulse {T : ℝ} (hT : 0 < T) :
    pulseMetricOn (rectPulse T) T = 1 / T := by
  have h_img : (rectPulse T) '' Icc 0 T = {1} := by
    ext y
    simp only [mem_image, mem_Icc, rectPulse_apply, indicator_apply, mem_singleton_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp [ht]
    · rintro rfl
      exact ⟨0, ⟨le_rfl, hT.le⟩, by simp [hT.le]⟩
  have h_int : ∫ t in (0 : ℝ)..T, rectPulse T t = T := by
    have h_eq : EqOn (rectPulse T) (fun _ ↦ (1 : ℝ)) (uIcc 0 T) := by
      intro t ht
      rw [uIcc_of_le hT.le] at ht
      simp [rectPulse_apply, indicator_of_mem ht]
    rw [intervalIntegral.integral_congr h_eq, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_one]
  rw [pulseMetricOn_apply, h_img, h_int, csSup_singleton]

/-- For the unit-area rectangular Dirac-delta approximation of width $\varepsilon > 0$,
$\rho[\delta_\varepsilon] = 1 / \varepsilon$. -/
theorem pulseMetricOn_deltaApproxPulse {ε : ℝ} (hε : 0 < ε) :
    pulseMetricOn (deltaApproxPulse ε) ε = 1 / ε := by
  have h_img : (deltaApproxPulse ε) '' Icc 0 ε = {1 / ε} := by
    ext y
    simp only [mem_image, mem_Icc, deltaApproxPulse_apply, indicator_apply, mem_singleton_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp [ht]
    · rintro rfl
      exact ⟨0, ⟨le_rfl, hε.le⟩, by simp [hε.le]⟩
  have h_int : ∫ t in (0 : ℝ)..ε, deltaApproxPulse ε t = 1 := by
    have h_eq : EqOn (deltaApproxPulse ε) (fun _ ↦ (1 / ε : ℝ)) (uIcc 0 ε) := by
      intro t ht
      rw [uIcc_of_le hε.le] at ht
      simp [deltaApproxPulse_apply, indicator_of_mem ht]
    rw [intervalIntegral.integral_congr h_eq, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_one_div_cancel hε.ne']
  rw [pulseMetricOn_apply, h_img, h_int, csSup_singleton, div_one]

/-- As $\varepsilon \to 0^+$, the pulse shape metric of the Dirac-delta approximation diverges
to $+\infty$: $\lim_{\varepsilon \to 0^+} \rho[\delta_\varepsilon] = +\infty$. -/
theorem tendsto_pulseMetricOn_deltaApproxPulse :
    Tendsto (fun ε ↦ pulseMetricOn (deltaApproxPulse ε) ε) (nhdsWithin 0 (Ioi 0)) atTop := by
  have h_ev :
      (fun ε ↦ pulseMetricOn (deltaApproxPulse ε) ε) =ᶠ[nhdsWithin 0 (Ioi 0)] fun ε ↦ ε⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [pulseMetricOn_deltaApproxPulse hε, one_div]
  exact tendsto_inv_nhdsGT_zero.congr' h_ev.symm

/-- Between two pulses on $[0, T]$ of equal positive energy $E > 0$, the pulse with strictly
larger peak amplitude has strictly larger shape metric $\rho$. -/
theorem pulseMetricOn_strictMono_peak {f g : ℝ → ℝ} {T E : ℝ}
    (hf_int : ∫ t in (0 : ℝ)..T, f t = E) (hg_int : ∫ t in (0 : ℝ)..T, g t = E)
    (hE : 0 < E) (hPeak : sSup (g '' Icc 0 T) < sSup (f '' Icc 0 T)) :
    pulseMetricOn g T < pulseMetricOn f T := by
  simp only [pulseMetricOn_apply, hf_int, hg_int]
  exact div_lt_div_of_pos_right hPeak hE

/-- Between two pulses on $[0, T]$ of equal positive peak amplitude $A > 0$, the pulse with
strictly smaller positive energy has strictly larger shape metric $\rho$. -/
theorem pulseMetricOn_strictAnti_energy {f g : ℝ → ℝ} {T A : ℝ}
    (hf_peak : sSup (f '' Icc 0 T) = A) (hg_peak : sSup (g '' Icc 0 T) = A)
    (hA : 0 < A) (hg_pos : 0 < ∫ t in (0 : ℝ)..T, g t)
    (hEnergy : ∫ t in (0 : ℝ)..T, g t < ∫ t in (0 : ℝ)..T, f t) :
    pulseMetricOn f T < pulseMetricOn g T := by
  simp only [pulseMetricOn_apply, hf_peak, hg_peak]
  exact div_lt_div_of_pos_left hA hg_pos hEnergy

/-! ## Properties of $\rho$ with Respect to System Responses (Section 3.2) -/

/-- Positive amplitude scaling invariance on $[0, T]$: $\rho[k \cdot f] = \rho[f]$ for $k > 0$. -/
theorem pulseMetricOn_smul (f : ℝ → ℝ) {T k : ℝ} (hT : 0 ≤ T) (hk : 0 < k) :
    pulseMetricOn (fun t ↦ k * f t) T = pulseMetricOn f T := by
  have h_img : (fun t ↦ k * f t) '' Icc 0 T = (fun x ↦ k * x) '' (f '' Icc 0 T) := by
    ext y
    simp
  have h_nonempty : (f '' Icc 0 T).Nonempty := (nonempty_Icc.mpr hT).image f
  simp only [pulseMetricOn_apply, h_img, sSup_image_mul_left_of_pos h_nonempty hk,
    intervalIntegral.integral_const_mul]
  exact mul_div_mul_left _ _ hk.ne'

/-- Positive amplitude scaling invariance on $\mathbb{R}$: $\rho[k \cdot f] = \rho[f]$ for
$k > 0$. -/
theorem pulseMetric_smul (f : ℝ → ℝ) {k : ℝ} (hk : 0 < k) :
    pulseMetric (fun t ↦ k * f t) = pulseMetric f := by
  have h_smul : (fun t ↦ k * f t) = k • f := funext fun t ↦ smul_eq_mul k (f t)
  simp only [pulseMetric_apply, h_smul, eLpNorm_const_smul, ENNReal.toReal_mul,
    Real.eNorm_of_nonneg hk.le, ENNReal.toReal_ofReal hk.le]
  exact mul_div_mul_left _ _ hk.ne'

/-- Positive amplitude scaling invariance for the discrete-time pulse shape metric:
$\rho[k \cdot y] = \rho[y]$ for $k > 0$. -/
theorem discretePulseMetric_smul {n : ℕ} [NeZero n] (y : Fin n → ℝ) (ΔT : ℝ) {k : ℝ}
    (hk : 0 < k) :
    discretePulseMetric (fun i ↦ k * y i) ΔT = discretePulseMetric y ΔT := by
  have h_sup :
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ k * y i) =
        k * Finset.univ.sup' Finset.univ_nonempty y := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' y (Finset.mem_univ i)) hk.le
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty y
      rw [hi₀]
      exact Finset.le_sup' (fun i ↦ k * y i) (Finset.mem_univ i₀)
  simp only [discretePulseMetric_apply, h_sup, ← Finset.mul_sum]
  have h_denom : ΔT * (k * ∑ i : Fin n, y i) = k * (ΔT * ∑ i : Fin n, y i) := by ring
  rw [h_denom]
  exact mul_div_mul_left _ _ hk.ne'

/-- Proposition 1 (Young's $L^\infty$ convolution bound):
$\|h * f\|_\infty \le \|f\|_\infty \cdot \|h\|_1$. -/
theorem convolution_linfty_le {h f : ℝ → ℝ} (hh : AEStronglyMeasurable h volume)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (MeasureTheory.convolution h f (ContinuousLinearMap.mul ℝ ℝ) volume) ⊤ volume ≤
      eLpNorm f ⊤ volume * eLpNorm h 1 volume := by
  have h_ae :
      ∀ᵐ x₀ ∂volume,
        ‖(MeasureTheory.convolution h f (ContinuousLinearMap.mul ℝ ℝ) volume) x₀‖ₑ ≤
          eLpNorm f ⊤ volume * eLpNorm h 1 volume := by
    refine Eventually.of_forall fun x₀ ↦ ?_
    have h_bound :=
      MeasureTheory.eNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ) hh hf x₀ (p := 1) (q := ⊤)
    have h_mul_norm : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_le_one]
      exact ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    calc
      ‖(MeasureTheory.convolution h f (ContinuousLinearMap.mul ℝ ℝ) volume) x₀‖ₑ
        ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm h 1 volume * eLpNorm f ⊤ volume := h_bound
      _ ≤ 1 * eLpNorm h 1 volume * eLpNorm f ⊤ volume := by gcongr
      _ = eLpNorm f ⊤ volume * eLpNorm h 1 volume := by rw [one_mul, mul_comm]
  rw [eLpNorm_exponent_top]
  · exact eLpNormEssSup_le_of_ae_eNorm_bound h_ae
  · exact hh.convolution (ContinuousLinearMap.mul ℝ ℝ) hf

/-- Real-valued version of Proposition 1 for $f \in L^\infty(\mathbb{R})$ and
$h \in L^1(\mathbb{R})$. -/
theorem convolution_linfty_toReal_le {h f : ℝ → ℝ} (hf : MemLp f ⊤ volume)
    (hh : Integrable h volume) :
    (eLpNorm (MeasureTheory.convolution h f (ContinuousLinearMap.mul ℝ ℝ) volume) ⊤ volume).toReal ≤
      (eLpNorm f ⊤ volume).toReal * (eLpNorm h 1 volume).toReal := by
  have hh_mem : MemLp h 1 volume := memLp_one_iff_integrable.mpr hh
  have h_ne_top : eLpNorm f ⊤ volume * eLpNorm h 1 volume ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hh_mem.eLpNorm_lt_top.ne
  calc
    (eLpNorm (MeasureTheory.convolution h f (ContinuousLinearMap.mul ℝ ℝ) volume) ⊤ volume).toReal
      ≤ (eLpNorm f ⊤ volume * eLpNorm h 1 volume).toReal :=
        ENNReal.toReal_mono h_ne_top
          (convolution_linfty_le hh.aestronglyMeasurable hf.aestronglyMeasurable)
    _ = (eLpNorm f ⊤ volume).toReal * (eLpNorm h 1 volume).toReal := ENNReal.toReal_mul

/-- Proposition 2 (Fubini's $L^1$ convolution identity for non-negative integrable signals):
$\|h * f\|_1 = \|f\|_1 \cdot \|h\|_1$. -/
theorem convolution_l1_eq {h f : ℝ → ℝ} (hf : Integrable f volume) (hh : Integrable h volume)
    (hf_nonneg : ∀ t, 0 ≤ f t) (hh_nonneg : ∀ t, 0 ≤ h t) :
    (eLpNorm (MeasureTheory.convolution h f (ContinuousLinearMap.mul ℝ ℝ) volume) 1 volume).toReal =
      (eLpNorm f 1 volume).toReal * (eLpNorm h 1 volume).toReal := by
  have hconv_int :
      Integrable (MeasureTheory.convolution h f (ContinuousLinearMap.mul ℝ ℝ) volume) volume :=
    hh.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf
  rw [eLpNorm_one_toReal_eq_integral hconv_int (convolution_nonneg hh_nonneg hf_nonneg),
    MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hh hf,
    ContinuousLinearMap.mul_apply', eLpNorm_one_toReal_eq_integral hf hf_nonneg,
    eLpNorm_one_toReal_eq_integral hh hh_nonneg, mul_comm]

/-- Theorem 1 (LTI system response bound): passing a non-negative pulse $f$ through a
non-negative LTI impulse response $h$ cannot increase the pulse shape metric:
$\rho[h * f] \le \rho[f]$. -/
theorem pulseMetric_convolution_le {h f : ℝ → ℝ} (hf_nonneg : ∀ t, 0 ≤ f t)
    (hh_nonneg : ∀ t, 0 ≤ h t) (hf : Integrable f volume) (hh : Integrable h volume)
    (hf_top : MemLp f ⊤ volume) (hf_pos : 0 < ∫ t, f t) (hh_pos : 0 < ∫ t, h t) :
    pulseMetric (MeasureTheory.convolution h f (ContinuousLinearMap.mul ℝ ℝ) volume) ≤
      pulseMetric f := by
  have hf_l1_pos : 0 < (eLpNorm f 1 volume).toReal := by
    rwa [eLpNorm_one_toReal_eq_integral hf hf_nonneg]
  have hh_l1_pos : 0 < (eLpNorm h 1 volume).toReal := by
    rwa [eLpNorm_one_toReal_eq_integral hh hh_nonneg]
  have h_prod_pos : 0 < (eLpNorm f 1 volume).toReal * (eLpNorm h 1 volume).toReal :=
    mul_pos hf_l1_pos hh_l1_pos
  simp only [pulseMetric_apply, convolution_l1_eq hf hh hf_nonneg hh_nonneg]
  calc
    (eLpNorm (MeasureTheory.convolution h f (ContinuousLinearMap.mul ℝ ℝ) volume) ⊤ volume).toReal /
        ((eLpNorm f 1 volume).toReal * (eLpNorm h 1 volume).toReal)
      ≤ ((eLpNorm f ⊤ volume).toReal * (eLpNorm h 1 volume).toReal) /
          ((eLpNorm f 1 volume).toReal * (eLpNorm h 1 volume).toReal) :=
        div_le_div_of_nonneg_right (convolution_linfty_toReal_le hf_top hh) h_prod_pos.le
    _ = (eLpNorm f ⊤ volume).toReal / (eLpNorm f 1 volume).toReal :=
        mul_div_mul_right _ _ hh_l1_pos.ne'

/-- Theorem 2 (LTI systems preserve $\rho$-optimality): if every non-optimal signal
$f_a$ ($a \ne a^*$) in a family $\{f_a\}$ is generated from $f_{a^*}$ via a non-negative
deconvolution kernel $f_a = h_a * f_{a^*}$, then $h * f_{a^*}$ maximizes $\rho$ among
$\{h * f_a\}$. -/
theorem pulseMetric_lti_preserves_optimal {ι : Type*} (f : ι → (ℝ → ℝ)) (aStar : ι)
    (h : ℝ → ℝ) (hKer : ι → (ℝ → ℝ))
    (hDeconv : ∀ a, a ≠ aStar → (∀ t, 0 ≤ hKer a t) ∧ Integrable (hKer a) volume ∧
      0 < ∫ t, hKer a t ∧
      f a = MeasureTheory.convolution (hKer a) (f aStar) (ContinuousLinearMap.mul ℝ ℝ) volume)
    (hh_nonneg : ∀ t, 0 ≤ h t) (hh_int : Integrable h volume) (hh_pos : 0 < ∫ t, h t)
    (hfStar_nonneg : ∀ t, 0 ≤ f aStar t) (hfStar_int : Integrable (f aStar) volume)
    (hg_top : MemLp (MeasureTheory.convolution h (f aStar) (ContinuousLinearMap.mul ℝ ℝ) volume) ⊤
      volume) :
    ∀ a, pulseMetric (MeasureTheory.convolution h (f a) (ContinuousLinearMap.mul ℝ ℝ) volume) ≤
      pulseMetric (MeasureTheory.convolution h (f aStar) (ContinuousLinearMap.mul ℝ ℝ) volume) := by
  intro a
  by_cases ha : a = aStar
  · subst ha
    exact le_rfl
  · rcases hDeconv a ha with ⟨hhKer_nonneg, hhKer_int, hhKer_pos, hfa_eq⟩
    let g := MeasureTheory.convolution h (f aStar) (ContinuousLinearMap.mul ℝ ℝ) volume
    have hg_nonneg : ∀ t, 0 ≤ g t := convolution_nonneg hh_nonneg hfStar_nonneg
    have hg_int : Integrable g volume :=
      hh_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hfStar_int
    have hcomm_ae :
        MeasureTheory.convolution h (f a) (ContinuousLinearMap.mul ℝ ℝ) volume =ᵐ[volume]
          MeasureTheory.convolution (hKer a) g (ContinuousLinearMap.mul ℝ ℝ) volume := by
      rw [hfa_eq]
      exact convolution_left_comm_ae hh_int hhKer_int hfStar_int
    rw [pulseMetric_congr_ae hcomm_ae]
    by_cases hfStar_int_zero : ∫ t, f aStar t = 0
    · have hfStar_ae_zero : f aStar =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hfStar_nonneg) hfStar_int).mp
          hfStar_int_zero
      have hg_ae_zero : g =ᵐ[volume] 0 := by
        have h_eq :
            g = MeasureTheory.convolution h (0 : ℝ → ℝ) (ContinuousLinearMap.mul ℝ ℝ) volume :=
          MeasureTheory.convolution_congr (L := ContinuousLinearMap.mul ℝ ℝ)
            EventuallyEq.rfl hfStar_ae_zero
        rw [h_eq, MeasureTheory.convolution_zero]
      have hconv_ae_zero :
          MeasureTheory.convolution (hKer a) g (ContinuousLinearMap.mul ℝ ℝ) volume =ᵐ[volume]
            0 := by
        have h_eq :
            MeasureTheory.convolution (hKer a) g (ContinuousLinearMap.mul ℝ ℝ) volume =
              MeasureTheory.convolution (hKer a) (0 : ℝ → ℝ)
                (ContinuousLinearMap.mul ℝ ℝ) volume :=
          MeasureTheory.convolution_congr (L := ContinuousLinearMap.mul ℝ ℝ)
            EventuallyEq.rfl hg_ae_zero
        rw [h_eq, MeasureTheory.convolution_zero]
      rw [pulseMetric_congr_ae hconv_ae_zero, pulseMetric_congr_ae hg_ae_zero]
    · have hfStar_pos : 0 < ∫ t, f aStar t :=
        lt_of_le_of_ne (integral_nonneg hfStar_nonneg) (Ne.symm hfStar_int_zero)
      have hg_pos : 0 < ∫ t, g t := by
        rw [show ∫ t, g t = (∫ t, h t) * (∫ t, f aStar t) by
          simpa [g] using
            MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hh_int hfStar_int]
        exact mul_pos hh_pos hfStar_pos
      exact pulseMetric_convolution_le hg_nonneg hhKer_nonneg hg_int hhKer_int hg_top hg_pos
        hhKer_pos

end

end Papers.arxiv_2310_14613
