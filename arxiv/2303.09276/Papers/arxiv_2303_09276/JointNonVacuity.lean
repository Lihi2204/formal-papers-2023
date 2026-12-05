module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Li, "On coupled envelope evolution
   equations in the Hamiltonian theory of nonlinear surface gravity waves", arXiv:2303.09276
   (v1), https://arxiv.org/abs/2303.09276v1, DOI: https://doi.org/10.1017/jfm.2023.205. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09276.Defs
public import Papers.arxiv_2303_09276.PotentialFlow
public import Papers.arxiv_2303_09276.EnvelopeCalculus
public import Papers.arxiv_2303_09276.HarmonicExpansion
public import Papers.arxiv_2303_09276.ResonanceBoundWaves
public import Papers.arxiv_2303_09276.PerturbationComparisons
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Unconditional Non-Degenerate Joint Hypothesis Witnesses

Constructs unconditional, non-degenerate intended-domain witness theorems under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) for `Papers/arxiv_2303_09276/`.

## Main declarations
- `modalPotential_nondegenerate_witness`: compactly supported nonzero Fourier data `b0Hat`
  inhabiting `modalPotential_laplace`, `modalPotential_seabed_deriv`, and
  `modalPotential_surface_deriv` with `modalPotential h 1 α k₀ b0Hat 0 0 ≠ 0`.
- `envTransform_nondegenerate_witness`: Gaussian wave profile `χ x = Real.exp (-‖x‖ ^ 2)`
  inhabiting `envTransform_reconstruct` and `envTransform_reconstruct_re` for `j = 1, 2`.
- `nonlinear_gravity_wave_joint_witness`: common parameters `(g = 1, h = 1, k₀ = e0, ω₀ > 0,
  A₁ = 1 ≠ 0)` inhabiting the 2nd-order Stokes CEEE solution, a non-degenerate Phillips
  resonant quartet satisfying `nWaveInteraction`, and strict `m = 2` bound-wave non-resonance.
- `harmonic_hos_joint_witness`: vertical hyperbolic mode `verticalProfile` witnessing
  `hosPhi0Rec_eq_harmRe_two`, `hosWDef_eq_harmRe_two`, and `hosPhi0_taylor_cancellation`.
- `trad_taylor_second_order_nondegenerate_witness`: unconditional finite-depth 2nd-order Stokes
  wave witness inhabiting all hypotheses of `trad_taylor_kin_second_order` and
  `trad_taylor_dyn_second_order` (with 3D Laplace equation, seabed impermeability, and `o(ε²)` BC
  residuals) and invoking both theorems.
-/

namespace Papers.arxiv_2303_09276

open MeasureTheory
open scoped InnerProductSpace

public section

private lemma e0_ne_zero : (e0 : Vec2) ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun v : Vec2 ↦ v 0) h; simp at h0

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma tanh_lt_one (x : ℝ) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos x), Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-x)]

private lemma dispersionOmega_e0_pos : 0 < dispersionOmega 1 1 e0 := by
  rw [dispersionOmega_apply, norm_e0]; simp only [one_mul, mul_one]
  exact Real.sqrt_pos.mpr (tanh_pos_of_pos zero_lt_one)

private noncomputable def radialBumpReal (k : Vec2) : ℝ := max 0 (1 / 4 - ‖k‖ ^ 2)

private lemma radialBumpReal_continuous : Continuous radialBumpReal := by
  unfold radialBumpReal; fun_prop

private lemma radialBumpReal_nonneg (k : Vec2) : 0 ≤ radialBumpReal k := le_max_left _ _

private lemma integrable_radialBump_mul {w : Vec2 → ℝ} (hw : Continuous w) :
    Integrable (fun k : Vec2 ↦ radialBumpReal k * w k) := by
  refine (radialBumpReal_continuous.mul hw).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec2) (1 / 2)) ?_
  intro k hk
  rw [Metric.mem_closedBall, dist_zero_right]
  have hpos : 0 < 1 / 4 - ‖k‖ ^ 2 := by
    by_contra hle
    have h0 : radialBumpReal k = 0 := max_eq_left (not_lt.mp hle)
    exact hk (by simp [h0])
  nlinarith [norm_nonneg k]

private lemma integrable_radialBump_exp_weight (α : ℝ) (k₀ : Vec2) (p : ℕ) (R : ℝ) :
    Integrable (fun k : Vec2 ↦
      ‖(radialBumpReal k : ℂ)‖ * (1 + ‖k + ((1 : ℕ) : ℝ) • (α • k₀)‖ ^ p) *
        Real.exp (‖k + ((1 : ℕ) : ℝ) • (α • k₀)‖ * R)) := by
  have hu : Continuous (fun k : Vec2 ↦ k + ((1 : ℕ) : ℝ) • (α • k₀)) :=
    continuous_id.add continuous_const
  have hw : Continuous (fun k : Vec2 ↦
      (1 + ‖k + ((1 : ℕ) : ℝ) • (α • k₀)‖ ^ p) *
        Real.exp (‖k + ((1 : ℕ) : ℝ) • (α • k₀)‖ * R)) :=
    (continuous_const.add ((continuous_norm.comp hu).pow p)).mul
      (Real.continuous_exp.comp ((continuous_norm.comp hu).mul continuous_const))
  have hfun : (fun k : Vec2 ↦ ‖(radialBumpReal k : ℂ)‖ *
        (1 + ‖k + ((1 : ℕ) : ℝ) • (α • k₀)‖ ^ p) *
        Real.exp (‖k + ((1 : ℕ) : ℝ) • (α • k₀)‖ * R)) =
      fun k ↦ radialBumpReal k * ((1 + ‖k + ((1 : ℕ) : ℝ) • (α • k₀)‖ ^ p) *
        Real.exp (‖k + ((1 : ℕ) : ℝ) • (α • k₀)‖ * R)) := by
    ext k; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radialBumpReal_nonneg k),
      mul_assoc]
  rw [hfun]; exact integrable_radialBump_mul hw

/-- Unconditional non-degenerate witness for the 3D modal potential (`eq:phij_ifft`, `eq:B11_def`,
`eq:Bmj`): the compactly supported continuous Fourier amplitude `b0Hat k = max 0 (1 / 4 - ‖k‖ ^ 2)`
produces a nonzero potential at `(0, 0)` and satisfies the 3D Laplace equation on `|z| < 2` (in
particular at `(0, 0, 0)`), seabed impermeability at `z = -h`, and surface velocity at `z = 0`. -/
theorem modalPotential_nondegenerate_witness :
    let h : ℝ := 1
    let α : ℝ := 1
    let β : ℝ := 1
    let k₀ : Vec2 := e0
    let ω₀ : ℝ := dispersionOmega 1 h k₀
    let b0Hat : Vec2 → ℂ := fun k ↦ ((max (0 : ℝ) (1 / 4 - ‖k‖ ^ 2) : ℝ) : ℂ)
    0 < h ∧ k₀ ≠ 0 ∧ 0 < ω₀ ∧
      modalPotential h 1 α k₀ b0Hat 0 0 ≠ 0 ∧
      (partialVec2 0 (partialVec2 0 (fun y ↦
          modalPotential h 1 α k₀ b0Hat y 0 * carrierPhase k₀ ω₀ α β y 0 ^ 1)) 0 +
        partialVec2 1 (partialVec2 1 (fun y ↦
          modalPotential h 1 α k₀ b0Hat y 0 * carrierPhase k₀ ω₀ α β y 0 ^ 1)) 0 +
        iteratedDeriv 2 (fun w ↦
          modalPotential h 1 α k₀ b0Hat 0 w * carrierPhase k₀ ω₀ α β 0 0 ^ 1) 0 = 0) ∧
      (∀ x : Vec2, ∀ z t : ℝ, |z| < 2 →
        partialVec2 0 (partialVec2 0 (fun y ↦
          modalPotential h 1 α k₀ b0Hat y z * carrierPhase k₀ ω₀ α β y t ^ 1)) x +
        partialVec2 1 (partialVec2 1 (fun y ↦
          modalPotential h 1 α k₀ b0Hat y z * carrierPhase k₀ ω₀ α β y t ^ 1)) x +
        iteratedDeriv 2 (fun w ↦
          modalPotential h 1 α k₀ b0Hat x w * carrierPhase k₀ ω₀ α β x t ^ 1) z = 0) ∧
      (∀ x : Vec2, deriv (fun z ↦ modalPotential h 1 α k₀ b0Hat x z) (-h) = 0) ∧
      (∀ x : Vec2, deriv (fun z ↦ modalPotential h 1 α k₀ b0Hat x z) 0 =
        ∫ k : Vec2, b0Hat k * ((‖k + (1 : ℝ) • (α • k₀)‖ *
          Real.tanh (‖k + (1 : ℝ) • (α • k₀)‖ * h) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) := by
  intro h α β k₀ ω₀ b0Hat
  have hb0_meas : AEStronglyMeasurable b0Hat :=
    (Complex.continuous_ofReal.comp radialBumpReal_continuous).aestronglyMeasurable
  have hint_bump : Integrable radialBumpReal := by
    simpa [mul_one] using integrable_radialBump_mul (w := fun _ ↦ (1 : ℝ)) continuous_const
  have hB_pos : 0 < volume (Metric.ball (0 : Vec2) (1 / 2)) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hset_pos : 0 < ∫ k in Metric.ball (0 : Vec2) (1 / 2), radialBumpReal k :=
    (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ radialBumpReal_nonneg) hint_bump.integrableOn).mpr <| by
      have hinter : Function.support radialBumpReal ∩ Metric.ball (0 : Vec2) (1 / 2) =
          Metric.ball (0 : Vec2) (1 / 2) := Set.inter_eq_right.mpr fun k hk ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hk
        exact (lt_of_lt_of_le (sub_pos.mpr (by nlinarith [norm_nonneg k])) (le_max_right _ _)).ne'
      rw [hinter]; exact hB_pos
  have hint_pos : 0 < ∫ k : Vec2, radialBumpReal k :=
    lt_of_lt_of_le hset_pos (setIntegral_le_integral hint_bump (ae_of_all _ radialBumpReal_nonneg))
  have hval0 : modalPotential h 1 α k₀ b0Hat 0 0 =
      ((∫ k : Vec2, radialBumpReal k : ℝ) : ℂ) := by
    rw [modalPotential_zero, physFourierInv_apply]
    simp_rw [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    exact integral_ofReal
  have hne0 : modalPotential h 1 α k₀ b0Hat 0 0 ≠ 0 := by
    rw [hval0]; exact Complex.ofReal_ne_zero.mpr hint_pos.ne'
  have hb_int2 := integrable_radialBump_exp_weight α k₀ 2 2
  have hb_int1 : Integrable (fun k : Vec2 ↦
      ‖b0Hat k‖ * (1 + ‖k + ((1 : ℕ) : ℝ) • (α • k₀)‖) *
        Real.exp (‖k + ((1 : ℕ) : ℝ) • (α • k₀)‖ * 2)) := by
    simpa only [pow_one, radialBumpReal] using integrable_radialBump_exp_weight α k₀ 1 2
  have hlap : ∀ x : Vec2, ∀ z t : ℝ, |z| < 2 →
      partialVec2 0 (partialVec2 0 (fun y ↦
        modalPotential h 1 α k₀ b0Hat y z * carrierPhase k₀ ω₀ α β y t ^ 1)) x +
      partialVec2 1 (partialVec2 1 (fun y ↦
        modalPotential h 1 α k₀ b0Hat y z * carrierPhase k₀ ω₀ α β y t ^ 1)) x +
      iteratedDeriv 2 (fun w ↦
        modalPotential h 1 α k₀ b0Hat x w * carrierPhase k₀ ω₀ α β x t ^ 1) z = 0 :=
    fun x z t hz ↦ modalPotential_laplace h 1 α k₀ ω₀ β hb0_meas hz hb_int2 x t
  refine ⟨zero_lt_one, e0_ne_zero, dispersionOmega_e0_pos, hne0,
    hlap 0 0 0 (by norm_num), hlap, ?_, ?_⟩
  · exact fun x ↦ modalPotential_seabed_deriv (R := 2) h 1 α k₀ hb0_meas (by norm_num [h]) hb_int1 x
  · exact fun x ↦ by
      simpa only [Nat.cast_one] using
        modalPotential_surface_deriv (R := 2) h 1 α k₀ hb0_meas (by norm_num) hb_int1 x

/-- Unconditional non-degenerate witness for the repaired harmonic envelope reconstruction
(`eq:zt_psi_AB`, `L420`): the smooth integrable Gaussian `χ x = Real.exp (-‖x‖ ^ 2)` satisfies
`χ 0 = 1 ≠ 0`, `Continuous χ`, `Integrable χ`, `Integrable (physFourier (fun y ↦ (χ y : ℂ)))`,
and both `envTransform_reconstruct` and `envTransform_reconstruct_re` for `j = 1, 2`. -/
theorem envTransform_nondegenerate_witness :
    let g : ℝ := 1
    let h : ℝ := 1
    let α : ℝ := 1
    let β : ℝ := 1
    let k₀ : Vec2 := e0
    let ω₀ : ℝ := dispersionOmega g h k₀
    let χ : Vec2 → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
    k₀ ≠ 0 ∧ 0 < ω₀ ∧
      χ 0 = 1 ∧ χ 0 ≠ 0 ∧ Continuous χ ∧ Integrable χ ∧
      Integrable (physFourier (fun y ↦ (χ y : ℂ))) ∧
      (∀ t : ℝ, ∀ x : Vec2,
        (χ x : ℂ) = (1 / 2 : ℂ) *
          (envTransform k₀ ω₀ α β 1 (fun y ↦ (χ y : ℂ)) t x *
              carrierPhase k₀ ω₀ α β x t ^ 1 +
            star (envTransform k₀ ω₀ α β 1 (fun y ↦ (χ y : ℂ)) t x *
              carrierPhase k₀ ω₀ α β x t ^ 1)) ∧
        (envTransform k₀ ω₀ α β 1 (fun y ↦ (χ y : ℂ)) t x *
            carrierPhase k₀ ω₀ α β x t ^ 1).re = χ x) ∧
      (∀ t : ℝ, ∀ x : Vec2,
        (χ x : ℂ) = (1 / 2 : ℂ) *
          (envTransform k₀ ω₀ α β 2 (fun y ↦ (χ y : ℂ)) t x *
              carrierPhase k₀ ω₀ α β x t ^ 2 +
            star (envTransform k₀ ω₀ α β 2 (fun y ↦ (χ y : ℂ)) t x *
              carrierPhase k₀ ω₀ α β x t ^ 2)) ∧
        (envTransform k₀ ω₀ α β 2 (fun y ↦ (χ y : ℂ)) t x *
            carrierPhase k₀ ω₀ α β x t ^ 2).re = χ x) := by
  intro g h α β k₀ ω₀ χ
  have hgauss := erratum_envSpectrum_L402_false
  have hχ_cont : Continuous χ := hgauss.1
  have hχ_int : Integrable χ := hgauss.2.1
  have hF_int : Integrable (physFourier (fun y ↦ (χ y : ℂ))) := hgauss.2.2.1
  have hχ0 : χ 0 = 1 := by simp [χ]
  refine ⟨e0_ne_zero, dispersionOmega_e0_pos, hχ0, by simp [hχ0],
    hχ_cont, hχ_int, hF_int, ?_, ?_⟩
  · exact fun t x ↦ ⟨envTransform_reconstruct e0_ne_zero ω₀ α β 1 hχ_cont hχ_int hF_int t x,
      envTransform_reconstruct_re e0_ne_zero ω₀ α β 1 hχ_cont hχ_int hF_int t x⟩
  · exact fun t x ↦ ⟨envTransform_reconstruct e0_ne_zero ω₀ α β 2 hχ_cont hχ_int hF_int t x,
      envTransform_reconstruct_re e0_ne_zero ω₀ α β 2 hχ_cont hχ_int hF_int t x⟩

/-- Unconditional joint witness on the common physical parameters `(g = 1, h = 1, k₀ = e0,
ω₀ = dispersionOmega 1 1 e0 > 0, A₁ = 1 ≠ 0)` simultaneously inhabiting:
1. the positive linear dispersion relation `ω₀ ^ 2 = g * ‖k₀‖ * Real.tanh (‖k₀‖ * h)`,
2. the nonzero 1st- and 2nd-order Stokes wave envelopes `(stokesA2, stokesBs2)` solving both
   repaired 2nd-order Stokes CEEEs (`stokes_second_order_solution`),
3. a non-degenerate Phillips resonant quartet (`resonant_quartet_satisfies_res_quart`) in the
   positive half-plane satisfying `nWaveInteraction` (`dimlessSigma` and `dispersionOmega`), and
4. strict `m = 2` bound-wave non-resonance (`boundWave_nonresonant`) at `2 • k₀`. -/
theorem nonlinear_gravity_wave_joint_witness :
    let g : ℝ := 1
    let h : ℝ := 1
    let k₀ : Vec2 := e0
    let kScalar : ℝ := ‖k₀‖
    let ω₀ : ℝ := dispersionOmega g h k₀
    let σ₀ : ℝ := dimlessSigma kScalar h e0
    let A₁ : ℂ := 1
    let Bs₁ : ℂ := -Complex.I * ((ω₀ : ℂ) / ((kScalar : ℂ) * (Real.tanh (kScalar * h) : ℂ))) * A₁
    let A₂ : ℂ := stokesA2 kScalar h A₁
    let Bs₂ : ℂ := stokesBs2 g kScalar h ω₀ A₁
    0 < g ∧ 0 < h ∧ k₀ ≠ 0 ∧ 0 < ω₀ ∧
      ω₀ ^ 2 = g * kScalar * Real.tanh (kScalar * h) ∧
      A₁ ≠ 0 ∧ Bs₁ ≠ 0 ∧ A₂ ≠ 0 ∧ Bs₂ ≠ 0 ∧
      (-Complex.I * (ω₀ : ℂ) * A₁ - (kScalar : ℂ) * (Real.tanh (kScalar * h) : ℂ) * Bs₁ = 0) ∧
      (-Complex.I * (ω₀ : ℂ) * Bs₁ + (g : ℂ) * A₁ = 0) ∧
      (A₂ - (Complex.I * ((kScalar * Real.tanh (2 * kScalar * h) / ω₀ : ℝ) : ℂ)) * Bs₂ =
          (Complex.I / (2 * ω₀) : ℂ) * stokesNA22 kScalar h A₁ Bs₁) ∧
      (-2 * Complex.I * (ω₀ : ℂ) * Bs₂ + (g : ℂ) * A₂ = stokesNB22 kScalar h Bs₁) ∧
      (∃ q > 0, ∃ e : Fin 3 → Vec2,
        e 0 = quartetE1 (1 / 2) q ∧ e 1 = quartetE2 (1 / 2) q ∧ e 2 = e0 ∧
        e 0 ≠ e 1 ∧ e 0 ≠ e 2 ∧ e 1 ≠ e 2 ∧
        (∀ i : Fin 3, 0 < ⟪e i, e0⟫_ℝ) ∧
        (∀ α β : ℝ, nWaveInteraction e0 σ₀ α β 1 3 ![true, true, false]
          e (fun i ↦ dimlessSigma kScalar h (e i)) e0 σ₀) ∧
        (∀ α β : ℝ, nWaveInteraction k₀ ω₀ α β 1 3 ![true, true, false]
          e (fun i ↦ dispersionOmega g h (e i)) k₀ ω₀)) ∧
      (let κ : Fin 2 → Vec2 := ![k₀, k₀]
       (∀ i : Fin 2, κ i ≠ 0) ∧
       dispersionOmega g h (∑ i : Fin 2, κ i) < ∑ i : Fin 2, dispersionOmega g h (κ i) ∧
       dispersionOmega g h (∑ i : Fin 2, κ i) ≠ ∑ i : Fin 2, dispersionOmega g h (κ i)) := by
  intro g h k₀ kScalar ω₀ σ₀ A₁ Bs₁ A₂ Bs₂
  have hkScalar : kScalar = 1 := norm_e0
  have hω₀_pos : 0 < ω₀ := dispersionOmega_e0_pos
  have hT_pos : 0 < Real.tanh (kScalar * h) :=
    tanh_pos_of_pos (by rw [hkScalar]; norm_num [h])
  have hT_lt1 : Real.tanh (kScalar * h) < 1 := tanh_lt_one (kScalar * h)
  have hdisp : ω₀ ^ 2 = g * kScalar * Real.tanh (kScalar * h) := by
    dsimp only [ω₀, kScalar]; rw [dispersionOmega_apply, norm_e0]
    dsimp only [g, h]; simp only [one_mul, mul_one]
    exact Real.sq_sqrt (tanh_pos_of_pos zero_lt_one).le
  have hk_c : (kScalar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by rw [hkScalar]; exact one_ne_zero)
  have hT_c : (Real.tanh (kScalar * h) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_pos.ne'
  have hlin1 :
      -Complex.I * (ω₀ : ℂ) * A₁ - (kScalar : ℂ) * (Real.tanh (kScalar * h) : ℂ) * Bs₁ = 0 := by
    dsimp only [Bs₁]; field_simp [hk_c, hT_c]; ring
  have hlin2 : -Complex.I * (ω₀ : ℂ) * Bs₁ + (g : ℂ) * A₁ = 0 := by
    have hdispc : (ω₀ : ℂ) ^ 2 = (g : ℂ) * (kScalar : ℂ) * (Real.tanh (kScalar * h) : ℂ) := by
      exact_mod_cast hdisp
    dsimp only [Bs₁]; field_simp [hk_c, hT_c]; rw [Complex.I_sq, hdispc]; ring
  have hBs1_ne : Bs₁ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_add] at hlin2; simp [g, A₁] at hlin2
  have hA2_ne : A₂ ≠ 0 := by
    have hnum_pos : 0 < (kScalar / 4 : ℝ) * (3 - Real.tanh (kScalar * h) ^ 2) /
        Real.tanh (kScalar * h) ^ 3 := by
      have h3 : 0 < 3 - Real.tanh (kScalar * h) ^ 2 := by nlinarith [hT_pos, hT_lt1]
      have hkpos : 0 < kScalar := by rw [hkScalar]; exact zero_lt_one
      positivity
    dsimp only [A₂]; rw [stokesA2_eq]; simp only [A₁, one_pow, mul_one]
    exact Complex.ofReal_ne_zero.mpr hnum_pos.ne'
  have hBs2_ne : Bs₂ ≠ 0 := by
    have hnum_pos : 0 < (g * kScalar / (8 * ω₀) : ℝ) *
        (3 + Real.tanh (kScalar * h) ^ 4) / Real.tanh (kScalar * h) ^ 3 := by
      have hkpos : 0 < kScalar := by rw [hkScalar]; exact zero_lt_one
      have hgpos : 0 < g := zero_lt_one
      positivity
    dsimp only [Bs₂]; rw [stokesBs2_eq]; simp only [A₁, one_pow, mul_one]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hnum_pos.ne')
  have hstokes := stokes_second_order_solution (by rw [hkScalar]; exact one_ne_zero) hω₀_pos.ne'
    hT_pos.ne' hdisp A₁ Bs₁ hlin1
  have hquart :
      ∃ q > 0, ∃ e : Fin 3 → Vec2,
        e 0 = quartetE1 (1 / 2) q ∧ e 1 = quartetE2 (1 / 2) q ∧ e 2 = e0 ∧
        e 0 ≠ e 1 ∧ e 0 ≠ e 2 ∧ e 1 ≠ e 2 ∧
        (∀ i : Fin 3, 0 < ⟪e i, e0⟫_ℝ) ∧
        (∀ α β : ℝ, nWaveInteraction e0 σ₀ α β 1 3 ![true, true, false]
          e (fun i ↦ dimlessSigma kScalar h (e i)) e0 σ₀) ∧
        (∀ α β : ℝ, nWaveInteraction k₀ ω₀ α β 1 3 ![true, true, false]
          e (fun i ↦ dispersionOmega g h (e i)) k₀ ω₀) := by
    obtain ⟨q, hq_pos, he1_in, he2_in, hvec_eq, hfreq_eq⟩ :=
      resonant_quartet_satisfies_res_quart (k₀ := kScalar) (h := h) (p := 1 / 2)
        (by rw [hkScalar]; exact zero_lt_one) zero_lt_one ⟨by norm_num, by norm_num⟩
    let e : Fin 3 → Vec2 := ![quartetE1 (1 / 2) q, quartetE2 (1 / 2) q, e0]
    have he0 : e 0 = quartetE1 (1 / 2) q := rfl
    have he1 : e 1 = quartetE2 (1 / 2) q := rfl
    have he2 : e 2 = e0 := rfl
    have hcoord_ne : ∀ {u v : Vec2}, u 1 ≠ v 1 → u ≠ v := fun hne heq ↦ hne (congrArg (· 1) heq)
    have he01 : e 0 ≠ e 1 := hcoord_ne (by simp [he0, he1]; linarith)
    have he02 : e 0 ≠ e 2 := hcoord_ne (by simp [he0, he2]; linarith)
    have he12 : e 1 ≠ e 2 := hcoord_ne (by simp [he1, he2]; linarith)
    have he_pos : ∀ i : Fin 3, 0 < ⟪e i, e0⟫_ℝ := fun i ↦ by
      fin_cases i
      · exact he1_in
      · exact he2_in
      · simp [e, norm_e0]
    have hsig_eq_omega : ∀ v : Vec2, dimlessSigma kScalar h v = dispersionOmega g h v := fun v ↦ by
      rw [dimlessSigma_eq_dispersionOmega (g := g) (k₀ := kScalar) zero_lt_one
        (by rw [hkScalar]; exact zero_lt_one)]
      simp [hkScalar, g]
    refine ⟨q, hq_pos, e, he0, he1, he2, he01, he02, he12, he_pos, ?_, ?_⟩
    · intro α β; rw [nWaveInteraction_quartet_classI, he0, he1, he2]
      exact ⟨hvec_eq.symm, by dsimp only [σ₀]; linarith [hfreq_eq]⟩
    · intro α β; rw [nWaveInteraction_quartet_classI, he0, he1, he2]
      refine ⟨by dsimp only [k₀]; exact hvec_eq.symm, ?_⟩
      dsimp only [k₀, ω₀]; simp_rw [← hsig_eq_omega]; linarith [hfreq_eq]
  let κ : Fin 2 → Vec2 := ![k₀, k₀]
  have hκ_ne : ∀ i : Fin 2, κ i ≠ 0 := fun i ↦ by fin_cases i <;> exact e0_ne_zero
  refine ⟨zero_lt_one, zero_lt_one, e0_ne_zero, hω₀_pos, hdisp, one_ne_zero, hBs1_ne, hA2_ne,
    hBs2_ne, hlin1, hlin2, hstokes.1, hstokes.2, hquart, hκ_ne,
    dispersionOmega_strict_subadditive zero_lt_one zero_lt_one (by omega) hκ_ne,
    boundWave_nonresonant zero_lt_one zero_lt_one (by omega) hκ_ne⟩

/-- Unconditional joint witness for 2nd-order HOS harmonic separation (`HarmonicExpansion`) and
Taylor cancellation (`PotentialFlow`) on `verticalProfile 1 e0 z` with nonzero `A = 1`. -/
theorem harmonic_hos_joint_witness :
    let h : ℝ := 1
    let α : ℝ := 1
    let β : ℝ := 1
    let k₀ : Vec2 := e0
    let ω₀ : ℝ := dispersionOmega 1 h k₀
    let Ξ : ℂ := carrierPhase k₀ ω₀ α β 0 0
    let A : ℂ := 1
    let B11 : ℝ → ℂ := fun z ↦ (verticalProfile h k₀ z : ℂ)
    let B20 : ℝ → ℂ := fun z ↦ phiBar0_20 A (iteratedDeriv 1 B11 0) + (z : ℂ)
    let B22 : ℝ → ℂ := fun z ↦ phiBar0_22 A (iteratedDeriv 1 B11 0) + (z : ℂ)
    let Φ_series : ℕ → ℝ → ℝ := fun m z ↦
      if m = 1 then harmRe (B11 z) Ξ 1
      else if m = 2 then harmRe (B20 z) Ξ 0 + harmRe (B22 z) Ξ 2 else 0
    Ξ * star Ξ = 1 ∧
      phiBar0_20 A (iteratedDeriv 1 B11 0) ≠ 0 ∧
      phiBar0_22 A (iteratedDeriv 1 B11 0) ≠ 0 ∧
      hosPhi0Rec Φ_series (Φ_series 1 0) (harmRe A Ξ 1) 2 =
        harmRe (phiBar0_20 A (iteratedDeriv 1 B11 0)) Ξ 0 +
          harmRe (phiBar0_22 A (iteratedDeriv 1 B11 0)) Ξ 2 ∧
      hosWDef Φ_series (harmRe A Ξ 1) 2 =
        harmRe (wBar_20 A (iteratedDeriv 2 B11 0) (iteratedDeriv 1 B20 0)) Ξ 0 +
          harmRe (wBar_22 A (iteratedDeriv 2 B11 0) (iteratedDeriv 1 B22 0)) Ξ 2 ∧
      (∀ ε : ℝ, (∑ m ∈ Finset.Icc 1 2, ε ^ m *
        ∑ k ∈ Finset.range (2 - m + 1),
          (Nat.factorial k : ℝ)⁻¹ * (ε * harmRe A Ξ 1) ^ k *
            iteratedDeriv k (Φ_series m) 0) = ε * Φ_series 1 0) := by
  intro h α β k₀ ω₀ Ξ A B11 B20 B22 Φ_series
  have hΞ : Ξ * star Ξ = 1 := carrierPhase_mul_star k₀ ω₀ α β 0 0
  have hB11 : ContDiff ℝ 2 B11 := by
    have hr : ContDiff ℝ 2 (verticalProfile h k₀) := by
      simp_rw [verticalProfile_def]
      exact (Real.contDiff_cosh.comp (contDiff_const.mul
        (contDiff_id.add contDiff_const))).div_const _
    exact Complex.ofRealCLM.contDiff.comp hr
  have hB20 : ContDiff ℝ 1 B20 := contDiff_const.add (Complex.ofRealCLM.contDiff.comp contDiff_id)
  have hB22 : ContDiff ℝ 1 B22 := contDiff_const.add (Complex.ofRealCLM.contDiff.comp contDiff_id)
  have hd1_B11 : iteratedDeriv 1 B11 0 = ((Real.tanh 1 : ℝ) : ℂ) := by
    rw [iteratedDeriv_one]
    have hd0 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_verticalProfile h k₀ 0)
    have hfun : (Complex.ofRealCLM ∘ verticalProfile h k₀) = B11 := rfl
    rw [hfun] at hd0
    rw [hd0.deriv, Complex.ofRealCLM_apply]
    have hval : ‖k₀‖ * Real.sinh (‖k₀‖ * (0 + h)) / Real.cosh (‖k₀‖ * h) = Real.tanh 1 := by
      simp [k₀, h, norm_e0, Real.tanh_eq_sinh_div_cosh]
    rw [hval]
  have hT_ne : ((Real.tanh 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (tanh_pos_of_pos zero_lt_one).ne'
  have hp20 : phiBar0_20 A (iteratedDeriv 1 B11 0) ≠ 0 := by
    rw [phiBar0_20_apply, hd1_B11]; dsimp only [A]; rw [star_one, mul_one]
    exact mul_ne_zero (by norm_num) hT_ne
  have hp22 : phiBar0_22 A (iteratedDeriv 1 B11 0) ≠ 0 := by
    rw [phiBar0_22_apply, hd1_B11]; dsimp only [A]; rw [mul_one]
    exact mul_ne_zero (by norm_num) hT_ne
  have hrec := hosPhi0Rec_eq_harmRe_two Φ_series (Φ_series 1 0) A Ξ hΞ B11
    (hB11.of_le (by norm_num)) (funext fun z ↦ by simp [Φ_series])
  have hw := hosWDef_eq_harmRe_two Φ_series A Ξ hΞ B11 B20 B22 hB11 hB20 hB22
    (funext fun z ↦ by simp [Φ_series]) (funext fun z ↦ by simp [Φ_series])
  refine ⟨hΞ, hp20, hp22, hrec, hw, fun ε ↦ ?_⟩
  refine hosPhi0_taylor_cancellation Φ_series (Φ_series 1 0) (harmRe A Ξ 1) ε (by omega) rfl ?_
  intro m hm
  have hm2 : m = 2 := by simp only [Finset.mem_Icc] at hm; omega
  subst hm2; rw [hrec]; simp [Φ_series, B20, B22]; ring

private lemma tanh_two_eq :
    Real.tanh 2 = 2 * Real.tanh 1 / (1 + Real.tanh 1 ^ 2) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  have h2 : (2 : ℝ) = 2 * 1 := by ring
  rw [h2, Real.sinh_two_mul, Real.cosh_two_mul]
  have hc : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
  have hden : Real.cosh 1 ^ 2 + Real.sinh 1 ^ 2 ≠ 0 := by positivity
  field_simp [hc, hden]

private lemma hasDerivAt_sin_affine (a b r : ℝ) :
    HasDerivAt (fun u ↦ Real.sin (a * u + b)) (a * Real.cos (a * r + b)) r := by
  have hlin : HasDerivAt (fun u ↦ a * u + b) a r := by
    simpa using ((hasDerivAt_id r).const_mul a).add_const b
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (a * r + b)).comp r hlin

private lemma hasDerivAt_cos_affine (a b r : ℝ) :
    HasDerivAt (fun u ↦ Real.cos (a * u + b)) (-a * Real.sin (a * r + b)) r := by
  have hlin : HasDerivAt (fun u ↦ a * u + b) a r := by
    simpa using ((hasDerivAt_id r).const_mul a).add_const b
  simpa [Function.comp_def, mul_comm, neg_mul] using
    (Real.hasDerivAt_cos (a * r + b)).comp r hlin

private lemma hasDerivAt_cosh_affine (a b z : ℝ) :
    HasDerivAt (fun w ↦ Real.cosh (a * w + b)) (a * Real.sinh (a * z + b)) z := by
  have hlin : HasDerivAt (fun w ↦ a * w + b) a z := by
    simpa using ((hasDerivAt_id z).const_mul a).add_const b
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cosh (a * z + b)).comp z hlin

private lemma hasDerivAt_sinh_affine (a b z : ℝ) :
    HasDerivAt (fun w ↦ Real.sinh (a * w + b)) (a * Real.cosh (a * z + b)) z := by
  have hlin : HasDerivAt (fun w ↦ a * w + b) a z := by
    simpa using ((hasDerivAt_id z).const_mul a).add_const b
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sinh (a * z + b)).comp z hlin

private lemma hasFDerivAt_coord0 {f : ℝ → ℝ} {df : ℝ} {y : Vec2}
    (hf : HasDerivAt f df (y 0)) :
    HasFDerivAt (fun u : Vec2 ↦ f (u 0))
      (df • innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) y := by
  have hL : (fun u : Vec2 ↦ u 0) =
      ⇑(innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
    funext u; simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hf' : HasDerivAt f df
      ((innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) y) :=
    (congrFun hL y) ▸ hf
  have hcomp : (fun u : Vec2 ↦ f (u 0)) =
      f ∘ ⇑(innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) :=
    funext fun u ↦ congrArg f (congrFun hL u)
  rw [hcomp]
  exact hf'.comp_hasFDerivAt y
    (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).hasFDerivAt

private lemma partialVec2_ofReal_coord0 {f f' : ℝ → ℝ}
    (hf : ∀ r : ℝ, HasDerivAt f (f' r) r) (y : Vec2) :
    partialVec2 0 (fun u ↦ (f (u 0) : ℂ)) y = (f' (y 0) : ℂ) ∧
      partialVec2 1 (fun u ↦ (f (u 0) : ℂ)) y = 0 := by
  rw [partialVec2_ofReal, partialVec2_ofReal, (hasFDerivAt_coord0 (hf (y 0))).fderiv]
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]

private lemma partialVec2_one_zero (x : Vec2) :
    partialVec2 1 (fun _ : Vec2 ↦ (0 : ℂ)) x = 0 := by
  rw [partialVec2_apply, (hasFDerivAt_const (0 : ℂ) x).fderiv]; rfl

private lemma coord0_add_smul_single0 (x : Vec2) (s : ℝ) :
    (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = x 0 + s := by
  simp

private lemma coord0_add_smul_single1 (x : Vec2) (s : ℝ) :
    (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = x 0 := by
  simp

private lemma isLittleO_comp_zε {f : ℝ → ℝ} {df a b : ℝ}
    (hf : HasDerivAt f df 0) :
    Asymptotics.IsLittleO (nhds (0 : ℝ))
      (fun ε : ℝ ↦ f (ε * a + ε ^ 2 * b) - f 0 - (ε * a + ε ^ 2 * b) * df)
      (fun ε : ℝ ↦ ε) := by
  let zε : ℝ → ℝ := fun ε ↦ ε * a + ε ^ 2 * b
  have hz_cont : ContinuousAt zε 0 := by
    change ContinuousAt (fun ε : ℝ ↦ ε * a + ε ^ 2 * b) 0; fun_prop
  have hz_tendsto : Filter.Tendsto zε (nhds 0) (nhds 0) := by
    simpa [zε] using hz_cont.tendsto
  have hz_bigO : Asymptotics.IsBigO (nhds (0 : ℝ)) zε (fun ε : ℝ ↦ ε) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ a + ε * b) 0 := by fun_prop
    have hmul := (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (nhds 0)).mul (hc.tendsto.isBigO_one ℝ)
    have hz_eq : (fun ε : ℝ ↦ ε * (a + ε * b)) = zε := funext fun ε ↦ by dsimp [zε]; ring
    simpa only [hz_eq, mul_one] using hmul
  have ho : Asymptotics.IsLittleO (nhds (0 : ℝ))
      (fun z : ℝ ↦ f z - f 0 - z * df) (fun z : ℝ ↦ z) := by
    simpa only [zero_add, smul_eq_mul] using hasDerivAt_iff_isLittleO_nhds_zero.mp hf
  exact (ho.comp_tendsto hz_tendsto).trans_isBigO hz_bigO

private lemma isLittleO_eps_add_eps2 {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Asymptotics.IsLittleO (nhds (0 : ℝ)) f₁ (fun ε ↦ ε))
    (hf₂ : Filter.Tendsto f₂ (nhds (0 : ℝ)) (nhds 0)) :
    Asymptotics.IsLittleO (nhds (0 : ℝ)) (fun ε ↦ ε * f₁ ε + ε ^ 2 * f₂ ε)
      (fun ε ↦ ε ^ 2) := by
  have h1 : Asymptotics.IsLittleO (nhds (0 : ℝ)) (fun ε ↦ ε * f₁ ε) (fun ε ↦ ε ^ 2) := by
    have h := (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (nhds 0)).mul_isLittleO hf₁
    simpa only [← sq] using h
  have h2 : Asymptotics.IsLittleO (nhds (0 : ℝ)) (fun ε ↦ ε ^ 2 * f₂ ε) (fun ε ↦ ε ^ 2) := by
    have h := (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (nhds 0)).mul_isLittleO
      ((Asymptotics.isLittleO_one_iff (F := ℝ)).mpr hf₂)
    simpa only [mul_one] using h
  exact h1.add h2

/-- Unconditional, strictly non-degenerate finite-depth 2nd-order Stokes wave witness inhabiting
every hypothesis of both `trad_taylor_kin_second_order` and `trad_taylor_dyn_second_order` (with
3D Laplace equation, seabed impermeability at `z = -h`, linear dispersion `ω₀ > 0`, nonvanishing
fields at `(x, 0, t)`, and explicit `o(ε²)` free-surface kinematic/dynamic BC residuals) and
invoking both theorems to verify the 2nd-order Taylor identities. -/
theorem trad_taylor_second_order_nondegenerate_witness :
    let g : ℝ := 1
    let h : ℝ := 1
    let k₀ : ℝ := 1
    let ω₀ : ℝ := Real.sqrt (Real.tanh 1)
    let x : Vec2 := 0
    let t : ℝ := 0
    let ϕ : ℝ := Real.pi / 6
    let T₁ : ℝ := Real.tanh 1
    let T₂ : ℝ := Real.tanh 2
    let a₂ : ℝ := (3 - T₁ ^ 2) / (4 * T₁ ^ 3)
    let ζ₂₀ : ℝ := (T₁ ^ 2 - 1) / (4 * T₁)
    let b₂ : ℝ := 3 * (1 - T₁ ^ 4) / (8 * ω₀ * T₁ ^ 3)
    let ζ₁ : Vec2 → ℝ → ℝ := fun y s ↦ Real.cos (y 0 - ω₀ * s + ϕ)
    let Φ₁ : Vec2 → ℝ → ℝ → ℝ := fun y z s ↦
      (1 / ω₀) * (Real.cosh (z + 1) / Real.cosh 1) * Real.sin (y 0 - ω₀ * s + ϕ)
    let ζ₂ : Vec2 → ℝ → ℝ := fun y s ↦ a₂ * Real.cos (2 * (y 0 - ω₀ * s + ϕ)) + ζ₂₀
    let Φ₂ : Vec2 → ℝ → ℝ → ℝ := fun y z s ↦
      b₂ * (Real.cosh (2 * (z + 1)) / Real.cosh 2) * Real.sin (2 * (y 0 - ω₀ * s + ϕ))
    let dtζ₁ : ℝ := ω₀ * Real.sin ϕ
    let dtζ₂ : ℝ := 2 * ω₀ * a₂ * Real.sin (2 * ϕ)
    let dΦ₁z : ℝ := ω₀ * Real.sin ϕ
    let dΦ₁zz : ℝ := (1 / ω₀) * Real.sin ϕ
    let dΦ₂z : ℝ := 2 * b₂ * T₂ * Real.sin (2 * ϕ)
    let dtΦ₁z : ℝ := -Real.cos ϕ
    let dtΦ₁tz : ℝ := -T₁ * Real.cos ϕ
    let dtΦ₂z : ℝ := -2 * ω₀ * b₂ * Real.cos (2 * ϕ)
    let gζ₁ : Fin 2 → ℝ := ![-Real.sin ϕ, 0]
    let gζ₂ : Fin 2 → ℝ := ![-2 * a₂ * Real.sin (2 * ϕ), 0]
    let gΦ₁ : Fin 2 → ℝ := ![(1 / ω₀) * Real.cos ϕ, 0]
    let dgΦ₁z : Fin 2 → ℝ := ![ω₀ * Real.cos ϕ, 0]
    0 < g ∧ 0 < h ∧ 0 < k₀ ∧ 0 < ω₀ ∧
      ω₀ ^ 2 = g * k₀ * Real.tanh (k₀ * h) ∧
      T₂ = 2 * T₁ / (1 + T₁ ^ 2) ∧
      ζ₁ x t ≠ 0 ∧ Φ₁ x 0 t ≠ 0 ∧ ζ₂ x t ≠ 0 ∧ Φ₂ x 0 t ≠ 0 ∧
      (partialVec2 0 (partialVec2 0 (fun y ↦ (Φ₁ y 0 t : ℂ))) x +
        partialVec2 1 (partialVec2 1 (fun y ↦ (Φ₁ y 0 t : ℂ))) x +
        ((iteratedDeriv 2 (fun w ↦ Φ₁ x w t) 0 : ℝ) : ℂ) = 0) ∧
      (partialVec2 0 (partialVec2 0 (fun y ↦ (Φ₂ y 0 t : ℂ))) x +
        partialVec2 1 (partialVec2 1 (fun y ↦ (Φ₂ y 0 t : ℂ))) x +
        ((iteratedDeriv 2 (fun w ↦ Φ₂ x w t) 0 : ℝ) : ℂ) = 0) ∧
      deriv (fun z ↦ Φ₁ x z t) (-h) = 0 ∧
      deriv (fun z ↦ Φ₂ x z t) (-h) = 0 ∧
      (∀ ε : ℝ, HasDerivAt (fun s ↦ ε * ζ₁ x s + ε ^ 2 * ζ₂ x s)
        (ε * dtζ₁ + ε ^ 2 * dtζ₂) t) ∧
      (∀ ε : ℝ, ∀ l : Fin 2,
        HasDerivAt (fun s : ℝ ↦ ε * ζ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) t +
          ε ^ 2 * ζ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) t)
          (ε * gζ₁ l + ε ^ 2 * gζ₂ l) 0) ∧
      HasDerivAt (fun z ↦ Φ₁ x z t) dΦ₁z 0 ∧
      HasDerivAt (fun z ↦ deriv (fun w ↦ Φ₁ x w t) z) dΦ₁zz 0 ∧
      deriv (fun w ↦ Φ₁ x w t) 0 = dΦ₁z ∧
      HasDerivAt (fun z ↦ deriv (fun w ↦ Φ₂ x w t) z)
        (deriv (fun z ↦ deriv (fun w ↦ Φ₂ x w t) z) 0) 0 ∧
      deriv (fun z ↦ Φ₂ x z t) 0 = dΦ₂z ∧
      (∀ l : Fin 2,
        HasDerivAt (fun z ↦ deriv (fun s : ℝ ↦
          Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) z t) 0) (dgΦ₁z l) 0) ∧
      (∀ l : Fin 2,
        deriv (fun s : ℝ ↦ Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) 0 t) 0 = gΦ₁ l) ∧
      (∀ l : Fin 2,
        HasDerivAt (fun z ↦ deriv (fun s : ℝ ↦
          Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) z t) 0)
          (deriv (fun z ↦ deriv (fun s : ℝ ↦
            Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) z t) 0) 0) 0) ∧
      HasDerivAt (fun z ↦ deriv (fun s ↦ Φ₁ x z s) t) dtΦ₁tz 0 ∧
      deriv (fun s ↦ Φ₁ x 0 s) t = dtΦ₁z ∧
      HasDerivAt (fun z ↦ deriv (fun s ↦ Φ₂ x z s) t)
        (deriv (fun z ↦ deriv (fun s ↦ Φ₂ x z s) t) 0) 0 ∧
      deriv (fun s ↦ Φ₂ x 0 s) t = dtΦ₂z ∧
      Asymptotics.IsLittleO (nhds (0 : ℝ))
        (fun ε : ℝ ↦
          deriv (fun s ↦ ε * ζ₁ x s + ε ^ 2 * ζ₂ x s) t +
            (∑ l : Fin 2,
              deriv (fun s : ℝ ↦ ε * ζ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) t +
                ε ^ 2 * ζ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) t) 0 *
              deriv (fun s : ℝ ↦
                ε * Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ))
                  (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t +
                ε ^ 2 * Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ))
                  (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t) 0) -
            deriv (fun z ↦ ε * Φ₁ x z t + ε ^ 2 * Φ₂ x z t) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t))
        (fun ε : ℝ ↦ ε ^ 2) ∧
      Asymptotics.IsLittleO (nhds (0 : ℝ))
        (fun ε : ℝ ↦
          deriv (fun s ↦
            ε * Φ₁ x (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) s +
            ε ^ 2 * Φ₂ x (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) s) t +
            g * (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) +
            (1 / 2 : ℝ) *
              ((∑ l : Fin 2,
                deriv (fun s : ℝ ↦
                  ε * Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ))
                    (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t +
                  ε ^ 2 * Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ))
                    (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t) 0 ^ 2) +
               deriv (fun z ↦ ε * Φ₁ x z t + ε ^ 2 * Φ₂ x z t)
                 (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) ^ 2))
        (fun ε : ℝ ↦ ε ^ 2) ∧
      (∀ᶠ ε in nhds (0 : ℝ),
        deriv (fun s ↦
          ε * Φ₁ x (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) s +
          ε ^ 2 * Φ₂ x (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) s) t =
        ε * deriv (fun s ↦ Φ₁ x (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) s) t +
        ε ^ 2 * deriv (fun s ↦ Φ₂ x (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) s) t) ∧
      (∀ᶠ ε in nhds (0 : ℝ), ∀ l : Fin 2,
        deriv (fun s : ℝ ↦
          ε * Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t +
          ε ^ 2 * Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ))
            (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t) 0 =
        ε * deriv (fun s : ℝ ↦
          Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t) 0 +
        ε ^ 2 * deriv (fun s : ℝ ↦
          Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t) 0) ∧
      (∀ᶠ ε in nhds (0 : ℝ),
        deriv (fun z ↦ ε * Φ₁ x z t + ε ^ 2 * Φ₂ x z t) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) =
        ε * deriv (fun w ↦ Φ₁ x w t) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) +
        ε ^ 2 * deriv (fun w ↦ Φ₂ x w t) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t)) ∧
      dtζ₂ - dΦ₂z = ζ₁ x t * dΦ₁zz - (gζ₁ 0 * gΦ₁ 0 + gζ₁ 1 * gΦ₁ 1) ∧
      dtΦ₂z + g * ζ₂ x t = -ζ₁ x t * dtΦ₁tz - (1 / 2 : ℝ) * (gΦ₁ 0 ^ 2 + gΦ₁ 1 ^ 2 + dΦ₁z ^ 2) := by
  intro g h k₀ ω₀ x t ϕ T₁ T₂ a₂ ζ₂₀ b₂ ζ₁ Φ₁ ζ₂ Φ₂
    dtζ₁ dtζ₂ dΦ₁z dΦ₁zz dΦ₂z dtΦ₁z dtΦ₁tz dtΦ₂z gζ₁ gζ₂ gΦ₁ dgΦ₁z
  have hT1_pos : 0 < T₁ := tanh_pos_of_pos zero_lt_one
  have hT1_lt1 : T₁ < 1 := tanh_lt_one 1
  have hω_pos : 0 < ω₀ := Real.sqrt_pos.mpr hT1_pos
  have hω_ne : ω₀ ≠ 0 := hω_pos.ne'
  have hω_sq : ω₀ ^ 2 = T₁ := Real.sq_sqrt hT1_pos.le
  have hdisp : ω₀ ^ 2 = g * k₀ * Real.tanh (k₀ * h) := by
    simpa [g, h, k₀] using hω_sq
  have hT2_eq : T₂ = 2 * T₁ / (1 + T₁ ^ 2) := tanh_two_eq
  have hinv_T1 : (1 / ω₀) * T₁ = ω₀ := by
    field_simp [hω_ne]; exact hω_sq.symm
  have hc1_val : Real.cos ϕ = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hs1_val : Real.sin ϕ = 1 / 2 := Real.sin_pi_div_six
  have hc2_val : Real.cos (2 * ϕ) = 1 / 2 := by
    rw [show 2 * ϕ = Real.pi / 3 by dsimp [ϕ]; ring]; exact Real.cos_pi_div_three
  have hs2_val : Real.sin (2 * ϕ) = Real.sqrt 3 / 2 := by
    rw [show 2 * ϕ = Real.pi / 3 by dsimp [ϕ]; ring]; exact Real.sin_pi_div_three
  have hζ1_ne : ζ₁ x t ≠ 0 := by simp [ζ₁, x, t, hc1_val]
  have hΦ1_ne : Φ₁ x 0 t ≠ 0 := by
    simp [Φ₁, x, t, hs1_val, hω_ne, (Real.cosh_pos 1).ne']
  have hζ2_ne : ζ₂ x t ≠ 0 := by
    have hnum : 0 < 2 * T₁ ^ 4 - 3 * T₁ ^ 2 + 3 := by
      have hsq : 0 ≤ (T₁ ^ 2 - 3 / 4) ^ 2 := sq_nonneg _
      nlinarith
    have hval : ζ₂ x t = (2 * T₁ ^ 4 - 3 * T₁ ^ 2 + 3) / (8 * T₁ ^ 3) := by
      simp only [ζ₂, x, t, a₂, ζ₂₀, PiLp.zero_apply, mul_zero, sub_zero, zero_add, hc2_val]
      field_simp [hT1_pos.ne']; ring
    rw [hval]; exact div_ne_zero hnum.ne' (by positivity)
  have hΦ2_ne : Φ₂ x 0 t ≠ 0 := by
    have hc : Real.cosh (2 * (0 + 1)) / Real.cosh 2 = 1 := by
      rw [zero_add, mul_one, div_self (Real.cosh_pos 2).ne']
    have hb2_pos : 0 < b₂ := by
      have hT1_sq : T₁ ^ 2 < 1 := by nlinarith
      have hnum : 0 < 1 - T₁ ^ 4 := by nlinarith [sq_nonneg (T₁ ^ 2)]
      dsimp only [b₂]; positivity
    have hval : Φ₂ x 0 t = b₂ * (Real.sqrt 3 / 2) := by
      dsimp only [Φ₂]
      rw [show x 0 - ω₀ * t + ϕ = ϕ by simp [x, t], hc, mul_one, hs2_val]
    rw [hval]; exact mul_ne_zero hb2_pos.ne' (ne_of_gt (by positivity))
  let V₁ : ℝ → ℝ := fun z ↦ Real.cosh (z + 1) / Real.cosh 1
  let W₁ : ℝ → ℝ := fun z ↦ Real.sinh (z + 1) / Real.cosh 1
  let V₂ : ℝ → ℝ := fun z ↦ Real.cosh (2 * (z + 1)) / Real.cosh 2
  let W₂ : ℝ → ℝ := fun z ↦ Real.sinh (2 * (z + 1)) / Real.cosh 2
  have hV1_0 : V₁ 0 = 1 := by dsimp [V₁]; rw [zero_add, div_self (Real.cosh_pos 1).ne']
  have hW1_0 : W₁ 0 = T₁ := by
    dsimp [W₁, T₁]; rw [zero_add, Real.tanh_eq_sinh_div_cosh]
  have hV2_0 : V₂ 0 = 1 := by dsimp [V₂]; rw [zero_add, mul_one, div_self (Real.cosh_pos 2).ne']
  have hW2_0 : W₂ 0 = T₂ := by
    dsimp [W₂, T₂]; rw [zero_add, mul_one, Real.tanh_eq_sinh_div_cosh]
  have hV1_d : ∀ z : ℝ, HasDerivAt V₁ (W₁ z) z := fun z ↦ by
    have hd := (hasDerivAt_cosh_affine 1 1 z).div_const (Real.cosh 1)
    simpa [V₁, W₁] using hd
  have hW1_d : ∀ z : ℝ, HasDerivAt W₁ (V₁ z) z := fun z ↦ by
    have hd := (hasDerivAt_sinh_affine 1 1 z).div_const (Real.cosh 1)
    simpa [W₁, V₁] using hd
  have hV2_d : ∀ z : ℝ, HasDerivAt V₂ (2 * W₂ z) z := fun z ↦ by
    have hd := (hasDerivAt_cosh_affine 2 2 z).div_const (Real.cosh 2)
    have hfun : (fun w ↦ Real.cosh (2 * w + 2) / Real.cosh 2) = V₂ :=
      funext fun w ↦ by dsimp [V₂]; rw [show 2 * (w + 1) = 2 * w + 2 by ring]
    have hval : 2 * Real.sinh (2 * z + 2) / Real.cosh 2 = 2 * W₂ z := by
      dsimp [W₂]; rw [show 2 * (z + 1) = 2 * z + 2 by ring]; ring
    rw [hfun, hval] at hd; exact hd
  have hW2_d : ∀ z : ℝ, HasDerivAt W₂ (2 * V₂ z) z := fun z ↦ by
    have hd := (hasDerivAt_sinh_affine 2 2 z).div_const (Real.cosh 2)
    have hfun : (fun w ↦ Real.sinh (2 * w + 2) / Real.cosh 2) = W₂ :=
      funext fun w ↦ by dsimp [W₂]; rw [show 2 * (w + 1) = 2 * w + 2 by ring]
    have hval : 2 * Real.cosh (2 * z + 2) / Real.cosh 2 = 2 * V₂ z := by
      dsimp [V₂]; rw [show 2 * (z + 1) = 2 * z + 2 by ring]; ring
    rw [hfun, hval] at hd; exact hd
  have hΦ1_z_all : ∀ z : ℝ,
      HasDerivAt (fun w ↦ Φ₁ x w t) ((1 / ω₀) * W₁ z * Real.sin ϕ) z := fun z ↦ by
    have hd := ((hV1_d z).const_mul (1 / ω₀)).mul_const (Real.sin (x 0 - ω₀ * t + ϕ))
    simpa [Φ₁, V₁, x, t] using hd
  have hΦ2_z_all : ∀ z : ℝ,
      HasDerivAt (fun w ↦ Φ₂ x w t) (2 * b₂ * W₂ z * Real.sin (2 * ϕ)) z := fun z ↦ by
    have hd := ((hV2_d z).const_mul b₂).mul_const (Real.sin (2 * (x 0 - ω₀ * t + ϕ)))
    have hfun : (fun w ↦ b₂ * V₂ w * Real.sin (2 * (x 0 - ω₀ * t + ϕ))) =
        fun w ↦ Φ₂ x w t :=
      funext fun w ↦ by dsimp [Φ₂, V₂]
    have hval : b₂ * (2 * W₂ z) * Real.sin (2 * (x 0 - ω₀ * t + ϕ)) =
        2 * b₂ * W₂ z * Real.sin (2 * ϕ) := by
      rw [show x 0 - ω₀ * t + ϕ = ϕ by simp [x, t]]; ring
    rw [hfun, hval] at hd; exact hd
  have hlap1 :
      partialVec2 0 (partialVec2 0 (fun y ↦ (Φ₁ y 0 t : ℂ))) x +
        partialVec2 1 (partialVec2 1 (fun y ↦ (Φ₁ y 0 t : ℂ))) x +
        ((iteratedDeriv 2 (fun w ↦ Φ₁ x w t) 0 : ℝ) : ℂ) = 0 := by
    let f₁ : ℝ → ℝ := fun r ↦ (1 / ω₀) * Real.sin (r - ω₀ * t + ϕ)
    let f₁' : ℝ → ℝ := fun r ↦ (1 / ω₀) * Real.cos (r - ω₀ * t + ϕ)
    let f₁'' : ℝ → ℝ := fun r ↦ -(1 / ω₀) * Real.sin (r - ω₀ * t + ϕ)
    have hf1_eq : (fun y : Vec2 ↦ (Φ₁ y 0 t : ℂ)) = fun y : Vec2 ↦ (f₁ (y 0) : ℂ) :=
      funext fun y ↦ by
        dsimp only [Φ₁, f₁]; rw [show Real.cosh (0 + 1) / Real.cosh 1 = 1 from hV1_0, mul_one]
    have hf1_d : ∀ r : ℝ, HasDerivAt f₁ (f₁' r) r := fun r ↦ by
      have hd := (hasDerivAt_sin_affine 1 (-ω₀ * t + ϕ) r).const_mul (1 / ω₀)
      have hfun : (fun u ↦ (1 / ω₀) * Real.sin (1 * u + (-ω₀ * t + ϕ))) = f₁ :=
        funext fun u ↦ by dsimp only [f₁]; rw [show 1 * u + (-ω₀ * t + ϕ) = u - ω₀ * t + ϕ by ring]
      have hval : (1 / ω₀) * (1 * Real.cos (1 * r + (-ω₀ * t + ϕ))) = f₁' r := by
        dsimp only [f₁']; rw [show 1 * r + (-ω₀ * t + ϕ) = r - ω₀ * t + ϕ by ring, one_mul]
      rw [hfun, hval] at hd; exact hd
    have hf1'_d : ∀ r : ℝ, HasDerivAt f₁' (f₁'' r) r := fun r ↦ by
      have hd := (hasDerivAt_cos_affine 1 (-ω₀ * t + ϕ) r).const_mul (1 / ω₀)
      have hfun : (fun u ↦ (1 / ω₀) * Real.cos (1 * u + (-ω₀ * t + ϕ))) = f₁' :=
        funext fun u ↦ by dsimp only [f₁']; rw [show 1 * u + (-ω₀ * t + ϕ) = u - ω₀ * t + ϕ by ring]
      have hval : (1 / ω₀) * (-1 * Real.sin (1 * r + (-ω₀ * t + ϕ))) = f₁'' r := by
        dsimp only [f₁'']; rw [show 1 * r + (-ω₀ * t + ϕ) = r - ω₀ * t + ϕ by ring]; ring
      rw [hfun, hval] at hd; exact hd
    have hp0 : partialVec2 0 (fun y ↦ (Φ₁ y 0 t : ℂ)) = fun y ↦ (f₁' (y 0) : ℂ) := by
      rw [hf1_eq]; funext y; exact (partialVec2_ofReal_coord0 hf1_d y).1
    have hp1 : partialVec2 1 (fun y ↦ (Φ₁ y 0 t : ℂ)) = fun _ ↦ 0 := by
      rw [hf1_eq]; funext y; exact (partialVec2_ofReal_coord0 hf1_d y).2
    have hpx0 : partialVec2 0 (partialVec2 0 (fun y ↦ (Φ₁ y 0 t : ℂ))) x = (f₁'' (x 0) : ℂ) := by
      rw [hp0]; exact (partialVec2_ofReal_coord0 hf1'_d x).1
    have hpx1 : partialVec2 1 (partialVec2 1 (fun y ↦ (Φ₁ y 0 t : ℂ))) x = 0 := by
      rw [hp1]; exact partialVec2_one_zero x
    have hd1 : deriv (fun w ↦ Φ₁ x w t) = fun z ↦ (1 / ω₀) * W₁ z * Real.sin ϕ :=
      funext fun z ↦ (hΦ1_z_all z).deriv
    have hd2 : HasDerivAt (deriv (fun w ↦ Φ₁ x w t)) ((1 / ω₀) * V₁ 0 * Real.sin ϕ) 0 := by
      rw [hd1]; exact ((hW1_d 0).const_mul (1 / ω₀)).mul_const (Real.sin ϕ)
    have hz : iteratedDeriv 2 (fun w ↦ Φ₁ x w t) 0 = (1 / ω₀) * Real.sin ϕ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv, hV1_0, mul_one]
    rw [hpx0, hpx1, hz]; simp [f₁'', x, t]
  have hlap2 :
      partialVec2 0 (partialVec2 0 (fun y ↦ (Φ₂ y 0 t : ℂ))) x +
        partialVec2 1 (partialVec2 1 (fun y ↦ (Φ₂ y 0 t : ℂ))) x +
        ((iteratedDeriv 2 (fun w ↦ Φ₂ x w t) 0 : ℝ) : ℂ) = 0 := by
    let f₂ : ℝ → ℝ := fun r ↦ b₂ * Real.sin (2 * (r - ω₀ * t + ϕ))
    let f₂' : ℝ → ℝ := fun r ↦ 2 * b₂ * Real.cos (2 * (r - ω₀ * t + ϕ))
    let f₂'' : ℝ → ℝ := fun r ↦ -4 * b₂ * Real.sin (2 * (r - ω₀ * t + ϕ))
    have hf2_eq : (fun y : Vec2 ↦ (Φ₂ y 0 t : ℂ)) = fun y : Vec2 ↦ (f₂ (y 0) : ℂ) :=
      funext fun y ↦ by
        dsimp only [Φ₂, f₂]; rw [show Real.cosh (2 * (0 + 1)) / Real.cosh 2 = 1 from hV2_0, mul_one]
    have hf2_d : ∀ r : ℝ, HasDerivAt f₂ (f₂' r) r := fun r ↦ by
      have hd := (hasDerivAt_sin_affine 2 (2 * (-ω₀ * t + ϕ)) r).const_mul b₂
      have hfun : (fun u ↦ b₂ * Real.sin (2 * u + 2 * (-ω₀ * t + ϕ))) = f₂ :=
        funext fun u ↦ by
          dsimp only [f₂]; rw [show 2 * u + 2 * (-ω₀ * t + ϕ) = 2 * (u - ω₀ * t + ϕ) by ring]
      have hval : b₂ * (2 * Real.cos (2 * r + 2 * (-ω₀ * t + ϕ))) = f₂' r := by
        dsimp only [f₂']; rw [show 2 * r + 2 * (-ω₀ * t + ϕ) = 2 * (r - ω₀ * t + ϕ) by ring]; ring
      rw [hfun, hval] at hd; exact hd
    have hf2'_d : ∀ r : ℝ, HasDerivAt f₂' (f₂'' r) r := fun r ↦ by
      have hd := (hasDerivAt_cos_affine 2 (2 * (-ω₀ * t + ϕ)) r).const_mul (2 * b₂)
      have hfun : (fun u ↦ 2 * b₂ * Real.cos (2 * u + 2 * (-ω₀ * t + ϕ))) = f₂' :=
        funext fun u ↦ by
          dsimp only [f₂']; rw [show 2 * u + 2 * (-ω₀ * t + ϕ) = 2 * (u - ω₀ * t + ϕ) by ring]
      have hval : 2 * b₂ * (-2 * Real.sin (2 * r + 2 * (-ω₀ * t + ϕ))) = f₂'' r := by
        dsimp only [f₂'']; rw [show 2 * r + 2 * (-ω₀ * t + ϕ) = 2 * (r - ω₀ * t + ϕ) by ring]; ring
      rw [hfun, hval] at hd; exact hd
    have hp0 : partialVec2 0 (fun y ↦ (Φ₂ y 0 t : ℂ)) = fun y ↦ (f₂' (y 0) : ℂ) := by
      rw [hf2_eq]; funext y; exact (partialVec2_ofReal_coord0 hf2_d y).1
    have hp1 : partialVec2 1 (fun y ↦ (Φ₂ y 0 t : ℂ)) = fun _ ↦ 0 := by
      rw [hf2_eq]; funext y; exact (partialVec2_ofReal_coord0 hf2_d y).2
    have hpx0 : partialVec2 0 (partialVec2 0 (fun y ↦ (Φ₂ y 0 t : ℂ))) x = (f₂'' (x 0) : ℂ) := by
      rw [hp0]; exact (partialVec2_ofReal_coord0 hf2'_d x).1
    have hpx1 : partialVec2 1 (partialVec2 1 (fun y ↦ (Φ₂ y 0 t : ℂ))) x = 0 := by
      rw [hp1]; exact partialVec2_one_zero x
    have hd1 : deriv (fun w ↦ Φ₂ x w t) = fun z ↦ 2 * b₂ * W₂ z * Real.sin (2 * ϕ) :=
      funext fun z ↦ (hΦ2_z_all z).deriv
    have hd2 : HasDerivAt (deriv (fun w ↦ Φ₂ x w t)) (4 * b₂ * V₂ 0 * Real.sin (2 * ϕ)) 0 := by
      rw [hd1]
      convert ((hW2_d 0).const_mul (2 * b₂)).mul_const (Real.sin (2 * ϕ)) using 1; ring
    have hz : iteratedDeriv 2 (fun w ↦ Φ₂ x w t) 0 = 4 * b₂ * Real.sin (2 * ϕ) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv, hV2_0, mul_one]
    rw [hpx0, hpx1, hz]; simp [f₂'', x, t]
  have hsea1 : deriv (fun z ↦ Φ₁ x z t) (-h) = 0 := by
    rw [(hΦ1_z_all (-h)).deriv]; simp [W₁, h]
  have hsea2 : deriv (fun z ↦ Φ₂ x z t) (-h) = 0 := by
    rw [(hΦ2_z_all (-h)).deriv]; simp [W₂, h]
  have hζ1_t0 : HasDerivAt (fun s ↦ ζ₁ x s) dtζ₁ t := by
    have hd := hasDerivAt_cos_affine (-ω₀) (x 0 + ϕ) t
    have hfun : (fun s ↦ Real.cos (-ω₀ * s + (x 0 + ϕ))) = fun s ↦ ζ₁ x s :=
      funext fun s ↦ by dsimp only [ζ₁]; rw [show -ω₀ * s + (x 0 + ϕ) = x 0 - ω₀ * s + ϕ by ring]
    rw [hfun] at hd
    simpa [dtζ₁, x, t] using hd
  have hζ2_t0 : HasDerivAt (fun s ↦ ζ₂ x s) dtζ₂ t := by
    have hd := ((hasDerivAt_cos_affine (-2 * ω₀) (2 * (x 0 + ϕ)) t).const_mul a₂).add_const ζ₂₀
    have hfun : (fun s ↦ a₂ * Real.cos (-2 * ω₀ * s + 2 * (x 0 + ϕ)) + ζ₂₀) = fun s ↦ ζ₂ x s :=
      funext fun s ↦ by
        dsimp only [ζ₂]; rw [show -2 * ω₀ * s + 2 * (x 0 + ϕ) = 2 * (x 0 - ω₀ * s + ϕ) by ring]
    rw [hfun] at hd
    convert hd using 1
    simp only [dtζ₂, x, t, PiLp.zero_apply, mul_zero, zero_add]; ring
  have hζ_t : ∀ ε : ℝ,
      HasDerivAt (fun s ↦ ε * ζ₁ x s + ε ^ 2 * ζ₂ x s) (ε * dtζ₁ + ε ^ 2 * dtζ₂) t :=
    fun ε ↦ (hζ1_t0.const_mul ε).add (hζ2_t0.const_mul (ε ^ 2))
  have hζ1_x0_0 :
      HasDerivAt (fun s : ℝ ↦ ζ₁ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t)
        (gζ₁ 0) 0 := by
    have hfun : (fun s : ℝ ↦ ζ₁ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t) =
        fun s ↦ Real.cos (1 * s + (-ω₀ * t + ϕ)) :=
      funext fun s ↦ by
        dsimp only [ζ₁]; rw [coord0_add_smul_single0 x s]
        rw [show x 0 + s - ω₀ * t + ϕ = 1 * s + (-ω₀ * t + ϕ) by simp [x]; ring]
    rw [hfun]; simpa [gζ₁, t] using hasDerivAt_cos_affine 1 (-ω₀ * t + ϕ) 0
  have hζ1_x0_1 :
      HasDerivAt (fun s : ℝ ↦ ζ₁ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t)
        (gζ₁ 1) 0 := by
    have hfun : (fun s : ℝ ↦ ζ₁ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t) =
        fun _ ↦ Real.cos (x 0 - ω₀ * t + ϕ) :=
      funext fun s ↦ by dsimp only [ζ₁]; rw [coord0_add_smul_single1 x s]
    rw [hfun]; simpa [gζ₁] using hasDerivAt_const (0 : ℝ) (Real.cos (x 0 - ω₀ * t + ϕ))
  have hζ1_x0 : ∀ l : Fin 2,
      HasDerivAt (fun s : ℝ ↦ ζ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) t) (gζ₁ l) 0 :=
    fun l ↦ by
      fin_cases l
      · exact hζ1_x0_0
      · exact hζ1_x0_1
  have hζ2_x0_0 :
      HasDerivAt (fun s : ℝ ↦ ζ₂ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t)
        (gζ₂ 0) 0 := by
    have hfun : (fun s : ℝ ↦ ζ₂ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t) =
        fun s ↦ a₂ * Real.cos (2 * s + 2 * (-ω₀ * t + ϕ)) + ζ₂₀ :=
      funext fun s ↦ by
        dsimp only [ζ₂]; rw [coord0_add_smul_single0 x s]
        rw [show 2 * (x 0 + s - ω₀ * t + ϕ) = 2 * s + 2 * (-ω₀ * t + ϕ) by simp [x]; ring]
    rw [hfun]
    convert ((hasDerivAt_cos_affine 2 (2 * (-ω₀ * t + ϕ)) 0).const_mul a₂).add_const ζ₂₀ using 1
    simp only [gζ₂, t, mul_zero, zero_add, Matrix.cons_val_zero]; ring
  have hζ2_x0_1 :
      HasDerivAt (fun s : ℝ ↦ ζ₂ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t)
        (gζ₂ 1) 0 := by
    have hfun : (fun s : ℝ ↦ ζ₂ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t) =
        fun _ ↦ a₂ * Real.cos (2 * (x 0 - ω₀ * t + ϕ)) + ζ₂₀ :=
      funext fun s ↦ by dsimp only [ζ₂]; rw [coord0_add_smul_single1 x s]
    rw [hfun]
    simpa [gζ₂] using hasDerivAt_const (0 : ℝ) (a₂ * Real.cos (2 * (x 0 - ω₀ * t + ϕ)) + ζ₂₀)
  have hζ2_x0 : ∀ l : Fin 2,
      HasDerivAt (fun s : ℝ ↦ ζ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) t) (gζ₂ l) 0 :=
    fun l ↦ by
      fin_cases l
      · exact hζ2_x0_0
      · exact hζ2_x0_1
  have hζ_x : ∀ ε : ℝ, ∀ l : Fin 2,
      HasDerivAt (fun s : ℝ ↦ ε * ζ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) t +
        ε ^ 2 * ζ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) t)
        (ε * gζ₁ l + ε ^ 2 * gζ₂ l) 0 :=
    fun ε l ↦ ((hζ1_x0 l).const_mul ε).add ((hζ2_x0 l).const_mul (ε ^ 2))
  have hΦ₁_z0 : HasDerivAt (fun z ↦ Φ₁ x z t) dΦ₁z 0 := by
    have hval : (1 / ω₀) * W₁ 0 * Real.sin ϕ = dΦ₁z := by
      rw [hW1_0]; dsimp only [dΦ₁z]; linear_combination Real.sin ϕ * hinv_T1
    exact hval ▸ hΦ1_z_all 0
  have hΦ₁_z0_val : deriv (fun w ↦ Φ₁ x w t) 0 = dΦ₁z := hΦ₁_z0.deriv
  have hΦ₁_zz0 : HasDerivAt (fun z ↦ deriv (fun w ↦ Φ₁ x w t) z) dΦ₁zz 0 := by
    have hd1 : deriv (fun w ↦ Φ₁ x w t) = fun z ↦ (1 / ω₀) * W₁ z * Real.sin ϕ :=
      funext fun z ↦ (hΦ1_z_all z).deriv
    rw [hd1]
    have hd := ((hW1_d 0).const_mul (1 / ω₀)).mul_const (Real.sin ϕ)
    simpa [dΦ₁zz, hV1_0] using hd
  have hΦ₂_z0_val : deriv (fun z ↦ Φ₂ x z t) 0 = dΦ₂z := by
    rw [(hΦ2_z_all 0).deriv, hW2_0]
  have hΦ₂_z0_aux : HasDerivAt (fun z ↦ deriv (fun w ↦ Φ₂ x w t) z)
      (4 * b₂ * V₂ 0 * Real.sin (2 * ϕ)) 0 := by
    have hd1 : deriv (fun w ↦ Φ₂ x w t) = fun z ↦ 2 * b₂ * W₂ z * Real.sin (2 * ϕ) :=
      funext fun z ↦ (hΦ2_z_all z).deriv
    rw [hd1]
    convert ((hW2_d 0).const_mul (2 * b₂)).mul_const (Real.sin (2 * ϕ)) using 1; ring
  have hΦ₂_z0 : HasDerivAt (fun z ↦ deriv (fun w ↦ Φ₂ x w t) z)
      (deriv (fun z ↦ deriv (fun w ↦ Φ₂ x w t) z) 0) 0 :=
    hΦ₂_z0_aux.deriv ▸ hΦ₂_z0_aux
  have hΦ1_xl_0 : ∀ z : ℝ,
      HasDerivAt (fun s : ℝ ↦ Φ₁ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) z t)
        ((1 / ω₀) * V₁ z * Real.cos ϕ) 0 := fun z ↦ by
    have hfun : (fun s : ℝ ↦ Φ₁ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) z t) =
        fun s ↦ (1 / ω₀) * V₁ z * Real.sin (1 * s + (-ω₀ * t + ϕ)) :=
      funext fun s ↦ by
        dsimp only [Φ₁, V₁]; rw [coord0_add_smul_single0 x s]
        rw [show x 0 + s - ω₀ * t + ϕ = 1 * s + (-ω₀ * t + ϕ) by simp [x]; ring]
    rw [hfun]
    simpa [t] using (hasDerivAt_sin_affine 1 (-ω₀ * t + ϕ) 0).const_mul ((1 / ω₀) * V₁ z)
  have hΦ1_xl_1 : ∀ z : ℝ,
      HasDerivAt (fun s : ℝ ↦ Φ₁ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) z t) 0 0 :=
    fun z ↦ by
      have hfun : (fun s : ℝ ↦ Φ₁ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) z t) =
          fun _ ↦ (1 / ω₀) * V₁ z * Real.sin (x 0 - ω₀ * t + ϕ) :=
        funext fun s ↦ by dsimp only [Φ₁, V₁]; rw [coord0_add_smul_single1 x s]
      rw [hfun]; exact hasDerivAt_const (0 : ℝ) _
  have hΦ1_xl : ∀ z : ℝ, ∀ l : Fin 2,
      HasDerivAt (fun s : ℝ ↦ Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) z t)
        (if l = 0 then (1 / ω₀) * V₁ z * Real.cos ϕ else 0) 0 := fun z l ↦ by
    fin_cases l
    · exact hΦ1_xl_0 z
    · exact hΦ1_xl_1 z
  have hΦ2_xl_0 : ∀ z : ℝ,
      HasDerivAt (fun s : ℝ ↦ Φ₂ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) z t)
        (2 * b₂ * V₂ z * Real.cos (2 * ϕ)) 0 := fun z ↦ by
    have hfun : (fun s : ℝ ↦ Φ₂ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) z t) =
        fun s ↦ b₂ * V₂ z * Real.sin (2 * s + 2 * (-ω₀ * t + ϕ)) :=
      funext fun s ↦ by
        dsimp only [Φ₂, V₂]; rw [coord0_add_smul_single0 x s]
        rw [show 2 * (x 0 + s - ω₀ * t + ϕ) = 2 * s + 2 * (-ω₀ * t + ϕ) by simp [x]; ring]
    rw [hfun]
    convert (hasDerivAt_sin_affine 2 (2 * (-ω₀ * t + ϕ)) 0).const_mul (b₂ * V₂ z) using 1
    simp only [t, mul_zero, zero_add]; ring
  have hΦ2_xl_1 : ∀ z : ℝ,
      HasDerivAt (fun s : ℝ ↦ Φ₂ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) z t) 0 0 :=
    fun z ↦ by
      have hfun : (fun s : ℝ ↦ Φ₂ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) z t) =
          fun _ ↦ b₂ * V₂ z * Real.sin (2 * (x 0 - ω₀ * t + ϕ)) :=
        funext fun s ↦ by dsimp only [Φ₂, V₂]; rw [coord0_add_smul_single1 x s]
      rw [hfun]; exact hasDerivAt_const (0 : ℝ) _
  have hΦ2_xl : ∀ z : ℝ, ∀ l : Fin 2,
      HasDerivAt (fun s : ℝ ↦ Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) z t)
        (if l = 0 then 2 * b₂ * V₂ z * Real.cos (2 * ϕ) else 0) 0 := fun z l ↦ by
    fin_cases l
    · exact hΦ2_xl_0 z
    · exact hΦ2_xl_1 z
  have hΦ₁_x_0 :
      HasDerivAt (fun z ↦ deriv (fun s : ℝ ↦
        Φ₁ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) z t) 0) (dgΦ₁z 0) 0 := by
    have hfun : (fun z ↦ deriv (fun s : ℝ ↦
        Φ₁ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) z t) 0) =
        fun z ↦ (1 / ω₀) * V₁ z * Real.cos ϕ :=
      funext fun z ↦ (hΦ1_xl_0 z).deriv
    rw [hfun]
    have hd := ((hV1_d 0).const_mul (1 / ω₀)).mul_const (Real.cos ϕ)
    have hval : (1 / ω₀) * W₁ 0 * Real.cos ϕ = dgΦ₁z 0 := by
      rw [hW1_0]; simp only [dgΦ₁z, Matrix.cons_val_zero]; linear_combination Real.cos ϕ * hinv_T1
    exact hval ▸ hd
  have hΦ₁_x_1 :
      HasDerivAt (fun z ↦ deriv (fun s : ℝ ↦
        Φ₁ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) z t) 0) (dgΦ₁z 1) 0 := by
    have hfun : (fun z ↦ deriv (fun s : ℝ ↦
        Φ₁ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) z t) 0) = fun _ ↦ 0 :=
      funext fun z ↦ (hΦ1_xl_1 z).deriv
    rw [hfun]; simpa [dgΦ₁z] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hΦ₁_x : ∀ l : Fin 2,
      HasDerivAt (fun z ↦ deriv (fun s : ℝ ↦
        Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) z t) 0) (dgΦ₁z l) 0 := fun l ↦ by
    fin_cases l
    · exact hΦ₁_x_0
    · exact hΦ₁_x_1
  have hΦ₁_x0 : ∀ l : Fin 2,
      deriv (fun s : ℝ ↦ Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) 0 t) 0 = gΦ₁ l := by
    intro l; rw [(hΦ1_xl 0 l).deriv]; fin_cases l <;> simp [gΦ₁, hV1_0]
  have hΦ₂_x_0 :
      HasDerivAt (fun z ↦ deriv (fun s : ℝ ↦
        Φ₂ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) z t) 0)
        (deriv (fun z ↦ deriv (fun s : ℝ ↦
          Φ₂ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) z t) 0) 0) 0 := by
    have hfun : (fun z ↦ deriv (fun s : ℝ ↦
        Φ₂ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) z t) 0) =
        fun z ↦ 2 * b₂ * V₂ z * Real.cos (2 * ϕ) :=
      funext fun z ↦ (hΦ2_xl_0 z).deriv
    have haux : HasDerivAt (fun z ↦ 2 * b₂ * V₂ z * Real.cos (2 * ϕ))
        (4 * b₂ * W₂ 0 * Real.cos (2 * ϕ)) 0 := by
      convert ((hV2_d 0).const_mul (2 * b₂)).mul_const (Real.cos (2 * ϕ)) using 1; ring
    rw [hfun]; exact haux.deriv ▸ haux
  have hΦ₂_x_1 :
      HasDerivAt (fun z ↦ deriv (fun s : ℝ ↦
        Φ₂ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) z t) 0)
        (deriv (fun z ↦ deriv (fun s : ℝ ↦
          Φ₂ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) z t) 0) 0) 0 := by
    have hfun : (fun z ↦ deriv (fun s : ℝ ↦
        Φ₂ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) z t) 0) = fun _ ↦ 0 :=
      funext fun z ↦ (hΦ2_xl_1 z).deriv
    have haux : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 := hasDerivAt_const (0 : ℝ) (0 : ℝ)
    rw [hfun]; convert haux using 1; exact haux.deriv
  have hΦ₂_x : ∀ l : Fin 2,
      HasDerivAt (fun z ↦ deriv (fun s : ℝ ↦
        Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) z t) 0)
        (deriv (fun z ↦ deriv (fun s : ℝ ↦
          Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) z t) 0) 0) 0 := fun l ↦ by
    fin_cases l
    · exact hΦ₂_x_0
    · exact hΦ₂_x_1
  have hΦ1_s_all : ∀ z : ℝ,
      HasDerivAt (fun s ↦ Φ₁ x z s) (-V₁ z * Real.cos ϕ) t := fun z ↦ by
    have hfun : (fun s ↦ Φ₁ x z s) = fun s ↦ (1 / ω₀) * V₁ z * Real.sin (-ω₀ * s + (x 0 + ϕ)) :=
      funext fun s ↦ by
        dsimp only [Φ₁, V₁]; rw [show x 0 - ω₀ * s + ϕ = -ω₀ * s + (x 0 + ϕ) by ring]
    rw [hfun]
    have hd := (hasDerivAt_sin_affine (-ω₀) (x 0 + ϕ) t).const_mul ((1 / ω₀) * V₁ z)
    convert hd using 1
    simp only [x, t, PiLp.zero_apply, mul_zero, zero_add, neg_mul]
    field_simp [hω_ne]
  have hΦ2_s_all : ∀ z : ℝ,
      HasDerivAt (fun s ↦ Φ₂ x z s) (-2 * ω₀ * b₂ * V₂ z * Real.cos (2 * ϕ)) t := fun z ↦ by
    have hfun : (fun s ↦ Φ₂ x z s) =
        fun s ↦ b₂ * V₂ z * Real.sin (-2 * ω₀ * s + 2 * (x 0 + ϕ)) :=
      funext fun s ↦ by
        dsimp only [Φ₂, V₂]; rw [show 2 * (x 0 - ω₀ * s + ϕ) = -2 * ω₀ * s + 2 * (x 0 + ϕ) by ring]
    rw [hfun]
    have hd := (hasDerivAt_sin_affine (-2 * ω₀) (2 * (x 0 + ϕ)) t).const_mul (b₂ * V₂ z)
    convert hd using 1
    simp only [x, t, PiLp.zero_apply, mul_zero, zero_add]; ring
  have hΦ₁_tz0 : HasDerivAt (fun z ↦ deriv (fun s ↦ Φ₁ x z s) t) dtΦ₁tz 0 := by
    have hfun : (fun z ↦ deriv (fun s ↦ Φ₁ x z s) t) = fun z ↦ -V₁ z * Real.cos ϕ :=
      funext fun z ↦ (hΦ1_s_all z).deriv
    rw [hfun]
    have hd := (hV1_d 0).neg.mul_const (Real.cos ϕ)
    simpa [dtΦ₁tz, hW1_0] using hd
  have hΦ₁_tz0_val : deriv (fun s ↦ Φ₁ x 0 s) t = dtΦ₁z := by
    rw [(hΦ1_s_all 0).deriv, hV1_0]; simp [dtΦ₁z]
  have hΦ₂_t0_aux : HasDerivAt (fun z ↦ deriv (fun s ↦ Φ₂ x z s) t)
      (-4 * ω₀ * b₂ * W₂ 0 * Real.cos (2 * ϕ)) 0 := by
    have hfun : (fun z ↦ deriv (fun s ↦ Φ₂ x z s) t) =
        fun z ↦ -2 * ω₀ * b₂ * V₂ z * Real.cos (2 * ϕ) :=
      funext fun z ↦ (hΦ2_s_all z).deriv
    rw [hfun]
    convert ((hV2_d 0).const_mul (-2 * ω₀ * b₂)).mul_const (Real.cos (2 * ϕ)) using 1; ring
  have hΦ₂_t0 : HasDerivAt (fun z ↦ deriv (fun s ↦ Φ₂ x z s) t)
      (deriv (fun z ↦ deriv (fun s ↦ Φ₂ x z s) t) 0) 0 :=
    hΦ₂_t0_aux.deriv ▸ hΦ₂_t0_aux
  have hΦ₂_t0_val : deriv (fun s ↦ Φ₂ x 0 s) t = dtΦ₂z := by
    rw [(hΦ2_s_all 0).deriv, hV2_0]; simp [dtΦ₂z]
  let zε : ℝ → ℝ := fun ε ↦ ε * ζ₁ x t + ε ^ 2 * ζ₂ x t
  have hdtΦ_all : ∀ ε : ℝ,
      deriv (fun s ↦ ε * Φ₁ x (zε ε) s + ε ^ 2 * Φ₂ x (zε ε) s) t =
      ε * deriv (fun s ↦ Φ₁ x (zε ε) s) t + ε ^ 2 * deriv (fun s ↦ Φ₂ x (zε ε) s) t := by
    intro ε
    have h1 := hΦ1_s_all (zε ε)
    have h2 := hΦ2_s_all (zε ε)
    have hsum : HasDerivAt (fun s ↦ ε * Φ₁ x (zε ε) s + ε ^ 2 * Φ₂ x (zε ε) s)
        (ε * (-V₁ (zε ε) * Real.cos ϕ) +
          ε ^ 2 * (-2 * ω₀ * b₂ * V₂ (zε ε) * Real.cos (2 * ϕ))) t :=
      (h1.const_mul ε).add (h2.const_mul (ε ^ 2))
    rw [hsum.deriv, h1.deriv, h2.deriv]
  have hgrad_all : ∀ ε : ℝ, ∀ l : Fin 2,
      deriv (fun s : ℝ ↦ ε * Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t +
        ε ^ 2 * Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t) 0 =
      ε * deriv (fun s : ℝ ↦ Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t) 0 +
      ε ^ 2 * deriv (fun s : ℝ ↦ Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t) 0 := by
    intro ε l
    have h1 := hΦ1_xl (zε ε) l
    have h2 := hΦ2_xl (zε ε) l
    have hsum : HasDerivAt (fun s : ℝ ↦
        ε * Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t +
        ε ^ 2 * Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t)
        (ε * (if l = 0 then (1 / ω₀) * V₁ (zε ε) * Real.cos ϕ else 0) +
          ε ^ 2 * (if l = 0 then 2 * b₂ * V₂ (zε ε) * Real.cos (2 * ϕ) else 0)) 0 :=
      (h1.const_mul ε).add (h2.const_mul (ε ^ 2))
    rw [hsum.deriv, h1.deriv, h2.deriv]
  have hW_all : ∀ ε : ℝ,
      deriv (fun z ↦ ε * Φ₁ x z t + ε ^ 2 * Φ₂ x z t) (zε ε) =
      ε * deriv (fun w ↦ Φ₁ x w t) (zε ε) + ε ^ 2 * deriv (fun w ↦ Φ₂ x w t) (zε ε) := by
    intro ε
    have h1 := hΦ1_z_all (zε ε)
    have h2 := hΦ2_z_all (zε ε)
    have hsum : HasDerivAt (fun z ↦ ε * Φ₁ x z t + ε ^ 2 * Φ₂ x z t)
        (ε * ((1 / ω₀) * W₁ (zε ε) * Real.sin ϕ) +
          ε ^ 2 * (2 * b₂ * W₂ (zε ε) * Real.sin (2 * ϕ))) (zε ε) :=
      (h1.const_mul ε).add (h2.const_mul (ε ^ 2))
    rw [hsum.deriv, h1.deriv, h2.deriv]
  have hdtΦ_eps : ∀ᶠ ε in nhds (0 : ℝ),
      deriv (fun s ↦ ε * Φ₁ x (zε ε) s + ε ^ 2 * Φ₂ x (zε ε) s) t =
      ε * deriv (fun s ↦ Φ₁ x (zε ε) s) t + ε ^ 2 * deriv (fun s ↦ Φ₂ x (zε ε) s) t :=
    Filter.Eventually.of_forall hdtΦ_all
  have hgradΦ_eps : ∀ᶠ ε in nhds (0 : ℝ), ∀ l : Fin 2,
      deriv (fun s : ℝ ↦ ε * Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t +
        ε ^ 2 * Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t) 0 =
      ε * deriv (fun s : ℝ ↦ Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t) 0 +
      ε ^ 2 * deriv (fun s : ℝ ↦ Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t) 0 :=
    Filter.Eventually.of_forall hgrad_all
  have hW_eps : ∀ᶠ ε in nhds (0 : ℝ),
      deriv (fun z ↦ ε * Φ₁ x z t + ε ^ 2 * Φ₂ x z t) (zε ε) =
      ε * deriv (fun w ↦ Φ₁ x w t) (zε ε) + ε ^ 2 * deriv (fun w ↦ Φ₂ x w t) (zε ε) :=
    Filter.Eventually.of_forall hW_all
  have hω_lin : ω₀ - (1 / ω₀) * T₁ = 0 := by linarith [hinv_T1]
  have hsin2 : Real.sin (2 * ϕ) = 2 * Real.sin ϕ * Real.cos ϕ := Real.sin_two_mul ϕ
  have hcos2 : Real.cos (2 * ϕ) = 2 * Real.cos ϕ ^ 2 - 1 := Real.cos_two_mul ϕ
  have hpyth : Real.sin ϕ ^ 2 + Real.cos ϕ ^ 2 = 1 := Real.sin_sq_add_cos_sq ϕ
  have hkin_c2 : 2 * ω₀ * a₂ * Real.sin (2 * ϕ) - 2 * b₂ * T₂ * Real.sin (2 * ϕ) -
      2 * ((1 / ω₀) * Real.cos ϕ * Real.sin ϕ) = 0 := by
    rw [hsin2, hT2_eq]
    dsimp only [a₂, b₂]
    have hden : 1 + T₁ ^ 2 ≠ 0 := by positivity
    field_simp [hω_ne, hT1_pos.ne', hden]
    rw [hω_sq]
    ring
  have hdyn_c2 : -T₁ * Real.cos ϕ ^ 2 - 2 * ω₀ * b₂ * Real.cos (2 * ϕ) +
      (a₂ * Real.cos (2 * ϕ) + ζ₂₀) +
      (1 / 2 : ℝ) * (((1 / ω₀) * Real.cos ϕ) ^ 2 + ((1 / ω₀) * T₁ * Real.sin ϕ) ^ 2) = 0 := by
    rw [hcos2]
    dsimp only [a₂, ζ₂₀, b₂]
    field_simp [hω_ne, hT1_pos.ne']
    rw [hω_sq, show Real.sin ϕ ^ 2 = 1 - Real.cos ϕ ^ 2 by linarith [hpyth]]
    ring
  have hζ1_xt : ζ₁ x t = Real.cos ϕ := by simp [ζ₁, x, t]
  have hζ2_xt : ζ₂ x t = a₂ * Real.cos (2 * ϕ) + ζ₂₀ := by simp [ζ₂, x, t]
  have hzε_cont : ContinuousAt zε 0 := by
    change ContinuousAt (fun ε : ℝ ↦ ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) 0; fun_prop
  have hV1_cont : ContinuousAt V₁ (zε 0) :=
    ((Real.continuous_cosh.comp (continuous_id.add continuous_const)).div_const _).continuousAt
  have hW1_cont : ContinuousAt W₁ (zε 0) :=
    ((Real.continuous_sinh.comp (continuous_id.add continuous_const)).div_const _).continuousAt
  have hV2_cont : ContinuousAt V₂ (zε 0) :=
    ((Real.continuous_cosh.comp
      (continuous_const.mul (continuous_id.add continuous_const))).div_const _).continuousAt
  have hW2_cont : ContinuousAt W₂ (zε 0) :=
    ((Real.continuous_sinh.comp
      (continuous_const.mul (continuous_id.add continuous_const))).div_const _).continuousAt
  have hV1_zε : ContinuousAt (fun ε ↦ V₁ (zε ε)) 0 := hV1_cont.comp hzε_cont
  have hW1_zε : ContinuousAt (fun ε ↦ W₁ (zε ε)) 0 := hW1_cont.comp hzε_cont
  have hV2_zε : ContinuousAt (fun ε ↦ V₂ (zε ε)) 0 := hV2_cont.comp hzε_cont
  have hW2_zε : ContinuousAt (fun ε ↦ W₂ (zε ε)) 0 := hW2_cont.comp hzε_cont
  let fkin₁ : ℝ → ℝ := fun ε ↦ -((1 / ω₀) * Real.sin ϕ) * (W₁ (zε ε) - T₁ - zε ε * 1)
  let fkin₂ : ℝ → ℝ := fun ε ↦
    (-Real.sin ϕ + ε * (-2 * a₂ * Real.sin (2 * ϕ))) *
        ((1 / ω₀) * (V₁ (zε ε) - 1) * Real.cos ϕ + ε * (2 * b₂ * V₂ (zε ε) * Real.cos (2 * ϕ))) +
      ε * (-2 * a₂ * Real.sin (2 * ϕ)) * ((1 / ω₀) * Real.cos ϕ) -
      ε * ζ₂ x t * ((1 / ω₀) * Real.sin ϕ) -
      2 * b₂ * (W₂ (zε ε) - T₂) * Real.sin (2 * ϕ)
  have hbc_kin :
      Asymptotics.IsLittleO (nhds (0 : ℝ))
        (fun ε : ℝ ↦
          deriv (fun s ↦ ε * ζ₁ x s + ε ^ 2 * ζ₂ x s) t +
            (∑ l : Fin 2,
              deriv (fun s : ℝ ↦ ε * ζ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) t +
                ε ^ 2 * ζ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) t) 0 *
              deriv (fun s : ℝ ↦
                ε * Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t +
                ε ^ 2 * Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t) 0) -
            deriv (fun z ↦ ε * Φ₁ x z t + ε ^ 2 * Φ₂ x z t) (zε ε))
        (fun ε : ℝ ↦ ε ^ 2) := by
    have heq :
        (fun ε : ℝ ↦
          deriv (fun s ↦ ε * ζ₁ x s + ε ^ 2 * ζ₂ x s) t +
            (∑ l : Fin 2,
              deriv (fun s : ℝ ↦ ε * ζ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) t +
                ε ^ 2 * ζ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) t) 0 *
              deriv (fun s : ℝ ↦
                ε * Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t +
                ε ^ 2 * Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t) 0) -
            deriv (fun z ↦ ε * Φ₁ x z t + ε ^ 2 * Φ₂ x z t) (zε ε)) =
        fun ε : ℝ ↦ ε * fkin₁ ε + ε ^ 2 * fkin₂ ε := by
      funext ε
      rw [(hζ_t ε).deriv, Fin.sum_univ_two, (hζ_x ε 0).deriv, (hζ_x ε 1).deriv,
        hgrad_all ε 0, hgrad_all ε 1, (hΦ1_xl_0 (zε ε)).deriv, (hΦ2_xl_0 (zε ε)).deriv,
        (hΦ1_xl_1 (zε ε)).deriv, (hΦ2_xl_1 (zε ε)).deriv, hW_all ε,
        (hΦ1_z_all (zε ε)).deriv, (hΦ2_z_all (zε ε)).deriv]
      dsimp only [dtζ₁, dtζ₂, gζ₁, gζ₂, fkin₁, fkin₂, zε, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [hζ1_xt]
      linear_combination ε * Real.sin ϕ * hω_lin + ε ^ 2 * hkin_c2
    rw [heq]
    have hf1 : Asymptotics.IsLittleO (nhds (0 : ℝ)) fkin₁ (fun ε ↦ ε) := by
      have hW1_0' : HasDerivAt W₁ (1 : ℝ) 0 := by simpa [hV1_0] using hW1_d 0
      have ho := (isLittleO_comp_zε (a := ζ₁ x t) (b := ζ₂ x t) hW1_0').const_mul_left
        (-((1 / ω₀) * Real.sin ϕ))
      simpa only [fkin₁, hW1_0] using ho
    have hf2 : Filter.Tendsto fkin₂ (nhds 0) (nhds 0) := by
      have hid : Filter.Tendsto (fun ε : ℝ ↦ ε) (nhds 0) (nhds 0) := continuousAt_id.tendsto
      have hz0 : zε 0 = 0 := by simp [zε]
      have hV1_lim : Filter.Tendsto (fun ε ↦ V₁ (zε ε)) (nhds 0) (nhds 1) := by
        simpa [hz0, hV1_0] using hV1_zε.tendsto
      have hV2_lim : Filter.Tendsto (fun ε ↦ V₂ (zε ε)) (nhds 0) (nhds 1) := by
        simpa [hz0, hV2_0] using hV2_zε.tendsto
      have hW2_lim : Filter.Tendsto (fun ε ↦ W₂ (zε ε)) (nhds 0) (nhds T₂) := by
        simpa [hz0, hW2_0] using hW2_zε.tendsto
      have ha : Filter.Tendsto (fun ε ↦ -Real.sin ϕ + ε * (-2 * a₂ * Real.sin (2 * ϕ)))
          (nhds 0) (nhds (-Real.sin ϕ)) := by
        simpa only [zero_mul, add_zero] using (tendsto_const_nhds (x := -Real.sin ϕ)).add
          (hid.mul (tendsto_const_nhds (x := -2 * a₂ * Real.sin (2 * ϕ))))
      have hb : Filter.Tendsto (fun ε ↦
          (1 / ω₀) * (V₁ (zε ε) - 1) * Real.cos ϕ +
            ε * (2 * b₂ * V₂ (zε ε) * Real.cos (2 * ϕ)))
          (nhds 0) (nhds 0) := by
        have hb1 : Filter.Tendsto (fun ε ↦ (1 / ω₀) * (V₁ (zε ε) - 1) * Real.cos ϕ)
            (nhds 0) (nhds 0) := by
          simpa only [sub_self, mul_zero, zero_mul] using
            ((tendsto_const_nhds (x := 1 / ω₀)).mul (hV1_lim.sub_const 1)).mul
              (tendsto_const_nhds (x := Real.cos ϕ))
        have hb2 : Filter.Tendsto (fun ε ↦ ε * (2 * b₂ * V₂ (zε ε) * Real.cos (2 * ϕ)))
            (nhds 0) (nhds 0) := by
          simpa only [zero_mul] using hid.mul (((tendsto_const_nhds (x := 2 * b₂)).mul hV2_lim).mul
            (tendsto_const_nhds (x := Real.cos (2 * ϕ))))
        simpa only [add_zero] using hb1.add hb2
      have hc : Filter.Tendsto
          (fun ε ↦ ε * (-2 * a₂ * Real.sin (2 * ϕ)) * ((1 / ω₀) * Real.cos ϕ))
          (nhds 0) (nhds 0) := by
        simpa only [zero_mul] using
          (hid.mul (tendsto_const_nhds (x := -2 * a₂ * Real.sin (2 * ϕ)))).mul
            (tendsto_const_nhds (x := (1 / ω₀) * Real.cos ϕ))
      have hd : Filter.Tendsto (fun ε ↦ ε * ζ₂ x t * ((1 / ω₀) * Real.sin ϕ))
          (nhds 0) (nhds 0) := by
        simpa only [zero_mul] using
          (hid.mul (tendsto_const_nhds (x := ζ₂ x t))).mul
            (tendsto_const_nhds (x := (1 / ω₀) * Real.sin ϕ))
      have he : Filter.Tendsto (fun ε ↦ 2 * b₂ * (W₂ (zε ε) - T₂) * Real.sin (2 * ϕ))
          (nhds 0) (nhds 0) := by
        simpa only [sub_self, mul_zero, zero_mul] using
          ((tendsto_const_nhds (x := 2 * b₂)).mul (hW2_lim.sub_const T₂)).mul
            (tendsto_const_nhds (x := Real.sin (2 * ϕ)))
      simpa only [fkin₂, mul_zero, add_zero, sub_zero] using (((ha.mul hb).add hc).sub hd).sub he
    exact isLittleO_eps_add_eps2 hf1 hf2
  let fdyn₁ : ℝ → ℝ := fun ε ↦ -Real.cos ϕ * (V₁ (zε ε) - 1 - zε ε * T₁)
  let fdyn₂ : ℝ → ℝ := fun ε ↦
    -ε * ζ₂ x t * T₁ * Real.cos ϕ - 2 * ω₀ * b₂ * (V₂ (zε ε) - 1) * Real.cos (2 * ϕ) +
      (1 / 2 : ℝ) * (((1 / ω₀) * V₁ (zε ε) * Real.cos ϕ +
        ε * (2 * b₂ * V₂ (zε ε) * Real.cos (2 * ϕ))) ^ 2 - ((1 / ω₀) * Real.cos ϕ) ^ 2) +
      (1 / 2 : ℝ) * (((1 / ω₀) * W₁ (zε ε) * Real.sin ϕ +
        ε * (2 * b₂ * W₂ (zε ε) * Real.sin (2 * ϕ))) ^ 2 - ((1 / ω₀) * T₁ * Real.sin ϕ) ^ 2)
  have hbc_dyn :
      Asymptotics.IsLittleO (nhds (0 : ℝ))
        (fun ε : ℝ ↦
          deriv (fun s ↦ ε * Φ₁ x (zε ε) s + ε ^ 2 * Φ₂ x (zε ε) s) t + g * zε ε +
            (1 / 2 : ℝ) *
              ((∑ l : Fin 2,
                deriv (fun s : ℝ ↦
                  ε * Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t +
                  ε ^ 2 * Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t) 0 ^ 2) +
               deriv (fun z ↦ ε * Φ₁ x z t + ε ^ 2 * Φ₂ x z t) (zε ε) ^ 2))
        (fun ε : ℝ ↦ ε ^ 2) := by
    have heq :
        (fun ε : ℝ ↦
          deriv (fun s ↦ ε * Φ₁ x (zε ε) s + ε ^ 2 * Φ₂ x (zε ε) s) t + g * zε ε +
            (1 / 2 : ℝ) *
              ((∑ l : Fin 2,
                deriv (fun s : ℝ ↦
                  ε * Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t +
                  ε ^ 2 * Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t) 0 ^ 2) +
               deriv (fun z ↦ ε * Φ₁ x z t + ε ^ 2 * Φ₂ x z t) (zε ε) ^ 2)) =
        fun ε : ℝ ↦ ε * fdyn₁ ε + ε ^ 2 * fdyn₂ ε := by
      funext ε
      rw [hdtΦ_all ε, (hΦ1_s_all (zε ε)).deriv, (hΦ2_s_all (zε ε)).deriv, Fin.sum_univ_two,
        hgrad_all ε 0, hgrad_all ε 1, (hΦ1_xl_0 (zε ε)).deriv, (hΦ2_xl_0 (zε ε)).deriv,
        (hΦ1_xl_1 (zε ε)).deriv, (hΦ2_xl_1 (zε ε)).deriv, hW_all ε,
        (hΦ1_z_all (zε ε)).deriv, (hΦ2_z_all (zε ε)).deriv]
      dsimp only [g, fdyn₁, fdyn₂, zε]
      rw [hζ1_xt, hζ2_xt]
      linear_combination ε ^ 2 * hdyn_c2
    rw [heq]
    have hf1 : Asymptotics.IsLittleO (nhds (0 : ℝ)) fdyn₁ (fun ε ↦ ε) := by
      have hV1_0' : HasDerivAt V₁ T₁ 0 := by simpa [hW1_0] using hV1_d 0
      have ho := (isLittleO_comp_zε (a := ζ₁ x t) (b := ζ₂ x t) hV1_0').const_mul_left
        (-Real.cos ϕ)
      simpa only [fdyn₁, hV1_0] using ho
    have hf2 : Filter.Tendsto fdyn₂ (nhds 0) (nhds 0) := by
      have hid : Filter.Tendsto (fun ε : ℝ ↦ ε) (nhds 0) (nhds 0) := continuousAt_id.tendsto
      have hz0 : zε 0 = 0 := by simp [zε]
      have hV1_lim : Filter.Tendsto (fun ε ↦ V₁ (zε ε)) (nhds 0) (nhds 1) := by
        simpa [hz0, hV1_0] using hV1_zε.tendsto
      have hW1_lim : Filter.Tendsto (fun ε ↦ W₁ (zε ε)) (nhds 0) (nhds T₁) := by
        simpa [hz0, hW1_0] using hW1_zε.tendsto
      have hV2_lim : Filter.Tendsto (fun ε ↦ V₂ (zε ε)) (nhds 0) (nhds 1) := by
        simpa [hz0, hV2_0] using hV2_zε.tendsto
      have hW2_lim : Filter.Tendsto (fun ε ↦ W₂ (zε ε)) (nhds 0) (nhds T₂) := by
        simpa [hz0, hW2_0] using hW2_zε.tendsto
      have ha : Filter.Tendsto (fun ε ↦ -ε * ζ₂ x t * T₁ * Real.cos ϕ) (nhds 0) (nhds 0) := by
        simpa only [neg_zero, zero_mul] using
          ((hid.neg.mul (tendsto_const_nhds (x := ζ₂ x t))).mul
            (tendsto_const_nhds (x := T₁))).mul (tendsto_const_nhds (x := Real.cos ϕ))
      have hb : Filter.Tendsto (fun ε ↦ 2 * ω₀ * b₂ * (V₂ (zε ε) - 1) * Real.cos (2 * ϕ))
          (nhds 0) (nhds 0) := by
        simpa only [sub_self, mul_zero, zero_mul] using
          ((tendsto_const_nhds (x := 2 * ω₀ * b₂)).mul (hV2_lim.sub_const 1)).mul
            (tendsto_const_nhds (x := Real.cos (2 * ϕ)))
      have hc1 : Filter.Tendsto (fun ε ↦
          ((1 / ω₀) * V₁ (zε ε) * Real.cos ϕ +
              ε * (2 * b₂ * V₂ (zε ε) * Real.cos (2 * ϕ))) ^ 2 -
            ((1 / ω₀) * Real.cos ϕ) ^ 2) (nhds 0) (nhds 0) := by
        have hsq : Filter.Tendsto (fun ε ↦
            ((1 / ω₀) * V₁ (zε ε) * Real.cos ϕ +
              ε * (2 * b₂ * V₂ (zε ε) * Real.cos (2 * ϕ))) ^ 2)
            (nhds 0) (nhds (((1 / ω₀) * Real.cos ϕ) ^ 2)) := by
          have hs : Filter.Tendsto (fun ε ↦
              (1 / ω₀) * V₁ (zε ε) * Real.cos ϕ +
                ε * (2 * b₂ * V₂ (zε ε) * Real.cos (2 * ϕ)))
              (nhds 0) (nhds ((1 / ω₀) * Real.cos ϕ)) := by
            simpa only [mul_one, zero_mul, add_zero] using
              (((tendsto_const_nhds (x := 1 / ω₀)).mul hV1_lim).mul
                (tendsto_const_nhds (x := Real.cos ϕ))).add
                (hid.mul (((tendsto_const_nhds (x := 2 * b₂)).mul hV2_lim).mul
                  (tendsto_const_nhds (x := Real.cos (2 * ϕ)))))
          exact hs.pow 2
        have hsub := hsq.sub_const (((1 / ω₀) * Real.cos ϕ) ^ 2)
        rwa [sub_self] at hsub
      have hc2 : Filter.Tendsto (fun ε ↦
          ((1 / ω₀) * W₁ (zε ε) * Real.sin ϕ +
              ε * (2 * b₂ * W₂ (zε ε) * Real.sin (2 * ϕ))) ^ 2 -
            ((1 / ω₀) * T₁ * Real.sin ϕ) ^ 2) (nhds 0) (nhds 0) := by
        have hsq : Filter.Tendsto (fun ε ↦
            ((1 / ω₀) * W₁ (zε ε) * Real.sin ϕ +
              ε * (2 * b₂ * W₂ (zε ε) * Real.sin (2 * ϕ))) ^ 2)
            (nhds 0) (nhds (((1 / ω₀) * T₁ * Real.sin ϕ) ^ 2)) := by
          have hs : Filter.Tendsto (fun ε ↦
              (1 / ω₀) * W₁ (zε ε) * Real.sin ϕ +
                ε * (2 * b₂ * W₂ (zε ε) * Real.sin (2 * ϕ)))
              (nhds 0) (nhds ((1 / ω₀) * T₁ * Real.sin ϕ)) := by
            simpa only [zero_mul, add_zero] using
              (((tendsto_const_nhds (x := 1 / ω₀)).mul hW1_lim).mul
                (tendsto_const_nhds (x := Real.sin ϕ))).add
                (hid.mul (((tendsto_const_nhds (x := 2 * b₂)).mul hW2_lim).mul
                  (tendsto_const_nhds (x := Real.sin (2 * ϕ)))))
          exact hs.pow 2
        have hsub := hsq.sub_const (((1 / ω₀) * T₁ * Real.sin ϕ) ^ 2)
        rwa [sub_self] at hsub
      simpa only [fdyn₂, sub_zero, mul_zero, add_zero] using
        ((ha.sub hb).add ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hc1)).add
          ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hc2)
    exact isLittleO_eps_add_eps2 hf1 hf2
  have hkin_conc := trad_taylor_kin_second_order hζ_t hζ_x hΦ₁_z0 hΦ₁_zz0 hΦ₂_z0 hΦ₂_z0_val
    hΦ₁_x hΦ₁_x0 hΦ₂_x hbc_kin hgradΦ_eps hW_eps
  have hdyn_conc := trad_taylor_dyn_second_order hΦ₁_tz0 hΦ₁_tz0_val hΦ₂_t0 hΦ₂_t0_val
    hΦ₁_zz0 hΦ₁_z0_val hΦ₂_z0 hΦ₁_x hΦ₁_x0 hΦ₂_x hbc_dyn hdtΦ_eps hgradΦ_eps hW_eps
  exact ⟨zero_lt_one, zero_lt_one, zero_lt_one, hω_pos, hdisp, hT2_eq,
    hζ1_ne, hΦ1_ne, hζ2_ne, hΦ2_ne, hlap1, hlap2, hsea1, hsea2,
    hζ_t, hζ_x, hΦ₁_z0, hΦ₁_zz0, hΦ₁_z0_val, hΦ₂_z0, hΦ₂_z0_val,
    hΦ₁_x, hΦ₁_x0, hΦ₂_x, hΦ₁_tz0, hΦ₁_tz0_val, hΦ₂_t0, hΦ₂_t0_val,
    hbc_kin, hbc_dyn, hdtΦ_eps, hgradΦ_eps, hW_eps, hkin_conc, hdyn_conc⟩

end

end Papers.arxiv_2303_09276
