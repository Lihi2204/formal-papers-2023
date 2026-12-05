module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Natali, Gabriel E. Bittencourt
   Moraes, "Transverse instability of periodic standing waves for the generalized nonlinear
   Schrodinger equation", arXiv:2310.03467, https://arxiv.org/abs/2310.03467. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03467.Defs
public import Papers.arxiv_2310_03467.Existence
public import Papers.arxiv_2310_03467.Regularity
public import Papers.arxiv_2310_03467.SobolevEmbedding
public import Papers.arxiv_2310_03467.WaveEvenSign
public import Papers.arxiv_2310_03467.WaveODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Odd Minimizer Sign Structure and Normalized Real Wave Extraction (arXiv:2310.03467)

This module proves:
1. Strict constant sign on $(0, L/2)$ for every real odd minimizer on `oddConstraintSet L α υ`
   (`real_odd_minimizer_sign_on_half`).
2. Extraction of normalized real even (`exists_real_even_minimizer_normalized`) and real odd
   (`exists_real_odd_minimizer_normalized`) standing-wave minimizers solving
   $-\varphi'' + \omega \varphi - |\varphi|^\alpha \varphi = 0$ via phase-rotation symmetry.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_03467

/-! ### 1. Sign Structure of Real Odd Minimizers on $(0, L/2)$ -/

private theorem odd_periodic_zero_of_sin_eq_zero {L : ℝ} (hL : 0 < L) {ψ : ℝ → ℝ}
    (hψ_per : Function.Periodic ψ L) (hψ_odd : ∀ x, ψ (-x) = -ψ x) {x : ℝ}
    (hsin : Real.sin (2 * Real.pi * x / L) = 0) : ψ x = 0 := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hsin
  have hx : x = (k : ℝ) * (L / 2) := by
    have h1 : 2 * Real.pi * x = (k : ℝ) * Real.pi * L := by
      have := congrArg (· * L) hk.symm
      rwa [div_mul_cancel₀ _ hL.ne'] at this
    have h2 : 2 * x = (k : ℝ) * L := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    linarith
  have hψ0 : ψ 0 = 0 := by have h := hψ_odd 0; rw [neg_zero] at h; linarith
  have hψhalf : ψ (L / 2) = 0 := by
    have h1 := hψ_per (-L / 2); have h2 := hψ_odd (L / 2)
    rw [show -L / 2 + L = L / 2 by ring] at h1
    linarith [show ψ (-L / 2) = ψ (-(L / 2)) by congr 1; ring]
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [hx]; push_cast
    rw [show ((m : ℝ) + (m : ℝ)) * (L / 2) = 0 + (m : ℝ) * L by ring,
      hψ_per.int_mul m 0, hψ0]
  · rw [hx]; push_cast
    rw [show (2 * (m : ℝ) + 1) * (L / 2) = L / 2 + (m : ℝ) * L by ring,
      hψ_per.int_mul m (L / 2), hψhalf]

private theorem signedSmoothAbs_props {L : ℝ} (hL : 0 < L) {ψ : ℝ → ℝ}
    (hψ_c1 : ContDiff ℝ 1 ψ) (hψ_per : Function.Periodic ψ L)
    (hψ_odd : ∀ x, ψ (-x) = -ψ x) {ε : ℝ} (hε : 0 < ε) :
    let σ : ℝ → ℝ := fun x ↦ if 0 ≤ Real.sin (2 * Real.pi * x / L) then 1 else -1
    let g : ℝ → ℝ := fun x ↦ σ x * (Real.sqrt (ψ x ^ 2 + ε ^ 2) - ε)
    ContDiff ℝ 1 g ∧ Function.Periodic g L ∧ (∀ x, g (-x) = -g x) ∧
    (∀ x, |g x| ≤ |ψ x|) ∧ (∀ x, |deriv g x| ≤ |deriv ψ x|) ∧
    ∀ x, |g x - σ x * (|ψ x|)| ≤ ε := by
  intro σ g
  let h : ℝ → ℝ := fun x ↦ Real.sqrt (ψ x ^ 2 + ε ^ 2) - ε
  obtain ⟨hh_c1, hh_d, hh_bd, hh_dle⟩ := smoothAbs_props hψ_c1 hε
  let d : ℝ → ℝ := fun x ↦ σ x * (ψ x * deriv ψ x / Real.sqrt (ψ x ^ 2 + ε ^ 2))
  have hσ_abs (x : ℝ) : |σ x| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hsin_cont : Continuous fun x : ℝ ↦ Real.sin (2 * Real.pi * x / L) :=
    Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const L)
  have hg_d (x : ℝ) : HasDerivAt g (d x) x := by
    rcases lt_trichotomy (Real.sin (2 * Real.pi * x / L)) 0 with hs | hs | hs
    · have hEq : g =ᶠ[𝓝 x] fun y ↦ -h y := by
        filter_upwards [hsin_cont.continuousAt.eventually (Iio_mem_nhds hs)] with y hy
        have hnot : ¬ (0 ≤ Real.sin (2 * Real.pi * y / L)) := not_le.2 hy
        simp [g, σ, h, hnot]
      have hdx : d x = -(ψ x * deriv ψ x / Real.sqrt (ψ x ^ 2 + ε ^ 2)) := by
        have hnot : ¬ (0 ≤ Real.sin (2 * Real.pi * x / L)) := not_le.2 hs
        simp [d, σ, hnot]
      rw [hdx]; exact (hh_d x).neg.congr_of_eventuallyEq hEq
    · have hψx : ψ x = 0 := odd_periodic_zero_of_sin_eq_zero hL hψ_per hψ_odd hs
      have hdx : d x = 0 := by simp [d, hψx]
      have hgx : g x = 0 := by simp [g, hψx, Real.sqrt_sq hε.le]
      rw [hdx, hasDerivAt_iff_tendsto_slope_zero]
      have hslope_ψ : Tendsto (fun t : ℝ ↦ |t⁻¹ * (ψ (x + t) - ψ x)|)
          (𝓝[≠] (0 : ℝ)) (𝓝 |deriv ψ x|) := by
        have h1 := (hasDerivAt_iff_tendsto_slope_zero.1
          ((hψ_c1.differentiable one_ne_zero x).hasDerivAt)).abs
        simpa [smul_eq_mul] using h1
      have hψ_tend : Tendsto (fun t : ℝ ↦ |ψ (x + t)| / ε) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have hcont : Continuous (fun t : ℝ ↦ |ψ (x + t)| / ε) :=
          (hψ_c1.continuous.comp (continuous_const.add continuous_id)).abs.div_const ε
        have h1 := hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
        rw [add_zero, hψx, abs_zero, zero_div] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have hprod : Tendsto (fun t : ℝ ↦ |t⁻¹ * (ψ (x + t) - ψ x)| * (|ψ (x + t)| / ε))
          (𝓝[≠] (0 : ℝ)) (𝓝 0) := by simpa using hslope_ψ.mul hψ_tend
      refine squeeze_zero_norm' ?_ hprod
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hgx, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      have hgt : |g (x + t)| ≤ ψ (x + t) ^ 2 / ε := by
        dsimp [g]; rw [abs_mul, hσ_abs, one_mul, abs_of_nonneg (hh_bd (x + t)).1]
        have hden : 0 < Real.sqrt (ψ (x + t) ^ 2 + ε ^ 2) + ε := by positivity
        have hrat : Real.sqrt (ψ (x + t) ^ 2 + ε ^ 2) - ε =
            ψ (x + t) ^ 2 / (Real.sqrt (ψ (x + t) ^ 2 + ε ^ 2) + ε) := by
          rw [eq_div_iff hden.ne']
          nlinarith [Real.sq_sqrt (by positivity : 0 ≤ ψ (x + t) ^ 2 + ε ^ 2)]
        dsimp only; rw [hrat]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hε
          (by linarith [Real.sqrt_nonneg (ψ (x + t) ^ 2 + ε ^ 2)])
      calc |t|⁻¹ * |g (x + t)|
          ≤ |t|⁻¹ * (ψ (x + t) ^ 2 / ε) := mul_le_mul_of_nonneg_left hgt (by positivity)
        _ = |t⁻¹ * (ψ (x + t) - ψ x)| * (|ψ (x + t)| / ε) := by
            rw [hψx, sub_zero, abs_mul, abs_inv, ← sq_abs (ψ (x + t))]; ring
    · have hEq : g =ᶠ[𝓝 x] h := by
        filter_upwards [hsin_cont.continuousAt.eventually (Ioi_mem_nhds hs)] with y hy
        simp [g, σ, h, hy.le]
      have hdx : d x = ψ x * deriv ψ x / Real.sqrt (ψ x ^ 2 + ε ^ 2) := by
        simp [d, σ, hs.le]
      rw [hdx]; exact (hh_d x).congr_of_eventuallyEq hEq
  have hd_eq : deriv g = d := funext fun x ↦ (hg_d x).deriv
  have hd_cont : Continuous d := continuous_iff_continuousAt.2 fun x ↦ by
    have hbase : Continuous fun y ↦ ψ y * deriv ψ y / Real.sqrt (ψ y ^ 2 + ε ^ 2) :=
      (hψ_c1.continuous.mul (hψ_c1.continuous_deriv le_rfl)).div
        (((hψ_c1.continuous.pow 2).add continuous_const).sqrt)
        fun y ↦ (Real.sqrt_pos.2 (by positivity)).ne'
    rcases lt_trichotomy (Real.sin (2 * Real.pi * x / L)) 0 with hs | hs | hs
    · have hEq : d =ᶠ[𝓝 x] fun y ↦ -(ψ y * deriv ψ y / Real.sqrt (ψ y ^ 2 + ε ^ 2)) := by
        filter_upwards [hsin_cont.continuousAt.eventually (Iio_mem_nhds hs)] with y hy
        have hnot : ¬ (0 ≤ Real.sin (2 * Real.pi * y / L)) := not_le.2 hy
        simp [d, σ, hnot]
      exact hbase.neg.continuousAt.congr hEq.symm
    · have hψx : ψ x = 0 := odd_periodic_zero_of_sin_eq_zero hL hψ_per hψ_odd hs
      have hdx : d x = 0 := by simp [d, hψx]
      rw [ContinuousAt, hdx]
      have hdom : Tendsto (fun y ↦ |ψ y| * |deriv ψ y| / ε) (𝓝 x) (𝓝 0) := by
        have h1 := ((hψ_c1.continuous.abs.mul
          (hψ_c1.continuous_deriv le_rfl).abs).div_const ε |>.continuousAt (x := x) |>.tendsto)
        simpa [hψx] using h1
      refine squeeze_zero_norm (fun y ↦ ?_) hdom
      rw [Real.norm_eq_abs]; dsimp [d]
      rw [abs_mul, hσ_abs, one_mul, abs_div, abs_mul,
        abs_of_pos (Real.sqrt_pos.2 (by positivity : 0 < ψ y ^ 2 + ε ^ 2))]
      have hsq_ge : ε ≤ Real.sqrt (ψ y ^ 2 + ε ^ 2) :=
        calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
          _ ≤ Real.sqrt (ψ y ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ψ y)])
      exact div_le_div_of_nonneg_left (by positivity) hε hsq_ge
    · have hEq : d =ᶠ[𝓝 x] fun y ↦ ψ y * deriv ψ y / Real.sqrt (ψ y ^ 2 + ε ^ 2) := by
        filter_upwards [hsin_cont.continuousAt.eventually (Ioi_mem_nhds hs)] with y hy
        simp [d, σ, hy.le]
      exact hbase.continuousAt.congr hEq.symm
  have hg_c1 : ContDiff ℝ 1 g :=
    contDiff_one_iff_deriv.2 ⟨fun x ↦ (hg_d x).differentiableAt, hd_eq ▸ hd_cont⟩
  have hg_per : Function.Periodic g L := fun x ↦ by
    dsimp [g, σ]
    rw [show 2 * Real.pi * (x + L) / L = 2 * Real.pi * x / L + 2 * Real.pi by
        field_simp [hL.ne'], Real.sin_add_two_pi, hψ_per x]
  have hg_odd : ∀ x, g (-x) = -g x := fun x ↦ by
    rcases lt_trichotomy (Real.sin (2 * Real.pi * x / L)) 0 with hs | hs | hs
    · have hneg : 2 * Real.pi * (-x) / L = -(2 * Real.pi * x / L) := by ring
      have h1 : ¬ (0 ≤ Real.sin (2 * Real.pi * x / L)) := not_le.2 hs
      have h2 : 0 ≤ Real.sin (2 * Real.pi * (-x) / L) := by
        rw [hneg, Real.sin_neg]; linarith
      dsimp only [g, σ]; rw [ite_eq_left h2, ite_eq_right h1, hψ_odd x, neg_sq]; ring
    · have hψx : ψ x = 0 := odd_periodic_zero_of_sin_eq_zero hL hψ_per hψ_odd hs
      have hψnx : ψ (-x) = 0 := by rw [hψ_odd x, hψx, neg_zero]
      simp [g, hψx, hψnx, Real.sqrt_sq hε.le]
    · have hneg : 2 * Real.pi * (-x) / L = -(2 * Real.pi * x / L) := by ring
      have h1 : 0 ≤ Real.sin (2 * Real.pi * x / L) := hs.le
      have h2 : ¬ (0 ≤ Real.sin (2 * Real.pi * (-x) / L)) := by
        rw [hneg, Real.sin_neg]; linarith
      dsimp only [g, σ]; rw [ite_eq_right h2, ite_eq_left h1, hψ_odd x, neg_sq]; ring
  refine ⟨hg_c1, hg_per, hg_odd, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp [g]; rw [abs_mul, hσ_abs, one_mul, abs_of_nonneg (hh_bd x).1]; exact (hh_bd x).2.1
  · rw [hd_eq]; dsimp [d]; rw [abs_mul, hσ_abs, one_mul]
    simpa [(hh_d x).deriv] using hh_dle x
  · dsimp [g]; rw [← mul_sub, abs_mul, hσ_abs, one_mul]; exact (hh_bd x).2.2

/-- Every real odd minimizer on `oddConstraintSet L α υ` is strictly positive on $(0, L/2)$ or
strictly negative on $(0, L/2)$. -/
theorem real_odd_minimizer_sign_on_half {L α ω υ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hυ : 0 < υ) {u : H1Per L}
    (hmem : WithLp.toLp 2 (u, (0 : H1Per L)) ∈ oddConstraintSet L α υ)
    (hmin : energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) = infOddEnergy L α ω υ) :
    (∀ x ∈ Set.Ioo 0 (L / 2), 0 < eval1D u x) ∨
      (∀ x ∈ Set.Ioo 0 (L / 2), eval1D u x < 0) := by
  have hm := (mem_oddConstraintSet_iff L α υ _).1 hmem
  have hEL := odd_minimizer_euler_lagrange hα hω hυ hmem hmin
  obtain ⟨hψ_c2, hψ_per, _⟩ := real_wave_ode_of_complex_real hEL.2.2
  have hψ_c1 : ContDiff ℝ 1 (eval1D u) := hψ_c2.of_le (by norm_num)
  have hψ_odd : ∀ x, eval1D u (-x) = -eval1D u x := eval1D_odd_of_isOddL2 hm.1
  let σ : ℝ → ℝ := fun x ↦ if 0 ≤ Real.sin (2 * Real.pi * x / L) then 1 else -1
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by positivity
  let f : ℕ → ℝ → ℝ := fun n x ↦ σ x * (Real.sqrt (eval1D u x ^ 2 + ε n ^ 2) - ε n)
  have hprops (n : ℕ) := signedSmoothAbs_props hL.out hψ_c1 hψ_per hψ_odd (hε_pos n)
  have hf_c1 (n : ℕ) : ContDiff ℝ 1 (f n) := (hprops n).1
  have hf_per (n : ℕ) : Function.Periodic (f n) L := (hprops n).2.1
  have hf_odd (n : ℕ) (x : ℝ) : f n (-x) = -f n x := (hprops n).2.2.1 x
  have hu_min : ∀ v : ProdH1Per L, v.ofLp.1.val ∈ oddL2Submodule L →
      v.ofLp.2.val ∈ oddL2Submodule L → lpPowerIntegral L α v = υ →
      energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) ≤ energyB L ω v := fun v hv1 hv2 hvt ↦ by
    rw [hmin, infOddEnergy_def]
    exact csInf_le ⟨0, fun _ ⟨w, _, hw⟩ ↦ hw ▸ energyB_nonneg hω.le w⟩
      ⟨v, (mem_oddConstraintSet_iff L α υ v).2
        ⟨(mem_oddL2Submodule_iff _).1 hv1, (mem_oddL2Submodule_iff _).1 hv2, hvt⟩, rfl⟩
  obtain ⟨w, hw_S, hw_tau, hw_E, hw_eval⟩ := exists_real_minimizer_of_approx hα hω hυ
    (oddL2Submodule L) (isClosed_oddL2Submodule L) hψ_c1 hm.2.2 hu_min f
    (fun x ↦ σ x * |eval1D u x|) hf_c1 hf_per
    (fun n ↦ (mem_oddL2Submodule_iff _).2 (isOddL2_of_odd_contDiff (hf_c1 n)
      (hf_per n) (hf_odd n)))
    (fun n x ↦ (hprops n).2.2.2.1 x) (fun n x ↦ (hprops n).2.2.2.2.1 x)
    (fun n x ↦ (hprops n).2.2.2.2.2 x)
    (fun x ↦ by
      rw [abs_mul, abs_abs]
      have hσ_abs : |σ x| = 1 := by dsimp [σ]; split_ifs <;> norm_num
      rw [hσ_abs, one_mul])
  have hw_mem : WithLp.toLp 2 (w, (0 : H1Per L)) ∈ oddConstraintSet L α υ :=
    (mem_oddConstraintSet_iff L α υ _).2
      ⟨(mem_oddL2Submodule_iff _).1 hw_S,
       (mem_oddL2Submodule_iff _).1 (oddL2Submodule L).zero_mem, hw_tau⟩
  have hw_EL := odd_minimizer_euler_lagrange hα hω hυ hw_mem (hw_E.trans hmin)
  obtain ⟨hw_c2, hw_per, hw_ode⟩ := real_wave_ode_of_complex_real hw_EL.2.2
  have hσ_pos_Ioo : ∀ x ∈ Set.Ioo 0 (L / 2), σ x = 1 := fun x hx ↦ by
    have hpos_arg : 0 < 2 * Real.pi * x / L :=
      div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hx.1) hL.out
    have hlt_pi : 2 * Real.pi * x / L < Real.pi := by
      rw [div_lt_iff₀ hL.out]; nlinarith [hx.2, Real.pi_pos]
    simp [σ, (Real.sin_pos_of_pos_of_lt_pi hpos_arg hlt_pi).le]
  have hne : ∀ x ∈ Set.Ioo 0 (L / 2), eval1D u x ≠ 0 := fun x₀ hx₀ hzero₀ ↦ by
    have hw0 : eval1D w x₀ = 0 := by rw [hw_eval x₀, hzero₀, abs_zero, mul_zero]
    have hmin_loc : IsLocalMin (eval1D w) x₀ := by
      filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with x hx
      rw [hw0, hw_eval x, hσ_pos_Ioo x hx, one_mul]; exact abs_nonneg _
    have hzero : ∀ x, eval1D w x = 0 :=
      wave_ode_eq_zero_of_zero_init hL.out hα hw_c2 hw_per hw_ode hw0 hmin_loc.deriv_eq_zero
    have htau0 : lpPowerIntegral L α (WithLp.toLp 2 (w, (0 : H1Per L))) = 0 := by
      rw [lpPowerIntegral_real_eq_integral]
      simp [hzero, Real.zero_rpow (by linarith : α + 2 ≠ 0)]
    linarith [hw_tau, htau0]
  exact sign_of_nonzero_on_Ioo (c₀ := L / 4)
    ⟨by linarith [hL.out], by linarith [hL.out]⟩ hψ_c2.continuous hne

/-! ### 2. Normalized Real Even and Odd Minimizer Extraction -/

private theorem phase_rotate_to_real {L : ℝ} [hL : Fact (0 < L)]
    {Φ : ProdH1Per L} {θ₀ : ℝ} {φ : ℝ → ℝ}
    (hrepr : ∀ x, (eval1D Φ.ofLp.1 x : ℂ) + Complex.I * (eval1D Φ.ofLp.2 x : ℂ) =
      Complex.exp (Complex.I * (θ₀ : ℂ)) * (φ x : ℂ)) :
    let Ψ := phaseRotate L (-θ₀) Φ
    Ψ = WithLp.toLp 2 (Ψ.ofLp.1, (0 : H1Per L)) := by
  intro Ψ
  have hΨ_snd : Ψ.ofLp.2 = 0 := h1_eq_zero_of_eval1D_eq_zero fun x ↦ by
    have h1 := evalC_phaseRotate (-θ₀) Φ x
    have h2 : evalC Φ x = Complex.exp (Complex.I * (θ₀ : ℂ)) * (φ x : ℂ) := by
      rw [evalC_def]; exact hrepr x
    rw [h2, ← mul_assoc, ← Complex.exp_add] at h1
    have hcancel : Complex.I * ((-θ₀ : ℝ) : ℂ) + Complex.I * (θ₀ : ℂ) = 0 := by
      push_cast; ring
    rw [hcancel, Complex.exp_zero, one_mul, evalC_def] at h1
    simpa using congrArg Complex.im h1
  exact WithLp.ofLp_injective 2 (Prod.ext rfl hΨ_snd)

private theorem phaseRotate_pi_eq_neg {L : ℝ} [Fact (0 < L)] (u : H1Per L) :
    phaseRotate L Real.pi (WithLp.toLp 2 (u, (0 : H1Per L))) =
      WithLp.toLp 2 (-u, (0 : H1Per L)) := by
  rw [phaseRotate_def]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [Real.cos_pi, Real.sin_pi]

/-- Existence of a strictly positive normalized real even periodic standing-wave minimizer solving
$-\varphi'' + \omega \varphi - |\varphi|^\alpha \varphi = 0$. -/
theorem exists_real_even_minimizer_normalized {L α ω : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) :
    let τs := (2 * infEvenEnergy L α ω 1) ^ ((α + 2) / α)
    ∃ u : H1Per L,
      u ∈ evenSubmodule L 1 ∧
      WithLp.toLp 2 (u, (0 : H1Per L)) ∈ evenConstraintSet L α τs ∧
      energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) = infEvenEnergy L α ω τs ∧
      (∃ u₂ : H2Per L, u₂ ∈ evenSubmodule L 2 ∧ PeriodicSobolev.toLower (by omega) u₂ = u) ∧
      IsPeriodicWaveSol L α ω (eval1D u) ∧
      (∀ x, eval1D u (-x) = eval1D u x) ∧
      (∀ x, 0 < eval1D u x) := by
  intro τs
  obtain ⟨hτs_pos, h2_eq, ⟨Φ, hΦ_mem, hΦ_min, hΦ_sol⟩, -, -⟩ :=
    exists_even_minimizer_normalized (L := L) hα hω
  have hΦm := (mem_evenConstraintSet_iff L α τs Φ).1 hΦ_mem
  have hΦ_sol' : IsComplexWaveSolWithMult L α ω 1
      (fun x ↦ (eval1D Φ.ofLp.1 x : ℂ) + Complex.I * (eval1D Φ.ofLp.2 x : ℂ)) := by
    rw [show (fun x ↦ (eval1D Φ.ofLp.1 x : ℂ) + Complex.I * (eval1D Φ.ofLp.2 x : ℂ)) = evalC Φ
      from (funext (evalC_def Φ)).symm]
    exact (isComplexWaveSol_iff L α ω _).1 hΦ_sol
  obtain ⟨θ₀, φ, -, -, -, -, hrepr⟩ := even_complex_wave_phase_reduction hL.out hα
    (eval1D_even_of_isEvenL2 hΦm.1) (eval1D_even_of_isEvenL2 hΦm.2.1) hΦ_sol'
  let Ψ := phaseRotate L (-θ₀) Φ
  have hΨ_eq := phase_rotate_to_real hrepr
  have hmem0 : WithLp.toLp 2 (Ψ.ofLp.1, (0 : H1Per L)) ∈ evenConstraintSet L α τs :=
    hΨ_eq ▸ phaseRotate_mem_evenConstraintSet (-θ₀) hΦ_mem
  have hmin0 : energyB L ω (WithLp.toLp 2 (Ψ.ofLp.1, (0 : H1Per L))) =
      infEvenEnergy L α ω τs := by
    rw [← hΨ_eq, energyB_phaseRotate]; exact hΦ_min
  have hchoose : ∃ u : H1Per L,
      WithLp.toLp 2 (u, (0 : H1Per L)) ∈ evenConstraintSet L α τs ∧
      energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) = infEvenEnergy L α ω τs ∧
      ∀ x, 0 < eval1D u x := by
    rcases real_even_minimizer_pos_or_neg hα hω hτs_pos hmem0 hmin0 with hpos | hneg
    · exact ⟨Ψ.ofLp.1, hmem0, hmin0, hpos⟩
    · refine ⟨-Ψ.ofLp.1,
        phaseRotate_pi_eq_neg Ψ.ofLp.1 ▸ phaseRotate_mem_evenConstraintSet Real.pi hmem0,
        by rw [← phaseRotate_pi_eq_neg, energyB_phaseRotate]; exact hmin0,
        fun x ↦ by rw [eval1D_neg]; linarith [hneg x]⟩
  obtain ⟨u, hu_mem, hu_min, hu_pos⟩ := hchoose
  have hum := (mem_evenConstraintSet_iff L α τs _).1 hu_mem
  have hEL := even_minimizer_euler_lagrange hα hω hτs_pos hu_mem hu_min
  obtain ⟨u₁, _, hu1_even, -, hlo1, -⟩ := hEL.2.1
  obtain ⟨hc2, hper, hode⟩ := real_wave_ode_of_complex_real hEL.2.2
  have hc2_one : 2 * infEvenEnergy L α ω τs / τs = 1 := by rw [h2_eq, div_self hτs_pos.ne']
  refine ⟨u, (mem_evenSubmodule_iff u).2 hum.1, hu_mem, hu_min,
    ⟨u₁, hu1_even, hlo1⟩, ?_, eval1D_even_of_isEvenL2 hum.1, hu_pos⟩
  rw [isPeriodicWaveSol_iff]
  refine ⟨hc2, hper, fun x ↦ ?_⟩
  have hx := hode x; rw [hc2_one, one_mul] at hx; linarith

/-- Existence of a normalized real odd periodic standing-wave minimizer solving
$-\varphi'' + \omega \varphi - |\varphi|^\alpha \varphi = 0$, strictly positive on $(0, L/2)$,
symmetric about $L/4$, and having minimal period $L$. -/
theorem exists_real_odd_minimizer_normalized {L α ω : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) :
    let υs := (2 * infOddEnergy L α ω 1) ^ ((α + 2) / α)
    ∃ u : H1Per L,
      u ∈ oddSubmodule L 1 ∧
      WithLp.toLp 2 (u, (0 : H1Per L)) ∈ oddConstraintSet L α υs ∧
      energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) = infOddEnergy L α ω υs ∧
      (∃ u₂ : H2Per L, u₂ ∈ oddSubmodule L 2 ∧ PeriodicSobolev.toLower (by omega) u₂ = u) ∧
      IsPeriodicWaveSol L α ω (eval1D u) ∧
      (∀ x, eval1D u (-x) = -eval1D u x) ∧
      (∀ x ∈ Set.Ioo 0 (L / 2), 0 < eval1D u x) ∧
      (∀ x, eval1D u (L / 2 - x) = eval1D u x) ∧
      HasMinimalPeriod (eval1D u) L := by
  intro υs
  obtain ⟨hυs_pos, h2_eq, ⟨Ψ₀, hΨ₀_mem, hΨ₀_min, hΨ₀_sol⟩, -, -⟩ :=
    exists_odd_minimizer_normalized (L := L) hα hω
  have hΨ₀m := (mem_oddConstraintSet_iff L α υs Ψ₀).1 hΨ₀_mem
  have hΨ₀_sol' : IsComplexWaveSolWithMult L α ω 1
      (fun x ↦ (eval1D Ψ₀.ofLp.1 x : ℂ) + Complex.I * (eval1D Ψ₀.ofLp.2 x : ℂ)) := by
    rw [show (fun x ↦ (eval1D Ψ₀.ofLp.1 x : ℂ) + Complex.I * (eval1D Ψ₀.ofLp.2 x : ℂ)) = evalC Ψ₀
      from (funext (evalC_def Ψ₀)).symm]
    exact (isComplexWaveSol_iff L α ω _).1 hΨ₀_sol
  obtain ⟨θ₀, ψ, -, -, -, -, hrepr⟩ := odd_complex_wave_phase_reduction hL.out hα
    (eval1D_odd_of_isOddL2 hΨ₀m.1) (eval1D_odd_of_isOddL2 hΨ₀m.2.1) hΨ₀_sol'
  let Ψ := phaseRotate L (-θ₀) Ψ₀
  have hΨ_eq := phase_rotate_to_real hrepr
  have hmem0 : WithLp.toLp 2 (Ψ.ofLp.1, (0 : H1Per L)) ∈ oddConstraintSet L α υs :=
    hΨ_eq ▸ phaseRotate_mem_oddConstraintSet (-θ₀) hΨ₀_mem
  have hmin0 : energyB L ω (WithLp.toLp 2 (Ψ.ofLp.1, (0 : H1Per L))) =
      infOddEnergy L α ω υs := by
    rw [← hΨ_eq, energyB_phaseRotate]; exact hΨ₀_min
  have hchoose : ∃ u : H1Per L,
      WithLp.toLp 2 (u, (0 : H1Per L)) ∈ oddConstraintSet L α υs ∧
      energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) = infOddEnergy L α ω υs ∧
      ∀ x ∈ Set.Ioo 0 (L / 2), 0 < eval1D u x := by
    rcases real_odd_minimizer_sign_on_half hα hω hυs_pos hmem0 hmin0 with hpos | hneg
    · exact ⟨Ψ.ofLp.1, hmem0, hmin0, hpos⟩
    · refine ⟨-Ψ.ofLp.1,
        phaseRotate_pi_eq_neg Ψ.ofLp.1 ▸ phaseRotate_mem_oddConstraintSet Real.pi hmem0,
        by rw [← phaseRotate_pi_eq_neg, energyB_phaseRotate]; exact hmin0,
        fun x hx ↦ by rw [eval1D_neg]; linarith [hneg x hx]⟩
  obtain ⟨u, hu_mem, hu_min, hu_pos⟩ := hchoose
  have hum := (mem_oddConstraintSet_iff L α υs _).1 hu_mem
  have hEL := odd_minimizer_euler_lagrange hα hω hυs_pos hu_mem hu_min
  obtain ⟨u₁, _, hu1_odd, -, hlo1, -⟩ := hEL.2.1
  obtain ⟨hc2, hper, hode⟩ := real_wave_ode_of_complex_real hEL.2.2
  have hc2_one : 2 * infOddEnergy L α ω υs / υs = 1 := by rw [h2_eq, div_self hυs_pos.ne']
  have hodd_eval : ∀ x, eval1D u (-x) = -eval1D u x := eval1D_odd_of_isOddL2 hum.1
  obtain ⟨hminper, hrefl, -, -, -⟩ := odd_minimizer_reflection_and_minimal_period hL.out hα
    hc2 hper hodd_eval hode hu_pos
  refine ⟨u, (mem_oddSubmodule_iff u).2 hum.1, hu_mem, hu_min,
    ⟨u₁, hu1_odd, hlo1⟩, ?_, hodd_eval, hu_pos, hrefl, hminper⟩
  rw [isPeriodicWaveSol_iff]
  refine ⟨hc2, hper, fun x ↦ ?_⟩
  have hx := hode x; rw [hc2_one, one_mul] at hx; linarith

end Papers.arxiv_2310_03467

end
