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
public import Papers.arxiv_2310_03467.WaveODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Small-$\omega$ Constant-Minimizer Witness (arXiv:2310.03467)

This module proves that at $L = 2\pi$, $\alpha = 2$, and $\omega = 1/100$ (which lies below the
bifurcation threshold $4\pi^2 / (\alpha L^2) = 1/2$), every variational minimizer on
`evenConstraintSet (2 * Real.pi) 2 τ` is spatially constant. This provides the analytical core of
our Case-1 counterexample to Proposition 3.1 when the minimal-period / large-$\omega$ hypothesis is
omitted.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_03467

private theorem wirtinger_two_pi {v : ℝ → ℝ} (hv_c1 : ContDiff ℝ 1 v)
    (hv_per : Function.Periodic v (2 * Real.pi))
    (hv_mean : ∫ x in (0 : ℝ)..(2 * Real.pi), v x = 0) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), (v x) ^ 2 ≤
      ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv v x) ^ 2 := by
  have hL : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let u : H1Per (2 * Real.pi) := ofContDiffPeriodicH1 v hv_c1 hv_per
  have h0 : IsPeriodicZeroMean (PeriodicSobolev.toL2 u) := by
    rw [isPeriodicZeroMean_iff, ← periodicMean_def, periodicMean_eq_inv_mul_integral hL.out,
      pow_one]
    have hae : ((PeriodicSobolev.toL2 u : L2Per (2 * Real.pi)) : UnitAddTorus (Fin 1) → ℝ)
        =ᵐ[periodicBoxMeasure 1 (2 * Real.pi)] evalTorus u := by
      simpa only [PeriodicSobolev.toL2_apply] using evalTorus_ae_eq u
    rw [integral_congr_ae hae, integral_periodicBoxMeasure_eq_intervalIntegral hL.out]
    have hint0 : ∫ x in (0 : ℝ)..(2 * Real.pi), evalTorus u (toTorus1 (2 * Real.pi) x) = 0 := by
      simpa [← eval1D_eq_evalTorus, u, eval1D_ofContDiffPeriodicH1] using hv_mean
    rw [hint0, mul_zero]
  have hpoinc := periodicPoincare_le (d := 1) (L := 2 * Real.pi) h0
  rw [div_self hL.out.ne', one_pow, one_mul, PeriodicSobolev.toL2_apply] at hpoinc
  simpa [u, norm_sq_ofContDiffPeriodicH1 v hv_c1 hv_per,
    periodicGradEnergy_ofContDiffPeriodicH1 v hv_c1 hv_per] using hpoinc

private theorem sq_le_two_pi_mul_integral_deriv_sq {v : ℝ → ℝ} (hv_c1 : ContDiff ℝ 1 v)
    (hv_mean : ∫ x in (0 : ℝ)..(2 * Real.pi), v x = 0)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    (v x) ^ 2 ≤ (2 * Real.pi) * ∫ t in (0 : ℝ)..(2 * Real.pi), (deriv v t) ^ 2 := by
  have hL : 0 < 2 * Real.pi := by positivity
  have hex0 : ∃ x₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), v x₀ = 0 := by
    by_contra hne; push Not at hne
    rcases sign_of_nonzero_on_Icc hL.le hv_c1.continuous.continuousOn hne with hpos | hneg
    · obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.2 hL.le) hv_c1.continuous.continuousOn
      have hle := intervalIntegral.integral_mono_on (μ := volume) hL.le
        (continuous_const.intervalIntegrable 0 (2 * Real.pi))
        (hv_c1.continuous.intervalIntegrable 0 (2 * Real.pi)) (fun t ht ↦ hm_min ht)
      have hpos_int : 0 < ∫ _ in (0 : ℝ)..(2 * Real.pi), v m := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        exact mul_pos hL (hpos m hm_mem)
      linarith
    · obtain ⟨m, hm_mem, hm_max⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.2 hL.le) hv_c1.continuous.continuousOn
      have hle := intervalIntegral.integral_mono_on (μ := volume) hL.le
        (hv_c1.continuous.intervalIntegrable 0 (2 * Real.pi))
        (continuous_const.intervalIntegrable 0 (2 * Real.pi)) (fun t ht ↦ hm_max ht)
      have hneg_int : ∫ _ in (0 : ℝ)..(2 * Real.pi), v m < 0 := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        exact mul_neg_of_pos_of_neg hL (hneg m hm_mem)
      linarith
  obtain ⟨x₀, hx₀, hvx₀⟩ := hex0
  have hdv_cont : Continuous (deriv v) := hv_c1.continuous_deriv le_rfl
  have hftc : v x = ∫ t in x₀..x, deriv v t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hv_c1.differentiable one_ne_zero t).hasDerivAt) (hdv_cont.intervalIntegrable x₀ x)
    linarith
  have habs_le : |v x| ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), |deriv v t| := by
    rw [hftc]
    have h1 : |∫ t in x₀..x, deriv v t| ≤ ∫ t in (min x₀ x)..(max x₀ x), |deriv v t| := by
      rcases le_total x₀ x with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
        exact intervalIntegral.abs_integral_le_integral_abs hle
      · rw [min_eq_right hle, max_eq_left hle, intervalIntegral.integral_symm, abs_neg]
        exact intervalIntegral.abs_integral_le_integral_abs hle
    have h2 : ∫ t in (min x₀ x)..(max x₀ x), |deriv v t| ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi), |deriv v t| := by
      have hlo : 0 ≤ min x₀ x := le_min hx₀.1 hx.1
      have hhi : max x₀ x ≤ 2 * Real.pi := max_le hx₀.2 hx.2
      have ha := intervalIntegral.integral_add_adjacent_intervals
        ((hdv_cont.abs.intervalIntegrable 0 (min x₀ x)) : IntervalIntegrable _ volume _ _)
        ((hdv_cont.abs.intervalIntegrable (min x₀ x) (max x₀ x)) :
          IntervalIntegrable _ volume _ _)
      have hb := intervalIntegral.integral_add_adjacent_intervals
        ((hdv_cont.abs.intervalIntegrable 0 (max x₀ x)) : IntervalIntegrable _ volume _ _)
        ((hdv_cont.abs.intervalIntegrable (max x₀ x) (2 * Real.pi)) :
          IntervalIntegrable _ volume _ _)
      have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..(min x₀ x), |deriv v t| :=
        intervalIntegral.integral_nonneg hlo fun _ _ ↦ abs_nonneg _
      have hnn2 : 0 ≤ ∫ t in (max x₀ x)..(2 * Real.pi), |deriv v t| :=
        intervalIntegral.integral_nonneg hhi fun _ _ ↦ abs_nonneg _
      linarith
    exact h1.trans h2
  let μ : ℝ := (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), |deriv v t|
  have hvar : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), (|deriv v t| - μ) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _
  have hvar_eq : ∫ t in (0 : ℝ)..(2 * Real.pi), (|deriv v t| - μ) ^ 2 =
      (∫ t in (0 : ℝ)..(2 * Real.pi), (deriv v t) ^ 2) - (2 * Real.pi) * μ ^ 2 := by
    have hexp : (fun t ↦ (|deriv v t| - μ) ^ 2) = fun t ↦
        (deriv v t) ^ 2 - (2 * μ) * |deriv v t| + μ ^ 2 :=
      funext fun t ↦ by rw [sub_sq, sq_abs]; ring
    have hci_sq : IntervalIntegrable (fun t ↦ (deriv v t) ^ 2) volume 0 (2 * Real.pi) :=
      (hdv_cont.pow 2).intervalIntegrable 0 (2 * Real.pi)
    have hci_abs : IntervalIntegrable (fun t ↦ (2 * μ) * |deriv v t|) volume 0 (2 * Real.pi) :=
      (continuous_const.mul hdv_cont.abs).intervalIntegrable 0 (2 * Real.pi)
    have hci_c : IntervalIntegrable (fun _ : ℝ ↦ μ ^ 2) volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable 0 (2 * Real.pi)
    have ha1 := intervalIntegral.integral_add (hci_sq.sub hci_abs) hci_c
    have ha2 := intervalIntegral.integral_sub hci_sq hci_abs
    change ∫ t in (0 : ℝ)..(2 * Real.pi), ((deriv v t ^ 2 - 2 * μ * |deriv v t|) + μ ^ 2) =
      _ at ha1
    change ∫ t in (0 : ℝ)..(2 * Real.pi), (deriv v t ^ 2 - 2 * μ * |deriv v t|) = _ at ha2
    have hcm := intervalIntegral.integral_const_mul (2 * μ) (fun t ↦ |deriv v t|)
      (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
    have hμ : ∫ t in (0 : ℝ)..(2 * Real.pi), |deriv v t| = (2 * Real.pi) * μ := by
      dsimp [μ]; field_simp [hL.ne']
    have hconst : ∫ _ in (0 : ℝ)..(2 * Real.pi), μ ^ 2 = (2 * Real.pi) * μ ^ 2 := by simp
    rw [hexp, ha1, ha2, hcm, hμ, hconst]; ring
  have hcs : (∫ t in (0 : ℝ)..(2 * Real.pi), |deriv v t|) ^ 2 ≤
      (2 * Real.pi) * ∫ t in (0 : ℝ)..(2 * Real.pi), (deriv v t) ^ 2 := by
    have hμ : ∫ t in (0 : ℝ)..(2 * Real.pi), |deriv v t| = (2 * Real.pi) * μ := by
      dsimp [μ]; field_simp [hL.ne']
    rw [hμ]; nlinarith
  have hsq_le : (v x) ^ 2 ≤ (∫ t in (0 : ℝ)..(2 * Real.pi), |deriv v t|) ^ 2 := by
    rw [← sq_abs (v x)]; exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  exact hsq_le.trans hcs

private theorem small_omega_algebraic_G_zero {A B G pi_sq : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G) (hBG : B ≤ G) (hpi : pi_sq < 16)
    (hsq : (100 * G + A + B) ^ 2 ≤ A ^ 2 + 8 * A * B + 12 * pi_sq * G * B) :
    G = 0 := by
  have hdiff : 10000 * G ^ 2 + 194 * G * A + 6 * A * (G - B) +
      (200 - 12 * pi_sq) * G * B + B ^ 2 ≤ 0 := by linarith [hsq]
  have h1 : 0 ≤ 194 * G * A := by positivity
  have h2 : 0 ≤ 6 * A * (G - B) := mul_nonneg (by positivity) (sub_nonneg.2 hBG)
  have h3 : 0 ≤ (200 - 12 * pi_sq) * G * B := mul_nonneg (mul_nonneg (by linarith) hG) hB
  nlinarith [sq_nonneg B, sq_nonneg G]

private theorem small_omega_tau_and_energy_bounds {τ : ℝ} {Φ : ProdH1Per (2 * Real.pi)}
    (hτ : 0 < τ) (hmem : Φ ∈ evenConstraintSet (2 * Real.pi) 2 τ)
    (hmin : energyB (2 * Real.pi) ((1 : ℝ) / 100) Φ =
      infEvenEnergy (2 * Real.pi) 2 ((1 : ℝ) / 100) τ)
    (hφ₁_c1 : ContDiff ℝ 1 (eval1D Φ.ofLp.1)) (hφ₂_c1 : ContDiff ℝ 1 (eval1D Φ.ofLp.2))
    (hφ₁_per : Function.Periodic (eval1D Φ.ofLp.1) (2 * Real.pi))
    (hφ₂_per : Function.Periodic (eval1D Φ.ofLp.2) (2 * Real.pi)) :
    let φ₁ := eval1D Φ.ofLp.1
    let φ₂ := eval1D Φ.ofLp.2
    let c₁ := (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), φ₁ x
    let c₂ := (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), φ₂ x
    let v₁ := fun x ↦ φ₁ x - c₁
    let v₂ := fun x ↦ φ₂ x - c₂
    let A := c₁ ^ 2 + c₂ ^ 2
    let B := (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (v₁ x ^ 2 + v₂ x ^ 2)
    let G := (1 / (2 * Real.pi)) *
      ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv v₁ x ^ 2 + deriv v₂ x ^ 2)
    0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ G ∧ B ≤ G ∧
      (100 * G + A + B) ^ 2 ≤ A ^ 2 + 8 * A * B + 12 * Real.pi ^ 2 * G * B ∧
      deriv v₁ = deriv φ₁ ∧ deriv v₂ = deriv φ₂ := by
  have hL : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hLpos : 0 < 2 * Real.pi := hL.out
  intro φ₁ φ₂ c₁ c₂ v₁ v₂ A B G
  change ContDiff ℝ 1 φ₁ at hφ₁_c1
  change ContDiff ℝ 1 φ₂ at hφ₂_c1
  change Function.Periodic φ₁ (2 * Real.pi) at hφ₁_per
  change Function.Periodic φ₂ (2 * Real.pi) at hφ₂_per
  have hv₁_c1 : ContDiff ℝ 1 v₁ := hφ₁_c1.sub contDiff_const
  have hv₂_c1 : ContDiff ℝ 1 v₂ := hφ₂_c1.sub contDiff_const
  have hv₁_per : Function.Periodic v₁ (2 * Real.pi) := fun x ↦ by dsimp [v₁]; rw [hφ₁_per x]
  have hv₂_per : Function.Periodic v₂ (2 * Real.pi) := fun x ↦ by dsimp [v₂]; rw [hφ₂_per x]
  have hv₁_mean : ∫ x in (0 : ℝ)..(2 * Real.pi), v₁ x = 0 := by
    dsimp [v₁]
    rw [intervalIntegral.integral_sub (hφ₁_c1.continuous.intervalIntegrable 0 (2 * Real.pi))
      (continuous_const.intervalIntegrable 0 (2 * Real.pi))]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp [c₁]; field_simp [hLpos.ne']; ring
  have hv₂_mean : ∫ x in (0 : ℝ)..(2 * Real.pi), v₂ x = 0 := by
    dsimp [v₂]
    rw [intervalIntegral.integral_sub (hφ₂_c1.continuous.intervalIntegrable 0 (2 * Real.pi))
      (continuous_const.intervalIntegrable 0 (2 * Real.pi))]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp [c₂]; field_simp [hLpos.ne']; ring
  have hdv₁ : deriv v₁ = deriv φ₁ := funext fun x ↦ deriv_sub_const c₁
  have hdv₂ : deriv v₂ = deriv φ₂ := funext fun x ↦ deriv_sub_const c₂
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hLpos.le fun _ _ ↦ by positivity)
  have hG_nn : 0 ≤ G := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hLpos.le fun _ _ ↦ by positivity)
  have hBG : B ≤ G := by
    have hw1 := wirtinger_two_pi hv₁_c1 hv₁_per hv₁_mean
    have hw2 := wirtinger_two_pi hv₂_c1 hv₂_per hv₂_mean
    have ha1 := intervalIntegral.integral_add
      ((hv₁_c1.continuous.pow 2).intervalIntegrable 0 (2 * Real.pi) :
        IntervalIntegrable _ volume _ _)
      ((hv₂_c1.continuous.pow 2).intervalIntegrable 0 (2 * Real.pi) :
        IntervalIntegrable _ volume _ _)
    have ha2 := intervalIntegral.integral_add
      (((hv₁_c1.continuous_deriv le_rfl).pow 2).intervalIntegrable 0 (2 * Real.pi) :
        IntervalIntegrable _ volume _ _)
      (((hv₂_c1.continuous_deriv le_rfl).pow 2).intervalIntegrable 0 (2 * Real.pi) :
        IntervalIntegrable _ volume _ _)
    change ∫ x in (0 : ℝ)..(2 * Real.pi), (v₁ x ^ 2 + v₂ x ^ 2) = _ at ha1
    change ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv v₁ x ^ 2 + deriv v₂ x ^ 2) = _ at ha2
    dsimp [B, G]; rw [ha1, ha2]
    exact mul_le_mul_of_nonneg_left (add_le_add hw1 hw2) (by positivity)
  have hsup (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
      v₁ x ^ 2 + v₂ x ^ 2 ≤ 4 * Real.pi ^ 2 * G := by
    have h1 := sq_le_two_pi_mul_integral_deriv_sq hv₁_c1 hv₁_mean hx
    have h2 := sq_le_two_pi_mul_integral_deriv_sq hv₂_c1 hv₂_mean hx
    have hsum : ∫ t in (0 : ℝ)..(2 * Real.pi), (deriv v₁ t ^ 2 + deriv v₂ t ^ 2) =
        (2 * Real.pi) * G := by dsimp [G]; field_simp [hLpos.ne']
    have ha := intervalIntegral.integral_add
      (((hv₁_c1.continuous_deriv le_rfl).pow 2).intervalIntegrable 0 (2 * Real.pi) :
        IntervalIntegrable _ volume _ _)
      (((hv₂_c1.continuous_deriv le_rfl).pow 2).intervalIntegrable 0 (2 * Real.pi) :
        IntervalIntegrable _ volume _ _)
    change ∫ t in (0 : ℝ)..(2 * Real.pi), (deriv v₁ t ^ 2 + deriv v₂ t ^ 2) =
      (∫ t in (0 : ℝ)..(2 * Real.pi), deriv v₁ t ^ 2) +
        ∫ t in (0 : ℝ)..(2 * Real.pi), deriv v₂ t ^ 2 at ha
    rw [ha] at hsum; nlinarith
  have hlin_zero : ∫ x in (0 : ℝ)..(2 * Real.pi), (c₁ * v₁ x + c₂ * v₂ x) = 0 := by
    have ha := intervalIntegral.integral_add
      ((continuous_const.mul hv₁_c1.continuous).intervalIntegrable 0 (2 * Real.pi) :
        IntervalIntegrable (fun x ↦ c₁ * v₁ x) volume 0 (2 * Real.pi))
      ((continuous_const.mul hv₂_c1.continuous).intervalIntegrable 0 (2 * Real.pi) :
        IntervalIntegrable (fun x ↦ c₂ * v₂ x) volume 0 (2 * Real.pi))
    change ∫ x in (0 : ℝ)..(2 * Real.pi), (c₁ * v₁ x + c₂ * v₂ x) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), c₁ * v₁ x) +
        ∫ x in (0 : ℝ)..(2 * Real.pi), c₂ * v₂ x at ha
    rw [ha, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hv₁_mean, hv₂_mean]; ring
  have hB_int : ∫ x in (0 : ℝ)..(2 * Real.pi), (v₁ x ^ 2 + v₂ x ^ 2) = (2 * Real.pi) * B := by
    dsimp [B]; field_simp [hLpos.ne']
  have htau_le : τ / (2 * Real.pi) ≤ A ^ 2 + 8 * A * B + 12 * Real.pi ^ 2 * G * B := by
    have hm := ((mem_evenConstraintSet_iff (2 * Real.pi) 2 τ Φ).1 hmem).2.2
    have hlp : τ = ∫ x in (0 : ℝ)..(2 * Real.pi), (φ₁ x ^ 2 + φ₂ x ^ 2) ^ 2 := by
      rw [← hm, lpPowerIntegral_def]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        rw [show ((2 : ℝ) + 2) / 2 = (2 : ℝ) by norm_num, Real.rpow_two]
    let rhs : ℝ → ℝ := fun x ↦ A ^ 2 + 4 * A * (c₁ * v₁ x + c₂ * v₂ x) +
      (8 * A + 12 * Real.pi ^ 2 * G) * (v₁ x ^ 2 + v₂ x ^ 2)
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), (φ₁ x ^ 2 + φ₂ x ^ 2) ^ 2 ≤ rhs x := by
      intro x hx
      let r2 : ℝ := v₁ x ^ 2 + v₂ x ^ 2
      let s : ℝ := 2 * (c₁ * v₁ x + c₂ * v₂ x)
      have hφ_eq : φ₁ x ^ 2 + φ₂ x ^ 2 = A + s + r2 := by dsimp [A, s, r2, v₁, v₂]; ring
      have hs2 : s ^ 2 ≤ 4 * A * r2 := by
        dsimp [A, s, r2]; nlinarith [sq_nonneg (c₁ * v₂ x - c₂ * v₁ x)]
      have hsr : 2 * s * r2 ≤ s ^ 2 / 2 + 2 * r2 ^ 2 := by nlinarith [sq_nonneg (s - 2 * r2)]
      have hr2_nn : 0 ≤ r2 := by dsimp [r2]; positivity
      have hr4 : r2 ^ 2 ≤ (4 * Real.pi ^ 2 * G) * r2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hsup x hx) hr2_nn
      rw [hφ_eq]; dsimp [rhs]; nlinarith
    have hrhs_cont : Continuous rhs :=
      (continuous_const.add (continuous_const.mul
        ((continuous_const.mul hv₁_c1.continuous).add (continuous_const.mul hv₂_c1.continuous))))
      |>.add (continuous_const.mul ((hv₁_c1.continuous.pow 2).add (hv₂_c1.continuous.pow 2)))
    have hle := intervalIntegral.integral_mono_on (μ := volume) hLpos.le
      ((((hφ₁_c1.continuous.pow 2).add (hφ₂_c1.continuous.pow 2)).pow 2).intervalIntegrable 0
        (2 * Real.pi)) (hrhs_cont.intervalIntegrable 0 (2 * Real.pi)) hpt
    change ∫ u in (0 : ℝ)..(2 * Real.pi), (φ₁ u ^ 2 + φ₂ u ^ 2) ^ 2 ≤
      ∫ u in (0 : ℝ)..(2 * Real.pi), rhs u at hle
    have hrhs_int : ∫ x in (0 : ℝ)..(2 * Real.pi), rhs x =
        (2 * Real.pi) * (A ^ 2 + 8 * A * B + 12 * Real.pi ^ 2 * G * B) := by
      have hci0 : IntervalIntegrable (fun _ : ℝ ↦ A ^ 2) volume 0 (2 * Real.pi) :=
        continuous_const.intervalIntegrable 0 (2 * Real.pi)
      have hci1 : IntervalIntegrable (fun x ↦ 4 * A * (c₁ * v₁ x + c₂ * v₂ x))
          volume 0 (2 * Real.pi) :=
        (continuous_const.mul ((continuous_const.mul hv₁_c1.continuous).add
          (continuous_const.mul hv₂_c1.continuous))).intervalIntegrable 0 (2 * Real.pi)
      have hci2 : IntervalIntegrable
          (fun x ↦ (8 * A + 12 * Real.pi ^ 2 * G) * (v₁ x ^ 2 + v₂ x ^ 2))
          volume 0 (2 * Real.pi) :=
        (continuous_const.mul ((hv₁_c1.continuous.pow 2).add
          (hv₂_c1.continuous.pow 2))).intervalIntegrable 0 (2 * Real.pi)
      have ha1 := intervalIntegral.integral_add (hci0.add hci1) hci2
      have ha2 := intervalIntegral.integral_add hci0 hci1
      change ∫ x in (0 : ℝ)..(2 * Real.pi),
        ((A ^ 2 + 4 * A * (c₁ * v₁ x + c₂ * v₂ x)) +
          (8 * A + 12 * Real.pi ^ 2 * G) * (v₁ x ^ 2 + v₂ x ^ 2)) = _ at ha1
      change ∫ x in (0 : ℝ)..(2 * Real.pi), (A ^ 2 + 4 * A * (c₁ * v₁ x + c₂ * v₂ x)) = _ at ha2
      dsimp [rhs]
      rw [ha1, ha2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hlin_zero, hB_int]
      simp; ring
    rw [div_le_iff₀ hLpos]; linarith
  have hE_eq : energyB (2 * Real.pi) ((1 : ℝ) / 100) Φ =
      (Real.pi / 100) * (100 * G + A + B) := by
    have h1 : Φ.ofLp.1 = ofContDiffPeriodicH1 φ₁ hφ₁_c1 hφ₁_per :=
      eq_ofContDiffPeriodicH1_of_contDiff hφ₁_c1
    have h2 : Φ.ofLp.2 = ofContDiffPeriodicH1 φ₂ hφ₂_c1 hφ₂_per :=
      eq_ofContDiffPeriodicH1_of_contDiff hφ₂_c1
    have hgrad1 : periodicGradEnergy 1 (2 * Real.pi) Φ.ofLp.1 =
        ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv φ₁ x) ^ 2 := by
      conv_lhs => rw [h1]; exact periodicGradEnergy_ofContDiffPeriodicH1 φ₁ hφ₁_c1 hφ₁_per
    have hgrad2 : periodicGradEnergy 1 (2 * Real.pi) Φ.ofLp.2 =
        ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv φ₂ x) ^ 2 := by
      conv_lhs => rw [h2]; exact periodicGradEnergy_ofContDiffPeriodicH1 φ₂ hφ₂_c1 hφ₂_per
    have hnorm1 : ‖Φ.ofLp.1.val‖ ^ 2 = ∫ x in (0 : ℝ)..(2 * Real.pi), (φ₁ x) ^ 2 := by
      conv_lhs => rw [h1]; exact norm_sq_ofContDiffPeriodicH1 φ₁ hφ₁_c1 hφ₁_per
    have hnorm2 : ‖Φ.ofLp.2.val‖ ^ 2 = ∫ x in (0 : ℝ)..(2 * Real.pi), (φ₂ x) ^ 2 := by
      conv_lhs => rw [h2]; exact norm_sq_ofContDiffPeriodicH1 φ₂ hφ₂_c1 hφ₂_per
    have hgrad_sum : (∫ x in (0 : ℝ)..(2 * Real.pi), (deriv φ₁ x) ^ 2) +
        (∫ x in (0 : ℝ)..(2 * Real.pi), (deriv φ₂ x) ^ 2) = (2 * Real.pi) * G := by
      have ha := intervalIntegral.integral_add
        (((hv₁_c1.continuous_deriv le_rfl).pow 2).intervalIntegrable 0 (2 * Real.pi) :
          IntervalIntegrable _ volume _ _)
        (((hv₂_c1.continuous_deriv le_rfl).pow 2).intervalIntegrable 0 (2 * Real.pi) :
          IntervalIntegrable _ volume _ _)
      change ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv v₁ x ^ 2 + deriv v₂ x ^ 2) =
        (∫ x in (0 : ℝ)..(2 * Real.pi), deriv v₁ x ^ 2) +
          ∫ x in (0 : ℝ)..(2 * Real.pi), deriv v₂ x ^ 2 at ha
      rw [← hdv₁, ← hdv₂, ← ha]; dsimp [G]; field_simp [hLpos.ne']
    have hL2_sum : (∫ x in (0 : ℝ)..(2 * Real.pi), (φ₁ x) ^ 2) +
        (∫ x in (0 : ℝ)..(2 * Real.pi), (φ₂ x) ^ 2) = (2 * Real.pi) * (A + B) := by
      have hdecomp : ∀ x, φ₁ x ^ 2 + φ₂ x ^ 2 = A + 2 * (c₁ * v₁ x + c₂ * v₂ x) +
          (v₁ x ^ 2 + v₂ x ^ 2) := fun x ↦ by dsimp [A, v₁, v₂]; ring
      have hci0 : IntervalIntegrable (fun _ : ℝ ↦ A) volume 0 (2 * Real.pi) :=
        continuous_const.intervalIntegrable 0 (2 * Real.pi)
      have hci1 : IntervalIntegrable (fun x ↦ 2 * (c₁ * v₁ x + c₂ * v₂ x))
          volume 0 (2 * Real.pi) :=
        (continuous_const.mul ((continuous_const.mul hv₁_c1.continuous).add
          (continuous_const.mul hv₂_c1.continuous))).intervalIntegrable 0 (2 * Real.pi)
      have hci2 : IntervalIntegrable (fun x ↦ v₁ x ^ 2 + v₂ x ^ 2) volume 0 (2 * Real.pi) :=
        ((hv₁_c1.continuous.pow 2).add (hv₂_c1.continuous.pow 2)).intervalIntegrable 0 (2 * Real.pi)
      have ha_lhs := intervalIntegral.integral_add
        ((hφ₁_c1.continuous.pow 2).intervalIntegrable 0 (2 * Real.pi) :
          IntervalIntegrable _ volume _ _)
        ((hφ₂_c1.continuous.pow 2).intervalIntegrable 0 (2 * Real.pi) :
          IntervalIntegrable _ volume _ _)
      have ha1 := intervalIntegral.integral_add (hci0.add hci1) hci2
      have ha2 := intervalIntegral.integral_add hci0 hci1
      change ∫ x in (0 : ℝ)..(2 * Real.pi), (φ₁ x ^ 2 + φ₂ x ^ 2) =
        (∫ x in (0 : ℝ)..(2 * Real.pi), φ₁ x ^ 2) +
          ∫ x in (0 : ℝ)..(2 * Real.pi), φ₂ x ^ 2 at ha_lhs
      change ∫ x in (0 : ℝ)..(2 * Real.pi),
        ((A + 2 * (c₁ * v₁ x + c₂ * v₂ x)) + (v₁ x ^ 2 + v₂ x ^ 2)) = _ at ha1
      change ∫ x in (0 : ℝ)..(2 * Real.pi), (A + 2 * (c₁ * v₁ x + c₂ * v₂ x)) = _ at ha2
      rw [← ha_lhs, intervalIntegral.integral_congr fun x _ ↦ hdecomp x, ha1, ha2,
        intervalIntegral.integral_const_mul, hlin_zero, hB_int]
      simp; ring
    rw [energyB_def, hgrad1, hgrad2, hnorm1, hnorm2, hgrad_sum, hL2_sum]; ring
  let c₀ : ℝ := (τ / (2 * Real.pi)) ^ ((1 : ℝ) / 4)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (div_pos hτ hLpos) _
  let u₀ : H1Per (2 * Real.pi) :=
    ofContDiffPeriodicH1 (fun _ ↦ c₀) contDiff_const (periodic_const c₀ (2 * Real.pi))
  let Φ₀ : ProdH1Per (2 * Real.pi) := WithLp.toLp 2 (u₀, (0 : H1Per (2 * Real.pi)))
  have hc₀4 : (c₀ ^ 2) ^ 2 = τ / (2 * Real.pi) := by
    rw [← pow_mul, show 2 * 2 = 4 by norm_num, ← Real.rpow_natCast c₀ 4]
    dsimp [c₀]; rw [← Real.rpow_mul (div_pos hτ hLpos).le]; norm_num
  have hΦ₀_mem : Φ₀ ∈ evenConstraintSet (2 * Real.pi) 2 τ := by
    refine (mem_evenConstraintSet_iff (2 * Real.pi) 2 τ Φ₀).2 ⟨?_, ?_, ?_⟩
    · exact isEvenL2_of_even_contDiff contDiff_const (periodic_const _ _) fun _ ↦ rfl
    · exact (mem_evenL2Submodule_iff _).1 (evenL2Submodule (2 * Real.pi)).zero_mem
    · rw [lpPowerIntegral_real_eq_integral, eval1D_ofContDiffPeriodicH1]
      simp only [abs_of_pos hc₀_pos, show (2 : ℝ) + 2 = (4 : ℕ) by norm_num, Real.rpow_natCast,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [show c₀ ^ 4 = (c₀ ^ 2) ^ 2 by ring, hc₀4, mul_div_cancel₀ _ hLpos.ne']
  have hE₀ : energyB (2 * Real.pi) ((1 : ℝ) / 100) Φ₀ = (Real.pi / 100) * c₀ ^ 2 := by
    have hu₀_c1 : ContDiff ℝ 1 (eval1D u₀) := by
      rw [eval1D_ofContDiffPeriodicH1]; exact contDiff_const
    rw [energyB_real_eq_integral hu₀_c1, eval1D_ofContDiffPeriodicH1]
    simp [deriv_const]; ring
  have hle_c₀ : 100 * G + A + B ≤ c₀ ^ 2 := by
    have hle : energyB (2 * Real.pi) ((1 : ℝ) / 100) Φ ≤
        energyB (2 * Real.pi) ((1 : ℝ) / 100) Φ₀ := by
      rw [hmin, infEvenEnergy_def]
      exact csInf_le ⟨0, fun _ ⟨w, _, hw⟩ ↦ hw ▸ energyB_nonneg (by norm_num) w⟩ ⟨Φ₀, hΦ₀_mem, rfl⟩
    rw [hE_eq, hE₀] at hle
    exact le_of_mul_le_mul_left hle (by positivity)
  have hsq_ineq : (100 * G + A + B) ^ 2 ≤ A ^ 2 + 8 * A * B + 12 * Real.pi ^ 2 * G * B := by
    have h1 : (100 * G + A + B) ^ 2 ≤ (c₀ ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hle_c₀ 2
    linarith [hc₀4, htau_le]
  exact ⟨hA_nn, hB_nn, hG_nn, hBG, hsq_ineq, hdv₁, hdv₂⟩

/-- Explicit small-$\omega$ witness at $L = 2\pi$, $\alpha = 2$, $\omega = 1/100$: for every
constraint level $\tau > 0$, every minimizer on `evenConstraintSet (2 * Real.pi) 2 τ` is constant.
-/
theorem even_minimizer_is_constant_small_omega_witness {τ : ℝ} (hτ : 0 < τ)
    {Φ : ProdH1Per (2 * Real.pi)}
    (hmem : Φ ∈ evenConstraintSet (2 * Real.pi) 2 τ)
    (hmin : energyB (2 * Real.pi) ((1 : ℝ) / 100) Φ =
      infEvenEnergy (2 * Real.pi) 2 ((1 : ℝ) / 100) τ) :
    (∀ x, evalC Φ x = evalC Φ 0) ∧
    (∀ x, eval1D Φ.ofLp.1 x = eval1D Φ.ofLp.1 0) ∧
    (∀ x, eval1D Φ.ofLp.2 x = eval1D Φ.ofLp.2 0) := by
  have hL : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hLpos : 0 < 2 * Real.pi := hL.out
  have hEL := even_minimizer_euler_lagrange (L := 2 * Real.pi) (α := 2)
    (ω := (1 : ℝ) / 100) (τ := τ) (by norm_num) (by norm_num) hτ hmem hmin
  have hs := (isComplexWaveSolWithMult_iff _ _ _ _ _).1 hEL.2.2
  let φ₁ : ℝ → ℝ := eval1D Φ.ofLp.1
  let φ₂ : ℝ → ℝ := eval1D Φ.ofLp.2
  have hφ₁_c2 : ContDiff ℝ 2 φ₁ := by
    convert Complex.reCLM.contDiff.comp hs.1 using 1; funext x; simp [evalC_def, φ₁]
  have hφ₂_c2 : ContDiff ℝ 2 φ₂ := by
    convert Complex.imCLM.contDiff.comp hs.1 using 1; funext x; simp [evalC_def, φ₂]
  have hφ₁_c1 : ContDiff ℝ 1 φ₁ := hφ₁_c2.of_le (by norm_num)
  have hφ₂_c1 : ContDiff ℝ 1 φ₂ := hφ₂_c2.of_le (by norm_num)
  have hφ₁_per : Function.Periodic φ₁ (2 * Real.pi) := eval1D_periodic hLpos.ne' Φ.ofLp.1
  have hφ₂_per : Function.Periodic φ₂ (2 * Real.pi) := eval1D_periodic hLpos.ne' Φ.ofLp.2
  obtain ⟨hA_nn, hB_nn, hG_nn, hBG, hsq_ineq, hdv₁, hdv₂⟩ :=
    small_omega_tau_and_energy_bounds hτ hmem hmin hφ₁_c1 hφ₂_c1 hφ₁_per hφ₂_per
  have hpi_sq : Real.pi ^ 2 < 16 := by
    rw [sq]; exact (mul_lt_mul' Real.pi_lt_four.le Real.pi_lt_four Real.pi_pos.le
      (by norm_num)).trans_eq (by norm_num)
  have hG_zero := small_omega_algebraic_G_zero hA_nn hB_nn hG_nn hBG hpi_sq hsq_ineq
  have hderiv_zero : ∀ x : ℝ, deriv φ₁ x = 0 ∧ deriv φ₂ x = 0 := by
    have hsum_zero : ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv φ₁ x ^ 2 + deriv φ₂ x ^ 2) = 0 := by
      have hG' := hG_zero
      rw [hdv₁, hdv₂] at hG'
      have hmul := congrArg ((2 * Real.pi) * ·) hG'
      rw [mul_zero, ← mul_assoc, mul_one_div_cancel hLpos.ne', one_mul] at hmul
      exact hmul
    have hadd := intervalIntegral.integral_add
      (((hφ₁_c1.continuous_deriv le_rfl).pow 2).intervalIntegrable 0 (2 * Real.pi) :
        IntervalIntegrable _ volume _ _)
      (((hφ₂_c1.continuous_deriv le_rfl).pow 2).intervalIntegrable 0 (2 * Real.pi) :
        IntervalIntegrable _ volume _ _)
    change ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv φ₁ x ^ 2 + deriv φ₂ x ^ 2) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), deriv φ₁ x ^ 2) +
        ∫ x in (0 : ℝ)..(2 * Real.pi), deriv φ₂ x ^ 2 at hadd
    have h1_nn : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), deriv φ₁ x = 0 := fun x hx ↦ by
      by_contra hne
      have hp := intervalIntegral_sq_pos_of_ne hLpos (hφ₁_c1.continuous_deriv le_rfl) ⟨x, hx, hne⟩
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), deriv φ₂ t ^ 2 :=
        intervalIntegral.integral_nonneg hLpos.le fun t _ ↦ sq_nonneg (deriv φ₂ t)
      linarith
    have h2_nn : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), deriv φ₂ x = 0 := fun x hx ↦ by
      by_contra hne
      have hp := intervalIntegral_sq_pos_of_ne hLpos (hφ₂_c1.continuous_deriv le_rfl) ⟨x, hx, hne⟩
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), deriv φ₁ t ^ 2 :=
        intervalIntegral.integral_nonneg hLpos.le fun t _ ↦ sq_nonneg (deriv φ₁ t)
      linarith
    intro x
    obtain ⟨y₁, hy₁, hxy₁⟩ := (periodic_deriv_real hφ₁_per).exists_mem_Ico₀ hLpos x
    obtain ⟨y₂, hy₂, hxy₂⟩ := (periodic_deriv_real hφ₂_per).exists_mem_Ico₀ hLpos x
    exact ⟨hxy₁ ▸ h1_nn y₁ ⟨hy₁.1, hy₁.2.le⟩, hxy₂ ▸ h2_nn y₂ ⟨hy₂.1, hy₂.2.le⟩⟩
  have h1_const : ∀ x, φ₁ x = φ₁ 0 := fun x ↦
    is_const_of_deriv_eq_zero (hφ₁_c1.differentiable one_ne_zero) (fun t ↦ (hderiv_zero t).1) x 0
  have h2_const : ∀ x, φ₂ x = φ₂ 0 := fun x ↦
    is_const_of_deriv_eq_zero (hφ₂_c1.differentiable one_ne_zero) (fun t ↦ (hderiv_zero t).2) x 0
  exact ⟨fun x ↦ by
    rw [evalC_def, evalC_def]
    simp only [φ₁, φ₂] at h1_const h2_const
    rw [h1_const x, h2_const x], h1_const, h2_const⟩

end Papers.arxiv_2310_03467
