module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhiting Ma, Juntao Huang, Wen-An Yong,
"Uniform accuracy of implicit-explicit backward differentiation formulas (IMEX-BDF) for linear
hyperbolic relaxation systems", arXiv:2310.05342v1, https://arxiv.org/abs/2310.05342v1,
DOI: https://doi.org/10.1090/mcom/4111 (Mathematics of Computation). Original paper copyright
(c) 2025 Zhiting Ma, Juntao Huang, Wen-An Yong, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2310_05342.UniformAccuracy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Full Space-Time Spectral Accuracy and Physical Model Instantiations

Full space-time $\mathcal{O}(\Delta t^{2q} + N^{-4q})$ uniform-in-$\varepsilon$ $L^2$ error
estimates for Fourier-Galerkin initialized $\mathrm{IMEX\text{-}BDF}$ schemes ($1 \le q \le 4$),
together with a linearized Grad moment counterexample demonstrating necessity of the
Fourier-Galerkin initialization hypothesis and end-to-end joint non-vacuity instantiations on the
linearized Grad moment and transformed Broadwell systems under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_05342.imexBdf_uniform_accuracy_corollary`: full space-time uniform accuracy
  under Fourier-Galerkin initialization $U_N^i = \mathcal{P}_N U(\cdot, t_i)$ ($0 \le i < q$).
* `Papers.arxiv_2310_05342.imexBdfFourierInitTrajectory`,
  `Papers.arxiv_2310_05342.imexBdfFourierInitTrajectory_spec`,
  `Papers.arxiv_2310_05342.imexBdfFourierInitTrajectory_init`,
  `Papers.arxiv_2310_05342.imexBdfFourierInitTrajectory_uniform_accuracy`: canonical
  Fourier-Galerkin initialized trajectory and self-contained accuracy theorem.
* `Papers.arxiv_2310_05342.imexBdf_corollary_without_fourier_init_counterexample`: Grad
  counterexample showing the initialization hypothesis cannot be omitted.
* `Papers.arxiv_2310_05342.gradM5_type1_end_to_end_uniform_accuracy`,
  `Papers.arxiv_2310_05342.gradM5_end_to_end_uniform_accuracy`,
  `Papers.arxiv_2310_05342.broadwell_end_to_end_uniform_accuracy`: joint physical non-vacuity on
  the linearized Grad moment and transformed Broadwell systems.

## Source correspondence

* `arXiv:2310.05342v1`, Subsection `\label{subsec:uniform-accuracy}` (`main.tex` lines 963–1001):
  full space-time $\mathrm{IMEX\text{-}BDF}$ spectral accuracy corollary.
* `arXiv:2310.05342v1`, Section `\label{sec:numerical-tests}` (`main.tex` lines 1777–1986):
  Broadwell and linearized Grad $M = 5$ test systems.

## Formalization Notes

* In `arXiv:2310.05342v1`, the final corollary (`main.tex` lines 969–981) omits Fourier-Galerkin
  initialization $U_N^i = \mathcal{P}_N U(\cdot, t_i)$ ($0 \le i < q$) from its statement while
  using it in the proof (`main.tex` lines 986–989);
  `imexBdf_corollary_without_fourier_init_counterexample` refutes the uninitialized claim and
  `imexBdf_uniform_accuracy_corollary` states the initialization hypothesis explicitly.
-/

public section

open Matrix WithLp MeasureTheory Set intervalIntegral

namespace Papers.arxiv_2310_05342

local notation:max "Vec[" d "]" => EuclideanSpace ℝ (Fin d)
local notation:max "Field[" d "]" => ℝ → EuclideanSpace ℝ (Fin d)

/-! ### Full Space-Time Uniform Accuracy Corollary and Missing-Hypothesis Counterexample -/

section SpectralCorollary

private lemma timeDeriv_sub_fourierProj_eq {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    {U : ℝ → Field[n]} (hU : IsRelaxationPdeSol A Q ε U) (N : ℕ) (t x : ℝ) :
    timeDeriv (fun τ ↦ U τ - fourierProj N (U τ)) t x =
      timeDeriv U t x - fourierProj N (timeDeriv U t) x := by
  let U_tail : ℝ → Field[n] := fun τ ↦ U τ - fourierProj N (U τ)
  have hps_u := hU.isPeriodicSmooth t; have hps_dt := hU.timeDeriv.isPeriodicSmooth t
  have hpde_tail := ((isRelaxationPdeSol_iff A Q ε U_tail).mp (hU.sub_fourierProj N)).2.2 t x
  have hpde_u : timeDeriv U t + (fun y ↦ Matrix.toEuclideanLin A (deriv (U t) y)) =
      (1 / ε) • fun y ↦ Matrix.toEuclideanLin Q (U t y) :=
    funext (((isRelaxationPdeSol_iff A Q ε U).mp hU).2.2 t)
  have hproj := congrFun (congrArg (fourierProj N) hpde_u) x
  rw [fourierProj_add N hps_dt.continuous (hps_u.deriv.toEuclideanLin A).continuous,
    Pi.add_apply, fourierProj_toEuclideanLin N A hps_u.deriv.continuous,
    ← deriv_fourierProj N hps_u, fourierProj_smul, Pi.smul_apply,
    fourierProj_toEuclideanLin N Q hps_u.continuous] at hproj
  have hderiv_tail : deriv (U_tail t) x = deriv (U t) x - deriv (fourierProj N (U t)) x :=
    deriv_sub (hps_u.differentiable x)
      ((isTrigPoly_fourierProj N (U t)).isPeriodicSmooth.differentiable x)
  have hu_pt := congrFun hpde_u x
  simp only [Pi.add_apply, Pi.smul_apply] at hu_pt
  have hsub := congrArg₂ (· - ·) hu_pt hproj
  dsimp only [U_tail] at hpde_tail hderiv_tail ⊢
  rw [hderiv_tail, map_sub, Pi.sub_apply, map_sub, smul_sub] at hpde_tail
  have hvec : (timeDeriv (fun τ ↦ U τ - fourierProj N (U τ)) t x) -
      (timeDeriv U t x - fourierProj N (timeDeriv U t) x) =
      (timeDeriv (fun τ ↦ U τ - fourierProj N (U τ)) t x +
        (Matrix.toEuclideanLin A (deriv (U t) x) -
          Matrix.toEuclideanLin A (deriv (fourierProj N (U t)) x))) -
      ((timeDeriv U t x + Matrix.toEuclideanLin A (deriv (U t) x)) -
        (fourierProj N (timeDeriv U t) x +
          Matrix.toEuclideanLin A (deriv (fourierProj N (U t)) x))) := by abel
  rw [hpde_tail, hsub, sub_self] at hvec
  exact sub_eq_zero.mp hvec

/-- Full space-time uniform accuracy of the $q$-step $\mathrm{IMEX\text{-}BDF}$ Fourier-Galerkin
scheme ($1 \le q \le 4$) initialized by the Fourier projection
$U_N^i = \mathcal{P}_N U(\cdot, t_i)$ for $0 \le i < q$. -/
theorem imexBdf_uniform_accuracy_corollary {n r q : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    {c_CFL T C₀ C₁ : ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂)
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (hcfl : 0 < c_CFL) (hT : 0 ≤ T)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ C > 0, ∀ {ε T₀ dt : ℝ} {N : ℕ}
      {U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {U_N : ℕ → ℝ → EuclideanSpace ℝ (Fin n)},
      0 < ε → 0 ≤ T₀ → T₀ ≤ T → 0 < dt → 0 < N → dt ≤ c_CFL / (N : ℝ) ^ 2 →
      IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U →
      IsAdmissibleInitialData hr_pos ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp h).2.2.1
        h.posDef_neg_mul q C₀ ε T₀ U →
      periodicSobolevNorm (2 * q + 1) (U T₀) +
        periodicSobolevNorm (2 * q) (timeDeriv U T₀) ≤ C₁ →
      IsImexBdfSpectralSol q N dt ε A (lowerRightBlock hr_le S_hat) U_N →
      (∀ i : Fin q, U_N i.1 = fourierProj N (U (T₀ + (i.1 : ℝ) * dt))) →
      ∀ m : ℕ, T₀ + (m : ℝ) * dt ≤ T →
        periodicL2Norm (U (T₀ + (m : ℝ) * dt) - U_N m) ^ 2 ≤
          C * (dt ^ (2 * q) + 1 / (N : ℝ) ^ (4 * q)) := by
  obtain ⟨C_acc, hCa_pos, hAcc⟩ := imexBdf_uniform_accuracy h hq1 hq4 hcfl hT hC₀
  obtain ⟨C_r1, hCr1_pos, hReg1⟩ := relaxation_pde_regularity_hs h (2 * q + 1)
  obtain ⟨C_r2, hCr2_pos, hReg2⟩ := relaxation_pde_regularity_hs h (2 * q)
  have hS := ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp h).1
  set normSinv := ‖(Matrix.toEuclideanLin S_hat⁻¹).toContinuousLinearMap‖
  set normA := ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖
  let K_u : ℝ := C_r1 * C₁ ^ 2
  let K_w_small : ℝ := 2 * normSinv ^ 2 * (C_r2 * C₁ ^ 2 + normA ^ 2 * K_u)
  let K_w : ℝ := (1 + c_CFL) * max K_w_small K_u
  let K_init : ℝ := (q : ℝ) * (K_u + K_w)
  let C_cor : ℝ := C_acc * max 1 K_init + 1
  have hKu_nn : 0 ≤ K_u := by dsimp [K_u]; positivity
  have hKw_nn : 0 ≤ K_w :=
    mul_nonneg (by positivity) (le_trans (by dsimp [K_w_small]; positivity) (le_max_left _ _))
  refine ⟨C_cor, by positivity,
    fun {ε T₀ dt N U U_N} hε hT₀ hT₀T hdt hN hCFL hU hAdm hT₀_reg hUN hInit m hmT ↦ ?_⟩
  have hMain := hAcc hε hT₀ hT₀T hdt hN hCFL hU hAdm hUN m hmT
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hdt_le_cfl : dt ≤ c_CFL := hCFL.trans (div_le_self hcfl.le (one_le_pow₀ hN1))
  have hU_T₀_le : periodicSobolevNorm (2 * q + 1) (U T₀) ≤ C₁ :=
    by linarith [periodicSobolevNorm_nonneg (2 * q) (timeDeriv U T₀)]
  have hUt_T₀_le : periodicSobolevNorm (2 * q) (timeDeriv U T₀) ≤ C₁ :=
    by linarith [periodicSobolevNorm_nonneg (2 * q + 1) (U T₀)]
  let U_tail : ℝ → Field[n] := fun t ↦ U t - fourierProj N (U t)
  have hInit_bound : imexBdfInitError hr_le q T₀ dt ε U U_N ≤
      K_init * (1 / (N : ℝ) ^ (4 * q)) := by
    rw [imexBdfInitError_apply]
    have hterm (i : Fin q) :
        periodicL2Norm (fun x ↦ equilPart hr_le (U (T₀ + (i.1 : ℝ) * dt) x - U_N i.1 x)) ^ 2 +
          (1 + dt / ε) * periodicL2Norm
            (fun x ↦ stiffPart hr_le (U (T₀ + (i.1 : ℝ) * dt) x - U_N i.1 x)) ^ 2 ≤
          (K_u + K_w) * (1 / (N : ℝ) ^ (4 * q)) := by
      set τ_i := (i.1 : ℝ) * dt; set t_i := T₀ + τ_i
      have hτ_nn : 0 ≤ τ_i := mul_nonneg (Nat.cast_nonneg _) hdt.le
      have hU_ti : periodicSobolevNorm (2 * q + 1) (U t_i) ^ 2 ≤ K_u := by
        have hp := hReg1 hε (hU.time_shift T₀) hτ_nn; simp only [zero_add] at hp
        rw [show τ_i + T₀ = t_i by dsimp [t_i]; ring] at hp
        exact hp.trans (mul_le_mul_of_nonneg_left
          (sq_le_sq₀ (periodicSobolevNorm_nonneg _ _) hC₁ |>.mpr hU_T₀_le) hCr1_pos.le)
      have hUt_ti : periodicSobolevNorm (2 * q) (timeDeriv U t_i) ^ 2 ≤ C_r2 * C₁ ^ 2 := by
        have hp := hReg2 hε (hU.timeDeriv.time_shift T₀) hτ_nn; simp only [zero_add] at hp
        rw [show τ_i + T₀ = t_i by dsimp [t_i]; ring] at hp
        exact hp.trans (mul_le_mul_of_nonneg_left
          (sq_le_sq₀ (periodicSobolevNorm_nonneg _ _) hC₁ |>.mpr hUt_T₀_le) hCr2_pos.le)
      have hps_ti := hU.isPeriodicSmooth t_i
      have htail_cont : Continuous (U_tail t_i) :=
        hps_ti.continuous.sub (isTrigPoly_fourierProj N _).continuous
      have hpow_le : 1 / (N : ℝ) ^ (2 * (2 * q + 1)) ≤ 1 / (N : ℝ) ^ (4 * q) :=
        one_div_le_one_div_of_le (pow_pos (Nat.cast_pos.mpr hN) (4 * q))
          (pow_le_pow_right₀ hN1 (by omega))
      have hUtail_L2 : periodicL2Norm (U_tail t_i) ^ 2 ≤ K_u * (1 / (N : ℝ) ^ (4 * q)) := by
        have h1 := periodicL2Norm_sub_fourierProj_sq_le_sobolev (s := 2 * q + 1) hN hps_ti
        calc
          periodicL2Norm (U_tail t_i) ^ 2
              ≤ 1 / (N : ℝ) ^ (2 * (2 * q + 1)) *
                  periodicSobolevNorm (2 * q + 1) (U t_i) ^ 2 := h1
          _ ≤ (1 / (N : ℝ) ^ (4 * q)) * K_u :=
                mul_le_mul hpow_le hU_ti (sq_nonneg _) (by positivity)
          _ = K_u * (1 / (N : ℝ) ^ (4 * q)) := by ring
      have hsp_u := periodicL2Norm_sq_eq_equilPart_add_stiffPart hr_le htail_cont
      have hEquil_le :
          periodicL2Norm (fun x ↦ equilPart hr_le (U t_i x - U_N i.1 x)) ^ 2 ≤
            K_u * (1 / (N : ℝ) ^ (4 * q)) := by
        rw [show (fun x ↦ equilPart hr_le (U t_i x - U_N i.1 x)) =
          fun x ↦ equilPart hr_le (U_tail t_i x) by ext x; rw [hInit i]; rfl]
        linarith [sq_nonneg (periodicL2Norm (fun x ↦ stiffPart hr_le (U_tail t_i x)))]
      rw [show (fun x ↦ stiffPart hr_le (U t_i x - U_N i.1 x)) =
        fun x ↦ stiffPart hr_le (U_tail t_i x) by ext x; rw [hInit i]; rfl]
      have hStiff_term :
          (1 + dt / ε) * periodicL2Norm (fun x ↦ stiffPart hr_le (U_tail t_i x)) ^ 2 ≤
            K_w * (1 / (N : ℝ) ^ (4 * q)) := by
        by_cases hε1 : ε ≤ 1
        · have hinv := periodicL2Norm_stiffPart_sq_le_of_isRelaxationPdeSol hr_le hS hε.ne'
            (hU.sub_fourierProj N) t_i
          have hdt_tail_eq : timeDeriv U_tail t_i =
              timeDeriv U t_i - fourierProj N (timeDeriv U t_i) :=
            funext (timeDeriv_sub_fourierProj_eq hU N t_i)
          have hdt_ps := hU.timeDeriv.isPeriodicSmooth t_i
          have hdt_stiff_le :
              periodicL2Norm (fun x ↦ stiffPart hr_le (timeDeriv U_tail t_i x)) ^ 2 ≤
                (C_r2 * C₁ ^ 2) * (1 / (N : ℝ) ^ (4 * q)) := by
            have hsp := periodicL2Norm_sq_eq_equilPart_add_stiffPart hr_le
              (hdt_tail_eq ▸ hdt_ps.continuous.sub (isTrigPoly_fourierProj N _).continuous)
            have hproj := periodicL2Norm_sub_fourierProj_sq_le_sobolev (s := 2 * q) hN hdt_ps
            rw [show 2 * (2 * q) = 4 * q by omega, ← hdt_tail_eq] at hproj
            have h1 : periodicL2Norm (timeDeriv U_tail t_i) ^ 2 ≤
                (C_r2 * C₁ ^ 2) * (1 / (N : ℝ) ^ (4 * q)) :=
              hproj.trans ((mul_le_mul_of_nonneg_left hUt_ti (by positivity)).trans_eq (by ring))
            linarith [sq_nonneg (periodicL2Norm (fun x ↦ equilPart hr_le (timeDeriv U_tail t_i x)))]
          have hdx_tail_eq : deriv (U_tail t_i) =
              deriv (U t_i) - fourierProj N (deriv (U t_i)) :=
            funext fun x ↦ by
              dsimp [U_tail]
              rw [deriv_sub (hps_ti.differentiable x)
                ((isTrigPoly_fourierProj N (U t_i)).isPeriodicSmooth.differentiable x),
                deriv_fourierProj N hps_ti]
          have hdx_tail_le :
              periodicL2Norm (deriv (U_tail t_i)) ^ 2 ≤ K_u * (1 / (N : ℝ) ^ (4 * q)) := by
            have hproj := periodicL2Norm_sub_fourierProj_sq_le_sobolev (s := 2 * q) hN hps_ti.deriv
            rw [show 2 * (2 * q) = 4 * q by omega, ← hdx_tail_eq] at hproj
            have hsob_d : periodicSobolevNorm (2 * q) (deriv (U t_i)) ^ 2 ≤ K_u :=
              (sq_le_sq₀ (periodicSobolevNorm_nonneg _ _) (periodicSobolevNorm_nonneg _ _) |>.mpr
                (periodicSobolevNorm_deriv_le (2 * q) (U t_i))).trans hU_ti
            exact hproj.trans
              ((mul_le_mul_of_nonneg_left hsob_d (by positivity)).trans_eq (by ring))
          have hW_eps :
              periodicL2Norm (fun x ↦ stiffPart hr_le (U_tail t_i x)) ^ 2 ≤
                ε ^ 2 * (K_w_small * (1 / (N : ℝ) ^ (4 * q))) := by
            calc
              periodicL2Norm (fun x ↦ stiffPart hr_le (U_tail t_i x)) ^ 2
                  ≤ 2 * normSinv ^ 2 * ε ^ 2 *
                      ((C_r2 * C₁ ^ 2) * (1 / (N : ℝ) ^ (4 * q)) +
                        normA ^ 2 * (K_u * (1 / (N : ℝ) ^ (4 * q)))) :=
                    hinv.trans (mul_le_mul_of_nonneg_left
                      (add_le_add hdt_stiff_le
                        (mul_le_mul_of_nonneg_left hdx_tail_le (sq_nonneg normA))) (by positivity))
              _ = ε ^ 2 * (K_w_small * (1 / (N : ℝ) ^ (4 * q))) := by dsimp [K_w_small]; ring
          have hfac_eq : (1 + dt / ε) * ε ^ 2 = ε ^ 2 + ε * dt := by field_simp [hε.ne']
          have hfac_le : (1 + dt / ε) * ε ^ 2 ≤ 1 + c_CFL := by rw [hfac_eq]; nlinarith
          calc
            (1 + dt / ε) * periodicL2Norm (fun x ↦ stiffPart hr_le (U_tail t_i x)) ^ 2
                ≤ ((1 + dt / ε) * ε ^ 2) * (K_w_small * (1 / (N : ℝ) ^ (4 * q))) := by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hW_eps (by positivity)
            _ ≤ (1 + c_CFL) * (max K_w_small K_u * (1 / (N : ℝ) ^ (4 * q))) :=
                  mul_le_mul hfac_le
                    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
                    (mul_nonneg (by dsimp [K_w_small]; positivity) (by positivity)) (by positivity)
            _ = K_w * (1 / (N : ℝ) ^ (4 * q)) := by dsimp [K_w]; ring
        · have h1_lt : 1 < ε := lt_of_not_ge hε1
          have hdiv_le : dt / ε ≤ c_CFL := by
            linarith [div_le_div_of_nonneg_left hdt.le zero_lt_one h1_lt.le]
          have hW_u : periodicL2Norm (fun x ↦ stiffPart hr_le (U_tail t_i x)) ^ 2 ≤
              K_u * (1 / (N : ℝ) ^ (4 * q)) :=
            by linarith [sq_nonneg (periodicL2Norm (fun x ↦ equilPart hr_le (U_tail t_i x)))]
          calc
            (1 + dt / ε) * periodicL2Norm (fun x ↦ stiffPart hr_le (U_tail t_i x)) ^ 2
                ≤ (1 + c_CFL) * (max K_w_small K_u * (1 / (N : ℝ) ^ (4 * q))) :=
                  mul_le_mul (by linarith)
                    (hW_u.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
                    (sq_nonneg _) (by positivity)
            _ = K_w * (1 / (N : ℝ) ^ (4 * q)) := by dsimp [K_w]; ring
      linarith [hEquil_le, hStiff_term]
    calc
      ∑ i : Fin q,
          (periodicL2Norm (fun x ↦ equilPart hr_le (U (T₀ + (i.1 : ℝ) * dt) x - U_N i.1 x)) ^ 2 +
            (1 + dt / ε) * periodicL2Norm
              (fun x ↦ stiffPart hr_le (U (T₀ + (i.1 : ℝ) * dt) x - U_N i.1 x)) ^ 2)
          ≤ ∑ _i : Fin q, (K_u + K_w) * (1 / (N : ℝ) ^ (4 * q)) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = K_init * (1 / (N : ℝ) ^ (4 * q)) := by simp [Finset.sum_const, K_init, mul_assoc]
  have h1_le : (1 : ℝ) ≤ max 1 K_init := le_max_left _ _
  have hK_le : K_init ≤ max 1 K_init := le_max_right _ _
  have hN4_nn : 0 ≤ 1 / (N : ℝ) ^ (4 * q) := by positivity
  have hdt2q_nn : 0 ≤ dt ^ (2 * q) := pow_nonneg hdt.le (2 * q)
  calc
    periodicL2Norm (U (T₀ + (m : ℝ) * dt) - U_N m) ^ 2
        ≤ C_acc * (dt ^ (2 * q) + K_init * (1 / (N : ℝ) ^ (4 * q))) :=
          hMain.trans (by gcongr)
    _ ≤ C_acc * (max 1 K_init * dt ^ (2 * q) + max 1 K_init * (1 / (N : ℝ) ^ (4 * q))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (by simpa using mul_le_mul_of_nonneg_right h1_le hdt2q_nn)
              (mul_le_mul_of_nonneg_right hK_le hN4_nn)) hCa_pos.le
    _ = (C_acc * max 1 K_init) * (dt ^ (2 * q) + 1 / (N : ℝ) ^ (4 * q)) := by ring
    _ ≤ C_cor * (dt ^ (2 * q) + 1 / (N : ℝ) ^ (4 * q)) :=
          mul_le_mul_of_nonneg_right (by dsimp [C_cor]; linarith) (add_nonneg hdt2q_nn hN4_nn)

/-- Canonical global-in-step $\mathrm{IMEX\text{-}BDF}$ Fourier-Galerkin trajectory initialized on
levels $0 \le i < q$ by the spatial Fourier projection $\mathcal{P}_N U(T_0 + i \Delta t)$. -/
noncomputable def imexBdfFourierInitTrajectory {n r q : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂)
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (N : ℕ) (T₀ : ℝ) {dt ε : ℝ} (hdt : 0 ≤ dt) (hε : 0 < ε)
    (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) : ℕ → ℝ → EuclideanSpace ℝ (Fin n) :=
  imexBdfTrajectory h hq1 hq4 hdt hε
    (U₀ := fun i : Fin q ↦ fourierProj N (U (T₀ + (i.1 : ℝ) * dt)))
    (fun _ ↦ isTrigPoly_fourierProj N _)

theorem imexBdfFourierInitTrajectory_def {n r q : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂)
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (N : ℕ) (T₀ : ℝ) {dt ε : ℝ} (hdt : 0 ≤ dt) (hε : 0 < ε)
    (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) :
    imexBdfFourierInitTrajectory h hq1 hq4 N T₀ hdt hε U =
      imexBdfTrajectory h hq1 hq4 hdt hε
        (U₀ := fun i : Fin q ↦ fourierProj N (U (T₀ + (i.1 : ℝ) * dt)))
        (fun _ ↦ isTrigPoly_fourierProj N _) := by rfl

/-- `imexBdfFourierInitTrajectory` solves the $\mathrm{IMEX\text{-}BDF}$ Fourier-Galerkin
scheme. -/
theorem imexBdfFourierInitTrajectory_spec {n r q : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂)
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (N : ℕ) (T₀ : ℝ) {dt ε : ℝ} (hdt : 0 ≤ dt) (hε : 0 < ε)
    (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsImexBdfSpectralSol q N dt ε A (lowerRightBlock hr_le S_hat)
      (imexBdfFourierInitTrajectory h hq1 hq4 N T₀ hdt hε U) :=
  imexBdfTrajectory_spec h hq1 hq4 hdt hε _

/-- On the first $q$ levels, `imexBdfFourierInitTrajectory` equals $\mathcal{P}_N U(T_0 + i dt)$.
-/
@[simp, grind =]
theorem imexBdfFourierInitTrajectory_init {n r q : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂)
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (N : ℕ) (T₀ : ℝ) {dt ε : ℝ} (hdt : 0 ≤ dt) (hε : 0 < ε)
    (U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin q) :
    imexBdfFourierInitTrajectory h hq1 hq4 N T₀ hdt hε U i.1 =
      fourierProj N (U (T₀ + (i.1 : ℝ) * dt)) :=
  imexBdfTrajectory_init h hq1 hq4 hdt hε _ i

/-- Self-contained uniform space-time accuracy of `imexBdfFourierInitTrajectory` without external
numerical trajectory or initialization binders. -/
theorem imexBdfFourierInitTrajectory_uniform_accuracy {n r q : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    {c_CFL T C₀ C₁ : ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂)
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (hcfl : 0 < c_CFL) (hT : 0 ≤ T)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ C > 0, ∀ {ε T₀ dt : ℝ} {N : ℕ} {U : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
      (hε : 0 < ε) (_hT₀ : 0 ≤ T₀) (_hT₀T : T₀ ≤ T) (hdt : 0 < dt),
      0 < N → dt ≤ c_CFL / (N : ℝ) ^ 2 →
      IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U →
      IsAdmissibleInitialData hr_pos ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp h).2.2.1
        h.posDef_neg_mul q C₀ ε T₀ U →
      periodicSobolevNorm (2 * q + 1) (U T₀) +
        periodicSobolevNorm (2 * q) (timeDeriv U T₀) ≤ C₁ →
      ∀ m : ℕ, T₀ + (m : ℝ) * dt ≤ T →
        periodicL2Norm
          (U (T₀ + (m : ℝ) * dt) -
            imexBdfFourierInitTrajectory h hq1 hq4 N T₀ hdt.le hε U m) ^ 2 ≤
          C * (dt ^ (2 * q) + 1 / (N : ℝ) ^ (4 * q)) := by
  obtain ⟨C, hC_pos, hCor⟩ := imexBdf_uniform_accuracy_corollary h hq1 hq4 hcfl hT hC₀ hC₁
  exact ⟨C, hC_pos, fun hε hT₀ hT₀T hdt hN hCFL hU hAdm hReg ↦
    hCor hε hT₀ hT₀T hdt hN hCFL hU hAdm hReg
      (imexBdfFourierInitTrajectory_spec h hq1 hq4 _ _ hdt.le hε _)
      (imexBdfFourierInitTrajectory_init h hq1 hq4 _ _ hdt.le hε _)⟩

private lemma one_le_periodicL2Norm_gradM5Init_sq :
    (1 : ℝ) ≤ periodicL2Norm gradM5Init ^ 2 := by
  rw [periodicL2Norm_sq, periodicL2Inner_def]
  have hpt (x : ℝ) : (1 : ℝ) ≤ inner ℝ (gradM5Init x) (gradM5Init x) := by
    rw [PiLp.inner_apply]
    have hnn (i : Fin 6) : 0 ≤ inner ℝ ((gradM5Init x).ofLp i) ((gradM5Init x).ofLp i) :=
      real_inner_self_nonneg
    have h2 : inner ℝ ((gradM5Init x).ofLp 2) ((gradM5Init x).ofLp 2) = 1 := by
      simp [gradM5Init_def]
    have hs := Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ (2 : Fin 6))
    linarith
  have hint := intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (continuous_const.intervalIntegrable (μ := volume) _ _)
    ((isTrigPoly_gradM5Init.continuous.inner isTrigPoly_gradM5Init.continuous).intervalIntegrable
      (μ := volume) _ _) (fun x _ ↦ hpt x)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hint
  have hmul := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Real.two_pi_pos.le)
  rwa [inv_mul_cancel₀ Real.two_pi_pos.ne'] at hmul

/-- On the $6 \times 6$ linearized Grad moment system ($M = 5$, stiff rank $r = 3$), omitting the
Fourier-Galerkin initialization hypothesis $U_N^i = \mathcal{P}_N U(\cdot, t_i)$ from
`imexBdf_uniform_accuracy_corollary` renders the statement false for every $1 \le q \le 4$: the
exact solution from `gradM5Init` paired with the identically zero scheme trajectory $U_N \equiv 0$
satisfies all remaining hypotheses yet violates $\|U(t_m) - U_N^m\|^2 \le C (\Delta t^{2q} +
N^{-4q})$ for every $C > 0$. -/
theorem imexBdf_corollary_without_fourier_init_counterexample {q : ℕ}
    (hq1 : 1 ≤ q) (_hq4 : q ≤ 4) :
    let hCan := gradM5_isCanonicalRelaxation
    ∃ (U : ℝ → ℝ → EuclideanSpace ℝ (Fin 6)) (C₀ C₁ : ℝ),
      0 ≤ C₀ ∧ 0 ≤ C₁ ∧ U 0 = gradM5Init ∧
      IsRelaxationPdeSol gradM5A (lowerRightBlock (by decide : 3 ≤ 6) (-1)) 1 U ∧
      IsAdmissibleInitialData (by decide : 0 < 3)
        ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp hCan).2.2.1
        hCan.posDef_neg_mul q C₀ 1 0 U ∧
      periodicSobolevNorm (2 * q + 1) (U 0) +
        periodicSobolevNorm (2 * q) (timeDeriv U 0) ≤ C₁ ∧
      (∀ (N : ℕ) (dt : ℝ),
        IsImexBdfSpectralSol q N dt 1 gradM5A (lowerRightBlock (by decide : 3 ≤ 6) (-1)) 0) ∧
      ¬ ∃ C > 0, ∀ {N : ℕ} {dt : ℝ},
        0 < N → 0 < dt → dt ≤ (1 : ℝ) / (N : ℝ) ^ 2 →
        ∀ m : ℕ, (0 : ℝ) + (m : ℝ) * dt ≤ (1 : ℝ) →
          periodicL2Norm (U ((0 : ℝ) + (m : ℝ) * dt) -
            (0 : ℕ → ℝ → EuclideanSpace ℝ (Fin 6)) m) ^ 2 ≤
            C * (dt ^ (2 * q) + 1 / (N : ℝ) ^ (4 * q)) := by
  intro hCan
  obtain ⟨U, hU_sol, hU0⟩ := exists_relaxationPdeSol_of_isTrigPoly
    gradM5A (lowerRightBlock (by decide : 3 ≤ 6) (-1)) 1 isTrigPoly_gradM5Init
  let C₀ : ℝ := periodicSobolevNorm 1 (mixedSpaceTimeDeriv (q + 1) 0 U 0) +
    periodicSobolevNorm 2 (mixedSpaceTimeDeriv q 0 U 0)
  let C₁ : ℝ := periodicSobolevNorm (2 * q + 1) (U 0) + periodicSobolevNorm (2 * q) (timeDeriv U 0)
  have hC₀_nn : 0 ≤ C₀ := add_nonneg (periodicSobolevNorm_nonneg _ _)
    (periodicSobolevNorm_nonneg _ _)
  have hC₁_nn : 0 ≤ C₁ := add_nonneg (periodicSobolevNorm_nonneg _ _)
    (periodicSobolevNorm_nonneg _ _)
  have hZeroSol (N : ℕ) (dt : ℝ) :
      IsImexBdfSpectralSol q N dt 1 gradM5A (lowerRightBlock (by decide : 3 ≤ 6) (-1)) 0 := by
    rw [isImexBdfSpectralSol_iff]
    exact ⟨fun _ ↦ isTrigPoly_zero N, fun m x ↦ by simp⟩
  refine ⟨U, C₀, C₁, hC₀_nn, hC₁_nn, hU0, hU_sol,
    (isAdmissibleInitialData_iff _ _ _ _ _ _ _ _).mpr
      (Or.inl ((isType1InitialData_iff _ _ _ _).mpr ⟨le_rfl, le_rfl⟩)),
    le_rfl, hZeroSol, ?_⟩
  rintro ⟨C, hC_pos, hEst⟩
  let N : ℕ := Nat.ceil (2 * C) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  let dt : ℝ := 1 / (N : ℝ) ^ 2
  have hdt_pos : 0 < dt := by dsimp [dt]; positivity
  have hApp := hEst (N := N) (dt := dt) hN_pos hdt_pos le_rfl 0 (by norm_num)
  simp only [Nat.cast_zero, zero_mul, add_zero, Pi.zero_apply, sub_zero, hU0] at hApp
  have hdt_pow : dt ^ (2 * q) = 1 / (N : ℝ) ^ (4 * q) := by
    dsimp [dt]; rw [_root_.one_div_pow, ← pow_mul, show 2 * (2 * q) = 4 * q by omega]
  rw [hdt_pow] at hApp
  have hN_gt : 2 * C < (N : ℝ) := by
    have hc : 2 * C ≤ (Nat.ceil (2 * C) : ℝ) := Nat.le_ceil (2 * C)
    dsimp [N]; push_cast; linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_pos
  have hN_pow_ge : (N : ℝ) ≤ (N : ℝ) ^ (4 * q) := by
    simpa using pow_le_pow_right₀ hN1 (by omega : 1 ≤ 4 * q)
  have hN4_pos : 0 < (N : ℝ) ^ (4 * q) := pow_pos (Nat.cast_pos.mpr hN_pos) (4 * q)
  have hrhs_lt : C * (1 / (N : ℝ) ^ (4 * q) + 1 / (N : ℝ) ^ (4 * q)) < 1 := by
    rw [show C * (1 / (N : ℝ) ^ (4 * q) + 1 / (N : ℝ) ^ (4 * q)) =
      2 * C / (N : ℝ) ^ (4 * q) by ring, div_lt_one hN4_pos]
    linarith
  linarith [one_le_periodicL2Norm_gradM5Init_sq, hApp, hrhs_lt]

end SpectralCorollary

/-! ### End-to-End Physical Model Non-Vacuity -/

section PhysicalNonVacuity

private lemma eps_mul_log_inv_le_two_sqrt {ε : ℝ} (hε : 0 < ε) :
    ε * Real.log (1 / ε) ≤ 2 * Real.sqrt ε := by
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hinv_pos : 0 < (Real.sqrt ε)⁻¹ := inv_pos.mpr hsq_pos
  have hlog_eq : Real.log (1 / ε) = 2 * Real.log (Real.sqrt ε)⁻¹ := by
    have hpow : ((Real.sqrt ε)⁻¹) ^ 2 = 1 / ε := by rw [inv_pow, Real.sq_sqrt hε.le, one_div]
    rw [← hpow, Real.log_pow]; ring
  have hlog_le := Real.log_le_sub_one_of_pos hinv_pos
  have h1 : ε * Real.log (1 / ε) ≤ 2 * ε * (Real.sqrt ε)⁻¹ := by
    rw [hlog_eq]
    have hm := mul_le_mul_of_nonneg_left (by linarith : Real.log (Real.sqrt ε)⁻¹ ≤ (Real.sqrt ε)⁻¹)
      (by positivity : 0 ≤ 2 * ε)
    linarith
  have hsq_mul : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  have h2 : 2 * ε * (Real.sqrt ε)⁻¹ = 2 * Real.sqrt ε :=
    calc
      2 * ε * (Real.sqrt ε)⁻¹ = 2 * (Real.sqrt ε * Real.sqrt ε) * (Real.sqrt ε)⁻¹ := by
        rw [hsq_mul]
      _ = 2 * Real.sqrt ε := by field_simp [hsq_pos.ne']
  linarith

private lemma iteratedDeriv_timeDeriv_eq_mixed {d : ℕ} (j : ℕ) (U : ℝ → Field[d]) (t : ℝ) :
    iteratedDeriv j (timeDeriv U t) = mixedSpaceTimeDeriv 1 j U t := by
  induction j with
  | zero => rw [iteratedDeriv_zero, mixedSpaceTimeDeriv_one_zero]
  | succ j ih => rw [iteratedDeriv_succ, ih, ← mixedSpaceTimeDeriv_succ_right]

private lemma trigPoly_type2_regularity_data {n r q N₀ : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    {u₀ : Field[n]} {T : ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂)
    (hq1 : 1 ≤ q) (hT : 0 < T) (hu₀ : IsTrigPoly N₀ u₀) (hu₀_ne : u₀ ≠ 0) :
    let δ₀ := dampingConst hr_pos ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp h).2.2.1
      h.posDef_neg_mul
    (∃ ε_star > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_star →
      ∃ T₀ : ℝ, 0 ≤ T₀ ∧ T₀ ≤ T / 2 ∧
        2 * δ₀⁻¹ * ((2 * q + 1 : ℕ) : ℝ) * ε * Real.log (1 / ε) ≤ T₀) ∧
    ∃ C₀ ≥ 0, ∃ C₁ ≥ 0, ∀ {ε : ℝ}, 0 < ε →
      ∃ U : ℝ → ℝ → EuclideanSpace ℝ (Fin n),
        U ≠ 0 ∧ U 0 = u₀ ∧
        IsRelaxationPdeSol A (lowerRightBlock hr_le S_hat) ε U ∧
        ∀ {T₀ : ℝ}, 0 ≤ T₀ → T₀ ≤ T →
          2 * δ₀⁻¹ * ((2 * q + 1 : ℕ) : ℝ) * ε * Real.log (1 / ε) ≤ T₀ →
          IsType2InitialData hr_pos ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp h).2.2.1
            h.posDef_neg_mul q C₀ ε T₀ U ∧
          periodicSobolevNorm (2 * q + 1) (U T₀) +
            periodicSobolevNorm (2 * q) (timeDeriv U T₀) ≤ C₁ := by
  intro δ₀
  have hδ_pos : 0 < δ₀ := dampingConst_pos hr_pos _ _
  have hWindow : ∃ ε_star > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_star →
      ∃ T₀ : ℝ, 0 ≤ T₀ ∧ T₀ ≤ T / 2 ∧
        2 * δ₀⁻¹ * ((2 * q + 1 : ℕ) : ℝ) * ε * Real.log (1 / ε) ≤ T₀ := by
    let K_lay : ℝ := 4 * δ₀⁻¹ * ((2 * q + 1 : ℕ) : ℝ)
    have hK_pos : 0 < K_lay := by dsimp [K_lay]; positivity
    let ε_star : ℝ := ((T / 2) / K_lay) ^ 2
    refine ⟨ε_star, by dsimp [ε_star]; positivity, fun {ε} hε hε_le ↦ ?_⟩
    let T₀ : ℝ := max 0 (2 * δ₀⁻¹ * ((2 * q + 1 : ℕ) : ℝ) * ε * Real.log (1 / ε))
    refine ⟨T₀, le_max_left _ _, max_le (by positivity) ?_, le_max_right _ _⟩
    have hsq_le : Real.sqrt ε ≤ (T / 2) / K_lay := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (T / 2) / K_lay)]; exact Real.sqrt_le_sqrt hε_le
    calc
      2 * δ₀⁻¹ * ((2 * q + 1 : ℕ) : ℝ) * ε * Real.log (1 / ε)
          ≤ (2 * δ₀⁻¹ * ((2 * q + 1 : ℕ) : ℝ)) * (2 * Real.sqrt ε) := by
            rw [mul_assoc (2 * δ₀⁻¹ * ((2 * q + 1 : ℕ) : ℝ)) ε]
            exact mul_le_mul_of_nonneg_left (eps_mul_log_inv_le_two_sqrt hε) (by positivity)
      _ = K_lay * Real.sqrt ε := by dsimp [K_lay]; ring
      _ ≤ K_lay * ((T / 2) / K_lay) := mul_le_mul_of_nonneg_left hsq_le hK_pos.le
      _ = T / 2 := mul_div_cancel₀ _ hK_pos.ne'
  let C₀ : ℝ := periodicSobolevNorm (q + 2) u₀
  have hC₀_nn : 0 ≤ C₀ := periodicSobolevNorm_nonneg _ _
  obtain ⟨C_hs, hChs_pos, hHs⟩ := relaxation_pde_regularity_hs h (2 * q + 1)
  obtain ⟨C_mix, hCmix_pos, hMix⟩ := relaxation_pde_regularity_mixed h (2 * q + 1)
  let S_u₀ : ℝ := periodicSobolevNorm (2 * q + 1) u₀
  let C₁ : ℝ := (Real.sqrt C_hs + Real.sqrt (((2 * q + 1 : ℕ) : ℝ) * C_mix)) * S_u₀
  have hC₁_nn : 0 ≤ C₁ :=
    mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (periodicSobolevNorm_nonneg _ _)
  refine ⟨hWindow, C₀, hC₀_nn, C₁, hC₁_nn, fun {ε} hε ↦ ?_⟩
  obtain ⟨U, hU_sol, hU0⟩ :=
    exists_relaxationPdeSol_of_isTrigPoly A (lowerRightBlock hr_le S_hat) ε hu₀
  refine ⟨U, fun h0 ↦ hu₀_ne (by rw [← hU0, h0]; rfl), hU0, hU_sol,
    fun {T₀} hT₀_nn _hT₀_le hLay2q ↦ ?_⟩
  have hT2 : IsType2InitialData hr_pos ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp h).2.2.1
      h.posDef_neg_mul q C₀ ε T₀ U := by
    rw [isType2InitialData_iff]; refine ⟨hT₀_nn, ?_, by rw [hU0]⟩
    by_cases hlog : 0 ≤ Real.log (1 / ε)
    · have hcast : ((q + 2 : ℕ) : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcast (by positivity)) hε.le) hlog).trans hLay2q
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (le_of_lt (not_le.mp hlog))).trans hT₀_nn
  refine ⟨hT2, ?_⟩
  have h1_sq : periodicSobolevNorm (2 * q + 1) (U T₀) ^ 2 ≤ (Real.sqrt C_hs * S_u₀) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hChs_pos.le]; dsimp [S_u₀]; rw [← hU0]
    exact hHs hε hU_sol hT₀_nn
  have h2_sq : periodicSobolevNorm (2 * q) (timeDeriv U T₀) ^ 2 ≤
      (Real.sqrt (((2 * q + 1 : ℕ) : ℝ) * C_mix) * S_u₀) ^ 2 := by
    rw [periodicSobolevNorm_sq, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      ∑ j ∈ Finset.range (2 * q + 1), periodicL2Norm (iteratedDeriv j (timeDeriv U T₀)) ^ 2
          ≤ ∑ _j ∈ Finset.range (2 * q + 1), C_mix * S_u₀ ^ 2 :=
            Finset.sum_le_sum fun j hj ↦ by
              rw [iteratedDeriv_timeDeriv_eq_mixed]; dsimp [S_u₀]; rw [← hU0]
              exact hMix hε hU_sol (r₁ := 1) (r₂ := j)
                (by have := Finset.mem_range.mp hj; omega) hT₀_nn hLay2q
      _ = (((2 * q + 1 : ℕ) : ℝ) * C_mix) * S_u₀ ^ 2 := by simp [Finset.sum_const, mul_assoc]
  have h1 := (sq_le_sq₀ (periodicSobolevNorm_nonneg _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (periodicSobolevNorm_nonneg _ _))).mp h1_sq
  have h2 := (sq_le_sq₀ (periodicSobolevNorm_nonneg _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (periodicSobolevNorm_nonneg _ _))).mp h2_sq
  dsimp [C₁]; linarith

private lemma gradM5_tridiag_support_step {v : Field[6]} {k : ℕ}
    (hv : ∀ (x : ℝ) (i : Fin 6), k ≤ i.1 → (deriv v x).ofLp i = 0)
    (x : ℝ) (i : Fin 6) (hi : k + 1 ≤ i.1) :
    (-Matrix.toEuclideanLin gradM5A (deriv v x)).ofLp i = 0 := by
  change -(∑ j : Fin 6, gradM5A i j * (deriv v x).ofLp j) = 0
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : k ≤ j.1
  · rw [hv x j hj, mul_zero]
  · have hA0 : gradM5A i j = 0 := by
      rw [gradM5A_def, gradA_apply]; split_ifs with h1 h2 <;> first | rfl | omega
    rw [hA0, zero_mul]

private lemma gradM5Q_zero_of_support {v : Field[6]}
    (hv : ∀ (x : ℝ) (i : Fin 6), 3 ≤ i.1 → (v x).ofLp i = 0) (x : ℝ) :
    Matrix.toEuclideanLin gradM5Q (v x) = 0 := by
  ext i
  change (∑ j : Fin 6, gradM5Q i j * (v x).ofLp j) = 0
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [gradM5Q_def, gradQ_apply]
  split_ifs with hcond
  · rw [hv x j (hcond.1 ▸ hcond.2), mul_zero]
  · simp

private lemma deriv_coord_eq_zero_of_const {v : Field[6]} {i : Fin 6} {c : ℝ}
    (hv : ∀ y : ℝ, (v y).ofLp i = c) (hv_diff : Differentiable ℝ v) (x : ℝ) :
    (deriv v x).ofLp i = 0 := by
  have hproj : HasDerivAt (fun y ↦ (v y).ofLp i) ((deriv v x).ofLp i) x :=
    (EuclideanSpace.proj i : Vec[6] →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x (hv_diff x).hasDerivAt
  have hc : HasDerivAt (fun y ↦ (v y).ofLp i) 0 x := by
    simpa [funext hv] using hasDerivAt_const x c
  exact hproj.unique hc

private lemma timeDeriv_zero_of_Q_zero {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    {W : ℝ → Field[n]} {v : Field[n]} (hW : IsRelaxationPdeSol A Q ε W) (hW0 : W 0 = v)
    (hQv : ∀ x : ℝ, Matrix.toEuclideanLin Q (v x) = 0) :
    timeDeriv W 0 = fun x ↦ -Matrix.toEuclideanLin A (deriv v x) := by
  refine funext fun x ↦ ?_
  have hp := ((isRelaxationPdeSol_iff A Q ε W).mp hW).2.2 0 x
  rw [hW0, hQv x, smul_zero] at hp
  exact eq_neg_of_add_eq_zero_left hp

/-- End-to-end uniform accuracy at $T_0 = 0$ with well-prepared (`IsType1InitialData`) initial
data on the $6 \times 6$ linearized Grad moment system ($M = 5$, stiff rank $r = 3$) starting
from `gradM5Init` ($\ne 0$) for orders $q \in \{1, 2\}$ across all $\varepsilon > 0$. -/
theorem gradM5_type1_end_to_end_uniform_accuracy {q : ℕ} {c_CFL T : ℝ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hcfl : 0 < c_CFL) (hT : 0 < T) :
    ∃ C > 0, ∃ C₀ ≥ 0, ∀ {ε : ℝ} (hε : 0 < ε),
      ∃ U : ℝ → ℝ → EuclideanSpace ℝ (Fin 6),
        U ≠ 0 ∧ U 0 = gradM5Init ∧
        IsRelaxationPdeSol gradM5A (lowerRightBlock (by decide : 3 ≤ 6) (-1)) ε U ∧
        IsType1InitialData q C₀ 0 U ∧
        ∀ {N : ℕ} {dt : ℝ} (_hN : 0 < N) (hdt : 0 < dt),
          dt ≤ c_CFL / (N : ℝ) ^ 2 →
          ∀ m : ℕ, (m : ℝ) * dt ≤ T →
            periodicL2Norm
              (U ((m : ℝ) * dt) -
                imexBdfFourierInitTrajectory gradM5_isCanonicalRelaxation hq1 (by omega)
                  N 0 hdt.le hε U m) ^ 2 ≤
              C * (dt ^ (2 * q) + 1 / (N : ℝ) ^ (4 * q)) := by
  let v₀ : Field[6] := gradM5Init
  let v₁ : Field[6] := fun x ↦ -Matrix.toEuclideanLin gradM5A (deriv v₀ x)
  let v₂ : Field[6] := fun x ↦ -Matrix.toEuclideanLin gradM5A (deriv v₁ x)
  let v₃ : Field[6] := fun x ↦ -Matrix.toEuclideanLin gradM5A (deriv v₂ x)
  have hv₀_ps : IsPeriodicSmooth v₀ := isTrigPoly_gradM5Init.isPeriodicSmooth
  have hv₁_ps : IsPeriodicSmooth v₁ := (hv₀_ps.deriv.toEuclideanLin gradM5A).neg
  have hdv₀ (x : ℝ) (i : Fin 6) (hi : 1 ≤ i.1) : (deriv v₀ x).ofLp i = 0 := by
    revert hi; fin_cases i <;> intro hi
    · simp at hi
    · exact deriv_coord_eq_zero_of_const (c := 0) (fun y ↦ by simp [v₀, gradM5Init_def])
        hv₀_ps.differentiable x
    · exact deriv_coord_eq_zero_of_const (c := 1) (fun y ↦ by simp [v₀, gradM5Init_def])
        hv₀_ps.differentiable x
    · exact deriv_coord_eq_zero_of_const (c := 0) (fun y ↦ by simp [v₀, gradM5Init_def])
        hv₀_ps.differentiable x
    · exact deriv_coord_eq_zero_of_const (c := 0) (fun y ↦ by simp [v₀, gradM5Init_def])
        hv₀_ps.differentiable x
    · exact deriv_coord_eq_zero_of_const (c := 0) (fun y ↦ by simp [v₀, gradM5Init_def])
        hv₀_ps.differentiable x
  have hv₁_supp (x : ℝ) (i : Fin 6) (hi : 2 ≤ i.1) : (v₁ x).ofLp i = 0 :=
    gradM5_tridiag_support_step hdv₀ x i hi
  have hQv₁ (x : ℝ) : Matrix.toEuclideanLin gradM5Q (v₁ x) = 0 :=
    gradM5Q_zero_of_support (fun y i hi ↦ hv₁_supp y i (by omega)) x
  have hdv₁ (x : ℝ) (i : Fin 6) (hi : 2 ≤ i.1) : (deriv v₁ x).ofLp i = 0 :=
    deriv_coord_eq_zero_of_const (c := 0) (fun y ↦ hv₁_supp y i hi) hv₁_ps.differentiable x
  have hv₂_supp (x : ℝ) (i : Fin 6) (hi : 3 ≤ i.1) : (v₂ x).ofLp i = 0 :=
    gradM5_tridiag_support_step hdv₁ x i hi
  have hQv₂ (x : ℝ) : Matrix.toEuclideanLin gradM5Q (v₂ x) = 0 :=
    gradM5Q_zero_of_support hv₂_supp x
  let C₀ : ℝ := max (periodicSobolevNorm 1 v₂ + periodicSobolevNorm 2 v₁)
    (periodicSobolevNorm 1 v₃ + periodicSobolevNorm 2 v₂)
  let C₁ : ℝ := periodicSobolevNorm (2 * q + 1) v₀ + periodicSobolevNorm (2 * q) v₁
  have hC₀_nn : 0 ≤ C₀ := le_trans
    (add_nonneg (periodicSobolevNorm_nonneg _ _) (periodicSobolevNorm_nonneg _ _))
    (le_max_left _ _)
  have hC₁_nn : 0 ≤ C₁ :=
    add_nonneg (periodicSobolevNorm_nonneg _ _) (periodicSobolevNorm_nonneg _ _)
  obtain ⟨C, hC_pos, hCor⟩ := imexBdfFourierInitTrajectory_uniform_accuracy
    gradM5_isCanonicalRelaxation hq1 (by omega) hcfl hT.le hC₀_nn hC₁_nn
  refine ⟨C, hC_pos, C₀, hC₀_nn, fun {ε} hε ↦ ?_⟩
  obtain ⟨U, hU_sol, hU0⟩ := exists_relaxationPdeSol_of_isTrigPoly
    gradM5A (lowerRightBlock (by decide : 3 ≤ 6) (-1)) ε isTrigPoly_gradM5Init
  have hQ_eq : gradM5Q = lowerRightBlock (by decide : 3 ≤ 6) (-1) := by rw [gradM5Q_def, gradQ_def]
  have hUt0 : timeDeriv U 0 = v₁ :=
    timeDeriv_zero_of_Q_zero hU_sol hU0 (hQ_eq ▸ gradM5Q_gradM5Init_eq_zero)
  have hUtt0 : timeDeriv (timeDeriv U) 0 = v₂ :=
    timeDeriv_zero_of_Q_zero hU_sol.timeDeriv hUt0 (hQ_eq ▸ hQv₁)
  have hUttt0 : timeDeriv (timeDeriv (timeDeriv U)) 0 = v₃ :=
    timeDeriv_zero_of_Q_zero hU_sol.timeDeriv.timeDeriv hUtt0 (hQ_eq ▸ hQv₂)
  have hm1 : mixedSpaceTimeDeriv 1 0 U 0 = v₁ := by rw [mixedSpaceTimeDeriv_one_zero, hUt0]
  have hm2 : mixedSpaceTimeDeriv 2 0 U 0 = v₂ := by
    rw [mixedSpaceTimeDeriv_succ_left, mixedSpaceTimeDeriv_one_zero, hUtt0]
  have hm3 : mixedSpaceTimeDeriv 3 0 U 0 = v₃ := by
    rw [mixedSpaceTimeDeriv_succ_left, mixedSpaceTimeDeriv_succ_left,
      mixedSpaceTimeDeriv_one_zero, hUttt0]
  have hT1 : IsType1InitialData q C₀ 0 U := by
    rw [isType1InitialData_iff]; refine ⟨le_rfl, ?_⟩
    interval_cases q
    · rw [hm2, hm1]; exact le_max_left _ _
    · rw [hm3, hm2]; exact le_max_right _ _
  have hReg0 : periodicSobolevNorm (2 * q + 1) (U 0) +
      periodicSobolevNorm (2 * q) (timeDeriv U 0) ≤ C₁ := by rw [hU0, hUt0]
  refine ⟨U, fun h0 ↦ gradM5Init_ne_zero (by rw [← hU0, h0]; rfl), hU0, hU_sol, hT1,
    fun {N dt} hN hdt hCFL m hmT ↦ ?_⟩
  simpa only [zero_add] using hCor hε le_rfl hT.le hdt hN hCFL hU_sol
    ((isAdmissibleInitialData_iff _ _ _ _ _ _ _ _).mpr (Or.inl hT1)) hReg0 m (by linarith)

/-- End-to-end uniform accuracy for all orders $1 \le q \le 4$ on the $6 \times 6$ linearized
Grad moment system ($M = 5$, stiff rank $r = 3$) starting from `gradM5Init` ($\ne 0$) with
post-initial-layer (`IsType2InitialData`) data and non-empty active time interval. -/
theorem gradM5_end_to_end_uniform_accuracy {q : ℕ} {c_CFL T : ℝ}
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (hcfl : 0 < c_CFL) (hT : 0 < T) :
    let hCan := gradM5_isCanonicalRelaxation
    let δ₀ := dampingConst (by decide : 0 < 3)
      ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp hCan).2.2.1 hCan.posDef_neg_mul
    (∃ ε_star > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_star →
      ∃ T₀ : ℝ, 0 ≤ T₀ ∧ T₀ ≤ T / 2 ∧
        2 * δ₀⁻¹ * ((2 * q + 1 : ℕ) : ℝ) * ε * Real.log (1 / ε) ≤ T₀) ∧
    ∃ C > 0, ∃ C₀ ≥ 0, ∀ {ε : ℝ} (hε : 0 < ε),
      ∃ U : ℝ → ℝ → EuclideanSpace ℝ (Fin 6),
        U ≠ 0 ∧ U 0 = gradM5Init ∧
        IsRelaxationPdeSol gradM5A (lowerRightBlock (by decide : 3 ≤ 6) (-1)) ε U ∧
        ∀ {T₀ : ℝ}, 0 ≤ T₀ → T₀ ≤ T →
          2 * δ₀⁻¹ * ((2 * q + 1 : ℕ) : ℝ) * ε * Real.log (1 / ε) ≤ T₀ →
          IsType2InitialData (by decide : 0 < 3)
            ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp hCan).2.2.1
            hCan.posDef_neg_mul q C₀ ε T₀ U ∧
          ∀ {N : ℕ} {dt : ℝ} (_hN : 0 < N) (hdt : 0 < dt),
            dt ≤ c_CFL / (N : ℝ) ^ 2 →
            ∀ m : ℕ, T₀ + (m : ℝ) * dt ≤ T →
              periodicL2Norm
                (U (T₀ + (m : ℝ) * dt) -
                  imexBdfFourierInitTrajectory hCan hq1 hq4 N T₀ hdt.le hε U m) ^ 2 ≤
                C * (dt ^ (2 * q) + 1 / (N : ℝ) ^ (4 * q)) := by
  obtain ⟨hWindow, C₀, hC₀_nn, C₁, hC₁_nn, hData⟩ :=
    trigPoly_type2_regularity_data gradM5_isCanonicalRelaxation hq1 hT
      isTrigPoly_gradM5Init gradM5Init_ne_zero
  obtain ⟨C, hC_pos, hCor⟩ := imexBdfFourierInitTrajectory_uniform_accuracy
    gradM5_isCanonicalRelaxation hq1 hq4 hcfl hT.le hC₀_nn hC₁_nn
  refine ⟨hWindow, C, hC_pos, C₀, hC₀_nn, fun {ε} hε ↦ ?_⟩
  obtain ⟨U, hU_ne, hU0, hU_sol, hT₀_data⟩ := hData hε
  refine ⟨U, hU_ne, hU0, hU_sol, fun {T₀} hT₀_nn hT₀_le hLay ↦ ?_⟩
  obtain ⟨hT2, hReg⟩ := hT₀_data hT₀_nn hT₀_le hLay
  exact ⟨hT2, fun {N dt} hN hdt hCFL m hmT ↦ hCor hε hT₀_nn hT₀_le hdt hN hCFL hU_sol
    ((isAdmissibleInitialData_iff _ _ _ _ _ _ _ _).mpr (Or.inr hT2)) hReg m hmT⟩

/-- End-to-end uniform accuracy for all orders $1 \le q \le 4$ on the transformed $3 \times 3$
linearized Broadwell system (stiff rank $r = 1$) starting from $P U_0$ with
$U_0 = \mathrm{broadwellInit2} \ne 0$. -/
theorem broadwell_end_to_end_uniform_accuracy {q : ℕ} {c_CFL T : ℝ}
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (hcfl : 0 < c_CFL) (hT : 0 < T) :
    let hCan := broadwell_transformed_isCanonicalRelaxation
    let δ₀ := dampingConst (by decide : 0 < 1)
      ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp hCan).2.2.1 hCan.posDef_neg_mul
    let u₀ : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ Matrix.toEuclideanLin broadwellP (broadwellInit2 x)
    (∃ ε_star > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_star →
      ∃ T₀ : ℝ, 0 ≤ T₀ ∧ T₀ ≤ T / 2 ∧
        2 * δ₀⁻¹ * ((2 * q + 1 : ℕ) : ℝ) * ε * Real.log (1 / ε) ≤ T₀) ∧
    ∃ C > 0, ∃ C₀ ≥ 0, ∀ {ε : ℝ} (hε : 0 < ε),
      ∃ U : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
        U ≠ 0 ∧ U 0 = u₀ ∧
        IsRelaxationPdeSol (broadwellP * broadwellA * broadwellP⁻¹)
          (lowerRightBlock (by decide : 1 ≤ 3) broadwellSHat) ε U ∧
        ∀ {T₀ : ℝ}, 0 ≤ T₀ → T₀ ≤ T →
          2 * δ₀⁻¹ * ((2 * q + 1 : ℕ) : ℝ) * ε * Real.log (1 / ε) ≤ T₀ →
          IsType2InitialData (by decide : 0 < 1)
            ((isCanonicalRelaxation_iff _ _ _ _ _ _).mp hCan).2.2.1
            hCan.posDef_neg_mul q C₀ ε T₀ U ∧
          ∀ {N : ℕ} {dt : ℝ} (_hN : 0 < N) (hdt : 0 < dt),
            dt ≤ c_CFL / (N : ℝ) ^ 2 →
            ∀ m : ℕ, T₀ + (m : ℝ) * dt ≤ T →
              periodicL2Norm
                (U (T₀ + (m : ℝ) * dt) -
                  imexBdfFourierInitTrajectory hCan hq1 hq4 N T₀ hdt.le hε U m) ^ 2 ≤
                C * (dt ^ (2 * q) + 1 / (N : ℝ) ^ (4 * q)) := by
  have hu₀_poly : IsTrigPoly 4 (fun x ↦ Matrix.toEuclideanLin broadwellP (broadwellInit2 x)) :=
    isTrigPoly_broadwellInit2.toEuclideanLin broadwellP
  have hu₀_ne : (fun x ↦ Matrix.toEuclideanLin broadwellP (broadwellInit2 x)) ≠ 0 := by
    intro h0; apply broadwellInit2_ne_zero; ext x i
    have hP_unit := ((isStructurallyStableWith_iff _ _ _ _ _ _ _).mp
      broadwell_isStructurallyStableWith).1
    have hinv := congrArg (Matrix.toEuclideanLin broadwellP⁻¹) (congrFun h0 x)
    rw [Pi.zero_apply, map_zero] at hinv
    have hmul : (Matrix.toEuclideanLin broadwellP⁻¹
        (Matrix.toEuclideanLin broadwellP (broadwellInit2 x))).ofLp i =
        (broadwellInit2 x).ofLp i := by
      change ((broadwellP⁻¹ *ᵥ (broadwellP *ᵥ (broadwellInit2 x).ofLp)) i) = _
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP_unit, Matrix.one_mulVec]
    rw [← hmul, hinv]; rfl
  obtain ⟨hWindow, C₀, hC₀_nn, C₁, hC₁_nn, hData⟩ :=
    trigPoly_type2_regularity_data broadwell_transformed_isCanonicalRelaxation hq1 hT
      hu₀_poly hu₀_ne
  obtain ⟨C, hC_pos, hCor⟩ := imexBdfFourierInitTrajectory_uniform_accuracy
    broadwell_transformed_isCanonicalRelaxation hq1 hq4 hcfl hT.le hC₀_nn hC₁_nn
  refine ⟨hWindow, C, hC_pos, C₀, hC₀_nn, fun {ε} hε ↦ ?_⟩
  obtain ⟨U, hU_ne, hU0, hU_sol, hT₀_data⟩ := hData hε
  refine ⟨U, hU_ne, hU0, hU_sol, fun {T₀} hT₀_nn hT₀_le hLay ↦ ?_⟩
  obtain ⟨hT2, hReg⟩ := hT₀_data hT₀_nn hT₀_le hLay
  exact ⟨hT2, fun {N dt} hN hdt hCFL m hmT ↦ hCor hε hT₀_nn hT₀_le hdt hN hCFL hU_sol
    ((isAdmissibleInitialData_iff _ _ _ _ _ _ _ _).mpr (Or.inr hT2)) hReg m hmT⟩

end PhysicalNonVacuity

end Papers.arxiv_2310_05342
