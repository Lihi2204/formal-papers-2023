module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangchen Lan, Han Wang, James Anderson,
   Christopher Brinton, Vaneet Aggarwal, "Improved Communication Efficiency in Federated Natural
   Policy Gradient via ADMM-based Gradient Updates", arXiv:2310.19807 (v1),
   https://arxiv.org/abs/2310.19807. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19807.FedAdmmSplitting
public import Papers.arxiv_2310_19807.AdmmDirectionMse
public import Papers.arxiv_2310_19807.PolicySmoothness
public import Papers.arxiv_2310_19807.SampleComplexity
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# End-to-End `FedNPG-ADMM` Lyapunov Convergence and Complexity Bounds

One-step objective ascent, iterate variance recursion, Lyapunov potential decrease, primal-dual
ADMM tracking, `K`-step potential telescoping, and wired convergence, `1 / N` sample complexity,
and communication bounds for one-step and `T`-inner-round `FedNPG-ADMM` on measurable state spaces
(`ProbabilityTheory.Kernel (S × A) S`) and probability spaces `(Ω, μ)` (`arXiv:2310.19807v1`).

## Main declarations

- **One-step Lyapunov & tracking**: `admmContractionRate`, `lyapunovContractionRate`,
  `one_step_iterate_variance_le`, `one_step_objective_ascent`, `one_step_lyapunov_decrease`,
  `admmStatError`, `admmInitError`, `fedNpgAdmmStepsize`, `admm_constRun_post_error_le`,
  `admm_constRun_tracking_recursion`.
- **Complexity & MDP NPG**: `mdpAdmmStepsize`, `mdpPolicyGrad`, `mdpExactNpgDir`,
  `fedNpgAdmmIterConst`, `mdpMultiStepStepsize`, `fedNpgAdmmMultiIterConst`,
  `fedNpgAdmmMultiBatchConst`, `fedNpgAdmmInnerRoundsConst`, `inner_rounds_contraction_le`,
  `fedNpgAdmmIterConst_sufficient`, `fedNpgAdmmTotalSamplesPerAgent`,
  `fedNpgAdmmOneStepCommPerAgent`, `fedNpgAdmmTotalCommPerAgent`, `fedNpgTotalCommPerAgent`.
- **End-to-end bounds**: `fednpg_admm_mdp_k_step_bound`, `fednpg_admm_mdp_stationary_convergence`,
  `fednpg_admm_mdp_expected_stationary_convergence`, `fednpg_admm_mdp_onestep_comm_complexity`,
  `fednpg_admm_multistep_k_step_bound`, `fednpg_admm_mdp_sample_complexity`,
  `fednpg_admm_mdp_multistep_comm_bound`.

## Formalization Notes

- `fednpg_admm_mdp_multistep_comm_bound` proves `FedNPG-ADMM` convergence and
  `fedNpgAdmmTotalCommPerAgent K T d ≤ 2 * T * d * (C_K / ε + 1)` without any contradictory
  `2 * T < 1 + d` hypothesis; strict `2 * T * d < d + d^2` reduction holds for `T = 1`
  (`fednpg_admm_mdp_onestep_comm_complexity`). See `WitnessAndErrata.lean` and `README.md`.
-/

public section
open scoped BigOperators ENNReal RealInnerProductSpace
namespace Papers.arxiv_2310_19807

local notation:100 "Euc " d:arg => EuclideanSpace ℝ (Fin d)
local notation:100 "Mat " d:arg => Matrix (Fin d) (Fin d) ℝ

private theorem norm_sub_sq_young {d : ℕ} (x y z : Euc d) {c : ℝ} (hc : 0 < c) :
    ‖x - z‖ ^ 2 ≤ (1 + c) * ‖x - y‖ ^ 2 + (1 + c⁻¹) * ‖y - z‖ ^ 2 := by
  rw [show x - z = (x - y) + (y - z) by abel]; exact norm_add_sq_le_young _ _ hc

section OneStepLyapunov
variable {d : ℕ}
/-- Contraction rate `ζ = 1 - μ_F / G^2`. -/
noncomputable def admmContractionRate (μF G : ℝ) : ℝ := 1 - μF / G ^ 2
theorem admmContractionRate_def (μF G : ℝ) : admmContractionRate μF G = 1 - μF / G ^ 2 := by rfl
/-- Lyapunov contraction factor `α = 1 - μ_F / (2 * G^2)`. -/
noncomputable def lyapunovContractionRate (μF G : ℝ) : ℝ := 1 - μF / (2 * G ^ 2)
theorem lyapunovContractionRate_def (μF G : ℝ) :
    lyapunovContractionRate μF G = 1 - μF / (2 * G ^ 2) := by rfl
/-- Young's inequality parameter `c = μ_F / (14 * G^2)`. -/
noncomputable def youngConst (μF G : ℝ) : ℝ := μF / (14 * G ^ 2)
theorem youngConst_def (μF G : ℝ) : youngConst μF G = μF / (14 * G ^ 2) := by rfl
theorem youngConst_product_le {μF G : ℝ} (hμF : 0 < μF) (hμG : μF ≤ G ^ 2) :
    let c := youngConst μF G; let ζ := admmContractionRate μF G
    (1 + c) * (1 + c) * (1 + c) * ζ ≤ (1 + 7 * c) * ζ ∧
      (1 + 7 * c) * ζ ≤ lyapunovContractionRate μF G := by
  intro c ζ; have hG2 := hμF.trans_le hμG; have hc_pos : 0 < c := div_pos hμF (by positivity)
  have hc1 : c ≤ 1 := by dsimp only [c]; rw [youngConst_def, div_le_one (by positivity)]; linarith
  have hcube : (1 + c) * (1 + c) * (1 + c) ≤ 1 + 7 * c := by
    nlinarith [sq_nonneg c, mul_le_mul_of_nonneg_left hc1 hc_pos.le]
  refine ⟨mul_le_mul_of_nonneg_right hcube (sub_nonneg.mpr ((div_le_one hG2).mpr hμG)), ?_⟩
  dsimp only [c, ζ]; rw [youngConst_def, admmContractionRate_def, lyapunovContractionRate_def]
  nlinarith [sq_nonneg (μF / G ^ 2), (show (1 + 7 * (μF / (14 * G ^ 2))) * (1 - μF / G ^ 2) =
    1 - μF / (2 * G ^ 2) - (μF / G ^ 2) ^ 2 / 2 by ring)]
/-- Perturbation noise term `γ_k` in the one-step iterate variance recursion. -/
noncomputable def gammaNoiseTerm (μF G η normGradSq normGradPrevSq epsStats : ℝ) : ℝ :=
  let c := youngConst μF G; let ζ := admmContractionRate μF G
  (2 * η ^ 2 / μF ^ 2) * (1 + c) * (1 + c⁻¹) * (1 + c) * ζ * (normGradSq + normGradPrevSq) +
    η ^ 2 * (1 + c⁻¹ + (1 + c) * (1 + c⁻¹) * ζ) * epsStats
theorem gammaNoiseTerm_def (μF G η normGradSq normGradPrevSq epsStats : ℝ) :
    gammaNoiseTerm μF G η normGradSq normGradPrevSq epsStats =
      let c := youngConst μF G; let ζ := admmContractionRate μF G
      (2 * η ^ 2 / μF ^ 2) * (1 + c) * (1 + c⁻¹) * (1 + c) * ζ * (normGradSq + normGradPrevSq) +
        η ^ 2 * (1 + c⁻¹ + (1 + c) * (1 + c⁻¹) * ζ) * epsStats := by rfl
theorem one_step_iterate_variance_le {μF G η : ℝ} (hμF : 0 < μF) (hμG : μF ≤ G ^ 2)
    {yPrev yCurr wStarPrev wStarCurr wHatCurr thetaNext thetaStarNext thetaPrev thetaStarPrev
      gradCurr gradPrev : Euc d}
    (hadmm : ‖yCurr - wHatCurr‖ ^ 2 ≤ admmContractionRate μF G * ‖yPrev - wHatCurr‖ ^ 2)
    (hdiffNext : thetaNext - thetaStarNext = η • (yCurr - wStarCurr))
    (hdiffPrev : thetaPrev - thetaStarPrev = η • (yPrev - wStarPrev))
    (hwCurr : ‖wStarCurr‖ ≤ μF⁻¹ * ‖gradCurr‖) (hwPrev : ‖wStarPrev‖ ≤ μF⁻¹ * ‖gradPrev‖) :
    ‖thetaNext - thetaStarNext‖ ^ 2 ≤ lyapunovContractionRate μF G *
      ‖thetaPrev - thetaStarPrev‖ ^ 2 +
        gammaNoiseTerm μF G η (‖gradCurr‖ ^ 2) (‖gradPrev‖ ^ 2) (‖wStarCurr - wHatCurr‖ ^ 2) := by
  have hG2 : 0 < G ^ 2 := hμF.trans_le hμG; set c := youngConst μF G
  set ζ := admmContractionRate μF G; have hc_pos : 0 < c := div_pos hμF (by positivity)
  have hζ0 : 0 ≤ ζ := sub_nonneg.mpr ((div_le_one hG2).mpr hμG)
  have hprod := (youngConst_product_le hμF hμG).1.trans (youngConst_product_le hμF hμG).2
  have hy1 := norm_sub_sq_young yPrev wStarCurr wHatCurr hc_pos
  have hy2 := norm_sub_sq_young yPrev wStarPrev wStarCurr hc_pos; rw [norm_sub_rev wStarPrev] at hy2
  have hy3 := norm_sub_sq_young yCurr wHatCurr wStarCurr hc_pos; rw [norm_sub_rev wHatCurr] at hy3
  have hsp := norm_sub_sq_young wStarCurr 0 wStarPrev zero_lt_one
  simp only [sub_zero, zero_sub, norm_neg] at hsp; norm_num at hsp
  have hw_sq : ‖wStarCurr - wStarPrev‖ ^ 2 ≤ (2 / μF ^ 2) * (‖gradCurr‖ ^ 2 + ‖gradPrev‖ ^ 2) :=
    hsp.trans ((add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwCurr 2)
      zero_le_two) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwPrev 2)
      zero_le_two)).trans_eq (by field_simp [hμF.ne']))
  calc ‖thetaNext - thetaStarNext‖ ^ 2 = η ^ 2 * ‖yCurr - wStarCurr‖ ^ 2 := by
        rw [hdiffNext, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    _ ≤ η ^ 2 * ((1 + c) * (ζ * ((1 + c) * ((1 + c) * ‖yPrev - wStarPrev‖ ^ 2 + (1 + c⁻¹) *
          ((2 / μF ^ 2) * (‖gradCurr‖ ^ 2 + ‖gradPrev‖ ^ 2))) +
          (1 + c⁻¹) * ‖wStarCurr - wHatCurr‖ ^ 2)) + (1 + c⁻¹) * ‖wStarCurr - wHatCurr‖ ^ 2) := by
        gcongr; exact hy3.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hadmm.trans
          (mul_le_mul_of_nonneg_left (hy1.trans (add_le_add_left (mul_le_mul_of_nonneg_left
            (hy2.trans (by gcongr)) (by positivity)) _)) hζ0)) (by positivity)) _)
    _ = (1 + c) * (1 + c) * (1 + c) * ζ * (η ^ 2 * ‖yPrev - wStarPrev‖ ^ 2) +
          gammaNoiseTerm μF G η (‖gradCurr‖ ^ 2) (‖gradPrev‖ ^ 2) (‖wStarCurr - wHatCurr‖ ^ 2) := by
        rw [gammaNoiseTerm_def]; ring
    _ ≤ _ := by rw [hdiffPrev, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; gcongr
theorem one_step_objective_ascent {LJ μF G η : ℝ} {J : Euc d → ℝ} {gradJ : Euc d → Euc d}
    (hL : TauCeti.HasLipschitzGrad LJ J gradJ) (hμF : 0 < μF) (hG : 0 < G) (hη : 0 < η)
    {Fk : Mat d} (θk θNext : Euc d)
    (hFinv_low : (1 / G ^ 2 : ℝ) * ‖gradJ θk‖ ^ 2 ≤ ⟪gradJ θk, matVec Fk⁻¹ (gradJ θk)⟫)
    (hFinv_norm : ‖matVec Fk⁻¹ (gradJ θk)‖ ≤ μF⁻¹ * ‖gradJ θk‖) :
    J θk + (η / (2 * G ^ 2) - LJ * η ^ 2 / μF ^ 2) * ‖gradJ θk‖ ^ 2 -
        (G ^ 2 / (2 * η) + LJ) * ‖θNext - (θk + η • exactNpgDir Fk (gradJ θk))‖ ^ 2 ≤ J θNext := by
  have hG2 : 0 < G ^ 2 := sq_pos_of_pos hG; have hLJ0 : 0 ≤ LJ := hL.nonneg
  set g := gradJ θk; set e := θNext - (θk + η • exactNpgDir Fk g)
  have hdesc := descent_lower_bound hL θk θNext
  have hsplit : θNext - θk = η • matVec Fk⁻¹ g + e := by dsimp only [e]; rw [exactNpgDir_def]; abel
  rw [hsplit, inner_add_right, inner_smul_right] at hdesc
  have hcross : -((η / (2 * G ^ 2)) * ‖g‖ ^ 2 + (G ^ 2 / (2 * η)) * ‖e‖ ^ 2) ≤ ⟪g, e⟫ := by
    linarith [(abs_le.mp (abs_real_inner_le_norm g e)).1,
      show 0 ≤ (η * ‖g‖ - G ^ 2 * ‖e‖) ^ 2 / (2 * η * G ^ 2) by positivity,
      (show (η * ‖g‖ - G ^ 2 * ‖e‖) ^ 2 / (2 * η * G ^ 2) =
        (η / (2 * G ^ 2)) * ‖g‖ ^ 2 + (G ^ 2 / (2 * η)) * ‖e‖ ^ 2 - ‖g‖ * ‖e‖ by
        field_simp [hη.ne', hG2.ne']; ring)]
  have hy := norm_add_sq_le_young (η • matVec Fk⁻¹ g) e zero_lt_one
  have hdir_sq : ‖η • matVec Fk⁻¹ g‖ ^ 2 ≤ (η ^ 2 / μF ^ 2) * ‖g‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη]; exact (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hFinv_norm hη.le) 2).trans_eq (by field_simp [hμF.ne'])
  have hnorm_step := (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (LJ / 2 : ℝ))).trans
    ((mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hdir_sq
      (by positivity)) _) (by positivity)).trans_eq
        (by ring : (LJ / 2 : ℝ) * ((1 + 1) * ((η ^ 2 / μF ^ 2) * ‖g‖ ^ 2) + (1 + 1⁻¹) * ‖e‖ ^ 2) =
          (LJ * η ^ 2 / μF ^ 2) * ‖g‖ ^ 2 + LJ * ‖e‖ ^ 2))
  rw [sub_mul, add_mul]; linarith [mul_le_mul_of_nonneg_left hFinv_low hη.le,
    (show η * ((1 / G ^ 2 : ℝ) * ‖g‖ ^ 2) = 2 * ((η / (2 * G ^ 2)) * ‖g‖ ^ 2) by ring)]
/-- Lyapunov scaling scalar `Φ = α * (G^2 / (2 * η) + L_J) / (1 - α)`. -/
noncomputable def lyapunovWeight (μF G η LJ : ℝ) : ℝ :=
  let α := lyapunovContractionRate μF G; α * (G ^ 2 / (2 * η) + LJ) / (1 - α)
theorem lyapunovWeight_def (μF G η LJ : ℝ) : lyapunovWeight μF G η LJ =
    let α := lyapunovContractionRate μF G; α * (G ^ 2 / (2 * η) + LJ) / (1 - α) := by rfl
theorem lyapunovWeight_nonneg {μF G η LJ : ℝ} (hμF : 0 < μF) (hμ2G : μF ≤ 2 * G ^ 2)
    (hη : 0 < η) (hLJ : 0 ≤ LJ) : 0 ≤ lyapunovWeight μF G η LJ := by
  have hG2 : 0 < G ^ 2 := (by linarith); rw [lyapunovWeight_def]; exact div_nonneg (mul_nonneg
    (by rw [lyapunovContractionRate_def, sub_nonneg, div_le_one (by positivity)]; exact hμ2G)
    (by positivity))
    (by rw [lyapunovContractionRate_def]; linarith [show 0 < μF / (2 * G ^ 2) by positivity])
/-- Lyapunov potential `Ψ_k = J(θ^k) - Φ * ‖θ^k - θ_⋆^k‖^2`. -/
noncomputable def lyapunovPotential (J : Euc d → ℝ) (Φ : ℝ) (θ θStar : Euc d) : ℝ :=
  J θ - Φ * ‖θ - θStar‖ ^ 2
theorem lyapunovPotential_def (J : Euc d → ℝ) (Φ : ℝ) (θ θStar : Euc d) :
    lyapunovPotential J Φ θ θStar = J θ - Φ * ‖θ - θStar‖ ^ 2 := by rfl
/-- Multiplier `C_Φ = Φ + G^2 / (2 * η) + L_J` on the iterate variance term. -/
noncomputable def lyapunovCoeff (μF G η LJ : ℝ) : ℝ :=
  lyapunovWeight μF G η LJ + (G ^ 2 / (2 * η) + LJ)
theorem lyapunovCoeff_def (μF G η LJ : ℝ) :
    lyapunovCoeff μF G η LJ = lyapunovWeight μF G η LJ + (G ^ 2 / (2 * η) + LJ) := by rfl
theorem lyapunovCoeff_eq {μF G η LJ : ℝ} (hμF : 0 < μF) (hG : 0 < G) :
    lyapunovCoeff μF G η LJ = (2 * G ^ 2 / μF) * (G ^ 2 / (2 * η) + LJ) := by
  rw [lyapunovCoeff_def, lyapunovWeight_def, lyapunovContractionRate_def]
  have hG2 : 0 < G ^ 2 := sq_pos_of_pos hG; field_simp [hμF.ne', hG2.ne']; ring
theorem one_step_lyapunov_decrease {LJ μF G η : ℝ} {J : Euc d → ℝ} {gradJ : Euc d → Euc d}
    (hL : TauCeti.HasLipschitzGrad LJ J gradJ) (hμF : 0 < μF) (hG : 0 < G) (hη : 0 < η)
    (hμG : μF ≤ G ^ 2) {Fk : Mat d}
    {yPrev yCurr wStarPrev wStarCurr wHatCurr thetaPrev thetaStarPrev thetaCurr gradPrev : Euc d}
    (hFinv_low : (1 / G ^ 2 : ℝ) * ‖gradJ thetaPrev‖ ^ 2 ≤
      ⟪gradJ thetaPrev, matVec Fk⁻¹ (gradJ thetaPrev)⟫)
    (hFinv_norm : ‖matVec Fk⁻¹ (gradJ thetaPrev)‖ ≤ μF⁻¹ * ‖gradJ thetaPrev‖)
    (hadmm : ‖yCurr - wHatCurr‖ ^ 2 ≤ admmContractionRate μF G * ‖yPrev - wHatCurr‖ ^ 2)
    (hdiffCurr : thetaCurr - (thetaPrev + η • exactNpgDir Fk (gradJ thetaPrev)) =
      η • (yCurr - wStarCurr)) (hdiffPrev : thetaPrev - thetaStarPrev = η • (yPrev - wStarPrev))
    (hwCurr : ‖wStarCurr‖ ≤ μF⁻¹ * ‖gradJ thetaPrev‖) (hwPrev : ‖wStarPrev‖ ≤ μF⁻¹ * ‖gradPrev‖) :
    let θStarCurr := thetaPrev + η • exactNpgDir Fk (gradJ thetaPrev)
    let Φ := lyapunovWeight μF G η LJ
    lyapunovPotential J Φ thetaPrev thetaStarPrev +
        (η / (2 * G ^ 2) - LJ * η ^ 2 / μF ^ 2) * ‖gradJ thetaPrev‖ ^ 2 -
        lyapunovCoeff μF G η LJ * gammaNoiseTerm μF G η (‖gradJ thetaPrev‖ ^ 2) (‖gradPrev‖ ^ 2)
          (‖wStarCurr - wHatCurr‖ ^ 2) ≤ lyapunovPotential J Φ thetaCurr θStarCurr := by
  intro θStarCurr Φ; rw [lyapunovPotential_def, lyapunovPotential_def]
  have hasc := one_step_objective_ascent hL hμF hG hη thetaPrev thetaCurr hFinv_low hFinv_norm
  have hmul_var := mul_le_mul_of_nonneg_left
    (one_step_iterate_variance_le hμF hμG hadmm hdiffCurr hdiffPrev hwCurr hwPrev)
    (by rw [lyapunovCoeff_eq hμF hG]; have := hL.nonneg; positivity : 0 ≤ lyapunovCoeff μF G η LJ)
  have hΦ_eq : Φ * ‖thetaPrev - thetaStarPrev‖ ^ 2 =
      lyapunovContractionRate μF G * lyapunovCoeff μF G η LJ * ‖thetaPrev - thetaStarPrev‖ ^ 2 := by
    dsimp only [Φ]; rw [lyapunovCoeff_eq hμF hG, lyapunovWeight_def, lyapunovContractionRate_def]
    field_simp [hμF.ne', hG.ne']; ring
  rw [lyapunovCoeff_def] at hmul_var hΦ_eq ⊢; dsimp only [Φ, θStarCurr] at hmul_var hΦ_eq hasc ⊢
  linarith
end OneStepLyapunov

section PrimalDualTracking
variable {ι : Type*} [Fintype ι] {d : ℕ}
theorem admmPrimalDualError_symm (G : ℝ) (y₁ : Euc d) (lam₁ : ι → Euc d) (y₂ : Euc d)
    (lam₂ : ι → Euc d) : admmPrimalDualError G y₁ lam₁ y₂ lam₂ =
      admmPrimalDualError G y₂ lam₂ y₁ lam₁ := by
  rw [admmPrimalDualError_def, admmPrimalDualError_def, norm_sub_rev y₁ y₂]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by rw [norm_sub_rev]
@[simp] theorem admmPrimalDualError_zero_dual (G : ℝ) (y₁ y₂ : Euc d) :
    admmPrimalDualError G y₁ (0 : ι → Euc d) y₂ 0 = ‖y₁ - y₂‖ ^ 2 := by
  simp [admmPrimalDualError_def]
theorem admmPrimalDualError_triangle_young (G : ℝ) (y₁ : Euc d) (lam₁ : ι → Euc d) (y₂ : Euc d)
    (lam₂ : ι → Euc d) (y₃ : Euc d) (lam₃ : ι → Euc d) {c : ℝ} (hc : 0 < c) :
    admmPrimalDualError G y₁ lam₁ y₃ lam₃ ≤ (1 + c) * admmPrimalDualError G y₁ lam₁ y₂ lam₂ +
      (1 + c⁻¹) * admmPrimalDualError G y₂ lam₂ y₃ lam₃ := by
  simp only [admmPrimalDualError_def]; have hlam := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    norm_sub_sq_young (lam₁ i) (lam₂ i) (lam₃ i) hc
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hlam
  linarith [norm_sub_sq_young y₁ y₂ y₃ hc, mul_le_mul_of_nonneg_left hlam
    (inv_nonneg.mpr (by positivity : 0 ≤ (Fintype.card ι : ℝ) * G ^ 4))]
/-- Primal-dual statistical discrepancy between `(ŵ, λ̂)` and `(w_⋆, 0)`. -/
noncomputable def admmStatError (G : ℝ) (H : ι → Mat d) (g : ι → Euc d) (wStar : Euc d) : ℝ :=
  let wHat := matVec (∑ i : ι, H i)⁻¹ (∑ i : ι, g i)
  admmPrimalDualError G wStar 0 wHat (admmOptimalDual H g wHat)
theorem admmStatError_def (G : ℝ) (H : ι → Mat d) (g : ι → Euc d) (wStar : Euc d) :
    admmStatError G H g wStar = let wHat := matVec (∑ i : ι, H i)⁻¹ (∑ i : ι, g i)
      admmPrimalDualError G wStar 0 wHat (admmOptimalDual H g wHat) := by rfl
theorem admmStatError_nonneg (G : ℝ) (H : ι → Mat d) (g : ι → Euc d) (wStar : Euc d) :
    0 ≤ admmStatError G H g wStar := by rw [admmStatError_def]; apply admmPrimalDualError_nonneg
/-- Primal-dual tracking error of `st0` relative to `(wStar0, 0)` with penalty `ρ = G^2`. -/
noncomputable def admmInitError (G : ℝ) (st0 : FedNpgAdmmIterate ι d) (wStar0 : Euc d) : ℝ :=
  admmPrimalDualError G st0.y (fun i ↦ dualUpdate (st0.lam i) (st0.yi i) st0.y (G ^ 2)) wStar0 0
theorem admmInitError_def (G : ℝ) (st0 : FedNpgAdmmIterate ι d) (wStar0 : Euc d) :
    admmInitError G st0 wStar0 = admmPrimalDualError G st0.y
      (fun i ↦ dualUpdate (st0.lam i) (st0.yi i) st0.y (G ^ 2)) wStar0 0 := by rfl
theorem admmInitError_nonneg (G : ℝ) (st0 : FedNpgAdmmIterate ι d) (wStar0 : Euc d) :
    0 ≤ admmInitError G st0 wStar0 := by rw [admmInitError_def]; apply admmPrimalDualError_nonneg
theorem admmStatError_eq_zero_of_exact [Nonempty ι] (G : ℝ) {F : Mat d} (hF : F.PosDef)
    {H : ι → Mat d} (hH : ∀ i, H i = F) {grad : Euc d} {g : ι → Euc d} (hg : ∀ i, g i = grad) :
    admmStatError G H g (exactNpgDir F grad) = 0 := by
  let N : ℝ := Fintype.card ι; have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hH_sum : ∑ i : ι, H i = N • F := by simp [hH, N, ← Nat.cast_smul_eq_nsmul ℝ]
  have hg_sum : ∑ i : ι, g i = N • grad := by simp [hg, N, ← Nat.cast_smul_eq_nsmul ℝ]
  set u := matVec (∑ i : ι, H i)⁻¹ (∑ i : ι, g i)
  have hu : matVec (∑ i : ι, H i) u = ∑ i : ι, g i :=
    matVec_mulVec_inv (by rw [hH_sum]; exact hF.smul hN) _
  rw [hH_sum, hg_sum, smul_matVec] at hu
  have hFu : matVec F u = grad := by simpa [smul_smul, hN.ne'] using congrArg (N⁻¹ • ·) hu
  have hlam : admmOptimalDual H g u = 0 := by ext i j; simp [admmOptimalDual_def, hg i, hH i, hFu]
  rw [admmStatError_def]; change admmPrimalDualError G _ 0 u (admmOptimalDual H g u) = 0
  rw [hlam, show u = exactNpgDir F grad by rw [exactNpgDir_def, ← hFu, matVec_inv_mulVec hF],
    admmPrimalDualError_zero_dual, sub_self, norm_zero, zero_pow two_ne_zero]
/-- Explicit unconditionally positive constant step size for `FedNPG-ADMM`. -/
noncomputable def fedNpgAdmmStepsize (μF G LJ Lw : ℝ) : ℝ :=
  μF ^ 2 / (8 * G ^ 2 * (7 * G ^ 2 + LJ) + 32 * μF * G ^ 2 * Lw + 90 * G ^ 4 * Lw)
theorem fedNpgAdmmStepsize_def (μF G LJ Lw : ℝ) : fedNpgAdmmStepsize μF G LJ Lw =
    μF ^ 2 / (8 * G ^ 2 * (7 * G ^ 2 + LJ) + 32 * μF * G ^ 2 * Lw + 90 * G ^ 4 * Lw) := by rfl
theorem fedNpgAdmmStepsize_pos {μF G LJ Lw : ℝ} (hμ : 0 < μF) (hG : 0 < G) (hLJ : 0 ≤ LJ)
    (hLw : 0 ≤ Lw) : 0 < fedNpgAdmmStepsize μF G LJ Lw := by rw [fedNpgAdmmStepsize_def]; positivity
private theorem stepsize_mul_le {μF G LJ Lw x : ℝ} (hG : 0 < G) (hLJ : 0 ≤ LJ) (hLw : 0 ≤ Lw)
    (hx : x ≤ 8 * G ^ 2 * (7 * G ^ 2 + LJ) + 32 * μF * G ^ 2 * Lw + 90 * G ^ 4 * Lw)
    (hμF0 : 0 ≤ μF) : x * fedNpgAdmmStepsize μF G LJ Lw ≤ μF ^ 2 := by
  rw [fedNpgAdmmStepsize_def, mul_div_assoc', div_le_iff₀ (by positivity), mul_comm x]
  exact mul_le_mul_of_nonneg_left hx (sq_nonneg μF)
theorem fedNpgAdmmStepsize_smooth_bounds {μF G LJ Lw : ℝ} (hμF : 0 < μF) (hG : 0 < G)
    (hμG : μF ≤ G ^ 2) (hLJ : 0 ≤ LJ) (hLw : 0 ≤ Lw) :
    let η := fedNpgAdmmStepsize μF G LJ Lw
    LJ * η ^ 2 / μF ^ 2 ≤ η / (8 * G ^ 2) ∧ η * LJ ≤ G ^ 2 / 2 := by
  intro η; have hG2 : 0 < G ^ 2 := sq_pos_of_pos hG
  have h1 : 8 * G ^ 2 * LJ * η ≤ μF ^ 2 := stepsize_mul_le hG hLJ hLw
    (by linarith [show 0 ≤ 56 * G ^ 4 + 32 * μF * G ^ 2 * Lw + 90 * G ^ 4 * Lw by positivity])
    hμF.le
  refine ⟨(div_le_div_iff₀ (sq_pos_of_pos hμF) (by positivity)).mpr
    (by nlinarith [fedNpgAdmmStepsize_pos hμF hG hLJ hLw, sq_nonneg η]),
    by nlinarith [(pow_le_pow_left₀ hμF.le hμG 2).trans_eq (by ring : (G ^ 2) ^ 2 = G ^ 4)]⟩
theorem fedNpgAdmmStepsize_contraction_bounds {μF G LJ Lw : ℝ} (hμF : 0 < μF) (hG : 0 < G)
    (hLJ : 0 ≤ LJ) (hLw : 0 ≤ Lw) :
    let η := fedNpgAdmmStepsize μF G LJ Lw
    (58 * G ^ 2 * Lw ^ 2 / μF) * η ^ 2 ≤ μF / (16 * G ^ 2) ∧
      (928 * G ^ 6 * Lw ^ 2 / μF ^ 4) * η ^ 3 ≤ η / (8 * G ^ 2) := by
  intro η; have hG2 := sq_pos_of_pos hG; have hη : 0 < η := fedNpgAdmmStepsize_pos hμF hG hLJ hLw
  have hb1 : 32 * G ^ 2 * Lw * η ≤ μF := by
    nlinarith [stepsize_mul_le (x := 32 * μF * G ^ 2 * Lw) hG hLJ hLw
      (by linarith [show 0 ≤ 8 * G ^ 2 * (7 * G ^ 2 + LJ) + 90 * G ^ 4 * Lw by positivity]) hμF.le]
  have hb2 : 90 * G ^ 4 * Lw * η ≤ μF ^ 2 := stepsize_mul_le hG hLJ hLw
    (by linarith [show 0 ≤ 8 * G ^ 2 * (7 * G ^ 2 + LJ) + 32 * μF * G ^ 2 * Lw by positivity])
    hμF.le
  refine ⟨(div_mul_eq_mul_div _ _ _).trans_le ((div_le_div_iff₀ hμF (by positivity)).mpr
    (by nlinarith [pow_le_pow_left₀ (by positivity) hb1 2, sq_nonneg (G ^ 2 * Lw * η)])),
    (div_mul_eq_mul_div _ _ _).trans_le ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by nlinarith [pow_le_pow_left₀ (by positivity) hb2 2,
        show 0 ≤ η * (G ^ 8 * Lw ^ 2 * η ^ 2) by positivity]))⟩
private theorem tracking_young_algebra {μF G : ℝ} (hμF : 0 < μF) (hμG : μF ≤ G ^ 2) :
    let c := μF / (28 * G ^ 2); let q := 1 - μF / (4 * G ^ 2)
    (1 + c) ^ 3 * q ≤ (1 + (7 / 2) * c) * (1 - 7 * c) ∧
      (1 + (7 / 2) * c) * (1 - 7 * c) ≤ 1 - μF / (8 * G ^ 2) ∧ (1 + c) ^ 2 * q ≤ 1 ∧
      (1 + c) * (1 + c⁻¹) * q + (1 + c⁻¹) ≤ 60 * G ^ 2 / μF ∧ 2 * (1 + c⁻¹) ≤ 58 * G ^ 2 / μF := by
  intro c q; have hG2 := hμF.trans_le hμG; have hc_pos : 0 < c := div_pos hμF (by positivity)
  have hc_le : c ≤ 1 / 28 := by
    linarith [(div_le_one hG2).mpr hμG, (show c = (1 / 28) * (μF / G ^ 2) by dsimp only [c]; ring)]
  have hq_eq : q = 1 - 7 * c := (by dsimp only [q, c]; ring); have hq0 : 0 ≤ q := by linarith
  have hcube : (1 + c) ^ 3 ≤ 1 + (7 / 2) * c := by
    nlinarith [sq_nonneg c, mul_le_mul_of_nonneg_left hc_le hc_pos.le,
      mul_le_mul_of_nonneg_left hc_le (sq_nonneg c),
      (show (1 + c) ^ 3 = 1 + 3 * c + 3 * c ^ 2 + c ^ 3 by ring)]
  have hprod2 : (1 + (7 / 2) * c) * (1 - 7 * c) ≤ 1 - μF / (8 * G ^ 2) := by
    nlinarith [sq_nonneg c, (show (7 / 2 : ℝ) * c = μF / (8 * G ^ 2) by dsimp only [c]; ring)]
  have hcinv : c⁻¹ = 28 * (G ^ 2 / μF) := by dsimp only [c]; field_simp [hμF.ne', hG2.ne']
  have h1cinv_le : 1 + c⁻¹ ≤ 29 * (G ^ 2 / μF) := by rw [hcinv]; linarith [(one_le_div hμF).mpr hμG]
  have hq_mul : (1 + c) * (1 + c⁻¹) * q ≤ 31 * (G ^ 2 / μF) :=
    (mul_le_mul_of_nonneg_left (by rw [hq_eq]; linarith : q ≤ 1) (by positivity)).trans
      (by rw [show (1 + c) * (1 + c⁻¹) = 2 + c + c⁻¹ by field_simp [hc_pos.ne']; ring, hcinv]
          linarith [(one_le_div hμF).mpr hμG])
  have hsq_q : (1 + c) ^ 2 * q ≤ 1 := by
    have hp1 : (1 + c) ^ 3 * q ≤ (1 + (7 / 2) * c) * (1 - 7 * c) := by
      rw [← hq_eq]; exact mul_le_mul_of_nonneg_right hcube hq0
    linarith [mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (1 + c)] :
      (1 + c) ^ 2 ≤ (1 + c) ^ 3) hq0, show 0 ≤ μF / (8 * G ^ 2) by positivity]
  exact ⟨by rw [← hq_eq]; exact mul_le_mul_of_nonneg_right hcube hq0, hprod2, hsq_q,
    (add_le_add hq_mul h1cinv_le).trans_eq (by ring),
    (mul_le_mul_of_nonneg_left h1cinv_le zero_le_two).trans_eq (by ring)⟩

section ConstRunTracking
variable [Nonempty ι] {μF G : ℝ} (hμF : 0 < μF) (hG : 0 < G) (hμG : μF ≤ G ^ 2)
  (Hseq : ℕ → ι → Mat d) (gseq : ℕ → ι → Euc d) (st0 : FedNpgAdmmIterate ι d)
  (hy0 : st0.y = serverUpdate st0.yi) (hlam0 : ∑ i : ι, st0.lam i = 0)
  (hH_psd : ∀ k i, (Hseq k i).PosSemidef)
  (hH_low : ∀ k i v, μF * ‖v‖ ^ 2 ≤ ⟪v, matVec (Hseq k i) v⟫)
  (hH_high : ∀ k i v, ⟪v, matVec (Hseq k i) v⟫ ≤ G ^ 2 * ‖v‖ ^ 2)
include hμF hG hμG hy0 hlam0 hH_psd hH_low hH_high
theorem admm_constRun_post_error_le {η : ℝ} (wStar : Euc d → Euc d) (k : ℕ) :
    let st := fedNpgAdmmConstRun Hseq gseq (G ^ 2) η st0
    let c := μF / (28 * G ^ 2); let q := 1 - μF / (4 * G ^ 2)
    let E_k := admmInitError G (st k) (wStar (st k).theta)
    let E_post := admmInitError G (st (k + 1)) (wStar (st k).theta)
    let δ_k := admmStatError G (Hseq k) (gseq k) (wStar (st k).theta)
    E_post ≤ (1 + c) ^ 2 * q * E_k + (60 * G ^ 2 / μF) * δ_k ∧ E_post ≤ E_k + (60 * G ^ 2 / μF) *
      δ_k ∧ ‖(st (k + 1)).y - wStar (st k).theta‖ ^ 2 ≤ E_post := by
  intro st c q E_k E_post δ_k; have hc_pos : 0 < c := div_pos hμF (by positivity)
  have halg := tracking_young_algebra hμF hμG; dsimp only at halg
  have hinv_k := fedNpgAdmmConstRun_sum_dual_eq_zero Hseq gseq (G ^ 2) η st0 hy0 hlam0 (k + 1)
  let lamPost_k := fun i ↦ dualUpdate ((st k).lam i) ((st k).yi i) (st k).y (G ^ 2)
  have hlamPost_eq : (st (k + 1)).lam = lamPost_k := by
    dsimp only [st, lamPost_k]; rw [fedNpgAdmmConstRun_succ, fedNpgAdmmConstStep_lam]
  have hcontr := consensus_admm_primal_dual_contraction hμF hG hμG (gseq k) (hH_psd k)
    (hH_low k) (hH_high k) (st k).y (show ∑ i : ι, lamPost_k i = 0 by
      rw [← hlamPost_eq]; exact hinv_k.2)
  let wHat := matVec (∑ i : ι, Hseq k i)⁻¹ (∑ i : ι, gseq k i)
  let lamHat := admmOptimalDual (Hseq k) (gseq k) wHat
  let lamPost_next :=
    fun i ↦ dualUpdate ((st (k + 1)).lam i) ((st (k + 1)).yi i) (st (k + 1)).y (G ^ 2)
  have hcontr' : admmPrimalDualError G (st (k + 1)).y lamPost_next wHat lamHat ≤
      q * admmPrimalDualError G (st k).y lamPost_k wHat lamHat := by
    dsimp only [lamPost_next]; rw [hlamPost_eq, hinv_k.1, show (st (k + 1)).yi =
      fun i ↦ agentUpdate (Hseq k i) (gseq k i) (st k).y (lamPost_k i) (G ^ 2) by
        dsimp only [st, lamPost_k]; rw [fedNpgAdmmConstRun_succ, fedNpgAdmmConstStep_yi]]
    exact hcontr
  have htri1 := admmPrimalDualError_triangle_young G (st (k + 1)).y lamPost_next wHat lamHat
    (wStar (st k).theta) 0 hc_pos
  have htri2 := admmPrimalDualError_triangle_young G (st k).y lamPost_k
    (wStar (st k).theta) 0 wHat lamHat hc_pos
  rw [show admmPrimalDualError G (st (k + 1)).y lamPost_next (wStar (st k).theta) 0 = E_post
    from rfl, show admmPrimalDualError G wHat lamHat (wStar (st k).theta) 0 = δ_k by
      rw [admmPrimalDualError_symm]; rfl] at htri1
  rw [show admmPrimalDualError G (st k).y lamPost_k (wStar (st k).theta) 0 = E_k from rfl,
    show admmPrimalDualError G (wStar (st k).theta) 0 wHat lamHat = δ_k from rfl] at htri2
  have hq0 : 0 ≤ q := by dsimp only [q]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hE_post_bound : E_post ≤ (1 + c) ^ 2 * q * E_k + (60 * G ^ 2 / μF) * δ_k := by
    have hm := mul_le_mul_of_nonneg_right halg.2.2.2.1
      (admmStatError_nonneg G (Hseq k) (gseq k) (wStar (st k).theta))
    have hc1q0 : 0 ≤ (1 + c) * q := mul_nonneg (by linarith) hq0
    dsimp only [c, q, δ_k] at hm htri1 htri2 hcontr' hc1q0 ⊢
    linarith [mul_le_mul_of_nonneg_left hcontr' (by positivity : 0 ≤ 1 + μF / (28 * G ^ 2)),
      mul_le_mul_of_nonneg_left htri2 hc1q0]
  refine ⟨hE_post_bound, ?_, norm_sub_sq_le_admmPrimalDualError _ _ _ _ _⟩
  have hm := mul_le_mul_of_nonneg_right halg.2.2.1
    (admmInitError_nonneg G (st k) (wStar (st k).theta))
  dsimp only [c, q, E_k] at hm hE_post_bound ⊢; linarith
theorem admm_constRun_tracking_recursion {Lw η : ℝ}
    (hstep_w : (58 * G ^ 2 * Lw ^ 2 / μF) * η ^ 2 ≤ μF / (16 * G ^ 2))
    {wStar grad : Euc d → Euc d} (hw_lip : ∀ θ₁ θ₂, ‖wStar θ₁ - wStar θ₂‖ ≤ Lw * ‖θ₁ - θ₂‖)
    (hw_norm : ∀ θ, ‖wStar θ‖ ≤ μF⁻¹ * ‖grad θ‖) (k : ℕ) :
    let st := fedNpgAdmmConstRun Hseq gseq (G ^ 2) η st0
    admmInitError G (st (k + 1)) (wStar (st (k + 1)).theta) ≤
      (1 - μF / (16 * G ^ 2)) * admmInitError G (st k) (wStar (st k).theta) +
        (58 * G ^ 2 * Lw ^ 2 * η ^ 2 / μF ^ 3) * ‖grad (st k).theta‖ ^ 2 +
        (120 * G ^ 2 / μF) * admmStatError G (Hseq k) (gseq k) (wStar (st k).theta) := by
  intro st; set c := μF / (28 * G ^ 2); set q := 1 - μF / (4 * G ^ 2); have hG2 := sq_pos_of_pos hG
  have halg := tracking_young_algebra hμF hμG; dsimp only at halg
  have hpost := admm_constRun_post_error_le hμF hG hμG Hseq gseq st0 hy0 hlam0
    hH_psd hH_low hH_high (η := η) wStar k; dsimp only at hpost
  have hc_pos : 0 < c := div_pos hμF (by positivity)
  set E_post := admmInitError G (st (k + 1)) (wStar (st k).theta)
  set E_next := admmInitError G (st (k + 1)) (wStar (st (k + 1)).theta)
  set δ_k := admmStatError G (Hseq k) (gseq k) (wStar (st k).theta)
  have hpost3 : ‖(st (k + 1)).y - wStar (st k).theta‖ ^ 2 ≤ E_post := hpost.2.2
  have hE_next_tri : E_next ≤
      (1 + c) * E_post + (1 + c⁻¹) * ‖wStar (st (k + 1)).theta - wStar (st k).theta‖ ^ 2 := by
    have htri := admmPrimalDualError_triangle_young G (st (k + 1)).y
      (fun i ↦ dualUpdate ((st (k + 1)).lam i) ((st (k + 1)).yi i) (st (k + 1)).y (G ^ 2))
      (wStar (st k).theta) 0 (wStar (st (k + 1)).theta) 0 hc_pos
    rwa [admmPrimalDualError_zero_dual, norm_sub_rev (wStar (st k).theta)] at htri
  have hθ_sq : ‖(st (k + 1)).theta - (st k).theta‖ ^ 2 = η ^ 2 * ‖(st (k + 1)).y‖ ^ 2 := by
    rw [show (st (k + 1)).theta - (st k).theta = η • (st (k + 1)).y by
      dsimp only [st]
      rw [fedNpgAdmmConstRun_succ, fedNpgAdmmConstStep_theta, fedNpgAdmmConstStep_y]; abel,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hw_diff_sq : ‖wStar (st (k + 1)).theta - wStar (st k).theta‖ ^ 2 ≤
      Lw ^ 2 * η ^ 2 * (2 * E_post + (2 / μF ^ 2) * ‖grad (st k).theta‖ ^ 2) := by
    have hy := norm_add_sq_le_young
      ((st (k + 1)).y - wStar (st k).theta) (wStar (st k).theta) zero_lt_one
    rw [sub_add_cancel] at hy; norm_num at hy
    have hw_sq : 2 * ‖wStar (st k).theta‖ ^ 2 ≤ (2 / μF ^ 2) * ‖grad (st k).theta‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hw_norm _) 2)
        zero_le_two).trans_eq (by field_simp [hμF.ne'])
    exact (pow_le_pow_left₀ (norm_nonneg _) (hw_lip _ _) 2).trans (by
      rw [mul_pow, hθ_sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h58_post := (mul_le_mul_of_nonneg_right halg.2.2.2.2
    (by positivity : 0 ≤ Lw ^ 2 * η ^ 2)).trans (by convert hstep_w using 1; ring)
  have h58_grad := (mul_le_mul_of_nonneg_right halg.2.2.2.2
    (by positivity : 0 ≤ Lw ^ 2 * η ^ 2 / μF ^ 2)).trans_eq (by field_simp [hμF.ne'] :
      (58 * G ^ 2 / μF) * (Lw ^ 2 * η ^ 2 / μF ^ 2) = 58 * G ^ 2 * Lw ^ 2 * η ^ 2 / μF ^ 3)
  have hstep_mid : E_next ≤ (1 + c + μF / (16 * G ^ 2)) * E_post +
      (58 * G ^ 2 * Lw ^ 2 * η ^ 2 / μF ^ 3) * ‖grad (st k).theta‖ ^ 2 := by
    have hp := admmInitError_nonneg G (st (k + 1)) (wStar (st k).theta)
    linarith [mul_le_mul_of_nonneg_left hw_diff_sq (by positivity : 0 ≤ 1 + c⁻¹),
      mul_le_mul_of_nonneg_right h58_post hp,
      mul_le_mul_of_nonneg_right h58_grad (sq_nonneg ‖grad (st k).theta‖),
      (show (1 + c⁻¹) * (Lw ^ 2 * η ^ 2 * (2 * E_post + (2 / μF ^ 2) * ‖grad (st k).theta‖ ^ 2)) =
        (2 * (1 + c⁻¹) * (Lw ^ 2 * η ^ 2)) * E_post +
          (2 * (1 + c⁻¹) * (Lw ^ 2 * η ^ 2 / μF ^ 2)) * ‖grad (st k).theta‖ ^ 2 by ring)]
  have hcoef_le2 : 1 + c + μF / (16 * G ^ 2) ≤ 2 := by
    linarith [(div_le_one hG2).mpr hμG,
      (show c + μF / (16 * G ^ 2) = (11 / 112) * (μF / G ^ 2) by dsimp only [c]; ring)]
  have hcoef_E : (1 + c + μF / (16 * G ^ 2)) * ((1 + c) ^ 2 * q) ≤ 1 - μF / (16 * G ^ 2) := by
    linarith [halg.1.trans halg.2.1, (mul_le_mul_of_nonneg_left halg.2.2.1
      (by positivity : 0 ≤ μF / (16 * G ^ 2))).trans_eq (mul_one _),
      (show (1 + c + μF / (16 * G ^ 2)) * ((1 + c) ^ 2 * q) =
        (1 + c) ^ 3 * q + (μF / (16 * G ^ 2)) * ((1 + c) ^ 2 * q) by ring),
      (show 1 - μF / (8 * G ^ 2) + μF / (16 * G ^ 2) = 1 - μF / (16 * G ^ 2) by ring)]
  linarith [mul_le_mul_of_nonneg_left hpost.1 (by positivity : 0 ≤ 1 + c + μF / (16 * G ^ 2)),
    mul_le_mul_of_nonneg_right hcoef_E (admmInitError_nonneg G (st k) (wStar (st k).theta)),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le2
      (by positivity : 0 ≤ 60 * G ^ 2 / μF))
        (admmStatError_nonneg G (Hseq k) (gseq k) (wStar (st k).theta)),
    (show 2 * (60 * G ^ 2 / μF) * δ_k = (120 * G ^ 2 / μF) * δ_k by ring)]
end ConstRunTracking
end PrimalDualTracking

open MeasureTheory

section ComplexityDefinitions
/-- Constant `FedNPG-ADMM` step size instantiated at the MDP smoothness and NPG Lipschitz bounds. -/
noncomputable def mdpAdmmStepsize (M G R γ μF : ℝ) : ℝ :=
  fedNpgAdmmStepsize μF G (smoothnessConst M G R γ) (npgDirLipschitzConst M G R γ μF)
theorem mdpAdmmStepsize_def (M G R γ μF : ℝ) : mdpAdmmStepsize M G R γ μF =
    fedNpgAdmmStepsize μF G (smoothnessConst M G R γ) (npgDirLipschitzConst M G R γ μF) := by rfl
/-- Exact policy gradient `∇ J(θ)` of a discounted MDP at policy `π` and score `score`. -/
noncomputable def mdpPolicyGrad {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ) (γ : ℝ) (ρ : Measure S)
    (π : S → PMF A) (score : S → A → Euc d) : Euc d :=
  policyGradFromVisitation γ (visitationMeasure P γ ρ π) (advantage P r γ π) score
theorem mdpPolicyGrad_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ) (γ : ℝ) (ρ : Measure S)
    (π : S → PMF A) (score : S → A → Euc d) :
    mdpPolicyGrad P r γ ρ π score =
      policyGradFromVisitation γ (visitationMeasure P γ ρ π) (advantage P r γ π) score := by rfl
/-- Exact natural policy gradient direction `w_⋆ = F⁻¹ ∇ J` of a discounted MDP. -/
noncomputable def mdpExactNpgDir {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ) (γ : ℝ) (ρ : Measure S)
    (π : S → PMF A) (score : S → A → Euc d) : Euc d :=
  exactNpgDir (fisherMatrix (visitationMeasure P γ ρ π) score) (mdpPolicyGrad P r γ ρ π score)
theorem mdpExactNpgDir_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    (P : ProbabilityTheory.Kernel (S × A) S) (r : S → A → ℝ) (γ : ℝ) (ρ : Measure S)
    (π : S → PMF A) (score : S → A → Euc d) :
    mdpExactNpgDir P r γ ρ π score = exactNpgDir (fisherMatrix (visitationMeasure P γ ρ π) score)
      (mdpPolicyGrad P r γ ρ π score) := by rfl
/-- Explicit outer iteration constant `C_K` scaling as `O((1 - γ)⁻⁴)` in `K ≥ C_K / ε`. -/
noncomputable def fedNpgAdmmIterConst (M G R γ μF E0 : ℝ) : ℝ :=
  let LJ := smoothnessConst M G R γ; let Lw := npgDirLipschitzConst M G R γ μF
  let η := fedNpgAdmmStepsize μF G LJ Lw; 8 * G ^ 2 * (R / (1 - γ) + (16 * G ^ 4 / μF) * η * E0) / η
theorem fedNpgAdmmIterConst_def (M G R γ μF E0 : ℝ) : fedNpgAdmmIterConst M G R γ μF E0 =
    let LJ := smoothnessConst M G R γ; let Lw := npgDirLipschitzConst M G R γ μF
    let η := fedNpgAdmmStepsize μF G LJ Lw
    8 * G ^ 2 * (R / (1 - γ) + (16 * G ^ 4 / μF) * η * E0) / η := by rfl
theorem fedNpgAdmmIterConst_nonneg {M G R γ μF E0 : ℝ} (hM : 0 ≤ M) (hG : 0 < G) (hR : 0 ≤ R)
    (hγ1 : γ < 1) (hμF : 0 < μF) (hE0 : 0 ≤ E0) : 0 ≤ fedNpgAdmmIterConst M G R γ μF E0 := by
  have hη := fedNpgAdmmStepsize_pos hμF hG (smoothnessConst_nonneg (G := G) hM hR hγ1)
    (npgDirLipschitzConst_nonneg hM hG.le hR hγ1 hμF)
  have := sub_pos.mpr hγ1; rw [fedNpgAdmmIterConst_def]; dsimp only; positivity
/-- Stepsize `η = μ_F^2 / (4 * G^2 * (L_J + 1))` for multi-step `T`-inner-round `FedNPG-ADMM`. -/
noncomputable def mdpMultiStepStepsize (M G R γ μF : ℝ) : ℝ :=
  μF ^ 2 / (4 * G ^ 2 * (smoothnessConst M G R γ + 1))
theorem mdpMultiStepStepsize_def (M G R γ μF : ℝ) :
    mdpMultiStepStepsize M G R γ μF = μF ^ 2 / (4 * G ^ 2 * (smoothnessConst M G R γ + 1)) := by rfl
theorem mdpMultiStepStepsize_pos {M G R γ μF : ℝ} (hM : 0 ≤ M) (hG : 0 < G) (hR : 0 ≤ R)
    (hγ1 : γ < 1) (hμF : 0 < μF) : 0 < mdpMultiStepStepsize M G R γ μF := by
  have hLJ := smoothnessConst_nonneg (G := G) hM hR hγ1
  rw [mdpMultiStepStepsize_def]; positivity
/-- Outer iteration constant `C_K = 8 * G^2 * (R / (1 - γ)) / η` (`O((1 - γ)⁻⁴)`) for multi-step
`FedNPG-ADMM`. -/
noncomputable def fedNpgAdmmMultiIterConst (M G R γ μF : ℝ) : ℝ :=
  8 * G ^ 2 * (R / (1 - γ)) / mdpMultiStepStepsize M G R γ μF
theorem fedNpgAdmmMultiIterConst_def (M G R γ μF : ℝ) :
    fedNpgAdmmMultiIterConst M G R γ μF =
      8 * G ^ 2 * (R / (1 - γ)) / mdpMultiStepStepsize M G R γ μF := by rfl
theorem fedNpgAdmmMultiIterConst_nonneg {M G R γ μF : ℝ} (hM : 0 ≤ M) (hG : 0 < G) (hR : 0 ≤ R)
    (hγ1 : γ < 1) (hμF : 0 < μF) : 0 ≤ fedNpgAdmmMultiIterConst M G R γ μF := by
  have hη := mdpMultiStepStepsize_pos hM hG hR hγ1 hμF
  have := sub_pos.mpr hγ1; rw [fedNpgAdmmMultiIterConst_def]; positivity
/-- Per-agent batch-size constant `C_B = 197888 * G^14 * R^2 / μ_F^6` for multi-step `FedNPG-ADMM`
with damped empirical Fisher (`B ≥ C_B / (N * (1 - γ)^4 * ε)`). -/
noncomputable def fedNpgAdmmMultiBatchConst (G R μF : ℝ) : ℝ :=
  197888 * G ^ 14 * R ^ 2 / μF ^ 6
theorem fedNpgAdmmMultiBatchConst_def (G R μF : ℝ) :
    fedNpgAdmmMultiBatchConst G R μF = 197888 * G ^ 14 * R ^ 2 / μF ^ 6 := by rfl
theorem fedNpgAdmmMultiBatchConst_nonneg (G R μF : ℝ) :
    0 ≤ fedNpgAdmmMultiBatchConst G R μF := by
  rw [fedNpgAdmmMultiBatchConst_def]; positivity
/-- Inner-ADMM prefactor `C_T = 416 * G^6 * R^2 / (μ_F^2 * (1 - γ)^4)` in
`T ≥ (72 * G^2 / μ_F) * log(max 1 (C_T / ε))`. -/
noncomputable def fedNpgAdmmInnerRoundsConst (G R γ μF : ℝ) : ℝ :=
  416 * G ^ 6 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4)
theorem fedNpgAdmmInnerRoundsConst_def (G R γ μF : ℝ) :
    fedNpgAdmmInnerRoundsConst G R γ μF = 416 * G ^ 6 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4) := by rfl
theorem fedNpgAdmmInnerRoundsConst_nonneg (G R γ μF : ℝ) :
    0 ≤ fedNpgAdmmInnerRoundsConst G R γ μF := by
  rw [fedNpgAdmmInnerRoundsConst_def]; positivity
/-- Logarithmic inner-round sufficiency: `T ≥ (72 * G^2 / μ_F) * log(max 1 (C / ε))` guarantees
`(1 - μ_F / (72 * G^2))^T * C ≤ ε`. -/
theorem inner_rounds_contraction_le {μF G C eps : ℝ} (hμF : 0 < μF) (hG : 0 < G) (hμG : μF ≤ G ^ 2)
    (hC : 0 ≤ C) (heps : 0 < eps) {T : ℕ}
    (hT : (72 * G ^ 2 / μF) * Real.log (max 1 (C / eps)) ≤ (T : ℝ)) :
    (1 - μF / (72 * G ^ 2)) ^ T * C ≤ eps := by
  have hq0 : 0 ≤ 1 - μF / (72 * G ^ 2) := by
    have : μF / (72 * G ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hμG, hG]
    linarith only [this]
  have hq1 : 1 - μF / (72 * G ^ 2) ≤ 1 := by
    linarith only [div_pos hμF (by positivity : 0 < 72 * G ^ 2)]
  by_cases hCe : C ≤ eps
  · calc (1 - μF / (72 * G ^ 2)) ^ T * C ≤ 1 * C :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1) hC
      _ ≤ eps := by linarith only [hCe]
  · push Not at hCe
    have h1lt : 1 < C / eps := (one_lt_div heps).mpr hCe
    have hmax : max 1 (C / eps) = C / eps := max_eq_right h1lt.le
    rw [hmax] at hT
    have hlog_le : Real.log (C / eps) ≤ (μF / (72 * G ^ 2)) * (T : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ μF / (72 * G ^ 2))
      have hcancel : (μF / (72 * G ^ 2)) * ((72 * G ^ 2 / μF) * Real.log (C / eps)) =
          Real.log (C / eps) := by field_simp [hμF.ne', hG.ne']
      linarith only [hm, hcancel]
    have hexp1 : 1 - μF / (72 * G ^ 2) ≤ Real.exp (-(μF / (72 * G ^ 2))) := by
      have h := Real.add_one_le_exp (-(μF / (72 * G ^ 2))); linarith only [h]
    have hpow : (1 - μF / (72 * G ^ 2)) ^ T ≤ Real.exp (-Real.log (C / eps)) := by
      calc (1 - μF / (72 * G ^ 2)) ^ T
          ≤ (Real.exp (-(μF / (72 * G ^ 2)))) ^ T := pow_le_pow_left₀ hq0 hexp1 T
        _ = Real.exp ((T : ℝ) * (-(μF / (72 * G ^ 2)))) := (Real.exp_nat_mul _ T).symm
        _ ≤ Real.exp (-Real.log (C / eps)) := by
            apply Real.exp_le_exp.mpr; linarith only [hlog_le]
    have hexp_val : Real.exp (-Real.log (C / eps)) = eps / C := by
      rw [Real.exp_neg, Real.exp_log (div_pos (heps.trans hCe) heps), inv_div]
    rw [hexp_val] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow hC
    rwa [div_mul_cancel₀ _ (heps.trans hCe).ne'] at hmul
theorem fedNpgAdmmIterConst_sufficient {S A ι : Type*} [MeasurableSpace S] [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype ι] {d : ℕ}
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {r : S → A → ℝ} {M G R γ μF E0 eps : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (hM0 : 0 ≤ M) (hG : 0 < G) (hμF : 0 < μF) (heps : 0 < eps)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    (π : Euc d → S → PMF A) (st0 : FedNpgAdmmIterate ι d)
    (hπ_meas : ∀ a, Measurable (fun s ↦ (π st0.theta s a).toReal))
    (wStar0 : Euc d) (hE0 : admmInitError G st0 wStar0 ≤ E0) {K : ℕ}
    (hK : fedNpgAdmmIterConst M G R γ μF E0 / eps ≤ (K : ℝ)) :
    let η := mdpAdmmStepsize M G R γ μF
    8 * G ^ 2 * (optimalReturn P r γ ρ - expectedReturn P r γ ρ (π st0.theta) +
        (16 * G ^ 4 / μF) * η * admmInitError G st0 wStar0) ≤ (K : ℝ) * η * eps := by
  intro η
  obtain ⟨s₀⟩ := Measure.nonempty_of_neZero ρ
  obtain ⟨a₀, _⟩ := (π st0.theta s₀).support_nonempty
  have : Nonempty A := ⟨a₀⟩
  have hR0 : 0 ≤ R := (hr0 s₀ a₀).trans (hrR s₀ a₀)
  have hη : 0 < η := fedNpgAdmmStepsize_pos hμF hG (smoothnessConst_nonneg (G := G) hM0 hR0 hγ1)
    (npgDirLipschitzConst_nonneg hM0 hG.le hR0 hγ1 hμF)
  have hm : 8 * G ^ 2 * (R / (1 - γ) + (16 * G ^ 4 / μF) * η * E0) ≤ (K : ℝ) * eps * η := by
    have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ heps).mp hK) hη.le
    dsimp only [η] at h1 hη ⊢; rw [fedNpgAdmmIterConst_def] at h1; dsimp only at h1
    rw [mdpAdmmStepsize_def] at h1 hη ⊢; rwa [div_mul_cancel₀ _ hη.ne'] at h1
  linarith [mul_le_mul_of_nonneg_left (add_le_add
    (optimalReturn_sub_expectedReturn_le P hγ0 hγ1 hr0 hrR hr_meas ρ (π st0.theta) hπ_meas)
    (mul_le_mul_of_nonneg_left hE0 (by positivity : 0 ≤ (16 * G ^ 4 / μF) * η)))
    (by positivity : 0 ≤ 8 * G ^ 2)]
/-- Total environment samples per agent over `K` outer iterations with batch size `B`. -/
def fedNpgAdmmTotalSamplesPerAgent (K B : ℕ) : ℕ := K * B
theorem fedNpgAdmmTotalSamplesPerAgent_def (K B : ℕ) :
    fedNpgAdmmTotalSamplesPerAgent K B = K * B := by rfl
/-- Total scalars communicated per agent in one-step `FedNPG-ADMM` over `K` outer rounds. -/
def fedNpgAdmmOneStepCommPerAgent (K d : ℕ) : ℕ := K * (2 * d)
theorem fedNpgAdmmOneStepCommPerAgent_def (K d : ℕ) :
    fedNpgAdmmOneStepCommPerAgent K d = K * (2 * d) := by rfl
/-- Total scalars communicated per agent in multi-step `FedNPG-ADMM` over `K` outer and `T` inner
ADMM rounds. -/
def fedNpgAdmmTotalCommPerAgent (K T d : ℕ) : ℕ := K * T * (2 * d)
theorem fedNpgAdmmTotalCommPerAgent_def (K T d : ℕ) :
    fedNpgAdmmTotalCommPerAgent K T d = K * T * (2 * d) := by rfl
/-- Total scalars communicated per agent in standard `FedNPG` over `K` outer rounds. -/
def fedNpgTotalCommPerAgent (K d : ℕ) : ℕ := K * (d + d ^ 2)
theorem fedNpgTotalCommPerAgent_def (K d : ℕ) :
    fedNpgTotalCommPerAgent K d = K * (d + d ^ 2) := by rfl
end ComplexityDefinitions

private theorem continuous_of_norm_sub_le {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) : Continuous f := by
  rw [Metric.continuous_iff]; intro x ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩; rw [dist_eq_norm] at hy ⊢
  calc ‖f y - f x‖ ≤ L * ‖y - x‖ := hf y x
    _ ≤ (L + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private theorem measurable_fedNpgAdmmConstRun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {d : ℕ} {Hseq : Ω → ℕ → ι → Mat d} {gseq : Ω → ℕ → ι → Euc d}
    (hH : ∀ k i, Measurable (fun ω ↦ Hseq ω k i))
    (hg : ∀ k i, Measurable (fun ω ↦ gseq ω k i)) (ρ η : ℝ) (st0 : FedNpgAdmmIterate ι d) :
    ∀ k : ℕ, Measurable (fun ω ↦ (fedNpgAdmmConstRun (Hseq ω) (gseq ω) ρ η st0 k).theta) ∧
      Measurable (fun ω ↦ (fedNpgAdmmConstRun (Hseq ω) (gseq ω) ρ η st0 k).y) ∧
      (∀ i, Measurable (fun ω ↦ (fedNpgAdmmConstRun (Hseq ω) (gseq ω) ρ η st0 k).yi i)) ∧
      (∀ i, Measurable (fun ω ↦ (fedNpgAdmmConstRun (Hseq ω) (gseq ω) ρ η st0 k).lam i))
  | 0 => by
    simp only [fedNpgAdmmConstRun_zero]
    exact ⟨measurable_const, measurable_const, fun _ ↦ measurable_const, fun _ ↦ measurable_const⟩
  | k + 1 => by
    rcases measurable_fedNpgAdmmConstRun hH hg ρ η st0 k with ⟨ihθ, ihy, ihyi, ihlam⟩
    let lamNext : Ω → ι → Euc d := fun ω i ↦ dualUpdate
      ((fedNpgAdmmConstRun (Hseq ω) (gseq ω) ρ η st0 k).lam i)
      ((fedNpgAdmmConstRun (Hseq ω) (gseq ω) ρ η st0 k).yi i)
      (fedNpgAdmmConstRun (Hseq ω) (gseq ω) ρ η st0 k).y ρ
    have hlam : ∀ i, Measurable (fun ω ↦ lamNext ω i) := fun i ↦ by
      dsimp only [lamNext]; simp_rw [dualUpdate_def]
      exact (ihlam i).add (((ihyi i).sub ihy).const_smul ρ)
    let yiNext : Ω → ι → Euc d := fun ω i ↦ agentUpdate (Hseq ω k i) (gseq ω k i)
      (fedNpgAdmmConstRun (Hseq ω) (gseq ω) ρ η st0 k).y (lamNext ω i) ρ
    have hyi : ∀ i, Measurable (fun ω ↦ yiNext ω i) := fun i ↦
      measurable_agentUpdate (hH k i) (hg k i) ihy (hlam i) ρ
    have hy : Measurable (fun ω ↦ serverUpdate (yiNext ω)) := by
      simp_rw [serverUpdate_def]
      exact (Finset.measurable_fun_sum Finset.univ fun i _ ↦ hyi i).const_smul
        ((Fintype.card ι : ℝ)⁻¹)
    simp only [fedNpgAdmmConstRun_succ, fedNpgAdmmConstStep_theta, fedNpgAdmmConstStep_y,
      fedNpgAdmmConstStep_yi, fedNpgAdmmConstStep_lam]
    exact ⟨ihθ.add (hy.const_smul η), hy, hyi, hlam⟩

private theorem measurable_fedNpgAdmmMultiStepRun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {d : ℕ} {Hseq : Ω → ℕ → ι → Mat d} {gseq : Ω → ℕ → ι → Euc d}
    (hH : ∀ k i, Measurable (fun ω ↦ Hseq ω k i))
    (hg : ∀ k i, Measurable (fun ω ↦ gseq ω k i)) (ρ η : ℝ) (T : ℕ) (θ0 : Euc d) :
    ∀ k : ℕ, Measurable (fun ω ↦ fedNpgAdmmMultiStepRun (Hseq ω) (gseq ω) ρ η T θ0 k)
  | 0 => by simp only [fedNpgAdmmMultiStepRun_zero]; exact measurable_const
  | k + 1 => by
    simp only [fedNpgAdmmMultiStepRun_succ, fedNpgAdmmMultiStep_def]
    exact (measurable_fedNpgAdmmMultiStepRun hH hg ρ η T θ0 k).add
      ((measurable_fst.comp (measurable_admmInnerRun (hH k) (hg k) ρ T)).const_smul η)

private theorem stationary_rate_of_telescoped {G μF η eps S_grad Δ0 S_stat : ℝ} {K : ℕ}
    (hG : 0 < G) (hμF : 0 < μF) (hη : 0 < η) (heps : 0 < eps) (hK_pos : 0 < K)
    (htel : (η / (4 * G ^ 2)) * S_grad ≤ Δ0 + (1980 * G ^ 6 / μF ^ 2) * η * S_stat)
    (hstats : (1 / (K : ℝ)) * S_stat ≤ (μF ^ 2 / (15840 * G ^ 8)) * eps)
    (hK_bound : 8 * G ^ 2 * Δ0 ≤ (K : ℝ) * η * eps) : (1 / (K : ℝ)) * S_grad ≤ eps := by
  have hG2 := sq_pos_of_pos hG; have hK : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hstats_sum : S_stat ≤ (K : ℝ) * ((μF ^ 2 / (15840 * G ^ 8)) * eps) := by
    linarith [mul_le_mul_of_nonneg_left hstats hK.le,
      (show (K : ℝ) * ((1 / (K : ℝ)) * S_stat) = S_stat by field_simp [hK.ne'])]
  have hterm_stats : (1980 * G ^ 6 / μF ^ 2) * η * S_stat ≤ (η / (8 * G ^ 2)) * (K : ℝ) * eps :=
    (mul_le_mul_of_nonneg_left hstats_sum (by positivity :
      0 ≤ (1980 * G ^ 6 / μF ^ 2) * η)).trans_eq (by field_simp [hμF.ne', hG2.ne']; ring)
  have hterm_init : Δ0 ≤ (η / (8 * G ^ 2)) * (K : ℝ) * eps := by
    rw [show (η / (8 * G ^ 2)) * (K : ℝ) * eps = ((K : ℝ) * η * eps) / (8 * G ^ 2) by ring,
      le_div_iff₀ (by positivity)]; linarith
  have htot : (η / (4 * G ^ 2)) * S_grad ≤ (η / (4 * G ^ 2)) * ((K : ℝ) * eps) := by
    linarith [heps, (show (η / (8 * G ^ 2)) * (K : ℝ) * eps +
      (η / (8 * G ^ 2)) * (K : ℝ) * eps = (η / (4 * G ^ 2)) * ((K : ℝ) * eps) by ring)]
  rw [one_div_mul_eq_div, div_le_iff₀ hK]; linarith [le_of_mul_le_mul_left htot (by positivity)]

private theorem agentEmpiricalFisher_unit {Ω ι : Type*} {d B : ℕ} (reg : ℝ)
    (sVec : Ω → ι → Fin B → Euc d) (ω : Ω) :
    agentEmpiricalFisher reg (fun _ : Unit ↦ sVec ω) () = agentEmpiricalFisher reg sVec ω :=
  funext fun _ ↦ by rw [agentEmpiricalFisher_def, agentEmpiricalFisher_def]

private theorem agentEmpiricalGrad_unit {Ω ι : Type*} {d B : ℕ} (γ : ℝ)
    (advHat : Ω → ι → Fin B → ℝ) (sVec : Ω → ι → Fin B → Euc d) (ω : Ω) :
    agentEmpiricalGrad γ (fun _ : Unit ↦ advHat ω) (fun _ : Unit ↦ sVec ω) () =
      agentEmpiricalGrad γ advHat sVec ω :=
  funext fun _ ↦ by rw [agentEmpiricalGrad_def, agentEmpiricalGrad_def]

private theorem integrable_norm_grad_sq {S A Ω : Type*} [MeasurableSpace S] [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℕ} (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {r : S → A → ℝ} {M G R γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a)) (hM0 : 0 ≤ M)
    (ρ : Measure S) [IsProbabilityMeasure ρ] {π : Euc d → S → PMF A}
    {score : Euc d → S → A → Euc d} (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hscore_meas : ∀ θ a, Measurable (fun s ↦ score θ s a))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ) (hG : ∀ θ s a, ‖score θ s a‖ ≤ G)
    (hM : ∀ θ₁ θ₂ s a, ‖score θ₁ s a - score θ₂ s a‖ ≤ M * ‖θ₁ - θ₂‖)
    {θ : Ω → Euc d} (hθ_meas : Measurable θ) :
    Integrable (fun ω ↦ ‖mdpPolicyGrad P r γ ρ (π (θ ω)) (score (θ ω))‖ ^ 2) μ := by
  obtain ⟨s₀⟩ := Measure.nonempty_of_neZero ρ; obtain ⟨a₀, _⟩ := (π 0 s₀).support_nonempty
  have : Nonempty A := ⟨a₀⟩
  have hcont := continuous_of_norm_sub_le (smoothnessConst_nonneg (G := G) hM0
    ((hr0 s₀ a₀).trans (hrR s₀ a₀)) hγ1) (norm_policyGrad_sub_le P hγ0 hγ1 hr0 hrR hM0 hr_meas ρ
    hπ_meas hscore_meas hgrad hG hM)
  exact Integrable.of_bound ((hcont.measurable.comp hθ_meas).norm.pow_const
    2).aestronglyMeasurable ((G * R / (1 - γ) ^ 2) ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_policyGrad_expectedReturn_le P hγ0 hγ1 hr0 hrR
        hr_meas ρ (π (θ ω)) (hπ_meas _) (hG _)) 2)

section MdpConvergenceAndComplexity
variable {S A ι : Type*} [MeasurableSpace S] [Finite A] [MeasurableSpace A]
  [MeasurableSingletonClass A] [Fintype ι] [Nonempty ι] {d : ℕ}
  (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
  {r : S → A → ℝ} {M G R γ μF : ℝ}
  (hd : 1 ≤ d) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
  (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
  (hM0 : 0 ≤ M) (hG_pos : 0 < G) (hμF : 0 < μF)
  (ρ : Measure S) [IsProbabilityMeasure ρ]
  {π : Euc d → S → PMF A} {score : Euc d → S → A → Euc d}
  (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
  (hscore_meas : ∀ θ a, Measurable (fun s ↦ score θ s a))
  (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
    (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ) (hG : ∀ θ s a, ‖score θ s a‖ ≤ G)
  (hM : ∀ θ₁ θ₂ s a, ‖score θ₁ s a - score θ₂ s a‖ ≤ M * ‖θ₁ - θ₂‖)
  (hF_low : ∀ θ (v : Euc d),
    μF * ‖v‖ ^ 2 ≤ ⟪v, matVec (fisherMatrix (visitationMeasure P γ ρ (π θ)) (score θ)) v⟫)
  (st0 : FedNpgAdmmIterate ι d) (hy0 : st0.y = serverUpdate st0.yi) (hlam0 : ∑ i : ι, st0.lam i = 0)
include hd hγ0 hγ1 hr0 hrR hr_meas hM0 hG_pos hμF hπ_meas hscore_meas hgrad hG hM hF_low hy0 hlam0

theorem fednpg_admm_mdp_k_step_bound (Hseq : ℕ → ι → Mat d) (gseq : ℕ → ι → Euc d)
    (hH_psd : ∀ k i, (Hseq k i).PosSemidef)
    (hH_low : ∀ k i v, μF * ‖v‖ ^ 2 ≤ ⟪v, matVec (Hseq k i) v⟫)
    (hH_high : ∀ k i v, ⟪v, matVec (Hseq k i) v⟫ ≤ G ^ 2 * ‖v‖ ^ 2) (K : ℕ) :
    let η := mdpAdmmStepsize M G R γ μF; let st := fedNpgAdmmConstRun Hseq gseq (G ^ 2) η st0
    let grad := fun θ ↦ mdpPolicyGrad P r γ ρ (π θ) (score θ)
    let wStar := fun θ ↦ mdpExactNpgDir P r γ ρ (π θ) (score θ)
    (η / (4 * G ^ 2)) * ∑ k ∈ Finset.range K, ‖grad (st k).theta‖ ^ 2 ≤
      optimalReturn P r γ ρ - expectedReturn P r γ ρ (π st0.theta) +
        (16 * G ^ 4 / μF) * η * admmInitError G st0 (wStar st0.theta) + (1980 * G ^ 6 / μF ^ 2) *
          η * ∑ k ∈ Finset.range K, admmStatError G (Hseq k) (gseq k) (wStar (st k).theta) := by
  intro η st grad wStar
  set LJ := smoothnessConst M G R γ; set Lw := npgDirLipschitzConst M G R γ μF
  set F := fun θ ↦ fisherMatrix (visitationMeasure P γ ρ (π θ)) (score θ)
  obtain ⟨s₀⟩ := Measure.nonempty_of_neZero ρ; obtain ⟨a₀, _⟩ := (π 0 s₀).support_nonempty
  have : Nonempty A := ⟨a₀⟩; have hG2 := sq_pos_of_pos hG_pos
  have hR0 : 0 ≤ R := (hr0 s₀ a₀).trans (hrR s₀ a₀)
  have hvis : ∀ θ, IsProbabilityMeasure (visitationMeasure P γ ρ (π θ)) := fun θ ↦
    isProbabilityMeasure_visitationMeasure P hγ0 hγ1 ρ (π θ) (hπ_meas θ)
  have hμG : μF ≤ G ^ 2 := have := hvis 0; muF_le_sq_of_quadratic_bounds hd (hF_low 0)
    (inner_fisherMatrix_le (integrable_fisherMatrix_entry_of_forall _ (hscore_meas 0) (hG 0))
      (hG 0))
  have hLJ0 := smoothnessConst_nonneg (G := G) hM0 hR0 hγ1
  have hLw0 := npgDirLipschitzConst_nonneg hM0 hG_pos.le hR0 hγ1 hμF
  have hη := fedNpgAdmmStepsize_pos hμF hG_pos hLJ0 hLw0
  have hsm := fedNpgAdmmStepsize_smooth_bounds hμF hG_pos hμG hLJ0 hLw0
  have hct := fedNpgAdmmStepsize_contraction_bounds hμF hG_pos hLJ0 hLw0
  have hL_J := hasLipschitzGrad_expectedReturn P hγ0 hγ1 hr0 hrR hM0 hr_meas ρ hπ_meas hscore_meas
    hgrad hG hM
  have hFinv_norm (θ : Euc d) : ‖matVec (F θ)⁻¹ (grad θ)‖ ≤ μF⁻¹ * ‖grad θ‖ :=
    norm_matVec_inv_le_of_quadratic_lower_bound (fisherMatrix_isHermitian _ _) hμF (hF_low θ) _
  have hw_norm (θ : Euc d) : ‖wStar θ‖ ≤ μF⁻¹ * ‖grad θ‖ := by
    dsimp only [wStar]; rw [mdpExactNpgDir_def, exactNpgDir_def]; exact hFinv_norm θ
  have hw_lip := norm_exactNpgDir_sub_le P hγ0 hγ1 hr0 hrR hM0 hr_meas hμF ρ hπ_meas hscore_meas
    hgrad hG hM hF_low
  set E : ℕ → ℝ := fun k ↦ admmInitError G (st k) (wStar (st k).theta)
  set δ : ℕ → ℝ := fun k ↦ admmStatError G (Hseq k) (gseq k) (wStar (st k).theta)
  set M_E : ℝ := (16 * G ^ 4 / μF) * η
  set Ψ : ℕ → ℝ := fun k ↦ expectedReturn P r γ ρ (π (st k).theta) - M_E * E k
  have hstep : ∀ k ∈ Finset.range K, (η / (4 * G ^ 2)) * ‖grad (st k).theta‖ ^ 2 ≤
      (Ψ (k + 1) - Ψ k) + (1980 * G ^ 6 / μF ^ 2) * η * δ k := by
    intro k _; have := hvis (st k).theta
    set E_post := admmInitError G (st (k + 1)) (wStar (st k).theta)
    have hasc := one_step_objective_ascent hL_J hμF hG_pos hη (st k).theta (st (k + 1)).theta
      (inner_matVec_inv_ge_of_quadratic_upper_bound (fisherMatrix_isHermitian _ _) hμF hG_pos
        (hF_low _) (inner_fisherMatrix_le (integrable_fisherMatrix_entry_of_forall _
          (hscore_meas _) (hG _)) (hG _)) _) (hFinv_norm _)
    have hpost := admm_constRun_post_error_le hμF hG_pos hμG Hseq gseq st0 hy0 hlam0 hH_psd
      hH_low hH_high (η := η) wStar k
    have hrec := admm_constRun_tracking_recursion hμF hG_pos hμG Hseq gseq st0 hy0 hlam0 hH_psd
      hH_low hH_high hct.1 hw_lip hw_norm k
    have hθ_err : ‖(st (k + 1)).theta - ((st k).theta + η • wStar (st k).theta)‖ ^ 2 ≤
        η ^ 2 * E_post := by
      rw [show (st (k + 1)).theta - ((st k).theta + η • wStar (st k).theta) =
        η • ((st (k + 1)).y - wStar (st k).theta) by dsimp only [st]; rw [fedNpgAdmmConstRun_succ,
          fedNpgAdmmConstStep_theta, fedNpgAdmmConstStep_y, smul_sub]; abel,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left hpost.2.2 (sq_nonneg η)
    have hη_pos : 0 < η := hη
    have hcoef_err : (G ^ 2 / (2 * η) + LJ) * η ^ 2 ≤ G ^ 2 * η := by
      have hid : (G ^ 2 / (2 * η) + LJ) * η ^ 2 = (G ^ 2 / 2 + η * LJ) * η := by
        rw [add_mul, show G ^ 2 / (2 * η) * η ^ 2 = (G ^ 2 / 2 * η) * (η / η) by ring,
          div_self hη_pos.ne', mul_one]
        ring
      rw [hid]
      have hsm2 : η * LJ ≤ G ^ 2 / 2 := hsm.2
      exact mul_le_mul_of_nonneg_right (by linarith [hsm2]) hη_pos.le
    have hLJη0 : 0 ≤ G ^ 2 / (2 * η) + LJ := by positivity
    have hm1 := (mul_le_mul_of_nonneg_left hθ_err hLJη0).trans
      (((by ring : _ = ((G ^ 2 / (2 * η) + LJ) * η ^ 2) * E_post)).trans_le
        (mul_le_mul_of_nonneg_right hcoef_err (admmInitError_nonneg G (st (k + 1)) _)))
    have hδ0 := admmStatError_nonneg G (Hseq k) (gseq k) (wStar (st k).theta)
    have h60_nn : 0 ≤ 60 * G ^ 4 / μF * η * δ k := by positivity
    have h60 : G ^ 2 * η * ((60 * G ^ 2 / μF) * δ k) ≤ (60 * G ^ 6 / μF ^ 2) * η * δ k :=
      ((by ring : _ = 1 * (60 * G ^ 4 / μF * η * δ k)).trans_le (mul_le_mul_of_nonneg_right
        ((one_le_div hμF).mpr hμG) h60_nn)).trans_eq (by field_simp [hμF.ne'])
    have hME_nn : 0 ≤ M_E := by dsimp only [M_E]; positivity
    dsimp only at hrec
    simp_rw [← mdpPolicyGrad_def, ← mdpExactNpgDir_def, ← mdpAdmmStepsize_def] at hrec
    have hM_rec := (mul_le_mul_of_nonneg_left hrec hME_nn).trans_eq
      (by dsimp only [M_E]; field_simp [hμF.ne', hG2.ne']; ring : M_E * _ = M_E * E k -
        G ^ 2 * η * E k + (928 * G ^ 6 * Lw ^ 2 / μF ^ 4) * η ^ 3 * ‖grad (st k).theta‖ ^ 2 +
          (1920 * G ^ 6 / μF ^ 2) * η * δ k)
    have hsm1 : LJ * η ^ 2 / μF ^ 2 ≤ η / (8 * G ^ 2) := hsm.1
    have hct2 : 928 * G ^ 6 * Lw ^ 2 / μF ^ 4 * η ^ 3 ≤ η / (8 * G ^ 2) := hct.2
    have hgrad_coef := mul_le_mul_of_nonneg_right (by
      linarith [hsm1, hct2, (show
        η / (2 * G ^ 2) - η / (8 * G ^ 2) - η / (8 * G ^ 2) = η / (4 * G ^ 2) by ring)] :
      η / (4 * G ^ 2) ≤ η / (2 * G ^ 2) - LJ * η ^ 2 / μF ^ 2 -
        (928 * G ^ 6 * Lw ^ 2 / μF ^ 4) * η ^ 3) (sq_nonneg ‖grad (st k).theta‖)
    rw [sub_mul] at hgrad_coef
    have hG2η : 0 ≤ G ^ 2 * η := mul_nonneg hG2.le hη.le
    have hpost1 := mul_le_mul_of_nonneg_left (hpost.2.1 : E_post ≤ E k + (60 * G ^ 2 / μF) * δ k)
      hG2η
    simp_rw [← mdpPolicyGrad_def, ← mdpExactNpgDir_def, ← mdpAdmmStepsize_def] at hasc
    dsimp only [Ψ, E, E_post, δ, st, wStar, grad, η, Lw, LJ, M_E] at *
    linarith [hasc, hm1, hpost1, h60, hM_rec, hgrad_coef, (show
      (60 * G ^ 6 / μF ^ 2) * mdpAdmmStepsize M G R γ μF *
          admmStatError G (Hseq k) (gseq k) (mdpExactNpgDir P r γ ρ
            (π (fedNpgAdmmConstRun Hseq gseq (G ^ 2) (mdpAdmmStepsize M G R γ μF) st0 k).theta)
            (score (fedNpgAdmmConstRun Hseq gseq (G ^ 2)
              (mdpAdmmStepsize M G R γ μF) st0 k).theta)) +
        (1920 * G ^ 6 / μF ^ 2) * mdpAdmmStepsize M G R γ μF *
          admmStatError G (Hseq k) (gseq k) (mdpExactNpgDir P r γ ρ
            (π (fedNpgAdmmConstRun Hseq gseq (G ^ 2) (mdpAdmmStepsize M G R γ μF) st0 k).theta)
            (score (fedNpgAdmmConstRun Hseq gseq (G ^ 2)
              (mdpAdmmStepsize M G R γ μF) st0 k).theta)) =
      (1980 * G ^ 6 / μF ^ 2) * mdpAdmmStepsize M G R γ μF *
        admmStatError G (Hseq k) (gseq k) (mdpExactNpgDir P r γ ρ
          (π (fedNpgAdmmConstRun Hseq gseq (G ^ 2) (mdpAdmmStepsize M G R γ μF) st0 k).theta)
          (score (fedNpgAdmmConstRun Hseq gseq (G ^ 2)
            (mdpAdmmStepsize M G R γ μF) st0 k).theta)) by ring)]
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub Ψ K, ← Finset.mul_sum,
    show Ψ 0 = expectedReturn P r γ ρ (π st0.theta) - M_E * admmInitError G st0 (wStar st0.theta)
      by dsimp only [Ψ, E, st]; rw [fedNpgAdmmConstRun_zero]] at hsum
  have hME_nonneg : 0 ≤ M_E := mul_nonneg (div_nonneg (by positivity) hμF.le) hη.le
  have hΨK : Ψ K ≤ optimalReturn P r γ ρ := by
    dsimp only [Ψ]
    linarith [expectedReturn_le_optimalReturn P hγ0 hγ1 hr0 hrR hr_meas ρ (π (st K).theta)
      (hπ_meas _), mul_nonneg hME_nonneg (admmInitError_nonneg G (st K) (wStar (st K).theta))]
  linarith [hΨK]

theorem fednpg_admm_mdp_stationary_convergence {eps : ℝ} (heps : 0 < eps)
    {Hseq : ℕ → ι → Mat d} {gseq : ℕ → ι → Euc d} (hH_psd : ∀ k i, (Hseq k i).PosSemidef)
    (hH_low : ∀ k i v, μF * ‖v‖ ^ 2 ≤ ⟪v, matVec (Hseq k i) v⟫)
    (hH_high : ∀ k i v, ⟪v, matVec (Hseq k i) v⟫ ≤ G ^ 2 * ‖v‖ ^ 2) {K : ℕ} (hK_pos : 0 < K) :
    let η := mdpAdmmStepsize M G R γ μF; let st := fedNpgAdmmConstRun Hseq gseq (G ^ 2) η st0
    let grad := fun θ ↦ mdpPolicyGrad P r γ ρ (π θ) (score θ)
    let wStar := fun θ ↦ mdpExactNpgDir P r γ ρ (π θ) (score θ)
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, admmStatError G (Hseq k) (gseq k) (wStar (st k).theta) ≤
      (μF ^ 2 / (15840 * G ^ 8)) * eps →
    8 * G ^ 2 * (optimalReturn P r γ ρ - expectedReturn P r γ ρ (π st0.theta) +
        (16 * G ^ 4 / μF) * η * admmInitError G st0 (wStar st0.theta)) ≤ (K : ℝ) * η * eps →
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖grad (st k).theta‖ ^ 2 ≤ eps := by
  intro η st grad wStar hstats hK_bound; obtain ⟨s₀⟩ := Measure.nonempty_of_neZero ρ
  obtain ⟨a₀, _⟩ := (π 0 s₀).support_nonempty; have hR0 := (hr0 s₀ a₀).trans (hrR s₀ a₀)
  exact stationary_rate_of_telescoped hG_pos hμF (fedNpgAdmmStepsize_pos hμF hG_pos
    (smoothnessConst_nonneg (G := G) hM0 hR0 hγ1)
    (npgDirLipschitzConst_nonneg hM0 hG_pos.le hR0 hγ1 hμF)) heps hK_pos
    (fednpg_admm_mdp_k_step_bound P hd hγ0 hγ1 hr0 hrR hr_meas hM0 hG_pos hμF ρ hπ_meas
      hscore_meas hgrad hG hM hF_low st0 hy0 hlam0 Hseq gseq hH_psd hH_low hH_high K) hstats
    hK_bound

theorem fednpg_admm_mdp_expected_stationary_convergence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {eps : ℝ} (heps : 0 < eps)
    {Hseq : Ω → ℕ → ι → Mat d} {gseq : Ω → ℕ → ι → Euc d}
    (hH_meas : ∀ k i, Measurable (fun ω ↦ Hseq ω k i))
    (hg_meas : ∀ k i, Measurable (fun ω ↦ gseq ω k i))
    (hH_psd : ∀ ω k i, (Hseq ω k i).PosSemidef)
    (hH_low : ∀ ω k i v, μF * ‖v‖ ^ 2 ≤ ⟪v, matVec (Hseq ω k i) v⟫)
    (hH_high : ∀ ω k i v, ⟪v, matVec (Hseq ω k i) v⟫ ≤ G ^ 2 * ‖v‖ ^ 2) {K : ℕ} (hK_pos : 0 < K) :
    let η := mdpAdmmStepsize M G R γ μF; let grad := fun θ ↦ mdpPolicyGrad P r γ ρ (π θ) (score θ)
    let st := fun ω ↦ fedNpgAdmmConstRun (Hseq ω) (gseq ω) (G ^ 2) η st0
    let wStar := fun θ ↦ mdpExactNpgDir P r γ ρ (π θ) (score θ)
    (∀ k ∈ Finset.range K,
      Integrable (fun ω ↦ admmStatError G (Hseq ω k) (gseq ω k) (wStar (st ω k).theta)) μ) →
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ∫ ω, admmStatError G (Hseq ω k) (gseq ω k) (wStar (st ω k).theta) ∂μ ≤
      (μF ^ 2 / (15840 * G ^ 8)) * eps →
    8 * G ^ 2 * (optimalReturn P r γ ρ - expectedReturn P r γ ρ (π st0.theta) +
        (16 * G ^ 4 / μF) * η * admmInitError G st0 (wStar st0.theta)) ≤ (K : ℝ) * η * eps →
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∫ ω, ‖grad (st ω k).theta‖ ^ 2 ∂μ ≤ eps := by
  intro η grad st wStar hstat_int hstats hK_bound
  obtain ⟨s₀⟩ := Measure.nonempty_of_neZero ρ; obtain ⟨a₀, _⟩ := (π 0 s₀).support_nonempty
  have hR0 : 0 ≤ R := (hr0 s₀ a₀).trans (hrR s₀ a₀)
  have hη : 0 < η := fedNpgAdmmStepsize_pos hμF hG_pos
    (smoothnessConst_nonneg (G := G) hM0 hR0 hγ1)
    (npgDirLipschitzConst_nonneg hM0 hG_pos.le hR0 hγ1 hμF)
  have hgrad_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖grad (st ω k).theta‖ ^ 2) μ := fun k ↦
    integrable_norm_grad_sq μ P hγ0 hγ1 hr0 hrR hr_meas hM0 ρ hπ_meas hscore_meas hgrad hG hM
      (measurable_fedNpgAdmmConstRun hH_meas hg_meas (G ^ 2) η st0 k).1
  have hg_sum := integrable_finsetSum (Finset.range K) fun k _ ↦ hgrad_int k
  have hs_sum := integrable_finsetSum (Finset.range K) hstat_int
  let Δ0 : ℝ := optimalReturn P r γ ρ - expectedReturn P r γ ρ (π st0.theta) +
    (16 * G ^ 4 / μF) * η * admmInitError G st0 (wStar st0.theta)
  have h_rhs_int : Integrable (fun ω ↦ Δ0 + (1980 * G ^ 6 / μF ^ 2 * η) *
      ∑ k ∈ Finset.range K, admmStatError G (Hseq ω k) (gseq ω k) (wStar (st ω k).theta)) μ :=
    (integrable_const Δ0).add (hs_sum.const_mul _)
  have hsum_ω := integral_mono (hg_sum.const_mul _) h_rhs_int fun ω ↦
    fednpg_admm_mdp_k_step_bound P hd hγ0 hγ1 hr0 hrR hr_meas hM0 hG_pos hμF ρ hπ_meas hscore_meas
      hgrad hG hM hF_low st0 hy0 hlam0 (Hseq ω) (gseq ω) (hH_psd ω) (hH_low ω) (hH_high ω) K
  rw [integral_const_mul, integral_finsetSum (Finset.range K) fun k _ ↦ hgrad_int k,
    integral_add (integrable_const Δ0) (hs_sum.const_mul _),
    show (∫ _ : Ω, Δ0 ∂μ) = Δ0 by simp, integral_const_mul,
    integral_finsetSum (Finset.range K) hstat_int] at hsum_ω
  exact stationary_rate_of_telescoped hG_pos hμF hη heps hK_pos hsum_ω hstats hK_bound

theorem fednpg_admm_mdp_onestep_comm_complexity {eps : ℝ} (heps : 0 < eps)
    (hd2 : 2 ≤ d) {Hseq : ℕ → ι → Mat d} {gseq : ℕ → ι → Euc d}
    (hH_psd : ∀ k i, (Hseq k i).PosSemidef)
    (hH_low : ∀ k i v, μF * ‖v‖ ^ 2 ≤ ⟪v, matVec (Hseq k i) v⟫)
    (hH_high : ∀ k i v, ⟪v, matVec (Hseq k i) v⟫ ≤ G ^ 2 * ‖v‖ ^ 2)
    {K : ℕ} (hK_pos : 0 < K) :
    let η := mdpAdmmStepsize M G R γ μF; let st := fedNpgAdmmConstRun Hseq gseq (G ^ 2) η st0
    let grad := fun θ ↦ mdpPolicyGrad P r γ ρ (π θ) (score θ)
    let wStar := fun θ ↦ mdpExactNpgDir P r γ ρ (π θ) (score θ)
    fedNpgAdmmIterConst M G R γ μF (admmInitError G st0 (wStar st0.theta)) / eps ≤ (K : ℝ) →
    (K : ℝ) ≤ fedNpgAdmmIterConst M G R γ μF (admmInitError G st0 (wStar st0.theta)) / eps + 1 →
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, admmStatError G (Hseq k) (gseq k) (wStar (st k).theta) ≤
      (μF ^ 2 / (15840 * G ^ 8)) * eps →
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ‖grad (st k).theta‖ ^ 2 ≤ eps ∧
      (fedNpgAdmmOneStepCommPerAgent K d : ℝ) ≤ 2 * (d : ℝ) *
        (fedNpgAdmmIterConst M G R γ μF (admmInitError G st0 (wStar st0.theta)) / eps + 1) ∧
      fedNpgAdmmOneStepCommPerAgent K d < fedNpgTotalCommPerAgent K d := by
  intro η st grad wStar hK_low hK_high hstats
  refine ⟨fednpg_admm_mdp_stationary_convergence P hd hγ0 hγ1 hr0 hrR hr_meas hM0 hG_pos hμF ρ
    hπ_meas hscore_meas hgrad hG hM hF_low st0 hy0 hlam0 heps hH_psd hH_low hH_high hK_pos hstats
    (fedNpgAdmmIterConst_sufficient P hγ0 hγ1 hr0 hrR hr_meas hM0 hG_pos hμF heps ρ π st0
      (hπ_meas st0.theta) _ le_rfl hK_low), ?_, ?_⟩
  · rw [fedNpgAdmmOneStepCommPerAgent_def]; push_cast
    linarith [mul_le_mul_of_nonneg_right hK_high (by positivity : 0 ≤ (2 : ℝ) * (d : ℝ))]
  · rw [fedNpgAdmmOneStepCommPerAgent_def, fedNpgTotalCommPerAgent_def]
    exact Nat.mul_lt_mul_of_pos_left (by nlinarith) hK_pos
end MdpConvergenceAndComplexity

/-! ### Multi-step `T`-inner-round `FedNPG-ADMM` convergence and complexity -/

section MultiStepMdpComplexity
variable {S A ι : Type*} [MeasurableSpace S] [Finite A] [MeasurableSpace A]
  [MeasurableSingletonClass A] [Fintype ι] [Nonempty ι] {d : ℕ}
  (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
  {r : S → A → ℝ} {M G R γ μF : ℝ}
  (hd : 1 ≤ d) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
  (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
  (hM0 : 0 ≤ M) (hG_pos : 0 < G) (hμF : 0 < μF)
  (ρ : Measure S) [IsProbabilityMeasure ρ]
  {π : Euc d → S → PMF A} {score : Euc d → S → A → Euc d}
  (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
  (hscore_meas : ∀ θ a, Measurable (fun s ↦ score θ s a))
  (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
    (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ) (hG : ∀ θ s a, ‖score θ s a‖ ≤ G)
  (hM : ∀ θ₁ θ₂ s a, ‖score θ₁ s a - score θ₂ s a‖ ≤ M * ‖θ₁ - θ₂‖)
  (hF_low : ∀ θ (v : Euc d),
    μF * ‖v‖ ^ 2 ≤ ⟪v, matVec (fisherMatrix (visitationMeasure P γ ρ (π θ)) (score θ)) v⟫)
include hd hγ0 hγ1 hr0 hrR hr_meas hM0 hG_pos hμF hπ_meas hscore_meas hgrad hG hM hF_low

omit [Nonempty ι] in
/-- Sample-path `K`-step telescoping bound for multi-step `T`-inner-round `FedNPG-ADMM`
(`fedNpgAdmmMultiStepRun`) with outer stepsize `η = mdpMultiStepStepsize M G R γ μF`. -/
theorem fednpg_admm_multistep_k_step_bound (Hseq : ℕ → ι → Mat d) (gseq : ℕ → ι → Euc d)
    (ρAdmm : ℝ) (T : ℕ) (θ0 : Euc d) (K : ℕ) :
    let η := mdpMultiStepStepsize M G R γ μF
    let θ := fedNpgAdmmMultiStepRun Hseq gseq ρAdmm η T θ0
    let grad := fun u ↦ mdpPolicyGrad P r γ ρ (π u) (score u)
    let wStar := fun u ↦ mdpExactNpgDir P r γ ρ (π u) (score u)
    (η / (4 * G ^ 2)) * ∑ k ∈ Finset.range K, ‖grad (θ k)‖ ^ 2 ≤
      optimalReturn P r γ ρ - expectedReturn P r γ ρ (π θ0) +
        G ^ 2 * η * ∑ k ∈ Finset.range K,
          ‖(admmInnerRun (Hseq k) (gseq k) ρAdmm T).1 - wStar (θ k)‖ ^ 2 := by
  intro η θ grad wStar; set LJ := smoothnessConst M G R γ
  set F := fun u ↦ fisherMatrix (visitationMeasure P γ ρ (π u)) (score u)
  obtain ⟨s₀⟩ := Measure.nonempty_of_neZero ρ; obtain ⟨a₀, _⟩ := (π 0 s₀).support_nonempty
  have : Nonempty A := ⟨a₀⟩; have hR0 : 0 ≤ R := (hr0 s₀ a₀).trans (hrR s₀ a₀)
  have hvis : ∀ u, IsProbabilityMeasure (visitationMeasure P γ ρ (π u)) := fun u ↦
    isProbabilityMeasure_visitationMeasure P hγ0 hγ1 ρ (π u) (hπ_meas u)
  have hμG : μF ≤ G ^ 2 := have := hvis 0; muF_le_sq_of_quadratic_bounds hd (hF_low 0)
    (inner_fisherMatrix_le (integrable_fisherMatrix_entry_of_forall _ (hscore_meas 0) (hG 0))
      (hG 0))
  have hLJ0 := smoothnessConst_nonneg (G := G) hM0 hR0 hγ1
  have hη := mdpMultiStepStepsize_pos hM0 hG_pos hR0 hγ1 hμF
  have hden : 0 < LJ + 1 := by linarith
  have hηLJ : η * LJ ≤ μF ^ 2 / (4 * G ^ 2) :=
    (by dsimp only [η, LJ]; rw [mdpMultiStepStepsize_def]; field_simp [hG_pos.ne', hden.ne'] :
      η * LJ = (μF ^ 2 / (4 * G ^ 2)) * (LJ / (LJ + 1))).trans_le
      ((mul_le_mul_of_nonneg_left ((div_le_one hden).mpr (by linarith)) (by positivity)).trans_eq
        (mul_one _))
  have hμG2 : μF ^ 2 ≤ G ^ 4 := by nlinarith [hμF, hμG]
  have hηLJ_G : η * LJ ≤ G ^ 2 / 2 := hηLJ.trans ((div_le_div_iff₀ (by positivity)
    (by norm_num)).mpr (by nlinarith [hμG2, sq_nonneg G]))
  have hL_J := hasLipschitzGrad_expectedReturn P hγ0 hγ1 hr0 hrR hM0 hr_meas ρ hπ_meas hscore_meas
    hgrad hG hM
  have hstep : ∀ k ∈ Finset.range K, (η / (4 * G ^ 2)) * ‖grad (θ k)‖ ^ 2 ≤
      (expectedReturn P r γ ρ (π (θ (k + 1))) - expectedReturn P r γ ρ (π (θ k))) +
        G ^ 2 * η * ‖(admmInnerRun (Hseq k) (gseq k) ρAdmm T).1 - wStar (θ k)‖ ^ 2 := by
    intro k _; have := hvis (θ k)
    have hasc := one_step_objective_ascent hL_J hμF hG_pos hη (θ k) (θ (k + 1))
      (inner_matVec_inv_ge_of_quadratic_upper_bound (fisherMatrix_isHermitian _ _) hμF hG_pos
        (hF_low (θ k)) (inner_fisherMatrix_le (integrable_fisherMatrix_entry_of_forall
          (visitationMeasure P γ ρ (π (θ k))) (hscore_meas (θ k)) (hG (θ k))) (hG (θ k))) _)
      (norm_matVec_inv_le_of_quadratic_lower_bound (fisherMatrix_isHermitian _ _) hμF
        (hF_low (θ k)) _)
    rw [← mdpPolicyGrad_def] at hasc
    change expectedReturn P r γ ρ (π (θ k)) + (η / (2 * G ^ 2) - LJ * η ^ 2 / μF ^ 2) *
        ‖grad (θ k)‖ ^ 2 - (G ^ 2 / (2 * η) + LJ) *
        ‖θ (k + 1) - (θ k + η • exactNpgDir (F (θ k)) (grad (θ k)))‖ ^ 2 ≤
      expectedReturn P r γ ρ (π (θ (k + 1))) at hasc
    rw [show θ (k + 1) - (θ k + η • exactNpgDir (F (θ k)) (grad (θ k))) =
        η • ((admmInnerRun (Hseq k) (gseq k) ρAdmm T).1 - wStar (θ k)) by
          dsimp only [θ, wStar, F]
          rw [fedNpgAdmmMultiStepRun_succ, fedNpgAdmmMultiStep_def, mdpExactNpgDir_def, smul_sub]
          abel, norm_smul, Real.norm_eq_abs, abs_of_pos hη, mul_pow, ← mul_assoc] at hasc
    have hcoef_err : (G ^ 2 / (2 * η) + LJ) * η ^ 2 ≤ G ^ 2 * η := by
      have hid : (G ^ 2 / (2 * η) + LJ) * η ^ 2 = (G ^ 2 / 2 + η * LJ) * η := by
        rw [add_mul, show G ^ 2 / (2 * η) * η ^ 2 = (G ^ 2 / 2 * η) * (η / η) by ring,
          div_self hη.ne', mul_one]
        ring
      rw [hid]
      exact mul_le_mul_of_nonneg_right (by linarith only [hηLJ_G]) hη.le
    have hgrad_quad : LJ * η ^ 2 / μF ^ 2 ≤ η / (4 * G ^ 2) := by
      linarith only [mul_le_mul_of_nonneg_left hηLJ (by positivity : 0 ≤ η / μF ^ 2),
        (by ring : (η / μF ^ 2) * (η * LJ) = LJ * η ^ 2 / μF ^ 2), (by field_simp [hμF.ne',
          hG_pos.ne'] : (η / μF ^ 2) * (μF ^ 2 / (4 * G ^ 2)) = η / (4 * G ^ 2))]
    linarith only [hasc, mul_le_mul_of_nonneg_right hcoef_err
      (sq_nonneg ‖(admmInnerRun (Hseq k) (gseq k) ρAdmm T).1 - wStar (θ k)‖),
      mul_le_mul_of_nonneg_right hgrad_quad (sq_nonneg ‖grad (θ k)‖), (by ring :
        η / (2 * G ^ 2) * ‖grad (θ k)‖ ^ 2 =
          η / (4 * G ^ 2) * ‖grad (θ k)‖ ^ 2 + η / (4 * G ^ 2) * ‖grad (θ k)‖ ^ 2)]
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub (fun k ↦
    expectedReturn P r γ ρ (π (θ k))) K, ← Finset.mul_sum,
    show θ 0 = θ0 from fedNpgAdmmMultiStepRun_zero Hseq gseq ρAdmm η T θ0] at hsum
  linarith [expectedReturn_le_optimalReturn P hγ0 hγ1 hr0 hrR hr_meas ρ (π (θ K)) (hπ_meas _)]

omit hd hγ0 hr0 hrR hr_meas hM0 hμF hπ_meas hscore_meas hgrad hG hM hF_low in
private theorem norm_admmInnerRun_sub_wStar_sq_le {Ω : Type*} {B : ℕ} (hB : 0 < B)
    {a : Ω → ι → Fin B → ℝ} (ha : ∀ ω i b, |a ω i b| ≤ R / (1 - γ))
    {s : Ω → ι → Fin B → Euc d} (hs : ∀ ω i b, ‖s ω i b‖ ≤ G) (ω : Ω)
    {wStar : Euc d} (hwStar : ‖wStar‖ ≤ G * R / (μF * (1 - γ) ^ 2)) (T : ℕ) :
    let reg := dampedReg G (Fintype.card ι) B
    ‖(admmInnerRun (agentEmpiricalFisher reg s ω) (agentEmpiricalGrad γ a s ω) (2 * G ^ 2) T).1 -
        wStar‖ ^ 2 ≤ 12 * ((Fintype.card ι : ℝ) * (B : ℝ)) * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4) +
      4 * G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4) := by
  intro reg; have h1γ := sub_pos.mpr hγ1; set M_B : ℝ := (Fintype.card ι : ℝ) * (B : ℝ)
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hN_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hcard_pos
  have hM_pos : 0 < M_B := mul_pos hN_pos (Nat.cast_pos.mpr hB)
  have hNB_ge1 : (1 : ℝ) ≤ M_B :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hcard_pos) (Nat.one_le_cast.mpr hB)
  have hreg_pos := dampedReg_pos hG_pos hcard_pos hB
  have hreg_le := dampedReg_le_sq (G := G) hcard_pos hB
  have hreg_sq : reg ^ 2 = G ^ 4 / M_B := by
    dsimp only [reg, M_B]; rw [dampedReg_def, div_pow, Real.sq_sqrt (by positivity)]; ring
  set G_a : ℝ := Real.sqrt 2 * G; have hGa_pos : 0 < G_a := by positivity
  have hGa_sq : G_a ^ 2 = 2 * G ^ 2 := by
    dsimp only [G_a]; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let H := agentEmpiricalFisher reg s ω; let g := agentEmpiricalGrad γ a s ω
  have hH_psd : ∀ i, (H i).PosSemidef := fun i ↦ agentEmpiricalFisher_posSemidef hreg_pos.le s ω i
  have hH_high : ∀ i v, ⟪v, matVec (H i) v⟫ ≤ G_a ^ 2 * ‖v‖ ^ 2 := fun i v ↦ by
    rw [hGa_sq]; linarith only [inner_agentEmpiricalFisher_le hB reg hs ω i v,
      mul_le_mul_of_nonneg_right (by linarith only [hreg_le] : G ^ 2 + reg ≤ 2 * G ^ 2)
        (sq_nonneg ‖v‖)]
  have hAvg : ∀ v, reg * ‖v‖ ^ 2 ≤ ⟪v, matVec ((Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, H i) v⟫ :=
    fun v ↦ by rw [← fedEmpiricalFisher_def]; exact inner_fedEmpiricalFisher_ge reg s ω v
  set wHat := matVec (∑ i : ι, H i)⁻¹ (∑ i : ι, g i); set yT := (admmInnerRun H g (2 * G ^ 2) T).1
  have hreg_ga : reg ≤ G_a ^ 2 := by linarith only [hreg_le, hGa_sq, sq_nonneg G]
  have hy_pd : ‖yT - wHat‖ ^ 2 ≤
      admmPrimalDualError G_a 0 (fun _ ↦ 0) wHat (admmOptimalDual H g wHat) := by
    have hc := admmInnerRun_contraction_of_avg_lower hreg_pos hGa_pos hreg_ga g hH_psd hAvg
      hH_high T
    have hpow : (1 - reg / (18 * G_a ^ 2)) ^ T ≤ 1 := pow_le_one₀
      (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith only [hreg_ga, hreg_pos])))
      (by linarith only [div_pos hreg_pos (by positivity : 0 < 18 * G_a ^ 2)])
    exact (norm_sub_sq_le_admmPrimalDualError G_a yT _ wHat _).trans <| by
      dsimp only [yT]; rw [← hGa_sq]
      exact hc.trans ((mul_le_mul_of_nonneg_right hpow
        (admmPrimalDualError_nonneg _ _ _ _ _)).trans_eq (one_mul _))
  have hwHat_sq : ‖wHat‖ ^ 2 ≤ M_B * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4) := by
    have hFhat_pos := posDef_of_quadratic_lower_bound (fedEmpiricalFisher_isHermitian reg s ω)
      hreg_pos (inner_fedEmpiricalFisher_ge reg s ω)
    have hwHat_eq : wHat = exactNpgDir (fedEmpiricalFisher reg s ω) (fedEmpiricalGrad γ a s ω) := by
      have h1 : matVec (fedEmpiricalFisher reg s ω) wHat = fedEmpiricalGrad γ a s ω := by
        rw [fedEmpiricalFisher_def, fedEmpiricalGrad_def, smul_matVec]; dsimp only [wHat]
        rw [matVec_mulVec_inv (sum_posDef_of_posSemidef_and_avg_lower hreg_pos hH_psd hAvg)]
      rw [exactNpgDir_def, ← h1, matVec_inv_mulVec hFhat_pos]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((by rw [hwHat_eq, exactNpgDir_def]; exact
      (norm_matVec_inv_le_of_quadratic_lower_bound (fedEmpiricalFisher_isHermitian reg s ω) hreg_pos
        (inner_fedEmpiricalFisher_ge reg s ω) _).trans (mul_le_mul_of_nonneg_left
          (norm_fedEmpiricalGrad_le hB hγ1 ha hs ω) (inv_nonneg.mpr hreg_pos.le))) :
      ‖wHat‖ ≤ reg⁻¹ * (G * R / (1 - γ) ^ 2)) 2).trans_eq (by
        rw [mul_pow, inv_pow, div_pow, hreg_sq]; field_simp [hG_pos.ne', h1γ.ne', hM_pos.ne'])
  have hterm1 : 2 / ((Fintype.card ι : ℝ) * G_a ^ 4) * ∑ i : ι, ‖g i‖ ^ 2 ≤
      M_B * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4) :=
    ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_agentEmpiricalGrad_le hB hγ1 ha hs ω i) 2).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])) (by positivity :
        0 ≤ 2 / ((Fintype.card ι : ℝ) * G_a ^ 4))).trans_eq (by
      rw [show G_a ^ 4 = (G_a ^ 2) ^ 2 by ring, hGa_sq]
      field_simp [hN_pos.ne', hG_pos.ne', h1γ.ne'])).trans ((show
        1 / (2 * G ^ 2) * (R ^ 2 / (1 - γ) ^ 4) ≤ M_B * (R ^ 2 / (G ^ 2 * (1 - γ) ^ 4)) by
      rw [show 1 / (2 * G ^ 2) * (R ^ 2 / (1 - γ) ^ 4) =
        (1 / 2 : ℝ) * (R ^ 2 / (G ^ 2 * (1 - γ) ^ 4)) by field_simp [hG_pos.ne', h1γ.ne']]
      exact mul_le_mul_of_nonneg_right (by linarith only [hNB_ge1]) (by positivity)).trans_eq
        (by ring))
  have h1 := norm_sub_sq_young yT wHat wStar zero_lt_one
  have h2 := norm_sub_sq_young wHat 0 wStar zero_lt_one
  simp only [sub_zero, zero_sub, norm_neg] at h2; norm_num at h1 h2
  have hyT_wHat_sq : ‖yT - wHat‖ ^ 2 ≤ 4 * M_B * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4) := by
    linarith only [hy_pd, admmPrimalDualError_zero_le hGa_pos g hH_psd hH_high wHat, hterm1,
      hwHat_sq, (by ring : M_B * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4) +
        3 * (M_B * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4)) = 4 * M_B * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4))]
  dsimp only [M_B] at hyT_wHat_sq hwHat_sq ⊢
  have hwStar_sq : ‖wStar‖ ^ 2 ≤ G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4) :=
    (pow_le_pow_left₀ (norm_nonneg _) hwStar 2).trans_eq
      (by rw [div_pow, mul_pow, mul_pow, ← pow_mul])
  calc ‖yT - wStar‖ ^ 2
      ≤ 2 * ‖yT - wHat‖ ^ 2 + 2 * ‖wHat - wStar‖ ^ 2 := h1
    _ ≤ 2 * ‖yT - wHat‖ ^ 2 + 2 * (2 * ‖wHat‖ ^ 2 + 2 * ‖wStar‖ ^ 2) := by linarith only [h2]
    _ ≤ 2 * (4 * ((Fintype.card ι : ℝ) * (B : ℝ)) * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4)) +
        2 * (2 * ((Fintype.card ι : ℝ) * (B : ℝ) * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4)) +
          2 * (G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4))) := by
        gcongr
    _ = 12 * ((Fintype.card ι : ℝ) * (B : ℝ)) * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4) +
        4 * G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4) := by ring

private theorem fednpg_admm_mdp_sample_convergence {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {eps : ℝ} (heps : 0 < eps) {K B T : ℕ} (hK_pos : 0 < K)
    (hB_pos : 0 < B) (advHat : ℕ → Ω → ι → Fin B → ℝ)
    (hadv_meas : ∀ k i b, Measurable (fun ω ↦ advHat k ω i b))
    (hadv : ∀ k ω i b, |advHat k ω i b| ≤ R / (1 - γ)) (sVec : ℕ → Ω → ι → Fin B → Euc d)
    (hs_meas : ∀ k i b, Measurable (fun ω ↦ sVec k ω i b))
    (hs : ∀ k ω i b, ‖sVec k ω i b‖ ≤ G) (θ0 : Euc d) (condLaw : ℕ → Ω → Measure Ω)
    (hcond_prob : ∀ k ω, IsProbabilityMeasure (condLaw k ω)) (Hseq : Ω → ℕ → ι → Mat d)
    (gseq : Ω → ℕ → ι → Euc d) (θ : Ω → ℕ → Euc d) (grad : Euc d → Euc d) (F : Euc d → Mat d)
    (wStar : Euc d → Euc d)
    (hH_eq : Hseq = fun ω k i ↦ agentEmpiricalFisher (dampedReg G (Fintype.card ι) B) (sVec k) ω i)
    (hg_eq : gseq = fun ω k i ↦ agentEmpiricalGrad γ (advHat k) (sVec k) ω i)
    (hθ_eq : θ = fun ω ↦ fedNpgAdmmMultiStepRun (Hseq ω) (gseq ω) (2 * G ^ 2)
      (mdpMultiStepStepsize M G R γ μF) T θ0)
    (hgrad_eq : grad = fun u ↦ mdpPolicyGrad P r γ ρ (π u) (score u))
    (hF_eq : F = fun u ↦ fisherMatrix (visitationMeasure P γ ρ (π u)) (score u))
    (hwStar_eq : wStar = fun u ↦ mdpExactNpgDir P r γ ρ (π u) (score u))
    (hK_low : fedNpgAdmmMultiIterConst M G R γ μF / eps ≤ (K : ℝ))
    (hB_low : fedNpgAdmmMultiBatchConst G R μF / ((Fintype.card ι : ℝ) * (1 - γ) ^ 4 * eps) ≤
      (B : ℝ))
    (hT_low : (72 * G ^ 2 / μF) * Real.log (max 1 (fedNpgAdmmInnerRoundsConst G R γ μF / eps)) ≤
      (T : ℝ))
    (htower : ∀ k ∈ Finset.range K, ∀ (φ : Euc d → (ι → Fin B → ℝ) → (ι → Fin B → Euc d) → ℝ),
      Measurable (fun p : Euc d × (ι → Fin B → ℝ) × (ι → Fin B → Euc d) ↦ φ p.1 p.2.1 p.2.2) →
      ∀ Cbd C : ℝ, (∀ u a s, |φ u a s| ≤ Cbd) → (∀ ω : Ω, ∫ ω', φ (θ ω k) (advHat k ω')
        (sVec k ω') ∂(condLaw k ω) ≤ C) → ∫ ω, φ (θ ω k) (advHat k ω) (sVec k ω) ∂μ ≤ C)
    (hcond : ∀ k ∈ Finset.range K, ∀ ω : Ω, let u := θ ω k; let νc := condLaw k ω
      (∀ i b, ∫ ω', samplePolicyGrad γ (advHat k ω' i b) (sVec k ω' i b) ∂νc = grad u) ∧
      (∀ p₁ p₂ : ι × Fin B, p₁ ≠ p₂ → ∫ ω', ⟪samplePolicyGrad γ (advHat k ω' p₁.1 p₁.2)
          (sVec k ω' p₁.1 p₁.2) - grad u, samplePolicyGrad γ (advHat k ω' p₂.1 p₂.2)
          (sVec k ω' p₂.1 p₂.2) - grad u⟫ ∂νc = 0) ∧
      (∀ i b r' c', ∫ ω', sampleFisherMatrix (sVec k ω' i b) r' c' ∂νc = F u r' c') ∧
      (∀ p₁ p₂ : ι × Fin B, p₁ ≠ p₂ → ∫ ω', ⟪matVec (sampleFisherMatrix (sVec k ω' p₁.1 p₁.2))
          (wStar u) - matVec (F u) (wStar u), matVec (sampleFisherMatrix (sVec k ω' p₂.1 p₂.2))
          (wStar u) - matVec (F u) (wStar u)⟫ ∂νc = 0) ∧
      (∀ p₁ p₂ p₃ p₄ : ι × Fin B, HasIsolatedIndex p₁ p₂ p₃ p₄ → ∫ ω',
        (frobInner (sampleFisherMatrix (sVec k ω' p₁.1 p₁.2) - F u)
            (sampleFisherMatrix (sVec k ω' p₂.1 p₂.2) - F u) *
          frobInner (sampleFisherMatrix (sVec k ω' p₃.1 p₃.2) - F u)
            (sampleFisherMatrix (sVec k ω' p₄.1 p₄.2) - F u)) ∂νc = 0)) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∫ ω, ‖grad (θ ω k)‖ ^ 2 ∂μ ≤ eps := by
  classical
  let reg := dampedReg G (Fintype.card ι) B; let η := mdpMultiStepStepsize M G R γ μF
  obtain ⟨s₀⟩ := Measure.nonempty_of_neZero ρ; obtain ⟨a₀, _⟩ := (π 0 s₀).support_nonempty
  have : Nonempty A := ⟨a₀⟩; have hR0 : 0 ≤ R := (hr0 s₀ a₀).trans (hrR s₀ a₀)
  have h1γ := sub_pos.mpr hγ1; have hη := mdpMultiStepStepsize_pos hM0 hG_pos hR0 hγ1 hμF
  have hvis : ∀ u, IsProbabilityMeasure (visitationMeasure P γ ρ (π u)) := fun u ↦
    isProbabilityMeasure_visitationMeasure P hγ0 hγ1 ρ (π u) (hπ_meas u)
  have hμG : μF ≤ G ^ 2 := have := hvis 0; muF_le_sq_of_quadratic_bounds hd (hF_low 0)
    (inner_fisherMatrix_le (integrable_fisherMatrix_entry_of_forall _ (hscore_meas 0) (hG 0))
      (hG 0))
  have hH_meas : ∀ k i, Measurable (fun ω ↦ Hseq ω k i) := by
    rw [hH_eq]; exact fun k i ↦ measurable_agentEmpiricalFisher reg (hs_meas k) i
  have hg_meas : ∀ k i, Measurable (fun ω ↦ gseq ω k i) := by
    rw [hg_eq]; exact fun k i ↦ measurable_agentEmpiricalGrad γ (hadv_meas k) (hs_meas k) i
  have hθ_meas : ∀ k : ℕ, Measurable (fun ω ↦ θ ω k) := by
    rw [hθ_eq]; exact measurable_fedNpgAdmmMultiStepRun hH_meas hg_meas (2 * G ^ 2) η T θ0
  have hwStar_cont : Continuous wStar := by
    rw [hwStar_eq]; exact continuous_of_norm_sub_le (npgDirLipschitzConst_nonneg hM0 hG_pos.le hR0
      hγ1 hμF) (norm_exactNpgDir_sub_le P hγ0 hγ1 hr0 hrR hM0 hr_meas hμF ρ hπ_meas hscore_meas
        hgrad hG hM hF_low)
  have hwStar_bd : ∀ u : Euc d, ‖wStar u‖ ≤ G * R / (μF * (1 - γ) ^ 2) := fun u ↦ by
    rw [hwStar_eq]; exact norm_exactNpgDir_le hμF (norm_matVec_inv_le_of_quadratic_lower_bound
      (fisherMatrix_isHermitian _ _) hμF (hF_low u) _) (norm_policyGrad_expectedReturn_le P hγ0
        hγ1 hr0 hrR hr_meas ρ (π u) (hπ_meas u) (hG u))
  let Cbd : ℝ := 12 * ((Fintype.card ι : ℝ) * (B : ℝ)) * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4) +
    4 * G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4)
  let φ : Euc d → (ι → Fin B → ℝ) → (ι → Fin B → Euc d) → ℝ := fun u a s ↦
    min (‖(admmInnerRun (agentEmpiricalFisher reg (fun _ : Unit ↦ s) ()) (agentEmpiricalGrad γ
      (fun _ : Unit ↦ a) (fun _ : Unit ↦ s) ()) (2 * G ^ 2) T).1 - wStar u‖ ^ 2) Cbd
  have hφ_meas : Measurable (fun p : Euc d × (ι → Fin B → ℝ) × (ι → Fin B → Euc d) ↦
      φ p.1 p.2.1 p.2.2) := by
    let haFn : Euc d × (ι → Fin B → ℝ) × (ι → Fin B → Euc d) → ι → Fin B → ℝ := fun q ↦ q.2.1
    let hsFn : Euc d × (ι → Fin B → ℝ) × (ι → Fin B → Euc d) → ι → Fin B → Euc d := fun q ↦ q.2.2
    have haMeas : ∀ i b, Measurable (fun p : Euc d × (ι → Fin B → ℝ) × (ι → Fin B → Euc d) ↦
        haFn p i b) := fun i b ↦ (measurable_pi_apply b).comp
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
    have hsMeas : ∀ i b, Measurable (fun p : Euc d × (ι → Fin B → ℝ) × (ι → Fin B → Euc d) ↦
        hsFn p i b) := fun i b ↦ (measurable_pi_apply b).comp
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    have hφ_eq : (fun p : Euc d × (ι → Fin B → ℝ) × (ι → Fin B → Euc d) ↦ φ p.1 p.2.1 p.2.2) =
        fun p ↦ min (‖(admmInnerRun (agentEmpiricalFisher reg hsFn p)
          (agentEmpiricalGrad γ haFn hsFn p) (2 * G ^ 2) T).1 - wStar p.1‖ ^ 2) Cbd := by
      ext p; dsimp only [φ, haFn, hsFn]
      rw [agentEmpiricalFisher_unit reg hsFn p, agentEmpiricalGrad_unit γ haFn hsFn p]
    rw [hφ_eq]
    exact ((((measurable_fst.comp (measurable_admmInnerRun (measurable_agentEmpiricalFisher reg
      hsMeas) (measurable_agentEmpiricalGrad γ haMeas hsMeas) (2 * G ^ 2) T)).sub
      (hwStar_cont.measurable.comp measurable_fst)).norm.pow_const 2).min measurable_const)
  have hlog := inner_rounds_contraction_le hμF hG_pos hμG
    (fedNpgAdmmInnerRoundsConst_nonneg G R γ μF) heps hT_low
  rw [fedNpgAdmmInnerRoundsConst_def] at hlog
  have hC_admm : 26 * (1 - μF / (72 * G ^ 2)) ^ T * (G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4)) ≤
      eps / (16 * G ^ 4) := by linarith only [mul_le_mul_of_nonneg_left hlog (by positivity :
    0 ≤ 1 / (16 * G ^ 4)), (by field_simp [hG_pos.ne', hμF.ne', h1γ.ne']; ring : (1 / (16 * G ^ 4))
    * ((1 - μF / (72 * G ^ 2)) ^ T * (416 * G ^ 6 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4))) =
    26 * (1 - μF / (72 * G ^ 2)) ^ T * (G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4))),
    (by ring : (1 / (16 * G ^ 4)) * eps = eps / (16 * G ^ 4))]
  have hN_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB_rpos : 0 < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  have hC_stat : 12368 * G ^ 10 * R ^ 2 /
      (μF ^ 6 * (Fintype.card ι : ℝ) * (B : ℝ) * (1 - γ) ^ 4) ≤ eps / (16 * G ^ 4) := by
    have hden1 : 0 < (Fintype.card ι : ℝ) * (1 - γ) ^ 4 * eps :=
      mul_pos (mul_pos hN_pos (pow_pos h1γ 4)) heps
    have hden2 : 0 < μF ^ 6 * (Fintype.card ι : ℝ) * (B : ℝ) * (1 - γ) ^ 4 :=
      mul_pos (mul_pos (mul_pos (pow_pos hμF 6) hN_pos) hB_rpos) (pow_pos h1γ 4)
    have hb := (div_le_iff₀ hden1).mp hB_low
    rw [fedNpgAdmmMultiBatchConst_def, div_le_iff₀ (pow_pos hμF 6)] at hb
    rw [div_le_div_iff₀ hden2 (by positivity)]
    linarith only [hb, (by ring : 12368 * G ^ 10 * R ^ 2 * (16 * G ^ 4) =
      197888 * G ^ 14 * R ^ 2), (by ring : eps * (μF ^ 6 * (Fintype.card ι : ℝ) * (B : ℝ) *
        (1 - γ) ^ 4) = (B : ℝ) * ((Fintype.card ι : ℝ) * (1 - γ) ^ 4 * eps) * μF ^ 6)]
  have hCbd_nonneg : 0 ≤ Cbd := by dsimp only [Cbd]; positivity
  have hdir_mse : ∀ k ∈ Finset.range K, ∫ ω,
      ‖(admmInnerRun (Hseq ω k) (gseq ω k) (2 * G ^ 2) T).1 - wStar (θ ω k)‖ ^ 2 ∂μ ≤
      eps / (8 * G ^ 4) := fun k hk ↦ by
    have hH_at : ∀ ω', Hseq ω' k = agentEmpiricalFisher reg (sVec k) ω' := fun ω' ↦
      congrFun (congrFun hH_eq ω') k
    have hg_at : ∀ ω', gseq ω' k = agentEmpiricalGrad γ (advHat k) (sVec k) ω' := fun ω' ↦
      congrFun (congrFun hg_eq ω') k
    have hφ_eq : ∀ u ω', φ u (advHat k ω') (sVec k ω') = ‖(admmInnerRun (Hseq ω' k) (gseq ω' k)
        (2 * G ^ 2) T).1 - wStar u‖ ^ 2 := fun u ω' ↦ by
      have hbd := norm_admmInnerRun_sub_wStar_sq_le hγ1 hG_pos hB_pos (hadv k) (hs k) ω'
        (hwStar_bd u) T
      have hbd' : ‖(admmInnerRun (agentEmpiricalFisher reg (sVec k) ω')
          (agentEmpiricalGrad γ (advHat k) (sVec k) ω') (2 * G ^ 2) T).1 - wStar u‖ ^ 2 ≤
          Cbd := hbd
      dsimp only [φ]
      rw [agentEmpiricalFisher_unit reg (sVec k) ω',
        agentEmpiricalGrad_unit γ (advHat k) (sVec k) ω']
      rw [min_eq_left hbd', hH_at ω', hg_at ω']
    have h_res := htower k hk φ hφ_meas Cbd (eps / (8 * G ^ 4))
      (fun u a s ↦ by
        dsimp only [φ]; rw [abs_of_nonneg (le_min (sq_nonneg _) hCbd_nonneg)]
        exact min_le_right _ _)
      fun ω ↦ by
        let νc := condLaw k ω; have : IsProbabilityMeasure νc := hcond_prob k ω; set u := θ ω k
        have hc := hcond k hk ω
        have hw_eq : wStar u = exactNpgDir (F u) (grad u) := by
          rw [hwStar_eq, hF_eq, hgrad_eq]; dsimp only; rw [mdpExactNpgDir_def]
        have hfib_mse := fedEmpirical_admm_direction_mse_le νc hd hB_pos hG_pos hμF hγ1
          (by rw [hF_eq]; exact fisherMatrix_isHermitian _ _) (by rw [hF_eq]; exact hF_low u)
          (by
            rw [hgrad_eq]
            exact norm_policyGrad_expectedReturn_le P hγ0 hγ1 hr0 hrR hr_meas ρ (π u)
              (hπ_meas u) (hG u))
          (hadv_meas k) (hadv k) (hs_meas k) (hs k) hc.1 hc.2.1
          hc.2.2.1 (by rw [← hw_eq]; exact hc.2.2.2.1) hc.2.2.2.2 T
        have h_int_eq : (fun ω' ↦ φ u (advHat k ω') (sVec k ω')) = fun ω' ↦
            ‖(admmInnerRun (agentEmpiricalFisher reg (sVec k) ω')
              (agentEmpiricalGrad γ (advHat k) (sVec k) ω') (2 * G ^ 2) T).1 -
              exactNpgDir (F u) (grad u)‖ ^ 2 := funext fun ω' ↦ by
          rw [hφ_eq u ω', hH_at ω', hg_at ω', hw_eq]
        rw [h_int_eq]
        linarith only [hfib_mse, hC_admm, hC_stat,
          (by ring : eps / (16 * G ^ 4) + eps / (16 * G ^ 4) = eps / (8 * G ^ 4))]
    have h_outer_eq : (fun ω ↦ φ (θ ω k) (advHat k ω) (sVec k ω)) = fun ω ↦
        ‖(admmInnerRun (Hseq ω k) (gseq ω k) (2 * G ^ 2) T).1 - wStar (θ ω k)‖ ^ 2 :=
      funext fun ω ↦ hφ_eq (θ ω k) ω
    rwa [h_outer_eq] at h_res
  have hgrad_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖grad (θ ω k)‖ ^ 2) μ := fun k ↦ by
    rw [hgrad_eq]; exact integrable_norm_grad_sq μ P hγ0 hγ1 hr0 hrR hr_meas hM0 ρ hπ_meas
      hscore_meas hgrad hG hM (hθ_meas k)
  have hdir_int : ∀ k : ℕ, Integrable (fun ω ↦
      ‖(admmInnerRun (Hseq ω k) (gseq ω k) (2 * G ^ 2) T).1 - wStar (θ ω k)‖ ^ 2) μ := fun k ↦ by
    exact Integrable.of_bound ((((measurable_fst.comp (measurable_admmInnerRun (hH_meas k)
      (hg_meas k) (2 * G ^ 2) T)).sub (hwStar_cont.measurable.comp (hθ_meas k))).norm).pow_const
      2).aestronglyMeasurable Cbd (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hH_eq, hg_eq]; exact
          norm_admmInnerRun_sub_wStar_sq_le hγ1 hG_pos hB_pos (hadv k) (hs k) ω (hwStar_bd _) T)
  have hg_sum := integrable_finsetSum (Finset.range K) fun k _ ↦ hgrad_int k
  have hd_sum := integrable_finsetSum (Finset.range K) fun k _ ↦ hdir_int k
  let Δ0 : ℝ := optimalReturn P r γ ρ - expectedReturn P r γ ρ (π θ0)
  have h_rhs_int : Integrable (fun ω ↦ Δ0 + G ^ 2 * η * ∑ k ∈ Finset.range K,
      ‖(admmInnerRun (Hseq ω k) (gseq ω k) (2 * G ^ 2) T).1 - wStar (θ ω k)‖ ^ 2) μ :=
    (integrable_const Δ0).add (hd_sum.const_mul _)
  have hsum_ω := integral_mono (hg_sum.const_mul _) h_rhs_int fun ω ↦ by
    dsimp only; rw [hθ_eq, hgrad_eq, hwStar_eq]; exact fednpg_admm_multistep_k_step_bound P hd
      hγ0 hγ1 hr0 hrR hr_meas hM0 hG_pos hμF ρ hπ_meas hscore_meas hgrad hG hM hF_low (Hseq ω)
      (gseq ω) (2 * G ^ 2) T θ0 K
  rw [integral_const_mul, integral_finsetSum (Finset.range K) fun k _ ↦ hgrad_int k,
    integral_add (integrable_const Δ0) (hd_sum.const_mul _), show (∫ _ : Ω, Δ0 ∂μ) = Δ0 by simp,
    integral_const_mul, integral_finsetSum (Finset.range K) fun k _ ↦ hdir_int k] at hsum_ω
  have hterm_dir : G ^ 2 * η * ∑ k ∈ Finset.range K, ∫ ω, ‖(admmInnerRun (Hseq ω k) (gseq ω k)
      (2 * G ^ 2) T).1 - wStar (θ ω k)‖ ^ 2 ∂μ ≤ (η / (8 * G ^ 2)) * (K : ℝ) * eps :=
    (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hdir_mse).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])) (by positivity)).trans_eq
      (by field_simp [hG_pos.ne'])
  have hterm_init : Δ0 ≤ (η / (8 * G ^ 2)) * (K : ℝ) * eps := by
    have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ heps).mp hK_low) hη.le
    rw [fedNpgAdmmMultiIterConst_def] at hm; dsimp only [η] at hm hη ⊢
    rw [div_mul_cancel₀ _ hη.ne'] at hm; rw [show (η / (8 * G ^ 2)) * (K : ℝ) * eps =
      ((K : ℝ) * eps * η) / (8 * G ^ 2) by dsimp only [η]; ring, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (optimalReturn_sub_expectedReturn_le P hγ0 hγ1 hr0 hrR
      hr_meas ρ (π θ0) (hπ_meas θ0)) (by positivity : 0 ≤ 8 * G ^ 2), hm]
  rw [one_div_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hK_pos)]
  exact le_of_mul_le_mul_left (by linarith only [hsum_ω, hterm_init, hterm_dir,
    (by ring : (η / (8 * G ^ 2)) * (K : ℝ) * eps + (η / (8 * G ^ 2)) * (K : ℝ) * eps =
      (η / (4 * G ^ 2)) * ((K : ℝ) * eps))]) (by positivity : 0 < η / (4 * G ^ 2))

/-- End-to-end wired sample complexity of multi-step `T`-inner-round `FedNPG-ADMM`
(`fedNpgAdmmMultiStepRun`) driven by damped local empirical Fisher (`agentEmpiricalFisher reg`)
and empirical policy gradient (`agentEmpiricalGrad`) estimators over `(Ω, μ)` with conditional law
`condLaw`, tower monotonicity `htower`, and conditional unbiasedness, pairwise orthogonality, and
4th-moment vanishing at `u = θ ω k`, achieving exact linear `1 / N` agent sample speedup. -/
theorem fednpg_admm_mdp_sample_complexity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {eps : ℝ} (heps : 0 < eps) {K B T : ℕ}
    (hK_pos : 0 < K) (hB_pos : 0 < B)
    (advHat : ℕ → Ω → ι → Fin B → ℝ) (hadv_meas : ∀ k i b, Measurable (fun ω ↦ advHat k ω i b))
    (hadv : ∀ k ω i b, |advHat k ω i b| ≤ R / (1 - γ))
    (sVec : ℕ → Ω → ι → Fin B → Euc d) (hs_meas : ∀ k i b, Measurable (fun ω ↦ sVec k ω i b))
    (hs : ∀ k ω i b, ‖sVec k ω i b‖ ≤ G) (θ0 : Euc d) (condLaw : ℕ → Ω → Measure Ω)
    (hcond_prob : ∀ k ω, IsProbabilityMeasure (condLaw k ω)) :
    let reg := dampedReg G (Fintype.card ι) B; let η := mdpMultiStepStepsize M G R γ μF
    let Hseq := fun ω k i ↦ agentEmpiricalFisher reg (sVec k) ω i
    let gseq := fun ω k i ↦ agentEmpiricalGrad γ (advHat k) (sVec k) ω i
    let θ := fun ω ↦ fedNpgAdmmMultiStepRun (Hseq ω) (gseq ω) (2 * G ^ 2) η T θ0
    let grad := fun u ↦ mdpPolicyGrad P r γ ρ (π u) (score u)
    let F := fun u ↦ fisherMatrix (visitationMeasure P γ ρ (π u)) (score u)
    let wStar := fun u ↦ mdpExactNpgDir P r γ ρ (π u) (score u)
    (∀ k ∈ Finset.range K, ∀ (φ : Euc d → (ι → Fin B → ℝ) → (ι → Fin B → Euc d) → ℝ),
      Measurable (fun p : Euc d × (ι → Fin B → ℝ) × (ι → Fin B → Euc d) ↦ φ p.1 p.2.1 p.2.2) →
      ∀ Cbd C : ℝ, (∀ u a s, |φ u a s| ≤ Cbd) → (∀ ω : Ω, ∫ ω', φ (θ ω k) (advHat k ω')
        (sVec k ω') ∂(condLaw k ω) ≤ C) → ∫ ω, φ (θ ω k) (advHat k ω) (sVec k ω) ∂μ ≤ C) →
    (∀ k ∈ Finset.range K, ∀ ω : Ω, let u := θ ω k; let νc := condLaw k ω
      (∀ i b, ∫ ω', samplePolicyGrad γ (advHat k ω' i b) (sVec k ω' i b) ∂νc = grad u) ∧
      (∀ p₁ p₂ : ι × Fin B, p₁ ≠ p₂ → ∫ ω', ⟪samplePolicyGrad γ (advHat k ω' p₁.1 p₁.2)
          (sVec k ω' p₁.1 p₁.2) - grad u, samplePolicyGrad γ (advHat k ω' p₂.1 p₂.2)
          (sVec k ω' p₂.1 p₂.2) - grad u⟫ ∂νc = 0) ∧
      (∀ i b r' c', ∫ ω', sampleFisherMatrix (sVec k ω' i b) r' c' ∂νc = F u r' c') ∧
      (∀ p₁ p₂ : ι × Fin B, p₁ ≠ p₂ → ∫ ω', ⟪matVec (sampleFisherMatrix (sVec k ω' p₁.1 p₁.2))
          (wStar u) - matVec (F u) (wStar u), matVec (sampleFisherMatrix (sVec k ω' p₂.1 p₂.2))
          (wStar u) - matVec (F u) (wStar u)⟫ ∂νc = 0) ∧
      (∀ p₁ p₂ p₃ p₄ : ι × Fin B, HasIsolatedIndex p₁ p₂ p₃ p₄ → ∫ ω',
        (frobInner (sampleFisherMatrix (sVec k ω' p₁.1 p₁.2) - F u)
            (sampleFisherMatrix (sVec k ω' p₂.1 p₂.2) - F u) *
          frobInner (sampleFisherMatrix (sVec k ω' p₃.1 p₃.2) - F u)
            (sampleFisherMatrix (sVec k ω' p₄.1 p₄.2) - F u)) ∂νc = 0)) →
    fedNpgAdmmMultiIterConst M G R γ μF / eps ≤ (K : ℝ) →
    (K : ℝ) ≤ fedNpgAdmmMultiIterConst M G R γ μF / eps + 1 →
    fedNpgAdmmMultiBatchConst G R μF / ((Fintype.card ι : ℝ) * (1 - γ) ^ 4 * eps) ≤ (B : ℝ) →
    (B : ℝ) ≤ fedNpgAdmmMultiBatchConst G R μF / ((Fintype.card ι : ℝ) * (1 - γ) ^ 4 * eps) + 1 →
    (72 * G ^ 2 / μF) * Real.log (max 1 (fedNpgAdmmInnerRoundsConst G R γ μF / eps)) ≤ (T : ℝ) →
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∫ ω, ‖grad (θ ω k)‖ ^ 2 ∂μ ≤ eps ∧
      (fedNpgAdmmTotalSamplesPerAgent K B : ℝ) ≤
        (fedNpgAdmmMultiIterConst M G R γ μF / eps + 1) *
          (fedNpgAdmmMultiBatchConst G R μF / ((Fintype.card ι : ℝ) * (1 - γ) ^ 4 * eps) + 1) := by
  intro reg η Hseq gseq θ grad F wStar htower hcond hK_low hK_high hB_low hB_high hT_low
  refine ⟨fednpg_admm_mdp_sample_convergence P hd hγ0 hγ1 hr0 hrR hr_meas hM0 hG_pos hμF ρ
    hπ_meas hscore_meas hgrad hG hM hF_low μ heps hK_pos hB_pos advHat hadv_meas hadv sVec
    hs_meas hs θ0 condLaw hcond_prob Hseq gseq θ grad F wStar rfl rfl rfl rfl rfl rfl hK_low
    hB_low hT_low htower hcond, ?_⟩
  rw [fedNpgAdmmTotalSamplesPerAgent_def, Nat.cast_mul]
  exact mul_le_mul hK_high hB_high (Nat.cast_nonneg B) ((Nat.cast_nonneg K).trans hK_high)

/-- End-to-end wired communication upper bound for multi-step `T`-inner-round `FedNPG-ADMM`
(`fedNpgAdmmMultiStepRun`): requires `1 ≤ T` (without any vacuous `2 * T < 1 + d` restriction),
proving expected stationary convergence `≤ eps`, `O(d * T * (1 - γ)⁻⁴ * ε⁻¹)` total uplink
scalars per agent, and `0 < fedNpgAdmmTotalCommPerAgent K T d`. -/
theorem fednpg_admm_mdp_multistep_comm_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {eps : ℝ} (heps : 0 < eps) {K B T : ℕ}
    (hK_pos : 0 < K) (hB_pos : 0 < B) (hT_pos : 1 ≤ T)
    (advHat : ℕ → Ω → ι → Fin B → ℝ) (hadv_meas : ∀ k i b, Measurable (fun ω ↦ advHat k ω i b))
    (hadv : ∀ k ω i b, |advHat k ω i b| ≤ R / (1 - γ))
    (sVec : ℕ → Ω → ι → Fin B → Euc d) (hs_meas : ∀ k i b, Measurable (fun ω ↦ sVec k ω i b))
    (hs : ∀ k ω i b, ‖sVec k ω i b‖ ≤ G) (θ0 : Euc d) (condLaw : ℕ → Ω → Measure Ω)
    (hcond_prob : ∀ k ω, IsProbabilityMeasure (condLaw k ω)) :
    let reg := dampedReg G (Fintype.card ι) B; let η := mdpMultiStepStepsize M G R γ μF
    let Hseq := fun ω k i ↦ agentEmpiricalFisher reg (sVec k) ω i
    let gseq := fun ω k i ↦ agentEmpiricalGrad γ (advHat k) (sVec k) ω i
    let θ := fun ω ↦ fedNpgAdmmMultiStepRun (Hseq ω) (gseq ω) (2 * G ^ 2) η T θ0
    let grad := fun u ↦ mdpPolicyGrad P r γ ρ (π u) (score u)
    let F := fun u ↦ fisherMatrix (visitationMeasure P γ ρ (π u)) (score u)
    let wStar := fun u ↦ mdpExactNpgDir P r γ ρ (π u) (score u)
    (∀ k ∈ Finset.range K, ∀ (φ : Euc d → (ι → Fin B → ℝ) → (ι → Fin B → Euc d) → ℝ),
      Measurable (fun p : Euc d × (ι → Fin B → ℝ) × (ι → Fin B → Euc d) ↦ φ p.1 p.2.1 p.2.2) →
      ∀ Cbd C : ℝ, (∀ u a s, |φ u a s| ≤ Cbd) → (∀ ω : Ω, ∫ ω', φ (θ ω k) (advHat k ω')
        (sVec k ω') ∂(condLaw k ω) ≤ C) → ∫ ω, φ (θ ω k) (advHat k ω) (sVec k ω) ∂μ ≤ C) →
    (∀ k ∈ Finset.range K, ∀ ω : Ω, let u := θ ω k; let νc := condLaw k ω
      (∀ i b, ∫ ω', samplePolicyGrad γ (advHat k ω' i b) (sVec k ω' i b) ∂νc = grad u) ∧
      (∀ p₁ p₂ : ι × Fin B, p₁ ≠ p₂ → ∫ ω', ⟪samplePolicyGrad γ (advHat k ω' p₁.1 p₁.2)
          (sVec k ω' p₁.1 p₁.2) - grad u, samplePolicyGrad γ (advHat k ω' p₂.1 p₂.2)
          (sVec k ω' p₂.1 p₂.2) - grad u⟫ ∂νc = 0) ∧
      (∀ i b r' c', ∫ ω', sampleFisherMatrix (sVec k ω' i b) r' c' ∂νc = F u r' c') ∧
      (∀ p₁ p₂ : ι × Fin B, p₁ ≠ p₂ → ∫ ω', ⟪matVec (sampleFisherMatrix (sVec k ω' p₁.1 p₁.2))
          (wStar u) - matVec (F u) (wStar u), matVec (sampleFisherMatrix (sVec k ω' p₂.1 p₂.2))
          (wStar u) - matVec (F u) (wStar u)⟫ ∂νc = 0) ∧
      (∀ p₁ p₂ p₃ p₄ : ι × Fin B, HasIsolatedIndex p₁ p₂ p₃ p₄ → ∫ ω',
        (frobInner (sampleFisherMatrix (sVec k ω' p₁.1 p₁.2) - F u)
            (sampleFisherMatrix (sVec k ω' p₂.1 p₂.2) - F u) *
          frobInner (sampleFisherMatrix (sVec k ω' p₃.1 p₃.2) - F u)
            (sampleFisherMatrix (sVec k ω' p₄.1 p₄.2) - F u)) ∂νc = 0)) →
    fedNpgAdmmMultiIterConst M G R γ μF / eps ≤ (K : ℝ) →
    (K : ℝ) ≤ fedNpgAdmmMultiIterConst M G R γ μF / eps + 1 →
    fedNpgAdmmMultiBatchConst G R μF / ((Fintype.card ι : ℝ) * (1 - γ) ^ 4 * eps) ≤ (B : ℝ) →
    (72 * G ^ 2 / μF) * Real.log (max 1 (fedNpgAdmmInnerRoundsConst G R γ μF / eps)) ≤ (T : ℝ) →
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∫ ω, ‖grad (θ ω k)‖ ^ 2 ∂μ ≤ eps ∧
      (fedNpgAdmmTotalCommPerAgent K T d : ℝ) ≤ 2 * (T : ℝ) * (d : ℝ) *
        (fedNpgAdmmMultiIterConst M G R γ μF / eps + 1) ∧
      0 < fedNpgAdmmTotalCommPerAgent K T d := by
  intro reg η Hseq gseq θ grad F wStar htower hcond hK_low hK_high hB_low hT_low
  refine ⟨fednpg_admm_mdp_sample_convergence P hd hγ0 hγ1 hr0 hrR hr_meas hM0 hG_pos hμF ρ
    hπ_meas hscore_meas hgrad hG hM hF_low μ heps hK_pos hB_pos advHat hadv_meas hadv sVec
    hs_meas hs θ0 condLaw hcond_prob Hseq gseq θ grad F wStar rfl rfl rfl rfl rfl rfl hK_low
    hB_low hT_low htower hcond, ?_, ?_⟩
  · rw [fedNpgAdmmTotalCommPerAgent_def]; push_cast
    linarith [mul_le_mul_of_nonneg_right hK_high (by positivity : 0 ≤ 2 * (T : ℝ) * (d : ℝ))]
  · have : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
    have : 0 < T := Nat.lt_of_lt_of_le Nat.zero_lt_one hT_pos
    rw [fedNpgAdmmTotalCommPerAgent_def]; positivity

end MultiStepMdpComplexity
end Papers.arxiv_2310_19807
