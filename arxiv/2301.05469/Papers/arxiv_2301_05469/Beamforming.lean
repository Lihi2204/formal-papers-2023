module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Fu, Weidong Mei, Rui Zhang,
   "Multi-Active/Passive-IRS Enabled Wireless Information and Power Transfer: Active IRS
   Deployment and Performance Analysis", arXiv:2301.05469 (v2),
   https://arxiv.org/abs/2301.05469v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2301_05469.GaussianNoise
public import Papers.arxiv_2301_05469.SystemModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Signal Model and Optimal Beamforming

This module formalizes the stochastic received-signal expectations and optimal BS/IRS beamforming
and active-IRS amplification design for `arXiv:2301.05469v2` under standard Lean axioms.

## Main declarations

* **Stochastic signal model and expectation bridges**: `airsReflectedSignal`,
  `airsPowerConstraint`, `airsReflectedPower_eq`, `receivedDesiredSignal`, `receivedNoiseSignal`,
  `receivedRfSignal`, `receivedSignal`, `receivedSnr`, `receivedPowerWpt`,
  `receivedSignal_snr_eq`, `receivedPowerWpt_eq`, `receivedSignal_totalPower_eq`.
* **Optimal beamforming and closed-form objectives**: `optimalAmpSq`, `optimalBsBeam`,
  `optimalIrsPhase`, `optimalBsBeam_normSq`, `dotProduct_optimalBsBeam`,
  `norm_dotProduct_le_sqrt_sum_normSq_mul`, `norm_dotProduct_sq_le_sum_normSq_mul`,
  `optimalIrsPhase_mem_Ico`,
  `optimalIrsPhase_mem_Icc`, `isUnimodularDiag_phaseDiag_optimalIrsPhase`,
  `steeringAlignment_optimalIrsPhase`, `irsPhase_paperEq_counterexample`, `gammaOpt`, `powerOpt`,
  `receivedSnr_mono_eta`, `receivedPowerWpt_mono_eta`, `receivedSnr_at_optimal`,
  `receivedSnr_le_gammaOpt`, `receivedSnr_le_gammaOpt_of_isUnimodularDiag`,
  `receivedPowerWpt_at_optimal`, `receivedPowerWpt_le_powerOpt`,
  `receivedPowerWpt_le_powerOpt_of_isUnimodularDiag`.

## Source correspondence

Corresponds to Sections II, III.A, and IV.A of
`Deployment_CL_final.tex` (`arXiv:2301.05469v2`):
* Equations (6)--(7):
  `receivedSignal`, `airsReflectedSignal`, `airsPowerConstraint`, `airsReflectedPower_eq`.
* Equations (8)--(10):
  `receivedSnr`, `receivedSignal_snr_eq`, `receivedSnr_mono_eta`, `optimalAmpSq`, `optimalBsBeam`.
* Equation (11): `optimalIrsPhase` (repaired with wrapped
  $-\arg([\tilde{\bm s}_{k-1,k,r}]_n [\tilde{\bm s}_{k,k+1,t}^{\sf H}]_n) \in [0, 2\pi)$),
  `optimalIrsPhase_mem_Ico`, `optimalIrsPhase_mem_Icc`,
  `isUnimodularDiag_phaseDiag_optimalIrsPhase`, and `irsPhase_paperEq_counterexample`.
* Equations (12), (24)--(25): `gammaOpt`, `receivedPowerWpt`, `receivedPowerWpt_eq`,
  `receivedPowerWpt_mono_eta`, `powerOpt`, `receivedSnr_at_optimal`, `receivedSnr_le_gammaOpt`,
  `receivedSnr_le_gammaOpt_of_isUnimodularDiag`, `receivedPowerWpt_at_optimal`,
  `receivedPowerWpt_le_powerOpt`, `receivedPowerWpt_le_powerOpt_of_isUnimodularDiag`.

## Formalization Notes

* Equation (11) (`\label{Eq:IRS phase}`, line 216 of `Deployment_CL_final.tex`,
  `arXiv:2301.05469v2`): writes $\theta_{k,n} = \arg([\tilde{\bm s}_{k-1,k,r}]_n
  [\tilde{\bm s}^{\sf H}_{k,k+1,t}]_n)$ without the minus sign; maximizing $|A_k|$ requires
  $\theta_{k,n} \equiv -\arg([\tilde{\bm s}_{k-1,k,r}]_n
  [\tilde{\bm s}^{\sf H}_{k,k+1,t}]_n) \pmod{2\pi}$. Verified by `steeringAlignment_optimalIrsPhase`
  and the concrete $N = 2$ ULA counterexample `irsPhase_paperEq_counterexample`.
-/

public section

namespace Papers.arxiv_2301_05469

open MeasureTheory ProbabilityTheory Complex PaperLib
open scoped BigOperators Matrix

/-! ### Private Algebraic and Order Helpers -/

section PrivateHelpers

private lemma pow_two_mul_nonneg (x : ℝ) (n : ℕ) : 0 ≤ x ^ (2 * n) := by
  rw [mul_comm 2 n, pow_mul]
  exact sq_nonneg _

private lemma div_linear_add_mono {e₁ e₂ a b c : ℝ} (he₁ : 0 ≤ e₁) (hle : e₁ ≤ e₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    (e₁ * a) / (e₁ * b + c) ≤ (e₂ * a) / (e₂ * b + c) := by
  have he₂ : 0 ≤ e₂ := he₁.trans hle
  have hd₁ : 0 < e₁ * b + c := by positivity
  have hd₂ : 0 < e₂ * b + c := by positivity
  rw [div_le_div_iff₀ hd₁ hd₂]
  have hdiff : (e₂ * a) * (e₁ * b + c) - (e₁ * a) * (e₂ * b + c) = (e₂ - e₁) * a * c := by ring
  have hnonneg : 0 ≤ (e₂ - e₁) * a * c := by
    have h1 : 0 ≤ e₂ - e₁ := sub_nonneg.mpr hle
    positivity
  linarith

private lemma prod_Icc_norm_steeringAlignment_sq_le {l Na Np : ℕ}
    {sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) {a b : ℕ}
    (h_ne : ∀ k ∈ Finset.Icc a b, k ≠ l) :
    ∏ k ∈ Finset.Icc a b, ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2 ≤
      (Np : ℝ) ^ (2 * (b + 1 - a)) := by
  have hterm : ∀ k ∈ Finset.Icc a b,
      ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2 ≤ (Np : ℝ) ^ 2 := by
    intro k hk
    have hbd : ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ≤ (Np : ℝ) :=
      (norm_steeringAlignment_phaseDiag_le_card (hsOut k) (hsIn k) (θ k)).trans_eq
        (by rw [nodeDim_of_ne (h_ne k hk)])
    exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  have hprod := Finset.prod_le_prod₀
    (fun k _ ↦ sq_nonneg ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖) hterm
  refine hprod.trans_eq ?_
  rw [Finset.prod_const, Nat.card_Icc, ← pow_mul, mul_comm]

private lemma prod_Icc_split_at {J l : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J) (f : ℕ → ℝ) :
    ∏ k ∈ Finset.Icc 1 J, f k =
      (∏ k ∈ Finset.Icc 1 (l - 1), f k) * f l * (∏ k ∈ Finset.Icc (l + 1) J, f k) := by
  have hsplit : Finset.Icc 1 J = insert l (Finset.Icc 1 (l - 1) ∪ Finset.Icc (l + 1) J) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have hl_not : l ∉ Finset.Icc 1 (l - 1) ∪ Finset.Icc (l + 1) J := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (l - 1)) (Finset.Icc (l + 1) J) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hsplit, Finset.prod_insert hl_not, Finset.prod_union hdisj]
  ring

private lemma exp_two_pi_mul_I_sub_mul_I (a : ℝ) :
    Complex.exp (Complex.I * ((2 * Real.pi - a : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (a : ℂ)) := by
  have harg : Complex.I * ((2 * Real.pi - a : ℝ) : ℂ) =
      -Complex.I * (a : ℂ) + (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

end PrivateHelpers

/-! ### 1. Stochastic Signal Model and Gaussian Expectation Bridges -/

section SignalModel

/-- Signal reflected by the `Na` elements of AIRS `l`:
`η * Φ_l * (h_{TA}(l) * s + n_a)` on `ComplexGaussianSpace Na`. -/
noncomputable def airsReflectedSignal (κB κI dB dI lam : ℝ) (l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ)
    (ω : ComplexGaussianSpace Na) (n : Fin Na) : ℂ :=
  ((η : ℂ) • (phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
    (gaussSignal ω • txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w +
      Matrix.replicateCol (Fin 1) (gaussAirsNoise ω)))) n 0

/-- Definitional unfolding of `airsReflectedSignal`. -/
theorem airsReflectedSignal_def (κB κI dB dI lam : ℝ) (l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ)
    (ω : ComplexGaussianSpace Na) (n : Fin Na) :
    airsReflectedSignal κB κI dB dI lam l Na Np M h01t sIn sOut θ w η ω n =
      ((η : ℂ) • (phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
        (gaussSignal ω • txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w +
          Matrix.replicateCol (Fin 1) (gaussAirsNoise ω)))) n 0 := by
  rfl

/-- Elementwise expansion of `airsReflectedSignal` at AIRS element `n`. -/
@[simp]
theorem airsReflectedSignal_apply (κB κI dB dI lam : ℝ) (l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ)
    (ω : ComplexGaussianSpace Na) (n : Fin Na) :
    airsReflectedSignal κB κI dB dI lam l Na Np M h01t sIn sOut θ w η ω n =
      (η : ℂ) * Complex.exp (Complex.I * θ l (Fin.cast (nodeDim_self l Na Np).symm n)) *
        (txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w n 0 * gaussSignal ω +
          gaussAirsNoise ω n) := by
  rw [airsReflectedSignal_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Finset.sum_eq_single n]
  · rw [phaseDiag_apply_same, Function.comp_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.replicateCol_apply]
    ring
  · intro j _ hjn; rw [phaseDiag_apply_ne _ hjn.symm, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ n) hn

/-- Per-element amplification power constraint at the active IRS with power budget `Pa` and
noise variance `σSq`. -/
noncomputable def airsPowerConstraint (κB κI σSq Pa : ℝ) (l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ) : Prop :=
  η ^ 2 * (κB ^ 2 * κI ^ (2 * (l - 1)) * ‖star h01t ⬝ᵥ w‖ ^ 2 *
    (∏ k ∈ Finset.Icc 1 (l - 1),
      ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2) + σSq) ≤ Pa

/-- Definitional unfolding of `airsPowerConstraint`. -/
theorem airsPowerConstraint_def (κB κI σSq Pa : ℝ) (l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ) :
    airsPowerConstraint κB κI σSq Pa l Na Np M h01t sIn sOut θ w η ↔
      η ^ 2 * (κB ^ 2 * κI ^ (2 * (l - 1)) * ‖star h01t ⬝ᵥ w‖ ^ 2 *
        (∏ k ∈ Finset.Icc 1 (l - 1),
          ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2) + σSq) ≤ Pa := by rfl

/-- Expected reflected signal power at any AIRS element `n` under `complexGaussianMeasure Na σ`. -/
theorem airsReflectedPower_eq (κB κI dB dI lam σ : ℝ) {l Na Np M : ℕ} (hl : 1 ≤ l)
    (h01t : Fin M → ℂ) {sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ}
    (hsIn : ∀ m, ‖sIn l m‖ = 1)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ) (n : Fin Na) :
    ∫ ω, ‖airsReflectedSignal κB κI dB dI lam l Na Np M h01t sIn sOut θ w η ω n‖ ^ 2
        ∂(complexGaussianMeasure Na σ) =
      η ^ 2 * (κB ^ 2 * κI ^ (2 * (l - 1)) * ‖star h01t ⬝ᵥ w‖ ^ 2 *
        (∏ k ∈ Finset.Icc 1 (l - 1),
          ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2) + σ ^ 2) := by
  let u : ℂ := Complex.exp (Complex.I * θ l (Fin.cast (nodeDim_self l Na Np).symm n))
  let c : ℂ := (η : ℂ) * u * txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w n 0
  let d : ℂ := (η : ℂ) * u
  have hrew : (fun ω : ComplexGaussianSpace Na ↦
      ‖airsReflectedSignal κB κI dB dI lam l Na Np M h01t sIn sOut θ w η ω n‖ ^ 2) =
      fun ω ↦ ‖c * gaussSignal ω + d * gaussAirsNoise ω n‖ ^ 2 := by
    ext ω; rw [airsReflectedSignal_apply]; congr 2; dsimp only [c, d, u]; ring
  have hu : ‖u‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hc_norm : ‖c‖ ^ 2 = η ^ 2 *
      ‖txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w n 0‖ ^ 2 := by
    dsimp only [c]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu, mul_one,
      mul_pow, sq_abs]
  have hd_norm : ‖d‖ ^ 2 = η ^ 2 := by
    dsimp only [d]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hu, mul_one, sq_abs]
  rw [hrew, integral_normSq_signal_add_single_airsNoise, hc_norm, hd_norm,
    txAirsChannel_entry_normSq_eq κB κI dB dI lam hl h01t hsIn θ w n]
  ring

/-- Desired signal component at the user receiver on `ComplexGaussianSpace Na`. -/
noncomputable def receivedDesiredSignal (κB κI κU dB dI dU lam : ℝ) (J l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ)
    (ω : ComplexGaussianSpace Na) : ℂ :=
  (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
    ((η : ℂ) • (phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
      (gaussSignal ω • txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w)))) 0 0

/-- Definitional unfolding of `receivedDesiredSignal`. -/
theorem receivedDesiredSignal_def (κB κI κU dB dI dU lam : ℝ) (J l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ)
    (ω : ComplexGaussianSpace Na) :
    receivedDesiredSignal κB κI κU dB dI dU lam J l Na Np M h01t sIn sOut θ w η ω =
      (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
        ((η : ℂ) • (phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
          (gaussSignal ω • txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w))))
        0 0 := by rfl

/-- Total noise component (amplified AIRS noise plus receiver AWGN) at the user receiver. -/
noncomputable def receivedNoiseSignal (κI κU dI dU lam : ℝ) (J l Na Np : ℕ)
    (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (η : ℝ)
    (ω : ComplexGaussianSpace Na) : ℂ :=
  (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
    ((η : ℂ) • (phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
      Matrix.replicateCol (Fin 1) (gaussAirsNoise ω)))) 0 0 + gaussAwgn ω

/-- Definitional unfolding of `receivedNoiseSignal`. -/
theorem receivedNoiseSignal_def (κI κU dI dU lam : ℝ) (J l Na Np : ℕ)
    (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (η : ℝ)
    (ω : ComplexGaussianSpace Na) :
    receivedNoiseSignal κI κU dI dU lam J l Na Np sIn sOut θ η ω =
      (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
        ((η : ℂ) • (phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
          Matrix.replicateCol (Fin 1) (gaussAirsNoise ω)))) 0 0 + gaussAwgn ω := by rfl

/-- Received RF signal at the user (desired signal plus amplified AIRS noise, excluding
receiver AWGN) on `ComplexGaussianSpace Na`. -/
noncomputable def receivedRfSignal (κB κI κU dB dI dU lam : ℝ) (J l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ)
    (ω : ComplexGaussianSpace Na) : ℂ :=
  (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
    Matrix.replicateCol (Fin 1)
      (airsReflectedSignal κB κI dB dI lam l Na Np M h01t sIn sOut θ w η ω)) 0 0

/-- Definitional unfolding of `receivedRfSignal`. -/
theorem receivedRfSignal_def (κB κI κU dB dI dU lam : ℝ) (J l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ)
    (ω : ComplexGaussianSpace Na) :
    receivedRfSignal κB κI κU dB dI dU lam J l Na Np M h01t sIn sOut θ w η ω =
      (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
        Matrix.replicateCol (Fin 1)
          (airsReflectedSignal κB κI dB dI lam l Na Np M h01t sIn sOut θ w η ω)) 0 0 := by rfl

/-- Total received baseband signal at the user:
`y_r = h_{AR}(l)^H * η * Φ_l * (h_{TA}(l) * s + n_a) + z`. -/
noncomputable def receivedSignal (κB κI κU dB dI dU lam : ℝ) (J l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ)
    (ω : ComplexGaussianSpace Na) : ℂ :=
  receivedRfSignal κB κI κU dB dI dU lam J l Na Np M h01t sIn sOut θ w η ω + gaussAwgn ω

/-- Definitional unfolding of `receivedSignal`. -/
theorem receivedSignal_def (κB κI κU dB dI dU lam : ℝ) (J l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ)
    (ω : ComplexGaussianSpace Na) :
    receivedSignal κB κI κU dB dI dU lam J l Na Np M h01t sIn sOut θ w η ω =
      receivedRfSignal κB κI κU dB dI dU lam J l Na Np M h01t sIn sOut θ w η ω +
        gaussAwgn ω := by rfl

/-- Scalar expansion of `receivedDesiredSignal` as `a * s`. -/
theorem receivedDesiredSignal_eq (κB κI κU dB dI dU lam : ℝ) (J l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ)
    (ω : ComplexGaussianSpace Na) :
    receivedDesiredSignal κB κI κU dB dI dU lam J l Na Np M h01t sIn sOut θ w η ω =
      ((η : ℂ) * (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
        phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
        txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w) 0 0) * gaussSignal ω := by
  rw [receivedDesiredSignal_def, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.mul_assoc]
  ring

/-- Scalar expansion of `receivedNoiseSignal` as `∑ i, b_i * n_{a,i} + z`. -/
theorem receivedNoiseSignal_eq (κI κU dI dU lam : ℝ) (J l Na Np : ℕ)
    (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (η : ℝ)
    (ω : ComplexGaussianSpace Na) :
    receivedNoiseSignal κI κU dI dU lam J l Na Np sIn sOut θ η ω =
      (∑ i : Fin Na, ((η : ℂ) * (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
        phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm)) 0 i) * gaussAirsNoise ω i) +
      gaussAwgn ω := by
  rw [receivedNoiseSignal_def, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    ← Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.replicateCol_apply]
  ring

/-- Scalar expansion of `receivedRfSignal` as `a * s + ∑ i, b_i * n_{a,i}`. -/
theorem receivedRfSignal_eq (κB κI κU dB dI dU lam : ℝ) (J l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ)
    (ω : ComplexGaussianSpace Na) :
    receivedRfSignal κB κI κU dB dI dU lam J l Na Np M h01t sIn sOut θ w η ω =
      ((η : ℂ) * (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
        phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
        txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w) 0 0) * gaussSignal ω +
      ∑ i : Fin Na, ((η : ℂ) * (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
        phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm)) 0 i) * gaussAirsNoise ω i := by
  rw [receivedRfSignal_def]
  have hcol : Matrix.replicateCol (Fin 1)
      (airsReflectedSignal κB κI dB dI lam l Na Np M h01t sIn sOut θ w η ω) =
      (η : ℂ) • (phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
        (gaussSignal ω • txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w +
          Matrix.replicateCol (Fin 1) (gaussAirsNoise ω))) := by
    ext i j; obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [Matrix.replicateCol_apply, airsReflectedSignal_def]
  rw [hcol, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, mul_add]
  congr 1
  · rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]; ring
  · rw [← Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.replicateCol_apply]; ring

/-- Decomposition of `receivedSignal` into desired signal and total noise. -/
theorem receivedSignal_eq_desired_add_noise (κB κI κU dB dI dU lam : ℝ) (J l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ)
    (ω : ComplexGaussianSpace Na) :
    receivedSignal κB κI κU dB dI dU lam J l Na Np M h01t sIn sOut θ w η ω =
      receivedDesiredSignal κB κI κU dB dI dU lam J l Na Np M h01t sIn sOut θ w η ω +
        receivedNoiseSignal κI κU dI dU lam J l Na Np sIn sOut θ η ω := by
  rw [receivedSignal_def, receivedRfSignal_eq, receivedDesiredSignal_eq, receivedNoiseSignal_eq]
  ring

/-- Received SNR `γ(l, η, {Φ_k}, w)` in the WIT setting for noise variance `σSq`. -/
noncomputable def receivedSnr (κB κI κU dB dI dU lam σSq : ℝ) (J l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ) : ℝ :=
  (η ^ 2 * ‖(airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
      phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
      txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w) 0 0‖ ^ 2) /
    (η ^ 2 * (∑ n : Fin Na, ‖(airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
      phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm)) 0 n‖ ^ 2) * σSq + σSq)

/-- Definitional unfolding of `receivedSnr`. -/
theorem receivedSnr_def (κB κI κU dB dI dU lam σSq : ℝ) (J l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ) :
    receivedSnr κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θ w η =
      (η ^ 2 * ‖(airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
          phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
          txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w) 0 0‖ ^ 2) /
        (η ^ 2 * (∑ n : Fin Na, ‖(airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
          phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm)) 0 n‖ ^ 2) * σSq +
          σSq) := by rfl

/-- Received RF power `Q(l, η, {Φ_k}, w)` in the WPT setting (excluding receiver AWGN) for
AIRS noise variance `σSq`. -/
noncomputable def receivedPowerWpt (κB κI κU dB dI dU lam σSq : ℝ) (J l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ) : ℝ :=
  η ^ 2 * (‖(airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
      phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
      txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w) 0 0‖ ^ 2 +
    σSq * ∑ n : Fin Na, ‖airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ 0 n‖ ^ 2)

/-- Definitional unfolding of `receivedPowerWpt`. -/
theorem receivedPowerWpt_def (κB κI κU dB dI dU lam σSq : ℝ) (J l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ) :
    receivedPowerWpt κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θ w η =
      η ^ 2 * (‖(airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
          phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
          txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w) 0 0‖ ^ 2 +
        σSq * ∑ n : Fin Na, ‖airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ 0 n‖ ^ 2) := by rfl

private lemma received_coeff_norms (κB κI κU dB dI dU lam : ℝ) (J l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ) :
    let a : ℂ := (η : ℂ) * (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
      phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
      txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w) 0 0
    let b : Fin Na → ℂ := fun i ↦ (η : ℂ) * (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
      phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm)) 0 i
    ‖a‖ ^ 2 = η ^ 2 * ‖(airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
        phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
        txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w) 0 0‖ ^ 2 ∧
    (∑ i : Fin Na, ‖b i‖ ^ 2 =
      η ^ 2 * ∑ i : Fin Na, ‖(airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
        phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm)) 0 i‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · simp_rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]

/-- The ratio of desired-signal second moment to total-noise second moment under
`complexGaussianMeasure Na σ` equals `receivedSnr`. -/
theorem receivedSignal_snr_eq (κB κI κU dB dI dU lam σ : ℝ) (J l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ) :
    (∫ ω, ‖receivedDesiredSignal κB κI κU dB dI dU lam J l Na Np M h01t sIn sOut θ w η ω‖ ^ 2
        ∂(complexGaussianMeasure Na σ)) /
      (∫ ω, ‖receivedNoiseSignal κI κU dI dU lam J l Na Np sIn sOut θ η ω‖ ^ 2
        ∂(complexGaussianMeasure Na σ)) =
      receivedSnr κB κI κU dB dI dU lam (σ ^ 2) J l Na Np M h01t sIn sOut θ w η := by
  obtain ⟨ha, hb⟩ := received_coeff_norms κB κI κU dB dI dU lam J l Na Np M h01t sIn sOut θ w η
  have hsig_rew : (fun ω : ComplexGaussianSpace Na ↦
      ‖receivedDesiredSignal κB κI κU dB dI dU lam J l Na Np M h01t sIn sOut θ w η ω‖ ^ 2) =
      fun ω ↦ ‖((η : ℂ) * (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
        phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
        txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w) 0 0) *
        gaussSignal ω‖ ^ 2 := by
    ext ω; rw [receivedDesiredSignal_eq]
  have hnoise_rew : (fun ω : ComplexGaussianSpace Na ↦
      ‖receivedNoiseSignal κI κU dI dU lam J l Na Np sIn sOut θ η ω‖ ^ 2) =
      fun ω ↦ ‖(0 : ℂ) * gaussSignal ω +
        (∑ i : Fin Na, ((η : ℂ) * (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
          phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm)) 0 i) * gaussAirsNoise ω i) +
        gaussAwgn ω‖ ^ 2 := by
    ext ω; rw [receivedNoiseSignal_eq, zero_mul, zero_add]
  rw [hsig_rew, hnoise_rew, integral_normSq_const_mul, integral_normSq_gaussSignal, mul_one, ha,
    integral_normSq_signal_add_airsNoise_add_awgn, norm_zero, zero_pow two_ne_zero, zero_add, hb,
    receivedSnr_def]

/-- Expected received RF power (excluding receiver AWGN `z`) under `complexGaussianMeasure Na σ`
equals `receivedPowerWpt`. -/
theorem receivedPowerWpt_eq (κB κI κU dB dI dU lam σ : ℝ) (J l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ) :
    ∫ ω, ‖receivedRfSignal κB κI κU dB dI dU lam J l Na Np M h01t sIn sOut θ w η ω‖ ^ 2
        ∂(complexGaussianMeasure Na σ) =
      receivedPowerWpt κB κI κU dB dI dU lam (σ ^ 2) J l Na Np M h01t sIn sOut θ w η := by
  obtain ⟨ha, hb⟩ := received_coeff_norms κB κI κU dB dI dU lam J l Na Np M h01t sIn sOut θ w η
  have hrew : (fun ω : ComplexGaussianSpace Na ↦
      ‖receivedRfSignal κB κI κU dB dI dU lam J l Na Np M h01t sIn sOut θ w η ω‖ ^ 2) =
      fun ω ↦ ‖((η : ℂ) * (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
        phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
        txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w) 0 0) * gaussSignal ω +
        ∑ i : Fin Na, ((η : ℂ) * (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
          phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm)) 0 i) *
          gaussAirsNoise ω i‖ ^ 2 := by
    ext ω; rw [receivedRfSignal_eq]
  rw [hrew, integral_normSq_signal_add_airsNoise, ha, hb, airsRxRow_mul_phaseDiag_normSq_eq,
    receivedPowerWpt_def]
  ring

/-- Expected total received power (including receiver AWGN `z`) equals `receivedPowerWpt + σ²`. -/
theorem receivedSignal_totalPower_eq (κB κI κU dB dI dU lam σ : ℝ) (J l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ) :
    ∫ ω, ‖receivedSignal κB κI κU dB dI dU lam J l Na Np M h01t sIn sOut θ w η ω‖ ^ 2
        ∂(complexGaussianMeasure Na σ) =
      receivedPowerWpt κB κI κU dB dI dU lam (σ ^ 2) J l Na Np M h01t sIn sOut θ w η + σ ^ 2 := by
  obtain ⟨ha, hb⟩ := received_coeff_norms κB κI κU dB dI dU lam J l Na Np M h01t sIn sOut θ w η
  have hrew : (fun ω : ComplexGaussianSpace Na ↦
      ‖receivedSignal κB κI κU dB dI dU lam J l Na Np M h01t sIn sOut θ w η ω‖ ^ 2) =
      fun ω ↦ ‖((η : ℂ) * (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
        phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
        txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w) 0 0) * gaussSignal ω +
        (∑ i : Fin Na, ((η : ℂ) * (airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
          phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm)) 0 i) *
          gaussAirsNoise ω i) + gaussAwgn ω‖ ^ 2 := by
    ext ω; rw [receivedSignal_def, receivedRfSignal_eq]
  rw [hrew, integral_normSq_signal_add_airsNoise_add_awgn, ha, hb,
    airsRxRow_mul_phaseDiag_normSq_eq, receivedPowerWpt_def]
  ring

end SignalModel

/-! ### 2. Closed-Form Objectives and Optimal BS/IRS Beamforming -/

section OptimalBeamforming

/-- Optimal squared AIRS amplification gain `η²` saturating the per-element power budget `Pa`. -/
noncomputable def optimalAmpSq (κB κI σSq Pa : ℝ) (l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) : ℝ :=
  Pa / (κB ^ 2 * κI ^ (2 * (l - 1)) * ‖star h01t ⬝ᵥ w‖ ^ 2 *
    (∏ k ∈ Finset.Icc 1 (l - 1),
      ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2) + σSq)

/-- Definitional unfolding of `optimalAmpSq`. -/
theorem optimalAmpSq_def (κB κI σSq Pa : ℝ) (l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) :
    optimalAmpSq κB κI σSq Pa l Na Np M h01t sIn sOut θ w =
      Pa / (κB ^ 2 * κI ^ (2 * (l - 1)) * ‖star h01t ⬝ᵥ w‖ ^ 2 *
        (∏ k ∈ Finset.Icc 1 (l - 1),
          ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2) + σSq) := by rfl

/-- `optimalAmpSq` is nonnegative whenever `Pa ≥ 0` and `σSq ≥ 0`. -/
theorem optimalAmpSq_nonneg {κB κI σSq Pa : ℝ} (hPa : 0 ≤ Pa) (hσ : 0 ≤ σSq) (l Na Np M : ℕ)
    (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) :
    0 ≤ optimalAmpSq κB κI σSq Pa l Na Np M h01t sIn sOut θ w := by
  rw [optimalAmpSq_def]
  have hκI := pow_two_mul_nonneg κI (l - 1)
  have hprod : 0 ≤ ∏ k ∈ Finset.Icc 1 (l - 1),
      ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2 :=
    Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  positivity

/-- Choosing `η` with `η ^ 2 = optimalAmpSq ...` achieves equality in `airsPowerConstraint` when
`σSq > 0`. -/
theorem airsPowerConstraint_of_sq_eq_optimalAmpSq {κB κI σSq Pa : ℝ} (hσ : 0 < σSq)
    (l Na Np M : ℕ) (h01t : Fin M → ℂ) (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) {η : ℝ}
    (hη : η ^ 2 = optimalAmpSq κB κI σSq Pa l Na Np M h01t sIn sOut θ w) :
    airsPowerConstraint κB κI σSq Pa l Na Np M h01t sIn sOut θ w η := by
  rw [airsPowerConstraint_def, hη, optimalAmpSq_def]
  have hκI := pow_two_mul_nonneg κI (l - 1)
  have hprod : 0 ≤ ∏ k ∈ Finset.Icc 1 (l - 1),
      ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2 :=
    Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have hden : 0 < κB ^ 2 * κI ^ (2 * (l - 1)) * ‖star h01t ⬝ᵥ w‖ ^ 2 *
      (∏ k ∈ Finset.Icc 1 (l - 1),
        ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2) + σSq := by positivity
  rw [div_mul_cancel₀ _ hden.ne']

/-- Optimal BS maximum-ratio transmit beamforming vector `√Pt * h_{0,1,t} / ‖h_{0,1,t}‖₂`. -/
noncomputable def optimalBsBeam (Pt : ℝ) {M : ℕ} (h01t : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ ((Real.sqrt Pt / Real.sqrt (∑ i : Fin M, ‖h01t i‖ ^ 2) : ℝ) : ℂ) * h01t m

/-- Definitional unfolding of `optimalBsBeam`. -/
theorem optimalBsBeam_def (Pt : ℝ) {M : ℕ} (h01t : Fin M → ℂ) :
    optimalBsBeam Pt h01t =
      fun m ↦ ((Real.sqrt Pt / Real.sqrt (∑ i : Fin M, ‖h01t i‖ ^ 2) : ℝ) : ℂ) *
        h01t m := by rfl

/-- Entrywise evaluation of `optimalBsBeam`. -/
@[simp]
theorem optimalBsBeam_apply (Pt : ℝ) {M : ℕ} (h01t : Fin M → ℂ) (m : Fin M) :
    optimalBsBeam Pt h01t m =
      ((Real.sqrt Pt / Real.sqrt (∑ i : Fin M, ‖h01t i‖ ^ 2) : ℝ) : ℂ) * h01t m := by rfl

/-- General Cauchy-Schwarz bound for the complex dot product on `Fin M → ℂ`. -/
theorem norm_dotProduct_sq_le_sum_mul_sum {M : ℕ} (u v : Fin M → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ m : Fin M, ‖u m‖ ^ 2) * (∑ m : Fin M, ‖v m‖ ^ 2) := by
  have h1 : ‖star u ⬝ᵥ v‖ ≤ ∑ m : Fin M, ‖u m‖ * ‖v m‖ := by
    rw [dotProduct]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [norm_mul, Pi.star_apply, norm_star]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m ↦ ‖u m‖) (fun m ↦ ‖v m‖))

/-- Squared Euclidean norm of `optimalBsBeam Pt h01t` equals `Pt` for any nonzero `h01t` and
`Pt ≥ 0`. -/
theorem optimalBsBeam_normSq_of_pos {Pt : ℝ} (hPt : 0 ≤ Pt) {M : ℕ} {h01t : Fin M → ℂ}
    (hh : 0 < ∑ i : Fin M, ‖h01t i‖ ^ 2) :
    ∑ m : Fin M, ‖optimalBsBeam Pt h01t m‖ ^ 2 = Pt := by
  have hsq : Real.sqrt (∑ i : Fin M, ‖h01t i‖ ^ 2) ^ 2 = ∑ i : Fin M, ‖h01t i‖ ^ 2 :=
    Real.sq_sqrt hh.le
  simp_rw [optimalBsBeam_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← Finset.mul_sum, div_pow, Real.sq_sqrt hPt, hsq]
  exact div_mul_cancel₀ Pt hh.ne'

/-- Squared Euclidean norm of `optimalBsBeam Pt h01t` equals `Pt` for unit-modulus `h01t` and
`M ≥ 1`. -/
theorem optimalBsBeam_normSq {Pt : ℝ} (hPt : 0 ≤ Pt) {M : ℕ} (hM : 1 ≤ M)
    {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1) :
    ∑ m : Fin M, ‖optimalBsBeam Pt h01t m‖ ^ 2 = Pt := by
  have hsum : ∑ i : Fin M, ‖h01t i‖ ^ 2 = (M : ℝ) := by simp [hh]
  exact optimalBsBeam_normSq_of_pos hPt (hsum ▸ Nat.cast_pos.mpr hM)

/-- Magnitude of the inner product `star h01t ⬝ᵥ optimalBsBeam Pt h01t` equals `√(Pt * M)`. -/
theorem dotProduct_optimalBsBeam {Pt : ℝ} (hPt : 0 ≤ Pt) {M : ℕ} (hM : 1 ≤ M)
    {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1) :
    ‖star h01t ⬝ᵥ optimalBsBeam Pt h01t‖ = Real.sqrt (Pt * M) := by
  have hsum : ∑ i : Fin M, ‖h01t i‖ ^ 2 = (M : ℝ) := by simp [hh]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsqrtM : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
  have hdot : star h01t ⬝ᵥ optimalBsBeam Pt h01t = ((Real.sqrt (Pt * M) : ℝ) : ℂ) := by
    rw [dotProduct]; simp_rw [Pi.star_apply]
    have hterm : ∀ m : Fin M, star (h01t m) * optimalBsBeam Pt h01t m =
        ((Real.sqrt Pt / Real.sqrt (M : ℝ) : ℝ) : ℂ) := by
      intro m; rw [optimalBsBeam_apply, hsum]
      have hns : Complex.normSq (h01t m) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hh m, one_pow]
      have hss : star (h01t m) * h01t m = 1 := by
        have hconj : star (h01t m) * h01t m = ((Complex.normSq (h01t m) : ℝ) : ℂ) := by
          rw [Complex.normSq_eq_conj_mul_self]; rfl
        rw [hconj, hns, Complex.ofReal_one]
      calc star (h01t m) * (((Real.sqrt Pt / Real.sqrt (M : ℝ) : ℝ) : ℂ) * h01t m) =
            ((Real.sqrt Pt / Real.sqrt (M : ℝ) : ℝ) : ℂ) * (star (h01t m) * h01t m) := by ring
        _ = ((Real.sqrt Pt / Real.sqrt (M : ℝ) : ℝ) : ℂ) := by rw [hss, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hreal : (M : ℝ) * (Real.sqrt Pt / Real.sqrt (M : ℝ)) = Real.sqrt (Pt * M) := by
      rw [Real.sqrt_mul hPt]
      calc
        (M : ℝ) * (Real.sqrt Pt / Real.sqrt (M : ℝ)) =
            Real.sqrt Pt * ((Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) / Real.sqrt (M : ℝ)) := by
          rw [Real.mul_self_sqrt hMpos.le]; ring
        _ = Real.sqrt Pt * Real.sqrt (M : ℝ) := by rw [mul_div_cancel_right₀ _ hsqrtM]
    simpa [Complex.ofReal_mul] using congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  rw [hdot, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Squared Cauchy-Schwarz bound `‖star h01t ⬝ᵥ w‖ ^ 2 ≤ (∑ m, ‖w m‖ ^ 2) * M` for
unit-modulus `h01t`. -/
theorem norm_dotProduct_sq_le_sum_normSq_mul {M : ℕ} {h01t : Fin M → ℂ}
    (hh : ∀ m, ‖h01t m‖ = 1) (w : Fin M → ℂ) :
    ‖star h01t ⬝ᵥ w‖ ^ 2 ≤ (∑ m : Fin M, ‖w m‖ ^ 2) * M := by
  have hsum : ∑ m : Fin M, ‖h01t m‖ ^ 2 = (M : ℝ) := by simp [hh]
  have hcs := norm_dotProduct_sq_le_sum_mul_sum h01t w
  rw [hsum] at hcs
  linarith

/-- Cauchy-Schwarz bound `‖star h01t ⬝ᵥ w‖ ≤ √((∑ m, ‖w m‖ ^ 2) * M)` for
unit-modulus `h01t`. -/
theorem norm_dotProduct_le_sqrt_sum_normSq_mul {M : ℕ} {h01t : Fin M → ℂ}
    (hh : ∀ m, ‖h01t m‖ = 1) (w : Fin M → ℂ) :
    ‖star h01t ⬝ᵥ w‖ ≤ Real.sqrt ((∑ m : Fin M, ‖w m‖ ^ 2) * M) :=
  Real.le_sqrt_of_sq_le (norm_dotProduct_sq_le_sum_normSq_mul hh w)

/-- Optimal IRS phase shifts cancelling the incoming/outgoing steering phase and wrapped into
`[0, 2π)`: `-arg(sr n * star (st n)) mod 2π`. -/
noncomputable def optimalIrsPhase {N : ℕ} (st sr : Fin N → ℂ) : Fin N → ℝ :=
  fun n ↦ let a := Complex.arg (sr n * star (st n)); if a ≤ 0 then -a else 2 * Real.pi - a

/-- Definitional unfolding of `optimalIrsPhase`. -/
theorem optimalIrsPhase_def {N : ℕ} (st sr : Fin N → ℂ) :
    optimalIrsPhase st sr = fun n ↦
      let a := Complex.arg (sr n * star (st n)); if a ≤ 0 then -a else 2 * Real.pi - a := by rfl

/-- Every entry of `optimalIrsPhase` lies in `[0, 2π)`. -/
theorem optimalIrsPhase_mem_Ico {N : ℕ} (st sr : Fin N → ℂ) (n : Fin N) :
    0 ≤ optimalIrsPhase st sr n ∧ optimalIrsPhase st sr n < 2 * Real.pi := by
  rw [optimalIrsPhase_def]; dsimp only
  have hlt : -Real.pi < Complex.arg (sr n * star (st n)) := Complex.neg_pi_lt_arg _
  have hle : Complex.arg (sr n * star (st n)) ≤ Real.pi := Complex.arg_le_pi _
  split_ifs <;> constructor <;> linarith [Real.pi_pos]

/-- Every entry of `optimalIrsPhase` lies in the closed interval `[0, 2π]`. -/
theorem optimalIrsPhase_mem_Icc {N : ℕ} (st sr : Fin N → ℂ) :
    ∀ n : Fin N, optimalIrsPhase st sr n ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := fun n ↦
  let ⟨h0, hlt⟩ := optimalIrsPhase_mem_Ico st sr n
  ⟨h0, hlt.le⟩

/-- The diagonal phase-shift matrix induced by `optimalIrsPhase` is unimodular diagonal. -/
theorem isUnimodularDiag_phaseDiag_optimalIrsPhase {N : ℕ} (st sr : Fin N → ℂ) :
    InformationTheory.IsUnimodularDiag (phaseDiag (optimalIrsPhase st sr)) :=
  isUnimodularDiag_phaseDiag (optimalIrsPhase st sr)

/-- Complex exponential of `I * optimalIrsPhase st sr n` equals
`exp (-I * arg (sr n * star (st n)))`. -/
@[simp]
theorem exp_I_mul_optimalIrsPhase {N : ℕ} (st sr : Fin N → ℂ) (n : Fin N) :
    Complex.exp (Complex.I * optimalIrsPhase st sr n) =
      Complex.exp (-Complex.I * Complex.arg (sr n * star (st n))) := by
  rw [optimalIrsPhase_def]; dsimp only
  split_ifs
  · congr 1; push_cast; ring
  · exact exp_two_pi_mul_I_sub_mul_I _

/-- `optimalIrsPhase` coherently aligns unit-modulus steering vectors to achieve full array gain
`steeringAlignment st sr (phaseDiag (optimalIrsPhase st sr)) = N`. -/
theorem steeringAlignment_optimalIrsPhase {N : ℕ} {st sr : Fin N → ℂ}
    (hst : ∀ n, ‖st n‖ = 1) (hsr : ∀ n, ‖sr n‖ = 1) :
    steeringAlignment st sr (phaseDiag (optimalIrsPhase st sr)) = (N : ℂ) := by
  rw [steeringAlignment_phaseDiag]
  have hterm : ∀ n : Fin N,
      star (st n) * Complex.exp (Complex.I * optimalIrsPhase st sr n) * sr n = 1 := by
    intro n
    let z : ℂ := sr n * star (st n)
    have hz_norm : ‖z‖ = 1 := by
      dsimp only [z]; rw [norm_mul, norm_star, hsr n, hst n, mul_one]
    have hz_polar : Complex.exp (Complex.I * Complex.arg z) = z := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      rw [hz_norm, Complex.ofReal_one, one_mul, mul_comm (Complex.arg z : ℂ) Complex.I] at h
      exact h
    rw [exp_I_mul_optimalIrsPhase]
    calc star (st n) * Complex.exp (-Complex.I * Complex.arg z) * sr n =
          Complex.exp (-Complex.I * Complex.arg z) * z := by dsimp only [z]; ring
      _ = Complex.exp (-Complex.I * Complex.arg z) * Complex.exp (Complex.I * Complex.arg z) := by
        rw [hz_polar]
      _ = 1 := by rw [← Complex.exp_add]; simp
  simp_rw [hterm]; simp

/-- Norm of `steeringAlignment` under `optimalIrsPhase` equals `N`. -/
theorem norm_steeringAlignment_optimalIrsPhase {N : ℕ} {st sr : Fin N → ℂ}
    (hst : ∀ n, ‖st n‖ = 1) (hsr : ∀ n, ‖sr n‖ = 1) :
    ‖steeringAlignment st sr (phaseDiag (optimalIrsPhase st sr))‖ = (N : ℝ) := by
  rw [steeringAlignment_optimalIrsPhase hst hsr, Complex.norm_natCast]

/-- Concrete `N = 2` witness using `ulaSteeringVec` showing that setting
`θ_n = +arg(sr_n * star st_n)` fails to achieve `‖steeringAlignment‖ = 2` (giving `0 < 2`),
whereas `optimalIrsPhase` achieves `2`. -/
theorem irsPhase_paperEq_counterexample :
    ∃ (st sr : Fin 2 → ℂ),
      (∃ ζ : ℝ, st = ulaSteeringVec ζ 2) ∧
      (∃ ζ : ℝ, sr = ulaSteeringVec ζ 2) ∧
      ‖steeringAlignment st sr
        (phaseDiag (fun n ↦ Complex.arg (sr n * star (st n))))‖ = 0 ∧
      ‖steeringAlignment st sr
        (phaseDiag (fun n ↦ Complex.arg (sr n * star (st n))))‖ < (2 : ℝ) ∧
      ‖steeringAlignment st sr (phaseDiag (optimalIrsPhase st sr))‖ = (2 : ℝ) := by
  let st : Fin 2 → ℂ := ulaSteeringVec 0 2
  let sr : Fin 2 → ℂ := ulaSteeringVec (1 / 2) 2
  have hst0 : st 0 = 1 := by simp [st, ulaSteeringVec_apply]
  have hst1 : st 1 = 1 := by simp [st, ulaSteeringVec_apply]
  have hsr0 : sr 0 = 1 := by simp [sr, ulaSteeringVec_apply]
  have hsr1 : sr 1 = -Complex.I := by
    simp only [sr, ulaSteeringVec_apply, Fin.val_one, Nat.cast_one, mul_one]
    have harg : -Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I]; simp
  have hsum : steeringAlignment st sr
      (phaseDiag (fun n ↦ Complex.arg (sr n * star (st n)))) = 0 := by
    rw [steeringAlignment_phaseDiag, Fin.sum_univ_two, hst0, hst1, hsr0, hsr1]
    simp only [star_one, one_mul, mul_one, Complex.arg_one, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, Complex.arg_neg_I]
    have hexp : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
      have harg : Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) =
          ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by ring
      rw [harg, Complex.exp_mul_I]; simp
    rw [hexp]
    calc (1 : ℂ) + -Complex.I * -Complex.I = 1 + Complex.I ^ 2 := by ring
      _ = 0 := by rw [Complex.I_sq]; norm_num
  refine ⟨st, sr, ⟨0, rfl⟩, ⟨1 / 2, rfl⟩, by rw [hsum, norm_zero],
    by rw [hsum, norm_zero]; norm_num, ?_⟩
  exact_mod_cast norm_steeringAlignment_optimalIrsPhase
    (fun n ↦ norm_ulaSteeringVec_apply 0 2 n) (fun n ↦ norm_ulaSteeringVec_apply (1 / 2) 2 n)

/-- Optimal closed-form WIT SNR `γ(l)` for AIRS index `l`. -/
noncomputable def gammaOpt (Ca Ct σSq κI : ℝ) (Na Np J l : ℕ) : ℝ :=
  (Ca * Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - 1))) /
    (σSq * Ca * ((Np : ℝ) * κI) ^ (2 * (J - l)) +
      σSq * (Ct * ((Np : ℝ) * κI) ^ (2 * (l - 1)) + σSq))

/-- Definitional unfolding of `gammaOpt`. -/
theorem gammaOpt_def (Ca Ct σSq κI : ℝ) (Na Np J l : ℕ) :
    gammaOpt Ca Ct σSq κI Na Np J l =
      (Ca * Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - 1))) /
        (σSq * Ca * ((Np : ℝ) * κI) ^ (2 * (J - l)) +
          σSq * (Ct * ((Np : ℝ) * κI) ^ (2 * (l - 1)) + σSq)) := by rfl

/-- `gammaOpt` is nonnegative whenever `Ca ≥ 0`, `Ct ≥ 0`, and `σSq ≥ 0`. -/
theorem gammaOpt_nonneg {Ca Ct σSq κI : ℝ} (hCa : 0 ≤ Ca) (hCt : 0 ≤ Ct) (hσ : 0 ≤ σSq)
    (Na Np J l : ℕ) : 0 ≤ gammaOpt Ca Ct σSq κI Na Np J l := by
  rw [gammaOpt_def]
  have h1 := pow_two_mul_nonneg ((Np : ℝ) * κI) (J - 1)
  have h2 := pow_two_mul_nonneg ((Np : ℝ) * κI) (J - l)
  have h3 := pow_two_mul_nonneg ((Np : ℝ) * κI) (l - 1)
  positivity

/-- Optimal closed-form WPT harvested power `Q(l)` for AIRS index `l`. -/
noncomputable def powerOpt (Ca Ct σSq κI : ℝ) (Na Np J l : ℕ) : ℝ :=
  (Ca * Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - 1)) +
      σSq * Ca * ((Np : ℝ) * κI) ^ (2 * (J - l))) /
    (Ct * ((Np : ℝ) * κI) ^ (2 * (l - 1)) + σSq)

/-- Definitional unfolding of `powerOpt`. -/
theorem powerOpt_def (Ca Ct σSq κI : ℝ) (Na Np J l : ℕ) :
    powerOpt Ca Ct σSq κI Na Np J l =
      (Ca * Ct * (Na : ℝ) * ((Np : ℝ) * κI) ^ (2 * (J - 1)) +
          σSq * Ca * ((Np : ℝ) * κI) ^ (2 * (J - l))) /
        (Ct * ((Np : ℝ) * κI) ^ (2 * (l - 1)) + σSq) := by rfl

/-- `powerOpt` is nonnegative whenever `Ca ≥ 0`, `Ct ≥ 0`, and `σSq ≥ 0`. -/
theorem powerOpt_nonneg {Ca Ct σSq κI : ℝ} (hCa : 0 ≤ Ca) (hCt : 0 ≤ Ct) (hσ : 0 ≤ σSq)
    (Na Np J l : ℕ) : 0 ≤ powerOpt Ca Ct σSq κI Na Np J l := by
  rw [powerOpt_def]
  have h1 := pow_two_mul_nonneg ((Np : ℝ) * κI) (J - 1)
  have h2 := pow_two_mul_nonneg ((Np : ℝ) * κI) (J - l)
  have h3 := pow_two_mul_nonneg ((Np : ℝ) * κI) (l - 1)
  positivity

/-- Exact algebraic reduction of `receivedSnr` into incident signal power, AIRS alignment gain,
and AIRS-to-user gain when `1 ≤ l ≤ J` and `sOut l` has unit-modulus entries. -/
theorem receivedSnr_eq_reduced (κB κI κU dB dI dU lam σSq : ℝ) {J l Na Np M : ℕ}
    (hl : 1 ≤ l) (hlJ : l ≤ J) (h01t : Fin M → ℂ)
    (sIn : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    {sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ} (hsOut : ∀ m, ‖sOut l m‖ = 1)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ) :
    let Sin := κB ^ 2 * κI ^ (2 * (l - 1)) * ‖star h01t ⬝ᵥ w‖ ^ 2 *
      ∏ k ∈ Finset.Icc 1 (l - 1), ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2
    let Al := ‖steeringAlignment (sOut l) (sIn l) (phaseDiag (θ l))‖ ^ 2
    let Gout := κI ^ (2 * (J - l)) * κU ^ 2 *
      ∏ k ∈ Finset.Icc (l + 1) J, ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2
    receivedSnr κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θ w η =
      (η ^ 2 * Sin * Al * Gout) / (η ^ 2 * (Na : ℝ) * Gout * σSq + σSq) := by
  dsimp only
  rw [receivedSnr_def, norm_endToEndScalar_sq _ _ _ _ _ _ _ hl hlJ,
    airsRxRow_mul_phaseDiag_normSq_eq, airsRxRow_normSq_eq _ _ _ _ _ hlJ sIn hsOut θ]
  have hpow : κI ^ (2 * (J - 1)) = κI ^ (2 * (l - 1)) * κI ^ (2 * (J - l)) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, prod_Icc_split_at hl hlJ]
  ring_nf

/-- Exact algebraic reduction of `receivedPowerWpt` into incident signal power, AIRS alignment
gain, and AIRS-to-user gain when `1 ≤ l ≤ J` and `sOut l` has unit-modulus entries. -/
theorem receivedPowerWpt_eq_reduced (κB κI κU dB dI dU lam σSq : ℝ) {J l Na Np M : ℕ}
    (hl : 1 ≤ l) (hlJ : l ≤ J) (h01t : Fin M → ℂ)
    (sIn : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    {sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ} (hsOut : ∀ m, ‖sOut l m‖ = 1)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ) :
    let Sin := κB ^ 2 * κI ^ (2 * (l - 1)) * ‖star h01t ⬝ᵥ w‖ ^ 2 *
      ∏ k ∈ Finset.Icc 1 (l - 1), ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2
    let Al := ‖steeringAlignment (sOut l) (sIn l) (phaseDiag (θ l))‖ ^ 2
    let Gout := κI ^ (2 * (J - l)) * κU ^ 2 *
      ∏ k ∈ Finset.Icc (l + 1) J, ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2
    receivedPowerWpt κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θ w η =
      η ^ 2 * (Sin * Al * Gout + σSq * (Na : ℝ) * Gout) := by
  dsimp only
  rw [receivedPowerWpt_def, norm_endToEndScalar_sq _ _ _ _ _ _ _ hl hlJ,
    airsRxRow_normSq_eq _ _ _ _ _ hlJ sIn hsOut θ]
  have hpow : κI ^ (2 * (J - 1)) = κI ^ (2 * (l - 1)) * κI ^ (2 * (J - l)) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, prod_Icc_split_at hl hlJ]
  ring

private lemma feasible_channel_bounds {κB κI κU Pt : ℝ} {J l Na Np M : ℕ}
    (hl : 1 ≤ l) (hlJ : l ≤ J) {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1)
    {sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ)
    (hw : ∑ m : Fin M, ‖w m‖ ^ 2 ≤ Pt) :
    κB ^ 2 * κI ^ (2 * (l - 1)) * ‖star h01t ⬝ᵥ w‖ ^ 2 *
        (∏ k ∈ Finset.Icc 1 (l - 1),
          ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2) ≤
      channelConstCt Pt M κB * ((Np : ℝ) * κI) ^ (2 * (l - 1)) ∧
    ‖steeringAlignment (sOut l) (sIn l) (phaseDiag (θ l))‖ ^ 2 ≤ (Na : ℝ) ^ 2 ∧
    κI ^ (2 * (J - l)) * κU ^ 2 *
        (∏ k ∈ Finset.Icc (l + 1) J,
          ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2) ≤
      κU ^ 2 * ((Np : ℝ) * κI) ^ (2 * (J - l)) := by
  have hPt : 0 ≤ Pt := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hw
  refine ⟨?_, ?_, ?_⟩
  · have hPpre_bd : ∏ k ∈ Finset.Icc 1 (l - 1),
        ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2 ≤ (Np : ℝ) ^ (2 * (l - 1)) := by
      have h := prod_Icc_norm_steeringAlignment_sq_le hsIn hsOut θ (a := 1) (b := l - 1)
        fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega
      rwa [show l - 1 + 1 - 1 = l - 1 by omega] at h
    have hκI : 0 ≤ κI ^ (2 * (l - 1)) := pow_two_mul_nonneg κI (l - 1)
    have hPpre_nn : 0 ≤ ∏ k ∈ Finset.Icc 1 (l - 1),
        ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2 :=
      Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
    have h1 := mul_le_mul
      (mul_le_mul_of_nonneg_left
        ((norm_dotProduct_sq_le_sum_normSq_mul hh w).trans
          (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg M)))
        (mul_nonneg (sq_nonneg κB) hκI))
      hPpre_bd hPpre_nn (by positivity)
    refine h1.trans_eq ?_
    rw [channelConstCt_def, mul_pow]
    ring
  · have hbd : ‖steeringAlignment (sOut l) (sIn l) (phaseDiag (θ l))‖ ≤ (Na : ℝ) :=
      (norm_steeringAlignment_phaseDiag_le_card (hsOut l) (hsIn l) (θ l)).trans_eq
        (by rw [nodeDim_self])
    exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  · have hPsuf_bd : ∏ k ∈ Finset.Icc (l + 1) J,
        ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2 ≤ (Np : ℝ) ^ (2 * (J - l)) := by
      have h := prod_Icc_norm_steeringAlignment_sq_le hsIn hsOut θ (a := l + 1) (b := J)
        fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega
      rwa [show J + 1 - (l + 1) = J - l by omega] at h
    have hκI : 0 ≤ κI ^ (2 * (J - l)) := pow_two_mul_nonneg κI (J - l)
    have h1 := mul_le_mul_of_nonneg_left hPsuf_bd (mul_nonneg hκI (sq_nonneg κU))
    refine h1.trans_eq ?_
    rw [mul_pow]
    ring

private lemma prod_Icc_optimal_eq {l Na Np : ℕ}
    {sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1) {a b : ℕ}
    (h_ne : ∀ k ∈ Finset.Icc a b, k ≠ l) :
    ∏ k ∈ Finset.Icc a b, ‖steeringAlignment (sOut k) (sIn k)
        (phaseDiag (optimalIrsPhase (sOut k) (sIn k)))‖ ^ 2 =
      (Np : ℝ) ^ (2 * (b + 1 - a)) := by
  have hcongr : ∏ k ∈ Finset.Icc a b, ‖steeringAlignment (sOut k) (sIn k)
        (phaseDiag (optimalIrsPhase (sOut k) (sIn k)))‖ ^ 2 =
      ∏ _k ∈ Finset.Icc a b, (Np : ℝ) ^ 2 := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [norm_steeringAlignment_optimalIrsPhase (hsOut k) (hsIn k), nodeDim_of_ne (h_ne k hk)]
  rw [hcongr, Finset.prod_const, Nat.card_Icc, ← pow_mul, mul_comm]

private lemma optimal_channel_eval {κB κI κU σSq Pa Pt : ℝ} (hPt : 0 ≤ Pt)
    {J l Na Np M : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J) (hM : 1 ≤ M)
    {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1)
    {sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1) :
    let θOpt : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ := fun k ↦ optimalIrsPhase (sOut k) (sIn k)
    let wOpt : Fin M → ℂ := optimalBsBeam Pt h01t
    (κB ^ 2 * κI ^ (2 * (l - 1)) * ‖star h01t ⬝ᵥ wOpt‖ ^ 2 *
        ∏ k ∈ Finset.Icc 1 (l - 1),
          ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θOpt k))‖ ^ 2 =
      channelConstCt Pt M κB * ((Np : ℝ) * κI) ^ (2 * (l - 1))) ∧
    (‖steeringAlignment (sOut l) (sIn l) (phaseDiag (θOpt l))‖ ^ 2 = (Na : ℝ) ^ 2) ∧
    (κI ^ (2 * (J - l)) * κU ^ 2 *
        ∏ k ∈ Finset.Icc (l + 1) J,
          ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θOpt k))‖ ^ 2 =
      κU ^ 2 * ((Np : ℝ) * κI) ^ (2 * (J - l))) ∧
    (optimalAmpSq κB κI σSq Pa l Na Np M h01t sIn sOut θOpt wOpt =
      Pa / (channelConstCt Pt M κB * ((Np : ℝ) * κI) ^ (2 * (l - 1)) + σSq)) := by
  dsimp only
  have hPpre : ∏ k ∈ Finset.Icc 1 (l - 1), ‖steeringAlignment (sOut k) (sIn k)
      (phaseDiag (optimalIrsPhase (sOut k) (sIn k)))‖ ^ 2 = (Np : ℝ) ^ (2 * (l - 1)) := by
    have h := prod_Icc_optimal_eq hsIn hsOut (a := 1) (b := l - 1)
      fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega
    rwa [show l - 1 + 1 - 1 = l - 1 by omega] at h
  have hPsuf : ∏ k ∈ Finset.Icc (l + 1) J, ‖steeringAlignment (sOut k) (sIn k)
      (phaseDiag (optimalIrsPhase (sOut k) (sIn k)))‖ ^ 2 = (Np : ℝ) ^ (2 * (J - l)) := by
    have h := prod_Icc_optimal_eq hsIn hsOut (a := l + 1) (b := J)
      fun k hk ↦ by simp only [Finset.mem_Icc] at hk; omega
    rwa [show J + 1 - (l + 1) = J - l by omega] at h
  have hAl : ‖steeringAlignment (sOut l) (sIn l)
      (phaseDiag (optimalIrsPhase (sOut l) (sIn l)))‖ ^ 2 = (Na : ℝ) ^ 2 := by
    rw [norm_steeringAlignment_optimalIrsPhase (hsOut l) (hsIn l), nodeDim_self]
  have hw : ‖star h01t ⬝ᵥ optimalBsBeam Pt h01t‖ ^ 2 = Pt * M := by
    rw [dotProduct_optimalBsBeam hPt hM hh, Real.sq_sqrt (by positivity)]
  have hSin : κB ^ 2 * κI ^ (2 * (l - 1)) * ‖star h01t ⬝ᵥ optimalBsBeam Pt h01t‖ ^ 2 *
      ∏ k ∈ Finset.Icc 1 (l - 1),
        ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (optimalIrsPhase (sOut k) (sIn k)))‖ ^ 2 =
      channelConstCt Pt M κB * ((Np : ℝ) * κI) ^ (2 * (l - 1)) := by
    rw [hw, hPpre, channelConstCt_def, mul_pow]; ring
  refine ⟨hSin, hAl, ?_, ?_⟩
  · rw [hPsuf, mul_pow]; ring
  · rw [optimalAmpSq_def, hSin]

private lemma snr_frac_le {ηSq Sin Al Gout SinOpt GoutOpt Pa σSq : ℝ} {Na : ℕ}
    (hη_nn : 0 ≤ ηSq) (hSin_nn : 0 ≤ Sin) (hAl_nn : 0 ≤ Al) (hGout_nn : 0 ≤ Gout)
    (hσ : 0 < σSq) (hPa : 0 ≤ Pa) (hη : ηSq ≤ Pa / (Sin + σSq))
    (hSin : Sin ≤ SinOpt) (hAl : Al ≤ (Na : ℝ) ^ 2) (hGout : Gout ≤ GoutOpt) :
    (ηSq * Sin * Al * Gout) / (ηSq * (Na : ℝ) * Gout * σSq + σSq) ≤
      (Pa * SinOpt * (Na : ℝ) ^ 2 * GoutOpt) /
        (σSq * (Pa * (Na : ℝ) * GoutOpt + SinOpt + σSq)) := by
  have hSinOpt_nn : 0 ≤ SinOpt := hSin_nn.trans hSin
  have hden_pos : 0 < Sin + σSq := by positivity
  have hstep1 : (ηSq * Sin * Al * Gout) / (ηSq * (Na : ℝ) * Gout * σSq + σSq) ≤
      (Pa / (Sin + σSq) * (Sin * Al * Gout)) /
        (Pa / (Sin + σSq) * ((Na : ℝ) * Gout * σSq) + σSq) := by
    have hle := div_linear_add_mono hη_nn hη
      (a := Sin * Al * Gout) (b := (Na : ℝ) * Gout * σSq) (c := σSq)
      (by positivity) (by positivity) hσ
    convert hle using 2 <;> ring
  have hstep1_eq : (Pa / (Sin + σSq) * (Sin * Al * Gout)) /
      (Pa / (Sin + σSq) * ((Na : ℝ) * Gout * σSq) + σSq) =
      (Pa * Sin * Al * Gout) / (σSq * (Pa * (Na : ℝ) * Gout + Sin + σSq)) := by
    have hd1 : 0 < Pa / (Sin + σSq) * ((Na : ℝ) * Gout * σSq) + σSq := by positivity
    have hd2 : 0 < σSq * (Pa * (Na : ℝ) * Gout + Sin + σSq) := by positivity
    rw [div_eq_div_iff hd1.ne' hd2.ne']; field_simp [hden_pos.ne']; ring
  have hstep2 : (Pa * Sin * Al * Gout) / (σSq * (Pa * (Na : ℝ) * Gout + Sin + σSq)) ≤
      (Pa * Sin * (Na : ℝ) ^ 2 * Gout) / (σSq * (Pa * (Na : ℝ) * Gout + Sin + σSq)) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc Pa * Sin * Al * Gout = (Pa * Sin * Gout) * Al := by ring
      _ ≤ (Pa * Sin * Gout) * (Na : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hAl (by positivity)
      _ = Pa * Sin * (Na : ℝ) ^ 2 * Gout := by ring
  have hstep3 : (Pa * Sin * (Na : ℝ) ^ 2 * Gout) / (σSq * (Pa * (Na : ℝ) * Gout + Sin + σSq)) ≤
      (Pa * SinOpt * (Na : ℝ) ^ 2 * Gout) / (σSq * (Pa * (Na : ℝ) * Gout + SinOpt + σSq)) := by
    have hd1 : 0 < σSq * (Pa * (Na : ℝ) * Gout + Sin + σSq) := by positivity
    have hd2 : 0 < σSq * (Pa * (Na : ℝ) * Gout + SinOpt + σSq) := by positivity
    rw [div_le_div_iff₀ hd1 hd2]
    have hdiff : (Pa * SinOpt * (Na : ℝ) ^ 2 * Gout) *
          (σSq * (Pa * (Na : ℝ) * Gout + Sin + σSq)) -
        (Pa * Sin * (Na : ℝ) ^ 2 * Gout) *
          (σSq * (Pa * (Na : ℝ) * Gout + SinOpt + σSq)) =
        Pa * (Na : ℝ) ^ 2 * Gout * σSq * (Pa * (Na : ℝ) * Gout + σSq) * (SinOpt - Sin) := by ring
    have h1 : 0 ≤ SinOpt - Sin := sub_nonneg.mpr hSin
    have hnn : 0 ≤ Pa * (Na : ℝ) ^ 2 * Gout * σSq *
        (Pa * (Na : ℝ) * Gout + σSq) * (SinOpt - Sin) := by positivity
    linarith
  have hstep4 : (Pa * SinOpt * (Na : ℝ) ^ 2 * Gout) /
        (σSq * (Pa * (Na : ℝ) * Gout + SinOpt + σSq)) ≤
      (Pa * SinOpt * (Na : ℝ) ^ 2 * GoutOpt) /
        (σSq * (Pa * (Na : ℝ) * GoutOpt + SinOpt + σSq)) := by
    have hle := div_linear_add_mono hGout_nn hGout
      (a := Pa * SinOpt * (Na : ℝ) ^ 2) (b := σSq * Pa * (Na : ℝ)) (c := σSq * (SinOpt + σSq))
      (by positivity) (by positivity) (by positivity)
    convert hle using 2 <;> ring
  exact hstep1.trans (hstep1_eq ▸ hstep2.trans (hstep3.trans hstep4))

private lemma wpt_frac_le {ηSq Sin Al Gout SinOpt GoutOpt Pa σSq : ℝ} {Na : ℕ}
    (hSin_nn : 0 ≤ Sin) (hAl_nn : 0 ≤ Al) (hGout_nn : 0 ≤ Gout) (hσ : 0 < σSq) (hPa : 0 ≤ Pa)
    (hη : ηSq ≤ Pa / (Sin + σSq)) (hSin : Sin ≤ SinOpt) (hAl : Al ≤ (Na : ℝ) ^ 2)
    (hGout : Gout ≤ GoutOpt) :
    ηSq * (Sin * Al * Gout + σSq * (Na : ℝ) * Gout) ≤
      (Pa * GoutOpt) * ((SinOpt * (Na : ℝ) ^ 2 + σSq * (Na : ℝ)) / (SinOpt + σSq)) := by
  have hSinOpt_nn : 0 ≤ SinOpt := hSin_nn.trans hSin
  have hden_pos : 0 < Sin + σSq := by positivity
  have hstep1 : ηSq * (Sin * Al * Gout + σSq * (Na : ℝ) * Gout) ≤
      (Pa * Gout) * ((Sin * Al + σSq * (Na : ℝ)) / (Sin + σSq)) :=
    (mul_le_mul_of_nonneg_right hη (by positivity)).trans_eq (by ring)
  have hstep2 : (Pa * Gout) * ((Sin * Al + σSq * (Na : ℝ)) / (Sin + σSq)) ≤
      (Pa * Gout) * ((Sin * (Na : ℝ) ^ 2 + σSq * (Na : ℝ)) / (Sin + σSq)) := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hden_pos.le) (by positivity)
    gcongr
  have hstep3 : (Pa * Gout) * ((Sin * (Na : ℝ) ^ 2 + σSq * (Na : ℝ)) / (Sin + σSq)) ≤
      (Pa * Gout) * ((SinOpt * (Na : ℝ) ^ 2 + σSq * (Na : ℝ)) / (SinOpt + σSq)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hden2 : 0 < SinOpt + σSq := by positivity
    rw [div_le_div_iff₀ hden_pos hden2]
    have hNa_sq : (Na : ℝ) ≤ (Na : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero Na
    have hdiff : (SinOpt * (Na : ℝ) ^ 2 + σSq * (Na : ℝ)) * (Sin + σSq) -
        (Sin * (Na : ℝ) ^ 2 + σSq * (Na : ℝ)) * (SinOpt + σSq) =
        σSq * (SinOpt - Sin) * ((Na : ℝ) ^ 2 - (Na : ℝ)) := by ring
    have h1 : 0 ≤ SinOpt - Sin := sub_nonneg.mpr hSin
    have h2 : 0 ≤ (Na : ℝ) ^ 2 - (Na : ℝ) := sub_nonneg.mpr hNa_sq
    have hnn : 0 ≤ σSq * (SinOpt - Sin) * ((Na : ℝ) ^ 2 - (Na : ℝ)) := by positivity
    linarith
  have hstep4 : (Pa * Gout) * ((SinOpt * (Na : ℝ) ^ 2 + σSq * (Na : ℝ)) / (SinOpt + σSq)) ≤
      (Pa * GoutOpt) * ((SinOpt * (Na : ℝ) ^ 2 + σSq * (Na : ℝ)) / (SinOpt + σSq)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGout hPa) (by positivity)
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- Global optimality of `(optimalAmpSq, optimalIrsPhase, optimalBsBeam)` for WIT SNR over all
feasible `(η, θ, w)` satisfying the AIRS power constraint and BS power budget. -/
theorem receivedSnr_le_gammaOpt {κB κI κU dB dI dU lam σSq Pa Pt : ℝ}
    (hσ : 0 < σSq) (hPa : 0 ≤ Pa) {J l Na Np M : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J)
    {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1)
    {sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ)
    (hη : airsPowerConstraint κB κI σSq Pa l Na Np M h01t sIn sOut θ w η)
    (hw : ∑ m : Fin M, ‖w m‖ ^ 2 ≤ Pt) :
    receivedSnr κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θ w η ≤
      gammaOpt (channelConstCa Pa Na κU) (channelConstCt Pt M κB) σSq κI Na Np J l := by
  let Sin := κB ^ 2 * κI ^ (2 * (l - 1)) * ‖star h01t ⬝ᵥ w‖ ^ 2 *
    ∏ k ∈ Finset.Icc 1 (l - 1), ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2
  let Gout := κI ^ (2 * (J - l)) * κU ^ 2 *
    ∏ k ∈ Finset.Icc (l + 1) J, ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2
  have ⟨hSin_le, hAl_le, hGout_le⟩ :=
    feasible_channel_bounds (κB := κB) (κI := κI) (κU := κU) hl hlJ hh hsIn hsOut θ w hw
  have hSin_nn : 0 ≤ Sin := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
    (pow_two_mul_nonneg _ _)) (sq_nonneg _)) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have hGout_nn : 0 ≤ Gout := mul_nonneg (mul_nonneg (pow_two_mul_nonneg _ _) (sq_nonneg _))
    (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have hη_le : η ^ 2 ≤ Pa / (Sin + σSq) := by
    rw [airsPowerConstraint_def] at hη; exact (le_div_iff₀ (by positivity)).mpr hη
  have hsnr_eq := receivedSnr_eq_reduced κB κI κU dB dI dU lam σSq hl hlJ h01t sIn (hsOut l) θ w η
  change receivedSnr κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θ w η =
    (η ^ 2 * Sin * ‖steeringAlignment (sOut l) (sIn l) (phaseDiag (θ l))‖ ^ 2 * Gout) /
      (η ^ 2 * (Na : ℝ) * Gout * σSq + σSq) at hsnr_eq
  rw [hsnr_eq]
  refine (snr_frac_le (sq_nonneg η) hSin_nn (sq_nonneg _) hGout_nn hσ hPa hη_le hSin_le hAl_le
    hGout_le).trans_eq ?_
  rw [gammaOpt_def, channelConstCa_def, show 2 * (J - 1) = 2 * (l - 1) + 2 * (J - l) by omega,
    pow_add]
  ring_nf

/-- Achieving `gammaOpt` at `θOpt := fun k ↦ optimalIrsPhase (sOut k) (sIn k)`,
`wOpt := optimalBsBeam Pt h01t`, and any `η` with `η ^ 2 = optimalAmpSq ...`. -/
theorem receivedSnr_at_optimal_of_sq {κB κI κU dB dI dU lam σSq Pa Pt : ℝ}
    (hσ : 0 < σSq) (hPt : 0 ≤ Pt) {J l Na Np M : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J)
    (hM : 1 ≤ M) {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1)
    {sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1)
    {η : ℝ}
    (hη : η ^ 2 = optimalAmpSq κB κI σSq Pa l Na Np M h01t sIn sOut
      (fun k ↦ optimalIrsPhase (sOut k) (sIn k)) (optimalBsBeam Pt h01t)) :
    receivedSnr κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut
        (fun k ↦ optimalIrsPhase (sOut k) (sIn k)) (optimalBsBeam Pt h01t) η =
      gammaOpt (channelConstCa Pa Na κU) (channelConstCt Pt M κB) σSq κI Na Np J l := by
  let θOpt : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ := fun k ↦ optimalIrsPhase (sOut k) (sIn k)
  let wOpt : Fin M → ℂ := optimalBsBeam Pt h01t
  have ⟨hSin, hAl, hGout, hAmp⟩ :=
    optimal_channel_eval (κB := κB) (κI := κI) (κU := κU) (σSq := σSq) (Pa := Pa) hPt hl hlJ hM
      hh hsIn hsOut
  have hsnr_eq := receivedSnr_eq_reduced κB κI κU dB dI dU lam σSq hl hlJ h01t sIn (hsOut l)
    θOpt wOpt η
  change receivedSnr κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θOpt wOpt η = _
    at hsnr_eq
  rw [hsnr_eq]
  change (η ^ 2 * _ * _ * _) / (η ^ 2 * (Na : ℝ) * _ * σSq + σSq) = _
  rw [hSin, hAl, hGout, hη, hAmp, gammaOpt_def, channelConstCa_def]
  have hCt_nn : 0 ≤ channelConstCt Pt M κB := by rw [channelConstCt_def]; positivity
  have hpow_nn := pow_two_mul_nonneg ((Np : ℝ) * κI) (l - 1)
  have hden0 : 0 < channelConstCt Pt M κB * ((Np : ℝ) * κI) ^ (2 * (l - 1)) + σSq := by
    positivity
  rw [show 2 * (J - 1) = 2 * (l - 1) + 2 * (J - l) by omega, pow_add]
  field_simp [hden0.ne']

/-- `receivedSnr` evaluated at `θOpt := fun k ↦ optimalIrsPhase (sOut k) (sIn k)`,
`wOpt := optimalBsBeam Pt h01t`, and `ηOpt := √(optimalAmpSq ...)` equals `gammaOpt`. -/
theorem receivedSnr_at_optimal {κB κI κU dB dI dU lam σSq Pa Pt : ℝ}
    (hσ : 0 < σSq) (hPa : 0 ≤ Pa) (hPt : 0 ≤ Pt) {J l Na Np M : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J)
    (hM : 1 ≤ M) {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1)
    {sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1) :
    let θOpt : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ := fun k ↦ optimalIrsPhase (sOut k) (sIn k)
    let wOpt : Fin M → ℂ := optimalBsBeam Pt h01t
    let ηOpt : ℝ := Real.sqrt (optimalAmpSq κB κI σSq Pa l Na Np M h01t sIn sOut θOpt wOpt)
    receivedSnr κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θOpt wOpt ηOpt =
      gammaOpt (channelConstCa Pa Na κU) (channelConstCt Pt M κB) σSq κI Na Np J l := by
  dsimp only
  exact receivedSnr_at_optimal_of_sq hσ hPt hl hlJ hM hh hsIn hsOut
    (Real.sq_sqrt (optimalAmpSq_nonneg hPa hσ.le l Na Np M h01t sIn sOut _ _))

/-- Global optimality of `(optimalAmpSq, optimalIrsPhase, optimalBsBeam)` for WPT harvested
power `receivedPowerWpt` over all feasible `(η, θ, w)`. -/
theorem receivedPowerWpt_le_powerOpt {κB κI κU dB dI dU lam σSq Pa Pt : ℝ}
    (hσ : 0 < σSq) (hPa : 0 ≤ Pa) {J l Na Np M : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J)
    {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1)
    {sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) (η : ℝ)
    (hη : airsPowerConstraint κB κI σSq Pa l Na Np M h01t sIn sOut θ w η)
    (hw : ∑ m : Fin M, ‖w m‖ ^ 2 ≤ Pt) :
    receivedPowerWpt κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θ w η ≤
      powerOpt (channelConstCa Pa Na κU) (channelConstCt Pt M κB) σSq κI Na Np J l := by
  let Sin := κB ^ 2 * κI ^ (2 * (l - 1)) * ‖star h01t ⬝ᵥ w‖ ^ 2 *
    ∏ k ∈ Finset.Icc 1 (l - 1), ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2
  let Gout := κI ^ (2 * (J - l)) * κU ^ 2 *
    ∏ k ∈ Finset.Icc (l + 1) J, ‖steeringAlignment (sOut k) (sIn k) (phaseDiag (θ k))‖ ^ 2
  have ⟨hSin_le, hAl_le, hGout_le⟩ :=
    feasible_channel_bounds (κB := κB) (κI := κI) (κU := κU) hl hlJ hh hsIn hsOut θ w hw
  have hSin_nn : 0 ≤ Sin := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
    (pow_two_mul_nonneg _ _)) (sq_nonneg _)) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have hGout_nn : 0 ≤ Gout := mul_nonneg (mul_nonneg (pow_two_mul_nonneg _ _) (sq_nonneg _))
    (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have hη_le : η ^ 2 ≤ Pa / (Sin + σSq) := by
    rw [airsPowerConstraint_def] at hη; exact (le_div_iff₀ (by positivity)).mpr hη
  have hpow_eq := receivedPowerWpt_eq_reduced κB κI κU dB dI dU lam σSq hl hlJ h01t sIn
    (hsOut l) θ w η
  change receivedPowerWpt κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θ w η =
    η ^ 2 * (Sin * ‖steeringAlignment (sOut l) (sIn l) (phaseDiag (θ l))‖ ^ 2 * Gout +
      σSq * (Na : ℝ) * Gout) at hpow_eq
  rw [hpow_eq]
  refine (wpt_frac_le hSin_nn (sq_nonneg _) hGout_nn hσ hPa hη_le hSin_le hAl_le
    hGout_le).trans_eq ?_
  rw [powerOpt_def, channelConstCa_def, show 2 * (J - 1) = 2 * (l - 1) + 2 * (J - l) by omega,
    pow_add]
  ring

/-- Achieving `powerOpt` at `θOpt := fun k ↦ optimalIrsPhase (sOut k) (sIn k)`,
`wOpt := optimalBsBeam Pt h01t`, and any `η` with `η ^ 2 = optimalAmpSq ...`. -/
theorem receivedPowerWpt_at_optimal_of_sq {κB κI κU dB dI dU lam σSq Pa Pt : ℝ}
    (hPt : 0 ≤ Pt) {J l Na Np M : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J)
    (hM : 1 ≤ M) {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1)
    {sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1)
    {η : ℝ}
    (hη : η ^ 2 = optimalAmpSq κB κI σSq Pa l Na Np M h01t sIn sOut
      (fun k ↦ optimalIrsPhase (sOut k) (sIn k)) (optimalBsBeam Pt h01t)) :
    receivedPowerWpt κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut
        (fun k ↦ optimalIrsPhase (sOut k) (sIn k)) (optimalBsBeam Pt h01t) η =
      powerOpt (channelConstCa Pa Na κU) (channelConstCt Pt M κB) σSq κI Na Np J l := by
  let θOpt : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ := fun k ↦ optimalIrsPhase (sOut k) (sIn k)
  let wOpt : Fin M → ℂ := optimalBsBeam Pt h01t
  have ⟨hSin, hAl, hGout, hAmp⟩ :=
    optimal_channel_eval (κB := κB) (κI := κI) (κU := κU) (σSq := σSq) (Pa := Pa) hPt hl hlJ hM
      hh hsIn hsOut
  have hpow_eq := receivedPowerWpt_eq_reduced κB κI κU dB dI dU lam σSq hl hlJ h01t sIn
    (hsOut l) θOpt wOpt η
  change receivedPowerWpt κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θOpt wOpt η = _
    at hpow_eq
  rw [hpow_eq]
  change η ^ 2 * (_ * _ * _ + σSq * (Na : ℝ) * _) = _
  rw [hSin, hAl, hGout, hη, hAmp, powerOpt_def, channelConstCa_def]
  have hpowJ : 2 * (J - 1) = 2 * (l - 1) + 2 * (J - l) := by omega
  rw [hpowJ, pow_add]
  ring

/-- `receivedPowerWpt` evaluated at `θOpt := fun k ↦ optimalIrsPhase (sOut k) (sIn k)`,
`wOpt := optimalBsBeam Pt h01t`, and `ηOpt := √(optimalAmpSq ...)` equals `powerOpt`. -/
theorem receivedPowerWpt_at_optimal {κB κI κU dB dI dU lam σSq Pa Pt : ℝ}
    (hσ : 0 ≤ σSq) (hPa : 0 ≤ Pa) (hPt : 0 ≤ Pt) {J l Na Np M : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J)
    (hM : 1 ≤ M) {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1)
    {sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1) :
    let θOpt : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ := fun k ↦ optimalIrsPhase (sOut k) (sIn k)
    let wOpt : Fin M → ℂ := optimalBsBeam Pt h01t
    let ηOpt : ℝ := Real.sqrt (optimalAmpSq κB κI σSq Pa l Na Np M h01t sIn sOut θOpt wOpt)
    receivedPowerWpt κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θOpt wOpt ηOpt =
      powerOpt (channelConstCa Pa Na κU) (channelConstCt Pt M κB) σSq κI Na Np J l := by
  dsimp only
  exact receivedPowerWpt_at_optimal_of_sq hPt hl hlJ hM hh hsIn hsOut
    (Real.sq_sqrt (optimalAmpSq_nonneg hPa hσ l Na Np M h01t sIn sOut _ _))

/-- Monotonicity of `receivedSnr` in `η ^ 2` for `0 < σSq`: increasing `η ^ 2` never decreases
the received WIT SNR. -/
theorem receivedSnr_mono_eta {κB κI κU dB dI dU lam σSq : ℝ} (hσ : 0 < σSq)
    (J l Na Np M : ℕ) (h01t : Fin M → ℂ)
    (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) {η₁ η₂ : ℝ}
    (hη : η₁ ^ 2 ≤ η₂ ^ 2) :
    receivedSnr κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θ w η₁ ≤
      receivedSnr κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θ w η₂ := by
  rw [receivedSnr_def, receivedSnr_def]
  have hle := div_linear_add_mono (sq_nonneg η₁) hη
    (a := ‖(airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
      phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm) *
      txAirsChannel κB κI dB dI lam l Na Np M h01t sIn sOut θ w) 0 0‖ ^ 2)
    (b := (∑ n : Fin Na, ‖(airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ *
      phaseDiag (θ l ∘ Fin.cast (nodeDim_self l Na Np).symm)) 0 n‖ ^ 2) * σSq)
    (c := σSq) (sq_nonneg _)
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hσ.le) hσ
  convert hle using 2 <;> ring

/-- Monotonicity of `receivedPowerWpt` in `η ^ 2` for `0 ≤ σSq`: increasing `η ^ 2` never
decreases the received WPT RF power. -/
theorem receivedPowerWpt_mono_eta {κB κI κU dB dI dU lam σSq : ℝ} (hσ : 0 ≤ σSq)
    (J l Na Np M : ℕ) (h01t : Fin M → ℂ)
    (sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ)
    (θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ) (w : Fin M → ℂ) {η₁ η₂ : ℝ}
    (hη : η₁ ^ 2 ≤ η₂ ^ 2) :
    receivedPowerWpt κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θ w η₁ ≤
      receivedPowerWpt κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θ w η₂ := by
  rw [receivedPowerWpt_def, receivedPowerWpt_def]
  refine mul_le_mul_of_nonneg_right hη ?_
  have hsum : 0 ≤ ∑ n : Fin Na, ‖airsRxRow κI κU dI dU lam J l Na Np sIn sOut θ 0 n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

/-- Matrix-level global optimality for WIT SNR over arbitrary families of unimodular diagonal
reflection matrices `Φ`: every family `Φ` satisfying `InformationTheory.IsUnimodularDiag (Φ k)`
admits a phase realization `θ` with `Φ k = phaseDiag (θ k)` whose received SNR is bounded above
by `gammaOpt` whenever the AIRS and BS power constraints hold. -/
theorem receivedSnr_le_gammaOpt_of_isUnimodularDiag {κB κI κU dB dI dU lam σSq Pa Pt : ℝ}
    (hσ : 0 < σSq) (hPa : 0 ≤ Pa) {J l Na Np M : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J)
    {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1)
    {sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1)
    (Φ : (k : ℕ) → Matrix (Fin (nodeDim l Na Np k)) (Fin (nodeDim l Na Np k)) ℂ)
    (hΦ : ∀ k, InformationTheory.IsUnimodularDiag (Φ k)) (w : Fin M → ℂ) (η : ℝ)
    (hη : ∀ θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ, (∀ k, Φ k = phaseDiag (θ k)) →
      airsPowerConstraint κB κI σSq Pa l Na Np M h01t sIn sOut θ w η)
    (hw : ∑ m : Fin M, ‖w m‖ ^ 2 ≤ Pt) :
    ∃ θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ,
      (∀ k, Φ k = phaseDiag (θ k)) ∧
      receivedSnr κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θ w η ≤
        gammaOpt (channelConstCa Pa Na κU) (channelConstCt Pt M κB) σSq κI Na Np J l := by
  have hex : ∀ k, ∃ θk : Fin (nodeDim l Na Np k) → ℝ, Φ k = phaseDiag θk := fun k ↦
    (InformationTheory.isUnimodularDiag_iff_exists_phaseShiftDiag (Φ k)).mp (hΦ k)
  choose θ hθ using hex
  exact ⟨θ, hθ, receivedSnr_le_gammaOpt hσ hPa hl hlJ hh hsIn hsOut θ w η (hη θ hθ) hw⟩

/-- Matrix-level global optimality for WPT harvested power over arbitrary families of unimodular
diagonal reflection matrices `Φ`: every family `Φ` satisfying
`InformationTheory.IsUnimodularDiag (Φ k)` admits a phase realization `θ` with
`Φ k = phaseDiag (θ k)` whose received WPT power is bounded above by `powerOpt` whenever the
AIRS and BS power constraints hold. -/
theorem receivedPowerWpt_le_powerOpt_of_isUnimodularDiag {κB κI κU dB dI dU lam σSq Pa Pt : ℝ}
    (hσ : 0 < σSq) (hPa : 0 ≤ Pa) {J l Na Np M : ℕ} (hl : 1 ≤ l) (hlJ : l ≤ J)
    {h01t : Fin M → ℂ} (hh : ∀ m, ‖h01t m‖ = 1)
    {sIn sOut : (k : ℕ) → Fin (nodeDim l Na Np k) → ℂ}
    (hsIn : ∀ k m, ‖sIn k m‖ = 1) (hsOut : ∀ k m, ‖sOut k m‖ = 1)
    (Φ : (k : ℕ) → Matrix (Fin (nodeDim l Na Np k)) (Fin (nodeDim l Na Np k)) ℂ)
    (hΦ : ∀ k, InformationTheory.IsUnimodularDiag (Φ k)) (w : Fin M → ℂ) (η : ℝ)
    (hη : ∀ θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ, (∀ k, Φ k = phaseDiag (θ k)) →
      airsPowerConstraint κB κI σSq Pa l Na Np M h01t sIn sOut θ w η)
    (hw : ∑ m : Fin M, ‖w m‖ ^ 2 ≤ Pt) :
    ∃ θ : (k : ℕ) → Fin (nodeDim l Na Np k) → ℝ,
      (∀ k, Φ k = phaseDiag (θ k)) ∧
      receivedPowerWpt κB κI κU dB dI dU lam σSq J l Na Np M h01t sIn sOut θ w η ≤
        powerOpt (channelConstCa Pa Na κU) (channelConstCt Pt M κB) σSq κI Na Np J l := by
  have hex : ∀ k, ∃ θk : Fin (nodeDim l Na Np k) → ℝ, Φ k = phaseDiag θk := fun k ↦
    (InformationTheory.isUnimodularDiag_iff_exists_phaseShiftDiag (Φ k)).mp (hΦ k)
  choose θ hθ using hex
  exact ⟨θ, hθ, receivedPowerWpt_le_powerOpt hσ hPa hl hlJ hh hsIn hsOut θ w η (hη θ hθ) hw⟩

end OptimalBeamforming

end Papers.arxiv_2301_05469
