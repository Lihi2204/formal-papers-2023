module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Humberto C. F. Lemos, Emmanuel Pereira,
   "Heat Current Properties of a Rotor Chain Type Model with Next-Nearest-Neighbor
   Interactions", arXiv:2309.03328 (v1), https://arxiv.org/abs/2309.03328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03328.Model
public import PaperLib.Probability.LinearQuadraticGaussian.Picard
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoMoment
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Linear Ornstein–Uhlenbeck Process, Stability, and Covariance for Rotor Chains

This module develops the uncoupled (`λ = 0`) linear Ornstein–Uhlenbeck dynamics from Section 2
(Eqs. (13)–(20)) of `arXiv:2309.03328v1`:

1. Closed-form `2 × 2` matrix exponentials `exp (-t • siteBlockA m M ζ)` in the overdamped,
   critical, and underdamped regimes (Eq. (18)), sharp entrywise exponential decay,
   unconditional exponential stability of `driftMatrix m M ζ` (cf. Snyders), and an exact
   underdamped amplitude lemma supporting Erratum #2 on Eq. (20) (`eq:Cttlinhaapprox`).
2. Generic Lyapunov matrix integrals `∫ u in 0..t, exp (-u • A₁) X exp (-u • A₂ᵀ)` and
   `t → ∞` limits, specializing to `(siteBlockA m M ζ)⁻¹` and the stationary covariance
   identity Eq. (19) (`eq:C`).
3. The pathwise Duhamel Ornstein–Uhlenbeck process (`ouSitePath`, `ouDuhamelProcess`), its
   Paley–Wiener–Zygmund `wienerIntegralL2` representation, and joint `IsGaussianProcess` law.
   (OU SDE equivalence, exact two-time covariance Eqs. (15)–(17) & (20), and the `N = 2` witness
   live in `Papers/arxiv-2309.03328/OrnsteinUhlenbeckCovariance.lean`.)
-/

namespace Papers.arxiv_2309_03328

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix InnerProductSpace

public section

/-! ### 1. Closed-Form `2 × 2` Matrix Exponential and Stability (Eq. (18)) -/

section MatrixExponentialFinTwo

private lemma hasDerivAt_exp_smul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j)
      ((NormedSpace.exp (t • A) * A) i j) t := by
  have hv := Matrix.hasDerivAt_exp_smul_mulVec_right A (Pi.single j (1 : ℝ)) t
  have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt
    (x := NormedSpace.exp (t • A) *ᵥ Pi.single j (1 : ℝ))
  simpa [Function.comp_def, Matrix.mulVec_single, mul_one] using hp.comp_hasDerivAt t hv

private lemma hasDerivAt_exp_smul_apply_left {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j)
      ((A * NormedSpace.exp (t • A)) i j) t := by
  have hv := Matrix.hasDerivAt_exp_smul_mulVec A (Pi.single j (1 : ℝ)) t
  have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt
    (x := NormedSpace.exp (t • A) *ᵥ Pi.single j (1 : ℝ))
  simpa [Function.comp_def, Matrix.mulVec_single, mul_one] using hp.comp_hasDerivAt t hv

private lemma hasDerivAt_exp_neg_smul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-s • A) i j)
      (-((NormedSpace.exp (-t • A) * A) i j)) t := by
  simpa [Function.comp_def, neg_smul] using
    (hasDerivAt_exp_smul_apply A (-t) i j).comp t (hasDerivAt_id' t).neg

private lemma hasDerivAt_exp_neg_smul_apply_left {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-s • A) i j)
      (-((A * NormedSpace.exp (-t • A)) i j)) t := by
  simpa [Function.comp_def, neg_smul] using
    (hasDerivAt_exp_smul_apply_left A (-t) i j).comp t (hasDerivAt_id' t).neg

private lemma exp_smul_neg_siteBlockA_factor (m M ζ t : ℝ) :
    NormedSpace.exp (-t • siteBlockA m M ζ) =
      Real.exp (-(ζ / 2) * t) • NormedSpace.exp (t • siteBlockB m M ζ) := by
  have hsplit : -t • siteBlockA m M ζ =
      (-(ζ / 2) * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • siteBlockB m M ζ := by
    rw [neg_smul, ← smul_neg, neg_siteBlockA_eq, smul_add, smul_smul, mul_comm t]
  have hcomm : Commute ((-(ζ / 2) * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (t • siteBlockB m M ζ) :=
    ((Commute.one_left (siteBlockB m M ζ)).smul_left _).smul_right _
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_smul_one, Matrix.smul_mul,
    Matrix.one_mul]

private lemma exp_smul_eq_of_sq {B : Matrix (Fin 2) (Fin 2) ℝ} {d : ℝ}
    (hB : B * B = d • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    {c₁ c₂ : ℝ → ℝ} (hc₁0 : c₁ 0 = 1) (hc₂0 : c₂ 0 = 0)
    (hd₁ : ∀ s : ℝ, HasDerivAt c₁ (d * c₂ s) s)
    (hd₂ : ∀ s : ℝ, HasDerivAt c₂ (c₁ s) s) (t : ℝ) :
    NormedSpace.exp (t • B) = c₁ t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + c₂ t • B := by
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s ↦ c₁ s • (1 : Matrix (Fin 2) (Fin 2) ℝ) + c₂ s • B
  ext i j
  let F : ℝ → ℝ := fun s ↦ (NormedSpace.exp ((t - s) • B) * M s) i j
  have hM_deriv (s : ℝ) (k l : Fin 2) :
      HasDerivAt (fun u : ℝ ↦ M u k l) ((B * M s) k l) s := by
    refine (((hd₁ s).mul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) k l)).add
      ((hd₂ s).mul_const (B k l))).congr_deriv ?_
    have hmul : B * M s = (d * c₂ s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + c₁ s • B := by
      simp only [M, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hB, smul_smul,
        mul_comm (c₂ s) d, add_comm]
    simp only [hmul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hE_deriv (s : ℝ) (k : Fin 2) :
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • B) i k)
        (-((NormedSpace.exp ((t - s) • B) * B) i k)) s := by
    simpa [Function.comp_def] using
      (hasDerivAt_exp_smul_apply B (t - s) i k).comp s ((hasDerivAt_id' s).const_sub t)
  have hF_deriv (s : ℝ) : HasDerivAt F 0 s := by
    have hsum : HasDerivAt F (∑ k : Fin 2, (-((NormedSpace.exp ((t - s) • B) * B) i k) * M s k j +
        NormedSpace.exp ((t - s) • B) i k * (B * M s) k j)) s :=
      (HasDerivAt.sum fun k _ ↦ (hE_deriv s k).mul (hM_deriv s k j)).congr_of_eventuallyEq
        (.of_forall fun u ↦ by simp [F, Matrix.mul_apply])
    refine hsum.congr_deriv ?_
    simp only [Finset.sum_add_distrib, ← Matrix.mul_apply, neg_mul, Finset.sum_neg_distrib,
      Matrix.mul_assoc, neg_add_cancel]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hF_deriv s) (continuous_const.intervalIntegrable 0 t)
  simp only [intervalIntegral.integral_zero] at hftc
  have hft0 : F t = F 0 := sub_eq_zero.mp hftc.symm
  have hFt : F t = M t i j := by simp [F]
  have hF0 : F 0 = NormedSpace.exp (t • B) i j := by simp [F, M, hc₁0, hc₂0]
  exact hF0.symm.trans (hft0.symm.trans hFt)

/-- Overdamped closed-form exponential `exp (-t A_{(j)})` (`(ζ / 2)^2 > M / m`). -/
theorem exp_neg_siteBlockA_overdamped {m M ζ : ℝ} (hdisc : 0 < siteDampingDisc m M ζ) (t : ℝ) :
    let ρ := Real.sqrt (siteDampingDisc m M ζ)
    NormedSpace.exp (-t • siteBlockA m M ζ) =
      Real.exp (-(ζ / 2) * t) •
        (Real.cosh (ρ * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (Real.sinh (ρ * t) / ρ) • siteBlockB m M ζ) := by
  intro ρ
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hdisc
  have hρ_sq : ρ ^ 2 = siteDampingDisc m M ζ := Real.sq_sqrt hdisc.le
  rw [exp_smul_neg_siteBlockA_factor]; congr 1
  refine exp_smul_eq_of_sq (siteBlockB_sq m M ζ)
    (c₁ := fun s ↦ Real.cosh (ρ * s)) (c₂ := fun s ↦ Real.sinh (ρ * s) / ρ)
    (by rw [mul_zero, Real.cosh_zero]) (by rw [mul_zero, Real.sinh_zero, zero_div])
    (fun s ↦ ?_) (fun s ↦ ?_) t
  · refine ((Real.hasDerivAt_cosh (ρ * s)).comp s
      (by simpa using (hasDerivAt_id' s).const_mul ρ)).congr_deriv ?_
    have hρ2 : ρ * ρ = siteDampingDisc m M ζ := by simpa [sq] using hρ_sq
    rw [← hρ2]; field_simp [hρ_pos.ne']
  · refine (((Real.hasDerivAt_sinh (ρ * s)).comp s
      (by simpa using (hasDerivAt_id' s).const_mul ρ)).div_const ρ).congr_deriv ?_
    field_simp [hρ_pos.ne']

/-- Critically damped closed-form exponential `exp (-t A_{(j)})` (`(ζ / 2)^2 = M / m`). -/
theorem exp_neg_siteBlockA_critical {m M ζ : ℝ} (hdisc : siteDampingDisc m M ζ = 0) (t : ℝ) :
    NormedSpace.exp (-t • siteBlockA m M ζ) =
      Real.exp (-(ζ / 2) * t) •
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) + t • siteBlockB m M ζ) := by
  rw [exp_smul_neg_siteBlockA_factor]; congr 1
  have hsq : siteBlockB m M ζ * siteBlockB m M ζ = (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [siteBlockB_sq, hdisc]
  simpa using exp_smul_eq_of_sq hsq rfl rfl
    (fun s ↦ by simpa using hasDerivAt_const s (1 : ℝ)) (fun s ↦ hasDerivAt_id' s) t

/-- Underdamped closed-form exponential `exp (-t A_{(j)})` (`(ζ / 2)^2 < M / m`). -/
theorem exp_neg_siteBlockA_underdamped {m M ζ : ℝ}
    (hdisc : siteDampingDisc m M ζ < 0) (t : ℝ) :
    let ω := Real.sqrt (-siteDampingDisc m M ζ)
    NormedSpace.exp (-t • siteBlockA m M ζ) =
      Real.exp (-(ζ / 2) * t) •
        (Real.cos (ω * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (Real.sin (ω * t) / ω) • siteBlockB m M ζ) := by
  intro ω
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (neg_pos.mpr hdisc)
  have hω_sq : ω ^ 2 = -siteDampingDisc m M ζ := Real.sq_sqrt (neg_pos.mpr hdisc).le
  rw [exp_smul_neg_siteBlockA_factor]; congr 1
  refine exp_smul_eq_of_sq (siteBlockB_sq m M ζ)
    (c₁ := fun s ↦ Real.cos (ω * s)) (c₂ := fun s ↦ Real.sin (ω * s) / ω)
    (by rw [mul_zero, Real.cos_zero]) (by rw [mul_zero, Real.sin_zero, zero_div])
    (fun s ↦ ?_) (fun s ↦ ?_) t
  · refine ((Real.hasDerivAt_cos (ω * s)).comp s
      (by simpa using (hasDerivAt_id' s).const_mul ω)).congr_deriv ?_
    have hω2 : -(ω * ω) = siteDampingDisc m M ζ := by linarith [show ω * ω = ω ^ 2 by ring]
    rw [← hω2]; field_simp [hω_pos.ne']
  · refine (((Real.hasDerivAt_sin (ω * s)).comp s
      (by simpa using (hasDerivAt_id' s).const_mul ω)).div_const ω).congr_deriv ?_
    field_simp [hω_pos.ne']

/-- Sharp entrywise exponential decay of `exp (-t A_{(j)})` whenever `m, M, ζ > 0`. -/
theorem exists_exp_neg_siteBlockA_decay {m M ζ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hζ : 0 < ζ) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → ∀ a b : Fin 2,
        |NormedSpace.exp (-t • siteBlockA m M ζ) a b| ≤ K * Real.exp (-δ * t) := by
  let B := siteBlockB m M ζ
  let M_B : ℝ := 1 + |B 0 0| + |B 0 1| + |B 1 0| + |B 1 1|
  have hMB_pos : 0 < M_B := by positivity
  have hB_le (a b : Fin 2) : |B a b| ≤ M_B := by
    fin_cases a <;> fin_cases b <;> dsimp only [M_B] <;>
      simp only [Fin.zero_eta, Fin.mk_one] <;>
      linarith [abs_nonneg (B 0 0), abs_nonneg (B 0 1), abs_nonneg (B 1 0), abs_nonneg (B 1 1)]
  have hId (a b : Fin 2) : |(1 : Matrix (Fin 2) (Fin 2) ℝ) a b| ≤ 1 := by
    fin_cases a <;> fin_cases b <;> simp
  rcases lt_trichotomy (siteDampingDisc m M ζ) 0 with hdisc | hdisc | hdisc
  · let ω := Real.sqrt (-siteDampingDisc m M ζ)
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr (neg_pos.mpr hdisc)
    refine ⟨1 + M_B / ω, ζ / 2, by positivity, by positivity, fun t _ a b ↦ ?_⟩
    rw [exp_neg_siteBlockA_underdamped hdisc t]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have h1 : |Real.cos (ω * t) * (1 : Matrix (Fin 2) (Fin 2) ℝ) a b +
        Real.sin (ω * t) / ω * B a b| ≤ 1 + M_B / ω :=
      (abs_add_le _ _).trans <| by
        rw [abs_mul, abs_mul, abs_div, abs_of_pos hω_pos]
        have hcos := mul_le_mul (Real.abs_cos_le_one (ω * t)) (hId a b) (abs_nonneg _) zero_le_one
        have hsin := mul_le_mul (div_le_div_of_nonneg_right (Real.abs_sin_le_one (ω * t))
          hω_pos.le) (hB_le a b) (abs_nonneg _) (by positivity)
        linarith [hcos, hsin, show 1 / ω * M_B = M_B / ω by ring]
    rw [mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  · refine ⟨1 + (4 / ζ) * M_B, ζ / 4, by positivity, by positivity, fun t ht a b ↦ ?_⟩
    rw [exp_neg_siteBlockA_critical hdisc t]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hexp_le : 1 ≤ Real.exp ((ζ / 4) * t) := Real.one_le_exp (by positivity)
    have ht_le : t ≤ (4 / ζ) * Real.exp ((ζ / 4) * t) := by
      have h4 : (ζ / 4) * t ≤ Real.exp ((ζ / 4) * t) := by
        linarith [Real.add_one_le_exp ((ζ / 4) * t)]
      calc t = (4 / ζ) * ((ζ / 4) * t) := by field_simp [hζ.ne']
        _ ≤ (4 / ζ) * Real.exp ((ζ / 4) * t) := mul_le_mul_of_nonneg_left h4 (by positivity)
    have h1 : |(1 : Matrix (Fin 2) (Fin 2) ℝ) a b + t * B a b| ≤
        (1 + (4 / ζ) * M_B) * Real.exp ((ζ / 4) * t) := by
      have h2 : |(1 : Matrix (Fin 2) (Fin 2) ℝ) a b + t * B a b| ≤ 1 + t * M_B := by
        refine (abs_add_le _ _).trans (add_le_add (hId a b) ?_)
        rw [abs_mul, abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left (hB_le a b) ht
      nlinarith [mul_le_mul_of_nonneg_right ht_le hMB_pos.le]
    have hexp_eq : Real.exp (-(ζ / 2) * t) * Real.exp ((ζ / 4) * t) =
        Real.exp (-(ζ / 4) * t) := by rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(ζ / 2) * t) * |(1 : Matrix (Fin 2) (Fin 2) ℝ) a b + t * B a b|
        ≤ Real.exp (-(ζ / 2) * t) * ((1 + (4 / ζ) * M_B) * Real.exp ((ζ / 4) * t)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (1 + (4 / ζ) * M_B) * Real.exp (-(ζ / 4) * t) := by rw [← hexp_eq]; ring
  · let ρ := Real.sqrt (siteDampingDisc m M ζ)
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hdisc
    have hρ_sq : ρ ^ 2 = (ζ / 2) ^ 2 - M / m := by
      rw [Real.sq_sqrt hdisc.le, siteDampingDisc_apply]
    have hρ_lt : ρ < ζ / 2 := by
      have hsq_lt : ρ ^ 2 < (ζ / 2) ^ 2 := by linarith [div_pos hM hm]
      nlinarith [hρ_pos, hζ]
    refine ⟨1 + M_B / ρ, ζ / 2 - ρ, by positivity, sub_pos.mpr hρ_lt, fun t ht a b ↦ ?_⟩
    rw [exp_neg_siteBlockA_overdamped hdisc t]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hcosh : |Real.cosh (ρ * t)| ≤ Real.exp (ρ * t) := by
      rw [abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (by linarith [mul_nonneg hρ_pos.le ht] : -(ρ * t) ≤ ρ * t)]
    have hsinh : |Real.sinh (ρ * t)| ≤ Real.exp (ρ * t) := by
      rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hρ_pos.le ht)), Real.sinh_eq]
      linarith [Real.exp_pos (-(ρ * t)), Real.exp_pos (ρ * t)]
    have h1 : |Real.cosh (ρ * t) * (1 : Matrix (Fin 2) (Fin 2) ℝ) a b +
        Real.sinh (ρ * t) / ρ * B a b| ≤ (1 + M_B / ρ) * Real.exp (ρ * t) := by
      have h2 : |Real.cosh (ρ * t) * (1 : Matrix (Fin 2) (Fin 2) ℝ) a b +
          Real.sinh (ρ * t) / ρ * B a b| ≤
          Real.exp (ρ * t) * 1 + (Real.exp (ρ * t) / ρ) * M_B := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_div, abs_of_pos hρ_pos]
        exact add_le_add (mul_le_mul hcosh (hId a b) (abs_nonneg _) (Real.exp_pos _).le)
          (mul_le_mul (div_le_div_of_nonneg_right hsinh hρ_pos.le) (hB_le a b) (abs_nonneg _)
            (by positivity))
      linarith [show Real.exp (ρ * t) * 1 + Real.exp (ρ * t) / ρ * M_B =
        (1 + M_B / ρ) * Real.exp (ρ * t) by ring]
    have hexp_eq : Real.exp (-(ζ / 2) * t) * Real.exp (ρ * t) =
        Real.exp (-(ζ / 2 - ρ) * t) := by rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(ζ / 2) * t) * |Real.cosh (ρ * t) * (1 : Matrix (Fin 2) (Fin 2) ℝ) a b +
            Real.sinh (ρ * t) / ρ * B a b|
        ≤ Real.exp (-(ζ / 2) * t) * ((1 + M_B / ρ) * Real.exp (ρ * t)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (1 + M_B / ρ) * Real.exp (-(ζ / 2 - ρ) * t) := by rw [← hexp_eq]; ring

private lemma tendsto_matrix_atTop_of_abs_le_exp {m n : Type*} (f : ℝ → Matrix m n ℝ)
    {K δ : ℝ} (hδ : 0 < δ) (hbd : ∀ t : ℝ, 0 ≤ t → ∀ i j, |f t i j| ≤ K * Real.exp (-δ * t)) :
    Tendsto f atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ K * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hδ) tendsto_id)).const_mul K
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlim (.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [Real.norm_eq_abs] using hbd t ht i j

/-- Exponential stability of `siteBlockA m M ζ`: `exp (-t A_{(j)}) → 0` as `t → ∞`. -/
theorem tendsto_exp_neg_siteBlockA_atTop {m M ζ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hζ : 0 < ζ) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (-t • siteBlockA m M ζ)) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hδ, hbd⟩ := exists_exp_neg_siteBlockA_decay hm hM hζ
  exact tendsto_matrix_atTop_of_abs_le_exp _ hδ hbd

-- Supports Erratum #2 on Eq. (20) (\label{eq:Cttlinhaapprox}) of arXiv:2309.03328v1.
/-- Exact underdamped amplitude at `t = 2 π k / ω` and failure of `e^{-ζ t}` decay. -/
theorem exp_neg_siteBlockA_underdamped_decay_exact {m M ζ : ℝ}
    (_hm : 0 < m) (_hM : 0 < M) (hζ : 0 < ζ) (hdisc : siteDampingDisc m M ζ < 0) :
    (∀ k : ℕ,
      let ω := Real.sqrt (-siteDampingDisc m M ζ)
      let t := 2 * Real.pi * (k : ℝ) / ω
      NormedSpace.exp (-t • siteBlockA m M ζ) =
        Real.exp (-(ζ / 2) * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    ¬ ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t →
      |NormedSpace.exp (-t • siteBlockA m M ζ) 0 0| ≤ K * Real.exp (-ζ * t) := by
  let ω := Real.sqrt (-siteDampingDisc m M ζ)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (neg_pos.mpr hdisc)
  have heval (k : ℕ) :
      let t := 2 * Real.pi * (k : ℝ) / ω
      NormedSpace.exp (-t • siteBlockA m M ζ) =
        Real.exp (-(ζ / 2) * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro t
    have harg : Real.sqrt (-siteDampingDisc m M ζ) * t = (k : ℝ) * (2 * Real.pi) := by
      change ω * t = (k : ℝ) * (2 * Real.pi); dsimp only [t]; field_simp [hω_pos.ne']
    have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      simpa [Nat.cast_mul, mul_left_comm, mul_comm] using Real.sin_nat_mul_pi (2 * k)
    rw [exp_neg_siteBlockA_underdamped hdisc t, harg, Real.cos_nat_mul_two_pi, hsin]
    simp
  refine ⟨heval, fun ⟨K, hK⟩ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (K * ω / (Real.pi * ζ))
  let k : ℕ := N + 1
  let t : ℝ := 2 * Real.pi * (k : ℝ) / ω
  have hk_bound := hK t (by positivity)
  have h00 : |NormedSpace.exp (-t • siteBlockA m M ζ) 0 0| = Real.exp (-(ζ / 2) * t) := by
    have hev := heval k; dsimp only at hev
    rw [show t = 2 * Real.pi * (k : ℝ) / ω from rfl, hev]
    simp [abs_of_pos (Real.exp_pos _)]
  rw [h00] at hk_bound
  have h1 : Real.exp ((ζ / 2) * t) ≤ K := by
    have hmul := mul_le_mul_of_nonneg_right hk_bound (Real.exp_pos (ζ * t)).le
    have hl : Real.exp (-(ζ / 2) * t) * Real.exp (ζ * t) = Real.exp ((ζ / 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hr : K * Real.exp (-ζ * t) * Real.exp (ζ * t) = K := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  have h2 : K < (ζ / 2) * t := by
    have hN' : K * ω / (Real.pi * ζ) < (k : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ N)
    have h4 : K < (k : ℝ) * (Real.pi * ζ) / ω :=
      (lt_div_iff₀ hω_pos).mpr ((div_lt_iff₀ (mul_pos Real.pi_pos hζ)).mp hN')
    refine h4.trans_eq ?_; dsimp only [t]; field_simp [hω_pos.ne']
  linarith [Real.add_one_le_exp ((ζ / 2) * t)]

private def siteBlockEquiv (N : ℕ) : (Fin N ⊕ Fin N) ≃ (Fin 2 × Fin N) where
  toFun
    | Sum.inl j => (0, j)
    | Sum.inr j => (1, j)
  invFun
    | (0, j) => Sum.inl j
    | (1, j) => Sum.inr j
  left_inv x := by cases x <;> rfl
  right_inv p := by rcases p with ⟨a, j⟩; fin_cases a <;> rfl

private lemma reindex_driftMatrix_eq_blockDiagonal {N : ℕ} (m M ζ : Fin N → ℝ) :
    Matrix.reindex (siteBlockEquiv N) (siteBlockEquiv N) (driftMatrix m M ζ) =
      Matrix.blockDiagonal fun j : Fin N ↦ siteBlockA (m j) (M j) (ζ j) := by
  ext ⟨a, j⟩ ⟨b, l⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
  fin_cases a <;> fin_cases b <;> by_cases hjl : j = l <;>
    simp [siteBlockEquiv, driftMatrix_apply, siteBlockA_apply, hjl]

private lemma exp_neg_driftMatrix_eq_reindex {N : ℕ} (m M ζ : Fin N → ℝ) (t : ℝ) :
    NormedSpace.exp (-t • driftMatrix m M ζ) =
      Matrix.reindex (siteBlockEquiv N).symm (siteBlockEquiv N).symm
        (Matrix.blockDiagonal
          fun j : Fin N ↦ NormedSpace.exp (-t • siteBlockA (m j) (M j) (ζ j))) := by
  let e := siteBlockEquiv N
  let B := Matrix.blockDiagonal fun j : Fin N ↦ siteBlockA (m j) (M j) (ζ j)
  have hre : Matrix.reindex e.symm e.symm B = driftMatrix m M ζ := by
    dsimp only [B, e]; rw [← reindex_driftMatrix_eq_blockDiagonal m M ζ]
    ext x y; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hmap : NormedSpace.exp (-t • driftMatrix m M ζ) =
      Matrix.reindex e.symm e.symm (NormedSpace.exp (-t • B)) := by
    open scoped Matrix.Norms.Operator in
    have hre' : (Matrix.reindexAlgEquiv ℝ ℝ e.symm) B = driftMatrix m M ζ := hre
    rw [← hre', ← map_smul (Matrix.reindexAlgEquiv ℝ ℝ e.symm) (-t) B]
    exact (NormedSpace.map_exp (Matrix.reindexAlgEquiv ℝ ℝ e.symm).toRingHom
      (Matrix.reindexAlgEquiv ℝ ℝ e.symm).toLinearMap.continuous_of_finiteDimensional
      (-t • B)).symm
  have hB_exp : NormedSpace.exp (-t • B) = Matrix.blockDiagonal
      fun j : Fin N ↦ NormedSpace.exp (-t • siteBlockA (m j) (M j) (ζ j)) := by
    have hB_smul : -t • B =
        Matrix.blockDiagonal fun j : Fin N ↦ -t • siteBlockA (m j) (M j) (ζ j) := by
      ext ⟨a, j⟩ ⟨b, l⟩
      by_cases hjl : j = l
      · subst hjl; fin_cases a <;> fin_cases b <;>
          simp [B, Matrix.blockDiagonal_apply, siteBlockA_apply]
      · simp [B, Matrix.blockDiagonal_apply, hjl]
    rw [hB_smul, Matrix.exp_blockDiagonal]
    have hexp_pi (v : Fin N → Matrix (Fin 2) (Fin 2) ℝ) (l : Fin N) :
        NormedSpace.exp v l = NormedSpace.exp (v l) := by
      open scoped Matrix.Norms.Operator in
      exact NormedSpace.map_exp
        (Pi.evalRingHom (fun _ : Fin N ↦ Matrix (Fin 2) (Fin 2) ℝ) l) (continuous_apply l) v
    ext ⟨a, j⟩ ⟨b, l⟩
    by_cases hjl : j = l
    · subst hjl; simp [Matrix.blockDiagonal_apply, hexp_pi]
    · simp [Matrix.blockDiagonal_apply, hjl]
  rw [hmap, hB_exp]

/-- Diagonal block entry of `exp (-t A)` at site `j` coincides with `exp (-t A_{(j)})`. -/
theorem exp_neg_driftMatrix_eq_siteBlockA {N : ℕ} (m M ζ : Fin N → ℝ) (t : ℝ)
    (j : Fin N) (a b : Fin 2) :
    NormedSpace.exp (-t • driftMatrix m M ζ)
        (if a = 0 then Sum.inl j else Sum.inr j)
        (if b = 0 then Sum.inl j else Sum.inr j) =
      NormedSpace.exp (-t • siteBlockA (m j) (M j) (ζ j)) a b := by
  rw [exp_neg_driftMatrix_eq_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.blockDiagonal_apply]
  fin_cases a <;> fin_cases b <;> simp [siteBlockEquiv]

/-- Off-diagonal block entries of `exp (-t A)` between distinct sites `j ≠ l` vanish. -/
theorem exp_neg_driftMatrix_diff_site_eq_zero {N : ℕ} (m M ζ : Fin N → ℝ) (t : ℝ)
    {x y : Fin N ⊕ Fin N} (hxy : Sum.elim id id x ≠ Sum.elim id id y) :
    NormedSpace.exp (-t • driftMatrix m M ζ) x y = 0 := by
  rw [exp_neg_driftMatrix_eq_reindex, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.blockDiagonal_apply]
  cases x <;> cases y <;> simp_all [siteBlockEquiv]

-- Cf. Snyders stability criterion.
/-- Unconditional entrywise exponential stability of `driftMatrix m M ζ`. -/
theorem exists_exp_neg_driftMatrix_decay {N : ℕ} {m M ζ : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x y : Fin N ⊕ Fin N,
        |NormedSpace.exp (-t • driftMatrix m M ζ) x y| ≤ K * Real.exp (-δ * t) := by
  rcases isEmpty_or_nonempty (Fin N) with hN | ⟨⟨j₀⟩⟩
  · refine ⟨1, 1, one_pos, one_pos, fun t _ x ↦ ?_⟩; rcases x with j | j <;> exact hN.elim j
  have : Nonempty (Fin N) := ⟨j₀⟩
  choose Kj δj hKj_pos hδj_pos hbdj using fun j : Fin N ↦
    exists_exp_neg_siteBlockA_decay (hm j) (hM j) (hζ j)
  let K : ℝ := Finset.univ.sup' Finset.univ_nonempty Kj
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δj
  have hK_pos : 0 < K := (hKj_pos j₀).trans_le (Finset.le_sup' Kj (Finset.mem_univ j₀))
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hδj_pos j
  refine ⟨K, δ, hK_pos, hδ_pos, fun t ht x y ↦ ?_⟩
  by_cases hxy : Sum.elim id id x = Sum.elim id id y
  · have h_site (z : Fin N ⊕ Fin N) : z = (if Sum.elim (fun _ : Fin N ↦ (0 : Fin 2))
        (fun _ ↦ 1) z = 0 then Sum.inl (Sum.elim id id z) else Sum.inr (Sum.elim id id z)) := by
      cases z <;> simp
    let j := Sum.elim id id x
    have heq : NormedSpace.exp (-t • driftMatrix m M ζ) x y =
        NormedSpace.exp (-t • siteBlockA (m j) (M j) (ζ j))
          (Sum.elim (fun _ : Fin N ↦ (0 : Fin 2)) (fun _ ↦ 1) x)
          (Sum.elim (fun _ : Fin N ↦ (0 : Fin 2)) (fun _ ↦ 1) y) := by
      conv_lhs => rw [h_site x, h_site y, ← hxy]
      exact exp_neg_driftMatrix_eq_siteBlockA m M ζ t j _ _
    rw [heq]
    exact (hbdj j t ht _ _).trans (mul_le_mul (Finset.le_sup' Kj (Finset.mem_univ j))
      (Real.exp_le_exp.mpr (by nlinarith [Finset.inf'_le δj (Finset.mem_univ j)]))
      (Real.exp_pos _).le hK_pos.le)
  · rw [exp_neg_driftMatrix_diff_site_eq_zero m M ζ t hxy, abs_zero]; positivity

/-- Unconditional exponential stability: `exp (-t • driftMatrix m M ζ) → 0`
as `t → ∞` whenever `m, M, ζ > 0`. -/
theorem tendsto_exp_neg_driftMatrix_atTop {N : ℕ} {m M ζ : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (-t • driftMatrix m M ζ)) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hδ, hbd⟩ := exists_exp_neg_driftMatrix_decay hm hM hζ
  exact tendsto_matrix_atTop_of_abs_le_exp _ hδ hbd

end MatrixExponentialFinTwo

/-! ### 2. Lyapunov Matrix Integrals and Stationary Covariance (Eq. (19)) -/

section LyapunovIntegrals

/-- General continuous Lyapunov matrix integral identity: if `A₁ * Y + Y * A₂ᵀ = X`, then
`∫ u in 0..t, exp (-u A₁) X exp (-u A₂ᵀ) = Y - exp (-t A₁) Y exp (-t A₂ᵀ)`. -/
theorem integral_exp_neg_mul_exp_neg_transpose_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A₁ A₂ X Y : Matrix n n ℝ} (hlyap : A₁ * Y + Y * A₂ᵀ = X) (t : ℝ) :
    Matrix.matrixIntervalIntegral
        (fun u : ℝ ↦ NormedSpace.exp (-u • A₁) * X * NormedSpace.exp (-u • A₂ᵀ)) 0 t =
      Y - NormedSpace.exp (-t • A₁) * Y * NormedSpace.exp (-t • A₂ᵀ) := by
  ext i j
  rw [Matrix.matrixIntervalIntegral_apply]
  let F : ℝ → ℝ := fun u ↦ -(NormedSpace.exp (-u • A₁) * Y * NormedSpace.exp (-u • A₂ᵀ)) i j
  have hderiv (u : ℝ) :
      HasDerivAt F ((NormedSpace.exp (-u • A₁) * X * NormedSpace.exp (-u • A₂ᵀ)) i j) u := by
    have hsum : HasDerivAt F (-∑ b : n, ∑ a : n,
        ((-((NormedSpace.exp (-u • A₁) * A₁) i a) * Y a b) * NormedSpace.exp (-u • A₂ᵀ) b j +
          (NormedSpace.exp (-u • A₁) i a * Y a b) *
            (-((A₂ᵀ * NormedSpace.exp (-u • A₂ᵀ)) b j)))) u := by
      refine (HasDerivAt.sum fun b _ ↦ HasDerivAt.sum fun a _ ↦
        ((hasDerivAt_exp_neg_smul_apply A₁ u i a).mul_const (Y a b)).mul
          (hasDerivAt_exp_neg_smul_apply_left A₂ᵀ u b j)).neg.congr_of_eventuallyEq
        (.of_forall fun s ↦ by simp only [F, Matrix.mul_apply, Finset.sum_mul, Pi.neg_apply,
          Finset.sum_apply, Pi.mul_apply])
    refine hsum.congr_deriv ?_
    have hsplit : (NormedSpace.exp (-u • A₁) * X * NormedSpace.exp (-u • A₂ᵀ)) i j =
        ((NormedSpace.exp (-u • A₁) * A₁) * Y * NormedSpace.exp (-u • A₂ᵀ)) i j +
        (NormedSpace.exp (-u • A₁) * Y * (A₂ᵀ * NormedSpace.exp (-u • A₂ᵀ))) i j := by
      rw [← hlyap, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]; simp only [Matrix.mul_assoc]
    rw [hsplit]
    simp only [Matrix.mul_apply, Finset.sum_mul, neg_mul, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    ring
  have hcont : Continuous fun u : ℝ ↦
      (NormedSpace.exp (-u • A₁) * X * NormedSpace.exp (-u • A₂ᵀ)) i j :=
    (continuous_apply j).comp ((continuous_apply i).comp
      (((Matrix.continuous_exp_smul A₁).comp continuous_neg |>.matrix_mul continuous_const)
        |>.matrix_mul ((Matrix.continuous_exp_smul A₂ᵀ).comp continuous_neg)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
    (hcont.intervalIntegrable 0 t)]
  simp [F, sub_eq_add_neg, add_comm]

/-- Asymptotic `t → ∞` limit of the continuous Lyapunov matrix integral. -/
theorem tendsto_integral_exp_neg_mul_exp_neg_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A₁ A₂ X Y : Matrix n n ℝ} (hlyap : A₁ * Y + Y * A₂ᵀ = X)
    (h₁ : Tendsto (fun t : ℝ ↦ NormedSpace.exp (-t • A₁)) atTop (𝓝 0))
    (h₂ : Tendsto (fun t : ℝ ↦ NormedSpace.exp (-t • A₂)) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ Matrix.matrixIntervalIntegral
      (fun u : ℝ ↦ NormedSpace.exp (-u • A₁) * X * NormedSpace.exp (-u • A₂ᵀ)) 0 t)
      atTop (𝓝 Y) := by
  simp_rw [integral_exp_neg_mul_exp_neg_transpose_eq hlyap]
  have h₂T : Tendsto (fun t : ℝ ↦ NormedSpace.exp (-t • A₂ᵀ)) atTop (𝓝 0) := by
    have htr : (fun t : ℝ ↦ NormedSpace.exp (-t • A₂ᵀ)) =
        fun t ↦ (NormedSpace.exp (-t • A₂))ᵀ := by
      ext t i j
      rw [← Matrix.transpose_smul, Matrix.exp_transpose]
    rw [htr]
    have hct : Continuous (Matrix.transpose : Matrix n n ℝ → Matrix n n ℝ) :=
      continuous_matrix fun i j ↦ continuous_apply_apply j i
    simpa only [Function.comp_def, Matrix.transpose_zero] using hct.continuousAt.tendsto.comp h₂
  have hprod : Tendsto (fun t : ℝ ↦
      NormedSpace.exp (-t • A₁) * Y * NormedSpace.exp (-t • A₂ᵀ)) atTop (𝓝 0) := by
    simpa using (h₁.mul tendsto_const_nhds).mul h₂T
  simpa only [sub_zero] using tendsto_const_nhds.sub hprod

/-- Explicit inverse `(siteBlockA m M ζ)⁻¹ = ![![m * ζ / M, M⁻¹], ![-m, 0]]`. -/
theorem siteBlockA_inv_eq {m M ζ : ℝ} (hm : m ≠ 0) (hM : M ≠ 0) :
    (siteBlockA m M ζ)⁻¹ = Matrix.of ![![m * ζ / M, M⁻¹], ![-m, 0]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [siteBlockA_apply, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hm]
  · field_simp [hM]; ring
  · field_simp [hM]

/-- Exact finite-horizon integral `∫ u in 0..t, exp (-u • siteBlockA m M ζ)`. -/
theorem integral_exp_neg_siteBlockA_eq {m M ζ : ℝ} (hm : m ≠ 0) (hM : M ≠ 0) (t : ℝ) :
    Matrix.matrixIntervalIntegral
        (fun u : ℝ ↦ NormedSpace.exp (-u • siteBlockA m M ζ)) 0 t =
      (siteBlockA m M ζ)⁻¹ - NormedSpace.exp (-t • siteBlockA m M ζ) * (siteBlockA m M ζ)⁻¹ := by
  have hmul : siteBlockA m M ζ * (siteBlockA m M ζ)⁻¹ = 1 := by
    rw [siteBlockA_inv_eq hm hM]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [siteBlockA_apply, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hm]
    · field_simp [hM]; ring
    · field_simp [hM]
  have hlyap : siteBlockA m M ζ * (siteBlockA m M ζ)⁻¹ +
      (siteBlockA m M ζ)⁻¹ * (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 1 := by
    simpa [Matrix.transpose_zero, Matrix.mul_zero, add_zero] using hmul
  have hid := integral_exp_neg_mul_exp_neg_transpose_eq hlyap t
  simpa [smul_zero, NormedSpace.exp_zero, Matrix.mul_one] using hid

/-- Asymptotic integral `∫ u in 0..t, exp (-u • siteBlockA m M ζ) → (siteBlockA m M ζ)⁻¹`. -/
theorem tendsto_integral_exp_neg_siteBlockA {m M ζ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hζ : 0 < ζ) :
    Tendsto (fun t : ℝ ↦ Matrix.matrixIntervalIntegral
        (fun u : ℝ ↦ NormedSpace.exp (-u • siteBlockA m M ζ)) 0 t)
      atTop (𝓝 (siteBlockA m M ζ)⁻¹) := by
  simp_rw [integral_exp_neg_siteBlockA_eq hm.ne' hM.ne']
  have h0 : Tendsto (fun t : ℝ ↦
      NormedSpace.exp (-t • siteBlockA m M ζ) * (siteBlockA m M ζ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_siteBlockA_atTop hm hM hζ).mul tendsto_const_nhds
  simpa only [sub_zero] using tendsto_const_nhds.sub h0

/-- Single-site finite-horizon Lyapunov covariance integral identity. -/
theorem siteStationaryCov_integral_eq {m M ζ T : ℝ}
    (hm : m ≠ 0) (hM : M ≠ 0) (h_nonneg : 0 ≤ 2 * m * ζ * T) (t : ℝ) :
    Matrix.matrixIntervalIntegral (fun s : ℝ ↦
        NormedSpace.exp (-s • siteBlockA m M ζ) *
          (siteBlockSigma m ζ T * (siteBlockSigma m ζ T)ᵀ) *
          NormedSpace.exp (-s • (siteBlockA m M ζ)ᵀ)) 0 t =
      siteStationaryCov m M T -
        NormedSpace.exp (-t • siteBlockA m M ζ) * siteStationaryCov m M T *
          NormedSpace.exp (-t • (siteBlockA m M ζ)ᵀ) :=
  integral_exp_neg_mul_exp_neg_transpose_eq (siteBlockA_mul_siteStationaryCov_add hm hM h_nonneg) t

/-- Single-site stationary covariance integral limit. -/
theorem tendsto_siteStationaryCov_integral {m M ζ T : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hζ : 0 < ζ) (hT : 0 ≤ T) :
    Tendsto (fun t : ℝ ↦ Matrix.matrixIntervalIntegral (fun s : ℝ ↦
        NormedSpace.exp (-s • siteBlockA m M ζ) *
          (siteBlockSigma m ζ T * (siteBlockSigma m ζ T)ᵀ) *
          NormedSpace.exp (-s • (siteBlockA m M ζ)ᵀ)) 0 t)
      atTop (𝓝 (siteStationaryCov m M T)) :=
  tendsto_integral_exp_neg_mul_exp_neg_transpose
    (siteBlockA_mul_siteStationaryCov_add hm.ne' hM.ne' (by positivity))
    (tendsto_exp_neg_siteBlockA_atTop hm hM hζ)
    (tendsto_exp_neg_siteBlockA_atTop hm hM hζ)

/-- Full `2N × 2N` finite-horizon Lyapunov covariance integral identity. -/
theorem stationaryCov_integral_eq {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, m j ≠ 0) (hM : ∀ j, M j ≠ 0)
    (h_nonneg : ∀ j, 0 ≤ 2 * m j * ζ j * T j) (t : ℝ) :
    Matrix.matrixIntervalIntegral (fun s : ℝ ↦
        NormedSpace.exp (-s • driftMatrix m M ζ) *
          (diffusionMatrix m ζ T * (diffusionMatrix m ζ T)ᵀ) *
          NormedSpace.exp (-s • (driftMatrix m M ζ)ᵀ)) 0 t =
      stationaryCov m M T -
        NormedSpace.exp (-t • driftMatrix m M ζ) * stationaryCov m M T *
          NormedSpace.exp (-t • (driftMatrix m M ζ)ᵀ) :=
  integral_exp_neg_mul_exp_neg_transpose_eq (driftMatrix_mul_stationaryCov_add hm hM h_nonneg) t

/-- Full `2N × 2N` stationary covariance integral limit. -/
theorem tendsto_stationaryCov_integral {N : ℕ} {m M ζ T : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j) (hT : ∀ j, 0 ≤ T j) :
    Tendsto (fun t : ℝ ↦ Matrix.matrixIntervalIntegral (fun s : ℝ ↦
        NormedSpace.exp (-s • driftMatrix m M ζ) *
          (diffusionMatrix m ζ T * (diffusionMatrix m ζ T)ᵀ) *
          NormedSpace.exp (-s • (driftMatrix m M ζ)ᵀ)) 0 t)
      atTop (𝓝 (stationaryCov m M T)) :=
  tendsto_integral_exp_neg_mul_exp_neg_transpose
    (driftMatrix_mul_stationaryCov_add (fun j ↦ (hm j).ne') (fun j ↦ (hM j).ne')
      (fun j ↦ by positivity [hm j, hζ j, hT j]))
    (tendsto_exp_neg_driftMatrix_atTop hm hM hζ)
    (tendsto_exp_neg_driftMatrix_atTop hm hM hζ)

end LyapunovIntegrals

/-! ### 3. Pathwise Duhamel OU Process, Wiener Integral, Gaussian Law, and Covariance -/

section PathwiseDuhamelOU

private lemma exp_neg_sub_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t s : ℝ) :
    NormedSpace.exp (-(t - s) • A) =
      NormedSpace.exp (-t • A) * NormedSpace.exp (s • A) := by
  have hsp : -(t - s) • A = (-t • A) + (s • A) := by module
  have hcomm : Commute (-t • A) (s • A) := ((Commute.refl A).smul_left (-t)).smul_right s
  rw [hsp, Matrix.exp_add_of_commute _ _ hcomm]

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ≥0 → E) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, g s ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), g r.toNNReal := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hpre]
  have hmap := (NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
    (fun r : ℝ ↦ g r.toNNReal) (Set.Ioc (0 : ℝ) (t : ℝ)) (μ := nnvolume)).symm
  simp only [Real.toNNReal_coe] at hmap
  rw [hmap, map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]

private lemma tendsto_leftRiemannSum_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      ((t : ℝ) / ((n : ℝ) + 1)) • f ((k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), f u)) := by
  rcases eq_or_ne t 0 with rfl | ht_ne; · simp
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht_ne)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) (ε / (2 * (t : ℝ)))
    (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let a (k : ℕ) : ℝ := (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
  have hstep (k : ℕ) : a (k + 1) - a k = (t : ℝ) / ((n : ℝ) + 1) := by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hstep_lt : (t : ℝ) / ((n : ℝ) + 1) < δ := (div_lt_iff₀ hn1).mpr <| by
    have h1 : (t : ℝ) / δ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast hn.trans (Nat.le_succ n))
    linarith [(div_lt_iff₀ hδ_pos).mp h1]
  have hint_split : ∫ u in (0 : ℝ)..(t : ℝ), f u =
      ∑ k ∈ Finset.range (n + 1), ∫ u in a k..a (k + 1), f u := by
    rw [show (0 : ℝ) = a 0 by simp [a],
      show (t : ℝ) = a (n + 1) by simp only [a, Nat.cast_add, Nat.cast_one]; field_simp]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      hf.intervalIntegrable _ _).symm
  have hsum_int : ∑ k ∈ Finset.range (n + 1), ((t : ℝ) / ((n : ℝ) + 1)) • f (a k) =
      ∑ k ∈ Finset.range (n + 1), ∫ _ in a k..a (k + 1), f (a k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const, hstep k]
  rw [dist_eq_norm, hsum_int, hint_split, ← Finset.sum_sub_distrib]
  have hcell (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      ‖(∫ _ in a k..a (k + 1), f (a k)) - ∫ u in a k..a (k + 1), f u‖ ≤
        ((t : ℝ) / ((n : ℝ) + 1)) * (ε / (2 * (t : ℝ))) := by
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    have hle_ak : a k ≤ a (k + 1) := by linarith [hstep k, div_nonneg t.coe_nonneg hn1.le]
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    have hbd : ∀ u ∈ uIoc (a k) (a (k + 1)), ‖f (a k) - f u‖ ≤ ε / (2 * (t : ℝ)) := fun u hu ↦ by
      rw [uIoc_of_le hle_ak] at hu
      have hak_mem : a k ∈ Icc (0 : ℝ) t := ⟨by dsimp [a]; positivity,
        (div_le_iff₀ hn1).mpr (by nlinarith [show (k : ℝ) ≤ n + 1 by exact_mod_cast hk_lt.le])⟩
      have hu_mem : u ∈ Icc (0 : ℝ) t := ⟨hak_mem.1.trans hu.1.le, hu.2.trans <|
        (div_le_iff₀ hn1).mpr (by
          nlinarith [show ((k + 1 : ℕ) : ℝ) ≤ n + 1 by exact_mod_cast hk_lt])⟩
      have hdist : dist (a k) u < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.1.le)]
        linarith [sub_le_sub_right hu.2 (a k), hstep k, hstep_lt]
      rw [← dist_eq_norm]; exact (hδ (a k) hak_mem u hu_mem hdist).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rwa [abs_of_nonneg (sub_nonneg.mpr hle_ak), hstep k, mul_comm] at hnorm
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum hcell).trans_lt ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [show ((n : ℝ) + 1) * ((t : ℝ) / ((n : ℝ) + 1) * (ε / (2 * (t : ℝ)))) = ε / 2 by field_simp]
  exact half_lt_self hε

private lemma lp_coeFn_finsetSum_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → Lp ℝ 2 μ) :
    ⇑(∑ i ∈ s, c i • f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i * ⇑(f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx; simpa using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (c a • f a) (∑ i ∈ s, c i • f i),
      Lp.coeFn_smul (c a) (f a), ih] with x hadd hsmul hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
      smul_eq_mul, hih]

private lemma intervalIntegral_smul_toL2_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (t : ℝ≥0) :
    ⇑(∫ u in (0 : ℝ)..(t : ℝ), ψ u • hB.toIsPreBrownianReal.toL2 u.toNNReal) =ᵐ[P]
      fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), ψ u * B u.toNNReal ω := by
  let w (n : ℕ) : ℝ := (t : ℝ) / ((n : ℝ) + 1)
  let pt (n k : ℕ) : ℝ := (k : ℝ) * (t : ℝ) / ((n : ℝ) + 1)
  have hcont_L2 : Continuous fun u : ℝ ↦ ψ u • hB.toIsPreBrownianReal.toL2 u.toNNReal :=
    hψ.smul hB.toIsPreBrownianReal.continuous_toL2_toNNReal
  have hlim_L2 : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
      (w n * ψ (pt n k)) • hB.toIsPreBrownianReal.toL2 (pt n k).toNNReal) atTop
      (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), ψ u • hB.toIsPreBrownianReal.toL2 u.toNNReal)) := by
    simpa only [w, pt, smul_smul] using tendsto_leftRiemannSum_normed hcont_L2 t
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hlim_L2).exists_seq_tendsto_ae
  have hcoe_n (n : ℕ) : ⇑(∑ k ∈ Finset.range (n + 1),
      (w n * ψ (pt n k)) • hB.toIsPreBrownianReal.toL2 (pt n k).toNNReal) =ᵐ[P]
      fun ω ↦ ∑ k ∈ Finset.range (n + 1), w n * (ψ (pt n k) * B (pt n k).toNNReal ω) := by
    filter_upwards [lp_coeFn_finsetSum_smul (Finset.range (n + 1)) (fun k ↦ w n * ψ (pt n k))
      (fun k ↦ hB.toIsPreBrownianReal.toL2 (pt n k).toNNReal),
      ae_all_iff.mpr fun k ↦ hB.toIsPreBrownianReal.coeFn_toL2 (pt n k).toNNReal] with ω hs hk
    rw [hs]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hk k, mul_assoc]
  filter_upwards [hB.cont, hφ_ae, ae_all_iff.mpr hcoe_n] with ω _ hω_L2 hω_coe
  have hpath := (tendsto_leftRiemannSum_normed
    (by fun_prop : Continuous fun u : ℝ ↦ ψ u * B u.toNNReal ω) t).comp hφ_mono.tendsto_atTop
  exact tendsto_nhds_unique (by simpa only [w, pt, hω_coe] using hω_L2)
    (by simpa only [Function.comp_def, smul_eq_mul] using hpath)

/-- Single-site pathwise Duhamel Ornstein–Uhlenbeck process obtained via integration by parts
against a driving path `B : ℝ≥0 → ℝ`. -/
noncomputable def ouSitePath (m M ζ T : ℝ) (B : ℝ≥0 → ℝ) (t : ℝ≥0) (a : Fin 2) : ℝ :=
  Real.sqrt (2 * m * ζ * T) * ((if a = 0 then 0 else B t) + ∫ s in (0 : ℝ)..(t : ℝ),
    ((-siteBlockA m M ζ * NormedSpace.exp (-((t : ℝ) - s) • siteBlockA m M ζ)) a 1) * B s.toNNReal)

theorem ouSitePath_def (m M ζ T : ℝ) (B : ℝ≥0 → ℝ) :
    ouSitePath m M ζ T B = fun (t : ℝ≥0) (a : Fin 2) ↦ Real.sqrt (2 * m * ζ * T) *
      ((if a = 0 then 0 else B t) + ∫ s in (0 : ℝ)..(t : ℝ),
        ((-siteBlockA m M ζ *
          NormedSpace.exp (-((t : ℝ) - s) • siteBlockA m M ζ)) a 1) * B s.toNNReal) := by rfl

@[simp, grind =]
theorem ouSitePath_apply (m M ζ T : ℝ) (B : ℝ≥0 → ℝ) (t : ℝ≥0) (a : Fin 2) :
    ouSitePath m M ζ T B t a = Real.sqrt (2 * m * ζ * T) *
      ((if a = 0 then 0 else B t) + ∫ s in (0 : ℝ)..(t : ℝ),
        ((-siteBlockA m M ζ *
          NormedSpace.exp (-((t : ℝ) - s) • siteBlockA m M ζ)) a 1) * B s.toNNReal) := by rfl

/-- Position component of `ouSitePath`. -/
theorem ouSitePath_apply_zero (m M ζ T : ℝ) (B : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ouSitePath m M ζ T B t 0 = Real.sqrt (2 * m * ζ * T) * ∫ s in (0 : ℝ)..(t : ℝ),
      ((-siteBlockA m M ζ *
        NormedSpace.exp (-((t : ℝ) - s) • siteBlockA m M ζ)) 0 1) * B s.toNNReal := by
  simp [ouSitePath_apply]

/-- Momentum component of `ouSitePath`. -/
theorem ouSitePath_apply_one (m M ζ T : ℝ) (B : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ouSitePath m M ζ T B t 1 = Real.sqrt (2 * m * ζ * T) * (B t + ∫ s in (0 : ℝ)..(t : ℝ),
      ((-siteBlockA m M ζ *
        NormedSpace.exp (-((t : ℝ) - s) • siteBlockA m M ζ)) 1 1) * B s.toNNReal) := by
  simp [ouSitePath_apply]

/-- Initial value `ouSitePath m M ζ T B 0 = 0` whenever `B 0 = 0`. -/
theorem ouSitePath_zero {m M ζ T : ℝ} {B : ℝ≥0 → ℝ} (hB0 : B 0 = 0) :
    ouSitePath m M ζ T B 0 = 0 := by
  ext a; fin_cases a <;> simp [ouSitePath_apply, hB0]

/-- Path continuity of `ouSitePath m M ζ T B` for any continuous trajectory `B : ℝ≥0 → ℝ`. -/
theorem continuous_ouSitePath (m M ζ T : ℝ) {B : ℝ≥0 → ℝ} (hB : Continuous B) :
    Continuous (ouSitePath m M ζ T B) := by
  let A := siteBlockA m M ζ
  refine continuous_pi fun a ↦ ?_
  have hker (b : Fin 2) : Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) b 1 * B s.toNNReal :=
    ((continuous_apply 1).comp ((continuous_apply b).comp (Matrix.continuous_exp_smul A))).mul
      (hB.comp continuous_real_toNNReal)
  have heq (t : ℝ≥0) : ouSitePath m M ζ T B t a = Real.sqrt (2 * m * ζ * T) *
      ((if a = 0 then 0 else B t) + ∑ b : Fin 2, (-A * NormedSpace.exp (-(t : ℝ) • A)) a b *
        ∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp (s • A) b 1 * B s.toNNReal) := by
    rw [ouSitePath_apply]; congr 2
    have hpt (s : ℝ) : ((-A * NormedSpace.exp (-((t : ℝ) - s) • A)) a 1) * B s.toNNReal =
        ∑ b : Fin 2, (-A * NormedSpace.exp (-(t : ℝ) • A)) a b *
          (NormedSpace.exp (s • A) b 1 * B s.toNNReal) := by
      rw [exp_neg_sub_smul A (t : ℝ) s, ← Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [show (fun s : ℝ ↦ ((-A * NormedSpace.exp (-((t : ℝ) - s) • A)) a 1) * B s.toNNReal) =
        fun s ↦ ∑ b : Fin 2, (-A * NormedSpace.exp (-(t : ℝ) • A)) a b *
          (NormedSpace.exp (s • A) b 1 * B s.toNNReal) from funext hpt]
    rw [intervalIntegral.integral_finsetSum
      (f := fun b s ↦ (-A * NormedSpace.exp (-(t : ℝ) • A)) a b *
        (NormedSpace.exp (s • A) b 1 * B s.toNNReal))
      fun b _ ↦ (continuous_const.mul (hker b)).intervalIntegrable 0 _]
    exact Finset.sum_congr rfl fun b _ ↦ intervalIntegral.integral_const_mul _ _
  simp_rw [heq]
  have h1 : Continuous (fun t : ℝ≥0 ↦ if a = 0 then 0 else B t) := by
    split_ifs <;> [exact continuous_const; exact hB]
  exact continuous_const.mul (h1.add (continuous_finsetSum Finset.univ fun b _ ↦
    ((continuous_apply b).comp ((continuous_apply a).comp (continuous_const.matrix_mul
      ((Matrix.continuous_exp_smul A).comp NNReal.continuous_coe.neg)))).mul
      ((intervalIntegral.continuous_primitive (fun x y ↦ (hker b).intervalIntegrable x y) 0).comp
        NNReal.continuous_coe)))

/-- Pathwise deterministic integral equation satisfied by `ouSitePath`. -/
theorem ouSitePath_eq_integral (m M ζ T : ℝ) {B : ℝ≥0 → ℝ} (hB : Continuous B) (t : ℝ≥0) :
    ouSitePath m M ζ T B t = -siteBlockA m M ζ *ᵥ
      (fun a ↦ ∫ s in (0 : ℝ)..(t : ℝ), ouSitePath m M ζ T B s.toNNReal a) +
      ![0, Real.sqrt (2 * m * ζ * T) * B t] := by
  let A := -siteBlockA m M ζ
  let c := Real.sqrt (2 * m * ζ * T)
  let v : ℝ → Fin 2 → ℝ := fun s ↦ ![0, c * B s.toNNReal]
  let f : ℝ → Fin 2 → ℝ := fun s ↦ A *ᵥ v s
  let Z : ℝ → Fin 2 → ℝ := Matrix.linearVariationOfConstants A f 0 0
  have hv_cont : Continuous v := continuous_pi fun a ↦ by
    fin_cases a
    · exact continuous_const
    · exact continuous_const.mul (hB.comp continuous_real_toNNReal)
  have hf_cont : Continuous f := A.mulVecLin.toContinuousLinearMap.continuous.comp hv_cont
  have hZ_eq (r : ℝ≥0) : Z (r : ℝ) + v (r : ℝ) = ouSitePath m M ζ T B r := by
    ext a
    have hcont_Z : Continuous fun s : ℝ ↦ NormedSpace.exp (((r : ℝ) - s) • A) *ᵥ f s :=
      continuous_pi fun b ↦ continuous_finsetSum Finset.univ fun d _ ↦
        (((continuous_apply d).comp ((continuous_apply b).comp
          ((Matrix.continuous_exp_smul A).comp (continuous_const.sub continuous_id)))).mul
          ((continuous_apply d).comp hf_cont))
    have hZ_a : Z (r : ℝ) a = c * ∫ s in (0 : ℝ)..(r : ℝ),
        ((-siteBlockA m M ζ * NormedSpace.exp (-((r : ℝ) - s) • siteBlockA m M ζ)) a 1) *
          B s.toNNReal := by
      have hproj := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
        a).intervalIntegral_comp_comm (hcont_Z.intervalIntegrable (μ := volume) 0 (r : ℝ))).symm
      dsimp only [Z]
      rw [Matrix.linearVariationOfConstants_def, sub_zero, Matrix.mulVec_zero, zero_add]
      change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) a)
        (∫ s in (0 : ℝ)..(r : ℝ), NormedSpace.exp (((r : ℝ) - s) • A) *ᵥ f s) = _
      rw [hproj, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [ContinuousLinearMap.proj_apply]
      rw [Matrix.mulVec_mulVec, Matrix.exp_smul_mul_self A ((r : ℝ) - s),
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [v, A, smul_neg, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]
      rw [← neg_smul]
      ring
    simp only [Pi.add_apply, hZ_a, ouSitePath_apply, c]
    fin_cases a <;> simp [v, Real.toNNReal_coe]; ring
  have hode := Matrix.integralEq_linearVariationOfConstants A 0 t.coe_nonneg
    (hf_cont.intervalIntegrable 0 (t : ℝ)) (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
  have hint_ou : IntervalIntegrable (fun s ↦ ouSitePath m M ζ T B s.toNNReal) volume 0 (t : ℝ) :=
    ((continuous_ouSitePath m M ζ T hB).comp continuous_real_toNNReal).intervalIntegrable 0 (t : ℝ)
  have hrew : (∫ s in (0 : ℝ)..(t : ℝ), (A *ᵥ Z s + f s)) =
      A *ᵥ (fun a ↦ ∫ s in (0 : ℝ)..(t : ℝ), ouSitePath m M ζ T B s.toNNReal a) := by
    have h1 : (∫ s in (0 : ℝ)..(t : ℝ), (A *ᵥ Z s + f s)) =
        ∫ s in (0 : ℝ)..(t : ℝ), A *ᵥ ouSitePath m M ζ T B s.toNNReal := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le t.coe_nonneg] at hs
      have hZ_s := hZ_eq s.toNNReal
      rw [Real.coe_toNNReal s hs.1] at hZ_s
      change A *ᵥ Z s + A *ᵥ v s = _; rw [← Matrix.mulVec_add, hZ_s]
    have hcomm := A.mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm hint_ou
    change (∫ s in (0 : ℝ)..(t : ℝ), A *ᵥ ouSitePath m M ζ T B s.toNNReal) =
      A *ᵥ (∫ s in (0 : ℝ)..(t : ℝ), ouSitePath m M ζ T B s.toNNReal) at hcomm
    rw [h1, hcomm]; congr 1; ext a
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
      a).intervalIntegral_comp_comm hint_ou).symm
  dsimp only [Z] at hZ_eq
  rw [← hZ_eq t, hode, zero_add, hrew]; simp [v, Real.toNNReal_coe, A, c]

/-- Full `2N`-dimensional pathwise Duhamel Ornstein–Uhlenbeck process starting at `φ₀`. -/
noncomputable def ouDuhamelProcess {N : ℕ} {Ω : Type*} (m M ζ T : Fin N → ℝ)
    (W : Fin N → ℝ≥0 → Ω → ℝ) (φ₀ : Ω → PhaseSpace N) (t : ℝ≥0) (ω : Ω) : PhaseSpace N :=
  WithLp.toLp 2 (NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) *ᵥ (φ₀ ω).ofLp) +
    ofPosMom (fun j ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t 0)
      (fun j ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t 1)

theorem ouDuhamelProcess_def {N : ℕ} {Ω : Type*} (m M ζ T : Fin N → ℝ)
    (W : Fin N → ℝ≥0 → Ω → ℝ) (φ₀ : Ω → PhaseSpace N) :
    ouDuhamelProcess m M ζ T W φ₀ = fun (t : ℝ≥0) ω ↦
      WithLp.toLp 2 (NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) *ᵥ (φ₀ ω).ofLp) +
        ofPosMom (fun j ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t 0)
          (fun j ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t 1) := by rfl

@[simp, grind =]
theorem ouDuhamelProcess_apply {N : ℕ} {Ω : Type*} (m M ζ T : Fin N → ℝ)
    (W : Fin N → ℝ≥0 → Ω → ℝ) (φ₀ : Ω → PhaseSpace N) (t : ℝ≥0) (ω : Ω) :
    ouDuhamelProcess m M ζ T W φ₀ t ω =
      WithLp.toLp 2 (NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) *ᵥ (φ₀ ω).ofLp) +
        ofPosMom (fun j ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t 0)
          (fun j ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t 1) := by rfl

/-- At `t = 0`, `ouDuhamelProcess` equals the initial condition `φ₀ ω` when `W j 0 ω = 0`. -/
theorem ouDuhamelProcess_zero {N : ℕ} {Ω : Type*} (m M ζ T : Fin N → ℝ)
    {W : Fin N → ℝ≥0 → Ω → ℝ} {φ₀ : Ω → PhaseSpace N} {ω : Ω} (hW0 : ∀ j, W j 0 ω = 0) :
    ouDuhamelProcess m M ζ T W φ₀ 0 ω = φ₀ ω := by
  apply WithLp.ofLp_injective 2; ext x; cases x <;> simp [ouDuhamelProcess_apply, hW0]

/-- Sample-path continuity of `ouDuhamelProcess` whenever every channel `W j · ω` is continuous. -/
theorem continuous_ouDuhamelProcess {N : ℕ} {Ω : Type*} (m M ζ T : Fin N → ℝ)
    {W : Fin N → ℝ≥0 → Ω → ℝ} (φ₀ : Ω → PhaseSpace N) {ω : Ω}
    (hWc : ∀ j, Continuous (fun t ↦ W j t ω)) :
    Continuous (fun t ↦ ouDuhamelProcess m M ζ T W φ₀ t ω) := by
  let E : ℝ≥0 → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
    fun t ↦ NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ)
  have hE : Continuous E :=
    (Matrix.continuous_exp_smul (driftMatrix m M ζ)).comp NNReal.continuous_coe.neg
  have h1 : Continuous fun t : ℝ≥0 ↦
      WithLp.toLp 2 (NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) *ᵥ (φ₀ ω).ofLp) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun x ↦ ?_)
    change Continuous fun t : ℝ≥0 ↦ (E t *ᵥ (φ₀ ω).ofLp) x
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun y _ ↦
      ((continuous_apply y).comp ((continuous_apply x).comp hE)).mul continuous_const
  have h2 : Continuous fun t : ℝ≥0 ↦ ofPosMom
      (fun j ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t 0)
      (fun j ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t 1) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun x ↦ ?_)
    simp only [ofPosMom_ofLp]
    cases x with
    | inl j => simpa only [Sum.elim_inl, Function.comp_def] using
        (continuous_apply 0).comp (continuous_ouSitePath _ _ _ _ (hWc j))
    | inr j => simpa only [Sum.elim_inr, Function.comp_def] using
        (continuous_apply 1).comp (continuous_ouSitePath _ _ _ _ (hWc j))
  exact h1.add h2

/-- Pathwise deterministic integral equation satisfied by `ouDuhamelProcess`. -/
theorem ouDuhamelProcess_eq_integral {N : ℕ} {Ω : Type*} (m M ζ T : Fin N → ℝ)
    {W : Fin N → ℝ≥0 → Ω → ℝ} (φ₀ : Ω → PhaseSpace N) {ω : Ω}
    (hWc : ∀ j, Continuous (fun t ↦ W j t ω)) (t : ℝ≥0) :
    ouDuhamelProcess m M ζ T W φ₀ t ω =
      φ₀ ω + WithLp.toLp 2 (∫ s in (0 : ℝ)..(t : ℝ),
        (-driftMatrix m M ζ) *ᵥ (ouDuhamelProcess m M ζ T W φ₀ s.toNNReal ω).ofLp) +
        ofPosMom 0 (fun j ↦ Real.sqrt (2 * m j * ζ j * T j) * W j t ω) := by
  let A := -driftMatrix m M ζ
  let Y (s : ℝ≥0) : PhaseSpace N := ofPosMom
    (fun j ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun r ↦ W j r ω) s 0)
    (fun j ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun r ↦ W j r ω) s 1)
  have hhom := Matrix.integralEq_linearVariationOfConstants A (f := 0) (φ₀ ω).ofLp t.coe_nonneg
    (intervalIntegrable_const (c := (0 : Fin N ⊕ Fin N → ℝ))) (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
  simp only [Matrix.linearVariationOfConstants_zero_forcing, sub_zero, A, smul_neg,
    Pi.zero_apply, add_zero] at hhom
  have hcont_H : Continuous fun s : ℝ ↦ A *ᵥ (NormedSpace.exp (-s • driftMatrix m M ζ) *ᵥ
      (φ₀ ω).ofLp) := by
    let E := fun s : ℝ ↦ NormedSpace.exp (-s • driftMatrix m M ζ)
    have hE : Continuous E := (Matrix.continuous_exp_smul (driftMatrix m M ζ)).comp continuous_neg
    refine A.mulVecLin.toContinuousLinearMap.continuous.comp (continuous_pi fun x ↦ ?_)
    change Continuous fun s : ℝ ↦ (E s *ᵥ (φ₀ ω).ofLp) x
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun y _ ↦
      ((continuous_apply y).comp ((continuous_apply x).comp hE)).mul continuous_const
  have hcont_Y_in : Continuous fun s : ℝ ↦ (Y s.toNNReal).ofLp := by
    refine continuous_pi fun x ↦ ?_
    dsimp only [Y]; simp only [ofPosMom_ofLp]
    cases x with
    | inl j =>
      simpa only [Sum.elim_inl, Function.comp_def] using (continuous_apply 0).comp
        ((continuous_ouSitePath _ _ _ _ (hWc j)).comp continuous_real_toNNReal)
    | inr j =>
      simpa only [Sum.elim_inr, Function.comp_def] using (continuous_apply 1).comp
        ((continuous_ouSitePath _ _ _ _ (hWc j)).comp continuous_real_toNNReal)
  have hcont_AY : Continuous fun s : ℝ ↦ A *ᵥ (Y s.toNNReal).ofLp :=
    A.mulVecLin.toContinuousLinearMap.continuous.comp hcont_Y_in
  have hint_site (j : Fin N) (a : Fin 2) : IntervalIntegrable (fun s : ℝ ↦
      ouSitePath (m j) (M j) (ζ j) (T j) (fun r ↦ W j r ω) s.toNNReal a) volume 0 (t : ℝ) :=
    ((continuous_apply a).comp ((continuous_ouSitePath _ _ _ _ (hWc j)).comp
      continuous_real_toNNReal)).intervalIntegrable 0 (t : ℝ)
  have hint_eq : (∫ s in (0 : ℝ)..(t : ℝ),
      A *ᵥ (ouDuhamelProcess m M ζ T W φ₀ s.toNNReal ω).ofLp) =
      (∫ s in (0 : ℝ)..(t : ℝ), A *ᵥ (NormedSpace.exp (-s • driftMatrix m M ζ) *ᵥ (φ₀ ω).ofLp)) +
        ∫ s in (0 : ℝ)..(t : ℝ), A *ᵥ (Y s.toNNReal).ofLp := by
    rw [← intervalIntegral.integral_add (hcont_H.intervalIntegrable 0 (t : ℝ))
      (hcont_AY.intervalIntegrable 0 (t : ℝ))]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le t.coe_nonneg] at hs
    simp only [ouDuhamelProcess_apply, WithLp.ofLp_add, Matrix.mulVec_add, Y,
      Real.coe_toNNReal s hs.1]
  have hY_site (s : ℝ) (j : Fin N) :
      (A *ᵥ (Y s.toNNReal).ofLp) (Sum.inl j) = (-siteBlockA (m j) (M j) (ζ j) *ᵥ
        ouSitePath (m j) (M j) (ζ j) (T j) (fun r ↦ W j r ω) s.toNNReal) 0 ∧
      (A *ᵥ (Y s.toNNReal).ofLp) (Sum.inr j) = (-siteBlockA (m j) (M j) (ζ j) *ᵥ
        ouSitePath (m j) (M j) (ζ j) (T j) (fun r ↦ W j r ω) s.toNNReal) 1 := by
    simp only [A, Y, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, driftMatrix_apply,
      Matrix.neg_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, neg_zero,
      Matrix.diagonal_apply, ofPosMom_ofLp, Sum.elim_inl, Sum.elim_inr,
      siteBlockA_apply, Fin.sum_univ_two, neg_neg]
    constructor <;> simp [Finset.mem_univ]
  have hhom' : NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) *ᵥ (φ₀ ω).ofLp =
      (φ₀ ω).ofLp + ∫ s in (0 : ℝ)..(t : ℝ),
        A *ᵥ (NormedSpace.exp (-s • driftMatrix m M ζ) *ᵥ (φ₀ ω).ofLp) := by
    simpa only [neg_smul, A] using hhom
  apply WithLp.ofLp_injective 2; ext x
  have hproj_Y := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ⊕ Fin N ↦ ℝ)
    x).intervalIntegral_comp_comm (hcont_AY.intervalIntegrable (μ := volume) 0 (t : ℝ))).symm
  simp only [ContinuousLinearMap.proj_apply] at hproj_Y
  change (NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) *ᵥ (φ₀ ω).ofLp) x +
      (ofPosMom _ _).ofLp x = (φ₀ ω).ofLp x +
      (∫ s in (0 : ℝ)..(t : ℝ), A *ᵥ (ouDuhamelProcess m M ζ T W φ₀ s.toNNReal ω).ofLp) x +
      (ofPosMom 0 (fun j ↦ Real.sqrt (2 * m j * ζ j * T j) * W j t ω)).ofLp x
  rw [hint_eq]
  simp only [Pi.add_apply, ofPosMom_ofLp]
  cases x with
  | inl j =>
    have hhom_j := congrArg (fun v : Fin N ⊕ Fin N → ℝ ↦ v (Sum.inl j)) hhom'
    simp only [Pi.add_apply] at hhom_j
    have hsite := congrArg (· 0) (ouSitePath_eq_integral (m j) (M j) (ζ j) (T j) (hWc j) t)
    have hint0 : (∫ s in (0 : ℝ)..(t : ℝ), (A *ᵥ (Y s.toNNReal).ofLp) (Sum.inl j)) =
        (-siteBlockA (m j) (M j) (ζ j) *ᵥ fun a ↦ ∫ s in (0 : ℝ)..(t : ℝ),
          ouSitePath (m j) (M j) (ζ j) (T j) (fun r ↦ W j r ω) s.toNNReal a) 0 := by
      simp_rw [fun s ↦ (hY_site s j).1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [intervalIntegral.integral_add ((hint_site j 0).const_mul _)
        ((hint_site j 1).const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    simp only [Sum.elim_inl, Pi.zero_apply, add_zero]
    simp only [Pi.add_apply, Matrix.cons_val_zero, add_zero] at hsite
    rw [hproj_Y, hint0, ← hsite, hhom_j]; ring
  | inr j =>
    have hhom_j := congrArg (fun v : Fin N ⊕ Fin N → ℝ ↦ v (Sum.inr j)) hhom'
    simp only [Pi.add_apply] at hhom_j
    have hsite := congrArg (· 1) (ouSitePath_eq_integral (m j) (M j) (ζ j) (T j) (hWc j) t)
    have hint1 : (∫ s in (0 : ℝ)..(t : ℝ), (A *ᵥ (Y s.toNNReal).ofLp) (Sum.inr j)) =
        (-siteBlockA (m j) (M j) (ζ j) *ᵥ fun a ↦ ∫ s in (0 : ℝ)..(t : ℝ),
          ouSitePath (m j) (M j) (ζ j) (T j) (fun r ↦ W j r ω) s.toNNReal a) 1 := by
      simp_rw [fun s ↦ (hY_site s j).2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [intervalIntegral.integral_add ((hint_site j 0).const_mul _)
        ((hint_site j 1).const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    simp only [Sum.elim_inr]
    simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at hsite
    rw [hproj_Y, hint1, hhom_j, hsite]; ring

/-- `L²(timeMeasure H)` integrability of the Duhamel site kernel. -/
theorem memLp_ouSiteKernel (m M ζ : ℝ) (a : Fin 2) (t H : ℝ≥0) :
    MemLp ((Set.Ioc 0 t).indicator fun s : ℝ≥0 ↦
      NormedSpace.exp (-((t : ℝ) - s) • siteBlockA m M ζ) a 1) 2 (timeMeasure H) :=
  (IsPreBrownianReal.memLp_continuous_timeMeasure H ((continuous_apply 1).comp
    ((continuous_apply a).comp ((Matrix.continuous_exp_smul (siteBlockA m M ζ)).comp
      ((continuous_const.sub NNReal.continuous_coe).neg))))).indicator
    measurableSet_Ioc.nullMeasurableSet

/-- `L²(timeMeasure H)` kernel `(Ioc 0 t).indicator (s ↦ exp (-(t - s) A_{(j)}) a 1)`. -/
noncomputable def ouSiteKernelLp (m M ζ : ℝ) (a : Fin 2) (t H : ℝ≥0) :
    Lp ℝ 2 (timeMeasure H) :=
  (memLp_ouSiteKernel m M ζ a t H).toLp ((Set.Ioc 0 t).indicator fun s : ℝ≥0 ↦
    NormedSpace.exp (-((t : ℝ) - s) • siteBlockA m M ζ) a 1)

theorem ouSiteKernelLp_def (m M ζ : ℝ) (a : Fin 2) (t H : ℝ≥0) :
    ouSiteKernelLp m M ζ a t H = (memLp_ouSiteKernel m M ζ a t H).toLp
      ((Set.Ioc 0 t).indicator fun s : ℝ≥0 ↦
        NormedSpace.exp (-((t : ℝ) - s) • siteBlockA m M ζ) a 1) := by rfl

private lemma ouSiteKernelLp_coeFn (m M ζ : ℝ) (a : Fin 2) (t H : ℝ≥0) :
    ⇑(ouSiteKernelLp m M ζ a t H) =ᵐ[timeMeasure H]
      (Set.Ioc 0 t).indicator fun s : ℝ≥0 ↦
        NormedSpace.exp (-((t : ℝ) - s) • siteBlockA m M ζ) a 1 :=
  (memLp_ouSiteKernel m M ζ a t H).coeFn_toLp

private lemma ouSiteKernelLp_coeFn_self (m M ζ : ℝ) (a : Fin 2) (t : ℝ≥0) :
    ⇑(ouSiteKernelLp m M ζ a t t) =ᵐ[timeMeasure t]
      fun s : ℝ≥0 ↦ NormedSpace.exp (-((t : ℝ) - s) • siteBlockA m M ζ) a 1 := by
  have hae : ∀ᵐ s ∂timeMeasure t, s ∈ Set.Ioc 0 t := by
    rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [ouSiteKernelLp_coeFn m M ζ a t t, hae] with s hs hmem
  exact hs.trans (Set.indicator_of_mem hmem _)

private lemma ouSiteKernelLp_coeFn_indicator (m M ζ : ℝ) (a : Fin 2) {t H : ℝ≥0} (htH : t ≤ H) :
    ⇑(ouSiteKernelLp m M ζ a t H) =ᵐ[timeMeasure H]
      (Set.Ioc 0 t).indicator ⇑(ouSiteKernelLp m M ζ a t t) := by
  have hae : (fun s : ℝ≥0 ↦ NormedSpace.exp (-((t : ℝ) - s) • siteBlockA m M ζ) a 1) =ᵐ[
      (timeMeasure H).restrict (Set.Ioc 0 t)] ⇑(ouSiteKernelLp m M ζ a t t) := by
    rw [timeMeasure_restrict, min_eq_left htH]; exact (ouSiteKernelLp_coeFn_self m M ζ a t).symm
  exact (ouSiteKernelLp_coeFn m M ζ a t H).trans
    (((ae_restrict_iff' measurableSet_Ioc).mp hae).mono fun s hs ↦ by
      by_cases hmem : s ∈ Set.Ioc 0 t
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]; exact hs hmem
      · simp [hmem])

/-- Paley–Wiener–Zygmund `L²` Wiener-integral representation of `ouSitePath`. -/
theorem ouSitePath_ae_eq_wienerIntegralL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (m M ζ T : ℝ) (a : Fin 2) {t H : ℝ≥0} (htH : t ≤ H) :
    (fun ω ↦ ouSitePath m M ζ T (fun s ↦ B s ω) t a) =ᵐ[P] fun ω ↦ Real.sqrt (2 * m * ζ * T) *
      (hB.toIsPreBrownianReal.wienerIntegralL2 H (ouSiteKernelLp m M ζ a t H) ω) := by
  rw [hB.toIsPreBrownianReal.wienerIntegralL2_restriction_eq htH (ouSiteKernelLp m M ζ a t t)
    (ouSiteKernelLp_coeFn_indicator m M ζ a htH)]
  let A := siteBlockA m M ζ
  let φ : ℝ → ℝ := fun u ↦ NormedSpace.exp (-((t : ℝ) - u) • A) a 1
  have hφ_deriv (u : ℝ) : HasDerivAt φ ((A * NormedSpace.exp (-((t : ℝ) - u) • A)) a 1) u := by
    have hsub : HasDerivAt (fun x : ℝ ↦ -((t : ℝ) - x)) 1 u :=
      ((hasDerivAt_id' u).sub_const (t : ℝ)).congr_of_eventuallyEq (.of_forall fun x ↦ by ring)
    simpa [φ, Function.comp_def, neg_smul] using
      (hasDerivAt_exp_smul_apply_left A (-((t : ℝ) - u)) a 1).comp u hsub
  have hderiv_cont : Continuous fun u : ℝ ↦ (A * NormedSpace.exp (-((t : ℝ) - u) • A)) a 1 :=
    (continuous_apply 1).comp ((continuous_apply a).comp (continuous_const.matrix_mul
      ((Matrix.continuous_exp_smul A).comp (continuous_const.sub continuous_id).neg)))
  have hφ_cd : ContDiff ℝ 1 φ := contDiff_one_iff_deriv.mpr
    ⟨fun u ↦ (hφ_deriv u).differentiableAt, by
      rw [show deriv φ = _ from funext fun u ↦ (hφ_deriv u).deriv]; exact hderiv_cont⟩
  have hibp := hB.toIsPreBrownianReal.wienerIntegralL2_contDiff_eq_sub_intervalIntegral t hφ_cd
    (ouSiteKernelLp_coeFn_self m M ζ a t)
  let ψ : ℝ → ℝ := fun u ↦ (-A * NormedSpace.exp (-((t : ℝ) - u) • A)) a 1
  have hψ_cont : Continuous ψ := by
    simpa only [ψ, Matrix.neg_mul, Matrix.neg_apply, Function.comp_def] using
      continuous_neg.comp hderiv_cont
  have hint_eq : (∫ u in (0 : ℝ)..(t : ℝ), deriv φ u • hB.toIsPreBrownianReal.toL2 u.toNNReal) =
      -(∫ u in (0 : ℝ)..(t : ℝ), ψ u • hB.toIsPreBrownianReal.toL2 u.toNNReal) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [(hφ_deriv u).deriv, ← neg_smul]; simp [ψ]
  have hφt : φ (t : ℝ) = if a = 0 then 0 else 1 := by
    simp only [φ, sub_self, neg_zero, zero_smul, NormedSpace.exp_zero]
    fin_cases a <;> simp [Matrix.one_apply]
  rw [hibp, hφt, hint_eq, sub_neg_eq_add]
  let I_L2 := ∫ u in (0 : ℝ)..(t : ℝ), ψ u • hB.toIsPreBrownianReal.toL2 u.toNNReal
  filter_upwards [
    Lp.coeFn_add ((if a = 0 then (0 : ℝ) else 1) • hB.toIsPreBrownianReal.toL2 t) I_L2,
    Lp.coeFn_smul (if a = 0 then (0 : ℝ) else 1) (hB.toIsPreBrownianReal.toL2 t),
    hB.toIsPreBrownianReal.coeFn_toL2 t,
    intervalIntegral_smul_toL2_ae_eq hB hψ_cont t] with ω hadd hsmul hBt hint
  rw [ouSitePath_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hBt, hint]
  by_cases ha : a = 0 <;> simp [ha, ψ, A]

/-- At every time `t : ℝ≥0`, `ouDuhamelProcess m M ζ T W φ₀ t` belongs to `L²(P)`. -/
theorem memLp_ouDuhamelProcess {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) {φ₀ : Ω → PhaseSpace N} (hφ₀ : MemLp φ₀ 2 P)
    (t : ℝ≥0) : MemLp (ouDuhamelProcess m M ζ T W φ₀ t) 2 P := by
  refine memLp_two_euclidean_iff.mpr fun x ↦ ?_
  have hdrift : MemLp (fun ω ↦ (NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) *ᵥ
      (φ₀ ω).ofLp) x) 2 P := by
    simp_rw [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum Finset.univ fun y _ ↦ ((memLp_two_euclidean_iff.mp hφ₀) y).const_mul _
  have hnoise (j : Fin N) (a : Fin 2) :
      MemLp (fun ω ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t a) 2 P :=
    ((Lp.memLp _).const_mul _).ae_eq
      (ouSitePath_ae_eq_wienerIntegralL2 (hW j) (m j) (M j) (ζ j) (T j) a
        (t := t) (H := t) le_rfl).symm
  cases x with
  | inl j =>
    exact (hdrift.add (hnoise j 0)).ae_eq (.of_forall fun ω ↦ by simp [ouDuhamelProcess_apply])
  | inr j =>
    exact (hdrift.add (hnoise j 1)).ae_eq (.of_forall fun ω ↦ by simp [ouDuhamelProcess_apply])

/-- Expectation of `ouDuhamelProcess`: noise terms have expectation zero. -/
theorem integral_ouDuhamelProcess_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) {φ₀ : Ω → PhaseSpace N} (hφ₀ : MemLp φ₀ 2 P)
    (t : ℝ≥0) : ∫ ω, ouDuhamelProcess m M ζ T W φ₀ t ω ∂P =
      WithLp.toLp 2 (NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) *ᵥ (∫ ω, φ₀ ω ∂P).ofLp) := by
  have hintX := (memLp_ouDuhamelProcess m M ζ T hW hφ₀ t).integrable one_le_two
  let proj (y : Fin N ⊕ Fin N) : PhaseSpace N →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ⊕ Fin N ↦ ℝ) y).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ⊕ Fin N ↦ ℝ)).toContinuousLinearMap
  have hφ_int (y : Fin N ⊕ Fin N) : Integrable (fun ω ↦ (φ₀ ω).ofLp y) P :=
    ((memLp_two_euclidean_iff.mp hφ₀) y).integrable one_le_two
  have hnoise_zero (j : Fin N) (a : Fin 2) :
      (∫ ω, ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t a ∂P) = 0 ∧
      Integrable (fun ω ↦ ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t a) P := by
    have hae := ouSitePath_ae_eq_wienerIntegralL2 (hW j) (m j) (M j) (ζ j) (T j) a
      (t := t) (H := t) le_rfl
    refine ⟨?_, (((Lp.memLp _).const_mul _).ae_eq hae.symm).integrable one_le_two⟩
    rw [integral_congr_ae hae, integral_const_mul,
      (hW j).toIsPreBrownianReal.integral_wienerIntegralL2_eq_zero, mul_zero]
  apply WithLp.ofLp_injective 2; ext x
  have hLHS := ((proj x).integral_comp_comm hintX).symm
  have hφ_coord (y : Fin N ⊕ Fin N) := (proj y).integral_comp_comm (hφ₀.integrable one_le_two)
  have hdrift_int : Integrable (fun ω ↦
      (NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) *ᵥ (φ₀ ω).ofLp) x) P := by
    simp_rw [Matrix.mulVec, dotProduct]
    exact integrable_finsetSum Finset.univ fun y _ ↦ (hφ_int y).const_mul _
  change (∫ ω, ouDuhamelProcess m M ζ T W φ₀ t ω ∂P).ofLp x = _
  rw [show (∫ ω, ouDuhamelProcess m M ζ T W φ₀ t ω ∂P).ofLp x =
    ∫ ω, (ouDuhamelProcess m M ζ T W φ₀ t ω).ofLp x ∂P from hLHS]
  have hstep (j : Fin N) (a : Fin 2) :
      (∫ ω, (NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) *ᵥ (φ₀ ω).ofLp) x +
          ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t a ∂P) =
        (NormedSpace.exp (-(t : ℝ) • driftMatrix m M ζ) *ᵥ (∫ ω, φ₀ ω ∂P).ofLp) x := by
    rw [integral_add hdrift_int (hnoise_zero j a).2, (hnoise_zero j a).1, add_zero]
    simp only [Matrix.mulVec, dotProduct]
    rw [integral_finsetSum Finset.univ fun y _ ↦ (hφ_int y).const_mul _]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [integral_const_mul]; exact congrArg _ (hφ_coord y)
  cases x with
  | inl j => simpa [ouDuhamelProcess_apply] using hstep j 0
  | inr j => simpa [ouDuhamelProcess_apply] using hstep j 1

/-- With zero initial condition, `ouDuhamelProcess m M ζ T W 0` has mean zero at every time. -/
theorem integral_ouDuhamelProcess_zero_eq_zero {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (m M ζ T : Fin N → ℝ)
    {W : Fin N → ℝ≥0 → Ω → ℝ} (hW : ∀ j, IsBrownianReal (W j) P) (t : ℝ≥0) :
    ∫ ω, ouDuhamelProcess m M ζ T W 0 t ω ∂P = 0 := by
  have h0 : MemLp (0 : Ω → PhaseSpace N) 2 P := MemLp.zero
  rw [integral_ouDuhamelProcess_eq m M ζ T hW h0 t]; simp

private lemma hasGaussianLaw_ouSitePath_finset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (m M ζ T : ℝ) (I : Finset ℝ≥0) :
    HasGaussianLaw (fun ω (t : I) (a : Fin 2) ↦
      ouSitePath m M ζ T (fun s ↦ B s ω) t.1 a) P := by
  classical
  have := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 := I.sup id
  let Y : Ω → (I → Fin 2 → ℝ) := fun ω t a ↦ ouSitePath m M ζ T (fun s ↦ B s ω) t.1 a
  have hY_aemeas : AEMeasurable Y P := AEMeasurable.of_eval fun t ↦ AEMeasurable.of_eval fun a ↦
    (((Lp.stronglyMeasurable _).const_mul _).aemeasurable).congr
      (ouSitePath_ae_eq_wienerIntegralL2 hB m M ζ T a (Finset.le_sup (f := id) t.2)).symm
  refine ⟨hY_aemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let e (t : I) (a : Fin 2) : I → Fin 2 → ℝ := fun s b ↦ if s = t ∧ b = a then 1 else 0
  let c : I → Fin 2 → ℝ := fun t a ↦ L (e t a)
  have hL_eq (x : I → Fin 2 → ℝ) : L x = ∑ t : I, ∑ a : Fin 2, c t a * x t a := by
    have hx : x = ∑ t : I, ∑ a : Fin 2, x t a • e t a := by
      ext s b; fin_cases b <;> simp [e, Fin.sum_univ_two]
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  let g : Lp ℝ 2 (timeMeasure H) := ∑ t : I, ∑ a : Fin 2,
    (c t a * Real.sqrt (2 * m * ζ * T)) • ouSiteKernelLp m M ζ a t.1 H
  have hae_coord : ∀ᵐ ω ∂P, ∀ (t : I) (a : Fin 2),
      ouSitePath m M ζ T (fun s ↦ B s ω) t.1 a = Real.sqrt (2 * m * ζ * T) *
        (hB.toIsPreBrownianReal.wienerIntegralL2 H (ouSiteKernelLp m M ζ a t.1 H) ω) :=
    ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun a ↦
      ouSitePath_ae_eq_wienerIntegralL2 hB m M ζ T a (Finset.le_sup (f := id) t.2)
  have hae_g : ⇑(hB.toIsPreBrownianReal.wienerIntegralL2 H g) =ᵐ[P]
      fun ω ↦ ∑ t : I, ∑ a : Fin 2, (c t a * Real.sqrt (2 * m * ζ * T)) *
        (hB.toIsPreBrownianReal.wienerIntegralL2 H (ouSiteKernelLp m M ζ a t.1 H) ω) := by
    rw [show hB.toIsPreBrownianReal.wienerIntegralL2 H g = ∑ t : I, ∑ a : Fin 2,
      (c t a * Real.sqrt (2 * m * ζ * T)) •
        hB.toIsPreBrownianReal.wienerIntegralL2 H (ouSiteKernelLp m M ζ a t.1 H) by
      simp [g, map_sum, map_smul]]
    have ht_sum := lp_coeFn_finsetSum_smul Finset.univ (fun _ : I ↦ (1 : ℝ))
      (fun t : I ↦ ∑ a : Fin 2, (c t a * Real.sqrt (2 * m * ζ * T)) •
        hB.toIsPreBrownianReal.wienerIntegralL2 H (ouSiteKernelLp m M ζ a t.1 H))
    have ha_sum : ∀ᵐ ω ∂P, ∀ t : I,
        ⇑(∑ a : Fin 2, (c t a * Real.sqrt (2 * m * ζ * T)) •
          hB.toIsPreBrownianReal.wienerIntegralL2 H (ouSiteKernelLp m M ζ a t.1 H)) ω =
        ∑ a : Fin 2, (c t a * Real.sqrt (2 * m * ζ * T)) *
          (hB.toIsPreBrownianReal.wienerIntegralL2 H (ouSiteKernelLp m M ζ a t.1 H) ω) :=
      ae_all_iff.mpr fun t ↦ lp_coeFn_finsetSum_smul Finset.univ
        (fun a ↦ c t a * Real.sqrt (2 * m * ζ * T))
        (fun a ↦ hB.toIsPreBrownianReal.wienerIntegralL2 H (ouSiteKernelLp m M ζ a t.1 H))
    filter_upwards [ht_sum, ha_sum] with ω h1 h2
    simp only [one_smul, one_mul] at h1; rw [h1]; exact Finset.sum_congr rfl fun t _ ↦ h2 t
  have hae_L : L ∘ Y =ᵐ[P] ⇑(hB.toIsPreBrownianReal.wienerIntegralL2 H g) := by
    filter_upwards [hae_coord, hae_g] with ω hω_c hω_g
    simp only [Function.comp_apply, Y, hL_eq, hω_c, hω_g]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  refine ⟨0, ‖g‖₊ ^ 2, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hY_aemeas,
    Measure.map_congr hae_L, (hB.toIsPreBrownianReal.hasLaw_wienerIntegralL2 H g).map_eq]

private noncomputable def sitePathLim (m M ζ T : ℝ) (I : Finset ℝ≥0) (f : ℝ≥0 → ℝ)
    (t : I) (a : Fin 2) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ Real.sqrt (2 * m * ζ * T) * ((if a = 0 then 0 else f t.1) +
    ∑ k ∈ Finset.range (n + 1), ((t.1 : ℝ) / ((n : ℝ) + 1)) *
      (((-siteBlockA m M ζ * NormedSpace.exp
        (-((t.1 : ℝ) - (k : ℝ) * (t.1 : ℝ) / ((n : ℝ) + 1)) • siteBlockA m M ζ)) a 1) *
        f (((k : ℝ) * (t.1 : ℝ) / ((n : ℝ) + 1)).toNNReal)))) atTop

private lemma measurable_sitePathLim (m M ζ T : ℝ) (I : Finset ℝ≥0) :
    Measurable (sitePathLim m M ζ T I) := by
  refine measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun a ↦
    Measurable.liminf fun n ↦ measurable_const.mul (Measurable.add ?_
      (Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul (measurable_const.mul (measurable_pi_apply _))))
  split_ifs <;> [exact measurable_const; exact measurable_pi_apply t.1]

private lemma iIndepFun_ouSitePath_finset {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    (I : Finset ℝ≥0) : iIndepFun (fun j ω (t : I) (a : Fin 2) ↦
      ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t.1 a) P := by
  refine (hind.comp (fun j ↦ sitePathLim (m j) (M j) (ζ j) (T j) I)
    (fun j ↦ measurable_sitePathLim _ _ _ _ _)).congr fun j ↦ ?_
  filter_upwards [(hW j).cont] with ω hω; ext t a
  have hcont : Continuous fun s : ℝ ↦
      ((-siteBlockA (m j) (M j) (ζ j) *
        NormedSpace.exp (-((t.1 : ℝ) - s) • siteBlockA (m j) (M j) (ζ j))) a 1) *
        W j s.toNNReal ω :=
    ((continuous_apply 1).comp ((continuous_apply a).comp (continuous_const.matrix_mul
      ((Matrix.continuous_exp_smul _).comp (continuous_const.sub continuous_id).neg)))).mul
      (hω.comp continuous_real_toNNReal)
  exact ((tendsto_leftRiemannSum_normed hcont t.1).const_add
    (if a = 0 then (0 : ℝ) else W j t.1 ω)).const_mul (Real.sqrt (2 * m j * ζ j * T j))
    |>.liminf_eq

/-- Joint `IsGaussianProcess` law of `ouDuhamelProcess m M ζ T W 0` under independent
Brownian channels `W`. -/
theorem isGaussianProcess_ouDuhamelProcess {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (hind : iIndepFun (fun j ω t ↦ W j t ω) P) :
    IsGaussianProcess (ouDuhamelProcess m M ζ T W 0) P where
  hasGaussianLaw I := by
    have := hind.isProbabilityMeasure
    have hcomp : ∀ j : Fin N, HasGaussianLaw (fun ω (t : I) (a : Fin 2) ↦
        ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t.1 a) P :=
      fun j ↦ hasGaussianLaw_ouSitePath_finset (hW j) (m j) (M j) (ζ j) (T j) I
    have hjoint := (iIndepFun_ouSitePath_finset m M ζ T hW hind I).hasGaussianLaw hcomp
    let L : (Fin N → I → Fin 2 → ℝ) →L[ℝ] (I → PhaseSpace N) :=
      { toFun g t := ofPosMom (fun j ↦ g j t 0) (fun j ↦ g j t 1)
        map_add' g₁ g₂ := by ext t x; cases x <;> simp [ofPosMom_apply]
        map_smul' c g := by ext t x; cases x <;> simp [ofPosMom_apply]
        cont := continuous_pi fun t ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun x ↦ by
          simp_rw [ofPosMom_ofLp]
          cases x with
          | inl j => simpa only [Sum.elim_inl, Function.comp_def] using
              (continuous_apply 0).comp ((continuous_apply t).comp (continuous_apply j))
          | inr j => simpa only [Sum.elim_inr, Function.comp_def] using
              (continuous_apply 1).comp ((continuous_apply t).comp (continuous_apply j))) }
    rw [show (fun ω ↦ I.restrict (ouDuhamelProcess m M ζ T W 0 · ω)) = L ∘ (fun ω j (t : I) a ↦
        ouSitePath (m j) (M j) (ζ j) (T j) (fun s ↦ W j s ω) t.1 a) by
      ext ω t x; simp [L, ouDuhamelProcess_apply]]
    exact hjoint.map L

/-- Marginal Gaussian law of `ouDuhamelProcess m M ζ T W 0 t`. -/
theorem hasGaussianLaw_ouDuhamelProcess {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m M ζ T : Fin N → ℝ) {W : Fin N → ℝ≥0 → Ω → ℝ}
    (hW : ∀ j, IsBrownianReal (W j) P) (hind : iIndepFun (fun j ω t ↦ W j t ω) P)
    (t : ℝ≥0) : HasGaussianLaw (ouDuhamelProcess m M ζ T W 0 t) P :=
  (isGaussianProcess_ouDuhamelProcess m M ζ T hW hind).hasGaussianLaw_eval t

end PathwiseDuhamelOU

end

end Papers.arxiv_2309_03328
