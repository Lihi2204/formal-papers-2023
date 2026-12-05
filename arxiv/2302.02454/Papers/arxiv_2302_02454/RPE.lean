module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongkang Ni, Haoya Li, Lexing Ying, "On
   low-depth algorithms for quantum phase estimation", arXiv:2302.02454,
   https://arxiv.org/abs/2302.02454, DOI: https://doi.org/10.22331/q-2023-11-06-1165. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2302_02454.Angle
public import Papers.arxiv_2302_02454.HadamardTest
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Phase Estimation: Algorithm 1, Lemma 1, and Theorem 1

This module formalizes Section 2 of Ni–Li–Ying (`arXiv:2302.02454`), together with the shared
probabilistic accuracy and runtime complexity bounds used by both Algorithms 1 and 2.

## Main definitions

* `Papers.arxiv_2302_02454.rpePMF`: parameterized output distribution of the iterative pruning
  loop fed with `J + 1` independent Hadamard-test levels (`m` real + `m` imaginary shots each).
* `Papers.arxiv_2302_02454.alpha`: the tolerance parameter `α(δ) = (√3 / 2)(1 - δ) - δ`
  (equation `(1)` of `arXiv:2302.02454`).
* `Papers.arxiv_2302_02454.alg1Levels`, `alg1Samples`, `alg1PMF`, `alg1MaxRuntime`,
  `alg1TotalRuntime`: Algorithm 1 parameters (`J`, `N_s`), output distribution, maximal runtime
  `T_max`, and total runtime `T_total` (Algorithm 1 & equation `(4)`).

## Main results

* `Papers.arxiv_2302_02454.rpePMF_prob_gt`: shared high-probability guarantee for iterative
  phase pruning with arbitrary angular scale `ξ ∈ (0, 1]` and concentration radius `rad > 0`.
* `Papers.arxiv_2302_02454.lemma_1`: Lemma 1 — if `δ < 2√3 - 3`,
  `p₀ > 1 - δ`, and `‖Z_j - ⟨ψ | U^{2^j} | ψ⟩‖ < α(δ)`, then
  `2^j λ₀ ∈ (arg Z_j - π/3, arg Z_j + π/3) mod 2π`.
* `Papers.arxiv_2302_02454.theorem_1`: Theorem 1 — Algorithm 1 achieves
  `ℙ(|θ_J - λ₀|_{2π} < (π/3) ε) > 1 - η` with `T_max = O(ε⁻¹)` and
  `T_total = O(ε⁻¹ (log(η⁻¹) + log log(ε⁻¹)))`.
-/

public section

namespace Papers.arxiv_2302_02454

open Matrix Real Filter
open scoped Topology

section SharedRPE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Output distribution of the `J`-level iterative phase-pruning algorithm using `m` real-part
and `m` imaginary-part Hadamard test shots at each level `j = 0, …, J`. -/
noncomputable def rpePMF (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (J m : ℕ) : PMF ℝ :=
  (Cslib.Probability.PMF.pi fun j : Fin (J + 1) ↦
      hadamardLevelPMF (U ^ (2 ^ (j : ℕ))) ψ hψ m).map
    fun ω ↦ pruningLoop J fun j ↦ hadamardEstimate m (ω j)

/-- Master high-probability accuracy guarantee shared by Theorems 1 and 2 of
`arXiv:2302.02454`. -/
theorem rpePMF_prob_gt (U : unitaryGroup ι ℂ) {ψ ψ₀ : EuclideanSpace ℂ ι}
    {lam₀ ξ rad η : ℝ} {J m : ℕ}
    (hψ : ‖ψ‖ = 1) (hψ₀ : ‖ψ₀‖ = 1)
    (heig : Cslib.Quantum.unitaryEquiv U ψ₀ = Complex.exp (Complex.I * lam₀) • ψ₀)
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hrad : 0 < rad)
    (hball : rad + (1 - overlap ψ ψ₀) ≤ overlap ψ ψ₀ * sin (π * ξ / 3))
    (hp0_pos : 0 < overlap ψ ψ₀)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hm : 4 / rad ^ 2 * (log (4 / η) + log ((J : ℝ) + 1)) ≤ m) :
    1 - η <
      ((rpePMF U ψ hψ J m).toOuterMeasure
        {θ | angleNorm (θ - lam₀) < π * ξ / (3 * (2 : ℝ) ^ J)}).toReal := by
  have hlog_η : 0 < log (4 / η) := log_pos (by rw [one_lt_div hη0]; linarith)
  have hlog_J : 0 ≤ log ((J : ℝ) + 1) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) J])
  have hm_posR : (0 : ℝ) < m := by
    have h1 : 0 < 4 / rad ^ 2 * (log (4 / η) + log ((J : ℝ) + 1)) :=
      mul_pos (div_pos (by norm_num) (sq_pos_of_pos hrad)) (by linarith)
    linarith
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_pos.mp hm_posR)
  have hexp_le : 4 * exp (-((m : ℝ) * rad ^ 2) / 4) ≤ η / ((J : ℝ) + 1) := by
    have hJpos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    have hprod : log (4 / η) + log ((J : ℝ) + 1) = log (4 * ((J : ℝ) + 1) / η) := by
      rw [← log_mul (ne_of_gt (div_pos (by norm_num) hη0)) (ne_of_gt hJpos)]
      congr 1
      ring
    have hm_ineq : log (4 * ((J : ℝ) + 1) / η) ≤ (m : ℝ) * rad ^ 2 / 4 := by
      rw [← hprod]
      have hrad2 : 0 < rad ^ 2 := sq_pos_of_pos hrad
      have hmul := mul_le_mul_of_nonneg_left hm
        (le_of_lt (div_pos hrad2 (by norm_num : (0 : ℝ) < 4)))
      have hsimp : rad ^ 2 / 4 * (4 / rad ^ 2 * (log (4 / η) + log ((J : ℝ) + 1))) =
          log (4 / η) + log ((J : ℝ) + 1) := by field_simp
      rw [hsimp] at hmul
      linarith
    have hneg : -((m : ℝ) * rad ^ 2) / 4 ≤ -log (4 * ((J : ℝ) + 1) / η) := by linarith
    have hexp := exp_le_exp.mpr hneg
    rw [exp_neg, exp_log (div_pos (mul_pos (by norm_num) hJpos) hη0), inv_div] at hexp
    have hmul4 : 4 * (η / (4 * ((J : ℝ) + 1))) = η / ((J : ℝ) + 1) := by field_simp
    linarith
  set P := Cslib.Probability.PMF.pi fun j : Fin (J + 1) ↦
    hadamardLevelPMF (U ^ (2 ^ (j : ℕ))) ψ hψ m
  set B : Fin (J + 1) → Set ((Fin m → Bool) × (Fin m → Bool)) := fun j ↦
    {w | rad ≤ ‖hadamardEstimate m w -
      @inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv (U ^ (2 ^ (j : ℕ))) ψ)‖}
  have hB_lt : ∀ j : Fin (J + 1),
      ((hadamardLevelPMF (U ^ (2 ^ (j : ℕ))) ψ hψ m).toOuterMeasure (B j)).toReal <
        η / ((J : ℝ) + 1) := fun j ↦
    lt_of_lt_of_le (hadamardLevelPMF_prob_ge_lt (U ^ (2 ^ (j : ℕ))) hψ hm1 hrad) hexp_le
  have hunion : (P.toOuterMeasure {ω | ∃ j, ω j ∈ B j}).toReal < η := by
    have h := pi_exists_bad_toReal_lt
      (fun j : Fin (J + 1) ↦ hadamardLevelPMF (U ^ (2 ^ (j : ℕ))) ψ hψ m) B hB_lt
    have hcancel : ((J : ℝ) + 1) * (η / ((J : ℝ) + 1)) = η :=
      mul_div_cancel₀ η (ne_of_gt (by positivity : (0 : ℝ) < (J : ℝ) + 1))
    rwa [hcancel] at h
  set G : Set ℝ := {θ | angleNorm (θ - lam₀) < π * ξ / (3 * (2 : ℝ) ^ J)}
  have hcompl_sub :
      (fun ω : Fin (J + 1) → (Fin m → Bool) × (Fin m → Bool) ↦
          pruningLoop J fun j ↦ hadamardEstimate m (ω j)) ⁻¹' Gᶜ ⊆
        {ω | ∃ j, ω j ∈ B j} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_exists] at hnot
    have hgood : ∀ j : Fin (J + 1),
        angleNorm ((2 : ℝ) ^ (j : ℕ) * lam₀ -
          Complex.arg (hadamardEstimate m (ω j))) < π * ξ / 3 := by
      intro j
      have hlt : ‖hadamardEstimate m (ω j) -
          @inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv (U ^ (2 ^ (j : ℕ))) ψ)‖ < rad :=
        lt_of_not_ge (hnot j)
      have hpert := inner_unitaryPow_sub_overlap_le U hψ hψ₀ heig (2 ^ (j : ℕ))
      have hcast : ((2 ^ (j : ℕ) : ℕ) : ℝ) = (2 : ℝ) ^ (j : ℕ) := by push_cast; rfl
      have htri : ‖hadamardEstimate m (ω j) -
          (overlap ψ ψ₀ : ℂ) * Complex.exp (Complex.I * (((2 : ℝ) ^ (j : ℕ) * lam₀ : ℝ) : ℂ))‖ <
          overlap ψ ψ₀ * sin (π * ξ / 3) := by
        have hmul : Complex.I * (((2 : ℝ) ^ (j : ℕ) * lam₀ : ℝ) : ℂ) =
            Complex.I * (((2 ^ (j : ℕ) : ℕ) : ℝ) : ℂ) * (lam₀ : ℂ) := by
          rw [hcast]; push_cast; ring
        rw [hmul]
        calc
          ‖hadamardEstimate m (ω j) -
              (overlap ψ ψ₀ : ℂ) * Complex.exp (Complex.I * ((2 ^ (j : ℕ) : ℕ) : ℝ) * lam₀)‖
              ≤ ‖hadamardEstimate m (ω j) -
                  @inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv (U ^ (2 ^ (j : ℕ))) ψ)‖ +
                ‖@inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv (U ^ (2 ^ (j : ℕ))) ψ) -
                  (overlap ψ ψ₀ : ℂ) *
                    Complex.exp (Complex.I * ((2 ^ (j : ℕ) : ℕ) : ℝ) * lam₀)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < rad + (1 - overlap ψ ψ₀) := add_lt_add_of_lt_of_le hlt hpert
          _ ≤ overlap ψ ψ₀ * sin (π * ξ / 3) := hball
      exact (ne_zero_and_angleNorm_sub_arg_lt hp0_pos
        (by positivity) (by nlinarith [pi_pos]) htri).2
    have hacc := pruningLoop_accuracy hξ1 hgood
    exact hω hacc
  have hbad_le : ((rpePMF U ψ hψ J m).toOuterMeasure Gᶜ).toReal ≤
      (P.toOuterMeasure {ω | ∃ j, ω j ∈ B j}).toReal := by
    have h1 : (rpePMF U ψ hψ J m).toOuterMeasure Gᶜ ≤
        P.toOuterMeasure {ω | ∃ j, ω j ∈ B j} := by
      rw [rpePMF, PMF.toOuterMeasure_map_apply]
      exact MeasureTheory.measure_mono hcompl_sub
    exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top P _) h1
  have hsum1 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (rpePMF U ψ hψ J m) G
  linarith

/-- Geometric sum identity for total runtime across levels `j = 0, …, J`:
`∑_{j=0}^J N_s · 2^j = N_s · (2^{J+1} - 1)`. -/
theorem rpe_totalRuntime_eq (J N_s : ℕ) :
    (∑ j ∈ Finset.range (J + 1), N_s * 2 ^ j) = N_s * (2 ^ (J + 1) - 1) := by
  rw [← Finset.mul_sum]
  congr 1
  induction J with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    omega

/-- Upper bound `2 ^ ⌈log₂(ξ / ε)⌉ ≤ 2 ξ ε⁻¹` for `0 < ε ≤ ξ`. -/
theorem two_pow_ceil_logb_le {ξ ε : ℝ} (hε : 0 < ε) (hεξ : ε ≤ ξ) :
    ((2 ^ Nat.ceil (logb 2 (ξ / ε)) : ℕ) : ℝ) ≤ 2 * (ξ * ε⁻¹) := by
  have hratio : 1 ≤ ξ / ε := (one_le_div hε).mpr hεξ
  have hlog_nn : 0 ≤ logb 2 (ξ / ε) := logb_nonneg (by norm_num) hratio
  have hceil_lt : (Nat.ceil (logb 2 (ξ / ε)) : ℝ) < logb 2 (ξ / ε) + 1 :=
    Nat.ceil_lt_add_one hlog_nn
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hrpow : (2 : ℝ) ^ (Nat.ceil (logb 2 (ξ / ε)) : ℝ) ≤
      (2 : ℝ) ^ (logb 2 (ξ / ε) + 1) :=
    rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hceil_lt)
  rw [rpow_natCast, rpow_add h2pos, rpow_one,
    rpow_logb h2pos (by norm_num) (lt_of_lt_of_le zero_lt_one hratio)] at hrpow
  push_cast
  have hrew : ξ / ε * 2 = 2 * (ξ * ε⁻¹) := by ring
  linarith

/-- Uniform explicit total-runtime bound shared by Theorems 1 and 2:
for any `rad ∈ (0, 1)`, `ξ ∈ (0, 1]`, `ε ∈ (0, min ξ (1/3)]`, and `η ∈ (0, 1/2]`,
with `J = ⌈log₂(ξ / ε)⌉` and `N_s = 2 ⌈(4 / rad²) (log(4 / η) + log(J + 1))⌉`,
the total circuit depth satisfies
`T_total ≤ 176 · (ξ ε⁻¹ / rad²) · (log(η⁻¹) + log(log(ε⁻¹)))`. -/
theorem rpe_totalRuntime_le {rad ξ ε η : ℝ}
    (hrad0 : 0 < rad) (hrad1 : rad < 1)
    (hξ1 : ξ ≤ 1)
    (hε0 : 0 < ε) (hεξ : ε ≤ ξ) (hε3 : ε ≤ 1 / 3)
    (hη0 : 0 < η) (hη2 : η ≤ 1 / 2) :
    let J := Nat.ceil (logb 2 (ξ / ε))
    let N_s := 2 * Nat.ceil (4 / rad ^ 2 * (log (4 / η) + log ((J : ℝ) + 1)))
    ((∑ j ∈ Finset.range (J + 1), N_s * 2 ^ j : ℕ) : ℝ) ≤
      176 * ((ξ * ε⁻¹ / rad ^ 2) * (log η⁻¹ + log (log ε⁻¹))) := by
  intro J N_s
  have hlog2_gt : (1 / 2 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < log 2 := by linarith
  have hηinv : 2 ≤ η⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hη0]
    linarith
  have hlogη_ge : log 2 ≤ log η⁻¹ := log_le_log (by norm_num) hηinv
  have hεinv : 3 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε0]
    linarith
  have hexp1_lt3 : exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlogε_ge1 : 1 ≤ log ε⁻¹ := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (le_trans (le_of_lt hexp1_lt3) hεinv)
  have hloglog_nn : 0 ≤ log (log ε⁻¹) := log_nonneg hlogε_ge1
  have hratio : 1 ≤ ξ / ε := (one_le_div hε0).mpr hεξ
  have hJ_lt : (J : ℝ) < logb 2 (ξ / ε) + 1 :=
    Nat.ceil_lt_add_one (logb_nonneg (by norm_num) hratio)
  have hlogb_le : logb 2 (ξ / ε) ≤ log ε⁻¹ / log 2 := by
    rw [logb]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog2_pos)
    refine log_le_log (lt_of_lt_of_le zero_lt_one hratio) ?_
    rw [div_eq_mul_inv]
    nlinarith [inv_pos.mpr hε0]
  have hJ1_le : (J : ℝ) + 1 ≤ 4 * log ε⁻¹ := by
    have hdiv_le : log ε⁻¹ / log 2 ≤ 2 * log ε⁻¹ := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    linarith
  have hlogJ1_le : log ((J : ℝ) + 1) ≤ 2 * log η⁻¹ + log (log ε⁻¹) := by
    have h1 : log ((J : ℝ) + 1) ≤ log (4 * log ε⁻¹) :=
      log_le_log (by positivity) hJ1_le
    rw [log_mul (by norm_num) (by linarith)] at h1
    have hlog4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, log_pow]
      ring
    linarith
  have hlog4η : log (4 / η) ≤ 3 * log η⁻¹ := by
    rw [div_eq_mul_inv, log_mul (by norm_num) (ne_of_gt (inv_pos.mpr hη0))]
    have hlog4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, log_pow]
      ring
    linarith
  have hsum_logs : log (4 / η) + log ((J : ℝ) + 1) ≤ 5 * (log η⁻¹ + log (log ε⁻¹)) := by
    linarith
  have hrad2_pos : 0 < rad ^ 2 := sq_pos_of_pos hrad0
  have hrad2_lt1 : rad ^ 2 < 1 := by nlinarith
  have hinner_nn : 0 ≤ 4 / rad ^ 2 * (log (4 / η) + log ((J : ℝ) + 1)) := by
    have h1 : 0 < log (4 / η) := log_pos (by rw [one_lt_div hη0]; linarith)
    have h2 : 0 ≤ log ((J : ℝ) + 1) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) J])
    positivity
  have hm_lt : (Nat.ceil (4 / rad ^ 2 * (log (4 / η) + log ((J : ℝ) + 1))) : ℝ) ≤
      22 / rad ^ 2 * (log η⁻¹ + log (log ε⁻¹)) := by
    have hc := Nat.ceil_lt_add_one hinner_nn
    have h4_bound : 4 / rad ^ 2 * (log (4 / η) + log ((J : ℝ) + 1)) ≤
        20 / rad ^ 2 * (log η⁻¹ + log (log ε⁻¹)) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_logs
        (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 4) hrad2_pos))
      have hring : 4 / rad ^ 2 * (5 * (log η⁻¹ + log (log ε⁻¹))) =
          20 / rad ^ 2 * (log η⁻¹ + log (log ε⁻¹)) := by ring
      linarith
    have h1_bound : (1 : ℝ) ≤ 2 / rad ^ 2 * (log η⁻¹ + log (log ε⁻¹)) := by
      have h1 : (1 : ℝ) ≤ 2 * (log η⁻¹ + log (log ε⁻¹)) := by linarith
      have h2 : (1 : ℝ) ≤ 1 / rad ^ 2 := (one_le_div hrad2_pos).mpr (le_of_lt hrad2_lt1)
      have h3 : 2 / rad ^ 2 * (log η⁻¹ + log (log ε⁻¹)) =
          (1 / rad ^ 2) * (2 * (log η⁻¹ + log (log ε⁻¹))) := by ring
      rw [h3]
      nlinarith [h1, h2]
    have hsum22 : 20 / rad ^ 2 * (log η⁻¹ + log (log ε⁻¹)) +
        2 / rad ^ 2 * (log η⁻¹ + log (log ε⁻¹)) =
        22 / rad ^ 2 * (log η⁻¹ + log (log ε⁻¹)) := by ring
    linarith
  have hNs_le : (N_s : ℝ) ≤ 44 / rad ^ 2 * (log η⁻¹ + log (log ε⁻¹)) := by
    dsimp only [N_s]
    push_cast
    have h44 : 2 * (22 / rad ^ 2 * (log η⁻¹ + log (log ε⁻¹))) =
        44 / rad ^ 2 * (log η⁻¹ + log (log ε⁻¹)) := by ring
    linarith
  have h2J := two_pow_ceil_logb_le hε0 hεξ
  have hgeom : ((∑ j ∈ Finset.range (J + 1), N_s * 2 ^ j : ℕ) : ℝ) ≤
      (N_s : ℝ) * (2 * ((2 ^ J : ℕ) : ℝ)) := by
    rw [rpe_totalRuntime_eq]
    have hsub : ((2 ^ (J + 1) - 1 : ℕ) : ℝ) ≤ (2 ^ (J + 1) : ℕ) := by
      exact_mod_cast Nat.sub_le (2 ^ (J + 1)) 1
    calc
      ((N_s * (2 ^ (J + 1) - 1) : ℕ) : ℝ) = (N_s : ℝ) * ((2 ^ (J + 1) - 1 : ℕ) : ℝ) := by
        push_cast; rfl
      _ ≤ (N_s : ℝ) * ((2 ^ (J + 1) : ℕ) : ℝ) := by gcongr
      _ = (N_s : ℝ) * (2 * ((2 ^ J : ℕ) : ℝ)) := by
        push_cast [pow_succ]; ring
  have h2J_bound : 2 * ((2 ^ J : ℕ) : ℝ) ≤ 4 * (ξ * ε⁻¹) := by linarith
  have hL_nn : 0 ≤ log η⁻¹ + log (log ε⁻¹) := by linarith
  calc
    ((∑ j ∈ Finset.range (J + 1), N_s * 2 ^ j : ℕ) : ℝ)
        ≤ (N_s : ℝ) * (2 * ((2 ^ J : ℕ) : ℝ)) := hgeom
    _ ≤ (44 / rad ^ 2 * (log η⁻¹ + log (log ε⁻¹))) * (4 * (ξ * ε⁻¹)) :=
          mul_le_mul hNs_le h2J_bound (by positivity)
            (mul_nonneg (by positivity) hL_nn)
    _ = 176 * ((ξ * ε⁻¹ / rad ^ 2) * (log η⁻¹ + log (log ε⁻¹))) := by ring

end SharedRPE

section Section2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Tolerance parameter `α(δ) = (√3 / 2)(1 - δ) - δ` from equation `(1)` of
`arXiv:2302.02454`. -/
noncomputable def alpha (δ : ℝ) : ℝ :=
  Real.sqrt 3 / 2 * (1 - δ) - δ

/-- `α(δ) > 0` if and only if `δ < 2√3 - 3` (Lemma 1 of `arXiv:2302.02454`). -/
theorem alpha_pos_iff {δ : ℝ} : 0 < alpha δ ↔ δ < 2 * Real.sqrt 3 - 3 := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 3 + 2 := by positivity
  unfold alpha
  constructor
  · intro h
    have h1 : (Real.sqrt 3 + 2) * δ < Real.sqrt 3 := by linarith
    have h2 : (Real.sqrt 3 + 2) * (2 * Real.sqrt 3 - 3) = Real.sqrt 3 := by nlinarith
    nlinarith [h1, h2, hpos]
  · intro h
    have h2 : (Real.sqrt 3 + 2) * (2 * Real.sqrt 3 - 3) = Real.sqrt 3 := by nlinarith
    have h1 : (Real.sqrt 3 + 2) * δ < Real.sqrt 3 := by nlinarith [h2, hpos]
    linarith

/-- Whenever `0 ≤ δ`, `α(δ) < 1`. -/
theorem alpha_lt_one {δ : ℝ} (hδ0 : 0 ≤ δ) : alpha δ < 1 := by
  have hsqrt3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  unfold alpha
  nlinarith

/-- Threshold equivalence `δ < 2√3 - 3 ↔ 1 - δ > 4 - 2√3` (Theorem 1 of `arXiv:2302.02454`). -/
theorem four_sub_two_sqrt_three_lt_one_sub {δ : ℝ} (hδ : δ < 2 * Real.sqrt 3 - 3) :
    4 - 2 * Real.sqrt 3 < 1 - δ := by
  linarith

/-- **Lemma 1** (`\label{lem:1}`, `arXiv:2302.02454`):
Suppose `δ < 2√3 - 3` and `α(δ) = (√3 / 2)(1 - δ) - δ > 0`. If `|ψ⟩` satisfies `p₀ > 1 - δ`
and `|Z_j - ⟨ψ | U^{2^j} | ψ⟩| < α(δ)`, then `Z_j ≠ 0` and
`2^j λ₀ ∈ (arg Z_j - π/3, arg Z_j + π/3) mod 2π`. -/
theorem lemma_1 (U : unitaryGroup ι ℂ) {ψ ψ₀ : EuclideanSpace ℂ ι} {lam₀ δ : ℝ}
    (hδ : δ < 2 * Real.sqrt 3 - 3)
    (hψ : ‖ψ‖ = 1) (hψ₀ : ‖ψ₀‖ = 1)
    (heig : Cslib.Quantum.unitaryEquiv U ψ₀ = Complex.exp (Complex.I * lam₀) • ψ₀)
    (hp0 : 1 - δ < overlap ψ ψ₀)
    (j : ℕ) {Z : ℂ}
    (hZ : ‖Z - @inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv (U ^ (2 ^ j)) ψ)‖ < alpha δ) :
    Z ≠ 0 ∧ angleNorm ((2 : ℝ) ^ j * lam₀ - Complex.arg Z) < π / 3 := by
  have h1δ_pos : 0 < 1 - δ := by
    have hsqrt3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hp0_pos : 0 < overlap ψ ψ₀ := lt_trans h1δ_pos hp0
  have hpert := inner_unitaryPow_sub_overlap_le U hψ hψ₀ heig (2 ^ j)
  have hcast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
  have hsin : sin (π / 3) = Real.sqrt 3 / 2 := sin_pi_div_three
  have hball : ‖Z - (overlap ψ ψ₀ : ℂ) * Complex.exp (Complex.I * (((2 : ℝ) ^ j * lam₀ : ℝ) : ℂ))‖ <
      overlap ψ ψ₀ * sin (π / 3) := by
    have hmul : Complex.I * (((2 : ℝ) ^ j * lam₀ : ℝ) : ℂ) =
        Complex.I * (((2 ^ j : ℕ) : ℝ) : ℂ) * (lam₀ : ℂ) := by
      rw [hcast]; push_cast; ring
    rw [hmul, hsin]
    calc
      ‖Z - (overlap ψ ψ₀ : ℂ) * Complex.exp (Complex.I * ((2 ^ j : ℕ) : ℝ) * lam₀)‖
          ≤ ‖Z - @inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv (U ^ (2 ^ j)) ψ)‖ +
            ‖@inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv (U ^ (2 ^ j)) ψ) -
              (overlap ψ ψ₀ : ℂ) * Complex.exp (Complex.I * ((2 ^ j : ℕ) : ℝ) * lam₀)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < alpha δ + (1 - overlap ψ ψ₀) := add_lt_add_of_lt_of_le hZ hpert
      _ < Real.sqrt 3 / 2 * (1 - δ) := by unfold alpha; linarith
      _ < overlap ψ ψ₀ * (Real.sqrt 3 / 2) := by
            nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
  exact ne_zero_and_angleNorm_sub_arg_lt hp0_pos (by positivity) (by linarith [pi_pos]) hball

/-- Open-interval modulo-`2π` form of Lemma 1 (equation `(3)`):
there exists `k : ℤ` such that `2^j λ₀ - 2π k ∈ (arg Z_j - π/3, arg Z_j + π/3)`. -/
theorem lemma_1_mem_Ioo_mod (U : unitaryGroup ι ℂ) {ψ ψ₀ : EuclideanSpace ℂ ι} {lam₀ δ : ℝ}
    (hδ : δ < 2 * Real.sqrt 3 - 3)
    (hψ : ‖ψ‖ = 1) (hψ₀ : ‖ψ₀‖ = 1)
    (heig : Cslib.Quantum.unitaryEquiv U ψ₀ = Complex.exp (Complex.I * lam₀) • ψ₀)
    (hp0 : 1 - δ < overlap ψ ψ₀)
    (j : ℕ) {Z : ℂ}
    (hZ : ‖Z - @inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv (U ^ (2 ^ j)) ψ)‖ < alpha δ) :
    ∃ k : ℤ,
      (2 : ℝ) ^ j * lam₀ - 2 * π * k ∈ Set.Ioo (Complex.arg Z - π / 3) (Complex.arg Z + π / 3) :=
  angleNorm_sub_lt_iff_mem_Ioo_mod.mp (lemma_1 U hδ hψ hψ₀ heig hp0 j hZ).2

/-- Eigenbasis formulation of Lemma 1 for a unitary `U` with orthonormal eigenbasis `{b m}`
and eigenphases `lam m`. -/
theorem lemma_1_eigenbasis (U : unitaryGroup ι ℂ)
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam : ι → ℝ)
    (heig : ∀ m, Cslib.Quantum.unitaryEquiv U (b m) = Complex.exp (Complex.I * lam m) • b m)
    {ψ : EuclideanSpace ℂ ι} {δ : ℝ} (m₀ : ι)
    (hδ : δ < 2 * Real.sqrt 3 - 3) (hψ : ‖ψ‖ = 1)
    (hp0 : 1 - δ < overlap ψ (b m₀)) (j : ℕ) {Z : ℂ}
    (hZ : ‖Z - @inner ℂ _ _ ψ (Cslib.Quantum.unitaryEquiv (U ^ (2 ^ j)) ψ)‖ < alpha δ) :
    Z ≠ 0 ∧ angleNorm ((2 : ℝ) ^ j * lam m₀ - Complex.arg Z) < π / 3 :=
  lemma_1 U hδ hψ (b.orthonormal.1 m₀) (heig m₀) hp0 j hZ

/-- Number of dyadic levels `J = ⌈log₂(ε⁻¹)⌉` in Algorithm 1 (`arXiv:2302.02454`, line 170). -/
noncomputable def alg1Levels (ε : ℝ) : ℕ :=
  Nat.ceil (logb 2 (1 / ε))

/-- Number of real-part (and imaginary-part) Hadamard test shots `N_s / 2` per level in
Algorithm 1 (equation `(4)`). -/
noncomputable def alg1HalfSamples (ε η δ : ℝ) : ℕ :=
  Nat.ceil (4 / alpha δ ^ 2 * (log (4 / η) + log ((alg1Levels ε : ℝ) + 1)))

/-- Total Hadamard test shots `N_s` per level in Algorithm 1 (equation `(4)`). -/
noncomputable def alg1Samples (ε η δ : ℝ) : ℕ :=
  2 * alg1HalfSamples ε η δ

/-- Output distribution of Algorithm 1 (`\label{alg:pruning}`, `arXiv:2302.02454`). -/
noncomputable def alg1PMF (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (ε η δ : ℝ) : PMF ℝ :=
  rpePMF U ψ hψ (alg1Levels ε) (alg1HalfSamples ε η δ)

/-- Maximal circuit runtime `T_max = max_{0 ≤ j ≤ J} 2^j = 2^J` of Algorithm 1. -/
noncomputable def alg1MaxRuntime (ε : ℝ) : ℕ :=
  2 ^ alg1Levels ε

/-- Total runtime (cost) `T_total = ∑_{j=0}^J N_s · 2^j` of Algorithm 1. -/
noncomputable def alg1TotalRuntime (ε η δ : ℝ) : ℕ :=
  ∑ j ∈ Finset.range (alg1Levels ε + 1), alg1Samples ε η δ * 2 ^ j

/-- Probability guarantee of **Theorem 1** (`\label{thm:1}`, `arXiv:2302.02454`):
for `δ < 2√3 - 3`, `p₀ > 1 - δ`, `ε > 0`, and `η ∈ (0, 1]`, Algorithm 1 outputs `θ_J` with
`ℙ(|θ_J - λ₀|_{2π} < (π/3) ε) > 1 - η`. -/
theorem theorem_1_prob (U : unitaryGroup ι ℂ) {ψ ψ₀ : EuclideanSpace ℂ ι}
    {lam₀ δ ε η : ℝ}
    (hδ : δ < 2 * Real.sqrt 3 - 3)
    (hψ : ‖ψ‖ = 1) (hψ₀ : ‖ψ₀‖ = 1)
    (heig : Cslib.Quantum.unitaryEquiv U ψ₀ = Complex.exp (Complex.I * lam₀) • ψ₀)
    (hp0 : 1 - δ < overlap ψ ψ₀)
    (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    1 - η <
      ((alg1PMF U ψ hψ ε η δ).toOuterMeasure {θ | angleNorm (θ - lam₀) < π / 3 * ε}).toReal := by
  have h1δ_pos : 0 < 1 - δ := by
    have hsqrt3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hp0_pos : 0 < overlap ψ ψ₀ := lt_trans h1δ_pos hp0
  have hα_pos : 0 < alpha δ := alpha_pos_iff.mpr hδ
  have hball : alpha δ + (1 - overlap ψ ψ₀) ≤ overlap ψ ψ₀ * sin (π * 1 / 3) := by
    rw [mul_one, sin_pi_div_three]
    unfold alpha
    nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
  have hm : 4 / alpha δ ^ 2 * (log (4 / η) + log ((alg1Levels ε : ℝ) + 1)) ≤
      alg1HalfSamples ε η δ := Nat.le_ceil _
  have hmain := rpePMF_prob_gt U hψ hψ₀ heig zero_lt_one le_rfl hα_pos hball hp0_pos hη0 hη1 hm
  have hJ_le : π * 1 / (3 * (2 : ℝ) ^ alg1Levels ε) ≤ π / 3 * ε := by
    have hpow : 1 / ε ≤ (2 : ℝ) ^ alg1Levels ε := by
      by_cases hε1 : ε ≤ 1
      · have hle : logb 2 (1 / ε) ≤ alg1Levels ε := Nat.le_ceil _
        have h2 := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
        rw [rpow_natCast, rpow_logb (by norm_num) (by norm_num) (div_pos one_pos hε)] at h2
        exact h2
      · push Not at hε1
        have hlt : 1 / ε < 1 := (div_lt_one hε).mpr hε1
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ alg1Levels ε := one_le_pow₀ (by norm_num)
        linarith
    rw [mul_one, div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (2 : ℝ) ^ alg1Levels ε)]
    have hmul : 1 ≤ ε * (2 : ℝ) ^ alg1Levels ε := by
      have := (div_le_iff₀ hε).mp hpow
      linarith
    nlinarith [pi_pos]
  have hsub :
      {θ : ℝ | angleNorm (θ - lam₀) < π * 1 / (3 * (2 : ℝ) ^ alg1Levels ε)} ⊆
        {θ : ℝ | angleNorm (θ - lam₀) < π / 3 * ε} :=
    fun _ hθ ↦ lt_of_lt_of_le hθ hJ_le
  have hmono :
      ((alg1PMF U ψ hψ ε η δ).toOuterMeasure
        {θ | angleNorm (θ - lam₀) < π * 1 / (3 * (2 : ℝ) ^ alg1Levels ε)}).toReal ≤
      ((alg1PMF U ψ hψ ε η δ).toOuterMeasure
        {θ | angleNorm (θ - lam₀) < π / 3 * ε}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)
  exact lt_of_lt_of_le hmain hmono

/-- Maximal runtime bound of **Theorem 1**: `T_max ≤ 2 ε⁻¹` for `0 < ε ≤ 1`. -/
theorem theorem_1_maxRuntime {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (alg1MaxRuntime ε : ℝ) ≤ 2 * ε⁻¹ := by
  simpa [alg1MaxRuntime, alg1Levels] using two_pow_ceil_logb_le (ξ := 1) hε0 hε1

/-- Total runtime bound of **Theorem 1** (explicit constant in terms of `α(δ)`):
for `0 < δ < 2√3 - 3`, `0 < ε ≤ 1/3`, and `0 < η ≤ 1/2`,
`T_total ≤ (176 / α(δ)²) · ε⁻¹ (log(η⁻¹) + log(log(ε⁻¹)))`. -/
theorem theorem_1_totalRuntime {δ ε η : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 2 * Real.sqrt 3 - 3)
    (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hη0 : 0 < η) (hη2 : η ≤ 1 / 2) :
    (alg1TotalRuntime ε η δ : ℝ) ≤
      (176 / alpha δ ^ 2) * (ε⁻¹ * (log η⁻¹ + log (log ε⁻¹))) := by
  have h := rpe_totalRuntime_le (rad := alpha δ) (ξ := 1)
    (alpha_pos_iff.mpr hδ) (alpha_lt_one hδ0) le_rfl hε0 (by linarith) hε3 hη0 hη2
  have heq : 176 * ((1 * ε⁻¹ / alpha δ ^ 2) * (log η⁻¹ + log (log ε⁻¹))) =
      (176 / alpha δ ^ 2) * (ε⁻¹ * (log η⁻¹ + log (log ε⁻¹))) := by ring
  simpa only [alg1TotalRuntime, alg1Samples, alg1HalfSamples, alg1Levels, heq] using h

/-- Asymptotic `O(ε⁻¹)` maximal runtime of Algorithm 1 as `ε → 0⁺` (Theorem 1, eq. `(5)`). -/
theorem theorem_1_maxRuntime_isBigO :
    (fun ε : ℝ ↦ (alg1MaxRuntime ε : ℝ)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε ⟨hε0, hε1⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hε0))]
  exact theorem_1_maxRuntime hε0 (le_of_lt hε1)

/-- Asymptotic `O(ε⁻¹ (log(η⁻¹) + log log(ε⁻¹)))` total runtime of Algorithm 1 as
`(ε, η) → (0⁺, 0⁺)` for fixed `δ ∈ [0, 2√3 - 3)` (Theorem 1, eq. `(5)`). -/
theorem theorem_1_totalRuntime_isBigO {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 2 * Real.sqrt 3 - 3) :
    (fun p : ℝ × ℝ ↦ (alg1TotalRuntime p.1 p.2 δ : ℝ)) =O[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)]
      (fun p : ℝ × ℝ ↦ p.1⁻¹ * (log p.2⁻¹ + log (log p.1⁻¹))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨176 / alpha δ ^ 2, ?_⟩
  have hmem : Set.Ioo (0 : ℝ) (1 / 3) ×ˢ Set.Ioo (0 : ℝ) (1 / 2) ∈
      𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) :=
    Filter.prod_mem_prod (Ioo_mem_nhdsGT (by norm_num)) (Ioo_mem_nhdsGT (by norm_num))
  filter_upwards [hmem] with ⟨ε, η⟩ ⟨⟨hε0, hε3⟩, ⟨hη0, hη2⟩⟩
  have hlogη : 0 < log η⁻¹ := log_pos (by rw [one_lt_inv₀ hη0]; linarith)
  have hexp1 : exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlogε : 1 ≤ log ε⁻¹ := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) (le_trans (le_of_lt hexp1) (by
      rw [le_inv_comm₀ (by norm_num) hε0]; linarith))
  have hloglog : 0 ≤ log (log ε⁻¹) := log_nonneg hlogε
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hε0)) (by linarith))]
  exact theorem_1_totalRuntime hδ0 hδ hε0 (le_of_lt hε3) hη0 (le_of_lt hη2)

/-- **Theorem 1** (`\label{thm:1}`, `arXiv:2302.02454`):
Combined statement of the accuracy probability guarantee and the maximal/total runtime bounds
for Algorithm 1 under `δ < 2√3 - 3` and `p₀ > 1 - δ > 4 - 2√3`. -/
theorem theorem_1 (U : unitaryGroup ι ℂ) {ψ ψ₀ : EuclideanSpace ℂ ι} {lam₀ δ : ℝ}
    (hδ : δ < 2 * Real.sqrt 3 - 3)
    (hψ : ‖ψ‖ = 1) (hψ₀ : ‖ψ₀‖ = 1)
    (heig : Cslib.Quantum.unitaryEquiv U ψ₀ = Complex.exp (Complex.I * lam₀) • ψ₀)
    (hp0 : 1 - δ < overlap ψ ψ₀) :
    4 - 2 * Real.sqrt 3 < overlap ψ ψ₀ ∧
      (∀ {ε η : ℝ}, 0 < ε → 0 < η → η ≤ 1 →
        1 - η <
          ((alg1PMF U ψ hψ ε η δ).toOuterMeasure
            {θ | angleNorm (θ - lam₀) < π / 3 * ε}).toReal) ∧
      ((fun ε : ℝ ↦ (alg1MaxRuntime ε : ℝ)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε⁻¹)) ∧
      ((fun p : ℝ × ℝ ↦ (alg1TotalRuntime p.1 p.2 δ : ℝ)) =O[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)]
        (fun p : ℝ × ℝ ↦ p.1⁻¹ * (log p.2⁻¹ + log (log p.1⁻¹)))) := by
  have hδ0 : 0 ≤ δ := by linarith [overlap_le_one hψ hψ₀]
  exact ⟨lt_trans (four_sub_two_sqrt_three_lt_one_sub hδ) hp0,
    fun hε hη0 hη1 ↦ theorem_1_prob U hδ hψ hψ₀ heig hp0 hε hη0 hη1,
    theorem_1_maxRuntime_isBigO,
    theorem_1_totalRuntime_isBigO hδ0 hδ⟩

end Section2

end Papers.arxiv_2302_02454
