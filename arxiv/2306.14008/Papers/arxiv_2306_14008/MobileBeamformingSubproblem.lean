module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhan Thanh Nguyen, Van-Dinh Nguyen, Hieu
   Van Nguyen, Qingqing Wu, Antti Tolli, Symeon Chatzinotas, Markku Juntti, "Fairness
   Enhancement of UAV Systems with Hybrid Active-Passive RIS", arXiv:2306.14008 (v1),
   https://arxiv.org/abs/2306.14008. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_14008.ProblemFormulation
public import Papers.arxiv_2306_14008.SystemModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mobile-UAV TDMA Scheduling LP Relaxation and Closed-Form Beamforming

Formalization of Sections IV-A and IV-B (`\label{prob_scheduling}`, lines 557–638 of
`arXiv:2306.14008v1`) from Nhan Thanh
Nguyen, Van-Dinh Nguyen, Hieu Van Nguyen, Qingqing Wu, Antti Tolli, Symeon Chatzinotas, and
Markku Juntti, *"Fairness Enhancement of UAV Systems with Hybrid Active-Passive RIS"*:

1. **Section IV-A — UE Scheduling LP Relaxation**: feasibility predicate
   `IsMobileSchedApproxFeasible`, convexity `convex_mobileSchedApproxFeasible`, and binary
   relaxation soundness `mobileSched_relaxation_sound`.
2. **Section IV-B — Closed-Form MRT Beamforming and Active-RIS-Constrained Power Allocation**:
   maximum-ratio transmission beamformer `mrtBeamformer` (`norm_sq_mrtBeamformer`,
   `norm_sq_mrtBeamformer_le`, `mrtBeamformer_optimal`), repaired slot transmit power
   `optimalSlotPower` (`optimalSlotPower_nonneg`, `optimalSlotPower_le_pMaxUav`,
   `optimalSlotPower_risPower_le`, `optimalSlotPower_isGreatest`), joint rate maximization
   `mrtBeamformer_optimalSlotPower_maximizes_rate`, and literal formula counterexample
   `literalSlotPower_infeasible_counterexample`.

## Main declarations

- `Papers.arxiv_2306_14008.IsMobileSchedApproxFeasible`,
  `Papers.arxiv_2306_14008.convex_mobileSchedApproxFeasible`,
  `Papers.arxiv_2306_14008.mobileSched_relaxation_sound`,
  `Papers.arxiv_2306_14008.mobileSched_binary_contradiction_witness`.
- `Papers.arxiv_2306_14008.mrtBeamformer`,
  `Papers.arxiv_2306_14008.norm_sq_mrtBeamformer`,
  `Papers.arxiv_2306_14008.mrtBeamformer_optimal`,
  `Papers.arxiv_2306_14008.optimalSlotPower`,
  `Papers.arxiv_2306_14008.optimalSlotPower_risPower_le`,
  `Papers.arxiv_2306_14008.optimalSlotPower_isGreatest`,
  `Papers.arxiv_2306_14008.mrtBeamformer_optimalSlotPower_maximizes_rate`,
  `Papers.arxiv_2306_14008.literalSlotPower`,
  `Papers.arxiv_2306_14008.literalSlotPower_infeasible_counterexample`.

## Source correspondence

Corresponds to Section IV-A and Section IV-B of `main.tex`
(`arXiv:2306.14008v1`).

## Formalization Notes

1. **Contradictory binary constraint `\label{cons_scheduling_3p}` inside LP relaxation
   `\label{prob_scheduling}` (lines 558–563 of `arXiv:2306.14008v1`)**:
   Line 558 relaxes `b_k[t] \in \{0, 1\}` to `b_k[t] \in [0, 1]`, yet line 562 still prints
   `\eqref{cons_scheduling_3p}` (`b_k[t] \in \{0, 1\}`) inside the subject-to list alongside
   `0 \le b_k[t] \le 1` (`mobileSched_binary_contradiction_witness`); `IsMobileSchedApproxFeasible`
   drops `\eqref{cons_scheduling_3p}` to formalize the continuous LP relaxation.
2. **Omitted `|α_n[t]|^2` factor in `\label{eq_p_sol}` (line 594 of `arXiv:2306.14008v1`)**:
   Line 594 omits `|\alpha_n[t]|^2` in the denominator of `p^\star[t]`, violating the active RIS
   power constraint when `|\alpha_n[t]| > 1` (`literalSlotPower_infeasible_counterexample`).
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2306_14008

/-! ### 1. Section IV-A: UE Scheduling LP Relaxation -/

section SchedulingSubproblem

/-- Feasibility predicate for the continuous UE scheduling LP relaxation with given trajectory,
beamformers, RIS coefficients, and target
minimum average rate `τ`. -/
def IsMobileSchedApproxFeasible (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (τ : ℝ) : Prop :=
  (∀ t k, 0 ≤ dec.sched t k ∧ dec.sched t k ≤ 1) ∧
    (∀ t, ∑ k, dec.sched t k ≤ 1) ∧ (∀ k, τ ≤ mobileAvgRate net dec k)

theorem isMobileSchedApproxFeasible_def (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (τ : ℝ) :
    IsMobileSchedApproxFeasible net dec τ =
      ((∀ t k, 0 ≤ dec.sched t k ∧ dec.sched t k ≤ 1) ∧
        (∀ t, ∑ k, dec.sched t k ≤ 1) ∧ (∀ k, τ ≤ mobileAvgRate net dec k)) := rfl

@[simp, grind =]
theorem isMobileSchedApproxFeasible_iff (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (τ : ℝ) :
    IsMobileSchedApproxFeasible net dec τ ↔
      (∀ t k, 0 ≤ dec.sched t k ∧ dec.sched t k ≤ 1) ∧
        (∀ t, ∑ k, dec.sched t k ≤ 1) ∧ (∀ k, τ ≤ mobileAvgRate net dec k) := Iff.rfl

private lemma mobileSlotRate_with_sched (net : MobileNetwork) (b : Fin net.T → Fin net.K → ℝ)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (α : Fin net.T → Fin net.N → ℂ) (t : Fin net.T) (k : Fin net.K) :
    mobileSlotRate net ⟨b, v, w, α⟩ t k = mobileSlotRate net ⟨0, v, w, α⟩ t k := by
  rw [mobileSlotRate_def, mobileSlotRate_def, mobileSlotSinr_def, mobileSlotSinr_def,
    mobileNoiseVar_def, mobileNoiseVar_def]

/-- Convexity of the relaxed UE scheduling constraint set in `b` for fixed `(v, w, α, τ)`. -/
theorem convex_mobileSchedApproxFeasible (net : MobileNetwork)
    (v : Fin net.T → EuclideanSpace ℝ (Fin 3)) (w : Fin net.T → EuclideanSpace ℂ (Fin net.Nt))
    (α : Fin net.T → Fin net.N → ℂ) (τ : ℝ) :
    Convex ℝ { b : Fin net.T → Fin net.K → ℝ |
      IsMobileSchedApproxFeasible net ⟨b, v, w, α⟩ τ } := by
  refine fun b₁ hb₁ b₂ hb₂ c₁ c₂ hc₁ hc₂ hsum ↦ ?_
  rw [Set.mem_ofPred_eq, isMobileSchedApproxFeasible_iff] at hb₁ hb₂ ⊢
  rcases hb₁ with ⟨hBox₁, hSum₁, hRate₁⟩; rcases hb₂ with ⟨hBox₂, hSum₂, hRate₂⟩
  refine ⟨fun t k ↦ ⟨add_nonneg (mul_nonneg hc₁ (hBox₁ t k).1) (mul_nonneg hc₂ (hBox₂ t k).1),
    ?_⟩, fun t ↦ ?_, fun k ↦ ?_⟩
  · calc c₁ * b₁ t k + c₂ * b₂ t k ≤ c₁ * 1 + c₂ * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hBox₁ t k).2 hc₁)
          (mul_le_mul_of_nonneg_left (hBox₂ t k).2 hc₂)
      _ = 1 := by rw [mul_one, mul_one, hsum]
  · calc ∑ k, (c₁ * b₁ t k + c₂ * b₂ t k) = c₁ * ∑ k, b₁ t k + c₂ * ∑ k, b₂ t k := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ c₁ * 1 + c₂ * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (hSum₁ t) hc₁) (mul_le_mul_of_nonneg_left (hSum₂ t) hc₂)
      _ = 1 := by linarith
  · have hlin : mobileAvgRate net ⟨c₁ • b₁ + c₂ • b₂, v, w, α⟩ k =
        c₁ * mobileAvgRate net ⟨b₁, v, w, α⟩ k + c₂ * mobileAvgRate net ⟨b₂, v, w, α⟩ k := by
      simp only [mobileAvgRate_def, mobileSlotRate_with_sched, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hlin]; have hτ : τ = c₁ * τ + c₂ * τ := by rw [← add_mul, hsum, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hRate₁ k) hc₁, mul_le_mul_of_nonneg_left (hRate₂ k) hc₂]

/-- Relaxation soundness: every binary-feasible mobile-UAV decision achieving minimum average
rate at least `τ` satisfies both `IsMobileSchedApproxFeasible` and `IsMobileRelaxedFeasible`. -/
theorem mobileSched_relaxation_sound (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (τ : ℝ)
    (hFeas : IsMobileFeasible net dec) (hRate : ∀ k, τ ≤ mobileAvgRate net dec k) :
    IsMobileSchedApproxFeasible net dec τ ∧ IsMobileRelaxedFeasible net dec := by
  have hRel := mobileFeasible_implies_relaxed net dec hFeas
  exact ⟨⟨hRel.2.2.2.1, hRel.2.2.2.2.1, hRate⟩, hRel⟩

/-- Fractional scheduling witness showing that the continuous LP relaxation
`IsMobileSchedApproxFeasible` (`main.tex:558`) admits time-sharing schedules (`b 0 0 = 1/2`)
excluded by the binary constraint `\eqref{cons_scheduling_3p}` inadvertently retained in
`\eqref{prob_scheduling}` (`main.tex:562`). -/
theorem mobileSched_binary_contradiction_witness :
    ∃ (net : MobileNetwork) (dec : MobileDecision net.K net.N net.Nt net.T),
      IsMobileWellPosed net ∧ IsMobileSchedApproxFeasible net dec 0 ∧
      ¬ (∀ t k, dec.sched t k = 0 ∨ dec.sched t k = 1) := by
  let net : MobileNetwork :=
    { K := 1, N := 1, Nt := 1, T := 1, activeSet := ∅, risLoc := !₂[0, 0, 2],
      ueLoc := fun _ ↦ !₂[0, 0, 0], g0 := fun _ _ ↦ 0, G1 := fun _ ↦ 0, g2 := fun _ ↦ 0,
      zeta0 := 1, eps0 := 2, eps1 := 2, eps2 := 2,
      pMaxUav := 1, pMaxRis := 1, aMax := 1, sigmaU2 := 1, sigmaR2 := 0, dMax := 1 }
  let dec : MobileDecision 1 1 1 1 :=
    { sched := fun _ _ ↦ 1 / 2, uavTraj := fun _ ↦ !₂[0, 0, 1],
      beamformer := fun _ ↦ 0, risCoeff := fun _ _ ↦ 0 }
  refine ⟨net, dec, ?_, ?_, ?_⟩
  · exact ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, fun _ h ↦ by
        have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [net] at h2⟩
  · refine ⟨fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ by simp [dec]; norm_num, fun _ ↦ ?_⟩
    simp only [mobileAvgRate_def, mobileSlotRate_def, mobileSlotSinr_def, dec, net]
    norm_num
  · intro hBin
    rcases hBin 0 0 with h0 | h1
    · norm_num [dec] at h0
    · norm_num [dec] at h1

end SchedulingSubproblem

/-! ### 2. Section IV-B: Closed-Form UAV Beamforming and Power Allocation -/

section BeamformingAndPowerSubproblem

/-- Maximum-ratio transmission (MRT) UAV beamforming vector
`w[t]⋆ = sqrt(p[t]) * h_k[t] / ‖h_k[t]‖`, defaulting to `0` when `h = 0`. -/
noncomputable def mrtBeamformer {Nt : ℕ} (p : ℝ) (h : EuclideanSpace ℂ (Fin Nt)) :
    EuclideanSpace ℂ (Fin Nt) :=
  if h = 0 then 0 else ((Real.sqrt p / ‖h‖ : ℝ) : ℂ) • h

theorem mrtBeamformer_def {Nt : ℕ} (p : ℝ) (h : EuclideanSpace ℂ (Fin Nt)) :
    mrtBeamformer p h = if h = 0 then 0 else ((Real.sqrt p / ‖h‖ : ℝ) : ℂ) • h := rfl

@[simp, grind =]
theorem mrtBeamformer_apply {Nt : ℕ} (p : ℝ) (h : EuclideanSpace ℂ (Fin Nt)) (j : Fin Nt) :
    mrtBeamformer p h j = if h = 0 then 0 else ((Real.sqrt p / ‖h‖ : ℝ) : ℂ) * h j := by
  rw [mrtBeamformer_def]; split_ifs <;> simp

/-- Squared norm identity `‖mrtBeamformer p h‖ ^ 2 = p` for `0 ≤ p` and nonzero channel `h`. -/
theorem norm_sq_mrtBeamformer {Nt : ℕ} {p : ℝ} (hp : 0 ≤ p)
    {h : EuclideanSpace ℂ (Fin Nt)} (hh : h ≠ 0) : ‖mrtBeamformer p h‖ ^ 2 = p := by
  rw [mrtBeamformer_def]; split_ifs with h0
  · exact absurd h0 hh
  · rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg p) (norm_nonneg h)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hh), Real.sq_sqrt hp]

/-- Squared norm upper bound `‖mrtBeamformer p h‖ ^ 2 ≤ p` for any `0 ≤ p` and `h`. -/
theorem norm_sq_mrtBeamformer_le {Nt : ℕ} {p : ℝ} (hp : 0 ≤ p) (h : EuclideanSpace ℂ (Fin Nt)) :
    ‖mrtBeamformer p h‖ ^ 2 ≤ p := by
  by_cases hh : h = 0
  · subst hh; simp [mrtBeamformer_def, hp]
  · exact (norm_sq_mrtBeamformer hp hh).le

/-- Cauchy-Schwarz optimality of `mrtBeamformer`: among all `w` with `‖w‖ ^ 2 ≤ p` (`0 ≤ p`),
`mrtBeamformer p h` maximizes `‖⟪h, w⟫_ℂ‖ ^ 2` and achieves `p * ‖h‖ ^ 2` when `h ≠ 0`. -/
theorem mrtBeamformer_optimal {Nt : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (h w : EuclideanSpace ℂ (Fin Nt)) (hw : ‖w‖ ^ 2 ≤ p) :
    ‖⟪h, w⟫_ℂ‖ ^ 2 ≤ ‖⟪h, mrtBeamformer p h⟫_ℂ‖ ^ 2 ∧
      (h ≠ 0 → ‖⟪h, mrtBeamformer p h⟫_ℂ‖ ^ 2 = p * ‖h‖ ^ 2) := by
  have hach : ‖⟪h, mrtBeamformer p h⟫_ℂ‖ ^ 2 = p * ‖h‖ ^ 2 := by
    by_cases hh : h = 0
    · subst hh; simp [mrtBeamformer_def]
    · have hnorm : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
      have hinner : ⟪h, mrtBeamformer p h⟫_ℂ = ((Real.sqrt p * ‖h‖ : ℝ) : ℂ) := by
        rw [mrtBeamformer_def, ite_eq_right (fun h0 ↦ absurd h0 hh), inner_smul_right,
          inner_self_eq_norm_sq_to_K]
        change Complex.ofReal (Real.sqrt p / ‖h‖) * (Complex.ofReal ‖h‖) ^ 2 =
          Complex.ofReal (Real.sqrt p * ‖h‖)
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, sq, ← mul_assoc, div_mul_cancel₀ _ hnorm]
      rw [hinner, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg p)
        (norm_nonneg h)), mul_pow, Real.sq_sqrt hp]
  refine ⟨?_, fun _ ↦ hach⟩; rw [hach]
  have hcs : ‖⟪h, w⟫_ℂ‖ ≤ ‖h‖ * ‖w‖ := norm_inner_le_norm h w
  have hsq : ‖⟪h, w⟫_ℂ‖ ^ 2 ≤ (‖h‖ * ‖w‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg ⟪h, w⟫_ℂ, mul_nonneg (norm_nonneg h) (norm_nonneg w)]) hcs
  have heq : (‖h‖ * ‖w‖) ^ 2 = ‖w‖ ^ 2 * ‖h‖ ^ 2 := by ring
  linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg ‖h‖)]

/-- Repaired optimal slot transmit power `p⋆[t]` subject to both the UAV
power budget `pMaxUav` and the active RIS power budget `pMaxRis`. -/
noncomputable def optimalSlotPower (net : MobileNetwork) (t : Fin net.T)
    (v_t : EuclideanSpace ℝ (Fin 3)) (α_t : Fin net.N → ℂ) : ℝ :=
  let den := ∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 *
    ∑ j, ‖uavRisChannel net.zeta0 net.eps1 v_t net.risLoc (net.G1 t) n j‖ ^ 2
  let rem := net.pMaxRis - ∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 * net.sigmaR2
  if den = 0 then net.pMaxUav else min net.pMaxUav (rem / den)

/-- Definitional equality for `optimalSlotPower`. -/
theorem optimalSlotPower_def (net : MobileNetwork) (t : Fin net.T)
    (v_t : EuclideanSpace ℝ (Fin 3)) (α_t : Fin net.N → ℂ) :
    optimalSlotPower net t v_t α_t =
      let den := ∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 *
        ∑ j, ‖uavRisChannel net.zeta0 net.eps1 v_t net.risLoc (net.G1 t) n j‖ ^ 2
      let rem := net.pMaxRis - ∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 * net.sigmaR2
      if den = 0 then net.pMaxUav else min net.pMaxUav (rem / den) := rfl

private lemma slotRisPower_linear_eq (net : MobileNetwork) (t : Fin net.T)
    (v_t : EuclideanSpace ℝ (Fin 3)) (α_t : Fin net.N → ℂ) (p : ℝ) :
    ∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 * (net.sigmaR2 +
        (∑ j, ‖uavRisChannel net.zeta0 net.eps1 v_t net.risLoc (net.G1 t) n j‖ ^ 2) * p) =
      (∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 * net.sigmaR2) + (∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 *
        ∑ j, ‖uavRisChannel net.zeta0 net.eps1 v_t net.risLoc (net.G1 t) n j‖ ^ 2) * p := by
  have hterm : ∀ n ∈ net.activeSet, ‖α_t n‖ ^ 2 * (net.sigmaR2 +
      (∑ j, ‖uavRisChannel net.zeta0 net.eps1 v_t net.risLoc (net.G1 t) n j‖ ^ 2) * p) =
      ‖α_t n‖ ^ 2 * net.sigmaR2 + (‖α_t n‖ ^ 2 *
        ∑ j, ‖uavRisChannel net.zeta0 net.eps1 v_t net.risLoc (net.G1 t) n j‖ ^ 2) * p :=
    fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]; nth_rw 2 [← Finset.sum_mul]

/-- Nonnegativity of `optimalSlotPower` when `0 ≤ net.pMaxUav` and the active RIS thermal
noise floor does not exceed `net.pMaxRis`. -/
theorem optimalSlotPower_nonneg (net : MobileNetwork) (t : Fin net.T)
    (v_t : EuclideanSpace ℝ (Fin 3)) (α_t : Fin net.N → ℂ) (hpUav : 0 ≤ net.pMaxUav)
    (hrem : ∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 * net.sigmaR2 ≤ net.pMaxRis) :
    0 ≤ optimalSlotPower net t v_t α_t := by
  rw [optimalSlotPower_def]; dsimp only; split_ifs
  · exact hpUav
  · exact le_min hpUav (div_nonneg (sub_nonneg.mpr hrem) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- UAV transmit power budget bound `optimalSlotPower net t v_t α_t ≤ net.pMaxUav`. -/
theorem optimalSlotPower_le_pMaxUav (net : MobileNetwork) (t : Fin net.T)
    (v_t : EuclideanSpace ℝ (Fin 3)) (α_t : Fin net.N → ℂ) :
    optimalSlotPower net t v_t α_t ≤ net.pMaxUav := by
  rw [optimalSlotPower_def]; dsimp only; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma optimalSlotPower_risPower_le_of_le (net : MobileNetwork) (t : Fin net.T)
    (v_t : EuclideanSpace ℝ (Fin 3)) (α_t : Fin net.N → ℂ) {p : ℝ}
    (hp : p ≤ optimalSlotPower net t v_t α_t)
    (hrem : ∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 * net.sigmaR2 ≤ net.pMaxRis) :
    ∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 * (net.sigmaR2 +
      (∑ j, ‖uavRisChannel net.zeta0 net.eps1 v_t net.risLoc (net.G1 t) n j‖ ^ 2) * p) ≤
      net.pMaxRis := by
  rw [slotRisPower_linear_eq]
  set den := ∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 *
    ∑ j, ‖uavRisChannel net.zeta0 net.eps1 v_t net.risLoc (net.G1 t) n j‖ ^ 2
  have hden_nonneg : 0 ≤ den := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  by_cases hden : den = 0
  · rw [hden, zero_mul, add_zero]; exact hrem
  · have hden_pos : 0 < den := lt_of_le_of_ne hden_nonneg (Ne.symm hden)
    have hp_div : p ≤ (net.pMaxRis - ∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 * net.sigmaR2) / den := by
      have hp' := hp; rw [optimalSlotPower_def] at hp'; dsimp only at hp'; split_ifs at hp' with h0
      · exact absurd h0 hden
      · exact hp'.trans (min_le_right _ _)
    linarith [(le_div_iff₀' hden_pos).mp hp_div]

/-- Active RIS power budget bound: `optimalSlotPower net t v_t α_t` satisfies the slot active RIS
power constraint `≤ net.pMaxRis`. -/
theorem optimalSlotPower_risPower_le (net : MobileNetwork) (t : Fin net.T)
    (v_t : EuclideanSpace ℝ (Fin 3)) (α_t : Fin net.N → ℂ)
    (hrem : ∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 * net.sigmaR2 ≤ net.pMaxRis) :
    ∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 * (net.sigmaR2 +
      (∑ j, ‖uavRisChannel net.zeta0 net.eps1 v_t net.risLoc (net.G1 t) n j‖ ^ 2) *
        optimalSlotPower net t v_t α_t) ≤ net.pMaxRis :=
  optimalSlotPower_risPower_le_of_le net t v_t α_t le_rfl hrem

/-- Optimality (greatest feasible power): every slot transmit power `p` satisfying
`p ≤ net.pMaxUav` and the active RIS power constraint satisfies
`p ≤ optimalSlotPower net t v_t α_t`. -/
theorem optimalSlotPower_isGreatest (net : MobileNetwork) (t : Fin net.T)
    (v_t : EuclideanSpace ℝ (Fin 3)) (α_t : Fin net.N → ℂ) {p : ℝ} (hpUav : p ≤ net.pMaxUav)
    (hRis : ∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 * (net.sigmaR2 +
      (∑ j, ‖uavRisChannel net.zeta0 net.eps1 v_t net.risLoc (net.G1 t) n j‖ ^ 2) * p) ≤
      net.pMaxRis) :
    p ≤ optimalSlotPower net t v_t α_t := by
  rw [slotRisPower_linear_eq] at hRis
  rw [optimalSlotPower_def]; dsimp only; split_ifs with hden
  · exact hpUav
  · have hden_pos : 0 < ∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 *
        ∑ j, ‖uavRisChannel net.zeta0 net.eps1 v_t net.risLoc (net.G1 t) n j‖ ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (Ne.symm hden)
    exact le_min hpUav ((le_div_iff₀' hden_pos).mpr (by linarith))

/-- Joint optimality of MRT beamforming and `optimalSlotPower` for subproblem
`\label{problem_power}`: replacing slot `t`'s beamformer
by `mrtBeamformer (optimalSlotPower net t (dec.uavTraj t) (dec.risCoeff t)) h_k` preserves
UAV and active RIS power feasibility and maximizes `mobileSlotRate net · t k`. -/
theorem mrtBeamformer_optimalSlotPower_maximizes_rate (net : MobileNetwork)
    (dec : MobileDecision net.K net.N net.Nt net.T) (hU : 0 < net.sigmaU2)
    (hR : 0 ≤ net.sigmaR2) (hpUav : 0 ≤ net.pMaxUav) (t : Fin net.T) (k : Fin net.K)
    (hwUav : ‖dec.beamformer t‖ ^ 2 ≤ net.pMaxUav)
    (hwRis : mobileSlotRisPower net dec t ≤ net.pMaxRis) :
    let h_k := effectiveChannel
      (directChannel net.zeta0 net.eps0 (dec.uavTraj t) (net.ueLoc k) (net.g0 t k))
      (uavRisChannel net.zeta0 net.eps1 (dec.uavTraj t) net.risLoc (net.G1 t))
      (risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k)) (dec.risCoeff t)
    let pStar := optimalSlotPower net t (dec.uavTraj t) (dec.risCoeff t)
    let decStar : MobileDecision net.K net.N net.Nt net.T :=
      { dec with beamformer := fun s ↦ if s = t then mrtBeamformer pStar h_k else dec.beamformer s }
    ‖decStar.beamformer t‖ ^ 2 ≤ net.pMaxUav ∧ mobileSlotRisPower net decStar t ≤ net.pMaxRis ∧
      mobileSlotRate net dec t k ≤ mobileSlotRate net decStar t k := by
  intro h_k pStar decStar
  have hrem : ∑ n ∈ net.activeSet, ‖dec.risCoeff t n‖ ^ 2 * net.sigmaR2 ≤ net.pMaxRis := by
    have hle : ∑ n ∈ net.activeSet, ‖dec.risCoeff t n‖ ^ 2 * net.sigmaR2 ≤
        mobileSlotRisPower net dec t := by
      rw [mobileSlotRisPower_def]
      exact Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (sq_nonneg _))) (sq_nonneg _)
    exact hle.trans hwRis
  have hpStar : 0 ≤ pStar :=
    optimalSlotPower_nonneg net t (dec.uavTraj t) (dec.risCoeff t) hpUav hrem
  have hwt : decStar.beamformer t = mrtBeamformer pStar h_k := by simp [decStar]
  have hwStar_le : ‖decStar.beamformer t‖ ^ 2 ≤ pStar := by
    rw [hwt]; exact norm_sq_mrtBeamformer_le hpStar h_k
  have hp_le : ‖dec.beamformer t‖ ^ 2 ≤ pStar :=
    optimalSlotPower_isGreatest net t (dec.uavTraj t) (dec.risCoeff t) hwUav
      (by simpa only [mobileSlotRisPower_def] using hwRis)
  refine ⟨hwStar_le.trans (optimalSlotPower_le_pMaxUav net t (dec.uavTraj t) (dec.risCoeff t)),
    ?_, ?_⟩
  · rw [mobileSlotRisPower_def]
    exact optimalSlotPower_risPower_le_of_le net t (dec.uavTraj t) (dec.risCoeff t) hwStar_le hrem
  · have hInner : ‖⟪h_k, dec.beamformer t⟫_ℂ‖ ^ 2 ≤ ‖⟪h_k, decStar.beamformer t⟫_ℂ‖ ^ 2 := by
      rw [hwt]; exact (mrtBeamformer_optimal hpStar h_k (dec.beamformer t) hp_le).1
    have hNoise : mobileNoiseVar net decStar t k = mobileNoiseVar net dec t k := by
      rw [mobileNoiseVar_def, mobileNoiseVar_def]
    have hNoise_pos : 0 < mobileNoiseVar net dec t k := mobileNoiseVar_pos net dec hU hR t k
    have hSinr : mobileSlotSinr net dec t k ≤ mobileSlotSinr net decStar t k := by
      rw [mobileSlotSinr_def, mobileSlotSinr_def, hNoise]
      exact div_le_div_of_nonneg_right hInner hNoise_pos.le
    rw [mobileSlotRate_def, mobileSlotRate_def]
    have hpos₁ : 0 < 1 + mobileSlotSinr net dec t k := by
      rw [mobileSlotSinr_def]
      linarith [div_nonneg (sq_nonneg ‖⟪h_k, dec.beamformer t⟫_ℂ‖) hNoise_pos.le]
    exact Real.log_le_log hpos₁ (by linarith)

/-- Literal slot power formula printed in `\label{eq_p_sol}` (line 594 of
`arXiv:2306.14008v1`), which omits `|α_n[t]|^2` in the denominator sum over `n ∈ activeSet`. -/
noncomputable def literalSlotPower (net : MobileNetwork) (t : Fin net.T)
    (v_t : EuclideanSpace ℝ (Fin 3)) (α_t : Fin net.N → ℂ) : ℝ :=
  let den := ∑ n ∈ net.activeSet,
    ∑ j, ‖uavRisChannel net.zeta0 net.eps1 v_t net.risLoc (net.G1 t) n j‖ ^ 2
  let rem := net.pMaxRis - ∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 * net.sigmaR2
  if den = 0 then net.pMaxUav else min net.pMaxUav (rem / den)

theorem literalSlotPower_def (net : MobileNetwork) (t : Fin net.T)
    (v_t : EuclideanSpace ℝ (Fin 3)) (α_t : Fin net.N → ℂ) :
    literalSlotPower net t v_t α_t =
      let den := ∑ n ∈ net.activeSet,
        ∑ j, ‖uavRisChannel net.zeta0 net.eps1 v_t net.risLoc (net.G1 t) n j‖ ^ 2
      let rem := net.pMaxRis - ∑ n ∈ net.activeSet, ‖α_t n‖ ^ 2 * net.sigmaR2
      if den = 0 then net.pMaxUav else min net.pMaxUav (rem / den) := rfl

private noncomputable abbrev errataPowerNet : MobileNetwork :=
  ⟨1, 2, 1, 1, {0}, !₂[0, 0, 0], fun _ ↦ !₂[1, 0, 0], fun _ _ ↦ EuclideanSpace.single 0 1,
    fun _ ↦ Matrix.of fun _ _ ↦ 1, fun _ ↦ EuclideanSpace.single 0 1,
    1, 2, 2, 2, 10, 8, 2, 1, 1, 1⟩

private noncomputable abbrev errataPowerDec : MobileDecision 1 2 1 1 :=
  ⟨fun _ _ ↦ 1, fun _ ↦ !₂[0, 0, 1], fun _ ↦ EuclideanSpace.single 0 2,
    fun _ n ↦ if n = 0 then 2 else 1⟩

private lemma errataPower_norm_uav_ris :
    ‖errataPowerDec.uavTraj 0 - errataPowerNet.risLoc‖ = 1 := by
  have hsq : ‖errataPowerDec.uavTraj 0 - errataPowerNet.risLoc‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; norm_num
  nlinarith [norm_nonneg (errataPowerDec.uavTraj 0 - errataPowerNet.risLoc)]

/-- Counterexample demonstrating that `literalSlotPower` (omitting `|α_n[t]|^2` in the
denominator of `\label{eq_p_sol}`) violates the active RIS transmit power constraint on a
well-posed network while `optimalSlotPower` satisfies it with equality. -/
theorem literalSlotPower_infeasible_counterexample :
    ∃ (net : MobileNetwork) (dec : MobileDecision net.K net.N net.Nt net.T) (t : Fin net.T),
      IsMobileWellPosed net ∧ IsMobileSeparated net dec.uavTraj ∧
      (∀ s n, n ∉ net.activeSet → ‖dec.risCoeff s n‖ ≤ 1) ∧
      (∀ s n, n ∈ net.activeSet → ‖dec.risCoeff s n‖ ≤ net.aMax) ∧
      literalSlotPower net t (dec.uavTraj t) (dec.risCoeff t) = 4 ∧
      ‖dec.beamformer t‖ ^ 2 = literalSlotPower net t (dec.uavTraj t) (dec.risCoeff t) ∧
      ‖dec.beamformer t‖ ^ 2 ≤ net.pMaxUav ∧
      net.pMaxRis < mobileSlotRisPower net dec t ∧
      optimalSlotPower net t (dec.uavTraj t) (dec.risCoeff t) = 1 := by
  have hRisUe : ∀ k : Fin 1, errataPowerNet.risLoc ≠ errataPowerNet.ueLoc k := fun k h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h; norm_num at h0
  have hSep : IsMobileSeparated errataPowerNet errataPowerDec.uavTraj :=
    ⟨fun t k h ↦ by have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num at h2,
     fun t h ↦ by have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num at h2,
     hRisUe⟩
  have hLit : literalSlotPower errataPowerNet 0 (errataPowerDec.uavTraj 0)
      (errataPowerDec.risCoeff 0) = 4 := by
    rw [literalSlotPower_def]
    simp only [Finset.sum_singleton, Fin.sum_univ_one, uavRisChannel_apply, Matrix.of_apply,
      mul_one]
    rw [errataPower_norm_uav_ris]; norm_num
  have hOpt : optimalSlotPower errataPowerNet 0 (errataPowerDec.uavTraj 0)
      (errataPowerDec.risCoeff 0) = 1 := by
    rw [optimalSlotPower_def]
    simp only [Finset.sum_singleton, Fin.sum_univ_one, uavRisChannel_apply, Matrix.of_apply,
      mul_one]
    rw [errataPower_norm_uav_ris]; norm_num
  have hBeam : ‖errataPowerDec.beamformer 0‖ ^ 2 = 4 := by simp; norm_num
  have hRis : mobileSlotRisPower errataPowerNet errataPowerDec 0 = 20 := by
    rw [mobileSlotRisPower_def]
    simp only [Finset.sum_singleton, Fin.sum_univ_one, uavRisChannel_apply, Matrix.of_apply,
      mul_one]
    rw [errataPower_norm_uav_ris]; norm_num
  refine ⟨errataPowerNet, errataPowerDec, 0,
    ⟨by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      hRisUe⟩,
    hSep, fun s n hn ↦ by fin_cases s; fin_cases n <;> simp_all,
    fun s n hn ↦ by fin_cases s; fin_cases n <;> simp_all,
    hLit, by rw [hBeam, hLit], by rw [hBeam]; norm_num, by rw [hRis]; norm_num, hOpt⟩

end BeamformingAndPowerSubproblem

end Papers.arxiv_2306_14008

end
