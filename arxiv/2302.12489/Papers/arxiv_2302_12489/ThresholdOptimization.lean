module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Ramesh Srivatsa, Chandra R. Murthy,
   "Channel State Information Based User Censoring in Irregular Repetition Slotted Aloha",
   arXiv:2302.12489 (v1), https://arxiv.org/abs/2302.12489. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12489.DensityEvolution

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Censor Threshold Optimization and High-Threshold Monotonicity

Formalization in Lean under standard Lean axioms of the optimal CSI censor threshold `g(L, L_tgt)`
(Section III-A), active-load regulation, high-threshold PLR and inflection-load monotonicity,
global zero-PLR and constant-throughput operation in the single-user capture regime, and formal
counterexamples to the unconditioned high-load claims at line 348 and lines 418--419 of
`arXiv:2302.12489v1`.

## Main declarations

* `Papers.«arxiv-2302.12489».optimalCensorThreshold`,
  `Papers.«arxiv-2302.12489».targetActiveLoad`,
  `Papers.«arxiv-2302.12489».targetActivePLR`,
  `Papers.«arxiv-2302.12489».targetThroughput`,
  `Papers.«arxiv-2302.12489».asymptoticActiveLoad_optimalCensorThreshold_eq_min`: optimal censor
  threshold `g(L, L_tgt)` and active-load regulation `L_a = min L L_tgt * exp (-ρ₀⁻¹ * γ_th)`.
* `Papers.«arxiv-2302.12489».asymptoticActivePLR_mono_nu_above`,
  `Papers.«arxiv-2302.12489».activeInflectionLoad_antitone_nu_above`,
  `Papers.«arxiv-2302.12489».asymptoticActivePLR_optimalCensorThreshold_eq_zero_of_le_inv_avgRep`,
  `Papers.«arxiv-2302.12489».asymptoticThroughput_optimalCensorThreshold_eq_of_le_inv_avgRep`:
  high-threshold PLR monotonicity, inflection-load antitonicity, and global zero-active-PLR /
  constant-throughput guarantees.
* `Papers.«arxiv-2302.12489».erratum_optimalCensorThreshold_plr_counterexample`,
  `Papers.«arxiv-2302.12489».erratum_highThreshold_throughput_counterexample`: machine-checked
  counterexamples showing that for `1 < γ_th`, increasing `ν` above `ρ₀⁻¹ * γ_th` at fixed active
  load strictly degrades multi-user capture, allowing `PLR_a > PLR_{a,tgt}` for `L > L_tgt` even
  when `L_tgt < L^*`.

## Source correspondence

From `UserCSISelfCensoringIRSAArxiv.tex`
(`arXiv:2302.12489v1`):

* Section III-A ("Choice of Threshold", Eqs. (11)--(13), lines 319--349):
  `optimalCensorThreshold`, `targetActiveLoad`, `targetActivePLR`, `targetThroughput`,
  `asymptoticActiveLoad_optimalCensorThreshold_ge`,
  `asymptoticThroughput_optimalCensorThreshold_eq_of_le_inv_avgRep`.

## Formalization notes

In Section III-A (line 348) and Section IV (lines 418--419) of `arXiv:2302.12489v1`, it is
claimed that for `ν ≥ ρ₀⁻¹ * γ_th` throughput remains constant with respect to `L_a` and that for
every `L_tgt < L^*`, `ν = g(L, L_tgt)` achieves `PLR_a ≤ PLR_{a,tgt}` at all loads `L`. Whenever
`1 < γ_th`, however, multi-user capture probabilities `θ_r(ν)` (`r ≥ 2`) strictly decrease with
`ν` above `ρ₀⁻¹ * γ_th` (`multiUserTheta_strictly_decreases_above_threshold`), causing `PLR_a` to
increase and `L_a^*(ν)` to decrease as `L` increases above `L_tgt`. Both claims are refuted on
`truncatedSolitonDist` at `ρ₀ = 2, γ_th = 2` (`erratum_optimalCensorThreshold_plr_counterexample`
and `erratum_highThreshold_throughput_counterexample`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators Topology

namespace Papers.arxiv_2302_12489

/-! ### Optimal censor threshold `g(L, L_tgt)` and active-load regulation (Section III-A) -/

/-- Optimal CSI censor threshold function
`g(L, L_{\mathrm{tgt}}) = \rho_0^{-1}\gamma_{\mathrm{th}}` for `L < L_{\mathrm{tgt}}` and
`\log(L / L_{\mathrm{tgt}}) + \rho_0^{-1}\gamma_{\mathrm{th}}` for `L \ge L_{\mathrm{tgt}}`. -/
noncomputable def optimalCensorThreshold (ρ₀ γ_th L_tgt L : ℝ) : ℝ :=
  if L < L_tgt then ρ₀⁻¹ * γ_th else Real.log (L / L_tgt) + ρ₀⁻¹ * γ_th

/-- Definitional unfolding of `optimalCensorThreshold`. -/
theorem optimalCensorThreshold_def (ρ₀ γ_th L_tgt L : ℝ) :
    optimalCensorThreshold ρ₀ γ_th L_tgt L =
      if L < L_tgt then ρ₀⁻¹ * γ_th else Real.log (L / L_tgt) + ρ₀⁻¹ * γ_th := rfl

/-- Below the target load (`L < L_{\mathrm{tgt}}`),
`g(L, L_{\mathrm{tgt}}) = \rho_0^{-1}\gamma_{\mathrm{th}}`. -/
theorem optimalCensorThreshold_lt (ρ₀ γ_th : ℝ) {L_tgt L : ℝ} (hL : L < L_tgt) :
    optimalCensorThreshold ρ₀ γ_th L_tgt L = ρ₀⁻¹ * γ_th :=
  ite_eq_left hL

/-- At or above the target load (`L_{\mathrm{tgt}} \le L`),
`g(L, L_{\mathrm{tgt}}) = \log(L / L_{\mathrm{tgt}}) + \rho_0^{-1}\gamma_{\mathrm{th}}`. -/
theorem optimalCensorThreshold_ge (ρ₀ γ_th : ℝ) {L_tgt L : ℝ} (hL : L_tgt ≤ L) :
    optimalCensorThreshold ρ₀ γ_th L_tgt L = Real.log (L / L_tgt) + ρ₀⁻¹ * γ_th :=
  ite_eq_right (not_lt.mpr hL)

/-- For all `0 < L_{\mathrm{tgt}}` and `L \in \mathbb{R}`, the optimal censor threshold satisfies
`\rho_0^{-1}\gamma_{\mathrm{th}} \le g(L, L_{\mathrm{tgt}})`. -/
theorem rho_inv_mul_le_optimalCensorThreshold (ρ₀ γ_th : ℝ) {L_tgt : ℝ}
    (hLtgt : 0 < L_tgt) (L : ℝ) :
    ρ₀⁻¹ * γ_th ≤ optimalCensorThreshold ρ₀ γ_th L_tgt L := by
  by_cases hlt : L < L_tgt
  · rw [optimalCensorThreshold_lt ρ₀ γ_th hlt]
  · have hge : L_tgt ≤ L := not_lt.mp hlt
    rw [optimalCensorThreshold_ge ρ₀ γ_th hge]
    have hlog : 0 ≤ Real.log (L / L_tgt) := Real.log_nonneg ((one_le_div hLtgt).mpr hge)
    linarith

/-- Nonnegativity of `optimalCensorThreshold` for `0 < \rho_0`, `0 \le \gamma_{\mathrm{th}}`,
`0 < L_{\mathrm{tgt}}`, and `L \in \mathbb{R}`. -/
theorem optimalCensorThreshold_nonneg {ρ₀ γ_th L_tgt : ℝ}
    (hρ : 0 < ρ₀) (hγ : 0 ≤ γ_th) (hLtgt : 0 < L_tgt) (L : ℝ) :
    0 ≤ optimalCensorThreshold ρ₀ γ_th L_tgt L :=
  (mul_nonneg (inv_nonneg.mpr hρ.le) hγ).trans
    (rho_inv_mul_le_optimalCensorThreshold ρ₀ γ_th hLtgt L)

/-- Monotonicity of `L \mapsto g(L, L_{\mathrm{tgt}})` on `(0, \infty)` for
`0 < L_{\mathrm{tgt}}`. -/
theorem optimalCensorThreshold_mono_load (ρ₀ γ_th : ℝ) {L_tgt L₁ L₂ : ℝ}
    (hLtgt : 0 < L_tgt) (hL₁ : 0 < L₁) (hL : L₁ ≤ L₂) :
    optimalCensorThreshold ρ₀ γ_th L_tgt L₁ ≤ optimalCensorThreshold ρ₀ γ_th L_tgt L₂ := by
  by_cases h1 : L₁ < L_tgt
  · rw [optimalCensorThreshold_lt ρ₀ γ_th h1]
    exact rho_inv_mul_le_optimalCensorThreshold ρ₀ γ_th hLtgt L₂
  · have h1ge : L_tgt ≤ L₁ := not_lt.mp h1
    have h2ge : L_tgt ≤ L₂ := h1ge.trans hL
    rw [optimalCensorThreshold_ge ρ₀ γ_th h1ge, optimalCensorThreshold_ge ρ₀ γ_th h2ge]
    have hlog : Real.log (L₁ / L_tgt) ≤ Real.log (L₂ / L_tgt) :=
      Real.log_le_log (div_pos hL₁ hLtgt) (div_le_div_of_nonneg_right hL hLtgt.le)
    linarith

/-- Target active load
`L_{a,\mathrm{tgt}} = L_{\mathrm{tgt}} \exp(-\rho_0^{-1}\gamma_{\mathrm{th}})`
at threshold `\nu = \rho_0^{-1}\gamma_{\mathrm{th}}`. -/
noncomputable def targetActiveLoad (ρ₀ γ_th L_tgt : ℝ) : ℝ :=
  asymptoticActiveLoad (ρ₀⁻¹ * γ_th) L_tgt

/-- Definitional unfolding of `targetActiveLoad`. -/
theorem targetActiveLoad_def (ρ₀ γ_th L_tgt : ℝ) :
    targetActiveLoad ρ₀ γ_th L_tgt = L_tgt * Real.exp (-(ρ₀⁻¹ * γ_th)) := rfl

/-- Target active packet loss rate `\mathsf{PLR}_{a,\mathrm{tgt}}` achieved at `L_{\mathrm{tgt}}`
under `\nu = \rho_0^{-1}\gamma_{\mathrm{th}}`. -/
noncomputable def targetActivePLR (D : DegreeDistribution) (ρ₀ γ_th L_tgt : ℝ) : ℝ :=
  asymptoticActivePLR D ρ₀ γ_th (ρ₀⁻¹ * γ_th) (targetActiveLoad ρ₀ γ_th L_tgt)

/-- Definitional unfolding of `targetActivePLR`. -/
theorem targetActivePLR_def (D : DegreeDistribution) (ρ₀ γ_th L_tgt : ℝ) :
    targetActivePLR D ρ₀ γ_th L_tgt =
      asymptoticActivePLR D ρ₀ γ_th (ρ₀⁻¹ * γ_th) (targetActiveLoad ρ₀ γ_th L_tgt) := rfl

/-- Target asymptotic throughput `\mathcal{T}_{\mathrm{tgt}}` at `L_{\mathrm{tgt}}`
under `\nu = \rho_0^{-1}\gamma_{\mathrm{th}}`. -/
noncomputable def targetThroughput (D : DegreeDistribution) (ρ₀ γ_th L_tgt : ℝ) : ℝ :=
  asymptoticThroughput D ρ₀ γ_th (ρ₀⁻¹ * γ_th) L_tgt

/-- Definitional unfolding of `targetThroughput`. -/
theorem targetThroughput_def (D : DegreeDistribution) (ρ₀ γ_th L_tgt : ℝ) :
    targetThroughput D ρ₀ γ_th L_tgt = asymptoticThroughput D ρ₀ γ_th (ρ₀⁻¹ * γ_th) L_tgt := rfl

/-- Asymptotic throughput viewed as a function of active load `L_a` at threshold `\nu`:
`\mathcal{T}_a(\nu, L_a) = L_a (1 - \mathsf{PLR}_a(\nu, L_a))`. -/
noncomputable def asymptoticThroughputOfActiveLoad (D : DegreeDistribution)
    (ρ₀ γ_th ν L_a : ℝ) : ℝ :=
  L_a * (1 - asymptoticActivePLR D ρ₀ γ_th ν L_a)

/-- Definitional unfolding of `asymptoticThroughputOfActiveLoad`. -/
theorem asymptoticThroughputOfActiveLoad_def (D : DegreeDistribution) (ρ₀ γ_th ν L_a : ℝ) :
    asymptoticThroughputOfActiveLoad D ρ₀ γ_th ν L_a =
      L_a * (1 - asymptoticActivePLR D ρ₀ γ_th ν L_a) := rfl

/-- Expressing `asymptoticThroughput` via `asymptoticThroughputOfActiveLoad`. -/
theorem asymptoticThroughput_eq_ofActiveLoad (D : DegreeDistribution) (ρ₀ γ_th ν L : ℝ) :
    asymptoticThroughput D ρ₀ γ_th ν L =
      asymptoticThroughputOfActiveLoad D ρ₀ γ_th ν (asymptoticActiveLoad ν L) :=
  asymptoticThroughput_eq_activeLoad_mul D ρ₀ γ_th ν L

/-- Below `L_{\mathrm{tgt}}`,
`L_a(g(L, L_{\mathrm{tgt}}), L) = L \exp(-\rho_0^{-1}\gamma_{\mathrm{th}})`. -/
theorem asymptoticActiveLoad_optimalCensorThreshold_lt (ρ₀ γ_th : ℝ) {L_tgt L : ℝ}
    (hL : L < L_tgt) :
    asymptoticActiveLoad (optimalCensorThreshold ρ₀ γ_th L_tgt L) L =
      L * Real.exp (-(ρ₀⁻¹ * γ_th)) := by
  rw [asymptoticActiveLoad_def, optimalCensorThreshold_lt ρ₀ γ_th hL]

/-- Active-load invariance at or above `L_{\mathrm{tgt}}`: for `0 < L_{\mathrm{tgt}} \le L`,
choosing `\nu = g(L, L_{\mathrm{tgt}})` keeps
`L_a = L_{\mathrm{tgt}} \exp(-\rho_0^{-1}\gamma_{\mathrm{th}}) = L_{a,\mathrm{tgt}}`. -/
theorem asymptoticActiveLoad_optimalCensorThreshold_ge (ρ₀ γ_th : ℝ) {L_tgt L : ℝ}
    (hLtgt : 0 < L_tgt) (hL : L_tgt ≤ L) :
    asymptoticActiveLoad (optimalCensorThreshold ρ₀ γ_th L_tgt L) L =
      targetActiveLoad ρ₀ γ_th L_tgt := by
  have hL_pos : 0 < L := hLtgt.trans_le hL
  rw [asymptoticActiveLoad_def, optimalCensorThreshold_ge ρ₀ γ_th hL, targetActiveLoad_def]
  have hexp : Real.exp (-(Real.log (L / L_tgt) + ρ₀⁻¹ * γ_th)) =
      (L_tgt / L) * Real.exp (-(ρ₀⁻¹ * γ_th)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (div_pos hL_pos hLtgt), inv_div]
  rw [hexp]
  field_simp [hL_pos.ne', hLtgt.ne']

/-- Unified closed form for active load under `g(L, L_{\mathrm{tgt}})`: for all
`0 < L_{\mathrm{tgt}}` and `L \in \mathbb{R}`, `L_a(g(L, L_{\mathrm{tgt}}), L) =`
`\min(L, L_{\mathrm{tgt}}) \exp(-\rho_0^{-1}\gamma_{\mathrm{th}})`. -/
theorem asymptoticActiveLoad_optimalCensorThreshold_eq_min (ρ₀ γ_th : ℝ) {L_tgt : ℝ}
    (hLtgt : 0 < L_tgt) (L : ℝ) :
    asymptoticActiveLoad (optimalCensorThreshold ρ₀ γ_th L_tgt L) L =
      min L L_tgt * Real.exp (-(ρ₀⁻¹ * γ_th)) := by
  by_cases hlt : L < L_tgt
  · rw [asymptoticActiveLoad_optimalCensorThreshold_lt ρ₀ γ_th hlt, min_eq_left hlt.le]
  · have hge : L_tgt ≤ L := not_lt.mp hlt
    rw [asymptoticActiveLoad_optimalCensorThreshold_ge ρ₀ γ_th hLtgt hge, min_eq_right hge,
      targetActiveLoad_def]

/-- Active load under `g(L, L_{\mathrm{tgt}})` never exceeds `L_{a,\mathrm{tgt}}` for
`0 < L_{\mathrm{tgt}}`. -/
theorem asymptoticActiveLoad_optimalCensorThreshold_le (ρ₀ γ_th : ℝ) {L_tgt : ℝ}
    (hLtgt : 0 < L_tgt) (L : ℝ) :
    asymptoticActiveLoad (optimalCensorThreshold ρ₀ γ_th L_tgt L) L ≤
      targetActiveLoad ρ₀ γ_th L_tgt := by
  rw [asymptoticActiveLoad_optimalCensorThreshold_eq_min ρ₀ γ_th hLtgt, targetActiveLoad_def]
  exact mul_le_mul_of_nonneg_right (min_le_right L L_tgt) (Real.exp_pos _).le

/-! ### High-threshold monotonicity (`\rho_0^{-1}\gamma_{\mathrm{th}} \le \nu_1 \le \nu_2`) -/

/-- For `\rho_0^{-1}\gamma_{\mathrm{th}} \le \nu_1 \le \nu_2`, the slot failure map `f(q)` is
monotone nondecreasing in `\nu`. -/
theorem slotFailureMap_mono_nu_above (D : DegreeDistribution) {ρ₀ γ_th ν₁ ν₂ : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν1 : ρ₀⁻¹ * γ_th ≤ ν₁) (hν12 : ν₁ ≤ ν₂)
    {L_a q : ℝ} (hL : 0 ≤ L_a) (hq : 0 ≤ q) :
    slotFailureMap D ρ₀ γ_th ν₁ L_a q ≤ slotFailureMap D ρ₀ γ_th ν₂ L_a q := by
  rw [slotFailureMap_def, slotFailureMap_def]
  set x : ℝ := L_a * D.avgRepetitionFactor * q
  have hx : 0 ≤ x := mul_nonneg (mul_nonneg hL D.avgRepetitionFactor_pos.le) hq
  have hs1 : Summable fun n : ℕ ↦
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν₁ * x ^ n / (Nat.factorial n : ℝ) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖x‖) fun n ↦ ?_
    have hnn := intraSlotDecodingProb_nonneg (n + 1) ρ₀ γ_th ν₁
    have hle1 := intraSlotDecodingProb_le_one (n + 1) ρ₀ γ_th ν₁
    rw [norm_div, norm_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg _),
      norm_pow]
    calc
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν₁ * ‖x‖ ^ n / (Nat.factorial n : ℝ)
        ≤ 1 * ‖x‖ ^ n / (Nat.factorial n : ℝ) := by gcongr
      _ = ‖x‖ ^ n / (Nat.factorial n : ℝ) := by rw [one_mul]
  have hs2 : Summable fun n : ℕ ↦
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν₂ * x ^ n / (Nat.factorial n : ℝ) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖x‖) fun n ↦ ?_
    have hnn := intraSlotDecodingProb_nonneg (n + 1) ρ₀ γ_th ν₂
    have hle1 := intraSlotDecodingProb_le_one (n + 1) ρ₀ γ_th ν₂
    rw [norm_div, norm_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg _),
      norm_pow]
    calc
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν₂ * ‖x‖ ^ n / (Nat.factorial n : ℝ)
        ≤ 1 * ‖x‖ ^ n / (Nat.factorial n : ℝ) := by gcongr
      _ = ‖x‖ ^ n / (Nat.factorial n : ℝ) := by rw [one_mul]
  have hterm : ∀ n : ℕ,
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν₂ * x ^ n / (Nat.factorial n : ℝ) ≤
        intraSlotDecodingProb (n + 1) ρ₀ γ_th ν₁ * x ^ n / (Nat.factorial n : ℝ) := by
    intro n
    have hant := intraSlotDecodingProb_antitone_nu_above (Nat.succ_pos n) hρ hγ hν1 hν12
    gcongr
  have htsum := Summable.tsum_le_tsum hterm hs2 hs1
  have hmul := mul_le_mul_of_nonneg_left htsum (Real.exp_pos (-x)).le
  have hneg : Real.exp (-L_a * D.avgRepetitionFactor * q) = Real.exp (-x) := by
    congr 1
    dsimp only [x]
    ring
  rw [hneg]
  linarith

/-- For `\rho_0^{-1}\gamma_{\mathrm{th}} \le \nu_1 \le \nu_2`, every DE iterate `p_i(\nu, L_a)` is
monotone nondecreasing in `\nu`. -/
theorem deSlotFailureSeq_mono_nu_above (D : DegreeDistribution) {ρ₀ γ_th ν₁ ν₂ : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν1 : ρ₀⁻¹ * γ_th ≤ ν₁) (hν12 : ν₁ ≤ ν₂)
    {L_a : ℝ} (hL : 0 ≤ L_a) :
    ∀ i : ℕ, deSlotFailureSeq D ρ₀ γ_th ν₁ L_a i ≤ deSlotFailureSeq D ρ₀ γ_th ν₂ L_a i
  | 0 => by
    change slotFailureMap D ρ₀ γ_th ν₁ L_a 1 ≤ slotFailureMap D ρ₀ γ_th ν₂ L_a 1
    exact slotFailureMap_mono_nu_above D hρ hγ hν1 hν12 hL zero_le_one
  | i + 1 => by
    have ih := deSlotFailureSeq_mono_nu_above D hρ hγ hν1 hν12 hL i
    have hν2 : 0 ≤ ν₂ := (mul_nonneg (inv_nonneg.mpr hρ.le) (by linarith)).trans (hν1.trans hν12)
    have hp1_mem := deSlotFailureSeq_mem_Icc D ρ₀ γ_th ν₁ hL i
    simp_rw [deSlotFailureSeq_eq, deUserFailureSeq_succ]
    have h1 :
        slotFailureMap D ρ₀ γ_th ν₁ L_a
            (D.edgeDegreePoly (deSlotFailureSeq D ρ₀ γ_th ν₁ L_a i)) ≤
          slotFailureMap D ρ₀ γ_th ν₂ L_a
            (D.edgeDegreePoly (deSlotFailureSeq D ρ₀ γ_th ν₁ L_a i)) :=
      slotFailureMap_mono_nu_above D hρ hγ hν1 hν12 hL (D.edgeDegreePoly_nonneg hp1_mem.1)
    have h2 :
        slotFailureMap D ρ₀ γ_th ν₂ L_a
            (D.edgeDegreePoly (deSlotFailureSeq D ρ₀ γ_th ν₁ L_a i)) ≤
          slotFailureMap D ρ₀ γ_th ν₂ L_a
            (D.edgeDegreePoly (deSlotFailureSeq D ρ₀ γ_th ν₂ L_a i)) :=
      slotFailureMap_mono D hρ hγ hν2 hL (D.edgeDegreePoly_nonneg hp1_mem.1)
        (D.edgeDegreePoly_mono hp1_mem.1 ih)
    exact h1.trans h2

/-- For `\rho_0^{-1}\gamma_{\mathrm{th}} \le \nu_1 \le \nu_2`, the DE fixed-point limit
`p_\infty(\nu, L_a)` is monotone nondecreasing in `\nu`. -/
theorem deLimit_mono_nu_above (D : DegreeDistribution) {ρ₀ γ_th ν₁ ν₂ : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν1 : ρ₀⁻¹ * γ_th ≤ ν₁) (hν12 : ν₁ ≤ ν₂)
    {L_a : ℝ} (hL : 0 ≤ L_a) :
    deLimit D ρ₀ γ_th ν₁ L_a ≤ deLimit D ρ₀ γ_th ν₂ L_a := by
  have hν1_nn : 0 ≤ ν₁ := (mul_nonneg (inv_nonneg.mpr hρ.le) (by linarith)).trans hν1
  have hν2_nn : 0 ≤ ν₂ := hν1_nn.trans hν12
  exact le_of_tendsto_of_tendsto'
    (tendsto_deSlotFailureSeq D hρ hγ hν1_nn hL)
    (tendsto_deSlotFailureSeq D hρ hγ hν2_nn hL)
    (deSlotFailureSeq_mono_nu_above D hρ hγ hν1 hν12 hL)

/-- For `\rho_0^{-1}\gamma_{\mathrm{th}} \le \nu_1 \le \nu_2`, the asymptotic active PLR
`\mathsf{PLR}_a(\nu, L_a)` is monotone nondecreasing in `\nu`. -/
theorem asymptoticActivePLR_mono_nu_above (D : DegreeDistribution) {ρ₀ γ_th ν₁ ν₂ : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν1 : ρ₀⁻¹ * γ_th ≤ ν₁) (hν12 : ν₁ ≤ ν₂)
    {L_a : ℝ} (hL : 0 ≤ L_a) :
    asymptoticActivePLR D ρ₀ γ_th ν₁ L_a ≤ asymptoticActivePLR D ρ₀ γ_th ν₂ L_a := by
  rw [asymptoticActivePLR_def, asymptoticActivePLR_def]
  exact D.nodeDegreePoly_mono (deLimit_mem_Icc D ρ₀ γ_th ν₁ hL).1
    (deLimit_mono_nu_above D hρ hγ hν1 hν12 hL)

/-- For `\rho_0^{-1}\gamma_{\mathrm{th}} \le \nu_1 \le \nu_2`, asymptotic throughput as a function
of fixed active load `L_a \ge 0` is antitone in `\nu`. -/
theorem asymptoticThroughputOfActiveLoad_antitone_nu_above (D : DegreeDistribution)
    {ρ₀ γ_th ν₁ ν₂ : ℝ} (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th)
    (hν1 : ρ₀⁻¹ * γ_th ≤ ν₁) (hν12 : ν₁ ≤ ν₂) {L_a : ℝ} (hL : 0 ≤ L_a) :
    asymptoticThroughputOfActiveLoad D ρ₀ γ_th ν₂ L_a ≤
      asymptoticThroughputOfActiveLoad D ρ₀ γ_th ν₁ L_a := by
  rw [asymptoticThroughputOfActiveLoad_def, asymptoticThroughputOfActiveLoad_def]
  have hplr := asymptoticActivePLR_mono_nu_above D hρ hγ hν1 hν12 hL
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hplr 1) hL

/-- Antitonicity of the active inflection load `L_a^*(\nu)` with respect to `\nu` above
`\rho_0^{-1}\gamma_{\mathrm{th}}`: `L_a^*(\nu_2) \le L_a^*(\nu_1)` for
`\rho_0^{-1}\gamma_{\mathrm{th}} \le \nu_1 \le \nu_2`. -/
theorem activeInflectionLoad_antitone_nu_above (D : DegreeDistribution) {ρ₀ γ_th ν₁ ν₂ : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν1 : ρ₀⁻¹ * γ_th ≤ ν₁) (hν12 : ν₁ ≤ ν₂) :
    activeInflectionLoad D ρ₀ γ_th ν₂ ≤ activeInflectionLoad D ρ₀ γ_th ν₁ := by
  have hν1_nn : 0 ≤ ν₁ := (mul_nonneg (inv_nonneg.mpr hρ.le) (by linarith)).trans hν1
  have hν2_nn : 0 ≤ ν₂ := hν1_nn.trans hν12
  rw [activeInflectionLoad_def, activeInflectionLoad_def]
  refine csSup_le ?_ ?_
  · refine ⟨0, ?_⟩
    rw [zeroActivePLRSet_def]
    refine ⟨le_rfl, ?_⟩
    have hp0 : deLimit D ρ₀ γ_th ν₂ 0 = 0 :=
      deLimit_eq_zero_of_le_inv_avgRep D hρ hγ hν2_nn (hν1.trans hν12) le_rfl (by norm_num)
    rw [asymptoticActivePLR_def, hp0, D.nodeDegreePoly_zero]
  · rintro L_a ⟨hLa0, hLa2⟩
    refine le_csSup (bddAbove_zeroActivePLRSet D hρ hγ hν1_nn) ⟨hLa0, ?_⟩
    have hle := asymptoticActivePLR_mono_nu_above D hρ hγ hν1 hν12 hLa0
    have hge : 0 ≤ asymptoticActivePLR D ρ₀ γ_th ν₁ L_a := by
      rw [asymptoticActivePLR_def]
      exact D.nodeDegreePoly_nonneg (deLimit_mem_Icc D ρ₀ γ_th ν₁ hLa0).1
    linarith

/-- Strict monotonicity of the DE limit `p_\infty(\nu, L_a)` with respect to `\nu` above
`\rho_0^{-1}\gamma_{\mathrm{th}}` when `1 < \gamma_{\mathrm{th}}`, `0 < L_a`, and
`0 < p_\infty(\nu_1, L_a)`. -/
theorem deLimit_strictMono_nu_above (D : DegreeDistribution) {ρ₀ γ_th ν₁ ν₂ : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 < γ_th) (hν1 : ρ₀⁻¹ * γ_th ≤ ν₁) (hν12 : ν₁ < ν₂)
    {L_a : ℝ} (hL : 0 < L_a) (hp1 : 0 < deLimit D ρ₀ γ_th ν₁ L_a) :
    deLimit D ρ₀ γ_th ν₁ L_a < deLimit D ρ₀ γ_th ν₂ L_a := by
  have hγ1 : 1 ≤ γ_th := hγ.le
  have hν1_nn : 0 ≤ ν₁ := (mul_nonneg (inv_nonneg.mpr hρ.le) (by linarith)).trans hν1
  have hν2_nn : 0 ≤ ν₂ := hν1_nn.trans hν12.le
  set p₁ := deLimit D ρ₀ γ_th ν₁ L_a
  set p₂ := deLimit D ρ₀ γ_th ν₂ L_a
  have hp1_mem := deLimit_mem_Icc D ρ₀ γ_th ν₁ hL.le
  have hp12 : p₁ ≤ p₂ := deLimit_mono_nu_above D hρ hγ1 hν1 hν12.le hL.le
  have hq1_pos : 0 < D.edgeDegreePoly p₁ := D.edgeDegreePoly_pos_of_pos hp1
  have hfix1 : p₁ = slotFailureMap D ρ₀ γ_th ν₁ L_a (D.edgeDegreePoly p₁) :=
    (deLimit_fixedPoint D hρ hγ1 hν1_nn hL.le).symm
  have hfix2 : p₂ = slotFailureMap D ρ₀ γ_th ν₂ L_a (D.edgeDegreePoly p₂) :=
    (deLimit_fixedPoint D hρ hγ1 hν2_nn hL.le).symm
  have hlt1 : slotFailureMap D ρ₀ γ_th ν₁ L_a (D.edgeDegreePoly p₁) <
      slotFailureMap D ρ₀ γ_th ν₂ L_a (D.edgeDegreePoly p₁) :=
    slotFailureMap_strictMono_nu_above D hρ hγ hν1 hν12 hL hq1_pos
  have hle2 : slotFailureMap D ρ₀ γ_th ν₂ L_a (D.edgeDegreePoly p₁) ≤
      slotFailureMap D ρ₀ γ_th ν₂ L_a (D.edgeDegreePoly p₂) :=
    slotFailureMap_mono D hρ hγ1 hν2_nn hL.le (D.edgeDegreePoly_nonneg hp1_mem.1)
      (D.edgeDegreePoly_mono hp1_mem.1 hp12)
  linarith

private lemma nodeDegreePoly_strictMono_of_nonneg (D : DegreeDistribution) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) :
    D.nodeDegreePoly x < D.nodeDegreePoly y := by
  rw [DegreeDistribution.nodeDegreePoly_def, DegreeDistribution.nodeDegreePoly_def]
  have hsum_ne : ∑ d ∈ Finset.Icc 2 D.dMax, D.phi d ≠ 0 := by
    rw [D.phi_sum_eq_one]
    exact one_ne_zero
  obtain ⟨d₀, hd₀, hd₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hd₀_pos : 0 < D.phi d₀ := lt_of_le_of_ne (D.phi_nonneg d₀) (Ne.symm hd₀_ne)
  have hd₀_ne0 : d₀ ≠ 0 := by
    have := (Finset.mem_Icc.mp hd₀).1
    omega
  refine Finset.sum_lt_sum (fun d _ ↦ ?_) ⟨d₀, hd₀, ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le d) (D.phi_nonneg d)
  · exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx hd₀_ne0) hd₀_pos

/-- Strict monotonicity of asymptotic active PLR with respect to `\nu` above
`\rho_0^{-1}\gamma_{\mathrm{th}}` when `1 < \gamma_{\mathrm{th}}`, `0 < L_a`, and
`0 < \mathsf{PLR}_a(\nu_1, L_a)`. -/
theorem asymptoticActivePLR_strictMono_nu_above (D : DegreeDistribution) {ρ₀ γ_th ν₁ ν₂ : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 < γ_th) (hν1 : ρ₀⁻¹ * γ_th ≤ ν₁) (hν12 : ν₁ < ν₂)
    {L_a : ℝ} (hL : 0 < L_a) (hplr : 0 < asymptoticActivePLR D ρ₀ γ_th ν₁ L_a) :
    asymptoticActivePLR D ρ₀ γ_th ν₁ L_a < asymptoticActivePLR D ρ₀ γ_th ν₂ L_a := by
  have hp1_pos : 0 < deLimit D ρ₀ γ_th ν₁ L_a := by
    by_contra hp0
    have hp_le : deLimit D ρ₀ γ_th ν₁ L_a ≤ 0 := not_lt.mp hp0
    have hp_eq : deLimit D ρ₀ γ_th ν₁ L_a = 0 :=
      le_antisymm hp_le (deLimit_mem_Icc D ρ₀ γ_th ν₁ hL.le).1
    rw [asymptoticActivePLR_def, hp_eq, D.nodeDegreePoly_zero] at hplr
    exact lt_irrefl 0 hplr
  rw [asymptoticActivePLR_def, asymptoticActivePLR_def]
  exact nodeDegreePoly_strictMono_of_nonneg D (deLimit_mem_Icc D ρ₀ γ_th ν₁ hL.le).1
    (deLimit_strictMono_nu_above D hρ hγ hν1 hν12 hL hp1_pos)

/-- Strict antitonicity of throughput at fixed active load `0 < L_a` with respect to `\nu` above
`\rho_0^{-1}\gamma_{\mathrm{th}}` when `1 < \gamma_{\mathrm{th}}` and
`0 < \mathsf{PLR}_a(\nu_1, L_a)`. -/
theorem asymptoticThroughputOfActiveLoad_strictAnti_nu_above (D : DegreeDistribution)
    {ρ₀ γ_th ν₁ ν₂ : ℝ} (hρ : 0 < ρ₀) (hγ : 1 < γ_th) (hν1 : ρ₀⁻¹ * γ_th ≤ ν₁)
    (hν12 : ν₁ < ν₂) {L_a : ℝ} (hL : 0 < L_a)
    (hplr : 0 < asymptoticActivePLR D ρ₀ γ_th ν₁ L_a) :
    asymptoticThroughputOfActiveLoad D ρ₀ γ_th ν₂ L_a <
      asymptoticThroughputOfActiveLoad D ρ₀ γ_th ν₁ L_a := by
  rw [asymptoticThroughputOfActiveLoad_def, asymptoticThroughputOfActiveLoad_def]
  have hlt := asymptoticActivePLR_strictMono_nu_above D hρ hγ hν1 hν12 hL hplr
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hlt 1) hL

/-! ### Global zero-PLR and constant-throughput regimes under `g(L, L_tgt)` -/

/-- Below `L_{\mathrm{tgt}}` (`0 \le L < L_{\mathrm{tgt}}`), operating at
`\nu = g(L, L_{\mathrm{tgt}})` achieves `\mathsf{PLR}_a \le \mathsf{PLR}_{a,\mathrm{tgt}}`. -/
theorem asymptoticActivePLR_optimalCensorThreshold_le_of_lt (D : DegreeDistribution)
    {ρ₀ γ_th L_tgt L : ℝ} (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hL0 : 0 ≤ L) (hL : L < L_tgt) :
    asymptoticActivePLR D ρ₀ γ_th (optimalCensorThreshold ρ₀ γ_th L_tgt L)
      (asymptoticActiveLoad (optimalCensorThreshold ρ₀ γ_th L_tgt L) L) ≤
      targetActivePLR D ρ₀ γ_th L_tgt := by
  rw [optimalCensorThreshold_lt ρ₀ γ_th hL, targetActivePLR_def, asymptoticActiveLoad_def,
    targetActiveLoad_def]
  have hν0 : 0 ≤ ρ₀⁻¹ * γ_th := mul_nonneg (inv_nonneg.mpr hρ.le) (by linarith)
  have hLa0 : 0 ≤ L * Real.exp (-(ρ₀⁻¹ * γ_th)) := mul_nonneg hL0 (Real.exp_pos _).le
  have hLa_le : L * Real.exp (-(ρ₀⁻¹ * γ_th)) ≤ L_tgt * Real.exp (-(ρ₀⁻¹ * γ_th)) :=
    mul_le_mul_of_nonneg_right hL.le (Real.exp_pos _).le
  exact asymptoticActivePLR_mono_activeLoad D hρ hγ hν0 hLa0 hLa_le

/-- Above `L_{\mathrm{tgt}}` (`0 < L_{\mathrm{tgt}} \le L_1 \le L_2`), operating at
`\nu = g(L, L_{\mathrm{tgt}})` keeps `L_a` fixed while increasing `\nu`, so `\mathsf{PLR}_a`
is nondecreasing with `L`. -/
theorem asymptoticActivePLR_optimalCensorThreshold_mono_ge (D : DegreeDistribution)
    {ρ₀ γ_th L_tgt L₁ L₂ : ℝ} (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hLtgt : 0 < L_tgt)
    (h1 : L_tgt ≤ L₁) (h12 : L₁ ≤ L₂) :
    asymptoticActivePLR D ρ₀ γ_th (optimalCensorThreshold ρ₀ γ_th L_tgt L₁)
      (asymptoticActiveLoad (optimalCensorThreshold ρ₀ γ_th L_tgt L₁) L₁) ≤
      asymptoticActivePLR D ρ₀ γ_th (optimalCensorThreshold ρ₀ γ_th L_tgt L₂)
        (asymptoticActiveLoad (optimalCensorThreshold ρ₀ γ_th L_tgt L₂) L₂) := by
  have h2 : L_tgt ≤ L₂ := h1.trans h12
  rw [asymptoticActiveLoad_optimalCensorThreshold_ge ρ₀ γ_th hLtgt h1,
    asymptoticActiveLoad_optimalCensorThreshold_ge ρ₀ γ_th hLtgt h2]
  have hν₁ := rho_inv_mul_le_optimalCensorThreshold ρ₀ γ_th hLtgt L₁
  have hν₁₂ := optimalCensorThreshold_mono_load ρ₀ γ_th hLtgt (hLtgt.trans_le h1) h12
  have hLa_nn : 0 ≤ targetActiveLoad ρ₀ γ_th L_tgt :=
    mul_nonneg hLtgt.le (Real.exp_pos _).le
  exact asymptoticActivePLR_mono_nu_above D hρ hγ hν₁ hν₁₂ hLa_nn

/-- Global zero active PLR when `L_{a,\mathrm{tgt}} \le \bar{d}^{-1}`: for every load `0 \le L`,
`\nu = g(L, L_{\mathrm{tgt}})` achieves `\mathsf{PLR}_a = 0 \le \mathsf{PLR}_{a,\mathrm{tgt}}`. -/
theorem asymptoticActivePLR_optimalCensorThreshold_eq_zero_of_le_inv_avgRep
    (D : DegreeDistribution) {ρ₀ γ_th L_tgt L : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hLtgt : 0 < L_tgt)
    (hcap : targetActiveLoad ρ₀ γ_th L_tgt ≤ (D.avgRepetitionFactor)⁻¹) (hL : 0 ≤ L) :
    asymptoticActivePLR D ρ₀ γ_th (optimalCensorThreshold ρ₀ γ_th L_tgt L)
      (asymptoticActiveLoad (optimalCensorThreshold ρ₀ γ_th L_tgt L) L) = 0 := by
  set ν := optimalCensorThreshold ρ₀ γ_th L_tgt L
  set L_a := asymptoticActiveLoad ν L
  have hν1 : ρ₀⁻¹ * γ_th ≤ ν := rho_inv_mul_le_optimalCensorThreshold ρ₀ γ_th hLtgt L
  have hν0 : 0 ≤ ν := (mul_nonneg (inv_nonneg.mpr hρ.le) (by linarith)).trans hν1
  have hLa0 : 0 ≤ L_a := mul_nonneg hL (Real.exp_pos _).le
  have hLa_le : L_a ≤ (D.avgRepetitionFactor)⁻¹ :=
    (asymptoticActiveLoad_optimalCensorThreshold_le ρ₀ γ_th hLtgt L).trans hcap
  have hmul : L_a * D.avgRepetitionFactor ≤ 1 := by
    calc
      L_a * D.avgRepetitionFactor ≤ (D.avgRepetitionFactor)⁻¹ * D.avgRepetitionFactor :=
          mul_le_mul_of_nonneg_right hLa_le D.avgRepetitionFactor_pos.le
      _ = 1 := inv_mul_cancel₀ D.avgRepetitionFactor_pos.ne'
  rw [asymptoticActivePLR_def, deLimit_eq_zero_of_le_inv_avgRep D hρ hγ hν0 hν1 hLa0 hmul,
    D.nodeDegreePoly_zero]

/-- Global throughput profile under `g(L, L_{\mathrm{tgt}})` when
`L_{a,\mathrm{tgt}} \le \bar{d}^{-1}`: for every `0 \le L`,
`\mathcal{T}(L) = \min(L, L_{\mathrm{tgt}}) \exp(-\rho_0^{-1}\gamma_{\mathrm{th}})`
(linear up to `L_{\mathrm{tgt}}`, constant at `\mathcal{T}_{\mathrm{tgt}}` for
`L \ge L_{\mathrm{tgt}}`). -/
theorem asymptoticThroughput_optimalCensorThreshold_eq_of_le_inv_avgRep
    (D : DegreeDistribution) {ρ₀ γ_th L_tgt L : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hLtgt : 0 < L_tgt)
    (hcap : targetActiveLoad ρ₀ γ_th L_tgt ≤ (D.avgRepetitionFactor)⁻¹) (hL : 0 ≤ L) :
    asymptoticThroughput D ρ₀ γ_th (optimalCensorThreshold ρ₀ γ_th L_tgt L) L =
      min L L_tgt * Real.exp (-(ρ₀⁻¹ * γ_th)) := by
  rw [asymptoticThroughput_eq_activeLoad_mul,
    asymptoticActivePLR_optimalCensorThreshold_eq_zero_of_le_inv_avgRep D hρ hγ hLtgt hcap hL,
    sub_zero, mul_one, asymptoticActiveLoad_optimalCensorThreshold_eq_min ρ₀ γ_th hLtgt]

/-- Pointwise zero active PLR and throughput formula whenever
`L_a(L) < L_a^*(g(L, L_{\mathrm{tgt}}))`. -/
theorem asymptoticThroughput_optimalCensorThreshold_eq_of_lt_inflection
    (D : DegreeDistribution) {ρ₀ γ_th L_tgt L : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hLtgt : 0 < L_tgt) (hL : 0 ≤ L)
    (hlt : asymptoticActiveLoad (optimalCensorThreshold ρ₀ γ_th L_tgt L) L <
      activeInflectionLoad D ρ₀ γ_th (optimalCensorThreshold ρ₀ γ_th L_tgt L)) :
    asymptoticActivePLR D ρ₀ γ_th (optimalCensorThreshold ρ₀ γ_th L_tgt L)
        (asymptoticActiveLoad (optimalCensorThreshold ρ₀ γ_th L_tgt L) L) = 0 ∧
      asymptoticThroughput D ρ₀ γ_th (optimalCensorThreshold ρ₀ γ_th L_tgt L) L =
        min L L_tgt * Real.exp (-(ρ₀⁻¹ * γ_th)) := by
  set ν := optimalCensorThreshold ρ₀ γ_th L_tgt L
  have hν0 : 0 ≤ ν := optimalCensorThreshold_nonneg hρ (by linarith) hLtgt L
  have hLa0 : 0 ≤ asymptoticActiveLoad ν L := mul_nonneg hL (Real.exp_pos _).le
  have hplr0 := asymptoticActivePLR_eq_zero_of_lt_activeInflectionLoad D hρ hγ hν0 hLa0 hlt
  refine ⟨hplr0, ?_⟩
  rw [asymptoticThroughput_eq_activeLoad_mul, hplr0, sub_zero, mul_one,
    asymptoticActiveLoad_optimalCensorThreshold_eq_min ρ₀ γ_th hLtgt]

/-! ### High-threshold multi-user capture degradation (lines 348 and 418--419) -/

private lemma ae_ge_pi_truncExpMeasure (r : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    ∀ᵐ h : Fin r → ℝ ∂(Measure.pi fun _ : Fin r ↦ truncExpMeasure ν),
      ∀ i : Fin r, ν ≤ h i := by
  have hprob : IsProbabilityMeasure (truncExpMeasure ν) :=
    isProbabilityMeasure_truncExpMeasure ν
  rw [ae_all_iff]
  intro i
  have hcoord : ∀ᵐ x ∂(truncExpMeasure ν), ν ≤ x := by
    have h1 := truncExpMeasure_Ici hν ν
    rw [ite_eq_left le_rfl, measureReal_def] at h1
    have hmeas1 : truncExpMeasure ν (Set.Ici ν) = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h1, ENNReal.ofReal_one]
    have hnull : truncExpMeasure ν {a : ℝ | ¬ (ν ≤ a)} = 0 := by
      have heq : {a : ℝ | ¬ (ν ≤ a)} = (Set.Ici ν)ᶜ := by ext; simp
      rw [heq, measure_compl measurableSet_Ici (measure_ne_top _ _), measure_univ, hmeas1,
        tsub_self]
    exact ae_iff.mpr hnull
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin r ↦ truncExpMeasure ν) i).quasiMeasurePreserving.ae hcoord

/-- Upper bound on degree-2 intra-slot decoding probability `\theta_2(\nu)` for `0 < \rho_0`,
`1 \le \gamma_{\mathrm{th}}`, and `\rho_0^{-1}\gamma_{\mathrm{th}} \le \nu`:
`\theta_2(\nu) \le 2 \exp(\nu - \gamma_{\mathrm{th}}(\rho_0^{-1} + \nu))`. -/
theorem intraSlotDecodingProb_two_le_above {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : ρ₀⁻¹ * γ_th ≤ ν) :
    intraSlotDecodingProb 2 ρ₀ γ_th ν ≤ 2 * Real.exp (ν - γ_th * (ρ₀⁻¹ + ν)) := by
  have hprob : IsProbabilityMeasure (truncExpMeasure ν) :=
    isProbabilityMeasure_truncExpMeasure ν
  have hν0 : 0 ≤ ν := (mul_nonneg (inv_nonneg.mpr hρ.le) (by linarith)).trans hν
  let μπ := Measure.pi fun _ : Fin 2 ↦ truncExpMeasure ν
  let c : ℝ := γ_th * (ρ₀⁻¹ + ν)
  let E : Set (Fin 2 → ℝ) := {h | ∃ hr : 0 < 2, ⟨0, hr⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h}
  let G : Set (Fin 2 → ℝ) := {h | ∀ i : Fin 2, ν ≤ h i}
  let B₀ : Set (Fin 2 → ℝ) := {h | c ≤ h ⟨0, by decide⟩}
  let B₁ : Set (Fin 2 → ℝ) := {h | c ≤ h ⟨1, by decide⟩}
  have hG_ae : ∀ᵐ h ∂μπ, h ∈ G := ae_ge_pi_truncExpMeasure 2 hν0
  have hsub : E ∩ G ⊆ B₀ ∪ B₁ := by
    rintro h ⟨⟨_, hdec⟩, hge⟩
    have hh : ∀ i : Fin 2, 0 ≤ h i := fun i ↦ hν0.trans (hge i)
    obtain ⟨k, hk, u, _, hu⟩ := exists_chain_of_mem_decodedSet hρ hγ hh hdec
    have h0 := hu ⟨0, Nat.zero_lt_succ k⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 2, u ⟨0, Nat.zero_lt_succ k⟩ = i := ⟨_, rfl⟩
    have hi₀_ge : γ_th * (ρ₀⁻¹ + h (1 - i₀)) ≤ h i₀ := by
      have hsub_eq :
          (Finset.univ \
              (Finset.univ.filter (· ≤ (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)))).image u) =
            {1 - i₀} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
          true_and, Finset.mem_singleton]
        have hzero : ∀ j : Fin (k + 1),
            j ≤ (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) ↔ j = ⟨0, Nat.zero_lt_succ k⟩ :=
          fun j ↦ ⟨fun h ↦ Fin.ext (Nat.le_zero.mp h), fun h ↦ h ▸ le_rfl⟩
        simp_rw [hzero, exists_eq_left, hi₀]
        fin_cases x <;> fin_cases i₀ <;> decide
      change γ_th * (ρ₀⁻¹ + ∑ i ∈
          (Finset.univ \
            (Finset.univ.filter (· ≤ (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)))).image u), h i) ≤
        h (u ⟨0, Nat.zero_lt_succ k⟩) at h0
      rw [hsub_eq, Finset.sum_singleton, hi₀] at h0
      exact h0
    have hc_le : c ≤ h i₀ := by
      have h1 := hge (1 - i₀)
      have hmul : γ_th * (ρ₀⁻¹ + ν) ≤ γ_th * (ρ₀⁻¹ + h (1 - i₀)) := by nlinarith
      exact hmul.trans hi₀_ge
    fin_cases i₀
    · exact Or.inl hc_le
    · exact Or.inr hc_le
  have hB0_meas : MeasurableSet B₀ :=
    measurableSet_le measurable_const (measurable_pi_apply (⟨0, by decide⟩ : Fin 2))
  have hB1_meas : MeasurableSet B₁ :=
    measurableSet_le measurable_const (measurable_pi_apply (⟨1, by decide⟩ : Fin 2))
  have hmeas_E : μπ E = μπ (E ∩ G) := by
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    have h1 : E ⊆ (E ∩ G) ∪ Gᶜ := fun h hh ↦
      if hg : h ∈ G then Or.inl ⟨hh, hg⟩ else Or.inr hg
    have hG_null : μπ Gᶜ = 0 := ae_iff.mp hG_ae
    calc
      μπ E ≤ μπ ((E ∩ G) ∪ Gᶜ) := measure_mono h1
      _ ≤ μπ (E ∩ G) + μπ Gᶜ := measure_union_le _ _
      _ = μπ (E ∩ G) := by rw [hG_null, add_zero]
  have hB_eval : ∀ idx : Fin 2,
      (truncExpMeasure ν).real (Set.Ici c) = Real.exp (ν - c) := by
    intro _
    rw [truncExpMeasure_Ici hν0 c, ite_eq_right]
    dsimp only [c]
    have h0 : 0 < γ_th * ρ₀⁻¹ := mul_pos (by linarith) (inv_pos.mpr hρ)
    nlinarith
  have hB0_eq : μπ.real B₀ = Real.exp (ν - c) := by
    have hpre : B₀ = (fun h : Fin 2 → ℝ ↦ h (⟨0, by decide⟩ : Fin 2)) ⁻¹' Set.Ici c := rfl
    rw [measureReal_def, hpre,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ truncExpMeasure ν)
        (⟨0, by decide⟩ : Fin 2)).measure_preimage measurableSet_Ici.nullMeasurableSet,
      ← measureReal_def, hB_eval (⟨0, by decide⟩ : Fin 2)]
  have hB1_eq : μπ.real B₁ = Real.exp (ν - c) := by
    have hpre : B₁ = (fun h : Fin 2 → ℝ ↦ h (⟨1, by decide⟩ : Fin 2)) ⁻¹' Set.Ici c := rfl
    rw [measureReal_def, hpre,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ truncExpMeasure ν)
        (⟨1, by decide⟩ : Fin 2)).measure_preimage measurableSet_Ici.nullMeasurableSet,
      ← measureReal_def, hB_eval (⟨1, by decide⟩ : Fin 2)]
  rw [intraSlotDecodingProb_def]
  change μπ.real E ≤ 2 * Real.exp (ν - c)
  rw [measureReal_def, hmeas_E, ← measureReal_def]
  calc
    μπ.real (E ∩ G) ≤ μπ.real (B₀ ∪ B₁) :=
      measureReal_mono hsub
    _ ≤ μπ.real B₀ + μπ.real B₁ := measureReal_union_le B₀ B₁
    _ = 2 * Real.exp (ν - c) := by rw [hB0_eq, hB1_eq]; ring

private lemma one_add_cube_exp_bound {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 3 := by
  have hb := Real.exp_bound' hy0 hy1 (by decide : 0 < 3)
  have hsum : (∑ m ∈ Finset.range 3, y ^ m / (Nat.factorial m : ℝ)) = 1 + y + y ^ 2 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rw [hsum] at hb
  have hcube : y ^ 3 * ((3 : ℝ) + 1) / ((Nat.factorial 3 : ℝ) * 3) ≤ y ^ 3 / 3 := by
    have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
    norm_num at *
    linarith
  linarith

private lemma truncatedSoliton_poly1_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < 2 / 27 - (1 / 18) * p - (17 / 216) * p ^ 2 + (941 / 4800) * p ^ 3 +
      (239 / 1600) * p ^ 4 := by
  by_cases hp23 : p ≤ 2 / 3
  · have hp2 : p ^ 2 ≤ (2 / 3) * p := by nlinarith
    have htail : 0 ≤ (941 / 4800 : ℝ) * p ^ 3 + (239 / 1600 : ℝ) * p ^ 4 := by positivity
    linarith
  · have hp23' : 2 / 3 ≤ p := (not_le.mp hp23).le
    have hp2_lb : (4 : ℝ) / 9 ≤ p ^ 2 := by nlinarith
    have hp3_lb : (8 : ℝ) / 27 ≤ p ^ 3 := by nlinarith
    have hp4_lb : (16 : ℝ) / 81 ≤ p ^ 4 := by nlinarith
    have hp2_ub : p ^ 2 ≤ 1 := by nlinarith
    linarith

private lemma truncatedSoliton_poly1_sq (p : ℝ) :
    ((1 / 2 : ℝ) * p + (3 / 10) * p ^ 2 + (1 / 5) * p ^ 3) ^ 2 =
      (1 / 4) * p ^ 2 + (3 / 10) * p ^ 3 + (29 / 100) * p ^ 4 + (3 / 25) * p ^ 5 +
        (1 / 25) * p ^ 6 := by
  ring

private lemma truncatedSoliton_poly1_mul_sq (p : ℝ) :
    ((1 / 2 : ℝ) * p + (3 / 10) * p ^ 2 + (1 / 5) * p ^ 3) *
        ((1 / 4) * p ^ 2 + (3 / 10) * p ^ 3 + (29 / 100) * p ^ 4 + (3 / 25) * p ^ 5 +
          (1 / 25) * p ^ 6) =
      (1 / 8) * p ^ 3 + (9 / 40) * p ^ 4 + (57 / 200) * p ^ 5 + (207 / 1000) * p ^ 6 +
        (57 / 500) * p ^ 7 + (9 / 250) * p ^ 8 + (1 / 125) * p ^ 9 := by
  ring

private lemma truncatedSoliton_poly1_z_sq (p : ℝ) :
    (1 + (1 / 2 : ℝ) * p + (17 / 40) * p ^ 2 + (47 / 120) * p ^ 3 + (11 / 50) * p ^ 4 +
        (31 / 200) * p ^ 5 + (89 / 1000) * p ^ 6 + (19 / 500) * p ^ 7 + (3 / 250) * p ^ 8 +
        (1 / 375) * p ^ 9) ^ 2 =
      1 + p + (11 / 10) * p ^ 2 + (29 / 24) * p ^ 3 + (4859 / 4800) * p ^ 4 +
        (2071 / 2400) * p ^ 5 + (9697 / 14400) * p ^ 6 + (5629 / 12000) * p ^ 7 +
        (1153 / 3750) * p ^ 8 + (3751 / 20000) * p ^ 9 + (63491 / 600000) * p ^ 10 +
        (16793 / 300000) * p ^ 11 + (243629 / 9000000) * p ^ 12 +
        (8743 / 750000) * p ^ 13 + (661 / 150000) * p ^ 14 + (13 / 9375) * p ^ 15 +
        (13 / 37500) * p ^ 16 + (1 / 15625) * p ^ 17 + (1 / 140625) * p ^ 18 := by
  ring

private noncomputable def truncatedSolitonPoly1Tail (p : ℝ) : ℝ :=
  (2729 / 14400) * p ^ 5 + (14711 / 72000) * p ^ 6 + (9697 / 60000) * p ^ 7 +
  (1439 / 12000) * p ^ 8 + (49039 / 600000) * p ^ 9 + (5981 / 120000) * p ^ 10 +
  (260161 / 9000000) * p ^ 11 + (138713 / 9000000) * p ^ 12 + (2719 / 375000) * p ^ 13 +
  (151 / 50000) * p ^ 14 + (13 / 12500) * p ^ 15 + (53 / 187500) * p ^ 16 +
  (8 / 140625) * p ^ 17 + (1 / 140625) * p ^ 18

private lemma truncatedSoliton_poly1_diff (p : ℝ) :
    (1 + (4 / 27 : ℝ) * ((1 / 2) * p + (3 / 10) * p ^ 2 + (1 / 5) * p ^ 3)) -
        (1 - p) * (1 + p + (11 / 10) * p ^ 2 + (29 / 24) * p ^ 3 + (4859 / 4800) * p ^ 4 +
          (2071 / 2400) * p ^ 5 + (9697 / 14400) * p ^ 6 + (5629 / 12000) * p ^ 7 +
          (1153 / 3750) * p ^ 8 + (3751 / 20000) * p ^ 9 + (63491 / 600000) * p ^ 10 +
          (16793 / 300000) * p ^ 11 + (243629 / 9000000) * p ^ 12 +
          (8743 / 750000) * p ^ 13 + (661 / 150000) * p ^ 14 + (13 / 9375) * p ^ 15 +
          (13 / 37500) * p ^ 16 + (1 / 15625) * p ^ 17 + (1 / 140625) * p ^ 18) =
      p * ((2 / 27 - (1 / 18) * p - (17 / 216) * p ^ 2 + (941 / 4800) * p ^ 3 +
        (239 / 1600) * p ^ 4) + truncatedSolitonPoly1Tail p) := by
  rw [truncatedSolitonPoly1Tail]
  ring

private lemma truncatedSoliton_poly1_z (p : ℝ) :
    let y : ℝ := (1 / 2) * p + (3 / 10) * p ^ 2 + (1 / 5) * p ^ 3
    1 + y + y ^ 2 / 2 + y ^ 3 / 3 =
      1 + (1 / 2) * p + (17 / 40) * p ^ 2 + (47 / 120) * p ^ 3 + (11 / 50) * p ^ 4 +
        (31 / 200) * p ^ 5 + (89 / 1000) * p ^ 6 + (19 / 500) * p ^ 7 + (3 / 250) * p ^ 8 +
        (1 / 375) * p ^ 9 := by
  intro y
  have hy2 : y ^ 2 =
      (1 / 4) * p ^ 2 + (3 / 10) * p ^ 3 + (29 / 100) * p ^ 4 + (3 / 25) * p ^ 5 +
        (1 / 25) * p ^ 6 :=
    truncatedSoliton_poly1_sq p
  have hy3 : y ^ 3 =
      (1 / 8) * p ^ 3 + (9 / 40) * p ^ 4 + (57 / 200) * p ^ 5 + (207 / 1000) * p ^ 6 +
        (57 / 500) * p ^ 7 + (9 / 250) * p ^ 8 + (1 / 125) * p ^ 9 := by
    rw [pow_succ', hy2, truncatedSoliton_poly1_mul_sq p]
  rw [hy2, hy3]
  dsimp only [y]
  ring

private lemma truncatedSoliton_two_two_one_contraction {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    slotFailureMap truncatedSolitonDist 2 2 1 (4 / 5)
      (truncatedSolitonDist.edgeDegreePoly p) < p := by
  rw [slotFailureMap_def, edgeDegreePoly_truncatedSolitonDist,
    avgRepetitionFactor_truncatedSolitonDist]
  set y : ℝ := (1 / 2) * p + (3 / 10) * p ^ 2 + (1 / 5) * p ^ 3
  set x : ℝ := (4 / 5) * (5 / 2) * y
  have hx_eq : x = 2 * y := by dsimp only [x]; ring
  have hy_pos : 0 < y := by positivity
  have hy_lt1 : y < 1 := by
    dsimp only [y]
    have hp2 : p ^ 2 < 1 := pow_lt_one₀ hp0.le hp1 (by decide)
    have hp3 : p ^ 3 < 1 := pow_lt_one₀ hp0.le hp1 (by decide)
    linarith
  have htheta2 : (2 : ℝ) / 27 < intraSlotDecodingProb 2 2 2 1 := by
    rw [intraSlotDecodingProb_eq_repairedThetaFormula one_le_two zero_lt_two one_le_two
      zero_le_one (by norm_num), repairedThetaFormula_def]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    have hform :
        ((Nat.factorial (2 - 1) : ℝ) / (Nat.factorial (2 - 1) : ℝ)) *
            Real.exp (((2 : ℕ) : ℝ) * 1 - ((2 - 1 : ℕ) : ℝ) * 1 * thetaBar 2 1 -
              (2 : ℝ)⁻¹ * (thetaBar 2 1 - 1)) /
            (thetaBar 2 1) ^ (((2 : ℕ) : ℝ) - (((1 : ℕ) : ℝ) + 1) / 2) +
          ((Nat.factorial (2 - 1) : ℝ) / (Nat.factorial (2 - 2) : ℝ)) *
            Real.exp (((2 : ℕ) : ℝ) * 1 - ((2 - 2 : ℕ) : ℝ) * 1 * thetaBar 2 2 -
              (2 : ℝ)⁻¹ * (thetaBar 2 2 - 1)) /
            (thetaBar 2 2) ^ (((2 : ℕ) : ℝ) - (((2 : ℕ) : ℝ) + 1) / 2) =
        (2 / 3) * Real.exp (-2) := by
      rw [thetaBar_def, thetaBar_def]
      simp only [Nat.reduceSub, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero,
        Nat.cast_ofNat, div_one, one_mul, zero_mul, sub_zero]
      norm_num
      ring
    rw [hform]
    have hexp_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp2_lt9 : Real.exp 2 < 9 := by
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      rw [h2]
      nlinarith [Real.exp_pos 1]
    have hinv_gt : (1 : ℝ) / 9 < Real.exp (-2) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 2) hexp2_lt9
    linarith
  have hs_summ : Summable fun n : ℕ ↦
      intraSlotDecodingProb (n + 1) 2 2 1 * x ^ n / (Nat.factorial n : ℝ) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖x‖) fun n ↦ ?_
    have hnn := intraSlotDecodingProb_nonneg (n + 1) 2 2 1
    have hle1 := intraSlotDecodingProb_le_one (n + 1) 2 2 1
    rw [norm_div, norm_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg _),
      norm_pow]
    calc
      intraSlotDecodingProb (n + 1) 2 2 1 * ‖x‖ ^ n / (Nat.factorial n : ℝ)
        ≤ 1 * ‖x‖ ^ n / (Nat.factorial n : ℝ) := by gcongr
      _ = ‖x‖ ^ n / (Nat.factorial n : ℝ) := by rw [one_mul]
  have hs_1 : Summable fun n : ℕ ↦
      intraSlotDecodingProb (n + 2) 2 2 1 * x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) :=
    (summable_nat_add_iff 1).mpr hs_summ
  have hs_2 : Summable fun n : ℕ ↦
      intraSlotDecodingProb (n + 3) 2 2 1 * x ^ (n + 2) / (Nat.factorial (n + 2) : ℝ) :=
    (summable_nat_add_iff 2).mpr hs_summ
  have htail_nn : 0 ≤ ∑' n : ℕ,
      intraSlotDecodingProb (n + 3) 2 2 1 * x ^ (n + 2) / (Nat.factorial (n + 2) : ℝ) := by
    refine tsum_nonneg fun n ↦ ?_
    exact div_nonneg (mul_nonneg (intraSlotDecodingProb_nonneg _ _ _ _)
      (pow_nonneg (by positivity) _)) (Nat.cast_nonneg _)
  have htheta1 : intraSlotDecodingProb 1 2 2 1 = 1 :=
    intraSlotDecodingProb_one_eq_one_of_le zero_lt_two zero_le_one (by norm_num)
  have hser_gt : 1 + (2 / 27) * x <
      ∑' n : ℕ, intraSlotDecodingProb (n + 1) 2 2 1 * x ^ n / (Nat.factorial n : ℝ) := by
    rw [tsum_eq_zero_add' hs_1, tsum_eq_zero_add' hs_2]
    have hterm0 : intraSlotDecodingProb (0 + 1) 2 2 1 * x ^ 0 / (Nat.factorial 0 : ℝ) = 1 := by
      simp [htheta1]
    have hterm1 :
        intraSlotDecodingProb (0 + 2) 2 2 1 * x ^ (0 + 1) / (Nat.factorial (0 + 1) : ℝ) =
          intraSlotDecodingProb 2 2 2 1 * x := by
      simp
    rw [hterm0, hterm1]
    have hmul_x : (2 / 27) * x < intraSlotDecodingProb 2 2 2 1 * x :=
      mul_lt_mul_of_pos_right htheta2 (by positivity)
    linarith
  have hexpy := one_add_cube_exp_bound hy_pos.le hy_lt1.le
  have hexpx : Real.exp x ≤ (1 + y + y ^ 2 / 2 + y ^ 3 / 3) ^ 2 := by
    have h2 : Real.exp x = (Real.exp y) ^ 2 := by
      rw [hx_eq, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    rw [h2]
    exact pow_le_pow_left₀ (Real.exp_pos y).le hexpy 2
  have hpoly : (1 - p) * (1 + y + y ^ 2 / 2 + y ^ 3 / 3) ^ 2 < 1 + (2 / 27) * x := by
    have hr_nn : 0 ≤ truncatedSolitonPoly1Tail p := by
      rw [truncatedSolitonPoly1Tail]
      positivity
    have hid :
        (1 + (2 / 27) * x) - (1 - p) * (1 + y + y ^ 2 / 2 + y ^ 3 / 3) ^ 2 =
          p * ((2 / 27 - (1 / 18) * p - (17 / 216) * p ^ 2 + (941 / 4800) * p ^ 3 +
            (239 / 1600) * p ^ 4) + truncatedSolitonPoly1Tail p) := by
      rw [truncatedSoliton_poly1_z p, truncatedSoliton_poly1_z_sq p, hx_eq]
      have hmul2 : (1 : ℝ) + (2 / 27 : ℝ) * (2 * y) = 1 + (4 / 27 : ℝ) * y := by ring
      rw [hmul2]
      exact truncatedSoliton_poly1_diff p
    have hhead_pos := truncatedSoliton_poly1_pos hp0 hp1
    have hsum_pos :
        0 < (2 / 27 - (1 / 18) * p - (17 / 216) * p ^ 2 + (941 / 4800) * p ^ 3 +
          (239 / 1600) * p ^ 4) + truncatedSolitonPoly1Tail p :=
      add_pos_of_pos_of_nonneg hhead_pos hr_nn
    have hprod_pos : 0 < p * ((2 / 27 - (1 / 18) * p - (17 / 216) * p ^ 2 +
        (941 / 4800) * p ^ 3 + (239 / 1600) * p ^ 4) + truncatedSolitonPoly1Tail p) :=
      mul_pos hp0 hsum_pos
    exact sub_pos.mp (hid ▸ hprod_pos)
  have hmain : (1 - p) * Real.exp x <
      ∑' n : ℕ, intraSlotDecodingProb (n + 1) 2 2 1 * x ^ n / (Nat.factorial n : ℝ) := by
    have h1 : (1 - p) * Real.exp x ≤ (1 - p) * (1 + y + y ^ 2 / 2 + y ^ 3 / 3) ^ 2 :=
      mul_le_mul_of_nonneg_left hexpx (sub_nonneg.mpr hp1.le)
    exact (h1.trans_lt hpoly).trans hser_gt
  have hneg_eq : -(4 / 5 : ℝ) * (5 / 2) *
      ((1 / 2) * p + (3 / 10) * p ^ 2 + (1 / 5) * p ^ 3) = -x := by
    dsimp only [x, y]
    ring
  rw [hneg_eq]
  have hmul_exp := mul_lt_mul_of_pos_left hmain (Real.exp_pos (-x))
  have hcancel : Real.exp (-x) * ((1 - p) * Real.exp x) = 1 - p := by
    calc
      Real.exp (-x) * ((1 - p) * Real.exp x)
        = (1 - p) * (Real.exp (-x) * Real.exp x) := by ring
      _ = (1 - p) * 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = 1 - p := mul_one _
  rw [hcancel] at hmul_exp
  exact sub_lt_comm.mp hmul_exp

/-- Any lower fixed-point witness `p_0 \in [0, 1]` satisfying `p_0 \le f(L_a, \lambda(p_0))`
lower-bounds the density evolution limit `p_\infty`. -/
theorem le_deLimit_of_le_slotFailureMap (D : DegreeDistribution) {ρ₀ γ_th ν L_a p₀ : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) (hL : 0 ≤ L_a)
    (hp_nn : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
    (hfix : p₀ ≤ slotFailureMap D ρ₀ γ_th ν L_a (D.edgeDegreePoly p₀)) :
    p₀ ≤ deLimit D ρ₀ γ_th ν L_a := by
  have hseq : ∀ i : ℕ, p₀ ≤ deSlotFailureSeq D ρ₀ γ_th ν L_a i := by
    intro i
    induction i with
    | zero =>
      change p₀ ≤ slotFailureMap D ρ₀ γ_th ν L_a 1
      have hlam_nn : 0 ≤ D.edgeDegreePoly p₀ := D.edgeDegreePoly_nonneg hp_nn
      exact hfix.trans
        (slotFailureMap_mono D hρ hγ hν hL hlam_nn (D.edgeDegreePoly_le_one hp_nn hp1))
    | succ k ih =>
      rw [deSlotFailureSeq_eq, deUserFailureSeq_succ]
      have hlam_nn : 0 ≤ D.edgeDegreePoly p₀ := D.edgeDegreePoly_nonneg hp_nn
      have hlam_le :
          D.edgeDegreePoly p₀ ≤ D.edgeDegreePoly (deSlotFailureSeq D ρ₀ γ_th ν L_a k) :=
        D.edgeDegreePoly_mono hp_nn ih
      exact hfix.trans (slotFailureMap_mono D hρ hγ hν hL hlam_nn hlam_le)
  rw [deLimit_def]
  exact le_ciInf hseq

private lemma slotFailureMap_ge_of_multiUser_ub (D : DegreeDistribution) {ρ₀ γ_th ν L_a q : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : ρ₀⁻¹ * γ_th ≤ ν) (hL : 0 ≤ L_a) (hq : 0 ≤ q) :
    1 - Real.exp (-L_a * D.avgRepetitionFactor * q) -
        2 * Real.exp (ν - γ_th * (ρ₀⁻¹ + ν)) ≤
      slotFailureMap D ρ₀ γ_th ν L_a q := by
  rw [slotFailureMap_def]
  set x : ℝ := L_a * D.avgRepetitionFactor * q
  set eps : ℝ := 2 * Real.exp (ν - γ_th * (ρ₀⁻¹ + ν))
  have hx0 : 0 ≤ x := mul_nonneg (mul_nonneg hL D.avgRepetitionFactor_pos.le) hq
  have hν0 : 0 ≤ ν := (mul_nonneg (inv_nonneg.mpr hρ.le) (by linarith)).trans hν
  have heps_nn : 0 ≤ eps := by positivity
  have htheta1 : intraSlotDecodingProb 1 ρ₀ γ_th ν = 1 :=
    intraSlotDecodingProb_one_eq_one_of_le hρ hν0 hν
  have htheta2 : intraSlotDecodingProb 2 ρ₀ γ_th ν ≤ eps :=
    intraSlotDecodingProb_two_le_above hρ hγ hν
  let g : ℕ → ℝ := fun n ↦
    (if n = 0 then (1 : ℝ) else 0) + eps * (x ^ n / (Nat.factorial n : ℝ))
  have h0_summ : Summable fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [ite_eq_right (by simpa using hn)]
  have hg_summ : Summable g := h0_summ.add ((Real.summable_pow_div_factorial x).mul_left eps)
  have hf_summ : Summable fun n : ℕ ↦
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖x‖) fun n ↦ ?_
    have hnn := intraSlotDecodingProb_nonneg (n + 1) ρ₀ γ_th ν
    have hle1 := intraSlotDecodingProb_le_one (n + 1) ρ₀ γ_th ν
    rw [norm_div, norm_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Nat.cast_nonneg _),
      norm_pow]
    calc
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * ‖x‖ ^ n / (Nat.factorial n : ℝ)
        ≤ 1 * ‖x‖ ^ n / (Nat.factorial n : ℝ) := by gcongr
      _ = ‖x‖ ^ n / (Nat.factorial n : ℝ) := by rw [one_mul]
  have hterm : ∀ n : ℕ,
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ) ≤ g n := by
    intro n
    rcases n with _ | m
    · simp only [g, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte,
        htheta1, mul_one, le_add_iff_nonneg_right]
      exact heps_nn
    · simp only [g, Nat.succ_ne_zero, ↓reduceIte, zero_add]
      have hant : intraSlotDecodingProb (m + 2) ρ₀ γ_th ν ≤ intraSlotDecodingProb 2 ρ₀ γ_th ν :=
        intraSlotDecodingProb_antitone hρ hγ hν0 (by decide) (by omega)
      have hle_eps : intraSlotDecodingProb (m + 2) ρ₀ γ_th ν ≤ eps := hant.trans htheta2
      have hpow_nn : 0 ≤ x ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) :=
        div_nonneg (pow_nonneg hx0 _) (Nat.cast_nonneg _)
      calc
        intraSlotDecodingProb (m + 1 + 1) ρ₀ γ_th ν * x ^ (m + 1) /
            (Nat.factorial (m + 1) : ℝ)
          = intraSlotDecodingProb (m + 2) ρ₀ γ_th ν *
              (x ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by ring
        _ ≤ eps * (x ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hle_eps hpow_nn
  have htsum_le : (∑' n : ℕ,
      intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)) ≤
      1 + eps * Real.exp x := by
    have h0_sum : (∑' n : ℕ, if n = 0 then (1 : ℝ) else 0) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        simp [hn]
    calc
      ∑' n : ℕ, intraSlotDecodingProb (n + 1) ρ₀ γ_th ν * x ^ n / (Nat.factorial n : ℝ)
        ≤ ∑' n : ℕ, g n := Summable.tsum_le_tsum hterm hf_summ hg_summ
      _ = (∑' n : ℕ, if n = 0 then (1 : ℝ) else 0) +
            ∑' n : ℕ, eps * (x ^ n / (Nat.factorial n : ℝ)) :=
          Summable.tsum_add h0_summ ((Real.summable_pow_div_factorial x).mul_left eps)
      _ = 1 + eps * Real.exp x := by
          rw [h0_sum, tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hneg : Real.exp (-L_a * D.avgRepetitionFactor * q) = Real.exp (-x) := by
    congr 1
    dsimp only [x]
    ring
  rw [hneg]
  have hmul := mul_le_mul_of_nonneg_left htsum_le (Real.exp_pos (-x)).le
  have hprod_eq : Real.exp (-x) * (1 + eps * Real.exp x) = Real.exp (-x) + eps := by
    calc
      Real.exp (-x) * (1 + eps * Real.exp x)
        = Real.exp (-x) + eps * (Real.exp (-x) * Real.exp x) := by ring
      _ = Real.exp (-x) + eps * 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = Real.exp (-x) + eps := by rw [mul_one]
  linarith

private lemma truncatedSoliton_two_two_one_zero :
    deLimit truncatedSolitonDist 2 2 1 (4 / 5) = 0 := by
  refine deLimit_eq_zero_of_contraction truncatedSolitonDist zero_lt_two one_le_two zero_le_one
    (by norm_num) fun p hp ↦ ?_
  exact truncatedSoliton_two_two_one_contraction hp.1 hp.2

private lemma truncatedSoliton_two_two_nine_pos :
    (2 : ℝ) / 5 ≤ deLimit truncatedSolitonDist 2 2 9 (79 / 100) := by
  refine le_deLimit_of_le_slotFailureMap truncatedSolitonDist zero_lt_two one_le_two
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  have hlb := slotFailureMap_ge_of_multiUser_ub truncatedSolitonDist zero_lt_two one_le_two
    (by norm_num : (2 : ℝ)⁻¹ * 2 ≤ 9) (by norm_num : (0 : ℝ) ≤ 79 / 100)
    (truncatedSolitonDist.edgeDegreePoly_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5))
  rw [edgeDegreePoly_truncatedSolitonDist] at hlb ⊢
  rw [avgRepetitionFactor_truncatedSolitonDist] at hlb
  set x : ℝ := (79 / 100 : ℝ) * (5 / 2) *
    ((1 / 2) * (2 / 5) + (3 / 10) * (2 / 5) ^ 2 + (1 / 5) * (2 / 5) ^ 3)
  have hx_eq : x = 12877 / 25000 := by dsimp only [x]; norm_num
  have hx0 : 0 ≤ x := by rw [hx_eq]; norm_num
  have hexp_x : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx0 4
    have h4 : (∑ i ∈ Finset.range 4, x ^ i / (Nat.factorial i : ℝ)) =
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      norm_num
    linarith
  have hexp_neg_x : Real.exp (-x) ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) hexp_x
  have hexp1 : (5 : ℝ) / 2 ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg zero_le_one 3
    have h3 : (∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 5 / 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    linarith
  have hexp10 : (2000 : ℝ) ≤ Real.exp 10 := by
    have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpow : ((5 : ℝ) / 2) ^ 10 ≤ (Real.exp 1) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) hexp1 10
    have hnum : (2000 : ℝ) ≤ ((5 : ℝ) / 2) ^ 10 := by norm_num
    linarith
  have heps_ub : 2 * Real.exp (9 - 2 * ((2 : ℝ)⁻¹ + 9)) ≤ 1 / 1000 := by
    have heq : (9 : ℝ) - 2 * ((2 : ℝ)⁻¹ + 9) = -10 := by norm_num
    rw [heq, Real.exp_neg]
    have hinv : (Real.exp 10)⁻¹ ≤ (2000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp10
    linarith
  have hneg_eq : -(79 / 100 : ℝ) * (5 / 2) *
      ((1 / 2) * (2 / 5) + (3 / 10) * (2 / 5) ^ 2 + (1 / 5) * (2 / 5) ^ 3) = -x := by
    dsimp only [x]; ring
  rw [hneg_eq] at hlb
  rw [hx_eq] at hlb hexp_neg_x
  norm_num at hexp_neg_x
  linarith

/-- Counterexample refuting unconditional high-load PLR containment under `g(L, L_{\mathrm{tgt}})`
for `L_{\mathrm{tgt}} < L^*`: on `truncatedSolitonDist`
at `(\rho_0, \gamma_{\mathrm{th}}) = (2, 2)`, `L_{\mathrm{tgt}} = (79 / 100) \exp(1)` gives
`L_{\mathrm{tgt}} < L^*` and `\mathsf{PLR}_{a,\mathrm{tgt}} = 0`, yet
`L = (79 / 100) \exp(9) \ge L_{\mathrm{tgt}}` gives `0 < \mathsf{PLR}_a(L)`. -/
theorem erratum_optimalCensorThreshold_plr_counterexample :
    let L_tgt : ℝ := (79 / 100 : ℝ) * Real.exp 1
    let L : ℝ := (79 / 100 : ℝ) * Real.exp 9
    L_tgt < systemInflectionLoad truncatedSolitonDist 2 2 ((2 : ℝ)⁻¹ * 2) ∧
      targetActivePLR truncatedSolitonDist 2 2 L_tgt = 0 ∧
      L_tgt ≤ L ∧
      targetActivePLR truncatedSolitonDist 2 2 L_tgt <
        asymptoticActivePLR truncatedSolitonDist 2 2 (optimalCensorThreshold 2 2 L_tgt L)
          (asymptoticActiveLoad (optimalCensorThreshold 2 2 L_tgt L) L) := by
  dsimp only
  set L_tgt : ℝ := (79 / 100 : ℝ) * Real.exp 1
  set L : ℝ := (79 / 100 : ℝ) * Real.exp 9
  have hth_eq : (2 : ℝ)⁻¹ * 2 = 1 := by norm_num
  have hmem : (4 / 5 : ℝ) ∈ zeroActivePLRSet truncatedSolitonDist 2 2 1 := by
    refine ⟨by norm_num, ?_⟩
    rw [asymptoticActivePLR_def, truncatedSoliton_two_two_one_zero,
      truncatedSolitonDist.nodeDegreePoly_zero]
  have hinf_ge : (4 / 5 : ℝ) ≤ activeInflectionLoad truncatedSolitonDist 2 2 1 :=
    le_csSup
      (bddAbove_zeroActivePLRSet truncatedSolitonDist zero_lt_two one_le_two zero_le_one) hmem
  have hLtgt_lt : L_tgt < systemInflectionLoad truncatedSolitonDist 2 2 ((2 : ℝ)⁻¹ * 2) := by
    rw [hth_eq, systemInflectionLoad_def, lt_div_iff₀ (Real.exp_pos (-1))]
    have hcancel : L_tgt * Real.exp (-1) = 79 / 100 := by
      dsimp only [L_tgt]
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have hLtgt_pos : 0 < L_tgt := by dsimp only [L_tgt]; positivity
  have hLtgt_le_L : L_tgt ≤ L := by
    dsimp only [L_tgt, L]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num)
  have hplr_tgt0 : targetActivePLR truncatedSolitonDist 2 2 L_tgt = 0 := by
    rw [targetActivePLR_def, targetActiveLoad_def, hth_eq]
    have hcancel : L_tgt * Real.exp (-1) = 79 / 100 := by
      dsimp only [L_tgt]
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [hcancel]
    exact asymptoticActivePLR_eq_zero_of_lt_activeInflectionLoad truncatedSolitonDist
      zero_lt_two one_le_two zero_le_one (by norm_num) (by linarith)
  have hnu_L : optimalCensorThreshold 2 2 L_tgt L = 9 := by
    rw [optimalCensorThreshold_ge 2 2 hLtgt_le_L, hth_eq]
    have hdiv : L / L_tgt = Real.exp 8 := by
      dsimp only [L, L_tgt]
      rw [mul_div_mul_left _ _ (by norm_num), ← Real.exp_sub]
      norm_num
    rw [hdiv, Real.log_exp]
    norm_num
  have hLa_L : asymptoticActiveLoad (optimalCensorThreshold 2 2 L_tgt L) L = 79 / 100 := by
    rw [hnu_L, asymptoticActiveLoad_def]
    dsimp only [L]
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hplr_L_pos : 0 < asymptoticActivePLR truncatedSolitonDist 2 2
      (optimalCensorThreshold 2 2 L_tgt L)
      (asymptoticActiveLoad (optimalCensorThreshold 2 2 L_tgt L) L) := by
    have harg : asymptoticActiveLoad (optimalCensorThreshold 2 2 L_tgt L) L = 79 / 100 := hLa_L
    rw [harg, hnu_L, asymptoticActivePLR_def]
    exact truncatedSolitonDist.nodeDegreePoly_pos_of_pos
      (lt_of_lt_of_le (by norm_num) truncatedSoliton_two_two_nine_pos)
  exact ⟨hLtgt_lt, hplr_tgt0, hLtgt_le_L, by linarith⟩

/-- Counterexample refuting above-threshold throughput invariance with respect to active load:
at `(\rho_0, \gamma_{\mathrm{th}}) = (2, 2)` and fixed active load `L_a = 79 / 100`, raising `\nu`
from `1 = \rho_0^{-1}\gamma_{\mathrm{th}}` to `9` strictly increases `\mathsf{PLR}_a` and strictly
decreases throughput. -/
theorem erratum_highThreshold_throughput_counterexample :
    (2 : ℝ)⁻¹ * 2 ≤ 1 ∧ (1 : ℝ) < 9 ∧
      asymptoticActivePLR truncatedSolitonDist 2 2 1 (79 / 100) <
        asymptoticActivePLR truncatedSolitonDist 2 2 9 (79 / 100) ∧
      asymptoticThroughputOfActiveLoad truncatedSolitonDist 2 2 9 (79 / 100) <
        asymptoticThroughputOfActiveLoad truncatedSolitonDist 2 2 1 (79 / 100) := by
  have hmem : (4 / 5 : ℝ) ∈ zeroActivePLRSet truncatedSolitonDist 2 2 1 := by
    refine ⟨by norm_num, ?_⟩
    rw [asymptoticActivePLR_def, truncatedSoliton_two_two_one_zero,
      truncatedSolitonDist.nodeDegreePoly_zero]
  have hinf_ge : (4 / 5 : ℝ) ≤ activeInflectionLoad truncatedSolitonDist 2 2 1 :=
    le_csSup
      (bddAbove_zeroActivePLRSet truncatedSolitonDist zero_lt_two one_le_two zero_le_one) hmem
  have hplr1 : asymptoticActivePLR truncatedSolitonDist 2 2 1 (79 / 100) = 0 :=
    asymptoticActivePLR_eq_zero_of_lt_activeInflectionLoad truncatedSolitonDist
      zero_lt_two one_le_two zero_le_one (by norm_num) (by linarith)
  have hplr9 : 0 < asymptoticActivePLR truncatedSolitonDist 2 2 9 (79 / 100) := by
    rw [asymptoticActivePLR_def]
    exact truncatedSolitonDist.nodeDegreePoly_pos_of_pos
      (lt_of_lt_of_le (by norm_num) truncatedSoliton_two_two_nine_pos)
  have hthpt : asymptoticThroughputOfActiveLoad truncatedSolitonDist 2 2 9 (79 / 100) <
      asymptoticThroughputOfActiveLoad truncatedSolitonDist 2 2 1 (79 / 100) := by
    rw [asymptoticThroughputOfActiveLoad_def, asymptoticThroughputOfActiveLoad_def]
    nlinarith
  exact ⟨by norm_num, by norm_num, by linarith, hthpt⟩

/-- For any positive active load `L_a > 0`, `0 < \rho_0`, and `0 \le \nu`, the active-load
throughput `\mathcal{T}_a(\nu, L_a)` is strictly positive. -/
theorem asymptoticThroughputOfActiveLoad_pos_of_pos (D : DegreeDistribution) {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (γ_th : ℝ) {ν : ℝ} (hν : 0 ≤ ν) {L_a : ℝ} (hLa : 0 < L_a) :
    0 < asymptoticThroughputOfActiveLoad D ρ₀ γ_th ν L_a := by
  rw [asymptoticThroughputOfActiveLoad_def]
  exact mul_pos hLa (sub_pos.mpr (asymptoticActivePLR_lt_one D hρ γ_th hν hLa.le))

/-- When `0 \le \nu < \rho_0^{-1}\gamma_{\mathrm{th}}`, `L_a^*(\nu) = 0` and throughput strictly
increases from `L_a^* = 0` to every `L_a > 0`, refuting monotone decrease for `L_a \ge L_a^*`. -/
theorem erratum_nu_lt_throughput_increases (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) (hν_lt : ν < ρ₀⁻¹ * γ_th)
    {L_a : ℝ} (hLa : 0 < L_a) :
    activeInflectionLoad D ρ₀ γ_th ν = 0 ∧
      asymptoticThroughputOfActiveLoad D ρ₀ γ_th ν (activeInflectionLoad D ρ₀ γ_th ν) <
        asymptoticThroughputOfActiveLoad D ρ₀ γ_th ν L_a := by
  have h0 := activeInflectionLoad_eq_zero_of_nu_lt D hρ hγ hν hν_lt
  refine ⟨h0, ?_⟩
  rw [h0, asymptoticThroughputOfActiveLoad_def, zero_mul]
  exact asymptoticThroughputOfActiveLoad_pos_of_pos D hρ γ_th hν hLa

/-- Below the threshold active inflection load `L_a^*(\rho_0^{-1}\gamma_{\mathrm{th}})`, the
censor threshold `\nu = \rho_0^{-1}\gamma_{\mathrm{th}}` maximizes active-load throughput across
all `\nu : \mathbb{R}`. -/
theorem asymptoticThroughputOfActiveLoad_le_at_threshold (D : DegreeDistribution) {ρ₀ γ_th : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (ν : ℝ) {L_a : ℝ} (hLa : 0 ≤ L_a)
    (hLa_lt : L_a < activeInflectionLoad D ρ₀ γ_th (ρ₀⁻¹ * γ_th)) :
    asymptoticThroughputOfActiveLoad D ρ₀ γ_th ν L_a ≤
      asymptoticThroughputOfActiveLoad D ρ₀ γ_th (ρ₀⁻¹ * γ_th) L_a := by
  have hν_th : 0 ≤ ρ₀⁻¹ * γ_th := mul_nonneg (inv_nonneg.mpr hρ.le) (by linarith)
  have hplr0 := asymptoticActivePLR_eq_zero_of_lt_activeInflectionLoad D hρ hγ hν_th hLa hLa_lt
  rw [asymptoticThroughputOfActiveLoad_def, asymptoticThroughputOfActiveLoad_def, hplr0, sub_zero,
    mul_one]
  have hplr_nn := asymptoticActivePLR_nonneg D ρ₀ γ_th ν hLa
  exact mul_le_of_le_one_right hLa (sub_le_self 1 hplr_nn)

/-- Below `L_a^*(\rho_0^{-1}\gamma_{\mathrm{th}})`, any sub-threshold threshold
`0 \le \nu < \rho_0^{-1}\gamma_{\mathrm{th}}` achieves strictly lower active-load throughput than
`\nu = \rho_0^{-1}\gamma_{\mathrm{th}}` whenever `L_a > 0`. -/
theorem asymptoticThroughputOfActiveLoad_lt_at_threshold (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : 0 ≤ ν) (hν_lt : ν < ρ₀⁻¹ * γ_th) {L_a : ℝ}
    (hLa : 0 < L_a) (hLa_lt : L_a < activeInflectionLoad D ρ₀ γ_th (ρ₀⁻¹ * γ_th)) :
    asymptoticThroughputOfActiveLoad D ρ₀ γ_th ν L_a <
      asymptoticThroughputOfActiveLoad D ρ₀ γ_th (ρ₀⁻¹ * γ_th) L_a := by
  have hν_th : 0 ≤ ρ₀⁻¹ * γ_th := mul_nonneg (inv_nonneg.mpr hρ.le) (by linarith)
  have hplr0 := asymptoticActivePLR_eq_zero_of_lt_activeInflectionLoad D hρ hγ hν_th hLa.le hLa_lt
  have hplr_pos := asymptoticActivePLR_pos_of_nu_lt D hρ hγ hν hν_lt hLa.le
  rw [asymptoticThroughputOfActiveLoad_def, asymptoticThroughputOfActiveLoad_def, hplr0, sub_zero,
    mul_one]
  exact mul_lt_of_lt_one_right hLa (sub_lt_self 1 hplr_pos)

/-- For `0 \le L < L^*(\rho_0^{-1}\gamma_{\mathrm{th}})`, increasing `\nu` above
`\rho_0^{-1}\gamma_{\mathrm{th}}` cannot improve total system throughput. -/
theorem asymptoticThroughput_le_at_threshold_of_le (D : DegreeDistribution) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν : ρ₀⁻¹ * γ_th ≤ ν) {L : ℝ} (hL : 0 ≤ L)
    (hL_lt : L < systemInflectionLoad D ρ₀ γ_th (ρ₀⁻¹ * γ_th)) :
    asymptoticThroughput D ρ₀ γ_th ν L ≤
      asymptoticThroughput D ρ₀ γ_th (ρ₀⁻¹ * γ_th) L := by
  have hν_th : 0 ≤ ρ₀⁻¹ * γ_th := mul_nonneg (inv_nonneg.mpr hρ.le) (by linarith)
  have hthpt := asymptoticThroughput_eq_of_lt_systemInflectionLoad D hρ hγ hν_th hL hL_lt
  calc
    asymptoticThroughput D ρ₀ γ_th ν L
      ≤ asymptoticActiveLoad ν L := asymptoticThroughput_le_activeLoad D ρ₀ γ_th ν hL
    _ = L * Real.exp (-ν) := asymptoticActiveLoad_def ν L
    _ ≤ L * Real.exp (-(ρ₀⁻¹ * γ_th)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hν)) hL
    _ = asymptoticActiveLoad (ρ₀⁻¹ * γ_th) L := (asymptoticActiveLoad_def _ _).symm
    _ = asymptoticThroughput D ρ₀ γ_th (ρ₀⁻¹ * γ_th) L := hthpt.symm

end Papers.arxiv_2302_12489
