module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Justin Eilertsen, Santiago Schnell, and Sebastian Walcher, "Rigorous estimates for the quasi-steady
state approximation of the Michaelis--Menten reaction mechanism at low enzyme concentrations",
arXiv:2305.12602 (staged 2023-05-21), https://arxiv.org/abs/2305.12602. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_12602.SlowDynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# General Slow-Phase Error, Early QSSA Bounds, and Optimality Conjecture

Formalization of Sections 3.3.2–3.3.3 (with `\eqref{optimalguess}` and `Remark~\ref{Ef}`) of
Eilertsen, Schnell, and Walcher (2023):
1. Perturbed slow-phase error from `(t̃, s^*)` (`Proposition~\ref{unhappypropvar}`, `Remark`
   (a)–(b)) and specialization at `t̃ = t_u^\dagger(q)`, `s^* = s₀` (`Corollary~\ref{fullerrcor}`).
2. Early-QSSA bounds on `[0, t_cross]` starting at `(0, s₀)` (`Proposition~\ref{epsorderprop}`).
3. Global `[0, ∞)` `O(ε_{SSl})` bounds (`Remark~\ref{estimate}`(c)), conjecture `ε_{opt}`
   (`\eqref{optimalguess}`), and `η`, `\bar{Θ}` identities (`Remark~\ref{Ef}`).

## Main declarations

- `IsMMSolution.unhappypropvar`, `IsMMSolution.unhappypropvar_s0`,
  `IsMMSolution.fullerrcor_of_tCross_le`, `IsMMSolution.fullerrcor`.
- `IsMMSolution.s_le_reducedFrom_zero`, `IsMMSolution.epsorderprop_a`,
  `IsMMSolution.epsorderprop_b_of_tCross_le`, `IsMMSolution.epsorderprop_b`.
- `IsReducedMMSolFrom.mono_init`, `IsMMSolution.global_earlyQSS_error_le`,
  `IsMMSolution.global_earlyQSS_error_criteria`, `OptimalGlobalErrorConjecture`.
- `etaFactor_pos`, `etaFactor_lt_one`, `etaFactor_eq_epsOpt_div_epsSSl`,
  `normSpecificity_pos`, `normSpecificity_lt_one`, `etaFactor_eq_one_sub_normSpecificity_div`.

## Formalization Notes

None for the statements in this module. (Intermediate proof lines of
`Proposition~\ref{epsorderprop}` write `e₀ - c` for `e₀ - g(z)` and omit `-` signs in the
lower inequality and exponential for `L = c - g(s)`; `\eqref{ZSineq}`, `\eqref{normER}`,
`\eqref{normERfin}`, and `\eqref{normERfinup}` hold as stated and are proved cleanly.)
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2305_12602

namespace Kinetics

/-! ### 1. General Slow-Phase Estimates (`Proposition~\ref{unhappypropvar}`) -/

private lemma isReducedMMSolFrom_iff_shifted (p : Kinetics) (t0 z0 : ℝ) (y : ℝ → ℝ) :
    p.IsReducedMMSolFrom t0 z0 y ↔ IsShiftedReducedSol p.km p.vInfty t0 z0 y := by
  rw [p.isReducedMMSolFrom_def, isShiftedReducedSol_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ ?_
  simp only [p.reducedDrift_def, add_comm p.km]

/-- General slow-phase approximation error (`Proposition~\ref{unhappypropvar}` and `Remark` (a)):
for `t̃ ≥ t_cross`, `s^* > 0`, and `ξ` solving the reduced Michaelis--Menten equation from
`(t̃, s^*)`, `|ξ(t) - s̲(t)|` decays exponentially and `|ξ(t) - s(t)|` is bounded by
`|s^* - s(t̃)| + s₀ ε_L` and `|s^* - s(t̃)| + s₀ ε_W` for all `t ≥ t̃`. -/
theorem IsMMSolution.unhappypropvar {p : Kinetics} {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    {tTilde sStar t : ℝ} (htilde : h.tCross ≤ tTilde) (hsStar : 0 < sStar)
    {xi : ℝ → ℝ} (hxi : p.IsReducedMMSolFrom tTilde sStar xi) (ht : tTilde ≤ t) :
    let sUnder := p.lambertReducedSol 1 tTilde (s tTilde)
    |xi t - sUnder t| ≤
      |sStar - s tTilde| *
        Real.exp (-(p.km * p.vInfty / (max sStar (s tTilde) + p.km) ^ 2) * (t - tTilde)) ∧
    |xi t - sUnder t| ≤ |sStar - s tTilde| ∧
    |xi t - s t| ≤ |sStar - s tTilde| + p.s0 * p.epsL ∧
    |xi t - s t| ≤ |sStar - s tTilde| + p.s0 * p.epsW := by
  intro sUnder
  have hsUnder : p.IsReducedMMSolFrom tTilde (s tTilde) sUnder :=
    p.isReducedMMSolFrom_lambertReducedSol (h.s_pos (h.tCross_pos.le.trans htilde)) tTilde
  have hdiff :
      |xi t - sUnder t| ≤
        |sStar - s tTilde| *
          Real.exp (-(p.km * p.vInfty / (max sStar (s tTilde) + p.km) ^ 2) * (t - tTilde)) ∧
      |xi t - sUnder t| ≤ |sStar - s tTilde| := by
    rcases lt_trichotomy sStar (s tTilde) with hlt | heq | hgt
    · have hsc := slowestlem_c p.km_pos p.vInfty_pos hlt
        ((isReducedMMSolFrom_iff_shifted p tTilde sStar xi).mp hxi)
        ((isReducedMMSolFrom_iff_shifted p tTilde (s tTilde) sUnder).mp hsUnder) t ht
      rw [abs_sub_comm, abs_of_pos hsc.1, abs_sub_comm sStar (s tTilde),
        abs_of_pos (sub_pos.mpr hlt), max_eq_right hlt.le]
      exact ⟨hsc.2.1, hsc.2.1.trans hsc.2.2⟩
    · subst heq
      rw [hxi.eqOn hsUnder ht, sub_self, abs_zero, sub_self, abs_zero, zero_mul]
      exact ⟨le_rfl, le_rfl⟩
    · have hsc := slowestlem_c p.km_pos p.vInfty_pos hgt
        ((isReducedMMSolFrom_iff_shifted p tTilde (s tTilde) sUnder).mp hsUnder)
        ((isReducedMMSolFrom_iff_shifted p tTilde sStar xi).mp hxi) t ht
      rw [abs_of_pos hsc.1, abs_of_pos (sub_pos.mpr hgt), max_eq_left hgt.le]
      exact ⟨hsc.2.1, hsc.2.1.trans hsc.2.2⟩
  have hL := h.s_sub_lambertReducedSol_le_s0_epsL htilde ht
  have hW := h.s_sub_lambertReducedSol_le_s0_epsW htilde ht
  have htri : |xi t - s t| ≤ |xi t - sUnder t| + (s t - sUnder t) := by
    rw [← abs_of_nonneg hL.1, abs_sub_comm (s t) (sUnder t)]
    exact abs_sub_le (xi t) (sUnder t) (s t)
  exact ⟨hdiff.1, hdiff.2, by linarith [hdiff.2, hL.2], by linarith [hdiff.2, hW.2.1, hW.2.2]⟩

/-- Specialization of `Proposition~\ref{unhappypropvar}` (`Remark` (b)) to `s^* = s₀`. -/
theorem IsMMSolution.unhappypropvar_s0 {p : Kinetics} {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    {tTilde t : ℝ} (htilde : h.tCross ≤ tTilde) {xi : ℝ → ℝ}
    (hxi : p.IsReducedMMSolFrom tTilde p.s0 xi) (ht : tTilde ≤ t) :
    let sUnder := p.lambertReducedSol 1 tTilde (s tTilde)
    |xi t - sUnder t| ≤
      (p.s0 - s tTilde) * Real.exp (-(p.km * p.vInfty / (p.s0 + p.km) ^ 2) * (t - tTilde)) ∧
    |xi t - sUnder t| ≤ p.s0 - s tTilde ∧
    |xi t - s t| ≤ (p.s0 - s tTilde) + p.s0 * p.epsL ∧
    |xi t - s t| ≤ (p.s0 - s tTilde) + p.s0 * p.epsW := by
  have hs_le : s tTilde ≤ p.s0 := h.s_le_s0 (h.tCross_pos.le.trans htilde)
  have hmain := h.unhappypropvar htilde p.hs0 hxi ht
  rwa [max_eq_left hs_le, abs_of_nonneg (sub_nonneg.mpr hs_le)] at hmain

/-- Normalized slow-phase error bound at `t̃ = t_u^\dagger(q)` with `ξ(t_u^\dagger(q)) = s₀`
whenever `t_cross ≤ t_u^\dagger(q)` (`Corollary~\ref{fullerrcor}` in sharp form). -/
theorem IsMMSolution.fullerrcor_of_tCross_le {p : Kinetics} {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    {q : ℝ} (hq0 : 0 < q) (htc : h.tCross ≤ p.tUDagger q) {xi : ℝ → ℝ}
    (hxi : p.IsReducedMMSolFrom (p.tUDagger q) p.s0 xi) {t : ℝ} (ht : p.tUDagger q ≤ t) :
    |xi t - s t| / p.s0 ≤
      p.epsSSl * (1 / q) *
        Real.log (1 + (1 / q) * (p.k1 * (p.km + p.s0) ^ 2 / (p.k2 * p.km)) * (1 / p.epsSSl)) +
      p.epsL ∧
    |xi t - s t| / p.s0 ≤
      p.epsSSl * (1 / q) *
        Real.log (1 + (1 / q) * (p.k1 * (p.km + p.s0) ^ 2 / (p.k2 * p.km)) * (1 / p.epsSSl)) +
      p.epsW := by
  have hu := h.unhappypropvar_s0 htc hxi ht
  have hloss := (h.initLoss_upper_bound hq0 htc).2
  rw [show (1 / q) * p.epsSSl * Real.log (1 + (p.cStar / q) * (1 / p.epsSSl)) =
    p.epsSSl * (1 / q) *
      Real.log (1 + (1 / q) * (p.k1 * (p.km + p.s0) ^ 2 / (p.k2 * p.km)) * (1 / p.epsSSl))
    by rw [p.cStar_def]; ring_nf] at hloss
  have hdiv : ∀ ε : ℝ, |xi t - s t| ≤ (p.s0 - s (p.tUDagger q)) + p.s0 * ε →
      |xi t - s t| / p.s0 ≤ (p.s0 - s (p.tUDagger q)) / p.s0 + ε := fun ε hε ↦ by
    rw [div_le_iff₀ p.hs0]
    linarith [show ((p.s0 - s (p.tUDagger q)) / p.s0 + ε) * p.s0 =
      (p.s0 - s (p.tUDagger q)) + p.s0 * ε by field_simp [p.hs0.ne']]
  exact ⟨by linarith [hdiv p.epsL hu.2.2.1], by linarith [hdiv p.epsW hu.2.2.2]⟩

/-- Explicit parameter-criteria version of `Corollary~\ref{fullerrcor}`: under the hypotheses of
`Proposition~\ref{uppertimeprop}`, `|ξ(t) - s(t)| / s₀` satisfies the explicit
`ε_{SSl} log(...) + ε_L` and `+ ε_W` upper bounds for all `t ≥ t_u^\dagger(q)`. -/
theorem IsMMSolution.fullerrcor {p : Kinetics} {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq1 : q < 1)
    (hq_cond : 4 * q * Real.log (1 / q) * Real.log (4 * p.cStar) < 1)
    (heps1 : p.epsSSl < Real.exp (-1))
    (heps2 : p.epsSSl ≤ (9 / 16 : ℝ) * (q * Real.log (1 / q)) ^ 2)
    {xi : ℝ → ℝ} (hxi : p.IsReducedMMSolFrom (p.tUDagger q) p.s0 xi)
    {t : ℝ} (ht : p.tUDagger q ≤ t) :
    |xi t - s t| / p.s0 ≤
      p.epsSSl * (1 / q) *
        Real.log (1 + (1 / q) * (p.k1 * (p.km + p.s0) ^ 2 / (p.k2 * p.km)) * (1 / p.epsSSl)) +
      p.epsL ∧
    |xi t - s t| / p.s0 ≤
      p.epsSSl * (1 / q) *
        Real.log (1 + (1 / q) * (p.k1 * (p.km + p.s0) ^ 2 / (p.k2 * p.km)) * (1 / p.epsSSl)) +
      p.epsW := by
  obtain ⟨-, htc_tU, htU_tUD⟩ := h.uppertime_criteria hq_half hq1 hq_cond heps1 heps2
  exact h.fullerrcor_of_tCross_le (by linarith) (htc_tU.trans htU_tUD) hxi ht

/-! ### 2. Early QSSA Error Bounds from `t = 0` (`Proposition~\ref{epsorderprop}`) -/

private lemma antitone_clampedReducedDrift {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {y₁ y₂ : ℝ} (hy : y₂ ≤ y₁) :
    (-c * max y₁ 0 / (max y₁ 0 + a)) - (-c * max y₂ 0 / (max y₂ 0 + a)) ≤ 0 := by
  set p₁ : ℝ := max y₁ 0; set p₂ : ℝ := max y₂ 0
  have hd₁ : 0 < p₁ + a := by linarith [le_max_right y₁ 0]
  have hd₂ : 0 < p₂ + a := by linarith [le_max_right y₂ 0]
  rw [show (-c * p₁ / (p₁ + a)) - (-c * p₂ / (p₂ + a)) =
    -(c * a * (p₁ - p₂)) / ((p₁ + a) * (p₂ + a)) by field_simp [hd₁.ne', hd₂.ne']; ring]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (mul_nonneg hc.le ha.le) (sub_nonneg.mpr (max_le_max_right 0 hy))))
    (mul_pos hd₁ hd₂).le

/-- Pre-crossing comparison (`Proposition~\ref{epsorderprop}`(a)): if `z` solves the reduced
Michaelis--Menten equation with `z(0) = s₀`, then `s(t) ≤ z(t)` for all `0 ≤ t ≤ t_cross`. -/
theorem IsMMSolution.s_le_reducedFrom_zero {p : Kinetics} {s c z : ℝ → ℝ}
    (h : p.IsMMSolution s c) (hz : p.IsReducedMMSolFrom 0 p.s0 z)
    {t : ℝ} (ht0 : 0 ≤ t) (htc : t ≤ h.tCross) : s t ≤ z t := by
  let F : ℝ → ℝ → ℝ := fun _ u ↦ -p.vInfty * max u 0 / (max u 0 + p.km)
  exact ODE.ode_comparison_le_of_le (a := 0) (b := t) (K := 0) (F := F) le_rfl
    (h.continuousOn_s.mono Icc_subset_Ici_self) (hz.continuousOn.mono Icc_subset_Ici_self)
    (fun r hr ↦ h.hasDerivAt_s hr.1) (fun r hr ↦ hz.hasDerivAt hr.1)
    (fun _ _ y₁ y₂ hy ↦ by
      simpa only [zero_mul] using antitone_clampedReducedDrift p.km_pos p.vInfty_pos hy)
    (fun r hr ↦ by
      have hsr_nn : 0 ≤ s r := h.s_nonneg hr.1.le
      have hcr_le := h.c_le_qssManifold_of_le_tCross hr.1.le (hr.2.le.trans htc)
      have hmono : p.mmDriftS (s r) (c r) ≤ p.mmDriftS (s r) (p.qssManifold (s r)) := by
        rw [p.mmDriftS_def, p.mmDriftS_def]
        nlinarith [mul_nonneg p.hk1.le hsr_nn, p.hkm1]
      rw [p.mmDriftS_qssManifold (by linarith [p.km_pos]), p.reducedDrift_def] at hmono
      dsimp only [F]; rwa [max_eq_left hsr_nn, add_comm (s r) p.km])
    (fun r hr ↦ by
      dsimp only [F]
      rw [max_eq_left (hz.pos hr.1.le).le, add_comm (z r) p.km, ← p.reducedDrift_def])
    (by rw [h.s_zero, hz.init]) t ⟨ht0, le_rfl⟩

private lemma qssDiff_ge_neg_exp_of_le_tCross {p : Kinetics} {s c : ℝ → ℝ}
    (h : p.IsMMSolution s c) {r : ℝ} (hr0 : 0 ≤ r) (hrc : r ≤ h.tCross) :
    -(p.s0 * p.epsSSl) * Real.exp (-p.k1 * (p.km + h.sCross) * r) ≤
      c r - p.qssManifold (s r) := by
  let β : ℝ := p.k1 * (p.km + h.sCross)
  let L : ℝ → ℝ := fun v ↦ c v - p.qssManifold (s v)
  have hlow := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg (q := fun _ ↦ β) hr0
    (fun v hv ↦ (h.hasDerivWithinAt_qssDiff_exact hv.1).continuousWithinAt.mono Icc_subset_Ici_self)
    continuousOn_const intervalIntegrable_const
    (fun v hv ↦ (h.hasDerivWithinAt_qssDiff_exact hv.1.le).hasDerivAt (Ici_mem_nhds hv.1))
    (fun v hv ↦ by
      have hv0 : 0 ≤ v := hv.1.le; have hvc : v ≤ h.tCross := hv.2.le.trans hrc
      have hLv : L v ≤ 0 := sub_nonpos.mpr (h.c_le_qssManifold_of_le_tCross hv0 hvc)
      have hs_ge : h.sCross ≤ s v := h.strictAntiOn_s.antitoneOn
        (mem_Ici.mpr hv0) (mem_Ici.mpr h.tCross_pos.le) hvc
      have hk_ge : β ≤ p.km1 + p.k2 + p.k1 * s v := by
        rw [show p.km1 + p.k2 + p.k1 * s v = p.k1 * (p.km + s v) by rw [mul_add, p.k1_mul_km]]
        exact mul_le_mul_of_nonneg_left (add_le_add_right hs_ge p.km) p.hk1.le
      have hg'_nn : 0 ≤ p.km * p.e0 / (p.km + s v) ^ 2 :=
        div_nonneg (mul_nonneg p.km_pos.le p.he0.le) (sq_nonneg _)
      have hβ_le : β ≤ (p.km1 + p.k2 + p.k1 * s v) * (1 + p.km * p.e0 / (p.km + s v) ^ 2) :=
        hk_ge.trans (le_mul_of_one_le_right
          (by linarith [p.hkm1, p.hk2, mul_nonneg p.hk1.le (h.s_nonneg hv0)]) (by linarith))
      have ht1 := mul_nonneg_of_nonpos_of_nonpos
        (by linarith : -(p.km1 + p.k2 + p.k1 * s v) * (1 + p.km * p.e0 / (p.km + s v) ^ 2) + β ≤ 0)
        hLv
      have ht2 := mul_nonneg (mul_nonneg p.hk2.le hg'_nn) (h.c_nonneg hv0)
      linarith)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    h.c_zero, h.s_zero, zero_sub, p.qssManifold_s0, p.cTilde_eq_epsSSl_mul] at hlow
  calc -(p.s0 * p.epsSSl) * Real.exp (-p.k1 * (p.km + h.sCross) * r)
      = -(p.epsSSl * p.s0) * Real.exp (-(r * β)) := by
          rw [show -(r * β) = -p.k1 * (p.km + h.sCross) * r by dsimp [β]; ring]; ring
    _ ≤ c r - p.qssManifold (s r) := hlow

private lemma reduced_sub_mm_drift_le {p : Kinetics} {s c z : ℝ → ℝ} (h : p.IsMMSolution s c)
    (hz : p.IsReducedMMSolFrom 0 p.s0 z) {r : ℝ} (hr0 : 0 ≤ r) (hrc : r ≤ h.tCross) :
    p.reducedDrift (z r) - p.mmDriftS (s r) (c r) ≤
      p.k1 * p.epsSSl * p.s0 * (z r - s r) +
        p.k1 * p.epsSSl * p.s0 * (p.ks + p.s0) * Real.exp (-p.k1 * (p.km + h.sCross) * r) := by
  have hsr_pos : 0 < s r := h.s_pos hr0; have hzr_pos : 0 < z r := hz.pos hr0
  have hsz : s r ≤ z r := h.s_le_reducedFrom_zero hz hr0 hrc
  have hLr : c r - p.qssManifold (s r) ≤ 0 :=
    sub_nonpos.mpr (h.c_le_qssManifold_of_le_tCross hr0 hrc)
  have hid : p.reducedDrift (z r) - p.mmDriftS (s r) (c r) =
      -p.k1 * (p.e0 - p.qssManifold (z r)) * (z r - s r) +
        (p.km1 + p.k1 * s r) * (p.qssManifold (z r) - p.qssManifold (s r)) +
        (p.km1 + p.k1 * s r) * (-(c r - p.qssManifold (s r))) := by
    rw [← p.mmDriftS_qssManifold (by linarith [p.km_pos]), p.mmDriftS_def, p.mmDriftS_def]; ring
  have hg_diff : p.qssManifold (z r) - p.qssManifold (s r) =
      p.e0 * p.km * (z r - s r) / ((p.km + s r) * (p.km + z r)) := by
    rw [p.qssManifold_def, p.qssManifold_def]
    field_simp [(add_pos p.km_pos hsr_pos).ne', (add_pos p.km_pos hzr_pos).ne']; ring
  have hg_nn : 0 ≤ p.qssManifold (z r) - p.qssManifold (s r) := by
    rw [hg_diff]; positivity [p.he0, p.km_pos, sub_nonneg.mpr hsz, hsr_pos, hzr_pos]
  have hterm1 : (p.km1 + p.k1 * s r) * (p.qssManifold (z r) - p.qssManifold (s r)) ≤
      p.k1 * p.e0 * (z r - s r) := calc
    (p.km1 + p.k1 * s r) * (p.qssManifold (z r) - p.qssManifold (s r))
        ≤ p.k1 * (p.km + z r) * (p.qssManifold (z r) - p.qssManifold (s r)) :=
          mul_le_mul_of_nonneg_right (by rw [mul_add, p.k1_mul_km]; nlinarith [p.hk1, p.hk2, hsz])
            hg_nn
    _ = p.k1 * p.e0 * (z r - s r) * (p.km / (p.km + s r)) := by
          rw [hg_diff]
          field_simp [(add_pos p.km_pos hsr_pos).ne', (add_pos p.km_pos hzr_pos).ne']
    _ ≤ p.k1 * p.e0 * (z r - s r) := mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg p.hk1.le p.he0.le) (sub_nonneg.mpr hsz))
          ((div_le_one (add_pos p.km_pos hsr_pos)).mpr (by linarith))
  have hterm2 : (p.km1 + p.k1 * s r) * (-(c r - p.qssManifold (s r))) ≤
      p.k1 * p.epsSSl * p.s0 * (p.ks + p.s0) * Real.exp (-p.k1 * (p.km + h.sCross) * r) := calc
    (p.km1 + p.k1 * s r) * (-(c r - p.qssManifold (s r)))
        ≤ p.k1 * (p.ks + p.s0) * (-(c r - p.qssManifold (s r))) :=
          mul_le_mul_of_nonneg_right
            (by rw [mul_add, p.k1_mul_ks]; nlinarith [p.hk1, hsz, hz.le_init hr0])
            (neg_nonneg.mpr hLr)
    _ ≤ p.k1 * (p.ks + p.s0) * (p.s0 * p.epsSSl * Real.exp (-p.k1 * (p.km + h.sCross) * r)) :=
          mul_le_mul_of_nonneg_left (by linarith [qssDiff_ge_neg_exp_of_le_tCross h hr0 hrc])
            (mul_nonneg p.hk1.le (add_pos p.ks_pos p.hs0).le)
    _ = _ := by ring
  have hg_zr : p.qssManifold (z r) ≤ p.s0 * p.epsSSl := by
    rw [mul_comm, ← p.cTilde_eq_epsSSl_mul, ← p.qssManifold_s0]
    exact p.strictMonoOn_qssManifold.monotoneOn hzr_pos.le p.hs0.le (hz.le_init hr0)
  have hgz_mul : p.k1 * p.qssManifold (z r) * (z r - s r) ≤
      p.k1 * p.epsSSl * p.s0 * (z r - s r) :=
    mul_le_mul_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_left hg_zr p.hk1.le,
        show p.k1 * (p.s0 * p.epsSSl) = p.k1 * p.epsSSl * p.s0 by ring])
      (sub_nonneg.mpr hsz)
  have hcancel : -p.k1 * (p.e0 - p.qssManifold (z r)) * (z r - s r) + p.k1 * p.e0 * (z r - s r) =
      p.k1 * p.qssManifold (z r) * (z r - s r) := by ring
  linarith

/-- Early-QSSA error bounds on `[0, t_cross]` (`Proposition~\ref{epsorderprop}`(a),
`\eqref{normER}` and `\eqref{normERfin}`): for `z` solving the reduced Michaelis--Menten equation
from `(0, s₀)` and `0 ≤ t ≤ t_cross`, `s(t) ≤ z(t)` and `(z(t) - s(t)) / s₀` satisfies the sharp
time-dependent and `t_cross`-uniform `O(ε_{SSl})` bounds. -/
theorem IsMMSolution.epsorderprop_a {p : Kinetics} {s c z : ℝ → ℝ}
    (h : p.IsMMSolution s c) (hz : p.IsReducedMMSolFrom 0 p.s0 z)
    {t : ℝ} (ht0 : 0 ≤ t) (htc : t ≤ h.tCross) :
    s t ≤ z t ∧
    (z t - s t) / p.s0 ≤
      p.epsSSl * ((p.ks + p.s0) / (p.km + h.sCross + p.epsSSl * p.s0)) *
        (Real.exp (p.k1 * p.epsSSl * p.s0 * t) -
          Real.exp (-p.k1 * (p.km + h.sCross) * t)) ∧
    (z t - s t) / p.s0 ≤
      p.epsSSl * ((p.ks + p.s0) / (p.km + h.sCross)) *
        Real.exp (p.k1 * p.s0 * p.epsSSl * t) ∧
    (z t - s t) / p.s0 ≤
      p.epsSSl * ((p.ks + p.s0) / (p.km + h.sCross)) *
        Real.exp (p.k1 * p.s0 * p.epsSSl * h.tCross) := by
  have hsz : s t ≤ z t := h.s_le_reducedFrom_zero hz ht0 htc
  let a : ℝ := p.k1 * p.epsSSl * p.s0
  let b : ℝ := p.k1 * (p.km + h.sCross)
  let C : ℝ := a * (p.ks + p.s0)
  have ha_pos : 0 < a := mul_pos (mul_pos p.hk1 p.epsSSl_pos) p.hs0
  have hb_pos : 0 < b := mul_pos p.hk1 (add_pos p.km_pos h.sCross_pos)
  let u : ℝ → ℝ := fun r ↦ (C / (a + b)) * (Real.exp (a * r) - Real.exp (-b * r))
  have hu_deriv : ∀ r, HasDerivAt u (a * u r + C * Real.exp (-b * r)) r := fun r ↦ by
    have hl1 : HasDerivAt (fun v ↦ a * v) a r :=
      ((hasDerivAt_id' r).const_mul a).congr_deriv (by simp)
    have hl2 : HasDerivAt (fun v ↦ -b * v) (-b) r :=
      ((hasDerivAt_id' r).const_mul (-b)).congr_deriv (by simp)
    refine ((hl1.exp.sub hl2.exp).const_mul (C / (a + b))).congr_deriv ?_
    dsimp only [u]; field_simp [(add_pos ha_pos hb_pos).ne']; ring
  have hcomp := ODE.ode_comparison_le_of_le (a := 0) (b := t) (K := a)
    (F := fun r y ↦ a * y + C * Real.exp (-b * r)) ha_pos.le
    ((hz.continuousOn.sub h.continuousOn_s).mono Icc_subset_Ici_self)
    (fun r _ ↦ (hu_deriv r).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hz.hasDerivAt hr.1).sub (h.hasDerivAt_s hr.1)) (fun r _ ↦ hu_deriv r)
    (fun _ _ _ _ _ ↦ le_of_eq (by ring))
    (fun r hr ↦ by
      have hle := reduced_sub_mm_drift_le h hz hr.1.le (hr.2.le.trans htc)
      dsimp only [a, b, C]
      rwa [show -(p.k1 * (p.km + h.sCross)) * r = -p.k1 * (p.km + h.sCross) * r by ring])
    (fun _ _ ↦ le_rfl) (by simp [u, hz.init, h.s_zero]) t ⟨ht0, le_rfl⟩
  have hden_pos : 0 < p.km + h.sCross + p.epsSSl * p.s0 :=
    add_pos (add_pos p.km_pos h.sCross_pos) (mul_pos p.epsSSl_pos p.hs0)
  have hnormER : (z t - s t) / p.s0 ≤
      p.epsSSl * ((p.ks + p.s0) / (p.km + h.sCross + p.epsSSl * p.s0)) *
        (Real.exp (p.k1 * p.epsSSl * p.s0 * t) -
          Real.exp (-p.k1 * (p.km + h.sCross) * t)) := by
    have hid : u t / p.s0 =
        p.epsSSl * ((p.ks + p.s0) / (p.km + h.sCross + p.epsSSl * p.s0)) *
          (Real.exp (p.k1 * p.epsSSl * p.s0 * t) - Real.exp (-p.k1 * (p.km + h.sCross) * t)) := by
      dsimp only [u, C, a, b]
      rw [show p.k1 * p.epsSSl * p.s0 + p.k1 * (p.km + h.sCross) =
        p.k1 * (p.km + h.sCross + p.epsSSl * p.s0) by ring]
      field_simp [p.hs0.ne', p.hk1.ne', hden_pos.ne']
    exact hid ▸ div_le_div_of_nonneg_right hcomp p.hs0.le
  have hden1 : 0 < p.km + h.sCross := add_pos p.km_pos h.sCross_pos
  have hmid : (z t - s t) / p.s0 ≤
      p.epsSSl * ((p.ks + p.s0) / (p.km + h.sCross)) *
        Real.exp (p.k1 * p.s0 * p.epsSSl * t) := by
    have hfrac : (p.ks + p.s0) / (p.km + h.sCross + p.epsSSl * p.s0) ≤
        (p.ks + p.s0) / (p.km + h.sCross) :=
      div_le_div_of_nonneg_left (add_pos p.ks_pos p.hs0).le hden1
        (le_add_of_nonneg_right (mul_pos p.epsSSl_pos p.hs0).le)
    have hexp_diff : Real.exp (p.k1 * p.epsSSl * p.s0 * t) -
        Real.exp (-p.k1 * (p.km + h.sCross) * t) ≤ Real.exp (p.k1 * p.s0 * p.epsSSl * t) := by
      rw [show p.k1 * p.epsSSl * p.s0 * t = p.k1 * p.s0 * p.epsSSl * t by ring]
      linarith [Real.exp_pos (-p.k1 * (p.km + h.sCross) * t)]
    have hdiff_nn : 0 ≤ Real.exp (p.k1 * p.epsSSl * p.s0 * t) -
        Real.exp (-p.k1 * (p.km + h.sCross) * t) := sub_nonneg.mpr <| Real.exp_le_exp.mpr <| by
      linarith [mul_nonneg ha_pos.le ht0, mul_nonneg hb_pos.le ht0]
    exact hnormER.trans (mul_le_mul (mul_le_mul_of_nonneg_left hfrac p.epsSSl_pos.le) hexp_diff
      hdiff_nn (by positivity [p.epsSSl_pos, p.ks_pos, p.hs0, hden1]))
  have hfin : (z t - s t) / p.s0 ≤
      p.epsSSl * ((p.ks + p.s0) / (p.km + h.sCross)) *
        Real.exp (p.k1 * p.s0 * p.epsSSl * h.tCross) :=
    hmid.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htc
      (mul_nonneg (mul_nonneg p.hk1.le p.hs0.le) p.epsSSl_pos.le)))
      (by positivity [p.epsSSl_pos, p.ks_pos, p.hs0, hden1]))
  exact ⟨hsz, hnormER, hmid, hfin⟩

private lemma earlyQSS_prefactor_exp_le {p : Kinetics} {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (htc : h.tCross ≤ p.tUDagger q)
    (hqs : q * p.s0 ≤ h.sCross) :
    p.epsSSl * ((p.ks + p.s0) / (p.km + h.sCross)) *
        Real.exp (p.k1 * p.s0 * p.epsSSl * h.tCross) ≤
      p.epsSSl * (1 / q) * ((p.s0 + p.ks) / (p.s0 + p.km)) *
        Real.exp ((1 / q) * p.k1 * p.s0 * p.tSSl * p.epsSSl *
          Real.log (1 + (1 / p.epsSSl) * (p.cStar / q))) := by
  have hfrac : (p.ks + p.s0) / (p.km + h.sCross) ≤ (1 / q) * ((p.s0 + p.ks) / (p.s0 + p.km)) :=
    (div_le_div_of_nonneg_left (add_pos p.ks_pos p.hs0).le
      (mul_pos hq0 (add_pos p.hs0 p.km_pos)) (by nlinarith [p.km_pos])).trans_eq
      (by field_simp [hq0.ne', (add_pos p.hs0 p.km_pos).ne']; ring)
  have hcoef : p.epsSSl * ((p.ks + p.s0) / (p.km + h.sCross)) ≤
      p.epsSSl * (1 / q) * ((p.s0 + p.ks) / (p.s0 + p.km)) := by
    linarith [mul_le_mul_of_nonneg_left hfrac p.epsSSl_pos.le,
      show p.epsSSl * ((1 / q) * ((p.s0 + p.ks) / (p.s0 + p.km))) =
        p.epsSSl * (1 / q) * ((p.s0 + p.ks) / (p.s0 + p.km)) by ring]
  have hexp : Real.exp (p.k1 * p.s0 * p.epsSSl * h.tCross) ≤ Real.exp ((1 / q) * p.k1 * p.s0 *
      p.tSSl * p.epsSSl * Real.log (1 + (1 / p.epsSSl) * (p.cStar / q))) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left htc
      (mul_nonneg (mul_nonneg p.hk1.le p.hs0.le) p.epsSSl_pos.le)
    rw [p.tUDagger_def] at h1; linarith
  exact mul_le_mul hcoef hexp (Real.exp_pos _).le
    (by positivity [p.epsSSl_pos, hq0, p.hs0, p.ks_pos, p.km_pos])

/-- Early-QSSA error bound on `[0, t_cross]` (`Proposition~\ref{epsorderprop}`(b),
`\eqref{normERfinup}`) whenever `t_cross ≤ t_u^\dagger(q)` and `q s₀ ≤ s_cross`. -/
theorem IsMMSolution.epsorderprop_b_of_tCross_le {p : Kinetics} {s c z : ℝ → ℝ}
    (h : p.IsMMSolution s c) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (htc : h.tCross ≤ p.tUDagger q) (hqs : q * p.s0 ≤ h.sCross)
    (hz : p.IsReducedMMSolFrom 0 p.s0 z) {t : ℝ} (ht0 : 0 ≤ t) (htc_le : t ≤ h.tCross) :
    (z t - s t) / p.s0 ≤
      p.epsSSl * (1 / q) * ((p.s0 + p.ks) / (p.s0 + p.km)) *
        Real.exp ((1 / q) * p.k1 * p.s0 * p.tSSl * p.epsSSl *
          Real.log (1 + (1 / p.epsSSl) * (p.cStar / q))) :=
  (h.epsorderprop_a hz ht0 htc_le).2.2.2.trans (earlyQSS_prefactor_exp_le h hq0 hq1 htc hqs)

/-- Explicit parameter-criteria version of `Proposition~\ref{epsorderprop}`(b): under the
hypotheses of `Proposition~\ref{uppertimeprop}`, `(z(t) - s(t)) / s₀` satisfies
`\eqref{normERfinup}` for all `0 ≤ t ≤ t_cross`. -/
theorem IsMMSolution.epsorderprop_b {p : Kinetics} {s c z : ℝ → ℝ}
    (h : p.IsMMSolution s c) {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq1 : q < 1)
    (hq_cond : 4 * q * Real.log (1 / q) * Real.log (4 * p.cStar) < 1)
    (heps1 : p.epsSSl < Real.exp (-1))
    (heps2 : p.epsSSl ≤ (9 / 16 : ℝ) * (q * Real.log (1 / q)) ^ 2)
    (hz : p.IsReducedMMSolFrom 0 p.s0 z) {t : ℝ} (ht0 : 0 ≤ t) (htc_le : t ≤ h.tCross) :
    (z t - s t) / p.s0 ≤
      p.epsSSl * (1 / q) * ((p.s0 + p.ks) / (p.s0 + p.km)) *
        Real.exp ((1 / q) * p.k1 * p.s0 * p.tSSl * p.epsSSl *
          Real.log (1 + (1 / p.epsSSl) * (p.cStar / q))) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨hs_tUD, htc_tU, htU_tUD⟩ := h.uppertime_criteria hq_half hq1 hq_cond heps1 heps2
  have htc : h.tCross ≤ p.tUDagger q := htc_tU.trans htU_tUD
  exact h.epsorderprop_b_of_tCross_le hq0 hq1 htc
    (hs_tUD.trans (h.strictAntiOn_s.antitoneOn (mem_Ici.mpr h.tCross_pos.le)
      (mem_Ici.mpr (p.tUDagger_pos hq0).le) htc)) hz ht0 htc_le

/-! ### 3. Global `[0, ∞)` Early-QSSA Bounds, Conjecture `ε_{opt}`, and `Remark~\ref{Ef}` -/

/-- Restricting a reduced Michaelis--Menten solution from `[t₀, ∞)` to `[t₁, ∞)` for `t₀ ≤ t₁`. -/
theorem IsReducedMMSolFrom.mono_init {p : Kinetics} {t0 t1 z0 : ℝ} {z : ℝ → ℝ}
    (hz : p.IsReducedMMSolFrom t0 z0 z) (ht : t0 ≤ t1) :
    p.IsReducedMMSolFrom t1 (z t1) z := by
  rw [p.isReducedMMSolFrom_def]
  exact ⟨rfl, fun r hr ↦
    ⟨hz.pos (ht.trans hr), (hz.hasDerivWithinAt (ht.trans hr)).mono (Ici_subset_Ici.mpr ht)⟩⟩

/-- Global `[0, ∞)` `O(ε_{SSl})` early-QSSA error bounds (`Remark~\ref{estimate}`(c)): combining
`Proposition~\ref{epsorderprop}` on `[0, t_cross]` with `Proposition~\ref{unhappypropvar}` on
`[t_cross, ∞)` yields uniform `ε_L` and `ε_W` bounds for all `t ≥ 0`. -/
theorem IsMMSolution.global_earlyQSS_error_le {p : Kinetics} {s c z : ℝ → ℝ}
    (h : p.IsMMSolution s c) (hz : p.IsReducedMMSolFrom 0 p.s0 z)
    {t : ℝ} (ht : 0 ≤ t) :
    |z t - s t| / p.s0 ≤
      p.epsSSl * ((p.ks + p.s0) / (p.km + h.sCross)) *
        Real.exp (p.k1 * p.s0 * p.epsSSl * h.tCross) + p.epsL ∧
    |z t - s t| / p.s0 ≤
      p.epsSSl * ((p.ks + p.s0) / (p.km + h.sCross)) *
        Real.exp (p.k1 * p.s0 * p.epsSSl * h.tCross) + p.epsW := by
  rcases le_or_gt t h.tCross with htc | htc
  · have hep := h.epsorderprop_a hz ht htc
    rw [abs_of_nonneg (sub_nonneg.mpr hep.1)]
    exact ⟨by linarith [hep.2.2.2, p.epsL_pos], by linarith [hep.2.2.2, p.epsW_pos]⟩
  · have hu := h.unhappypropvar le_rfl (hz.pos h.tCross_pos.le)
      (hz.mono_init h.tCross_pos.le) htc.le
    have hep := h.epsorderprop_a hz h.tCross_pos.le le_rfl
    have hcross : |z h.tCross - s h.tCross| / p.s0 ≤ p.epsSSl * ((p.ks + p.s0) /
        (p.km + h.sCross)) * Real.exp (p.k1 * p.s0 * p.epsSSl * h.tCross) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hep.1)]; exact hep.2.2.2
    have hdiv : ∀ ε : ℝ, |z t - s t| ≤ |z h.tCross - s h.tCross| + p.s0 * ε →
        |z t - s t| / p.s0 ≤ |z h.tCross - s h.tCross| / p.s0 + ε := fun ε hε ↦ by
      rw [div_le_iff₀ p.hs0]
      linarith [show (|z h.tCross - s h.tCross| / p.s0 + ε) * p.s0 =
        |z h.tCross - s h.tCross| + p.s0 * ε by field_simp [p.hs0.ne']]
    exact ⟨by linarith [hdiv p.epsL hu.2.2.1], by linarith [hdiv p.epsW hu.2.2.2]⟩

/-- Explicit parameter-criteria version of the global `[0, ∞)` early-QSSA error bounds
(`Remark~\ref{estimate}`(c)). -/
theorem IsMMSolution.global_earlyQSS_error_criteria {p : Kinetics} {s c z : ℝ → ℝ}
    (h : p.IsMMSolution s c) (hz : p.IsReducedMMSolFrom 0 p.s0 z)
    {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq1 : q < 1)
    (hq_cond : 4 * q * Real.log (1 / q) * Real.log (4 * p.cStar) < 1)
    (heps1 : p.epsSSl < Real.exp (-1))
    (heps2 : p.epsSSl ≤ (9 / 16 : ℝ) * (q * Real.log (1 / q)) ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    |z t - s t| / p.s0 ≤
      p.epsSSl * (1 / q) * ((p.s0 + p.ks) / (p.s0 + p.km)) *
        Real.exp ((1 / q) * p.k1 * p.s0 * p.tSSl * p.epsSSl *
          Real.log (1 + (1 / p.epsSSl) * (p.cStar / q))) + p.epsL ∧
    |z t - s t| / p.s0 ≤
      p.epsSSl * (1 / q) * ((p.s0 + p.ks) / (p.s0 + p.km)) *
        Real.exp ((1 / q) * p.k1 * p.s0 * p.tSSl * p.epsSSl *
          Real.log (1 + (1 / p.epsSSl) * (p.cStar / q))) + p.epsW := by
  have hq0 : 0 < q := by linarith
  obtain ⟨hs_tUD, htc_tU, htU_tUD⟩ := h.uppertime_criteria hq_half hq1 hq_cond heps1 heps2
  have htc : h.tCross ≤ p.tUDagger q := htc_tU.trans htU_tUD
  have hqs := hs_tUD.trans (h.strictAntiOn_s.antitoneOn (mem_Ici.mpr h.tCross_pos.le)
    (mem_Ici.mpr (p.tUDagger_pos hq0).le) htc)
  have hpre := earlyQSS_prefactor_exp_le h hq0 hq1 htc hqs
  exact ⟨(h.global_earlyQSS_error_le hz ht).1.trans (add_le_add_left hpre p.epsL),
    (h.global_earlyQSS_error_le hz ht).2.trans (add_le_add_left hpre p.epsW)⟩

/-! ### 4. Dimensionless Specificity Factor `η` (`Remark~\ref{Ef}`) -/

theorem etaFactor_pos (p : Kinetics) : 0 < p.etaFactor := by
  rw [p.etaFactor_def]; exact div_pos (add_pos p.ks_pos p.hs0) (add_pos p.km_pos p.hs0)

theorem etaFactor_lt_one (p : Kinetics) : p.etaFactor < 1 := by
  rw [p.etaFactor_def, div_lt_one (add_pos p.km_pos p.hs0)]; linarith [p.ks_lt_km]

theorem etaFactor_eq_epsOpt_div_epsSSl (p : Kinetics) : p.etaFactor = p.epsOpt / p.epsSSl := by
  rw [p.etaFactor_def, p.epsOpt_def, mul_div_cancel_right₀ _ p.epsSSl_pos.ne']

theorem normSpecificity_pos (p : Kinetics) : 0 < p.normSpecificity := by
  rw [p.normSpecificity_def, p.specificity_def]; exact div_pos (div_pos p.hk2 p.km_pos) p.hk1

theorem normSpecificity_lt_one (p : Kinetics) : p.normSpecificity < 1 := by
  rw [p.normSpecificity_def, div_lt_one p.hk1]; exact p.specificity_lt_k1

/-- Alternative form of `η` (`Remark~\ref{Ef}`): `η = 1 - \bar{Θ} / (1 + s₀ / K_M)`. -/
theorem etaFactor_eq_one_sub_normSpecificity_div (p : Kinetics) :
    p.etaFactor = 1 - p.normSpecificity / (1 + p.s0 / p.km) := by
  rw [p.etaFactor_eq_normSpecificity]
  field_simp [(by positivity [p.hs0, p.km_pos] : 1 + p.s0 / p.km ≠ 0)]

end Kinetics

/-- Open conjecture (`\eqref{optimalguess}`, `Remark~\ref{estimate}`(c)): the normalized global
error `|z(t) - s(t)| / s₀` between the mass-action substrate component `s` and the reduced
Michaelis--Menten solution `z` starting at `z(0) = s₀` is bounded above for all `t ≥ 0` by
`ε_{opt} = ((K_S + s₀) / (K_M + s₀)) ε_{SSl}`. -/
def OptimalGlobalErrorConjecture : Prop :=
  ∀ (p : Kinetics) (s c z : ℝ → ℝ),
    p.IsMMSolution s c → p.IsReducedMMSolFrom 0 p.s0 z →
      ∀ t : ℝ, 0 ≤ t → |z t - s t| / p.s0 ≤ p.epsOpt

theorem optimalGlobalErrorConjecture_def :
    OptimalGlobalErrorConjecture =
      (∀ (p : Kinetics) (s c z : ℝ → ℝ),
        p.IsMMSolution s c → p.IsReducedMMSolFrom 0 p.s0 z →
          ∀ t : ℝ, 0 ≤ t → |z t - s t| / p.s0 ≤ p.epsOpt) := by rfl

end Papers.arxiv_2305_12602
