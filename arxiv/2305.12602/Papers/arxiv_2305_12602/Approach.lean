module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Justin Eilertsen, Santiago Schnell, and Sebastian Walcher, "Rigorous estimates for the quasi-steady
state approximation of the Michaelis--Menten reaction mechanism at low enzyme concentrations",
arXiv:2305.12602 (staged 2023-05-21), https://arxiv.org/abs/2305.12602. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_12602.PhasePlane

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Global Substrate Bounds, Approach to the QSS Manifold, and Substrate Inflow

Formalization of Sections 3 and 3.1 of Eilertsen, Schnell, and Walcher (2023):
1. Global exponential lower and upper bounds on substrate `s(t)` (`Lemma~\ref{simplesestlem}`).
2. Exact linear differential equation `dL/dt = -A L + B` for `L = c - g(s)`
   (`Lemma~\ref{linestlem}`), linear one-sided exponential bounds before and after `t_cross`,
   the sharp repaired quadratic Lyapunov bound (`Lemma~\ref{approachlem}` with coefficient `1`
   and scaling `s₀²`), and the post-`\widehat t` bound `|c - g(s)| / s₀ ≤ √(3/2) ε_{SSl} ε_{MM}`
   (`Remark~\ref{lsquarerem}`).
3. Open-system Michaelis--Menten dynamics with constant substrate inflow `k₀ ≥ 0`
   (`Remark~\ref{someelserem}`): global existence and uniqueness, exact QSS-distance differential
   identity, and `O(e₀²)` (vs. `O(e₀⁴)`) Lyapunov bound.

## Main declarations

- `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.s_ge_s0_exp`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.s_le_upperExp`.
- `Papers.arxiv_2305_12602.Kinetics.qssLinearA`,
  `Papers.arxiv_2305_12602.Kinetics.qssLinearB`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.hasDerivWithinAt_qssDiff_linear`.
- `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.qssDiff_le_of_tCross_le`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.qssDiff_le_s0_epsSSl_epsMM`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.qssDiff_ge_of_le_tCross`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.qssDiff_sq_le_repaired`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.qssDiff_sq_div_s0_le_repaired`.
- `Papers.arxiv_2305_12602.Kinetics.tHat`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.qssDiff_div_s0_le_of_tHat_le`.
- `Papers.arxiv_2305_12602.Kinetics.mmInflowDriftS`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMInflowSolution`,
  `Papers.arxiv_2305_12602.Kinetics.existsUnique_mmInflowSolution`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMInflowSolution.hasDerivWithinAt_qssDiff_exact`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMInflowSolution.hasDerivWithinAt_qssDiff_sq`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMInflowSolution.qssDiff_sq_le`.

## Source correspondence

- `sm_6_-_preprint.tex` (staged `2023-05-21`):
  - §3: `Lemma~\ref{simplesestlem}` (`s_ge_s0_exp`, `s_le_upperExp`).
  - §3.1: `Lemma~\ref{approachlem}` (`qssDiff_sq_le_repaired`, `qssDiff_sq_div_s0_le_repaired`,
    `qssDiff_le_s0_epsSSl_epsMM`), `Remark~\ref{lsquarerem}` (`tHat`,
    `qssDiff_div_s0_le_of_tHat_le`), `Remark~\ref{someelserem}` (`IsMMInflowSolution`,
    `hasDerivWithinAt_qssDiff_sq`, `qssDiff_sq_le`), `Lemma~\ref{linestlem}`
    (`hasDerivWithinAt_qssDiff_linear`).

## Formalization Notes

- `\eqref{Lestimgen}` and `\eqref{Lestim}` in `Lemma~\ref{approachlem}` omit `s₀²` in
  `\eqref{Lestimgen}` and state steady-state coefficient `1/2` instead of `1`; this module
  proves the sharp repaired bounds with coefficient `1` and scaling `s₀²` (counterexample in
  `Errata.lean`).
- `Remark~\ref{someelserem}` (line 516) writes `\dot s = k_0 - \dot c + k_2 c` as a minor sign
  slip for `\dot s = k_0 - \dot c - k_2 c` (`mmInflowDriftS_add_mmDriftC`).
-/

@[expose] public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2305_12602

namespace Kinetics


/-! ### 1. Global Exponential Substrate Bounds (`Lemma~\ref{simplesestlem}`) -/

section Simplesest

variable {p : Kinetics} {s c : ℝ → ℝ}

/-- Global exponential lower bound on substrate concentration: for all `t ≥ 0`,
`s(t) ≥ s₀ exp(-k₁ e₀ t)`. -/
theorem IsMMSolution.s_ge_s0_exp (h : p.IsMMSolution s c) {t : ℝ} (ht : 0 ≤ t) :
    p.s0 * Real.exp (-p.k1 * p.e0 * t) ≤ s t := by
  have hsub : Icc 0 t ⊆ Ici 0 := Icc_subset_Ici_self
  have hcont : ContinuousOn s (Icc 0 t) := h.continuousOn_s.mono hsub
  have hd : ∀ r ∈ Ioo 0 t, HasDerivAt s (p.mmDriftS (s r) (c r)) r := fun r hr ↦
    h.hasDerivAt_s hr.1
  have hineq : ∀ r ∈ Ioo 0 t, 0 ≤ p.mmDriftS (s r) (c r) + (p.k1 * p.e0) * s r := by
    intro r hr
    rw [p.mmDriftS_def]
    have hprod : 0 ≤ (p.k1 * s r + p.km1) * c r :=
      mul_nonneg (by linarith [mul_nonneg p.hk1.le (h.s_nonneg hr.1.le), p.hkm1])
        (h.c_nonneg hr.1.le)
    linarith
  have hlow := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg
    (q := fun _ ↦ p.k1 * p.e0) ht hcont continuousOn_const intervalIntegrable_const hd hineq
  have hint : ∫ _ in (0 : ℝ)..t, p.k1 * p.e0 = p.k1 * p.e0 * t := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rw [h.s_zero, hint] at hlow
  simpa only [neg_mul] using hlow

/-- Global exponential upper bound on substrate concentration: for all `t ≥ 0`,
`s(t) ≤ s₀ (k_{-1}/(k_{-1}+k₂) + (k₂/(k_{-1}+k₂)) exp(-(k₁ e₀ K_M / (K_M + s₀)) t))`. -/
theorem IsMMSolution.s_le_upperExp (h : p.IsMMSolution s c) {t : ℝ} (ht : 0 ≤ t) :
    s t ≤ p.s0 * (p.km1 / (p.km1 + p.k2) +
      (p.k2 / (p.km1 + p.k2)) *
        Real.exp (-(p.k1 * p.e0 * p.km / (p.km + p.s0)) * t)) := by
  let a : ℝ := p.k1 * p.e0 * p.km / (p.km + p.s0)
  let b : ℝ := p.km1 * p.e0 * p.s0 / (p.km + p.s0)
  let x : ℝ → ℝ := fun r ↦
    p.s0 * (p.km1 / (p.km1 + p.k2) + (p.k2 / (p.km1 + p.k2)) * Real.exp (-a * r))
  have hx0 : x 0 = p.s0 := by
    dsimp only [x]
    rw [mul_zero, Real.exp_zero, mul_one]
    have hden : p.km1 + p.k2 ≠ 0 := (add_pos p.hkm1 p.hk2).ne'
    field_simp [hden]
  have hx_deriv : ∀ r, HasDerivAt x (-a * x r + b) r := by
    intro r
    have hlin : HasDerivAt (fun u ↦ -a * u) (-a) r :=
      ((hasDerivAt_id' r).const_mul (-a)).congr_deriv (mul_one (-a))
    have hexp : HasDerivAt (fun u ↦ Real.exp (-a * u)) (Real.exp (-a * r) * (-a)) r :=
      hlin.exp
    have hmul := (hexp.const_mul (p.k2 / (p.km1 + p.k2))).const_add (p.km1 / (p.km1 + p.k2))
    have hfull := hmul.const_mul p.s0
    refine hfull.congr_deriv ?_
    have hden1 : p.km + p.s0 ≠ 0 := (add_pos p.km_pos p.hs0).ne'
    have hden2 : p.km1 + p.k2 ≠ 0 := (add_pos p.hkm1 p.hk2).ne'
    dsimp only [x, a, b]
    rw [p.km_def] at hden1 ⊢
    field_simp [hden1, hden2, p.hk1.ne']
    ring
  have hs_le : ∀ r ∈ Ioo 0 t, p.mmDriftS (s r) (c r) ≤ -a * s r + b := by
    intro r hr
    have hc_le : c r ≤ p.cTilde := h.c_le_cTilde hr.1.le
    have hcoef : 0 ≤ p.k1 * s r + p.km1 :=
      add_nonneg (mul_nonneg p.hk1.le (h.s_nonneg hr.1.le)) p.hkm1.le
    have hstep : p.mmDriftS (s r) (c r) ≤ -p.k1 * p.e0 * s r + (p.k1 * s r + p.km1) * p.cTilde := by
      rw [p.mmDriftS_def]
      nlinarith
    have hid : -p.k1 * p.e0 * s r + (p.k1 * s r + p.km1) * p.cTilde = -a * s r + b := by
      dsimp only [a, b]
      rw [p.cTilde_def, p.km_def]
      have hden1 : p.k1 * p.s0 + p.km1 + p.k2 ≠ 0 := by positivity [p.hk1, p.hs0, p.hkm1, p.hk2]
      have hden2 : p.km1 + p.k2 + p.k1 * p.s0 ≠ 0 := by positivity [p.hkm1, p.hk2, p.hk1, p.hs0]
      field_simp [p.hk1.ne', hden1, hden2]
      ring
    linarith
  have ha_nonneg : 0 ≤ a := by
    dsimp only [a]; positivity [p.hk1, p.he0, p.km_pos, p.hs0]
  have hcomp := ODE.ode_comparison_le_of_le (a := 0) (b := t) (K := 0)
    (F := fun _ y ↦ -a * y + b) le_rfl (h.continuousOn_s.mono Icc_subset_Ici_self)
    (fun r _ ↦ (hx_deriv r).continuousAt.continuousWithinAt)
    (fun r hr ↦ h.hasDerivAt_s hr.1) (fun r _ ↦ hx_deriv r)
    (fun _ _ y1 y2 hy ↦ by nlinarith) hs_le (fun _ _ ↦ le_rfl)
    (by rw [h.s_zero, hx0]) t ⟨ht, le_rfl⟩
  exact hcomp

end Simplesest

/-! ### 2. Approach to the QSS Manifold and Pre-Crossing Linear ODE (`Lemma~\ref{approachlem}`,
`Remark~\ref{lsquarerem}`, `Lemma~\ref{linestlem}`) -/

section Approach

variable {p : Kinetics} {s c : ℝ → ℝ}

/-- Linear-ODE coefficient `A(s) = k_{-1} + k₂ + k₁ s + g'(s)(k_{-1} + k₁ s)`. -/
def qssLinearA (p : Kinetics) (sv : ℝ) : ℝ :=
  p.km1 + p.k2 + p.k1 * sv + (p.km * p.e0 / (p.km + sv) ^ 2) * (p.km1 + p.k1 * sv)

/-- Linear-ODE forcing term `B(s) = k₂ g'(s) g(s)`. -/
def qssLinearB (p : Kinetics) (sv : ℝ) : ℝ :=
  p.k2 * (p.km * p.e0 / (p.km + sv) ^ 2) * p.qssManifold sv

theorem qssLinearA_def (p : Kinetics) (sv : ℝ) :
    p.qssLinearA sv =
      p.km1 + p.k2 + p.k1 * sv + (p.km * p.e0 / (p.km + sv) ^ 2) * (p.km1 + p.k1 * sv) := rfl

theorem qssLinearB_def (p : Kinetics) (sv : ℝ) :
    p.qssLinearB sv = p.k2 * (p.km * p.e0 / (p.km + sv) ^ 2) * p.qssManifold sv := rfl

/-- Exact global identity for `d/dt (c - g(s))` on `[0, ∞)` (cf. `\eqref{basicderiv}` and
Exact linear differential equation for `L = c - g(s)`):
`dL/dt = -(k_{-1} + k₂ + k₁ s)(1 + g'(s)) L + k₂ g'(s) c`. -/
theorem IsMMSolution.hasDerivWithinAt_qssDiff_exact (h : p.IsMMSolution s c)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ c r - p.qssManifold (s r))
      (-(p.km1 + p.k2 + p.k1 * s t) * (1 + p.km * p.e0 / (p.km + s t) ^ 2) *
          (c t - p.qssManifold (s t)) +
        p.k2 * (p.km * p.e0 / (p.km + s t) ^ 2) * c t) (Ici 0) t := by
  have hg : HasDerivAt p.qssManifold (p.km * p.e0 / (p.km + s t) ^ 2) (s t) :=
    p.hasDerivAt_qssManifold (by linarith [p.km_pos, h.s_nonneg ht])
  have hd := (h.hasDerivWithinAt_c ht).sub (hg.comp_hasDerivWithinAt t (h.hasDerivWithinAt_s ht))
  refine hd.congr_deriv ?_
  have hs_add : p.mmDriftS (s t) (c t) = -p.k2 * c t - p.mmDriftC (s t) (c t) := by
    linarith [p.mmDriftS_add_mmDriftC (s t) (c t)]
  rw [hs_add, p.mmDriftC_eq_qssManifold (by linarith [p.km_pos, h.s_nonneg ht])]
  ring

/-- Exact linear differential equation for `L = c - g(s)`: for all `t ≥ 0`,
`dL/dt = -A L + B`. -/
theorem IsMMSolution.hasDerivWithinAt_qssDiff_linear (h : p.IsMMSolution s c)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ c r - p.qssManifold (s r))
      (-p.qssLinearA (s t) * (c t - p.qssManifold (s t)) + p.qssLinearB (s t)) (Ici 0) t := by
  refine (h.hasDerivWithinAt_qssDiff_exact ht).congr_deriv ?_
  rw [p.qssLinearA_def, p.qssLinearB_def]
  ring

private lemma k2_gPrime_c_le (h : p.IsMMSolution s c) {r : ℝ} (hr : 0 ≤ r) :
    p.k2 * (p.km * p.e0 / (p.km + s r) ^ 2) * c r ≤
      (p.km1 + p.k2) * (p.s0 * p.epsSSl * p.epsMM) := by
  have hg' : p.km * p.e0 / (p.km + s r) ^ 2 ≤ p.e0 / p.km :=
    p.deriv_qssManifold_le (h.s_nonneg hr)
  have hc_le : c r ≤ p.s0 * p.epsSSl := by
    rw [mul_comm, ← p.cTilde_eq_epsSSl_mul]
    exact h.c_le_cTilde hr
  have hmul : p.k2 * (p.km * p.e0 / (p.km + s r) ^ 2) * c r ≤
      p.k2 * (p.e0 / p.km) * (p.s0 * p.epsSSl) := by
    have hg'_nonneg : 0 ≤ p.km * p.e0 / (p.km + s r) ^ 2 :=
      div_nonneg (mul_nonneg p.km_pos.le p.he0.le) (sq_nonneg _)
    calc p.k2 * (p.km * p.e0 / (p.km + s r) ^ 2) * c r
        ≤ p.k2 * (p.km * p.e0 / (p.km + s r) ^ 2) * (p.s0 * p.epsSSl) :=
            mul_le_mul_of_nonneg_left hc_le (mul_nonneg p.hk2.le hg'_nonneg)
      _ ≤ p.k2 * (p.e0 / p.km) * (p.s0 * p.epsSSl) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg' p.hk2.le)
            (mul_nonneg p.hs0.le p.epsSSl_pos.le)
  have hid : p.k2 * (p.e0 / p.km) * (p.s0 * p.epsSSl) =
      (p.km1 + p.k2) * (p.s0 * p.epsSSl * p.epsMM) := by
    rw [p.epsMM_def, p.km_def]
    field_simp [p.hk1.ne', (add_pos p.hkm1 p.hk2).ne']
  linarith

/-- Post-crossing linear bound on `L = c - g(s)`: for `t_cross ≤ t₀ ≤ t`,
`c(t) - g(s(t)) ≤ (c(t₀) - g(s(t₀))) exp(-k₁ K_M (t - t₀)) + s₀ ε_{SSl} ε_{MM} (1 - exp(...))`.
-/
theorem IsMMSolution.qssDiff_le_of_tCross_le (h : p.IsMMSolution s c) {t0 t : ℝ}
    (ht0 : h.tCross ≤ t0) (ht : t0 ≤ t) :
    c t - p.qssManifold (s t) ≤
      (c t0 - p.qssManifold (s t0)) * Real.exp (-p.k1 * p.km * (t - t0)) +
        p.s0 * p.epsSSl * p.epsMM * (1 - Real.exp (-p.k1 * p.km * (t - t0))) := by
  let k : ℝ := p.km1 + p.k2
  have hk_eq : p.k1 * p.km = k := p.k1_mul_km
  have hk_pos : 0 < k := add_pos p.hkm1 p.hk2
  let M : ℝ := p.s0 * p.epsSSl * p.epsMM
  let u : ℝ → ℝ := fun r ↦ (c t0 - p.qssManifold (s t0)) * Real.exp (-k * (r - t0)) +
    M * (1 - Real.exp (-k * (r - t0)))
  have hu0 : u t0 = c t0 - p.qssManifold (s t0) := by simp [u]
  have hu_deriv : ∀ r, HasDerivAt u (-k * u r + k * M) r := by
    intro r
    have hlin : HasDerivAt (fun v ↦ -k * (v - t0)) (-k) r :=
      (((hasDerivAt_id' r).sub_const t0).const_mul (-k)).congr_deriv (mul_one (-k))
    have hexp := hlin.exp
    have hd1 := hexp.const_mul (c t0 - p.qssManifold (s t0))
    have hd2 := ((hasDerivAt_const r 1).sub hexp).const_mul M
    refine (hd1.add hd2).congr_deriv ?_
    dsimp only [u]
    ring
  let L : ℝ → ℝ := fun v ↦ c v - p.qssManifold (s v)
  have hL_cont : ContinuousOn L (Icc t0 t) := fun r hr ↦
    (h.hasDerivWithinAt_qssDiff_exact
      (h.tCross_pos.le.trans (ht0.trans hr.1))).continuousWithinAt.mono
      (fun _ hv ↦ h.tCross_pos.le.trans (ht0.trans hv.1))
  have hL_deriv : ∀ r ∈ Ioo t0 t, HasDerivAt L
      (-(k + p.k1 * s r) * (1 + p.km * p.e0 / (p.km + s r) ^ 2) * L r +
        p.k2 * (p.km * p.e0 / (p.km + s r) ^ 2) * c r) r := by
    intro r hr
    have hr_pos : 0 < r := h.tCross_pos.trans_le (ht0.trans hr.1.le)
    exact (h.hasDerivWithinAt_qssDiff_exact hr_pos.le).hasDerivAt (Ici_mem_nhds hr_pos)
  have hL_le : ∀ r ∈ Ioo t0 t,
      -(k + p.k1 * s r) * (1 + p.km * p.e0 / (p.km + s r) ^ 2) * L r +
        p.k2 * (p.km * p.e0 / (p.km + s r) ^ 2) * c r ≤ -k * L r + k * M := by
    intro r hr
    have htc_r : h.tCross ≤ r := ht0.trans hr.1.le
    have hr0 : 0 ≤ r := h.tCross_pos.le.trans htc_r
    have hLr_nonneg : 0 ≤ L r := sub_nonneg.mpr (h.qssManifold_le_c_of_tCross_le htc_r)
    have h1 : k ≤ (k + p.k1 * s r) * (1 + p.km * p.e0 / (p.km + s r) ^ 2) := by
      have hks : 0 ≤ p.k1 * s r := mul_nonneg p.hk1.le (h.s_nonneg hr0)
      have hg' : 0 ≤ p.km * p.e0 / (p.km + s r) ^ 2 :=
        div_nonneg (mul_nonneg p.km_pos.le p.he0.le) (sq_nonneg _)
      nlinarith
    have hterm1 : -(k + p.k1 * s r) * (1 + p.km * p.e0 / (p.km + s r) ^ 2) * L r ≤ -k * L r := by
      nlinarith
    have hterm2 : p.k2 * (p.km * p.e0 / (p.km + s r) ^ 2) * c r ≤ k * M :=
      k2_gPrime_c_le h hr0
    linarith
  have hcomp := ODE.ode_comparison_le_of_le (a := t0) (b := t) (K := 0)
    (F := fun _ y ↦ -k * y + k * M) le_rfl hL_cont
    (fun r _ ↦ (hu_deriv r).continuousAt.continuousWithinAt)
    hL_deriv (fun r _ ↦ hu_deriv r)
    (fun _ _ y1 y2 hy ↦ by nlinarith [hk_pos]) hL_le (fun _ _ ↦ le_rfl)
    hu0.ge t ⟨ht, le_rfl⟩
  dsimp only [L, u, M] at hcomp
  rw [show -p.k1 * p.km * (t - t0) = -k * (t - t0) by linear_combination -(t - t0) * hk_eq]
  exact hcomp

/-- Sharp post-crossing bound for `t ≥ t_cross`: `0 ≤ c(t) - g(s(t)) ≤ s₀ ε_{SSl} ε_{MM}`. -/
theorem IsMMSolution.qssDiff_le_s0_epsSSl_epsMM (h : p.IsMMSolution s c)
    {t : ℝ} (ht : h.tCross ≤ t) :
    0 ≤ c t - p.qssManifold (s t) ∧ c t - p.qssManifold (s t) ≤ p.s0 * p.epsSSl * p.epsMM := by
  refine ⟨sub_nonneg.mpr (h.qssManifold_le_c_of_tCross_le ht), ?_⟩
  have hbd := h.qssDiff_le_of_tCross_le le_rfl ht
  rw [h.c_tCross, sub_self, zero_mul, zero_add] at hbd
  have hexp_le : 1 - Real.exp (-p.k1 * p.km * (t - h.tCross)) ≤ 1 := by
    linarith [Real.exp_pos (-p.k1 * p.km * (t - h.tCross))]
  have hM : 0 ≤ p.s0 * p.epsSSl * p.epsMM := by positivity [p.hs0, p.epsSSl_pos, p.epsMM_pos]
  exact hbd.trans (mul_le_of_le_one_right hM hexp_le)

/-- Pre-crossing lower bound on `L = c - g(s)`: for `0 ≤ t₀ ≤ t ≤ t_cross`,
`(c(t₀) - g(s(t₀))) exp(-k₁ K_M (t - t₀)) ≤ c(t) - g(s(t)) ≤ 0`. -/
theorem IsMMSolution.qssDiff_ge_of_le_tCross (h : p.IsMMSolution s c) {t0 t : ℝ}
    (ht0 : 0 ≤ t0) (ht : t0 ≤ t) (htc : t ≤ h.tCross) :
    (c t0 - p.qssManifold (s t0)) * Real.exp (-p.k1 * p.km * (t - t0)) ≤
      c t - p.qssManifold (s t) := by
  let k : ℝ := p.km1 + p.k2
  have hk_eq : p.k1 * p.km = k := p.k1_mul_km
  have hk_pos : 0 < k := add_pos p.hkm1 p.hk2
  let L : ℝ → ℝ := fun v ↦ c v - p.qssManifold (s v)
  have hsub : Icc t0 t ⊆ Ici 0 := fun _ hr ↦ ht0.trans hr.1
  have hL_cont : ContinuousOn L (Icc t0 t) := fun r hr ↦
    (h.hasDerivWithinAt_qssDiff_exact (hsub hr)).continuousWithinAt.mono hsub
  have hd : ∀ r ∈ Ioo t0 t, HasDerivAt L
      (-(k + p.k1 * s r) * (1 + p.km * p.e0 / (p.km + s r) ^ 2) * L r +
        p.k2 * (p.km * p.e0 / (p.km + s r) ^ 2) * c r) r := by
    intro r hr
    have hr_pos : 0 < r := ht0.trans_lt hr.1
    exact (h.hasDerivWithinAt_qssDiff_exact hr_pos.le).hasDerivAt (Ici_mem_nhds hr_pos)
  have hineq : ∀ r ∈ Ioo t0 t,
      0 ≤ (-(k + p.k1 * s r) * (1 + p.km * p.e0 / (p.km + s r) ^ 2) * L r +
        p.k2 * (p.km * p.e0 / (p.km + s r) ^ 2) * c r) + k * L r := by
    intro r hr
    have hr0 : 0 ≤ r := ht0.trans hr.1.le
    have hrtc : r ≤ h.tCross := hr.2.le.trans htc
    have hLr_nonpos : L r ≤ 0 := sub_nonpos.mpr (h.c_le_qssManifold_of_le_tCross hr0 hrtc)
    have h1 : k ≤ (k + p.k1 * s r) * (1 + p.km * p.e0 / (p.km + s r) ^ 2) := by
      have hks : 0 ≤ p.k1 * s r := mul_nonneg p.hk1.le (h.s_nonneg hr0)
      have hg' : 0 ≤ p.km * p.e0 / (p.km + s r) ^ 2 :=
        div_nonneg (mul_nonneg p.km_pos.le p.he0.le) (sq_nonneg _)
      nlinarith
    have hterm1 : 0 ≤ (-(k + p.k1 * s r) * (1 + p.km * p.e0 / (p.km + s r) ^ 2) + k) * L r :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hLr_nonpos
    have hterm2 : 0 ≤ p.k2 * (p.km * p.e0 / (p.km + s r) ^ 2) * c r := by
      have hg' : 0 ≤ p.km * p.e0 / (p.km + s r) ^ 2 :=
        div_nonneg (mul_nonneg p.km_pos.le p.he0.le) (sq_nonneg _)
      exact mul_nonneg (mul_nonneg p.hk2.le hg') (h.c_nonneg hr0)
    linarith
  have hlow := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg
    (q := fun _ ↦ k) ht hL_cont continuousOn_const intervalIntegrable_const hd hineq
  have hint : ∫ _ in t0..t, k = k * (t - t0) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hint] at hlow
  have harg : -(k * (t - t0)) = -p.k1 * p.km * (t - t0) := by
    linear_combination (t - t0) * hk_eq
  rw [harg] at hlow
  exact hlow

/-- Repaired quadratic Lyapunov bound on distance to the QSS manifold:
for all `0 ≤ t₀ ≤ t`,
`L(t)² ≤ L(t₀)² exp(-k₁ K_M (t - t₀)) + s₀² ε_{SSl}² ε_{MM}² (1 - exp(-k₁ K_M (t - t0)))`.
with sharp steady-state coefficient `1` and scaling `s₀²`. -/
theorem IsMMSolution.qssDiff_sq_le_repaired (h : p.IsMMSolution s c) {t0 t : ℝ}
    (ht0 : 0 ≤ t0) (ht : t0 ≤ t) :
    (c t - p.qssManifold (s t)) ^ 2 ≤
      (c t0 - p.qssManifold (s t0)) ^ 2 * Real.exp (-p.k1 * p.km * (t - t0)) +
        p.s0 ^ 2 * p.epsSSl ^ 2 * p.epsMM ^ 2 * (1 - Real.exp (-p.k1 * p.km * (t - t0))) := by
  let L : ℝ → ℝ := fun r ↦ c r - p.qssManifold (s r)
  let theta : ℝ := Real.exp (-p.k1 * p.km * (t - t0))
  have htheta_pos : 0 < theta := Real.exp_pos _
  have htheta_le : theta ≤ 1 := by
    dsimp only [theta]
    rw [Real.exp_le_one_iff]
    have hnn : 0 ≤ p.k1 * p.km * (t - t0) :=
      mul_nonneg (mul_pos p.hk1 p.km_pos).le (sub_nonneg.mpr ht)
    linarith
  let M : ℝ := p.s0 * p.epsSSl * p.epsMM
  have hM_nonneg : 0 ≤ M := by positivity [p.hs0, p.epsSSl_pos, p.epsMM_pos]
  have hM_sq : M ^ 2 = p.s0 ^ 2 * p.epsSSl ^ 2 * p.epsMM ^ 2 := by dsimp only [M]; ring
  rcases le_or_gt h.tCross t0 with htc_le | ht0_lt
  · have hlin := h.qssDiff_le_of_tCross_le htc_le ht
    have hLt_nonneg : 0 ≤ L t := sub_nonneg.mpr (h.qssManifold_le_c_of_tCross_le (htc_le.trans ht))
    have hsq_le : L t ^ 2 ≤ (theta * L t0 + (1 - theta) * M) ^ 2 := by
      have h1 : L t ≤ theta * L t0 + (1 - theta) * M := by dsimp only [theta, M]; linarith
      nlinarith [hLt_nonneg]
    have hjensen : (theta * L t0 + (1 - theta) * M) ^ 2 ≤
        theta * L t0 ^ 2 + (1 - theta) * M ^ 2 := by
      have hdiff : (theta * L t0 ^ 2 + (1 - theta) * M ^ 2) -
          (theta * L t0 + (1 - theta) * M) ^ 2 = theta * (1 - theta) * (L t0 - M) ^ 2 := by ring
      have hnn : 0 ≤ theta * (1 - theta) * (L t0 - M) ^ 2 :=
        mul_nonneg (mul_nonneg htheta_pos.le (sub_nonneg.mpr htheta_le)) (sq_nonneg _)
      linarith
    linarith [hM_sq]
  · rcases le_or_gt t h.tCross with hle_tc | htc_lt
    · have hge := h.qssDiff_ge_of_le_tCross ht0 ht hle_tc
      have hLt_nonpos : L t ≤ 0 :=
        sub_nonpos.mpr (h.c_le_qssManifold_of_le_tCross (ht0.trans ht) hle_tc)
      have hLt0_nonpos : L t0 ≤ 0 :=
        sub_nonpos.mpr (h.c_le_qssManifold_of_le_tCross ht0 ht0_lt.le)
      have hsq1 : L t ^ 2 ≤ (L t0 * theta) ^ 2 := by
        have hneg : 0 ≤ -L t := by linarith
        have hle_neg : -L t ≤ (-L t0) * theta := by dsimp only [theta]; linarith
        nlinarith [hneg]
      have hsq2 : (L t0 * theta) ^ 2 = theta ^ 2 * L t0 ^ 2 := by ring
      have hsq3 : theta ^ 2 * L t0 ^ 2 ≤ theta * L t0 ^ 2 := by
        nlinarith [sq_nonneg (L t0), htheta_pos, htheta_le]
      have hrest : 0 ≤ (1 - theta) * M ^ 2 := mul_nonneg (sub_nonneg.mpr htheta_le) (sq_nonneg M)
      linarith [hM_sq]
    · have hlin := h.qssDiff_le_of_tCross_le le_rfl htc_lt.le
      rw [h.c_tCross, sub_self, zero_mul, zero_add] at hlin
      have hLt_nonneg : 0 ≤ L t := sub_nonneg.mpr (h.qssManifold_le_c_of_tCross_le htc_lt.le)
      let theta2 : ℝ := Real.exp (-p.k1 * p.km * (t - h.tCross))
      have htheta_lt : theta ≤ theta2 := by
        dsimp only [theta, theta2]
        rw [Real.exp_le_exp]
        have hkk : 0 < p.k1 * p.km := mul_pos p.hk1 p.km_pos
        nlinarith [hkk, ht0_lt]
      have htheta2_le : theta2 ≤ 1 := by
        dsimp only [theta2]
        rw [Real.exp_le_one_iff]
        have hnn : 0 ≤ p.k1 * p.km * (t - h.tCross) :=
          mul_nonneg (mul_pos p.hk1 p.km_pos).le (sub_nonneg.mpr htc_lt.le)
        linarith
      have hLt_le : L t ≤ (1 - theta) * M := by
        calc L t ≤ M * (1 - theta2) := hlin
          _ ≤ M * (1 - theta) := mul_le_mul_of_nonneg_left (by linarith) hM_nonneg
          _ = (1 - theta) * M := mul_comm _ _
      have hsq1 : L t ^ 2 ≤ ((1 - theta) * M) ^ 2 := by nlinarith [hLt_nonneg]
      have hsq2 : ((1 - theta) * M) ^ 2 ≤ (1 - theta) * M ^ 2 := by
        have h1 : (1 - theta) ^ 2 ≤ 1 - theta := by
          have hnn : 0 ≤ 1 - theta := sub_nonneg.mpr htheta_le
          nlinarith [htheta_pos]
        calc ((1 - theta) * M) ^ 2 = (1 - theta) ^ 2 * M ^ 2 := by ring
          _ ≤ (1 - theta) * M ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg M)
      have hrest : 0 ≤ L t0 ^ 2 * theta := mul_nonneg (sq_nonneg _) htheta_pos.le
      linarith [hM_sq]

/-- Repaired normalized quadratic Lyapunov bound from `(s₀, 0)`: for all `t ≥ 0`,
`L(t)² / s₀² ≤ ε_{SSl}² (exp(-k₁ K_M t) + ε_{MM}² (1 - exp(-k₁ K_M t)))`. -/
theorem IsMMSolution.qssDiff_sq_div_s0_le_repaired (h : p.IsMMSolution s c)
    {t : ℝ} (ht : 0 ≤ t) :
    (c t - p.qssManifold (s t)) ^ 2 / p.s0 ^ 2 ≤
      p.epsSSl ^ 2 * (Real.exp (-p.k1 * p.km * t) +
        p.epsMM ^ 2 * (1 - Real.exp (-p.k1 * p.km * t))) := by
  have hgen := h.qssDiff_sq_le_repaired le_rfl ht
  rw [h.s_zero, h.c_zero, zero_sub, neg_sq, p.qssManifold_s0, p.cTilde_eq_epsSSl_mul, sub_zero]
    at hgen
  rw [div_le_iff₀ (sq_pos_of_pos p.hs0)]
  linarith

/-- Threshold time `\widehat t = (2 / (k_{-1} + k₂)) log(1 / ε_{MM})` for approach to the
QSS manifold. -/
def tHat (p : Kinetics) : ℝ := (2 / (p.km1 + p.k2)) * Real.log (1 / p.epsMM)

theorem tHat_def (p : Kinetics) : p.tHat = (2 / (p.km1 + p.k2)) * Real.log (1 / p.epsMM) := rfl

/-- Normalized distance to the QSS manifold beyond `\widehat t`: whenever `ε_{MM} < 1` and
`t ≥ \widehat t`, `|c(t) - g(s(t))| / s₀ ≤ √(3/2) ε_{SSl} ε_{MM}`. -/
theorem IsMMSolution.qssDiff_div_s0_le_of_tHat_le (h : p.IsMMSolution s c)
    (hmm : p.epsMM < 1) {t : ℝ} (ht : p.tHat ≤ t) :
    |c t - p.qssManifold (s t)| / p.s0 ≤ Real.sqrt (3 / 2) * p.epsSSl * p.epsMM := by
  have hlog_pos : 0 < Real.log (1 / p.epsMM) :=
    Real.log_pos ((one_lt_div p.epsMM_pos).mpr hmm)
  have htHat_pos : 0 < p.tHat := by
    rw [p.tHat_def]
    exact mul_pos (div_pos (by norm_num) (add_pos p.hkm1 p.hk2)) hlog_pos
  have ht0 : 0 ≤ t := htHat_pos.le.trans ht
  have hexp_le : Real.exp (-(p.km1 + p.k2) * t) ≤ p.epsMM ^ 2 := by
    have hmul : (p.km1 + p.k2) * p.tHat = 2 * Real.log (1 / p.epsMM) := by
      rw [p.tHat_def]
      field_simp [(add_pos p.hkm1 p.hk2).ne']
    have hineq : -(p.km1 + p.k2) * t ≤ -(2 * Real.log (1 / p.epsMM)) := by
      have h1 : (p.km1 + p.k2) * p.tHat ≤ (p.km1 + p.k2) * t :=
        mul_le_mul_of_nonneg_left ht (add_pos p.hkm1 p.hk2).le
      linarith
    calc Real.exp (-(p.km1 + p.k2) * t)
        ≤ Real.exp (-(2 * Real.log (1 / p.epsMM))) := Real.exp_le_exp.mpr hineq
      _ = Real.exp (Real.log (p.epsMM ^ 2)) := by
            congr 1
            rw [one_div, Real.log_inv, Real.log_pow]
            ring
      _ = p.epsMM ^ 2 := Real.exp_log (sq_pos_of_pos p.epsMM_pos)
  have habs_le : |c t - p.qssManifold (s t)| ≤ p.s0 * p.epsSSl * p.epsMM := by
    rcases le_or_gt h.tCross t with htc | hlt
    · have hpost := h.qssDiff_le_s0_epsSSl_epsMM htc
      rw [abs_of_nonneg hpost.1]
      exact hpost.2
    · have hpre := h.qssDiff_ge_of_le_tCross le_rfl ht0 hlt.le
      rw [h.c_zero, h.s_zero, zero_sub, sub_zero, p.qssManifold_s0, p.cTilde_eq_epsSSl_mul] at hpre
      have hneg : c t - p.qssManifold (s t) ≤ 0 :=
        sub_nonpos.mpr (h.c_le_qssManifold_of_le_tCross ht0 hlt.le)
      rw [abs_of_nonpos hneg]
      have h1 : Real.exp (-p.k1 * p.km * t) = Real.exp (-(p.km1 + p.k2) * t) := by
        congr 1; linear_combination -t * p.k1_mul_km
      have hmm_sq : p.epsMM ^ 2 ≤ p.epsMM := by nlinarith [p.epsMM_pos]
      calc -(c t - p.qssManifold (s t))
          ≤ (p.epsSSl * p.s0) * Real.exp (-p.k1 * p.km * t) := by linarith
        _ ≤ (p.epsSSl * p.s0) * p.epsMM ^ 2 := by
              rw [h1]; exact mul_le_mul_of_nonneg_left hexp_le (mul_nonneg p.epsSSl_pos.le p.hs0.le)
        _ ≤ (p.epsSSl * p.s0) * p.epsMM :=
              mul_le_mul_of_nonneg_left hmm_sq (mul_nonneg p.epsSSl_pos.le p.hs0.le)
        _ = p.s0 * p.epsSSl * p.epsMM := by ring
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (3 / 2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc |c t - p.qssManifold (s t)| / p.s0
      ≤ (p.s0 * p.epsSSl * p.epsMM) / p.s0 :=
          div_le_div_of_nonneg_right habs_le p.hs0.le
    _ = 1 * (p.epsSSl * p.epsMM) := by field_simp [p.hs0.ne']
    _ ≤ Real.sqrt (3 / 2) * (p.epsSSl * p.epsMM) :=
          mul_le_mul_of_nonneg_right h1_le_sqrt (mul_nonneg p.epsSSl_pos.le p.epsMM_pos.le)
    _ = Real.sqrt (3 / 2) * p.epsSSl * p.epsMM := by ring

end Approach

/-! ### 3. Open System with Substrate Inflow (`Remark~\ref{someelserem}`) -/

section Inflow

variable (p : Kinetics)

/-- Substrate drift with constant inflow `k₀`: `\dot s = k₀ - k₁ e₀ s + (k_{-1} + k₁ s) c`. -/
def mmInflowDriftS (k0 s c : ℝ) : ℝ := k0 - p.k1 * p.e0 * s + (p.km1 + p.k1 * s) * c

theorem mmInflowDriftS_def (k0 s c : ℝ) :
    p.mmInflowDriftS k0 s c = k0 - p.k1 * p.e0 * s + (p.km1 + p.k1 * s) * c := rfl

theorem mmInflowDriftS_eq (k0 s c : ℝ) : p.mmInflowDriftS k0 s c = k0 + p.mmDriftS s c := by
  rw [mmInflowDriftS_def, p.mmDriftS_def]; ring

theorem mmInflowDriftS_add_mmDriftC (k0 s c : ℝ) :
    p.mmInflowDriftS k0 s c + p.mmDriftC s c = k0 - p.k2 * c := by
  rw [mmInflowDriftS_eq, add_assoc, p.mmDriftS_add_mmDriftC]; ring

/-- Planar vector field `(s, c) ↦ (\dot s, \dot c)` of the open Michaelis--Menten system with
constant substrate inflow `k₀`. -/
def mmInflowVecField (k0 : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (p.mmInflowDriftS k0 x.1 x.2, p.mmDriftC x.1 x.2)

theorem mmInflowVecField_def (k0 : ℝ) (x : ℝ × ℝ) :
    p.mmInflowVecField k0 x = (p.mmInflowDriftS k0 x.1 x.2, p.mmDriftC x.1 x.2) := rfl

/-- Mass-action network for the open Michaelis--Menten mechanism with constant substrate inflow
`∅ → S` at rate `k₀` (`Remark~\ref{someelserem}`). -/
def mmInflowNetwork (k0 : ℝ) : ODE.MassActionNetwork (Fin 4) (Fin 5) (Fin 4) ℝ where
  complexMatrix := Matrix.of fun i u ↦
    match i, u with
    | 0, 0 => 1 | 1, 0 => 1 | 2, 1 => 1 | 0, 2 => 1 | 3, 2 => 1 | 1, 4 => 1 | _, _ => 0
  sourceComplex := ![0, 1, 1, 3]
  targetComplex := ![1, 0, 2, 4]
  rate := ![p.k1, p.km1, p.k2, k0]

theorem mmInflowNetwork_hasNonnegRates {k0 : ℝ} (hk0 : 0 ≤ k0) :
    (p.mmInflowNetwork k0).HasNonnegRates := fun j ↦ by
  fin_cases j <;> simp [mmInflowNetwork, p.hk1.le, p.hkm1.le, p.hk2.le, hk0]

theorem massActionDrift_mmInflowNetwork (k0 : ℝ) (x : Fin 4 → ℝ) :
    (p.mmInflowNetwork k0).massActionDrift x =
      ![(p.km1 + p.k2) * x 2 - p.k1 * x 0 * x 1,
        k0 - p.k1 * x 0 * x 1 + p.km1 * x 2,
        p.k1 * x 0 * x 1 - (p.km1 + p.k2) * x 2,
        p.k2 * x 2] := by
  ext i
  rw [ODE.MassActionNetwork.massActionDrift_apply]
  simp only [ODE.MassActionNetwork.stoichiometricMatrixRing_apply,
    ODE.MassActionNetwork.massActionFlux_def,
    ODE.MassActionNetwork.complexMonomial_def,
    Fin.sum_univ_four, Fin.prod_univ_four]
  fin_cases i <;> simp [mmInflowNetwork] <;> ring

/-- Predicate expressing that `(s, c)` is a global forward solution of the open Michaelis--Menten
ODE with constant inflow `k₀` and initial value `(0, 0)` on `[0, ∞)` (`Remark~\ref{someelserem}`).
-/
def IsMMInflowSolution (k0 : ℝ) (s c : ℝ → ℝ) : Prop :=
  s 0 = 0 ∧ c 0 = 0 ∧
  ∀ t ∈ Ici (0 : ℝ),
    0 ≤ s t ∧ 0 ≤ c t ∧
    HasDerivWithinAt s (p.mmInflowDriftS k0 (s t) (c t)) (Ici 0) t ∧
    HasDerivWithinAt c (p.mmDriftC (s t) (c t)) (Ici 0) t

theorem isMMInflowSolution_def (k0 : ℝ) (s c : ℝ → ℝ) :
    p.IsMMInflowSolution k0 s c =
      (s 0 = 0 ∧ c 0 = 0 ∧
      ∀ t ∈ Ici (0 : ℝ),
        0 ≤ s t ∧ 0 ≤ c t ∧
        HasDerivWithinAt s (p.mmInflowDriftS k0 (s t) (c t)) (Ici 0) t ∧
        HasDerivWithinAt c (p.mmDriftC (s t) (c t)) (Ici 0) t) := rfl

section IsMMInflowSolutionAPI

variable {p} {k0 : ℝ} {s c : ℝ → ℝ}

theorem IsMMInflowSolution.s_zero (h : p.IsMMInflowSolution k0 s c) : s 0 = 0 := h.1
theorem IsMMInflowSolution.c_zero (h : p.IsMMInflowSolution k0 s c) : c 0 = 0 := h.2.1

theorem IsMMInflowSolution.s_nonneg (h : p.IsMMInflowSolution k0 s c) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ s t := (h.2.2 t ht).1

theorem IsMMInflowSolution.c_nonneg (h : p.IsMMInflowSolution k0 s c) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ c t := (h.2.2 t ht).2.1

theorem IsMMInflowSolution.hasDerivWithinAt_s (h : p.IsMMInflowSolution k0 s c) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt s (p.mmInflowDriftS k0 (s t) (c t)) (Ici 0) t :=
  (h.2.2 t ht).2.2.1

theorem IsMMInflowSolution.hasDerivWithinAt_c (h : p.IsMMInflowSolution k0 s c) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt c (p.mmDriftC (s t) (c t)) (Ici 0) t :=
  (h.2.2 t ht).2.2.2

theorem IsMMInflowSolution.hasDerivAt_s (h : p.IsMMInflowSolution k0 s c) {t : ℝ} (ht : 0 < t) :
    HasDerivAt s (p.mmInflowDriftS k0 (s t) (c t)) t :=
  (h.hasDerivWithinAt_s ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem IsMMInflowSolution.hasDerivAt_c (h : p.IsMMInflowSolution k0 s c) {t : ℝ} (ht : 0 < t) :
    HasDerivAt c (p.mmDriftC (s t) (c t)) t :=
  (h.hasDerivWithinAt_c ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem IsMMInflowSolution.continuousOn_s (h : p.IsMMInflowSolution k0 s c) :
    ContinuousOn s (Ici 0) :=
  fun _ ht ↦ (h.hasDerivWithinAt_s ht).continuousWithinAt

theorem IsMMInflowSolution.continuousOn_c (h : p.IsMMInflowSolution k0 s c) :
    ContinuousOn c (Ici 0) :=
  fun _ ht ↦ (h.hasDerivWithinAt_c ht).continuousWithinAt

theorem IsMMInflowSolution.c_le_e0 (h : p.IsMMInflowSolution k0 s c) {t : ℝ} (ht : 0 ≤ t) :
    c t ≤ p.e0 := by
  have hbd : ∀ r ∈ Ici (0 : ℝ), p.e0 < c r → p.mmDriftC (s r) (c r) ≤ 0 := by
    intro r hr hcr
    rw [p.mmDriftC_def]
    have hs : 0 ≤ s r := h.s_nonneg hr
    have hid : p.k1 * p.e0 * s r - (p.k1 * s r + p.km1 + p.k2) * c r =
        p.k1 * s r * (p.e0 - c r) - (p.km1 + p.k2) * c r := by ring
    rw [hid]
    nlinarith [mul_nonneg p.hk1.le hs, mul_nonneg (add_pos p.hkm1 p.hk2).le (lt_trans p.he0 hcr).le]
  exact ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici h.continuousOn_c
    (fun r hr ↦ (h.hasDerivWithinAt_c hr).mono (Ici_subset_Ici.mpr hr))
    (by rw [h.c_zero]; exact p.he0.le) hbd t ht

theorem IsMMInflowSolution.s_add_c_le (h : p.IsMMInflowSolution k0 s c) {t : ℝ} (ht : 0 ≤ t) :
    s t + c t ≤ k0 * t := by
  have hanti : AntitoneOn (fun r ↦ s r + c r - k0 * r) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      ((h.continuousOn_s.add h.continuousOn_c).sub (continuousOn_const.mul continuousOn_id))
      (f' := fun r ↦ -p.k2 * c r) ?_ ?_
    · intro r hr
      rw [interior_Ici] at hr
      have hlin : HasDerivAt (fun u ↦ k0 * u) k0 r :=
        ((hasDerivAt_id' r).const_mul k0).congr_deriv (mul_one k0)
      exact ((((h.hasDerivAt_s hr).add (h.hasDerivAt_c hr)).sub hlin).congr_deriv
        (by rw [p.mmInflowDriftS_add_mmDriftC]; ring)).hasDerivWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.hk2.le) (h.c_nonneg hr.le)
  have hle := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [h.s_zero, h.c_zero, mul_zero, add_zero, sub_zero] at hle
  linarith

private lemma contDiff_mmInflowVecField (k0 : ℝ) : ContDiff ℝ 1 (p.mmInflowVecField k0) := by
  have h1 : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ p.mmInflowDriftS k0 x.1 x.2) := by
    simp only [mmInflowDriftS_def]; fun_prop
  have h2 : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ p.mmDriftC x.1 x.2) := by
    simp only [mmDriftC_def]; fun_prop
  exact h1.prodMk h2

theorem IsMMInflowSolution.eqOn {s₁ c₁ s₂ c₂ : ℝ → ℝ}
    (h1 : p.IsMMInflowSolution k0 s₁ c₁) (h2 : p.IsMMInflowSolution k0 s₂ c₂) :
    EqOn s₁ s₂ (Ici 0) ∧ EqOn c₁ c₂ (Ici 0) := by
  have heq := ODE.eqOn_Ici_of_contDiffOn_open (E := ℝ × ℝ) isOpen_univ
    (p.contDiff_mmInflowVecField k0).contDiffOn
    (γ₁ := fun t ↦ (s₁ t, c₁ t)) (γ₂ := fun t ↦ (s₂ t, c₂ t))
    (fun t ht ↦ ⟨mem_univ _, (h1.hasDerivWithinAt_s ht).prodMk (h1.hasDerivWithinAt_c ht)⟩)
    (fun t ht ↦ ⟨mem_univ _, (h2.hasDerivWithinAt_s ht).prodMk (h2.hasDerivWithinAt_c ht)⟩)
    (Prod.ext (h1.s_zero.trans h2.s_zero.symm) (h1.c_zero.trans h2.c_zero.symm))
  exact ⟨fun t ht ↦ congrArg Prod.fst (heq ht), fun t ht ↦ congrArg Prod.snd (heq ht)⟩

/-- Exact open-system QSS-distance derivative identity (`Remark~\ref{someelserem}`):
`d/dt (c - g(s)) = -(k_{-1} + k₂ + k₁ s)(1 + g'(s))(c - g(s)) + g'(s)(k₂ c - k₀)`. -/
theorem IsMMInflowSolution.hasDerivWithinAt_qssDiff_exact (h : p.IsMMInflowSolution k0 s c)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ c r - p.qssManifold (s r))
      (-(p.km1 + p.k2 + p.k1 * s t) * (1 + p.km * p.e0 / (p.km + s t) ^ 2) *
          (c t - p.qssManifold (s t)) +
        (p.km * p.e0 / (p.km + s t) ^ 2) * (p.k2 * c t - k0)) (Ici 0) t := by
  have hg : HasDerivAt p.qssManifold (p.km * p.e0 / (p.km + s t) ^ 2) (s t) :=
    p.hasDerivAt_qssManifold (by linarith [p.km_pos, h.s_nonneg ht])
  have hd := (h.hasDerivWithinAt_c ht).sub (hg.comp_hasDerivWithinAt t (h.hasDerivWithinAt_s ht))
  refine hd.congr_deriv ?_
  have hs_add : p.mmInflowDriftS k0 (s t) (c t) = k0 - p.k2 * c t - p.mmDriftC (s t) (c t) := by
    linarith [p.mmInflowDriftS_add_mmDriftC k0 (s t) (c t)]
  rw [hs_add, p.mmDriftC_eq_qssManifold (by linarith [p.km_pos, h.s_nonneg ht])]
  ring

/-- Open-system quadratic Lyapunov derivative (`Remark~\ref{someelserem}`):
`d/dt (c - g(s))² = -2 (k_{-1} + k₂ + k₁ s)(1 + g'(s))(c - g(s))² + 2 g'(s)(k₂ c - k₀)(c - g(s))`.
-/
theorem IsMMInflowSolution.hasDerivWithinAt_qssDiff_sq (h : p.IsMMInflowSolution k0 s c)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ (c r - p.qssManifold (s r)) ^ 2)
      (-2 * (p.km1 + p.k2 + p.k1 * s t) * (1 + p.km * p.e0 / (p.km + s t) ^ 2) *
          (c t - p.qssManifold (s t)) ^ 2 +
        2 * (p.km * p.e0 / (p.km + s t) ^ 2) * (p.k2 * c t - k0) *
          (c t - p.qssManifold (s t))) (Ici 0) t := by
  have h1 := h.hasDerivWithinAt_qssDiff_exact ht
  exact (h1.pow 2).congr_deriv (by ring)

/-- Open-system quadratic QSS distance bound (`Remark~\ref{someelserem}`): starting from
`(s(0), c(0)) = (0, 0)` with inflow `k₀ ≥ 0`,
`(c(t) - g(s(t)))² ≤ (e₀ max(k₂ e₀, k₀) / (K_M (k_{-1} + k₂)))² (1 - exp(-(k_{-1} + k₂) t))`.
When `k₀ > 0` is fixed and `e₀ = ε e₀^*`, this steady-state term is of order `ε²` rather than
`ε⁴`; order `ε⁴` is recovered only when `k₀` is also of order `ε`. -/
theorem IsMMInflowSolution.qssDiff_sq_le (h : p.IsMMInflowSolution k0 s c) (hk0 : 0 ≤ k0)
    {t : ℝ} (ht : 0 ≤ t) :
    let M : ℝ := (p.e0 / p.km) * max (p.k2 * p.e0) k0 / (p.km1 + p.k2)
    (c t - p.qssManifold (s t)) ^ 2 ≤ M ^ 2 * (1 - Real.exp (-(p.km1 + p.k2) * t)) ∧
    M ^ 2 * (1 - Real.exp (-(p.km1 + p.k2) * t)) ≤ M ^ 2 := by
  intro M
  let k : ℝ := p.km1 + p.k2
  have hk_pos : 0 < k := add_pos p.hkm1 p.hk2
  have hM_nn : 0 ≤ M := by
    dsimp only [M]; positivity [p.he0, p.km_pos, p.hkm1, p.hk2, le_max_right (p.k2 * p.e0) k0]
  have hsecond : M ^ 2 * (1 - Real.exp (-k * t)) ≤ M ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg M) (by linarith [Real.exp_pos (-k * t)])
  refine ⟨?_, hsecond⟩
  let f : ℝ → ℝ := fun r ↦ (c r - p.qssManifold (s r)) ^ 2
  let u : ℝ → ℝ := fun r ↦ M ^ 2 * (1 - Real.exp (-k * r))
  have hf_cont : ContinuousOn f (Icc 0 t) := fun r hr ↦
    ((h.hasDerivWithinAt_qssDiff_sq hr.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hu_deriv : ∀ r, HasDerivAt u (-k * u r + k * M ^ 2) r := fun r ↦ by
    have hl := (((hasDerivAt_id' r).const_mul (-k)).congr_deriv (mul_one _)).exp
    refine (((hasDerivAt_const r (1 : ℝ)).sub hl).const_mul (M ^ 2)).congr_deriv ?_
    dsimp only [u]; ring
  have hf_ineq : ∀ r ∈ Ioo 0 t,
      -2 * (k + p.k1 * s r) * (1 + p.km * p.e0 / (p.km + s r) ^ 2) * f r +
        2 * (p.km * p.e0 / (p.km + s r) ^ 2) * (p.k2 * c r - k0) *
          (c r - p.qssManifold (s r)) ≤ -k * f r + k * M ^ 2 := fun r hr ↦ by
    have hr0 : 0 ≤ r := hr.1.le
    let L : ℝ := c r - p.qssManifold (s r)
    have hfr : f r = L ^ 2 := rfl
    have hg'_nn : 0 ≤ p.km * p.e0 / (p.km + s r) ^ 2 :=
      div_nonneg (mul_nonneg p.km_pos.le p.he0.le) (sq_nonneg _)
    have hg'_le : p.km * p.e0 / (p.km + s r) ^ 2 ≤ p.e0 / p.km :=
      p.deriv_qssManifold_le (h.s_nonneg hr0)
    have hc_le : c r ≤ p.e0 := h.c_le_e0 hr0
    have hc_nn : 0 ≤ c r := h.c_nonneg hr0
    have hdiff_abs : |p.k2 * c r - k0| ≤ max (p.k2 * p.e0) k0 := abs_le.mpr
      ⟨by linarith [mul_nonneg p.hk2.le hc_nn, le_max_right (p.k2 * p.e0) k0],
       by linarith [mul_le_mul_of_nonneg_left hc_le p.hk2.le, le_max_left (p.k2 * p.e0) k0]⟩
    have ha_le : (p.km * p.e0 / (p.km + s r) ^ 2) * |p.k2 * c r - k0| ≤ k * M := by
      have hid : k * M = (p.e0 / p.km) * max (p.k2 * p.e0) k0 := mul_div_cancel₀ _ hk_pos.ne'
      rw [hid]
      exact mul_le_mul hg'_le hdiff_abs (abs_nonneg _) (div_pos p.he0 p.km_pos).le
    have hcross : 2 * (p.km * p.e0 / (p.km + s r) ^ 2) * (p.k2 * c r - k0) * L ≤
        k * L ^ 2 + k * M ^ 2 := by
      have h1 : (p.km * p.e0 / (p.km + s r) ^ 2) * (p.k2 * c r - k0) * L ≤ k * M * |L| := by
        calc (p.km * p.e0 / (p.km + s r) ^ 2) * (p.k2 * c r - k0) * L
            ≤ |(p.km * p.e0 / (p.km + s r) ^ 2) * (p.k2 * c r - k0) * L| := le_abs_self _
          _ = (p.km * p.e0 / (p.km + s r) ^ 2) * |p.k2 * c r - k0| * |L| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hg'_nn]
          _ ≤ (k * M) * |L| := mul_le_mul_of_nonneg_right ha_le (abs_nonneg L)
      have hcs : 2 * (k * M * |L|) ≤ k * L ^ 2 + k * M ^ 2 := by
        have hsq : 0 ≤ k * (|L| - M) ^ 2 := mul_nonneg hk_pos.le (sq_nonneg _)
        nlinarith [sq_abs L]
      linarith
    have hks : k ≤ (k + p.k1 * s r) * (1 + p.km * p.e0 / (p.km + s r) ^ 2) :=
      (le_add_of_nonneg_right (mul_nonneg p.hk1.le (h.s_nonneg hr0))).trans
        (le_mul_of_one_le_right
          (by linarith [hk_pos, mul_nonneg p.hk1.le (h.s_nonneg hr0)]) (by linarith))
    have hfirst : -2 * (k + p.k1 * s r) * (1 + p.km * p.e0 / (p.km + s r) ^ 2) * L ^ 2 ≤
        -2 * k * L ^ 2 := by nlinarith [sq_nonneg L]
    linarith
  exact ODE.ode_comparison_le_of_le (a := 0) (b := t) (K := 0) (F := fun _ y ↦ -k * y + k * M ^ 2)
    le_rfl hf_cont (fun r _ ↦ (hu_deriv r).continuousAt.continuousWithinAt)
    (fun r hr ↦ (h.hasDerivWithinAt_qssDiff_sq hr.1.le).hasDerivAt (Ici_mem_nhds hr.1))
    (fun r _ ↦ hu_deriv r) (fun _ _ _ _ hy ↦ by nlinarith [hk_pos]) hf_ineq
    (fun _ _ ↦ le_rfl) (by simp [f, u, h.s_zero, h.c_zero]) t ⟨ht, le_rfl⟩

end IsMMInflowSolutionAPI

/-- Global existence and uniqueness of the open Michaelis--Menten solution starting at `(0, 0)`
on `[0, ∞)` for any inflow rate `k₀ ≥ 0` (`Remark~\ref{someelserem}`). -/
theorem existsUnique_mmInflowSolution {k0 : ℝ} (hk0 : 0 ≤ k0) :
    ∃ (s c : ℝ → ℝ), p.IsMMInflowSolution k0 s c ∧
      ∀ s' c', p.IsMMInflowSolution k0 s' c' → EqOn s' s (Ici 0) ∧ EqOn c' c (Ici 0) := by
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open (E := ℝ × ℝ) isOpen_univ
      (p.contDiff_mmInflowVecField k0).contDiffOn (mem_univ (0, 0))
  have hIci : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      let T : ℝ := sSup J
      have hT_pos : 0 < T := lt_of_lt_of_le (half_pos hε)
        (hlub.1 (hball (by simpa [Real.dist_eq, abs_of_pos hε] using half_lt_self hε)))
      have hIco : Ico 0 T ⊆ J := fun t ht ↦ by
        obtain ⟨u, hu, htu, -⟩ := hlub.exists_between ht.2; exact hJ_ord.out h0J hu ⟨ht.1, htu.le⟩
      let s : ℝ → ℝ := fun t ↦ (γ t).1
      let c : ℝ → ℝ := fun t ↦ (γ t).2
      have hbox : ∀ t ∈ Ico 0 T, γ t ∈ Icc 0 (k0 * T) ×ˢ Icc 0 p.e0 := fun t ht ↦ by
        let x : ℝ → Fin 4 → ℝ := fun u ↦ ![p.e0 - c u, s u, c u, k0 * u - s u - c u]
        have hcont_γ : ContinuousOn γ (Icc 0 t) := fun u hu ↦
          (hγ_sol u (hIco ⟨hu.1, hu.2.trans_lt ht.2⟩)).2.continuousAt.continuousWithinAt
        have hcont_s : ContinuousOn s (Icc 0 t) := continuous_fst.comp_continuousOn hcont_γ
        have hcont_c : ContinuousOn c (Icc 0 t) := continuous_snd.comp_continuousOn hcont_γ
        have hx_cont : ContinuousOn x (Icc 0 t) := by
          rw [continuousOn_pi]; intro i; fin_cases i
          · exact continuousOn_const.sub hcont_c
          · exact hcont_s
          · exact hcont_c
          · exact ((continuousOn_const.mul continuousOn_id).sub hcont_s).sub hcont_c
        have hx_deriv : ∀ u ∈ Ioo 0 t,
            HasDerivAt x ((p.mmInflowNetwork k0).massActionDrift (x u)) u := fun u hu ↦ by
          have hγu := (hγ_sol u (hIco ⟨hu.1.le, hu.2.trans ht.2⟩)).2
          have hus : HasDerivAt s (p.mmInflowDriftS k0 (s u) (c u)) u :=
            hγu.hasFDerivAt.fst.hasDerivAt.congr_deriv (by simp [mmInflowVecField_def, s, c])
          have huc : HasDerivAt c (p.mmDriftC (s u) (c u)) u :=
            hγu.hasFDerivAt.snd.hasDerivAt.congr_deriv (by simp [mmInflowVecField_def, s, c])
          have hue : HasDerivAt (fun v ↦ p.e0 - c v) (-p.mmDriftC (s u) (c u)) u :=
            ((hasDerivAt_const u p.e0).sub huc).congr_deriv (by ring)
          have hlin : HasDerivAt (fun v ↦ k0 * v) k0 u :=
            ((hasDerivAt_id' u).const_mul k0).congr_deriv (mul_one k0)
          have hup : HasDerivAt (fun v ↦ k0 * v - s v - c v)
              (k0 - p.mmInflowDriftS k0 (s u) (c u) - p.mmDriftC (s u) (c u)) u :=
            (hlin.sub hus).sub huc
          rw [hasDerivAt_pi, p.massActionDrift_mmInflowNetwork]
          intro i; fin_cases i
          · exact hue.congr_deriv (by dsimp only [x]; simp [mmDriftC_def]; ring)
          · exact hus.congr_deriv (by dsimp only [x]; simp [mmInflowDriftS_def]; ring)
          · exact huc.congr_deriv (by dsimp only [x]; simp [mmDriftC_def]; ring)
          · exact hup.congr_deriv (by
              dsimp only [x]; simp [mmInflowDriftS_def, mmDriftC_def]; ring)
        have hs0 : s 0 = 0 := congrArg Prod.fst hγ0
        have hc0 : c 0 = 0 := congrArg Prod.snd hγ0
        have hx0 : ∀ i, 0 ≤ x 0 i := fun i ↦ by fin_cases i <;> simp [x, hs0, hc0, p.he0.le]
        have hnn := (p.mmInflowNetwork k0).nonneg_along_trajectory_of_hasDerivAt
          (p.mmInflowNetwork_hasNonnegRates hk0) hx_cont hx_deriv hx0 t ⟨ht.1, le_rfl⟩
        have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
        exact ⟨⟨h1, by nlinarith [ht.2]⟩, ⟨h2, by linarith⟩⟩
      let K : Set (ℝ × ℝ) := Icc 0 (k0 * T) ×ˢ Icc 0 p.e0
      obtain ⟨r, hr_Ioo, hr_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hT_pos)
        (hescape hbdd K (isCompact_Icc.prod isCompact_Icc) (subset_univ K))).exists
      exact hr_notK (hbox r ⟨hr_Ioo.1.le, hr_Ioo.2⟩)
    intro t ht; obtain ⟨u, hu, htu⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hu ⟨ht, htu.le⟩
  let s : ℝ → ℝ := fun t ↦ (γ t).1
  let c : ℝ → ℝ := fun t ↦ (γ t).2
  have hnn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ s t ∧ 0 ≤ c t := fun t ht ↦ by
    let x : ℝ → Fin 4 → ℝ := fun u ↦ ![p.e0 - c u, s u, c u, k0 * u - s u - c u]
    have hcont_γ : ContinuousOn γ (Icc 0 t) :=
      fun u hu ↦ (hγ_sol u (hIci hu.1)).2.continuousAt.continuousWithinAt
    have hcont_s : ContinuousOn s (Icc 0 t) := continuous_fst.comp_continuousOn hcont_γ
    have hcont_c : ContinuousOn c (Icc 0 t) := continuous_snd.comp_continuousOn hcont_γ
    have hx_cont : ContinuousOn x (Icc 0 t) := by
      rw [continuousOn_pi]; intro i; fin_cases i
      · exact continuousOn_const.sub hcont_c
      · exact hcont_s
      · exact hcont_c
      · exact ((continuousOn_const.mul continuousOn_id).sub hcont_s).sub hcont_c
    have hx_deriv : ∀ u ∈ Ioo 0 t,
        HasDerivAt x ((p.mmInflowNetwork k0).massActionDrift (x u)) u := fun u hu ↦ by
      have hγu := (hγ_sol u (hIci hu.1.le)).2
      have hus : HasDerivAt s (p.mmInflowDriftS k0 (s u) (c u)) u :=
        hγu.hasFDerivAt.fst.hasDerivAt.congr_deriv (by simp [mmInflowVecField_def, s, c])
      have huc : HasDerivAt c (p.mmDriftC (s u) (c u)) u :=
        hγu.hasFDerivAt.snd.hasDerivAt.congr_deriv (by simp [mmInflowVecField_def, s, c])
      have hue : HasDerivAt (fun v ↦ p.e0 - c v) (-p.mmDriftC (s u) (c u)) u :=
        ((hasDerivAt_const u p.e0).sub huc).congr_deriv (by ring)
      have hlin : HasDerivAt (fun v ↦ k0 * v) k0 u :=
        ((hasDerivAt_id' u).const_mul k0).congr_deriv (mul_one k0)
      have hup : HasDerivAt (fun v ↦ k0 * v - s v - c v)
          (k0 - p.mmInflowDriftS k0 (s u) (c u) - p.mmDriftC (s u) (c u)) u :=
        (hlin.sub hus).sub huc
      rw [hasDerivAt_pi, p.massActionDrift_mmInflowNetwork]
      intro i; fin_cases i
      · exact hue.congr_deriv (by dsimp only [x]; simp [mmDriftC_def]; ring)
      · exact hus.congr_deriv (by dsimp only [x]; simp [mmInflowDriftS_def]; ring)
      · exact huc.congr_deriv (by dsimp only [x]; simp [mmDriftC_def]; ring)
      · exact hup.congr_deriv (by dsimp only [x]; simp [mmInflowDriftS_def, mmDriftC_def]; ring)
    have hs0 : s 0 = 0 := congrArg Prod.fst hγ0
    have hc0 : c 0 = 0 := congrArg Prod.snd hγ0
    have hx0 : ∀ i, 0 ≤ x 0 i := fun i ↦ by fin_cases i <;> simp [x, hs0, hc0, p.he0.le]
    have hm := (p.mmInflowNetwork k0).nonneg_along_trajectory_of_hasDerivAt
      (p.mmInflowNetwork_hasNonnegRates hk0) hx_cont hx_deriv hx0 t ⟨ht, le_rfl⟩
    exact ⟨by simpa [x] using hm 1, by simpa [x] using hm 2⟩
  have hsol : p.IsMMInflowSolution k0 s c :=
    ⟨congrArg Prod.fst hγ0, congrArg Prod.snd hγ0, fun t ht ↦
      ⟨(hnn t ht).1, (hnn t ht).2,
        ((hγ_sol t (hIci ht)).2.hasFDerivAt.fst.hasDerivAt.hasDerivWithinAt).congr_deriv
          (by simp [mmInflowVecField_def, s, c]),
        ((hγ_sol t (hIci ht)).2.hasFDerivAt.snd.hasDerivAt.hasDerivWithinAt).congr_deriv
          (by simp [mmInflowVecField_def, s, c])⟩⟩
  exact ⟨s, c, hsol, fun s' c' h' ↦ h'.eqOn hsol⟩

end Inflow

end Kinetics

end Papers.arxiv_2305_12602

