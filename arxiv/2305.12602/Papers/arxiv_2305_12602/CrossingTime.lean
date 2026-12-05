module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Justin Eilertsen, Santiago Schnell, and Sebastian Walcher, "Rigorous estimates for the quasi-steady
state approximation of the Michaelis--Menten reaction mechanism at low enzyme concentrations",
arXiv:2305.12602 (staged 2023-05-21), https://arxiv.org/abs/2305.12602. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_12602.Approach

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Crossing-Time Bounds and Transient Substrate Depletion

Formalization of Section 3.2 of Eilertsen, Schnell, and Walcher (2023):
explicit lower and upper bounds `t_ℓ`, `t_ℓ^\dagger`, `t_u(q)`, `t_u^\dagger(q)` on the
crossing time `t_cross`, lower and upper bounds on transient substrate depletion
`(s₀ - s_cross) / s₀`, explicit parameter criteria ensuring `t_cross ≤ t_u^\dagger(q)`,
and the relative error bound between `t_u^\dagger(q)` and `t_u^\dagger(1)`.

## Main declarations

- `Papers.arxiv_2305_12602.Kinetics.tEll`,
  `Papers.arxiv_2305_12602.Kinetics.tEllDagger`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.tEll_le_tCross`,
  `Papers.arxiv_2305_12602.Kinetics.tEllDagger_le_tEll`.
- `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.s_tEllDagger_le`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.initLoss_lower_bound`.
- `Papers.arxiv_2305_12602.Kinetics.tU`,
  `Papers.arxiv_2305_12602.Kinetics.tUDagger`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.tCross_le_tU`,
  `Papers.arxiv_2305_12602.Kinetics.tU_le_tUDagger`.
- `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.s_tUDagger_ge_exp`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.initLoss_upper_bound`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.uppertime_criteria`,
  `Papers.arxiv_2305_12602.Kinetics.tUDagger_relErr_le`.

## Source correspondence

- `sm_6_-_preprint.tex` (staged `2023-05-21`):
  - §3.2: `Lemma~\ref{lowertimelem}` (`tEll`, `tEllDagger`, `tEll_le_tCross`, `tEllDagger_le_tEll`),
    `Proposition~\ref{initlosslowprop}` (`s_tEllDagger_le`, `initLoss_lower_bound`),
    `Lemma~\ref{uppertimelem}` (`tU`, `tUDagger`, `tCross_le_tU`, `tU_le_tUDagger`),
    `Proposition~\ref{stuplem}` (`s_tUDagger_ge_exp`, `initLoss_upper_bound`),
    `Proposition~\ref{uppertimeprop}` (`uppertime_criteria`),
    `Lemma~\ref{tuto1}` (`tUDagger_relErr_le`).

## Formalization Notes

- `Proposition~\ref{initlosslowprop}` requires `ε_{SSl} ≤ 1` (ensuring `0 ≤ t_ℓ^\dagger` and
  preventing the lower-bound expression from exceeding `1`); `Proposition~\ref{stuplem}`
  `\eqref{redinitvalest}` requires `t_cross ≤ t_u^\dagger(q)` (counterexamples in `Errata.lean`).
-/

@[expose] public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2305_12602

namespace Kinetics

/-! ### 3. Lower and Upper Crossing-Time Bounds and Transient Substrate Depletion (§3.2) -/

section CrossingTimeBounds

/-- Explicit lower crossing-time bound `t_ℓ`. -/
def tEll (p : Kinetics) : ℝ :=
  (p.k1 * (p.km + p.s0) * (1 + p.epsSSl))⁻¹ *
    Real.log (1 + ((p.km1 + p.k2) / p.k2) * (1 + p.epsSSl) / p.epsSSl)

theorem tEll_def (p : Kinetics) :
    p.tEll = (p.k1 * (p.km + p.s0) * (1 + p.epsSSl))⁻¹ *
      Real.log (1 + ((p.km1 + p.k2) / p.k2) * (1 + p.epsSSl) / p.epsSSl) := rfl

theorem tEll_pos (p : Kinetics) : 0 < p.tEll := by
  rw [tEll_def]
  have h1 : 0 < (p.k1 * (p.km + p.s0) * (1 + p.epsSSl))⁻¹ := by
    positivity [p.hk1, p.km_pos, p.hs0, p.epsSSl_pos]
  have h2 : 0 < Real.log (1 + ((p.km1 + p.k2) / p.k2) * (1 + p.epsSSl) / p.epsSSl) := by
    apply Real.log_pos
    have hpos : 0 < ((p.km1 + p.k2) / p.k2) * (1 + p.epsSSl) / p.epsSSl := by
      positivity [p.hkm1, p.hk2, p.epsSSl_pos]
    linarith
  exact mul_pos h1 h2

/-- Simplified lower crossing-time estimate `t_ℓ^\dagger`. -/
def tEllDagger (p : Kinetics) : ℝ :=
  p.tSSl * (1 - p.epsSSl) * (Real.log (1 / p.epsSSl) + Real.log ((p.km1 + p.k2) / p.k2))

theorem tEllDagger_def (p : Kinetics) :
    p.tEllDagger =
      p.tSSl * (1 - p.epsSSl) * (Real.log (1 / p.epsSSl) + Real.log ((p.km1 + p.k2) / p.k2)) := rfl

/-- Lower bound on the QSS crossing time: for the solution starting at `(s₀, 0)`,
`t_ℓ ≤ t_cross`. -/
theorem IsMMSolution.tEll_le_tCross {p : Kinetics} {s c : ℝ → ℝ} (h : p.IsMMSolution s c) :
    p.tEll ≤ h.tCross := by
  by_contra hlt
  push Not at hlt
  let A_star : ℝ := p.k1 * (p.km + p.e0 + p.s0)
  let B_star : ℝ := p.k2 * (p.e0 * p.s0 / (p.km + p.s0)) * (p.e0 / p.km)
  have hA_pos : 0 < A_star := mul_pos p.hk1 (by positivity [p.km_pos, p.he0, p.hs0])
  have hA_eq : A_star = p.k1 * (p.km + p.s0) * (1 + p.epsSSl) := by
    dsimp only [A_star]
    rw [p.epsSSl_def]
    have hden : p.km + p.s0 ≠ 0 := (add_pos p.km_pos p.hs0).ne'
    field_simp [hden]
    ring
  have hB_eq : B_star / A_star =
      p.s0 * p.epsSSl * (p.k2 / (p.k1 * p.km * (1 + p.epsSSl)) * p.epsSSl) := by
    dsimp only [B_star]
    rw [hA_eq, p.epsSSl_def]
    have hden1 : p.km + p.s0 ≠ 0 := (add_pos p.km_pos p.hs0).ne'
    have hden2 : 1 + p.e0 / (p.km + p.s0) ≠ 0 := by positivity [p.he0, p.km_pos, p.hs0]
    field_simp [hden1, hden2, p.hk1.ne', p.km_pos.ne']
  let L_star : ℝ → ℝ := fun t ↦ -(B_star / A_star + p.qssManifold p.s0) * Real.exp (-A_star * t) +
    B_star / A_star
  have hL_star_0 : L_star 0 = -p.qssManifold p.s0 := by
    dsimp only [L_star]
    rw [mul_zero, Real.exp_zero, mul_one]
    ring
  have hL_star_tEll : L_star p.tEll = 0 := by
    have harg_pos : 0 < 1 + ((p.km1 + p.k2) / p.k2) * (1 + p.epsSSl) / p.epsSSl := by
      have : 0 < ((p.km1 + p.k2) / p.k2) * (1 + p.epsSSl) / p.epsSSl := by
        positivity [p.hkm1, p.hk2, p.epsSSl_pos]
      linarith
    have hexp : Real.exp (-A_star * p.tEll) =
        (1 + ((p.km1 + p.k2) / p.k2) * (1 + p.epsSSl) / p.epsSSl)⁻¹ := by
      have hmul : -A_star * p.tEll =
          -Real.log (1 + ((p.km1 + p.k2) / p.k2) * (1 + p.epsSSl) / p.epsSSl) := by
        rw [hA_eq, p.tEll_def]
        have hne : p.k1 * (p.km + p.s0) * (1 + p.epsSSl) ≠ 0 := by
          positivity [p.hk1, p.km_pos, p.hs0, p.epsSSl_pos]
        calc -(p.k1 * (p.km + p.s0) * (1 + p.epsSSl)) *
              ((p.k1 * (p.km + p.s0) * (1 + p.epsSSl))⁻¹ *
                Real.log (1 + ((p.km1 + p.k2) / p.k2) * (1 + p.epsSSl) / p.epsSSl))
            = -((p.k1 * (p.km + p.s0) * (1 + p.epsSSl)) *
                (p.k1 * (p.km + p.s0) * (1 + p.epsSSl))⁻¹) *
                Real.log (1 + ((p.km1 + p.k2) / p.k2) * (1 + p.epsSSl) / p.epsSSl) := by ring
          _ = -Real.log (1 + ((p.km1 + p.k2) / p.k2) * (1 + p.epsSSl) / p.epsSSl) := by
                rw [mul_inv_cancel₀ hne]; ring
      rw [hmul, Real.exp_neg, Real.exp_log harg_pos]
    dsimp only [L_star]
    rw [hexp, hB_eq, p.qssManifold_s0, p.cTilde_eq_epsSSl_mul, p.k1_mul_km]
    have hmul_eq : p.s0 * p.epsSSl * (p.k2 / ((p.km1 + p.k2) * (1 + p.epsSSl)) * p.epsSSl) +
          p.epsSSl * p.s0 =
        (p.s0 * p.epsSSl * (p.k2 / ((p.km1 + p.k2) * (1 + p.epsSSl)) * p.epsSSl)) *
          (1 + (p.km1 + p.k2) / p.k2 * (1 + p.epsSSl) / p.epsSSl) := by
      have hne1 : 1 + p.epsSSl ≠ 0 := by positivity [p.epsSSl_pos]
      field_simp [hne1, p.hk2.ne', (add_pos p.hkm1 p.hk2).ne', p.epsSSl_pos.ne']
    rw [hmul_eq, neg_mul, mul_assoc, mul_inv_cancel₀ harg_pos.ne', mul_one, neg_add_cancel]
  have hL_star_deriv : ∀ r, HasDerivAt L_star (-A_star * L_star r + B_star) r := by
    intro r
    have hlin : HasDerivAt (fun v ↦ -A_star * v) (-A_star) r :=
      ((hasDerivAt_id' r).const_mul (-A_star)).congr_deriv (mul_one (-A_star))
    have hexp := hlin.exp.const_mul (-(B_star / A_star + p.qssManifold p.s0))
    refine (hexp.add_const (B_star / A_star)).congr_deriv ?_
    dsimp only [L_star]
    field_simp [hA_pos.ne']
    ring
  let L : ℝ → ℝ := fun r ↦ c r - p.qssManifold (s r)
  have hL_cont : ContinuousOn L (Icc 0 h.tCross) := fun r hr ↦
    (h.hasDerivWithinAt_qssDiff_exact hr.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hL_deriv : ∀ r ∈ Ioo 0 h.tCross,
      HasDerivAt L (-p.qssLinearA (s r) * L r + p.qssLinearB (s r)) r := fun r hr ↦
    (h.hasDerivWithinAt_qssDiff_linear hr.1.le).hasDerivAt (Ici_mem_nhds hr.1)
  have hL_le : ∀ r ∈ Ioo 0 h.tCross,
      -p.qssLinearA (s r) * L r + p.qssLinearB (s r) ≤ -A_star * L r + B_star := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1.le
    have hrc : r ≤ h.tCross := hr.2.le
    have hs_mem : 0 < s r ∧ s r ≤ p.s0 := ⟨h.s_pos hr0, h.s_le_s0 hr0⟩
    have hLr_nonpos : L r ≤ 0 := sub_nonpos.mpr (h.c_le_qssManifold_of_le_tCross hr0 hrc)
    have hA_le : p.qssLinearA (s r) ≤ A_star := by
      rw [p.qssLinearA_def]
      have h1 : p.km1 + p.k2 + p.k1 * s r = p.k1 * (p.km + s r) := by
        rw [mul_add, p.k1_mul_km]
      have h2 : p.km1 + p.k1 * s r ≤ p.k1 * (p.km + s r) := by
        linarith [p.hk2]
      have hg'_nonneg : 0 ≤ p.km * p.e0 / (p.km + s r) ^ 2 :=
        div_nonneg (mul_nonneg p.km_pos.le p.he0.le) (sq_nonneg _)
      have h3 : (p.km * p.e0 / (p.km + s r) ^ 2) * (p.km1 + p.k1 * s r) ≤
          (p.km * p.e0 / (p.km + s r) ^ 2) * (p.k1 * (p.km + s r)) :=
        mul_le_mul_of_nonneg_left h2 hg'_nonneg
      have h4 : (p.km * p.e0 / (p.km + s r) ^ 2) * (p.k1 * (p.km + s r)) =
          p.k1 * p.e0 * (p.km / (p.km + s r)) := by
        have hden : p.km + s r ≠ 0 := (add_pos p.km_pos hs_mem.1).ne'
        field_simp [hden]
      have h5 : p.km / (p.km + s r) ≤ 1 :=
        (div_le_one (add_pos p.km_pos hs_mem.1)).mpr (le_add_of_nonneg_right hs_mem.1.le)
      have h6 : p.k1 * p.e0 * (p.km / (p.km + s r)) ≤ p.k1 * p.e0 := by
        nlinarith [mul_nonneg p.hk1.le p.he0.le]
      have h7 : p.k1 * (p.km + s r) ≤ p.k1 * (p.km + p.s0) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hs_mem.2 p.km) p.hk1.le
      dsimp only [A_star]
      linarith
    have hB_le : p.qssLinearB (s r) ≤ B_star := by
      rw [p.qssLinearB_def]
      have hg_le : p.qssManifold (s r) ≤ p.e0 * p.s0 / (p.km + p.s0) := by
        rw [← p.cTilde_def, ← p.qssManifold_s0]
        exact p.strictMonoOn_qssManifold.monotoneOn hs_mem.1.le p.hs0.le hs_mem.2
      have hg'_le : p.km * p.e0 / (p.km + s r) ^ 2 ≤ p.e0 / p.km :=
        p.deriv_qssManifold_le hs_mem.1.le
      have hg_nonneg : 0 ≤ p.qssManifold (s r) := p.qssManifold_nonneg hs_mem.1.le
      have hg'_nonneg : 0 ≤ p.km * p.e0 / (p.km + s r) ^ 2 :=
        div_nonneg (mul_nonneg p.km_pos.le p.he0.le) (sq_nonneg _)
      calc p.k2 * (p.km * p.e0 / (p.km + s r) ^ 2) * p.qssManifold (s r)
          ≤ p.k2 * (p.e0 / p.km) * p.qssManifold (s r) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg'_le p.hk2.le) hg_nonneg
        _ ≤ p.k2 * (p.e0 / p.km) * (p.e0 * p.s0 / (p.km + p.s0)) :=
              mul_le_mul_of_nonneg_left hg_le (by positivity [p.hk2, p.he0, p.km_pos])
        _ = B_star := by dsimp only [B_star]; ring
    nlinarith
  have hcomp := ODE.ode_comparison_le_of_le (a := 0) (b := h.tCross) (K := 0)
    (F := fun _ y ↦ -A_star * y + B_star) le_rfl hL_cont
    (fun r _ ↦ (hL_star_deriv r).continuousAt.continuousWithinAt)
    hL_deriv (fun r _ ↦ hL_star_deriv r)
    (fun _ _ y1 y2 hy ↦ by nlinarith [hA_pos]) hL_le (fun _ _ ↦ le_rfl)
    (by dsimp only [L]; rw [h.c_zero, h.s_zero, zero_sub, hL_star_0]) h.tCross
    ⟨h.tCross_pos.le, le_rfl⟩
  have hL_tc : L h.tCross = 0 := by dsimp only [L]; rw [h.c_tCross, sub_self]
  have hL_star_neg : L_star h.tCross < 0 := by
    have hcoeff : 0 < B_star / A_star + p.qssManifold p.s0 := by
      have hBA_nn : 0 ≤ B_star / A_star :=
        div_nonneg (by positivity [p.hk2, p.he0, p.hs0, p.km_pos]) hA_pos.le
      linarith [p.qssManifold_pos p.hs0]
    have hexp_gt : Real.exp (-A_star * p.tEll) < Real.exp (-A_star * h.tCross) :=
      Real.exp_lt_exp.mpr (by nlinarith [hA_pos, hlt])
    have hlt_val : L_star h.tCross < L_star p.tEll := by
      dsimp only [L_star]
      nlinarith
    linarith [hL_star_tEll]
  linarith

theorem tEllDagger_le_tEll (p : Kinetics) (heps : p.epsSSl ≤ 1) : p.tEllDagger ≤ p.tEll := by
  have hlog_bd : Real.log (1 / p.epsSSl) + Real.log ((p.km1 + p.k2) / p.k2) ≤
      Real.log (1 + ((p.km1 + p.k2) / p.k2) * (1 + p.epsSSl) / p.epsSSl) := by
    rw [← Real.log_mul (one_div_ne_zero p.epsSSl_pos.ne')
      (div_pos (add_pos p.hkm1 p.hk2) p.hk2).ne']
    apply Real.log_le_log (mul_pos (one_div_pos.mpr p.epsSSl_pos)
      (div_pos (add_pos p.hkm1 p.hk2) p.hk2))
    have h1 : 1 / p.epsSSl * ((p.km1 + p.k2) / p.k2) =
        ((p.km1 + p.k2) / p.k2) * 1 / p.epsSSl := by ring
    have h2 : ((p.km1 + p.k2) / p.k2) * 1 / p.epsSSl ≤
        ((p.km1 + p.k2) / p.k2) * (1 + p.epsSSl) / p.epsSSl := by
      have hpos : 0 ≤ (p.km1 + p.k2) / p.k2 :=
        div_nonneg (add_pos p.hkm1 p.hk2).le p.hk2.le
      have h1eps : (1 : ℝ) ≤ 1 + p.epsSSl := by linarith [p.epsSSl_pos]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1eps hpos) p.epsSSl_pos.le
    linarith
  have hpre : 0 ≤ p.tSSl * (1 - p.epsSSl) :=
    mul_nonneg p.tSSl_pos.le (sub_nonneg.mpr heps)
  have hmul1 : p.tEllDagger ≤
      p.tSSl * (1 - p.epsSSl) *
        Real.log (1 + ((p.km1 + p.k2) / p.k2) * (1 + p.epsSSl) / p.epsSSl) :=
    mul_le_mul_of_nonneg_left hlog_bd hpre
  have hlog_pos : 0 ≤ Real.log (1 + ((p.km1 + p.k2) / p.k2) * (1 + p.epsSSl) / p.epsSSl) := by
    apply Real.log_nonneg
    have : 0 ≤ ((p.km1 + p.k2) / p.k2) * (1 + p.epsSSl) / p.epsSSl := by
      positivity [p.hkm1, p.hk2, p.epsSSl_pos]
    linarith
  have h1eps : 1 - p.epsSSl ≤ (1 + p.epsSSl)⁻¹ := by
    have hpos : 0 < 1 + p.epsSSl := by linarith [p.epsSSl_pos]
    rw [← one_div, le_div_iff₀ hpos]
    nlinarith [sq_nonneg p.epsSSl]
  have hpre2 : p.tSSl * (1 - p.epsSSl) ≤ (p.k1 * (p.km + p.s0) * (1 + p.epsSSl))⁻¹ := by
    have hmul_inv : (p.k1 * (p.km + p.s0) * (1 + p.epsSSl))⁻¹ =
        p.tSSl * (1 + p.epsSSl)⁻¹ := by
      rw [p.tSSl_def, mul_inv]
    rw [hmul_inv]
    exact mul_le_mul_of_nonneg_left h1eps p.tSSl_pos.le
  exact hmul1.trans (mul_le_mul_of_nonneg_right hpre2 hlog_pos)

private lemma tEllDagger_nonneg_of_epsSSl_le_one {p : Kinetics} (heps : p.epsSSl ≤ 1) :
    0 ≤ p.tEllDagger := by
  rw [p.tEllDagger_def]
  have hlog_eq : Real.log (1 / p.epsSSl) + Real.log ((p.km1 + p.k2) / p.k2) =
      Real.log (p.k1 * p.km / (p.epsSSl * p.k2)) := by
    rw [← Real.log_mul (one_div_ne_zero p.epsSSl_pos.ne')
      (div_pos (add_pos p.hkm1 p.hk2) p.hk2).ne', ← p.k1_mul_km]
    congr 1; ring
  rw [hlog_eq]
  have hge1 : 1 ≤ p.k1 * p.km / (p.epsSSl * p.k2) := by
    rw [one_le_div (mul_pos p.epsSSl_pos p.hk2), p.k1_mul_km]
    have h1 : p.epsSSl * p.k2 ≤ 1 * p.k2 := mul_le_mul_of_nonneg_right heps p.hk2.le
    linarith [p.hkm1]
  exact mul_nonneg (mul_nonneg p.tSSl_pos.le (sub_nonneg.mpr heps)) (Real.log_nonneg hge1)

private lemma exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hf0 : f 0 = 0 := by simp [f]
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (((continuous_const.sub continuous_id).add
        ((continuous_pow 2).div_const 2)).sub
        (Real.continuous_exp.comp continuous_neg)).continuousOn
    · intro u _
      exact (((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).add
        (((hasDerivAt_pow 2 u).div_const 2))).sub
        ((hasDerivAt_id' u).neg.exp))).differentiableAt.differentiableWithinAt
    · intro u _
      have hd : HasDerivAt f (-1 + u + Real.exp (-u)) u := by
        have h1 : HasDerivAt (fun v : ℝ ↦ 1 - v + v ^ 2 / 2) (-1 + u) u := by
          have ha := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).add
            ((hasDerivAt_pow 2 u).div_const 2)
          refine ha.congr_deriv ?_
          ring
        have h2 : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
          have hex := (hasDerivAt_id' u).neg.exp
          refine (hex.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
          change Real.exp (-u) * -1 = -Real.exp (-u)
          ring
        refine (h1.sub h2).congr_deriv ?_
        ring
      rw [hd.deriv]
      linarith [Real.add_one_le_exp (-u)]
  have hle : f 0 ≤ f x := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

/-- Upper bound on `s(t_ℓ^\dagger) / s₀` under `ε_{SSl} ≤ 1` (ensuring `0 ≤ t_ℓ^\dagger`). -/
theorem IsMMSolution.s_tEllDagger_le {p : Kinetics} {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    (heps : p.epsSSl ≤ 1) :
    s p.tEllDagger / p.s0 ≤ p.km1 / (p.km1 + p.k2) +
      (p.k2 / (p.km1 + p.k2)) *
        Real.exp (-(p.epsSSl * p.km / (p.km + p.s0)) * (1 - p.epsSSl) *
          Real.log (p.k1 * p.km / (p.epsSSl * p.k2))) := by
  have htd : 0 ≤ p.tEllDagger := tEllDagger_nonneg_of_epsSSl_le_one heps
  have hup := h.s_le_upperExp htd
  have hlog_eq : Real.log (1 / p.epsSSl) + Real.log ((p.km1 + p.k2) / p.k2) =
      Real.log (p.k1 * p.km / (p.epsSSl * p.k2)) := by
    rw [← Real.log_mul (one_div_ne_zero p.epsSSl_pos.ne')
      (div_pos (add_pos p.hkm1 p.hk2) p.hk2).ne', ← p.k1_mul_km]
    congr 1; ring
  have hexp_arg : -(p.k1 * p.e0 * p.km / (p.km + p.s0)) * p.tEllDagger =
      -(p.epsSSl * p.km / (p.km + p.s0)) * (1 - p.epsSSl) *
        Real.log (p.k1 * p.km / (p.epsSSl * p.k2)) := by
    rw [p.tEllDagger_def, hlog_eq, p.tSSl_def, p.epsSSl_def]
    field_simp [p.hk1.ne', (add_pos p.km_pos p.hs0).ne']
  rw [hexp_arg] at hup
  exact (div_le_iff₀ p.hs0).mpr (by linarith)

/-- Lower bound on transient relative substrate depletion under `ε_{SSl} ≤ 1`:
when `ε_{SSl} ≤ 1` and `ε_{SSl} log(k₁ K_M / (k₂ ε_{SSl})) < 1`,
`(s₀ - s_cross) / s₀ ≥ (s₀ - s(t_ℓ^\dagger)) / s₀ ≥ ...`. -/
theorem IsMMSolution.initLoss_lower_bound {p : Kinetics} {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    (heps : p.epsSSl ≤ 1)
    (hcond : p.epsSSl * Real.log (p.k1 * p.km / (p.k2 * p.epsSSl)) < 1) :
    (p.k2 / (2 * p.k1 * (p.km + p.s0))) * p.epsSSl * (1 - p.epsSSl) *
        Real.log (p.k1 * p.km / (p.epsSSl * p.k2)) ≤
      (p.s0 - s p.tEllDagger) / p.s0 ∧
    (p.s0 - s p.tEllDagger) / p.s0 ≤ (p.s0 - h.sCross) / p.s0 := by
  have htd : 0 ≤ p.tEllDagger := tEllDagger_nonneg_of_epsSSl_le_one heps
  have hle_tc : p.tEllDagger ≤ h.tCross := (p.tEllDagger_le_tEll heps).trans h.tEll_le_tCross
  have hs_cross_le : h.sCross ≤ s p.tEllDagger :=
    h.strictAntiOn_s.antitoneOn (mem_Ici.mpr htd) (mem_Ici.mpr h.tCross_pos.le) hle_tc
  have hsecond : (p.s0 - s p.tEllDagger) / p.s0 ≤ (p.s0 - h.sCross) / p.s0 :=
    div_le_div_of_nonneg_right (sub_le_sub_left hs_cross_le p.s0) p.hs0.le
  refine ⟨?_, hsecond⟩
  have hlog_nonneg : 0 ≤ Real.log (p.k1 * p.km / (p.epsSSl * p.k2)) := by
    have hge1 : 1 ≤ p.k1 * p.km / (p.epsSSl * p.k2) := by
      rw [one_le_div (mul_pos p.epsSSl_pos p.hk2), p.k1_mul_km]
      have h1 : p.epsSSl * p.k2 ≤ 1 * p.k2 := mul_le_mul_of_nonneg_right heps p.hk2.le
      linarith [p.hkm1]
    exact Real.log_nonneg hge1
  let alpha : ℝ := (p.epsSSl * p.km / (p.km + p.s0)) * (1 - p.epsSSl) *
    Real.log (p.k1 * p.km / (p.epsSSl * p.k2))
  have halpha_nonneg : 0 ≤ alpha := by
    dsimp only [alpha]
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg p.epsSSl_pos.le p.km_pos.le)
      (add_pos p.km_pos p.hs0).le) (sub_nonneg.mpr heps)) hlog_nonneg
  have halpha_le1 : alpha ≤ 1 := by
    have hfac1 : p.km / (p.km + p.s0) ≤ 1 :=
      (div_le_one (add_pos p.km_pos p.hs0)).mpr (le_add_of_nonneg_right p.hs0.le)
    have hfac2 : 1 - p.epsSSl ≤ 1 := by linarith [p.epsSSl_pos]
    have hprod_le : (p.epsSSl * p.km / (p.km + p.s0)) * (1 - p.epsSSl) ≤ p.epsSSl := by
      have h1 : p.epsSSl * (p.km / (p.km + p.s0)) ≤ p.epsSSl := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hfac1 p.epsSSl_pos.le
      have h2 : p.epsSSl * (p.km / (p.km + p.s0)) * (1 - p.epsSSl) ≤ p.epsSSl * 1 :=
        mul_le_mul h1 hfac2 (sub_nonneg.mpr heps) p.epsSSl_pos.le
      rw [mul_div_assoc]
      linarith
    have hmul : alpha ≤ p.epsSSl * Real.log (p.k1 * p.km / (p.epsSSl * p.k2)) :=
      mul_le_mul_of_nonneg_right hprod_le hlog_nonneg
    have hcomm : p.epsSSl * p.k2 = p.k2 * p.epsSSl := mul_comm p.epsSSl p.k2
    rw [hcomm] at hmul
    linarith
  have hexp_le : Real.exp (-alpha) ≤ 1 - alpha / 2 := by
    have hquad := exp_neg_le_one_sub_add_half_sq halpha_nonneg
    have hsq_le : alpha ^ 2 ≤ alpha := by nlinarith
    linarith
  have hst := h.s_tEllDagger_le heps
  have h1s : 1 - (p.km1 / (p.km1 + p.k2) + (p.k2 / (p.km1 + p.k2)) * Real.exp (-alpha)) ≤
      (p.s0 - s p.tEllDagger) / p.s0 := by
    have heq : (p.s0 - s p.tEllDagger) / p.s0 = 1 - s p.tEllDagger / p.s0 := by
      field_simp [p.hs0.ne']
    have halpha_arg : -(p.epsSSl * p.km / (p.km + p.s0)) * (1 - p.epsSSl) *
        Real.log (p.k1 * p.km / (p.epsSSl * p.k2)) = -alpha := by
      dsimp only [alpha]; ring
    rw [halpha_arg] at hst
    linarith
  have hk_coef : 0 < p.k2 / (p.km1 + p.k2) := div_pos p.hk2 (add_pos p.hkm1 p.hk2)
  have hstep : (p.k2 / (p.km1 + p.k2)) * (alpha / 2) ≤
      1 - (p.km1 / (p.km1 + p.k2) + (p.k2 / (p.km1 + p.k2)) * Real.exp (-alpha)) := by
    have hsum : p.km1 / (p.km1 + p.k2) + p.k2 / (p.km1 + p.k2) = 1 := by
      field_simp [(add_pos p.hkm1 p.hk2).ne']
    have hineq : (p.k2 / (p.km1 + p.k2)) * (1 - Real.exp (-alpha)) ≥
        (p.k2 / (p.km1 + p.k2)) * (alpha / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hk_coef.le
    linarith
  have hid : (p.k2 / (p.km1 + p.k2)) * (alpha / 2) =
      (p.k2 / (2 * p.k1 * (p.km + p.s0))) * p.epsSSl * (1 - p.epsSSl) *
        Real.log (p.k1 * p.km / (p.epsSSl * p.k2)) := by
    dsimp only [alpha]
    have hkm : p.k1 * p.km = p.km1 + p.k2 := p.k1_mul_km
    rw [← hkm]
    field_simp [p.hk1.ne', p.km_pos.ne', (add_pos p.km_pos p.hs0).ne']
  linarith

/-- Auxiliary upper crossing-time estimate `t_u(q)` for `q ∈ (0, 1)`. -/
def tU (p : Kinetics) (q : ℝ) : ℝ :=
  (p.k1 * (p.km + q * p.s0))⁻¹ * Real.log (1 + p.cRatio q / p.epsSSl)

theorem tU_def (p : Kinetics) (q : ℝ) :
    p.tU q = (p.k1 * (p.km + q * p.s0))⁻¹ * Real.log (1 + p.cRatio q / p.epsSSl) := rfl

/-- Simplified upper crossing-time estimate `t_u^\dagger(q)` for `q > 0`. -/
def tUDagger (p : Kinetics) (q : ℝ) : ℝ :=
  p.tSSl * (1 / q) * Real.log (1 + (1 / p.epsSSl) * (p.cStar / q))

theorem tUDagger_def (p : Kinetics) (q : ℝ) :
    p.tUDagger q = p.tSSl * (1 / q) * Real.log (1 + (1 / p.epsSSl) * (p.cStar / q)) := rfl

theorem tU_pos (p : Kinetics) {q : ℝ} (hq : 0 < q) : 0 < p.tU q := by
  rw [tU_def, p.cRatio_def]
  have h1 : 0 < (p.k1 * (p.km + q * p.s0))⁻¹ := by positivity [p.hk1, p.km_pos, hq, p.hs0]
  have h2 : 0 < Real.log (1 + (q⁻¹ * (p.km1 + p.k2 + q * p.k1 * p.s0) ^ 2 /
      (p.k2 * (p.km1 + p.k2))) / p.epsSSl) := by
    apply Real.log_pos
    have hpos : 0 < (q⁻¹ * (p.km1 + p.k2 + q * p.k1 * p.s0) ^ 2 /
        (p.k2 * (p.km1 + p.k2))) / p.epsSSl := by
      positivity [hq, p.hkm1, p.hk2, p.hk1, p.hs0, p.epsSSl_pos]
    linarith
  exact mul_pos h1 h2

theorem tUDagger_pos (p : Kinetics) {q : ℝ} (hq : 0 < q) : 0 < p.tUDagger q := by
  rw [tUDagger_def]
  have h1 : 0 < p.tSSl * (1 / q) := mul_pos p.tSSl_pos (one_div_pos.mpr hq)
  have h2 : 0 < Real.log (1 + (1 / p.epsSSl) * (p.cStar / q)) := by
    apply Real.log_pos
    have hpos : 0 < (1 / p.epsSSl) * (p.cStar / q) :=
      mul_pos (one_div_pos.mpr p.epsSSl_pos) (div_pos p.cStar_pos hq)
    linarith
  exact mul_pos h1 h2

theorem tU_le_tUDagger (p : Kinetics) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    p.tU q ≤ p.tUDagger q := by
  rw [tU_def, tUDagger_def, p.tSSl_def]
  have hC : p.cRatio q < p.cStar / q := (p.one_div_lt_cRatio hq0 hq1).2
  have hlog : Real.log (1 + p.cRatio q / p.epsSSl) ≤
      Real.log (1 + (1 / p.epsSSl) * (p.cStar / q)) := by
    apply Real.log_le_log
    · have hcpos : 0 < p.cRatio q :=
        (one_div_pos.mpr hq0).trans (p.one_div_lt_cRatio hq0 hq1).1
      have : 0 < p.cRatio q / p.epsSSl := div_pos hcpos p.epsSSl_pos
      linarith
    · rw [one_div_mul_eq_div]
      linarith [div_lt_div_of_pos_right hC p.epsSSl_pos]
  have hpre : (p.k1 * (p.km + q * p.s0))⁻¹ ≤ (p.k1 * (p.km + p.s0))⁻¹ * (1 / q) := by
    have hden1 : 0 < q * (p.k1 * (p.km / q + p.s0)) := by positivity [hq0, p.hk1, p.km_pos, p.hs0]
    have hden2 : 0 < q * (p.k1 * (p.km + p.s0)) := by positivity [hq0, p.hk1, p.km_pos, p.hs0]
    calc (p.k1 * (p.km + q * p.s0))⁻¹
        = (q * (p.k1 * (p.km / q + p.s0)))⁻¹ := by
            congr 1; field_simp [hq0.ne']
      _ ≤ (q * (p.k1 * (p.km + p.s0)))⁻¹ := by
            rw [inv_le_inv₀ hden1 hden2]
            have hkm_le : p.km ≤ p.km / q := (le_div_iff₀ hq0).mpr (by nlinarith [p.km_pos])
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add hkm_le le_rfl) p.hk1.le) hq0.le
      _ = (p.k1 * (p.km + p.s0))⁻¹ * (1 / q) := by
            rw [mul_inv, mul_comm, one_div]
  have hlog_nonneg : 0 ≤ Real.log (1 + p.cRatio q / p.epsSSl) := by
    apply Real.log_nonneg
    have hcpos : 0 < p.cRatio q := (one_div_pos.mpr hq0).trans (p.one_div_lt_cRatio hq0 hq1).1
    linarith [div_pos hcpos p.epsSSl_pos]
  exact mul_le_mul hpre hlog hlog_nonneg (mul_nonneg p.tSSl_pos.le (one_div_pos.mpr hq0).le)

/-- Upper crossing-time criterion: given `0 < q < 1`, if `s(t_u(q)) ≥ q s₀`, then
`t_cross ≤ t_u(q) ≤ t_u^\dagger(q)`. -/
theorem IsMMSolution.tCross_le_tU {p : Kinetics} {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hs : q * p.s0 ≤ s (p.tU q)) :
    h.tCross ≤ p.tU q ∧ p.tU q ≤ p.tUDagger q := by
  have hle_dag : p.tU q ≤ p.tUDagger q := p.tU_le_tUDagger hq0 hq1
  refine ⟨?_, hle_dag⟩
  by_contra hlt
  push Not at hlt
  let A_low : ℝ := p.k1 * (q * p.s0 + p.km)
  let B_low : ℝ := p.k2 * (q * p.e0 * p.s0 / (p.km + q * p.s0)) *
    (p.e0 * p.km / (p.km + p.s0) ^ 2)
  have hA_pos : 0 < A_low := mul_pos p.hk1 (by positivity [hq0, p.hs0, p.km_pos])
  have hB_div_A : B_low / A_low = p.s0 * p.epsSSl ^ 2 / p.cRatio q := by
    dsimp only [B_low, A_low]
    rw [p.cRatio_def, p.epsSSl_def]
    have hkm : p.k1 * p.km = p.km1 + p.k2 := p.k1_mul_km
    have hden1 : p.km + q * p.s0 ≠ 0 := by positivity [p.km_pos, hq0, p.hs0]
    have hden2 : p.km + p.s0 ≠ 0 := (add_pos p.km_pos p.hs0).ne'
    have hden3 : q * p.s0 + p.km ≠ 0 := by positivity [hq0, p.hs0, p.km_pos]
    have hden4 : p.k2 * (p.km1 + p.k2) ≠ 0 := by positivity [p.hk2, p.hkm1]
    have hq_ne : q ≠ 0 := hq0.ne'
    rw [← hkm]
    have hid1 : p.k1 * p.km + q * p.k1 * p.s0 = p.k1 * (p.km + q * p.s0) := by ring
    rw [hid1]
    field_simp [hden1, hden2, hden3, hden4, hq_ne, p.hk1.ne']
    ring
  let L_low : ℝ → ℝ := fun t ↦ -(B_low / A_low + p.qssManifold p.s0) * Real.exp (-A_low * t) +
    B_low / A_low
  have hL_low_0 : L_low 0 = -p.qssManifold p.s0 := by
    dsimp only [L_low]
    rw [mul_zero, Real.exp_zero, mul_one]
    ring
  have hL_low_tU : L_low (p.tU q) = 0 := by
    have harg_pos : 0 < 1 + p.cRatio q / p.epsSSl := by
      have hcpos : 0 < p.cRatio q := (one_div_pos.mpr hq0).trans (p.one_div_lt_cRatio hq0 hq1).1
      linarith [div_pos hcpos p.epsSSl_pos]
    have hexp : Real.exp (-A_low * p.tU q) = (1 + p.cRatio q / p.epsSSl)⁻¹ := by
      have hmul : -A_low * p.tU q = -Real.log (1 + p.cRatio q / p.epsSSl) := by
        dsimp only [A_low]
        rw [p.tU_def]
        have hne : p.k1 * (p.km + q * p.s0) ≠ 0 := by positivity [p.hk1, p.km_pos, hq0, p.hs0]
        calc -(p.k1 * (q * p.s0 + p.km)) *
              ((p.k1 * (p.km + q * p.s0))⁻¹ * Real.log (1 + p.cRatio q / p.epsSSl))
            = -((p.k1 * (p.km + q * p.s0)) * (p.k1 * (p.km + q * p.s0))⁻¹) *
                Real.log (1 + p.cRatio q / p.epsSSl) := by ring
          _ = -Real.log (1 + p.cRatio q / p.epsSSl) := by rw [mul_inv_cancel₀ hne]; ring
      rw [hmul, Real.exp_neg, Real.exp_log harg_pos]
    dsimp only [L_low]
    rw [hexp, hB_div_A, p.qssManifold_s0, p.cTilde_eq_epsSSl_mul]
    have hcpos : 0 < p.cRatio q := (one_div_pos.mpr hq0).trans (p.one_div_lt_cRatio hq0 hq1).1
    have hmul_inv : p.s0 * p.epsSSl ^ 2 / p.cRatio q + p.epsSSl * p.s0 =
        (p.s0 * p.epsSSl ^ 2 / p.cRatio q) * (1 + p.cRatio q / p.epsSSl) := by
      field_simp [hcpos.ne', p.epsSSl_pos.ne']
    rw [hmul_inv, neg_mul, mul_assoc, mul_inv_cancel₀ harg_pos.ne', mul_one, neg_add_cancel]
  have hL_low_deriv : ∀ r, HasDerivAt L_low (-A_low * L_low r + B_low) r := by
    intro r
    have hlin : HasDerivAt (fun v ↦ -A_low * v) (-A_low) r :=
      ((hasDerivAt_id' r).const_mul (-A_low)).congr_deriv (mul_one (-A_low))
    have hexp := hlin.exp.const_mul (-(B_low / A_low + p.qssManifold p.s0))
    refine (hexp.add_const (B_low / A_low)).congr_deriv ?_
    dsimp only [L_low]
    field_simp [hA_pos.ne']
    ring
  let L : ℝ → ℝ := fun r ↦ c r - p.qssManifold (s r)
  have hL_cont : ContinuousOn L (Icc 0 (p.tU q)) := fun r hr ↦
    (h.hasDerivWithinAt_qssDiff_exact hr.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hL_deriv : ∀ r ∈ Ioo 0 (p.tU q),
      HasDerivAt L (-p.qssLinearA (s r) * L r + p.qssLinearB (s r)) r := fun r hr ↦
    (h.hasDerivWithinAt_qssDiff_linear hr.1.le).hasDerivAt
      (Ici_mem_nhds hr.1)
  have hL_ge : ∀ r ∈ Ioo 0 (p.tU q),
      -A_low * L r + B_low ≤ -p.qssLinearA (s r) * L r + p.qssLinearB (s r) := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1.le
    have hrc : r ≤ h.tCross := hr.2.le.trans hlt.le
    have hs_ge : q * p.s0 ≤ s r :=
      hs.trans (h.strictAntiOn_s.antitoneOn (mem_Ici.mpr hr0)
        (mem_Ici.mpr (p.tU_pos hq0).le) hr.2.le)
    have hqs0_pos : 0 ≤ q * p.s0 := mul_nonneg hq0.le p.hs0.le
    have hLr_nonpos : L r ≤ 0 := sub_nonpos.mpr (h.c_le_qssManifold_of_le_tCross hr0 hrc)
    have hA_ge : A_low ≤ p.qssLinearA (s r) := by
      rw [p.qssLinearA_def]
      have h1 : p.km1 + p.k2 + p.k1 * s r = p.k1 * (p.km + s r) := by
        rw [mul_add, p.k1_mul_km]
      have h2 : A_low ≤ p.k1 * (p.km + s r) := by
        dsimp only [A_low]
        nlinarith [p.hk1]
      have hg'_nn : 0 ≤ (p.km * p.e0 / (p.km + s r) ^ 2) * (p.km1 + p.k1 * s r) := by
        positivity [p.km_pos, p.he0, p.hkm1, p.hk1, h.s_nonneg hr0]
      linarith
    have hB_ge : B_low ≤ p.qssLinearB (s r) := by
      rw [p.qssLinearB_def]
      have hg_ge : q * p.e0 * p.s0 / (p.km + q * p.s0) ≤ p.qssManifold (s r) := by
        rw [p.qssManifold_def]
        have hqeq : q * p.e0 * p.s0 / (p.km + q * p.s0) = p.qssManifold (q * p.s0) := by
          rw [p.qssManifold_def]; ring
        rw [hqeq]
        exact p.strictMonoOn_qssManifold.monotoneOn hqs0_pos (h.s_nonneg hr0) hs_ge
      have hg'_ge : p.e0 * p.km / (p.km + p.s0) ^ 2 ≤ p.km * p.e0 / (p.km + s r) ^ 2 := by
        have hsq : (p.km + s r) ^ 2 ≤ (p.km + p.s0) ^ 2 := by
          have hs_le := h.s_le_s0 hr0
          nlinarith [p.km_pos, h.s_nonneg hr0]
        rw [show p.e0 * p.km = p.km * p.e0 by ring]
        exact div_le_div_of_nonneg_left (mul_nonneg p.km_pos.le p.he0.le)
          (sq_pos_of_pos (by linarith [p.km_pos, h.s_nonneg hr0])) hsq
      have hg_low_nn : 0 ≤ q * p.e0 * p.s0 / (p.km + q * p.s0) := by
        positivity [hq0, p.he0, p.hs0, p.km_pos]
      have hg'_low_nn : 0 ≤ p.km * p.e0 / (p.km + s r) ^ 2 := by
        positivity [p.he0, p.km_pos, h.s_nonneg hr0]
      have h1 : p.k2 * (p.e0 * p.km / (p.km + p.s0) ^ 2) ≤
          p.k2 * (p.km * p.e0 / (p.km + s r) ^ 2) :=
        mul_le_mul_of_nonneg_left hg'_ge p.hk2.le
      calc B_low
          = (p.k2 * (p.e0 * p.km / (p.km + p.s0) ^ 2)) *
              (q * p.e0 * p.s0 / (p.km + q * p.s0)) := by dsimp only [B_low]; ring
        _ ≤ (p.k2 * (p.km * p.e0 / (p.km + s r) ^ 2)) *
              (q * p.e0 * p.s0 / (p.km + q * p.s0)) :=
            mul_le_mul_of_nonneg_right h1 hg_low_nn
        _ ≤ (p.k2 * (p.km * p.e0 / (p.km + s r) ^ 2)) * p.qssManifold (s r) :=
            mul_le_mul_of_nonneg_left hg_ge (mul_nonneg p.hk2.le hg'_low_nn)
    nlinarith
  have hcomp := ODE.ode_comparison_le_of_le (a := 0) (b := p.tU q) (K := 0)
    (F := fun _ y ↦ -A_low * y + B_low) le_rfl
    (fun r _ ↦ (hL_low_deriv r).continuousAt.continuousWithinAt) hL_cont
    (fun r _ ↦ hL_low_deriv r) hL_deriv
    (fun _ _ y1 y2 hy ↦ by nlinarith [hA_pos]) (fun _ _ ↦ le_rfl) hL_ge
    (by dsimp only [L]; rw [h.c_zero, h.s_zero, zero_sub, hL_low_0]) (p.tU q)
    ⟨(p.tU_pos hq0).le, le_rfl⟩
  rw [hL_low_tU] at hcomp
  have hneg : L (p.tU q) < 0 := sub_lt_zero.mpr
    (h.c_lt_qssManifold_of_lt_tCross (p.tU_pos hq0).le hlt)
  linarith

/-- Exponential lower bound on `s(t_u^\dagger(q)) / s₀`: for any `q > 0`,
`s(t_u^\dagger(q)) / s₀ ≥ exp(-(1 / q) ε_{SSl} log(1 + C* / (q ε_{SSl})))`. -/
theorem IsMMSolution.s_tUDagger_ge_exp {p : Kinetics} {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    {q : ℝ} (hq : 0 < q) :
    Real.exp (-(1 / q) * p.epsSSl * Real.log (1 + (1 / p.epsSSl) * (p.cStar / q))) ≤
      s (p.tUDagger q) / p.s0 := by
  have hlow := h.s_ge_s0_exp (p.tUDagger_pos hq).le
  have harg : -p.k1 * p.e0 * p.tUDagger q =
      -(1 / q) * p.epsSSl * Real.log (1 + (1 / p.epsSSl) * (p.cStar / q)) := by
    rw [p.tUDagger_def, p.tSSl_def, p.epsSSl_def]
    field_simp [p.hk1.ne', (add_pos p.km_pos p.hs0).ne', hq.ne']
  rw [harg] at hlow
  exact (le_div_iff₀ p.hs0).mpr (by linarith)

/-- Upper bound on transient relative substrate depletion whenever `q > 0` and
`t_cross ≤ t_u^\dagger(q)` (generalizing the source statement by dropping the redundant
`γ < 1` hypothesis): `(s₀ - s_cross) / s₀ ≤ (s₀ - s(t_u^\dagger(q))) / s₀ ≤
(1 / q) ε_{SSl} log(1 + C* / (q ε_{SSl}))`. -/
theorem IsMMSolution.initLoss_upper_bound {p : Kinetics} {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    {q : ℝ} (hq : 0 < q) (htc : h.tCross ≤ p.tUDagger q) :
    (p.s0 - h.sCross) / p.s0 ≤ (p.s0 - s (p.tUDagger q)) / p.s0 ∧
    (p.s0 - s (p.tUDagger q)) / p.s0 ≤
      (1 / q) * p.epsSSl * Real.log (1 + (p.cStar / q) * (1 / p.epsSSl)) := by
  have hs_le : s (p.tUDagger q) ≤ h.sCross :=
    h.strictAntiOn_s.antitoneOn (mem_Ici.mpr h.tCross_pos.le)
      (mem_Ici.mpr (p.tUDagger_pos hq).le) htc
  have hfirst : (p.s0 - h.sCross) / p.s0 ≤ (p.s0 - s (p.tUDagger q)) / p.s0 :=
    div_le_div_of_nonneg_right (sub_le_sub_left hs_le p.s0) p.hs0.le
  refine ⟨hfirst, ?_⟩
  have hge := h.s_tUDagger_ge_exp hq
  let gamma : ℝ := (1 / q) * p.epsSSl * Real.log (1 + (p.cStar / q) * (1 / p.epsSSl))
  have hexp_ge : 1 - gamma ≤ Real.exp (-gamma) := by
    have := Real.add_one_le_exp (-gamma)
    linarith
  have heq_log : -(1 / q) * p.epsSSl * Real.log (1 + (1 / p.epsSSl) * (p.cStar / q)) = -gamma := by
    dsimp only [gamma]
    ring_nf
  rw [heq_log] at hge
  have hfrac : (p.s0 - s (p.tUDagger q)) / p.s0 = 1 - s (p.tUDagger q) / p.s0 := by
    field_simp [p.hs0.ne']
  rw [hfrac]
  dsimp only [gamma] at hexp_ge
  linarith

private lemma mul_log_one_div_le_sqrt {x : ℝ} (hx : 0 < x) :
    x * Real.log (1 / x) ≤ Real.sqrt x := by
  let u : ℝ := 1 / Real.sqrt (Real.sqrt x)
  have hu_pos : 0 < u := one_div_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx))
  have hu4 : u ^ 4 = 1 / x := by
    dsimp only [u]
    rw [div_pow, one_pow, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt hx.le]
  have hlog_eq : Real.log (1 / x) = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]
    norm_num
  have h4log_le : 4 * Real.log u ≤ u ^ 2 := by
    have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    have h2 : 4 * (u - 1) ≤ u ^ 2 := by nlinarith [sq_nonneg (u - 2)]
    linarith
  have hu2 : u ^ 2 = 1 / Real.sqrt x := by
    dsimp only [u]
    rw [div_pow, one_pow, Real.sq_sqrt (Real.sqrt_nonneg x)]
  calc x * Real.log (1 / x)
      ≤ x * u ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hx.le
    _ = x / Real.sqrt x := by rw [hu2, mul_one_div]
    _ = Real.sqrt x := by
        rw [div_eq_iff (Real.sqrt_ne_zero'.mpr hx), Real.mul_self_sqrt hx.le]

/-- Explicit parameter criteria ensuring `s(t_u^\dagger(q)) ≥ q s₀` and
`t_cross ≤ t_u(q) ≤ t_u^\dagger(q)`: if `1/2 ≤ q < 1`, `4 q log(1/q) log(4 C*) < 1`,
`ε_{SSl} < exp(-1)`, and `ε_{SSl} ≤ (9/16) (q log(1/q))²`, then
`s(t_u^\dagger(q)) ≥ q s₀` and consequently `t_cross ≤ t_u(q) ≤ t_u^\dagger(q)`. -/
theorem IsMMSolution.uppertime_criteria {p : Kinetics} {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq1 : q < 1)
    (hq_cond : 4 * q * Real.log (1 / q) * Real.log (4 * p.cStar) < 1)
    (heps1 : p.epsSSl < Real.exp (-1))
    (heps2 : p.epsSSl ≤ (9 / 16 : ℝ) * (q * Real.log (1 / q)) ^ 2) :
    q * p.s0 ≤ s (p.tUDagger q) ∧ h.tCross ≤ p.tU q ∧ p.tU q ≤ p.tUDagger q := by
  have hq0 : 0 < q := by linarith
  have hlog_q_pos : 0 < Real.log (1 / q) := Real.log_pos ((one_lt_div hq0).mpr hq1)
  let A : ℝ := Real.log (4 * p.cStar)
  let B : ℝ := q * Real.log (1 / q)
  have hB_pos : 0 < B := mul_pos hq0 hlog_q_pos
  have hcstar_ge1 : 1 ≤ p.cStar := p.one_lt_cStar.le
  have hA_pos : 0 < A := Real.log_pos (by linarith)
  have h4AB_lt : 4 * A * B < 1 := by dsimp only [A, B]; linarith
  have heps_lt_1 : p.epsSSl < 1 := heps1.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  have hr_pos : 0 < Real.sqrt p.epsSSl := Real.sqrt_pos.mpr p.epsSSl_pos
  have hr_le : Real.sqrt p.epsSSl ≤ (3 / 4 : ℝ) * B := by
    have hsq : Real.sqrt p.epsSSl ≤ Real.sqrt (((3 / 4 : ℝ) * B) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_sq (by linarith)] at hsq
  let theta : ℝ := (-1 + Real.sqrt (1 + 4 * A * B)) / (2 * A)
  have htheta_ge : (3 / 4 : ℝ) * B ≤ theta := by
    have h14_pos : 0 < 1 + 4 * A * B := by positivity [hA_pos, hB_pos]
    have hsqrt_ge : 1 + 2 * A * B - 2 * A ^ 2 * B ^ 2 ≤ Real.sqrt (1 + 4 * A * B) := by
      have hlin_nn : 0 ≤ 1 + 2 * A * B - 2 * A ^ 2 * B ^ 2 := by nlinarith [hA_pos, hB_pos, h4AB_lt]
      have hsq_le : (1 + 2 * A * B - 2 * A ^ 2 * B ^ 2) ^ 2 ≤ 1 + 4 * A * B := by
        have hid : (1 + 4 * A * B) - (1 + 2 * A * B - 2 * A ^ 2 * B ^ 2) ^ 2 =
            4 * A ^ 3 * B ^ 3 * (2 - A * B) := by ring
        have h2AB : 0 ≤ 2 - A * B := by nlinarith [h4AB_lt]
        have hdiff_nn : 0 ≤ 4 * A ^ 3 * B ^ 3 * (2 - A * B) := by positivity [hA_pos, hB_pos]
        linarith
      have hs := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq hlin_nn] at hs
    have hnum : B * (1 - A * B) ≤ (-1 + Real.sqrt (1 + 4 * A * B)) / (2 * A) := by
      rw [le_div_iff₀ (by positivity [hA_pos])]
      nlinarith [hA_pos, hB_pos]
    have h34 : (3 / 4 : ℝ) * B ≤ B * (1 - A * B) := by nlinarith [hB_pos, h4AB_lt]
    exact h34.trans hnum
  have hr_le_theta : Real.sqrt p.epsSSl ≤ theta := hr_le.trans htheta_ge
  have hquad_theta : A * theta ^ 2 + theta = B := by
    have h14_nn : 0 ≤ 1 + 4 * A * B := by positivity [hA_pos, hB_pos]
    set S : ℝ := Real.sqrt (1 + 4 * A * B)
    have hsq : S ^ 2 = 1 + 4 * A * B := Real.sq_sqrt h14_nn
    dsimp only [theta]
    change A * ((-1 + S) / (2 * A)) ^ 2 + (-1 + S) / (2 * A) = B
    field_simp [hA_pos.ne']
    nlinarith [hsq]
  have hstep3 : Real.sqrt p.epsSSl + p.epsSSl * A ≤ B := by
    have hsq_eps : Real.sqrt p.epsSSl ^ 2 = p.epsSSl := Real.sq_sqrt p.epsSSl_pos.le
    calc Real.sqrt p.epsSSl + p.epsSSl * A
        = A * (Real.sqrt p.epsSSl) ^ 2 + Real.sqrt p.epsSSl := by rw [hsq_eps]; ring
      _ ≤ A * theta ^ 2 + theta := by gcongr
      _ = B := hquad_theta
  have hstep25 : p.epsSSl * Real.log (1 + (p.cStar / q) * (1 / p.epsSSl)) ≤ B := by
    have hsplit : 1 + (p.cStar / q) * (1 / p.epsSSl) =
        (1 / p.epsSSl) * (p.epsSSl + p.cStar / q) := by
      field_simp [p.epsSSl_pos.ne', hq0.ne']
    have hle_sum : p.epsSSl + p.cStar / q ≤ 4 * p.cStar := by
      have hc1 : 1 ≤ p.cStar / q := (one_le_div hq0).mpr (by linarith)
      have hc2 : p.cStar / q ≤ 2 * p.cStar := by
        rw [div_le_iff₀ hq0]
        nlinarith [p.cStar_pos, hq_half]
      linarith
    have hlog_sum : Real.log (p.epsSSl + p.cStar / q) ≤ A :=
      Real.log_le_log (by positivity [p.epsSSl_pos, p.cStar_pos, hq0]) hle_sum
    have hlog_eq : Real.log (1 + (p.cStar / q) * (1 / p.epsSSl)) =
        Real.log (1 / p.epsSSl) + Real.log (p.epsSSl + p.cStar / q) := by
      rw [hsplit]
      exact Real.log_mul (one_div_ne_zero p.epsSSl_pos.ne')
        (by positivity [p.epsSSl_pos, p.cStar_pos, hq0])
    calc p.epsSSl * Real.log (1 + (p.cStar / q) * (1 / p.epsSSl))
        = p.epsSSl * Real.log (1 / p.epsSSl) +
            p.epsSSl * Real.log (p.epsSSl + p.cStar / q) := by rw [hlog_eq]; ring
      _ ≤ Real.sqrt p.epsSSl + p.epsSSl * A := by
            gcongr
            · exact mul_log_one_div_le_sqrt p.epsSSl_pos
            · exact p.epsSSl_pos.le
      _ ≤ B := hstep3
  have hexp_ge_q : q ≤
      Real.exp (-(1 / q) * p.epsSSl * Real.log (1 + (1 / p.epsSSl) * (p.cStar / q))) := by
    have hineq : -Real.log (1 / q) ≤
        -(1 / q) * p.epsSSl * Real.log (1 + (1 / p.epsSSl) * (p.cStar / q)) := by
      have hdiv : (1 / q) * (p.epsSSl * Real.log (1 + (p.cStar / q) * (1 / p.epsSSl))) ≤
          (1 / q) * B := mul_le_mul_of_nonneg_left hstep25 (one_div_pos.mpr hq0).le
      have hqB : (1 / q) * B = Real.log (1 / q) := by
        dsimp only [B]; field_simp [hq0.ne']
      have hcomm : (1 / q) * p.epsSSl * Real.log (1 + (1 / p.epsSSl) * (p.cStar / q)) =
          (1 / q) * (p.epsSSl * Real.log (1 + (p.cStar / q) * (1 / p.epsSSl))) := by ring_nf
      linarith
    calc q = Real.exp (-Real.log (1 / q)) := by
            rw [one_div, Real.log_inv, neg_neg, Real.exp_log hq0]
      _ ≤ Real.exp (-(1 / q) * p.epsSSl * Real.log (1 + (1 / p.epsSSl) * (p.cStar / q))) :=
            Real.exp_le_exp.mpr hineq
  have hs_tUD : q * p.s0 ≤ s (p.tUDagger q) := by
    have hge := hexp_ge_q.trans (h.s_tUDagger_ge_exp hq0)
    exact (le_div_iff₀ p.hs0).mp hge
  have hs_tU : q * p.s0 ≤ s (p.tU q) :=
    hs_tUD.trans (h.strictAntiOn_s.antitoneOn (mem_Ici.mpr (p.tU_pos hq0).le)
      (mem_Ici.mpr (p.tUDagger_pos hq0).le) (p.tU_le_tUDagger hq0 hq1))
  exact ⟨hs_tUD, h.tCross_le_tU hq0 hq1 hs_tU⟩

/-- Relative error between `t_u^\dagger(q)` and `t_u^\dagger(1)`: for any `0 < q < 1`,
`0 ≤ (t_u^\dagger(q) - t_u^\dagger(1)) / t_u^\dagger(q)` and
`(t_u^\dagger(q) - t_u^\dagger(1)) / t_u^\dagger(q) ≤`
`((1 - q) / q) * (1 + log(1 + C* / (q ε_{SSl}))) / log(1 + C* / (q ε_{SSl}))`. -/
theorem tUDagger_relErr_le (p : Kinetics) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ (p.tUDagger q - p.tUDagger 1) / p.tUDagger q ∧
    (p.tUDagger q - p.tUDagger 1) / p.tUDagger q ≤
      ((1 - q) / q) *
        ((1 + Real.log (1 + p.cStar / (q * p.epsSSl))) /
          Real.log (1 + p.cStar / (q * p.epsSSl))) := by
  let A : ℝ := p.cStar / p.epsSSl
  have hA_pos : 0 < A := div_pos p.cStar_pos p.epsSSl_pos
  let f : ℝ → ℝ := fun x ↦ (1 / x) * Real.log (1 + A / x)
  let f' : ℝ → ℝ := fun x ↦ -(1 / x ^ 2) * (Real.log (1 + A / x) + A / (A + x))
  have hf_eq : ∀ x, 0 < x → p.tUDagger x = p.tSSl * f x := by
    intro x hx
    rw [p.tUDagger_def]
    dsimp only [f, A]
    have hmul : 1 / p.epsSSl * (p.cStar / x) = p.cStar / p.epsSSl / x := by ring
    rw [hmul]
    ring
  have hf_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x := by
    intro x hx
    have hx_pos : 0 < x := hx
    have harg_pos : 0 < 1 + A / x := by positivity [hA_pos, hx_pos]
    have hinv : HasDerivAt (fun u : ℝ ↦ 1 / u) (-(1 / x ^ 2)) x := by
      simpa only [one_div, neg_div] using (hasDerivAt_inv hx_pos.ne')
    have hdiv : HasDerivAt (fun u : ℝ ↦ 1 + A / u) (-A / x ^ 2) x := by
      have hd := ((hasDerivAt_inv hx_pos.ne').const_mul A).const_add 1
      refine hd.congr_deriv ?_
      ring
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + A / u)) ((-A / x ^ 2) / (1 + A / x)) x :=
      hdiv.log harg_pos.ne'
    have hprod := hinv.mul hlog
    refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ rfl)).congr_deriv ?_
    dsimp only [f']
    have hAx : A + x ≠ 0 := by positivity [hA_pos, hx_pos]
    field_simp [hx_pos.ne', harg_pos.ne', hAx]
    ring
  have hf_anti : AntitoneOn f (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (f' := f') ?_ ?_ ?_
    · intro x hx
      exact (hf_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact (hf_deriv x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have hx_pos : 0 < x := hx
      dsimp only [f']
      have hlog_nn : 0 ≤ Real.log (1 + A / x) :=
        Real.log_nonneg (by linarith [div_pos hA_pos hx_pos])
      have hterm_nn : 0 ≤ A / (A + x) := by positivity [hA_pos, hx_pos]
      nlinarith [div_nonneg one_pos.le (sq_pos_of_pos hx_pos).le]
  have hf_mono_diff : f 1 ≤ f q := hf_anti (mem_Ioi.mpr hq0) (mem_Ioi.mpr zero_lt_one) hq1.le
  have htd_q_pos : 0 < p.tUDagger q := p.tUDagger_pos hq0
  have hfirst : 0 ≤ (p.tUDagger q - p.tUDagger 1) / p.tUDagger q := by
    rw [hf_eq q hq0, hf_eq 1 zero_lt_one, ← mul_sub]
    exact div_nonneg (mul_nonneg p.tSSl_pos.le (sub_nonneg.mpr hf_mono_diff))
      (by rw [← hf_eq q hq0]; exact htd_q_pos.le)
  refine ⟨hfirst, ?_⟩
  have hf'_mono : MonotoneOn f' (Ioi 0) := by
    intro x hx y hy hxy
    have hx_pos : 0 < x := hx
    have hy_pos : 0 < y := hy
    have h1 : 1 / y ^ 2 ≤ 1 / x ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hx_pos) (by nlinarith)
    have h2 : Real.log (1 + A / y) ≤ Real.log (1 + A / x) := by
      apply Real.log_le_log (by positivity [hA_pos, hy_pos])
      gcongr
    have h3 : A / (A + y) ≤ A / (A + x) :=
      div_le_div_of_nonneg_left hA_pos.le (by linarith [hA_pos, hx_pos]) (by linarith)
    have hsum_nn : 0 ≤ Real.log (1 + A / y) + A / (A + y) :=
      add_nonneg (Real.log_nonneg (by linarith [div_pos hA_pos hy_pos]))
        (by positivity [hA_pos, hy_pos])
    have hprod_le : (1 / y ^ 2) * (Real.log (1 + A / y) + A / (A + y)) ≤
        (1 / x ^ 2) * (Real.log (1 + A / x) + A / (A + x)) :=
      mul_le_mul h1 (add_le_add h2 h3) hsum_nn (by positivity [hx_pos])
    dsimp only [f']
    linarith
  have hmvt : ∃ xi ∈ Ioo q 1, f' xi * (1 - q) = f 1 - f q := by
    have hcont : ContinuousOn f (Icc q 1) := fun x hx ↦
      (hf_deriv x (hq0.trans_le hx.1)).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ Ioo q 1, HasDerivAt f (f' x) x := fun x hx ↦ hf_deriv x (hq0.trans hx.1)
    obtain ⟨xi, hxi, hslope⟩ := exists_hasDerivAt_eq_slope f f' hq1 hcont hd
    exact ⟨xi, hxi, by
      rw [eq_div_iff (sub_pos.mpr hq1).ne'] at hslope
      exact hslope⟩
  obtain ⟨xi, hxi, hxi_eq⟩ := hmvt
  have hle_neg_fq' : f q - f 1 ≤ (1 - q) * (-f' q) := by
    have h1 : f' q ≤ f' xi := hf'_mono (mem_Ioi.mpr hq0) (mem_Ioi.mpr (hq0.trans hxi.1)) hxi.1.le
    have h2 : f' q * (1 - q) ≤ f' xi * (1 - q) :=
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hq1.le)
    linarith
  have hneg_fq' : -f' q ≤ (1 / q ^ 2) * (Real.log (1 + A / q) + 1) := by
    have hA_lt : A / (A + q) ≤ 1 := (div_le_one (by linarith [hA_pos, hq0])).mpr (by linarith)
    have hqsq : 0 ≤ 1 / q ^ 2 := by positivity [hq0]
    dsimp only [f']
    nlinarith
  have hdiff_le : f q - f 1 ≤ ((1 - q) / q ^ 2) * (Real.log (1 + A / q) + 1) := by
    calc f q - f 1 ≤ (1 - q) * (-f' q) := hle_neg_fq'
      _ ≤ (1 - q) * ((1 / q ^ 2) * (Real.log (1 + A / q) + 1)) :=
          mul_le_mul_of_nonneg_left hneg_fq' (sub_nonneg.mpr hq1.le)
      _ = ((1 - q) / q ^ 2) * (Real.log (1 + A / q) + 1) := by ring
  have hfq_pos : 0 < f q := by
    have htss : 0 < p.tSSl := p.tSSl_pos
    have hmul : 0 < p.tSSl * f q := by rw [← hf_eq q hq0]; exact htd_q_pos
    exact pos_of_mul_pos_right hmul htss.le
  have hdiv_eq : (p.tUDagger q - p.tUDagger 1) / p.tUDagger q = (f q - f 1) / f q := by
    rw [hf_eq q hq0, hf_eq 1 zero_lt_one]
    field_simp [p.tSSl_pos.ne']
  have hAq_eq : A / q = p.cStar / (q * p.epsSSl) := by
    dsimp only [A]; ring
  rw [hdiv_eq]
  calc (f q - f 1) / f q
      ≤ (((1 - q) / q ^ 2) * (Real.log (1 + A / q) + 1)) / f q :=
        div_le_div_of_nonneg_right hdiff_le hfq_pos.le
    _ = ((1 - q) / q) * ((1 + Real.log (1 + p.cStar / (q * p.epsSSl))) /
          Real.log (1 + p.cStar / (q * p.epsSSl))) := by
        dsimp only [f]
        rw [hAq_eq]
        set L := Real.log (1 + p.cStar / (q * p.epsSSl))
        have hL_pos : 0 < L :=
          Real.log_pos (by linarith [div_pos p.cStar_pos (mul_pos hq0 p.epsSSl_pos)])
        field_simp [hq0.ne', hL_pos.ne']
        ring

end CrossingTimeBounds


end Kinetics

end Papers.arxiv_2305_12602
