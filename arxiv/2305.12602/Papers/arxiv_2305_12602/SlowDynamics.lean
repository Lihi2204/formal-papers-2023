module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Justin Eilertsen, Santiago Schnell, and Sebastian Walcher, "Rigorous estimates for the quasi-steady
state approximation of the Michaelis--Menten reaction mechanism at low enzyme concentrations",
arXiv:2305.12602 (staged 2023-05-21), https://arxiv.org/abs/2305.12602. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_12602.CrossingTime

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Slow-Phase Error Bounds and Lambert $W$ Comparison Estimates

Formalization of Section 3.3 of Eilertsen, Schnell, and Walcher (2023) up to
`Proposition~\ref{penultimateproptwelve}`:
1. Post-crossing substrate drift enclosure (`Lemma~\ref{enclose}`, repaired `\eqref{mmbothest}`)
   and product-formation rate estimate (`Remark~\ref{mmlowredest2}`, repaired).
2. Comparison ODE estimates for the perturbed Michaelis--Menten slow equation
   (`Lemma~\ref{slowestlem}`).
3. Linear-inequality slow-phase sandwich and error bound (`Proposition~\ref{penultimatepropone}`,
   repaired `\eqref{mmbothestapp}`, `\eqref{sandwich}`, `\eqref{lockup}`).
4. Isocline-trapping slow-phase sandwich via Lambert $W$
   (`Proposition~\ref{penultimatepropeleven}`), explicit Lambert $W$ difference bounds
   (`Lemma~\ref{slowlamestlem}`), global slow-phase error bound `ε_W`
   (`Proposition~\ref{penultimateproptwelve}`), and the Reich--Selkov bound on `ε_W`
   (`Remark` following `Proposition~\ref{penultimateproptwelve}`).

## Main declarations

- Post-crossing drift enclosure and product-formation bounds (`Lemma~\ref{enclose}`,
  `Remark~\ref{mmlowredest2}`): `Papers.arxiv_2305_12602.Kinetics.mmUpperDrift`,
  `Kinetics.IsMMSolution.mmDriftS_ge_reducedDrift`,
  `Kinetics.IsMMSolution.mmDriftS_le_mmUpperDrift`, `Kinetics.IsMMSolution.k2_mul_c_le_epsMM`,
  `Kinetics.IsMMSolution.k2_mul_c_le`, `Kinetics.IsMMSolution.k2_mul_c_le_of_k2_le`.
- Perturbed slow-equation comparison (`Lemma~\ref{slowestlem}`):
  `Kinetics.IsShiftedUpperSlowSol`, `Kinetics.IsShiftedReducedSol`,
  `Kinetics.existsUnique_shiftedUpperSlowSol`, `Kinetics.slowestlem_a`, `Kinetics.slowestlem_b`,
  `Kinetics.slowestlem_c`.
- Linear slow-phase sandwich (`Proposition~\ref{penultimatepropone}`):
  `Kinetics.IsUpperLinearSlowSol`, `Kinetics.existsUnique_upperLinearSlowSol`,
  `Kinetics.IsMMSolution.lambertReducedSol_le_s`, `Kinetics.IsMMSolution.slow_linear_sandwich`,
  `Kinetics.IsMMSolution.s_sub_lambertReducedSol_le_s0_epsL`,
  `Kinetics.IsMMSolution.sBar_sub_s_le_s0_epsL`.
- Isocline Lambert $W$ sandwich and global error bounds (`Proposition~\ref{penultimatepropeleven}`,
  `Lemma~\ref{slowlamestlem}`, `Proposition~\ref{penultimateproptwelve}`, and `Remark`):
  `Kinetics.IsUpperIsoclineSlowSol`, `Kinetics.isUpperIsoclineSlowSol_lambertReducedSol`,
  `Kinetics.IsMMSolution.slow_isocline_sandwich`, `Kinetics.slowlamestlem`,
  `Kinetics.IsMMSolution.slow_lambert_error_of_delta`,
  `Kinetics.IsMMSolution.s_sub_lambertReducedSol_le_s0_epsW`, `Kinetics.epsW_le_five_fourths_epsRS`.

## Source correspondence

- `sm_6_-_preprint.tex` (staged `2023-05-21`):
  - §3.3: `Lemma~\ref{enclose}` (`mmUpperDrift`, `mmDriftS_ge_reducedDrift`,
    `mmDriftS_le_mmUpperDrift`), `Remark~\ref{mmlowredest2}` (`k2_mul_c_le_epsMM`,
    `k2_mul_c_le`, `k2_mul_c_le_of_k2_le`), `Lemma~\ref{slowestlem}` (`slowestlem_a`,
    `slowestlem_b`, `slowestlem_c`), `Proposition~\ref{penultimatepropone}`
    (`IsUpperLinearSlowSol`, `slow_linear_sandwich`, `s_sub_lambertReducedSol_le_s0_epsL`,
    `sBar_sub_s_le_s0_epsL`), `Proposition~\ref{penultimatepropeleven}` (`IsUpperIsoclineSlowSol`,
    `isUpperIsoclineSlowSol_lambertReducedSol`, `slow_isocline_sandwich`),
    `Lemma~\ref{slowlamestlem}` (`slowlamestlem`), `Proposition~\ref{penultimateproptwelve}`
    (`slow_lambert_error_of_delta`, `s_sub_lambertReducedSol_le_s0_epsW`), and the subsequent
    `Remark` (`epsW_le_five_fourths_epsRS`).

## Formalization Notes

- `\eqref{mmbothest}` and `\eqref{mmlowredest2}` inherit factor `1/√2` from
  `Lemma~\ref{approachlem}`, and `\eqref{mmlowredest2}` silently assumes `k₂ ≤ k_{-1} + k₁ s₀`;
  `\eqref{mmbothestapp}` and `\eqref{mmnwest}` have an erroneous extra `k₁` in the numerator
  (and `\eqref{mmbothestapp}` has factor `√2`), while `\eqref{lockup}`'s upper bound
  `\overline{s} - s ≤ s₀ ε_L` requires `ε_L ≤ 1` (for `s - \underline{s} ≤ s₀ ε_L` it holds
  unconditionally); in `\eqref{epslwdef}`, `δ/(1 - δ) ≤ δ^*/(1 - δ^*)` holds only at `δ = δ^*`
  (reversed for `δ > δ^*`), and the subsequent `Remark` writes `ε_{LW}` for `ε_W`. This module
  proves the sharp repaired bounds (counterexamples in `Errata.lean` and `ErrataSlow.lean`).
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2305_12602

namespace Kinetics

/-! ### 1. Post-Crossing Drift Enclosure (`Lemma~\ref{enclose}`, `Remark~\ref{mmlowredest2}`) -/

section DriftEnclosure

private lemma mmDriftS_eq_reducedDrift_add {p : Kinetics} {sv cv : ℝ} (hsv : -p.km < sv) :
    p.mmDriftS sv cv = p.reducedDrift sv + (p.km1 + p.k1 * sv) * (cv - p.qssManifold sv) := by
  have h1 : p.mmDriftS sv cv - p.mmDriftS sv (p.qssManifold sv) =
      (p.km1 + p.k1 * sv) * (cv - p.qssManifold sv) := by
    rw [p.mmDriftS_def, p.mmDriftS_def]
    ring
  rw [p.mmDriftS_qssManifold hsv] at h1
  linarith

/-- Lower differential inequality for `s(t)` on `[t_cross, ∞)` (`Lemma~\ref{enclose}`):
`\dot s(t) ≥ -v_∞ s(t) / (K_M + s(t))`. -/
theorem IsMMSolution.mmDriftS_ge_reducedDrift {p : Kinetics} {s c : ℝ → ℝ}
    (h : p.IsMMSolution s c) {t : ℝ} (ht : h.tCross ≤ t) :
    p.reducedDrift (s t) ≤ p.mmDriftS (s t) (c t) := by
  have hs0 : 0 ≤ s t := h.s_nonneg (h.tCross_pos.le.trans ht)
  rw [mmDriftS_eq_reducedDrift_add (by linarith [p.km_pos])]
  have hk_nn : 0 ≤ p.km1 + p.k1 * s t := by linarith [p.hkm1, mul_nonneg p.hk1.le hs0]
  have hdiff_nn : 0 ≤ c t - p.qssManifold (s t) :=
    sub_nonneg.mpr (h.qssManifold_le_c_of_tCross_le ht)
  linarith [mul_nonneg hk_nn hdiff_nn]

/-- Repaired upper comparison drift `U(s)` (`Lemma~\ref{enclose}`, `\eqref{mmbothest}` with sharp
factor `1` in place of `1/√2`):
`U(s) = -v_∞ s / (K_M + s) + k₁ e₀ s₀ ((k_{-1} + k₁ s₀) / (k_{-1} + k₂ + k₁ s₀)) ε_{MM}`. -/
def mmUpperDrift (p : Kinetics) (sv : ℝ) : ℝ :=
  p.reducedDrift sv +
    p.k1 * p.e0 * p.s0 * ((p.km1 + p.k1 * p.s0) / (p.km1 + p.k2 + p.k1 * p.s0)) * p.epsMM

theorem mmUpperDrift_def (p : Kinetics) (sv : ℝ) :
    p.mmUpperDrift sv =
      p.reducedDrift sv +
        p.k1 * p.e0 * p.s0 *
          ((p.km1 + p.k1 * p.s0) / (p.km1 + p.k2 + p.k1 * p.s0)) * p.epsMM := by
  rfl

theorem mmUpperDrift_eq (p : Kinetics) (sv : ℝ) :
    p.mmUpperDrift sv =
      -p.k2 * p.e0 * sv / (p.km + sv) +
        p.e0 * p.s0 * ((p.ks + p.s0) / (p.km + p.s0)) * (p.k2 * p.e0 / p.km ^ 2) := by
  rw [mmUpperDrift_def, p.reducedDrift_def, p.vInfty_def, p.epsMM_def, p.km_def, p.ks_def]
  have hk1 : p.k1 ≠ 0 := p.hk1.ne'
  have hkm2 : p.km1 + p.k2 ≠ 0 := (add_pos p.hkm1 p.hk2).ne'
  have hden : p.km1 + p.k2 + p.k1 * p.s0 ≠ 0 := by positivity [p.hkm1, p.hk2, p.hk1, p.hs0]
  field_simp [hk1, hkm2, hden]

/-- Repaired upper differential inequality for `s(t)` on `[t_cross, ∞)` (`Lemma~\ref{enclose}`):
`\dot s(t) ≤ U(s(t))`. -/
theorem IsMMSolution.mmDriftS_le_mmUpperDrift {p : Kinetics} {s c : ℝ → ℝ}
    (h : p.IsMMSolution s c) {t : ℝ} (ht : h.tCross ≤ t) :
    p.mmDriftS (s t) (c t) ≤ p.mmUpperDrift (s t) := by
  have ht0 : 0 ≤ t := h.tCross_pos.le.trans ht
  have hs0 : 0 ≤ s t := h.s_nonneg ht0
  have hs_le : s t ≤ p.s0 := h.s_le_s0 ht0
  rw [mmDriftS_eq_reducedDrift_add (by linarith [p.km_pos]), p.mmUpperDrift_def]
  have hk_le : p.km1 + p.k1 * s t ≤ p.km1 + p.k1 * p.s0 := by nlinarith [p.hk1]
  have hdiff := h.qssDiff_le_s0_epsSSl_epsMM ht
  have hmul : (p.km1 + p.k1 * s t) * (c t - p.qssManifold (s t)) ≤
      (p.km1 + p.k1 * p.s0) * (p.s0 * p.epsSSl * p.epsMM) :=
    mul_le_mul hk_le hdiff.2 hdiff.1 (by positivity [p.hkm1, p.hk1, p.hs0])
  have hid : (p.km1 + p.k1 * p.s0) * (p.s0 * p.epsSSl * p.epsMM) =
      p.k1 * p.e0 * p.s0 *
        ((p.km1 + p.k1 * p.s0) / (p.km1 + p.k2 + p.k1 * p.s0)) * p.epsMM := by
    rw [p.epsSSl_eq_rate]
    have hden : p.km1 + p.k2 + p.k1 * p.s0 ≠ 0 := by positivity [p.hkm1, p.hk2, p.hk1, p.hs0]
    field_simp [hden]
  linarith

/-- Unconditional repaired product-formation estimate on `[t_cross, ∞)`
(`Remark~\ref{mmlowredest2}`):
`k₂ c(t) ≤ k₁ k₂ e₀ s(t) / (k_{-1} + k₂ + k₁ s(t)) + k₂ s₀ ε_{SSl} ε_{MM}`. -/
theorem IsMMSolution.k2_mul_c_le_epsMM {p : Kinetics} {s c : ℝ → ℝ}
    (h : p.IsMMSolution s c) {t : ℝ} (ht : h.tCross ≤ t) :
    p.k2 * c t ≤
      p.k1 * p.k2 * p.e0 * s t / (p.km1 + p.k2 + p.k1 * s t) +
        p.k2 * p.s0 * p.epsSSl * p.epsMM := by
  have hmul := mul_le_mul_of_nonneg_left (h.qssDiff_le_s0_epsSSl_epsMM ht).2 p.hk2.le
  have hg : p.k2 * p.qssManifold (s t) =
      p.k1 * p.k2 * p.e0 * s t / (p.km1 + p.k2 + p.k1 * s t) := by
    rw [p.qssManifold_eq_rate]; ring
  linarith

/-- Unconditional repaired product-formation estimate on `[t_cross, ∞)` with explicit rate
coefficients (`Remark~\ref{mmlowredest2}` first inequality):
`k₂ c(t) ≤ k₁ k₂ e₀ s(t) / (k_{-1} + k₂ + k₁ s(t)) +`
`(k₁ k₂ e₀ s₀ / (k_{-1} + k₂ + k₁ s₀)) ε_{MM}`. -/
theorem IsMMSolution.k2_mul_c_le {p : Kinetics} {s c : ℝ → ℝ}
    (h : p.IsMMSolution s c) {t : ℝ} (ht : h.tCross ≤ t) :
    p.k2 * c t ≤
      p.k1 * p.k2 * p.e0 * s t / (p.km1 + p.k2 + p.k1 * s t) +
        (p.k1 * p.k2 * p.e0 * p.s0 / (p.km1 + p.k2 + p.k1 * p.s0)) * p.epsMM := by
  have h1 := h.k2_mul_c_le_epsMM ht
  have hid : p.k2 * p.s0 * p.epsSSl * p.epsMM =
      (p.k1 * p.k2 * p.e0 * p.s0 / (p.km1 + p.k2 + p.k1 * p.s0)) * p.epsMM := by
    rw [p.epsSSl_eq_rate]
    have hden : p.km1 + p.k2 + p.k1 * p.s0 ≠ 0 := by positivity [p.hkm1, p.hk2, p.hk1, p.hs0]
    field_simp [hden]
  linarith

/-- Conditional second inequality of `Remark~\ref{mmlowredest2}` (repaired): when
`k₂ ≤ k_{-1} + k₁ s₀`, `k₂ c(t) ≤ k₁ k₂ e₀ s(t) / (k_{-1} + k₂ + k₁ s(t)) +`
`k₁ e₀ s₀ ((k_{-1} + k₁ s₀) / (k_{-1} + k₂ + k₁ s₀)) ε_{MM}`. -/
theorem IsMMSolution.k2_mul_c_le_of_k2_le {p : Kinetics} {s c : ℝ → ℝ}
    (h : p.IsMMSolution s c) (hk2 : p.k2 ≤ p.km1 + p.k1 * p.s0) {t : ℝ} (ht : h.tCross ≤ t) :
    p.k2 * c t ≤
      p.k1 * p.k2 * p.e0 * s t / (p.km1 + p.k2 + p.k1 * s t) +
        p.k1 * p.e0 * p.s0 *
          ((p.km1 + p.k1 * p.s0) / (p.km1 + p.k2 + p.k1 * p.s0)) * p.epsMM := by
  have h1 := h.k2_mul_c_le ht
  have hden : 0 < p.km1 + p.k2 + p.k1 * p.s0 := by positivity [p.hkm1, p.hk2, p.hk1, p.hs0]
  have hnum : p.k1 * p.k2 * p.e0 * p.s0 ≤ p.k1 * (p.km1 + p.k1 * p.s0) * p.e0 * p.s0 := by
    have hpre : 0 ≤ p.k1 * p.e0 * p.s0 := by positivity [p.hk1, p.he0, p.hs0]
    nlinarith
  have hstep : (p.k1 * p.k2 * p.e0 * p.s0 / (p.km1 + p.k2 + p.k1 * p.s0)) * p.epsMM ≤
      p.k1 * p.e0 * p.s0 *
        ((p.km1 + p.k1 * p.s0) / (p.km1 + p.k2 + p.k1 * p.s0)) * p.epsMM := by
    have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum hden.le) p.epsMM_pos.le
    linarith [show p.k1 * (p.km1 + p.k1 * p.s0) * p.e0 * p.s0 /
        (p.km1 + p.k2 + p.k1 * p.s0) * p.epsMM =
      p.k1 * p.e0 * p.s0 * ((p.km1 + p.k1 * p.s0) /
        (p.km1 + p.k2 + p.k1 * p.s0)) * p.epsMM by ring]
  linarith

end DriftEnclosure

/-! ### 2. Perturbed Slow-Equation Comparison (`Lemma~\ref{slowestlem}`) -/

section SlowestLem

/-- Positive global forward solution of `\dot x = -c x / (x + a) + b` on `[t₀, ∞)` starting at
`x(t₀) = x₀`. -/
def IsShiftedUpperSlowSol (a b c t0 x0 : ℝ) (x : ℝ → ℝ) : Prop :=
  x t0 = x0 ∧ ∀ t ∈ Ici t0, 0 < x t ∧ HasDerivWithinAt x (-c * x t / (x t + a) + b) (Ici t0) t

theorem isShiftedUpperSlowSol_def (a b c t0 x0 : ℝ) (x : ℝ → ℝ) :
    IsShiftedUpperSlowSol a b c t0 x0 x =
      (x t0 = x0 ∧
        ∀ t ∈ Ici t0, 0 < x t ∧ HasDerivWithinAt x (-c * x t / (x t + a) + b) (Ici t0) t) := by
  rfl

section IsShiftedUpperSlowSolAPI

variable {a b c t0 x0 : ℝ} {x : ℝ → ℝ}

theorem IsShiftedUpperSlowSol.init (hx : IsShiftedUpperSlowSol a b c t0 x0 x) : x t0 = x0 := hx.1

theorem IsShiftedUpperSlowSol.pos (hx : IsShiftedUpperSlowSol a b c t0 x0 x) {t : ℝ}
    (ht : t0 ≤ t) : 0 < x t := (hx.2 t ht).1

theorem IsShiftedUpperSlowSol.hasDerivWithinAt (hx : IsShiftedUpperSlowSol a b c t0 x0 x)
    {t : ℝ} (ht : t0 ≤ t) :
    HasDerivWithinAt x (-c * x t / (x t + a) + b) (Ici t0) t := (hx.2 t ht).2

theorem IsShiftedUpperSlowSol.hasDerivAt (hx : IsShiftedUpperSlowSol a b c t0 x0 x) {t : ℝ}
    (ht : t0 < t) : HasDerivAt x (-c * x t / (x t + a) + b) t :=
  (hx.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem IsShiftedUpperSlowSol.continuousOn (hx : IsShiftedUpperSlowSol a b c t0 x0 x) :
    ContinuousOn x (Ici t0) :=
  fun _ ht ↦ (hx.hasDerivWithinAt ht).continuousWithinAt

end IsShiftedUpperSlowSolAPI

/-- Positive global forward solution of `\dot y = -c y / (y + a)` on `[t₀, ∞)` starting at
`y(t₀) = x₀`. -/
def IsShiftedReducedSol (a c t0 x0 : ℝ) (y : ℝ → ℝ) : Prop :=
  y t0 = x0 ∧ ∀ t ∈ Ici t0, 0 < y t ∧ HasDerivWithinAt y (-c * y t / (y t + a)) (Ici t0) t

theorem isShiftedReducedSol_def (a c t0 x0 : ℝ) (y : ℝ → ℝ) :
    IsShiftedReducedSol a c t0 x0 y =
      (y t0 = x0 ∧
        ∀ t ∈ Ici t0, 0 < y t ∧ HasDerivWithinAt y (-c * y t / (y t + a)) (Ici t0) t) := by
  rfl

section IsShiftedReducedSolAPI

variable {a c t0 x0 : ℝ} {y : ℝ → ℝ}

theorem IsShiftedReducedSol.init (hy : IsShiftedReducedSol a c t0 x0 y) : y t0 = x0 := hy.1

theorem IsShiftedReducedSol.pos (hy : IsShiftedReducedSol a c t0 x0 y) {t : ℝ} (ht : t0 ≤ t) :
    0 < y t := (hy.2 t ht).1

theorem IsShiftedReducedSol.hasDerivWithinAt (hy : IsShiftedReducedSol a c t0 x0 y) {t : ℝ}
    (ht : t0 ≤ t) : HasDerivWithinAt y (-c * y t / (y t + a)) (Ici t0) t := (hy.2 t ht).2

theorem IsShiftedReducedSol.hasDerivAt (hy : IsShiftedReducedSol a c t0 x0 y) {t : ℝ}
    (ht : t0 < t) : HasDerivAt y (-c * y t / (y t + a)) t :=
  (hy.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem IsShiftedReducedSol.continuousOn (hy : IsShiftedReducedSol a c t0 x0 y) :
    ContinuousOn y (Ici t0) :=
  fun _ ht ↦ (hy.hasDerivWithinAt ht).continuousWithinAt

theorem IsShiftedReducedSol.strictAntiOn (hy : IsShiftedReducedSol a c t0 x0 y)
    (ha : 0 < a) (hc : 0 < c) : StrictAntiOn y (Ici t0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici t0) hy.continuousOn fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [(hy.hasDerivAt ht).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) (hy.pos ht.le))
    (add_pos (hy.pos ht.le) ha)

theorem IsShiftedReducedSol.le_init (hy : IsShiftedReducedSol a c t0 x0 y)
    (ha : 0 < a) (hc : 0 < c) {t : ℝ} (ht : t0 ≤ t) : y t ≤ x0 := by
  rw [← hy.init]
  exact (hy.strictAntiOn ha hc).antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht

end IsShiftedReducedSolAPI

private lemma contDiffOn_shiftedUpperSlowDrift {a b c : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 1 (fun u : ℝ ↦ -c * u / (u + a) + b) (Ioi 0) := by
  have hnum : ContDiffOn ℝ 1 (fun u : ℝ ↦ -c * u) (Ioi 0) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hden : ContDiffOn ℝ 1 (fun u : ℝ ↦ u + a) (Ioi 0) :=
    (contDiff_id.add contDiff_const).contDiffOn
  exact (hnum.div hden fun u hu ↦ by linarith [mem_Ioi.mp hu]).add contDiffOn_const

/-- Uniqueness of forward solutions of `IsShiftedUpperSlowSol`. -/
theorem IsShiftedUpperSlowSol.eqOn {a b c t0 x0 : ℝ} (ha : 0 < a) {x₁ x₂ : ℝ → ℝ}
    (hx₁ : IsShiftedUpperSlowSol a b c t0 x0 x₁)
    (hx₂ : IsShiftedUpperSlowSol a b c t0 x0 x₂) :
    EqOn x₁ x₂ (Ici t0) := by
  let v : ℝ → ℝ := fun u ↦ -c * u / (u + a) + b
  have hshift : MapsTo (fun u ↦ t0 + u) (Ici 0) (Ici t0) :=
    fun u hu ↦ mem_Ici.mpr (le_add_of_nonneg_right hu)
  have hsol : ∀ {x : ℝ → ℝ}, IsShiftedUpperSlowSol a b c t0 x0 x →
      ∀ r ∈ Ici (0 : ℝ), x (t0 + r) ∈ Ioi 0 ∧
        HasDerivWithinAt (fun u ↦ x (t0 + u)) (v (x (t0 + r))) (Ici 0) r := by
    intro x hx r hr
    have htr : t0 ≤ t0 + r := le_add_of_nonneg_right hr
    refine ⟨hx.pos htr, ?_⟩
    have hcomp := (hx.hasDerivWithinAt htr).comp r
      ((hasDerivAt_id' r).const_add t0).hasDerivWithinAt hshift
    exact (hcomp.congr_deriv (mul_one _)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) rfl
  have heq := ODE.eqOn_Ici_of_contDiffOn_open isOpen_Ioi (contDiffOn_shiftedUpperSlowDrift ha)
    (hsol hx₁) (hsol hx₂) (by simp [hx₁.init, hx₂.init])
  intro t ht
  simpa only [add_sub_cancel] using heq (sub_nonneg.mpr ht)

private lemma isShiftedReducedSol_iff_upper (a c t0 x0 : ℝ) (y : ℝ → ℝ) :
    IsShiftedReducedSol a c t0 x0 y ↔ IsShiftedUpperSlowSol a 0 c t0 x0 y := by
  rw [isShiftedReducedSol_def, isShiftedUpperSlowSol_def]
  simp only [add_zero]

/-- Uniqueness of forward solutions of `IsShiftedReducedSol`. -/
theorem IsShiftedReducedSol.eqOn {a c t0 x0 : ℝ} (ha : 0 < a) {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsShiftedReducedSol a c t0 x0 y₁) (hy₂ : IsShiftedReducedSol a c t0 x0 y₂) :
    EqOn y₁ y₂ (Ici t0) :=
  ((isShiftedReducedSol_iff_upper a c t0 x0 y₁).mp hy₁).eqOn ha
    ((isShiftedReducedSol_iff_upper a c t0 x0 y₂).mp hy₂)

/-- Global existence and uniqueness of the perturbed slow-equation solution
`IsShiftedUpperSlowSol a b c t0 x0` for any `a, b, c, x₀ > 0`. -/
theorem existsUnique_shiftedUpperSlowSol {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (t0 : ℝ) {x0 : ℝ} (hx0 : 0 < x0) :
    ∃ x : ℝ → ℝ, IsShiftedUpperSlowSol a b c t0 x0 x ∧
      ∀ x', IsShiftedUpperSlowSol a b c t0 x0 x' → EqOn x' x (Ici t0) := by
  let v : ℝ → ℝ := fun u ↦ -c * u / (u + a) + b
  have hv : ContDiffOn ℝ 1 v (Ioi 0) := contDiffOn_shiftedUpperSlowDrift ha
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_Ioi hv hx0
  have hIci : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      let T : ℝ := sSup J
      have hT_pos : 0 < T :=
        lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
      have hIco_sub : Ico 0 T ⊆ J := fun r hr ↦ by
        obtain ⟨s, hs, hrs, -⟩ := hlub.exists_between hr.2
        exact hJ_ord.out h0J hs ⟨hr.1, hrs.le⟩
      let m : ℝ := min x0 (a * b / (2 * c))
      have hm_pos : 0 < m := lt_min hx0 (div_pos (mul_pos ha hb) (by linarith))
      have hγ_lower : ∀ r ∈ Ico 0 T, m ≤ γ r := fun r hr ↦ by
        let w : ℝ → ℝ := fun s ↦ m - γ s
        have hw_cont : ContinuousOn w (Ico 0 T) := ContinuousOn.fun_sub continuousOn_const
          (fun s hs ↦ (hγ_sol s (hIco_sub hs)).2.continuousAt.continuousWithinAt)
        have hw_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt w (-v (γ s)) (Ici s) s := fun s hs ↦
          (((hasDerivAt_const s m).fun_sub (hγ_sol s (hIco_sub hs)).2).congr_deriv
            (zero_sub _)).hasDerivWithinAt
        have hw0 : w 0 ≤ 0 := by dsimp [w]; rw [hγ0]; linarith [min_le_left x0 (a * b / (2 * c))]
        have hdec : ∀ s ∈ Ico 0 T, 0 < w s → -v (γ s) ≤ 0 := fun s hs hws ↦ by
          have hγs_pos : 0 < γ s := (hγ_sol s (hIco_sub hs)).1
          have hγs_lt : γ s < a * b / (2 * c) := by
            dsimp [w] at hws; linarith [min_le_right x0 (a * b / (2 * c))]
          have hmul_lt : c * γ s < a * b / 2 := by
            have h1 : c * γ s < c * (a * b / (2 * c)) := mul_lt_mul_of_pos_left hγs_lt hc
            have h2 : c * (a * b / (2 * c)) = a * b / 2 := by field_simp [hc.ne']
            linarith
          have hv_pos : 0 < v (γ s) := by
            dsimp [v]
            have hden : 0 < γ s + a := add_pos hγs_pos ha
            have heq : -c * γ s / (γ s + a) + b = (a * b - c * γ s + b * γ s) / (γ s + a) := by
              field_simp [hden.ne']; ring
            rw [heq]
            exact div_pos (by nlinarith [mul_pos ha hb, mul_pos hb hγs_pos]) hden
          linarith
        have hw_le := ODE.le_of_hasDerivWithinAt_nonpos_of_gt hw_cont hw_deriv hw0 hdec r hr
        dsimp [w] at hw_le; linarith
      have hγ_upper : ∀ r ∈ Ico 0 T, γ r ≤ x0 + b * T := fun r hr ↦ by
        let u : ℝ → ℝ := fun s ↦ γ s - (x0 + b * s)
        have hu_cont : ContinuousOn u (Ico 0 T) := ContinuousOn.fun_sub
          (fun s hs ↦ (hγ_sol s (hIco_sub hs)).2.continuousAt.continuousWithinAt)
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        have hu_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt u (v (γ s) - b) (Ici s) s := fun s hs ↦ by
          have hlin : HasDerivAt (fun τ ↦ x0 + b * τ) b s :=
            ((hasDerivAt_id' s).const_mul b |>.congr_deriv (mul_one b)).const_add x0
          exact ((hγ_sol s (hIco_sub hs)).2.fun_sub hlin).hasDerivWithinAt
        have hu0 : u 0 ≤ 0 := by dsimp [u]; rw [hγ0]; linarith
        have hdec : ∀ s ∈ Ico 0 T, 0 < u s → v (γ s) - b ≤ 0 := fun s hs _ ↦ by
          have hγs_pos : 0 < γ s := (hγ_sol s (hIco_sub hs)).1
          dsimp [v]
          have hneg : -c * γ s / (γ s + a) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (by linarith) hγs_pos.le) (add_pos hγs_pos ha).le
          linarith
        have hu_le := ODE.le_of_hasDerivWithinAt_nonpos_of_gt hu_cont hu_deriv hu0 hdec r hr
        dsimp [u] at hu_le
        have hb_le : b * r ≤ b * T := mul_le_mul_of_nonneg_left hr.2.le hb.le
        linarith
      let K : Set ℝ := Icc m (x0 + b * T)
      obtain ⟨r, hr_Ioo, hr_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hT_pos)
        (hescape hbdd K isCompact_Icc fun _ hz ↦ hm_pos.trans_le hz.1)).exists
      exact hr_notK ⟨hγ_lower r ⟨hr_Ioo.1.le, hr_Ioo.2⟩, hγ_upper r ⟨hr_Ioo.1.le, hr_Ioo.2⟩⟩
    intro r hr
    obtain ⟨s, hs, hrs⟩ := not_bddAbove_iff.mp hunb r
    exact hJ_ord.out h0J hs ⟨hr, hrs.le⟩
  let x : ℝ → ℝ := fun t ↦ γ (t - t0)
  have hx_sol : IsShiftedUpperSlowSol a b c t0 x0 x := by
    refine ⟨by dsimp [x]; rw [sub_self, hγ0], fun t ht ↦ ?_⟩
    have hmem : t - t0 ∈ J := hIci (sub_nonneg.mpr ht)
    refine ⟨(hγ_sol (t - t0) hmem).1, ?_⟩
    exact (((hγ_sol (t - t0) hmem).2.comp t ((hasDerivAt_id' t).sub_const t0)).congr_deriv
      (mul_one _)).hasDerivWithinAt
  exact ⟨x, hx_sol, fun x' hx' ↦ hx'.eqOn ha hx_sol⟩

private lemma clampedDrift_lip {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (b y₁ y₂ : ℝ) :
    |(-c * max y₁ 0 / (max y₁ 0 + a) + b) - (-c * max y₂ 0 / (max y₂ 0 + a) + b)| ≤
      (c / a) * |y₁ - y₂| := by
  set p₁ : ℝ := max y₁ 0
  set p₂ : ℝ := max y₂ 0
  have hp₁ : 0 ≤ p₁ := le_max_right _ _
  have hp₂ : 0 ≤ p₂ := le_max_right _ _
  have hden₁ : 0 < p₁ + a := by linarith
  have hden₂ : 0 < p₂ + a := by linarith
  have hid : (-c * p₁ / (p₁ + a) + b) - (-c * p₂ / (p₂ + a) + b) =
      -(c * a) * (p₁ - p₂) / ((p₁ + a) * (p₂ + a)) := by
    field_simp [hden₁.ne', hden₂.ne']; ring
  rw [hid, abs_div, abs_mul, abs_neg, abs_mul, abs_of_pos hc, abs_of_pos ha,
    abs_of_pos (mul_pos hden₁ hden₂)]
  have hfrac : c * a * |p₁ - p₂| / ((p₁ + a) * (p₂ + a)) ≤ c * a * |p₁ - p₂| / (a * a) :=
    div_le_div_of_nonneg_left (by positivity [hc, ha]) (mul_pos ha ha) (by nlinarith)
  have hsimpl : c * a * |p₁ - p₂| / (a * a) = (c / a) * |p₁ - p₂| := by field_simp [ha.ne']
  have hmax : |p₁ - p₂| ≤ |y₁ - y₂| := by
    have h1 : p₁ - p₂ ≤ |y₁ - y₂| := by
      have : p₁ ≤ p₂ + |y₁ - y₂| := max_le (by linarith [le_max_left y₂ 0, le_abs_self (y₁ - y₂)])
        (by linarith [abs_nonneg (y₁ - y₂)])
      linarith
    have h2 : p₂ - p₁ ≤ |y₁ - y₂| := by
      have hle : y₂ - y₁ ≤ |y₁ - y₂| := by rw [abs_sub_comm]; exact le_abs_self _
      have : p₂ ≤ p₁ + |y₁ - y₂| := max_le (by linarith [le_max_left y₁ 0])
        (by linarith [abs_nonneg (y₁ - y₂)])
      linarith
    exact abs_le.mpr ⟨by linarith, h1⟩
  calc c * a * |p₁ - p₂| / ((p₁ + a) * (p₂ + a))
      ≤ (c / a) * |p₁ - p₂| := by linarith
    _ ≤ (c / a) * |y₁ - y₂| := mul_le_mul_of_nonneg_left hmax (div_pos hc ha).le

private lemma clampedDrift_oneSided_lip {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (b : ℝ)
    {u₁ u₂ : ℝ} (hu : u₂ ≤ u₁) :
    (-c * max u₁ 0 / (max u₁ 0 + a) + b) - (-c * max u₂ 0 / (max u₂ 0 + a) + b) ≤
      (c / a) * (u₁ - u₂) := by
  have hlip := clampedDrift_lip ha hc b u₁ u₂
  rw [abs_of_nonneg (sub_nonneg.mpr hu)] at hlip
  exact (le_abs_self _).trans hlip

/-- `Lemma~\ref{slowestlem}`(a): for all `t > t₀`, `y(t) < x(t)` (and `y(t) ≤ x(t)` for
`t ≥ t₀`). -/
theorem slowestlem_a {a b c t0 x0 : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {x y : ℝ → ℝ} (hx : IsShiftedUpperSlowSol a b c t0 x0 x)
    (hy : IsShiftedReducedSol a c t0 x0 y) :
    (∀ t, t0 < t → y t < x t) ∧ (∀ t, t0 ≤ t → y t ≤ x t) := by
  have hstrict : ∀ t, t0 < t → y t < x t := fun t ht ↦
    ODE.ode_comparison_lt_of_le_of_strict (a := t0) (b := t) (K := c / a)
      (F := fun _ u ↦ -c * max u 0 / (max u 0 + a) + b) (div_pos hc ha).le
      (hy.continuousOn.mono Icc_subset_Ici_self) (hx.continuousOn.mono Icc_subset_Ici_self)
      (fun r hr ↦ hy.hasDerivAt hr.1) (fun r hr ↦ hx.hasDerivAt hr.1)
      (fun _ _ u₁ u₂ ↦ clampedDrift_lip ha hc b u₁ u₂)
      (fun r hr ↦ by rw [max_eq_left (hy.pos hr.1.le).le]; linarith)
      (fun r hr ↦ by rw [max_eq_left (hx.pos hr.1.le).le])
      (by rw [hy.init, hx.init]) t ⟨ht, le_rfl⟩
  refine ⟨hstrict, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [hy.init, hx.init]
  · exact (hstrict t hlt).le

private lemma shiftedUpperSlowSol_eq_root {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hbc : b < c) :
    let xStar : ℝ := a * b / (c - b)
    0 < xStar ∧ -c * xStar / (xStar + a) + b = 0 := by
  intro xStar
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hxStar_pos : 0 < xStar := div_pos (mul_pos ha hb) hcb
  refine ⟨hxStar_pos, ?_⟩
  have hden : xStar + a ≠ 0 := (add_pos hxStar_pos ha).ne'
  dsimp only [xStar] at hden ⊢
  field_simp [hcb.ne', hden]; ring

private lemma shiftedUpperSlowSol_gt_eq {a b c t0 x0 : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbc : b < c) (hx0_gt : a * b / (c - b) < x0) {x : ℝ → ℝ}
    (hx : IsShiftedUpperSlowSol a b c t0 x0 x) :
    ∀ t ∈ Ici t0, a * b / (c - b) < x t := fun t ht ↦ by
  obtain ⟨hxStar_pos, hxStar_root⟩ := shiftedUpperSlowSol_eq_root ha hb hbc
  exact ODE.ode_comparison_lt_of_lt (a := t0) (b := t) (K := c / a)
    (F := fun _ u ↦ -c * max u 0 / (max u 0 + a) + b) (div_pos hc ha).le
    continuousOn_const (hx.continuousOn.mono Icc_subset_Ici_self)
    (fun r _ ↦ hasDerivAt_const r _) (fun r hr ↦ hx.hasDerivAt hr.1)
    (fun _ _ u₁ u₂ ↦ clampedDrift_lip ha hc b u₁ u₂)
    (fun _ _ ↦ by rw [max_eq_left hxStar_pos.le, hxStar_root])
    (fun r hr ↦ by rw [max_eq_left (hx.pos hr.1.le).le])
    (by rw [hx.init]; exact hx0_gt) t ⟨ht, le_rfl⟩

/-- `Lemma~\ref{slowestlem}`(b): assuming `b < c` and `a b / (c - b) < x₀`, `x` is strictly
decreasing on `[t₀, ∞)` (bounded in `(a b / (c - b), x₀]`) and satisfies
`x(t) - y(t) ≤ (b (x₀ + a)² / (a c)) (1 - exp(-(a c / (x₀ + a)²) (t - t₀)))`
`≤ b (x₀ + a)² / (a c)`. -/
theorem slowestlem_b {a b c t0 x0 : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbc : b < c) (hx0_gt : a * b / (c - b) < x0) {x y : ℝ → ℝ}
    (hx : IsShiftedUpperSlowSol a b c t0 x0 x) (hy : IsShiftedReducedSol a c t0 x0 y) :
    StrictAntiOn x (Ici t0) ∧
    (∀ t ∈ Ici t0, a * b / (c - b) < x t ∧ x t ≤ x0) ∧
    ∀ t ∈ Ici t0,
      x t - y t ≤
        (b * (x0 + a) ^ 2 / (a * c)) *
          (1 - Real.exp (-(a * c / (x0 + a) ^ 2) * (t - t0))) ∧
      (b * (x0 + a) ^ 2 / (a * c)) *
          (1 - Real.exp (-(a * c / (x0 + a) ^ 2) * (t - t0))) ≤
        b * (x0 + a) ^ 2 / (a * c) := by
  have hx_gt : ∀ t ∈ Ici t0, a * b / (c - b) < x t :=
    shiftedUpperSlowSol_gt_eq ha hb hc hbc hx0_gt hx
  have hx_anti : StrictAntiOn x (Ici t0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici t0) hx.continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hx.hasDerivAt ht).deriv]
    have hx_pos : 0 < x t := hx.pos ht.le
    have hnum_neg : -c * x t + b * (x t + a) < 0 := by
      have h1 : a * b < x t * (c - b) := (div_lt_iff₀ (sub_pos.mpr hbc)).mp (hx_gt t ht.le)
      linarith
    have heq : -c * x t / (x t + a) + b = (-c * x t + b * (x t + a)) / (x t + a) := by
      field_simp [(add_pos hx_pos ha).ne']
    rw [heq]
    exact div_neg_of_neg_of_pos hnum_neg (add_pos hx_pos ha)
  have hx_bounds : ∀ t ∈ Ici t0, a * b / (c - b) < x t ∧ x t ≤ x0 := fun t ht ↦
    ⟨hx_gt t ht, by rw [← hx.init]; exact hx_anti.antitoneOn (mem_Ici.mpr le_rfl) ht ht⟩
  refine ⟨hx_anti, hx_bounds, fun t ht ↦ ?_⟩
  have hx0_pos : 0 < x0 := (div_pos (mul_pos ha hb) (sub_pos.mpr hbc)).trans hx0_gt
  let κ : ℝ := a * c / (x0 + a) ^ 2
  have hκ_pos : 0 < κ := div_pos (mul_pos ha hc) (sq_pos_of_pos (add_pos hx0_pos ha))
  have hsecond : (b * (x0 + a) ^ 2 / (a * c)) * (1 - Real.exp (-κ * (t - t0))) ≤
      b * (x0 + a) ^ 2 / (a * c) := by
    have hexp_le : 1 - Real.exp (-κ * (t - t0)) ≤ 1 := by linarith [Real.exp_pos (-κ * (t - t0))]
    exact mul_le_of_le_one_right (by positivity [hb, hx0_pos, ha, hc]) hexp_le
  refine ⟨?_, hsecond⟩
  rcases eq_or_lt_of_le (show t0 ≤ t from ht) with rfl | hlt
  · simp [hx.init, hy.init]
  · let d : ℝ → ℝ := fun r ↦ x r - y r
    let v : ℝ → ℝ := fun r ↦ (b / κ) * (1 - Real.exp (-κ * (r - t0)))
    have hd_cont : ContinuousOn d (Icc t0 t) :=
      (hx.continuousOn.fun_sub hy.continuousOn).mono Icc_subset_Ici_self
    have hv_deriv : ∀ r, HasDerivAt v (-κ * v r + b) r := fun r ↦ by
      have hlin : HasDerivAt (fun u ↦ -κ * (u - t0)) (-κ) r :=
        (((hasDerivAt_id' r).sub_const t0).const_mul (-κ)).congr_deriv (mul_one (-κ))
      refine (((hasDerivAt_const r (1 : ℝ)).fun_sub hlin.exp).const_mul (b / κ)).congr_deriv ?_
      dsimp only [v]
      have hmul_κ : κ * (b / κ) = b := mul_div_cancel₀ _ hκ_pos.ne'
      have h1 : b / κ * (0 - Real.exp (-κ * (r - t0)) * -κ) =
          (κ * (b / κ)) * Real.exp (-κ * (r - t0)) := by ring
      have h2 : -κ * (b / κ * (1 - Real.exp (-κ * (r - t0)))) + b =
          -(κ * (b / κ)) * (1 - Real.exp (-κ * (r - t0))) + b := by ring
      rw [h1, h2, hmul_κ]; ring
    have hd_deriv : ∀ r ∈ Ioo t0 t,
        HasDerivAt d (-c * (a * d r / ((x r + a) * (y r + a))) + b) r := fun r hr ↦ by
      refine ((hx.hasDerivAt hr.1).fun_sub (hy.hasDerivAt hr.1)).congr_deriv ?_
      have hden1 : x r + a ≠ 0 := (add_pos (hx.pos hr.1.le) ha).ne'
      have hden2 : y r + a ≠ 0 := (add_pos (hy.pos hr.1.le) ha).ne'
      dsimp only [d]; field_simp [hden1, hden2]; ring
    have hd_le : ∀ r ∈ Ioo t0 t,
        -c * (a * d r / ((x r + a) * (y r + a))) + b ≤ -κ * d r + b := fun r hr ↦ by
      have hd_nn : 0 ≤ d r := sub_nonneg.mpr ((slowestlem_a ha hb hc hx hy).2 r hr.1.le)
      have hx_le : x r ≤ x0 := (hx_bounds r hr.1.le).2
      have hy_le : y r ≤ x0 := hy.le_init ha hc hr.1.le
      have hden_pos : 0 < (x r + a) * (y r + a) :=
        mul_pos (add_pos (hx.pos hr.1.le) ha) (add_pos (hy.pos hr.1.le) ha)
      have hinv : ((x0 + a) ^ 2)⁻¹ ≤ ((x r + a) * (y r + a))⁻¹ :=
        inv_anti₀ hden_pos (by nlinarith [hx.pos hr.1.le, hy.pos hr.1.le, ha])
      have hmul : a * c * d r / (x0 + a) ^ 2 ≤ a * c * d r / ((x r + a) * (y r + a)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv (by positivity [ha, hc, hd_nn])
      have h1 : κ * d r = a * c * d r / (x0 + a) ^ 2 := by dsimp only [κ]; ring
      have h2 : c * (a * d r / ((x r + a) * (y r + a))) =
          a * c * d r / ((x r + a) * (y r + a)) := by ring
      linarith
    have hcomp := ODE.ode_comparison_le_of_le (a := t0) (b := t) (K := 0)
      (F := fun _ u ↦ -κ * u + b) le_rfl hd_cont
      (fun r _ ↦ (hv_deriv r).continuousAt.continuousWithinAt)
      hd_deriv (fun r _ ↦ hv_deriv r)
      (fun _ _ u₁ u₂ hu ↦ by nlinarith [hκ_pos]) hd_le (fun _ _ ↦ le_rfl)
      (by dsimp only [d, v]; rw [hx.init, hy.init]; simp) t ⟨hlt.le, le_rfl⟩
    have hcoef : b / κ = b * (x0 + a) ^ 2 / (a * c) := by
      dsimp only [κ]; field_simp [ha.ne', hc.ne']
    dsimp only [d, v] at hcomp
    rwa [hcoef] at hcomp

/-- `Lemma~\ref{slowestlem}`(c): for two solutions `y, z` of `\dot u = -c u / (u + a)` with
`0 < x₀ < z₀`, `0 < z(t) - y(t) ≤ (z₀ - x₀) exp(-(a c / (z₀ + a)²) (t - t₀)) ≤ z₀ - x₀` for all
`t ≥ t₀`. -/
theorem slowestlem_c {a c t0 x0 z0 : ℝ} (ha : 0 < a) (hc : 0 < c) (hz0 : x0 < z0)
    {y z : ℝ → ℝ} (hy : IsShiftedReducedSol a c t0 x0 y) (hz : IsShiftedReducedSol a c t0 z0 z) :
    ∀ t ∈ Ici t0,
      0 < z t - y t ∧
      z t - y t ≤ (z0 - x0) * Real.exp (-(a * c / (z0 + a) ^ 2) * (t - t0)) ∧
      (z0 - x0) * Real.exp (-(a * c / (z0 + a) ^ 2) * (t - t0)) ≤ z0 - x0 := by
  have hpos_all : ∀ s ∈ Ici t0, 0 < z s - y s := fun s hs ↦ by
    have hlt := ODE.ode_comparison_lt_of_lt (a := t0) (b := s) (K := c / a)
      (F := fun _ u ↦ -c * max u 0 / (max u 0 + a)) (div_pos hc ha).le
      (hy.continuousOn.mono Icc_subset_Ici_self) (hz.continuousOn.mono Icc_subset_Ici_self)
      (fun r hr ↦ hy.hasDerivAt hr.1) (fun r hr ↦ hz.hasDerivAt hr.1)
      (fun _ _ u₁ u₂ ↦ by simpa only [add_zero] using clampedDrift_lip ha hc 0 u₁ u₂)
      (fun r hr ↦ by rw [max_eq_left (hy.pos hr.1.le).le])
      (fun r hr ↦ by rw [max_eq_left (hz.pos hr.1.le).le])
      (by rw [hy.init, hz.init]; exact hz0) s ⟨hs, le_rfl⟩
    exact sub_pos.mpr hlt
  intro t ht
  have hz0_pos : 0 < z0 := by linarith [hy.pos le_rfl, hy.init]
  let κ : ℝ := a * c / (z0 + a) ^ 2
  have hκ_pos : 0 < κ := div_pos (mul_pos ha hc) (sq_pos_of_pos (add_pos hz0_pos ha))
  have hthird : (z0 - x0) * Real.exp (-κ * (t - t0)) ≤ z0 - x0 := by
    have hexp_le : Real.exp (-κ * (t - t0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hκ_pos, show 0 ≤ t - t0 from sub_nonneg.mpr ht])
    exact mul_le_of_le_one_right (sub_pos.mpr hz0).le hexp_le
  refine ⟨hpos_all t ht, ?_, hthird⟩
  rcases eq_or_lt_of_le (show t0 ≤ t from ht) with rfl | ht_gt
  · simp [hy.init, hz.init]
  · let d : ℝ → ℝ := fun r ↦ z r - y r
    let v : ℝ → ℝ := fun r ↦ (z0 - x0) * Real.exp (-κ * (r - t0))
    have hd_cont : ContinuousOn d (Icc t0 t) :=
      (hz.continuousOn.fun_sub hy.continuousOn).mono Icc_subset_Ici_self
    have hv_deriv : ∀ r, HasDerivAt v (-κ * v r) r := fun r ↦ by
      have hlin : HasDerivAt (fun u ↦ -κ * (u - t0)) (-κ) r :=
        (((hasDerivAt_id' r).sub_const t0).const_mul (-κ)).congr_deriv (mul_one (-κ))
      refine (hlin.exp.const_mul (z0 - x0)).congr_deriv ?_
      dsimp only [v]; ring
    have hd_deriv : ∀ r ∈ Ioo t0 t,
        HasDerivAt d (-c * (a * d r / ((z r + a) * (y r + a)))) r := fun r hr ↦ by
      refine ((hz.hasDerivAt hr.1).fun_sub (hy.hasDerivAt hr.1)).congr_deriv ?_
      have hden1 : z r + a ≠ 0 := (add_pos (hz.pos hr.1.le) ha).ne'
      have hden2 : y r + a ≠ 0 := (add_pos (hy.pos hr.1.le) ha).ne'
      dsimp only [d]; field_simp [hden1, hden2]; ring
    have hd_le : ∀ r ∈ Ioo t0 t,
        -c * (a * d r / ((z r + a) * (y r + a))) ≤ -κ * d r := fun r hr ↦ by
      have hd_nn : 0 ≤ d r := (hpos_all r hr.1.le).le
      have hz_le : z r ≤ z0 := hz.le_init ha hc hr.1.le
      have hy_le : y r ≤ z0 := by linarith [hpos_all r hr.1.le]
      have hden_pos : 0 < (z r + a) * (y r + a) :=
        mul_pos (add_pos (hz.pos hr.1.le) ha) (add_pos (hy.pos hr.1.le) ha)
      have hinv : ((z0 + a) ^ 2)⁻¹ ≤ ((z r + a) * (y r + a))⁻¹ :=
        inv_anti₀ hden_pos (by nlinarith [hz.pos hr.1.le, hy.pos hr.1.le, ha])
      have hmul : a * c * d r / (z0 + a) ^ 2 ≤ a * c * d r / ((z r + a) * (y r + a)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv (by positivity [ha, hc, hd_nn])
      have h1 : κ * d r = a * c * d r / (z0 + a) ^ 2 := by dsimp only [κ]; ring
      have h2 : c * (a * d r / ((z r + a) * (y r + a))) =
          a * c * d r / ((z r + a) * (y r + a)) := by ring
      linarith
    exact ODE.ode_comparison_le_of_le (a := t0) (b := t) (K := 0) (F := fun _ u ↦ -κ * u)
      le_rfl hd_cont (fun r _ ↦ (hv_deriv r).continuousAt.continuousWithinAt)
      hd_deriv (fun r _ ↦ hv_deriv r) (fun _ _ u₁ u₂ hu ↦ by nlinarith [hκ_pos])
      hd_le (fun _ _ ↦ le_rfl) (by dsimp only [d, v]; rw [hz.init, hy.init]; simp)
      t ⟨ht_gt.le, le_rfl⟩

end SlowestLem

/-! ### 3. Linear-Inequality Slow-Phase Sandwich (`Proposition~\ref{penultimatepropone}`) -/

section LinearSlowBounds

private def mmUpperConst (p : Kinetics) : ℝ :=
  p.e0 * p.s0 * ((p.ks + p.s0) / (p.km + p.s0)) * (p.k2 * p.e0 / p.km ^ 2)

private lemma mmUpperConst_pos (p : Kinetics) : 0 < p.mmUpperConst := by
  dsimp only [mmUpperConst]
  positivity [p.he0, p.hs0, p.ks_pos, p.km_pos, p.hk2]

private lemma mmUpperDrift_eq_shifted (p : Kinetics) (sv : ℝ) :
    p.mmUpperDrift sv = -p.vInfty * sv / (sv + p.km) + p.mmUpperConst := by
  rw [p.mmUpperDrift_eq, p.vInfty_def, mmUpperConst, add_comm p.km sv]
  ring

private lemma mmUpperConst_eq_vInfty_mul (p : Kinetics) :
    p.mmUpperConst = p.vInfty * (p.epsL * (p.km * p.s0 / (p.km + p.s0) ^ 2)) := by
  rw [mmUpperConst, p.vInfty_def, p.epsL_def, p.epsRS_def]
  field_simp [p.km_pos.ne', (add_pos p.km_pos p.hs0).ne']

private lemma mmUpperConst_lt_vInfty {p : Kinetics} (heps : p.epsL ≤ 1) :
    p.mmUpperConst < p.vInfty := by
  rw [mmUpperConst_eq_vInfty_mul]
  have hden : 0 < (p.km + p.s0) ^ 2 := sq_pos_of_pos (add_pos p.km_pos p.hs0)
  have hratio : p.km * p.s0 / (p.km + p.s0) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg (p.km - p.s0)]
  have hmul : p.epsL * (p.km * p.s0 / (p.km + p.s0) ^ 2) < 1 := by
    have h1 : p.epsL * (p.km * p.s0 / (p.km + p.s0) ^ 2) ≤ 1 * (1 / 4 : ℝ) :=
      mul_le_mul heps hratio (by positivity [p.km_pos, p.hs0]) zero_le_one
    linarith
  exact mul_lt_of_lt_one_right p.vInfty_pos hmul

private lemma upperEq_lt_s0_epsL {p : Kinetics} (heps : p.epsL ≤ 1) :
    p.km * p.mmUpperConst / (p.vInfty - p.mmUpperConst) < p.s0 * p.epsL := by
  have hbc : p.mmUpperConst < p.vInfty := mmUpperConst_lt_vInfty heps
  rw [div_lt_iff₀ (sub_pos.mpr hbc)]
  have hden : p.km + p.s0 ≠ 0 := (add_pos p.km_pos p.hs0).ne'
  have hid1 : p.km * p.mmUpperConst =
      p.vInfty * (p.s0 * p.epsL) * p.km ^ 2 / (p.km + p.s0) ^ 2 := by
    rw [mmUpperConst_eq_vInfty_mul]
    field_simp [hden]
  have hid2 : (p.s0 * p.epsL) * (p.vInfty - p.mmUpperConst) =
      p.vInfty * (p.s0 * p.epsL) *
        (p.km ^ 2 + (2 - p.epsL) * p.km * p.s0 + p.s0 ^ 2) / (p.km + p.s0) ^ 2 := by
    rw [mmUpperConst_eq_vInfty_mul]
    field_simp [hden]
    ring
  rw [hid1, hid2]
  have hdiff_pos : 0 < (2 - p.epsL) * p.km * p.s0 + p.s0 ^ 2 := by
    have h1 : 0 ≤ (2 - p.epsL) * p.km * p.s0 :=
      mul_nonneg (mul_nonneg (by linarith) p.km_pos.le) p.hs0.le
    linarith [sq_pos_of_pos p.hs0]
  have hnum_lt : p.vInfty * (p.s0 * p.epsL) * p.km ^ 2 <
      p.vInfty * (p.s0 * p.epsL) * (p.km ^ 2 + (2 - p.epsL) * p.km * p.s0 + p.s0 ^ 2) :=
    mul_lt_mul_of_pos_left (by linarith) (mul_pos p.vInfty_pos (mul_pos p.hs0 p.epsL_pos))
  exact div_lt_div_of_pos_right hnum_lt (sq_pos_of_pos (add_pos p.km_pos p.hs0))

private lemma upperDiffConst_le_s0_epsL {p : Kinetics} {sTilde : ℝ} (hs0 : 0 ≤ sTilde)
    (hs : sTilde ≤ p.s0) :
    p.mmUpperConst * (sTilde + p.km) ^ 2 / (p.km * p.vInfty) ≤ p.s0 * p.epsL := by
  have hsq : (sTilde + p.km) ^ 2 ≤ (p.s0 + p.km) ^ 2 := by nlinarith [p.km_pos]
  have hden : 0 < p.km * p.vInfty := mul_pos p.km_pos p.vInfty_pos
  have hid : p.mmUpperConst * (p.s0 + p.km) ^ 2 / (p.km * p.vInfty) = p.s0 * p.epsL := by
    rw [mmUpperConst_eq_vInfty_mul]
    field_simp [p.km_pos.ne', p.vInfty_pos.ne', (add_pos p.km_pos p.hs0).ne']; ring
  calc p.mmUpperConst * (sTilde + p.km) ^ 2 / (p.km * p.vInfty)
      ≤ p.mmUpperConst * (p.s0 + p.km) ^ 2 / (p.km * p.vInfty) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq p.mmUpperConst_pos.le) hden.le
    _ = p.s0 * p.epsL := hid

private lemma upperSlowSol_le_eq_of_init_le {a b c t0 x0 : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hbc : b < c) (hx0 : x0 ≤ a * b / (c - b)) {x : ℝ → ℝ}
    (hx : IsShiftedUpperSlowSol a b c t0 x0 x) :
    ∀ t ∈ Ici t0, x t ≤ a * b / (c - b) := fun t ht ↦ by
  obtain ⟨hxStar_pos, hxStar_root⟩ := shiftedUpperSlowSol_eq_root ha hb hbc
  exact ODE.ode_comparison_le_of_le (a := t0) (b := t) (K := c / a)
    (F := fun _ u ↦ -c * max u 0 / (max u 0 + a) + b) (div_pos hc ha).le
    (hx.continuousOn.mono Icc_subset_Ici_self) continuousOn_const
    (fun r hr ↦ hx.hasDerivAt hr.1) (fun r _ ↦ hasDerivAt_const r _)
    (fun _ _ _ _ hu ↦ clampedDrift_oneSided_lip ha hc b hu)
    (fun r hr ↦ by rw [max_eq_left (hx.pos hr.1.le).le])
    (fun _ _ ↦ by rw [max_eq_left hxStar_pos.le, hxStar_root])
    (by rw [hx.init]; exact hx0) t ⟨ht, le_rfl⟩

/-- Positive global forward solution of the repaired linear upper comparison ODE
`\dot{\overline s} = U(\overline s)` (`Proposition~\ref{penultimatepropone}`, repaired
`\eqref{mmbothestapp}`) on `[t̃, ∞)` with `\overline s(t̃) = s̃`. -/
def IsUpperLinearSlowSol (p : Kinetics) (tTilde sTilde : ℝ) (sBar : ℝ → ℝ) : Prop :=
  sBar tTilde = sTilde ∧
    ∀ t ∈ Ici tTilde, 0 < sBar t ∧ HasDerivWithinAt sBar (p.mmUpperDrift (sBar t)) (Ici tTilde) t

theorem isUpperLinearSlowSol_def (p : Kinetics) (tTilde sTilde : ℝ) (sBar : ℝ → ℝ) :
    p.IsUpperLinearSlowSol tTilde sTilde sBar =
      (sBar tTilde = sTilde ∧
        ∀ t ∈ Ici tTilde,
          0 < sBar t ∧ HasDerivWithinAt sBar (p.mmUpperDrift (sBar t)) (Ici tTilde) t) := by
  rfl

section IsUpperLinearSlowSolAPI

variable {p : Kinetics} {tTilde sTilde : ℝ} {sBar : ℝ → ℝ}

theorem IsUpperLinearSlowSol.init (hs : p.IsUpperLinearSlowSol tTilde sTilde sBar) :
    sBar tTilde = sTilde := hs.1

theorem IsUpperLinearSlowSol.pos (hs : p.IsUpperLinearSlowSol tTilde sTilde sBar) {t : ℝ}
    (ht : tTilde ≤ t) : 0 < sBar t := (hs.2 t ht).1

theorem IsUpperLinearSlowSol.hasDerivWithinAt (hs : p.IsUpperLinearSlowSol tTilde sTilde sBar)
    {t : ℝ} (ht : tTilde ≤ t) :
    HasDerivWithinAt sBar (p.mmUpperDrift (sBar t)) (Ici tTilde) t := (hs.2 t ht).2

theorem IsUpperLinearSlowSol.hasDerivAt (hs : p.IsUpperLinearSlowSol tTilde sTilde sBar)
    {t : ℝ} (ht : tTilde < t) : HasDerivAt sBar (p.mmUpperDrift (sBar t)) t :=
  (hs.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem IsUpperLinearSlowSol.continuousOn (hs : p.IsUpperLinearSlowSol tTilde sTilde sBar) :
    ContinuousOn sBar (Ici tTilde) :=
  fun _ ht ↦ (hs.hasDerivWithinAt ht).continuousWithinAt

private lemma isUpperLinearSlowSol_iff_shifted (p : Kinetics) (tTilde sTilde : ℝ)
    (sBar : ℝ → ℝ) :
    p.IsUpperLinearSlowSol tTilde sTilde sBar ↔
      IsShiftedUpperSlowSol p.km p.mmUpperConst p.vInfty tTilde sTilde sBar := by
  rw [isUpperLinearSlowSol_def, isShiftedUpperSlowSol_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ ?_
  simp only [mmUpperDrift_eq_shifted]

theorem IsUpperLinearSlowSol.eqOn {sBar₁ sBar₂ : ℝ → ℝ}
    (h1 : p.IsUpperLinearSlowSol tTilde sTilde sBar₁)
    (h2 : p.IsUpperLinearSlowSol tTilde sTilde sBar₂) :
    EqOn sBar₁ sBar₂ (Ici tTilde) :=
  ((isUpperLinearSlowSol_iff_shifted p tTilde sTilde sBar₁).mp h1).eqOn p.km_pos
    ((isUpperLinearSlowSol_iff_shifted p tTilde sTilde sBar₂).mp h2)

end IsUpperLinearSlowSolAPI

/-- Global existence and uniqueness of `IsUpperLinearSlowSol` for any `s̃ > 0`. -/
theorem existsUnique_upperLinearSlowSol (p : Kinetics) (tTilde : ℝ) {sTilde : ℝ}
    (hs : 0 < sTilde) :
    ∃ sBar : ℝ → ℝ, p.IsUpperLinearSlowSol tTilde sTilde sBar ∧
      ∀ sBar', p.IsUpperLinearSlowSol tTilde sTilde sBar' → EqOn sBar' sBar (Ici tTilde) := by
  obtain ⟨sBar, hsol, huniq⟩ := existsUnique_shiftedUpperSlowSol
    p.km_pos p.mmUpperConst_pos p.vInfty_pos tTilde hs
  exact ⟨sBar, (isUpperLinearSlowSol_iff_shifted p tTilde sTilde sBar).mpr hsol,
    fun sBar' hsBar' ↦ huniq sBar' ((isUpperLinearSlowSol_iff_shifted p tTilde sTilde sBar').mp
      hsBar')⟩

private lemma isReducedMMSolFrom_iff_shifted (p : Kinetics) (t0 z0 : ℝ) (y : ℝ → ℝ) :
    p.IsReducedMMSolFrom t0 z0 y ↔ IsShiftedReducedSol p.km p.vInfty t0 z0 y := by
  rw [p.isReducedMMSolFrom_def, isShiftedReducedSol_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ ?_
  simp only [p.reducedDrift_def, add_comm p.km]

/-- Lower comparison bound from the reduced Michaelis--Menten equation on `[t̃, ∞)` for
`t̃ ≥ t_cross`: `s̲(t) ≤ s(t)`. -/
theorem IsMMSolution.lambertReducedSol_le_s {p : Kinetics} {s c : ℝ → ℝ}
    (h : p.IsMMSolution s c) {tTilde t : ℝ} (htilde : h.tCross ≤ tTilde) (ht : tTilde ≤ t) :
    p.lambertReducedSol 1 tTilde (s tTilde) t ≤ s t := by
  have ht0 : 0 ≤ tTilde := h.tCross_pos.le.trans htilde
  have hs_pos : 0 < s tTilde := h.s_pos ht0
  let y : ℝ → ℝ := p.lambertReducedSol 1 tTilde (s tTilde)
  have hy : p.IsReducedMMSolFrom tTilde (s tTilde) y :=
    p.isReducedMMSolFrom_lambertReducedSol hs_pos tTilde
  let F : ℝ → ℝ → ℝ := fun _ u ↦ -p.vInfty * max u 0 / (max u 0 + p.km)
  exact ODE.ode_comparison_le_of_le (a := tTilde) (b := t)
    (K := p.vInfty / p.km) (F := F) (div_pos p.vInfty_pos p.km_pos).le
    (hy.continuousOn.mono Icc_subset_Ici_self)
    (h.continuousOn_s.mono (fun _ hr ↦ ht0.trans hr.1))
    (fun r hr ↦ hy.hasDerivAt hr.1)
    (fun r hr ↦ h.hasDerivAt_s (ht0.trans_lt hr.1))
    (fun _ _ _ _ hu ↦ by
      simpa only [add_zero] using clampedDrift_oneSided_lip p.km_pos p.vInfty_pos 0 hu)
    (fun r hr ↦ by
      dsimp only [F]; rw [max_eq_left (hy.pos hr.1.le).le, p.reducedDrift_def, add_comm p.km])
    (fun r hr ↦ by
      have hsr_nn : 0 ≤ s r := h.s_nonneg (ht0.trans hr.1.le)
      dsimp only [F]; rw [max_eq_left hsr_nn, add_comm (s r) p.km, ← p.reducedDrift_def]
      exact h.mmDriftS_ge_reducedDrift (htilde.trans hr.1.le))
    (by rw [hy.init]) t ⟨ht, le_rfl⟩

/-- Repaired linear-inequality slow-phase sandwich (`Proposition~\ref{penultimatepropone}`,
`\eqref{sandwich}`): for `t ≥ t̃ ≥ t_cross`, `s̲(t) ≤ s(t) ≤ \overline s(t)`. -/
theorem IsMMSolution.slow_linear_sandwich {p : Kinetics} {s c sBar : ℝ → ℝ}
    (h : p.IsMMSolution s c) {tTilde t : ℝ} (htilde : h.tCross ≤ tTilde)
    (hsBar : p.IsUpperLinearSlowSol tTilde (s tTilde) sBar) (ht : tTilde ≤ t) :
    p.lambertReducedSol 1 tTilde (s tTilde) t ≤ s t ∧ s t ≤ sBar t := by
  refine ⟨h.lambertReducedSol_le_s htilde ht, ?_⟩
  have ht0 : 0 ≤ tTilde := h.tCross_pos.le.trans htilde
  let F : ℝ → ℝ → ℝ := fun _ u ↦ -p.vInfty * max u 0 / (max u 0 + p.km) + p.mmUpperConst
  exact ODE.ode_comparison_le_of_le (a := tTilde) (b := t)
    (K := p.vInfty / p.km) (F := F) (div_pos p.vInfty_pos p.km_pos).le
    (h.continuousOn_s.mono (fun _ hr ↦ ht0.trans hr.1))
    (hsBar.continuousOn.mono Icc_subset_Ici_self)
    (fun r hr ↦ h.hasDerivAt_s (ht0.trans_lt hr.1))
    (fun r hr ↦ hsBar.hasDerivAt hr.1)
    (fun _ _ _ _ hu ↦ clampedDrift_oneSided_lip p.km_pos p.vInfty_pos p.mmUpperConst hu)
    (fun r hr ↦ by
      have hsr_nn : 0 ≤ s r := h.s_nonneg (ht0.trans hr.1.le)
      dsimp only [F]; rw [max_eq_left hsr_nn, ← mmUpperDrift_eq_shifted]
      exact h.mmDriftS_le_mmUpperDrift (htilde.trans hr.1.le))
    (fun r hr ↦ by
      dsimp only [F]; rw [max_eq_left (hsBar.pos hr.1.le).le, ← mmUpperDrift_eq_shifted])
    (by rw [hsBar.init]) t ⟨ht, le_rfl⟩

private lemma upperSlowSol_sub_lambert_le_s0_epsL {p : Kinetics} {s c sBar : ℝ → ℝ}
    (h : p.IsMMSolution s c) (heps : p.epsL ≤ 1) {tTilde t : ℝ} (htilde : h.tCross ≤ tTilde)
    (hst : p.km * p.mmUpperConst / (p.vInfty - p.mmUpperConst) < s tTilde)
    (hsBar : p.IsUpperLinearSlowSol tTilde (s tTilde) sBar) (ht : tTilde ≤ t) :
    sBar t - p.lambertReducedSol 1 tTilde (s tTilde) t ≤ p.s0 * p.epsL := by
  have ht0 : 0 ≤ tTilde := h.tCross_pos.le.trans htilde
  have hbc : p.mmUpperConst < p.vInfty := mmUpperConst_lt_vInfty heps
  have hy_sol : p.IsReducedMMSolFrom tTilde (s tTilde)
      (p.lambertReducedSol 1 tTilde (s tTilde)) :=
    p.isReducedMMSolFrom_lambertReducedSol (h.s_pos ht0) tTilde
  have hsb := slowestlem_b p.km_pos p.mmUpperConst_pos p.vInfty_pos hbc hst
    ((isUpperLinearSlowSol_iff_shifted p tTilde (s tTilde) sBar).mp hsBar)
    ((isReducedMMSolFrom_iff_shifted p tTilde (s tTilde) _).mp hy_sol)
  exact ((hsb.2.2 t ht).1.trans (hsb.2.2 t ht).2).trans
    (upperDiffConst_le_s0_epsL (h.s_nonneg ht0) (h.s_le_s0 ht0))

/-- Unconditional global slow-phase error bound (`Proposition~\ref{penultimatepropone}`,
second inequality of `\eqref{lockup}`): for all `p`, `t̃ ≥ t_cross`, `t ≥ t̃`,
`0 ≤ s(t) - s̲(t) ≤ s₀ ε_L`. -/
theorem IsMMSolution.s_sub_lambertReducedSol_le_s0_epsL {p : Kinetics} {s c : ℝ → ℝ}
    (h : p.IsMMSolution s c) {tTilde t : ℝ} (htilde : h.tCross ≤ tTilde) (ht : tTilde ≤ t) :
    0 ≤ s t - p.lambertReducedSol 1 tTilde (s tTilde) t ∧
      s t - p.lambertReducedSol 1 tTilde (s tTilde) t ≤ p.s0 * p.epsL := by
  have ht0 : 0 ≤ tTilde := h.tCross_pos.le.trans htilde
  have htt : 0 ≤ t := ht0.trans ht
  refine ⟨sub_nonneg.mpr (h.lambertReducedSol_le_s htilde ht), ?_⟩
  by_cases heps : 1 ≤ p.epsL
  · have hs_le : s t ≤ p.s0 := h.s_le_s0 htt
    have hlam_pos := p.lambertReducedSol_pos (h.s_pos ht0) 1 tTilde t
    have hs0_le : p.s0 ≤ p.s0 * p.epsL := le_mul_of_one_le_right p.hs0.le heps
    linarith
  · push Not at heps
    by_cases hst : s tTilde ≤ p.km * p.mmUpperConst / (p.vInfty - p.mmUpperConst)
    · have hs_decr : s t ≤ s tTilde :=
        h.strictAntiOn_s.antitoneOn (mem_Ici.mpr ht0) (mem_Ici.mpr htt) ht
      have hlam_pos := p.lambertReducedSol_pos (h.s_pos ht0) 1 tTilde t
      linarith [upperEq_lt_s0_epsL heps.le]
    · push Not at hst
      obtain ⟨sBar, hsBar, -⟩ := p.existsUnique_upperLinearSlowSol tTilde (h.s_pos ht0)
      have hsand := h.slow_linear_sandwich htilde hsBar ht
      linarith [upperSlowSol_sub_lambert_le_s0_epsL h heps.le htilde hst hsBar ht]

/-- Global upper slow-phase error bound (`Proposition~\ref{penultimatepropone}`, first
inequality of `\eqref{lockup}`): when `ε_L ≤ 1`, for all `t ≥ t̃ ≥ t_cross`,
`\overline s(t) - s(t) ≤ s₀ ε_L`. -/
theorem IsMMSolution.sBar_sub_s_le_s0_epsL {p : Kinetics} {s c sBar : ℝ → ℝ}
    (h : p.IsMMSolution s c) (heps : p.epsL ≤ 1) {tTilde t : ℝ} (htilde : h.tCross ≤ tTilde)
    (hsBar : p.IsUpperLinearSlowSol tTilde (s tTilde) sBar) (ht : tTilde ≤ t) :
    sBar t - s t ≤ p.s0 * p.epsL := by
  have ht0 : 0 ≤ tTilde := h.tCross_pos.le.trans htilde
  have htt : 0 ≤ t := ht0.trans ht
  by_cases hst : s tTilde ≤ p.km * p.mmUpperConst / (p.vInfty - p.mmUpperConst)
  · have hsBar_le := upperSlowSol_le_eq_of_init_le p.km_pos p.mmUpperConst_pos p.vInfty_pos
      (mmUpperConst_lt_vInfty heps) hst
      ((isUpperLinearSlowSol_iff_shifted p tTilde (s tTilde) sBar).mp hsBar) t ht
    have hs_pos : 0 < s t := h.s_pos htt
    linarith [upperEq_lt_s0_epsL heps]
  · push Not at hst
    have hsand := h.slow_linear_sandwich htilde hsBar ht
    linarith [upperSlowSol_sub_lambert_le_s0_epsL h heps htilde hst hsBar ht]

end LinearSlowBounds

/-! ### 4. Isocline-Trapping Slow-Phase Sandwich (`Proposition~\ref{penultimatepropeleven}`) -/

section IsoclineSlowBounds

/-- Positive global forward solution of the repaired upper isocline slow equation
`\dot{\overline s} = -(1 - δ) k₂ e₀ \overline s / (K_M + \overline s)`
(`Proposition~\ref{penultimatepropeleven}`, repaired `\eqref{mmnwest}`) on `[t̃, ∞)` with
`\overline s(t̃) = s̃`. -/
def IsUpperIsoclineSlowSol (p : Kinetics) (delta tTilde sTilde : ℝ) (sBar : ℝ → ℝ) : Prop :=
  sBar tTilde = sTilde ∧
    ∀ t ∈ Ici tTilde,
      0 < sBar t ∧
        HasDerivWithinAt sBar (-(1 - delta) * p.k2 * p.e0 * sBar t / (p.km + sBar t))
          (Ici tTilde) t

theorem isUpperIsoclineSlowSol_def (p : Kinetics) (delta tTilde sTilde : ℝ) (sBar : ℝ → ℝ) :
    p.IsUpperIsoclineSlowSol delta tTilde sTilde sBar =
      (sBar tTilde = sTilde ∧
        ∀ t ∈ Ici tTilde,
          0 < sBar t ∧
            HasDerivWithinAt sBar (-(1 - delta) * p.k2 * p.e0 * sBar t / (p.km + sBar t))
              (Ici tTilde) t) := by
  rfl

section IsUpperIsoclineSlowSolAPI

variable {p : Kinetics} {delta tTilde sTilde : ℝ} {sBar : ℝ → ℝ}

theorem IsUpperIsoclineSlowSol.init (hs : p.IsUpperIsoclineSlowSol delta tTilde sTilde sBar) :
    sBar tTilde = sTilde := hs.1

theorem IsUpperIsoclineSlowSol.pos (hs : p.IsUpperIsoclineSlowSol delta tTilde sTilde sBar)
    {t : ℝ} (ht : tTilde ≤ t) : 0 < sBar t := (hs.2 t ht).1

theorem IsUpperIsoclineSlowSol.hasDerivWithinAt
    (hs : p.IsUpperIsoclineSlowSol delta tTilde sTilde sBar) {t : ℝ} (ht : tTilde ≤ t) :
    HasDerivWithinAt sBar (-(1 - delta) * p.k2 * p.e0 * sBar t / (p.km + sBar t))
      (Ici tTilde) t :=
  (hs.2 t ht).2

theorem IsUpperIsoclineSlowSol.hasDerivAt
    (hs : p.IsUpperIsoclineSlowSol delta tTilde sTilde sBar) {t : ℝ} (ht : tTilde < t) :
    HasDerivAt sBar (-(1 - delta) * p.k2 * p.e0 * sBar t / (p.km + sBar t)) t :=
  (hs.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem IsUpperIsoclineSlowSol.continuousOn
    (hs : p.IsUpperIsoclineSlowSol delta tTilde sTilde sBar) :
    ContinuousOn sBar (Ici tTilde) :=
  fun _ ht ↦ (hs.hasDerivWithinAt ht).continuousWithinAt

private lemma isUpperIsoclineSlowSol_iff_shifted (p : Kinetics) (delta tTilde sTilde : ℝ)
    (sBar : ℝ → ℝ) :
    p.IsUpperIsoclineSlowSol delta tTilde sTilde sBar ↔
      IsShiftedUpperSlowSol p.km 0 ((1 - delta) * p.k2 * p.e0) tTilde sTilde sBar := by
  rw [isUpperIsoclineSlowSol_def, isShiftedUpperSlowSol_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ ?_
  have heq : -(1 - delta) * p.k2 * p.e0 * sBar t / (p.km + sBar t) =
      -((1 - delta) * p.k2 * p.e0) * sBar t / (sBar t + p.km) + 0 := by
    rw [add_zero, add_comm p.km]; ring
  rw [heq]

theorem IsUpperIsoclineSlowSol.eqOn {sBar₁ sBar₂ : ℝ → ℝ}
    (h1 : p.IsUpperIsoclineSlowSol delta tTilde sTilde sBar₁)
    (h2 : p.IsUpperIsoclineSlowSol delta tTilde sTilde sBar₂) :
    EqOn sBar₁ sBar₂ (Ici tTilde) :=
  ((isUpperIsoclineSlowSol_iff_shifted p delta tTilde sTilde sBar₁).mp h1).eqOn p.km_pos
    ((isUpperIsoclineSlowSol_iff_shifted p delta tTilde sTilde sBar₂).mp h2)

end IsUpperIsoclineSlowSolAPI

/-- Explicit Lambert $W$ solution of `IsUpperIsoclineSlowSol`
(`Proposition~\ref{penultimatepropeleven}`(b), `\eqref{Lambertestone}`):
`\overline s(t) = K_M W_0((s̃/K_M) exp(s̃/K_M) exp(-(1 - δ) k₂ e₀ (t - t̃)/K_M))`. -/
theorem isUpperIsoclineSlowSol_lambertReducedSol (p : Kinetics) (delta tTilde : ℝ)
    {sTilde : ℝ} (hs : 0 < sTilde) :
    p.IsUpperIsoclineSlowSol delta tTilde sTilde
      (p.lambertReducedSol (1 - delta) tTilde sTilde) := by
  refine ⟨p.lambertReducedSol_init hs.le (1 - delta) tTilde, fun t _ ↦
    ⟨p.lambertReducedSol_pos hs (1 - delta) tTilde t, ?_⟩⟩
  refine (p.hasDerivAt_lambertReducedSol hs (1 - delta) tTilde t).hasDerivWithinAt.congr_deriv ?_
  ring

private lemma mmDriftS_le_scaledReduced_of_le_isocline {p : Kinetics} {delta sv cv : ℝ}
    (hd0 : 0 ≤ delta) (hd1 : delta ≤ 1) (hsv : 0 ≤ sv) (hcv : cv ≤ p.isocline delta sv) :
    p.mmDriftS sv cv ≤ -(1 - delta) * p.k2 * p.e0 * sv / (p.km + sv) := by
  have hk_nn : 0 ≤ p.k1 * sv + p.km1 := add_nonneg (mul_nonneg p.hk1.le hsv) p.hkm1.le
  have hmm_le : p.mmDriftS sv cv ≤ p.mmDriftS sv (p.isocline delta sv) := by
    rw [p.mmDriftS_def, p.mmDriftS_def]; nlinarith
  have hden_pos : 0 < (1 - delta) * p.k2 + p.km1 + p.k1 * sv := p.isocline_denom_pos hd1 hsv
  have hiso_eq : p.mmDriftS sv (p.isocline delta sv) =
      -((1 - delta) * p.k1 * p.k2 * p.e0 * sv / ((1 - delta) * p.k2 + p.km1 + p.k1 * sv)) := by
    rw [p.mmDriftS_def, p.isocline_def]; field_simp [hden_pos.ne']; ring
  have hden_le : (1 - delta) * p.k2 + p.km1 + p.k1 * sv ≤ p.k2 + p.km1 + p.k1 * sv := by
    nlinarith [p.hk2]
  have hnum_nn : 0 ≤ (1 - delta) * p.k1 * p.k2 * p.e0 * sv :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hd1) p.hk1.le) p.hk2.le)
      p.he0.le) hsv
  have hfrac : (1 - delta) * p.k1 * p.k2 * p.e0 * sv / (p.k2 + p.km1 + p.k1 * sv) ≤
      (1 - delta) * p.k1 * p.k2 * p.e0 * sv / ((1 - delta) * p.k2 + p.km1 + p.k1 * sv) :=
    div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
  have hid : -((1 - delta) * p.k1 * p.k2 * p.e0 * sv / (p.k2 + p.km1 + p.k1 * sv)) =
      -(1 - delta) * p.k2 * p.e0 * sv / (p.km + sv) := by
    rw [p.km_def]; field_simp [p.hk1.ne']; ring
  linarith

/-- Isocline-trapping slow-phase sandwich (`Proposition~\ref{penultimatepropeleven}`,
`\eqref{sandwich2}`): for `δ^* ≤ δ < 1` and `t ≥ t̃ ≥ t_cross`,
`s̲(t) ≤ s(t) ≤ \overline s_δ(t)`. -/
theorem IsMMSolution.slow_isocline_sandwich {p : Kinetics} {s c : ℝ → ℝ}
    (h : p.IsMMSolution s c) {delta tTilde t : ℝ} (hd1 : p.deltaStar ≤ delta)
    (hd2 : delta < 1) (htilde : h.tCross ≤ tTilde) (ht : tTilde ≤ t) :
    p.lambertReducedSol 1 tTilde (s tTilde) t ≤ s t ∧
      s t ≤ p.lambertReducedSol (1 - delta) tTilde (s tTilde) t := by
  refine ⟨h.lambertReducedSol_le_s htilde ht, ?_⟩
  have ht0 : 0 ≤ tTilde := h.tCross_pos.le.trans htilde
  have hs_pos : 0 < s tTilde := h.s_pos ht0
  have hd0 : 0 ≤ delta := p.deltaStar_pos.le.trans hd1
  let z : ℝ → ℝ := p.lambertReducedSol (1 - delta) tTilde (s tTilde)
  have hz : p.IsUpperIsoclineSlowSol delta tTilde (s tTilde) z :=
    p.isUpperIsoclineSlowSol_lambertReducedSol delta tTilde hs_pos
  let c' : ℝ := (1 - delta) * p.k2 * p.e0
  have hc'_pos : 0 < c' := mul_pos (mul_pos (sub_pos.mpr hd2) p.hk2) p.he0
  let F : ℝ → ℝ → ℝ := fun _ u ↦ -c' * max u 0 / (max u 0 + p.km)
  exact ODE.ode_comparison_le_of_le (a := tTilde) (b := t) (K := c' / p.km) (F := F)
    (div_pos hc'_pos p.km_pos).le
    (h.continuousOn_s.mono (fun _ hr ↦ ht0.trans hr.1))
    (hz.continuousOn.mono Icc_subset_Ici_self)
    (fun r hr ↦ h.hasDerivAt_s (ht0.trans_lt hr.1))
    (fun r hr ↦ hz.hasDerivAt hr.1)
    (fun _ _ _ _ hu ↦ by
      simpa only [add_zero] using clampedDrift_oneSided_lip p.km_pos hc'_pos 0 hu)
    (fun r hr ↦ by
      have hsr_nn : 0 ≤ s r := h.s_nonneg (ht0.trans hr.1.le)
      have hle := mmDriftS_le_scaledReduced_of_le_isocline hd0 hd2.le hsr_nn
        (h.c_le_isocline_of_tCross_le hd1 hd2.le (htilde.trans hr.1.le))
      dsimp only [F, c']
      rw [max_eq_left hsr_nn]
      calc p.mmDriftS (s r) (c r) ≤ -(1 - delta) * p.k2 * p.e0 * s r / (p.km + s r) := hle
        _ = -((1 - delta) * p.k2 * p.e0) * s r / (s r + p.km) := by
              rw [add_comm p.km]; ring)
    (fun r hr ↦ by
      dsimp only [F, c']
      rw [max_eq_left (hz.pos hr.1.le).le]
      exact le_of_eq (by rw [add_comm p.km]; ring))
    (by rw [hz.init]) t ⟨ht, le_rfl⟩

end IsoclineSlowBounds

/-! ### 5. Explicit Lambert $W$ Difference Bounds (`Lemma~\ref{slowlamestlem}`) -/

section LambertEstimates

/-- Explicit Lambert $W$ difference estimates (`Lemma~\ref{slowlamestlem}`, `\eqref{lwestimates}`):
for `s̃ > 0`, `δ ≥ 0`, and `t ≥ t̃`, with `A = (s̃/K_M) exp(s̃/K_M)` and `T = k₂ e₀ (t - t̃)/K_M`:
`s̄_δ(t) - s̲(t) ≤ K_M log(1 + W_0(A e^{-T}) (e^{δ T} - 1)) ≤ K_M W_0(A e^{-T}) (e^{δ T} - 1)` and
`s̄_δ(t) - s̲(t) ≤ K_M log(1 + A e^{-T} (e^{δ T} - 1)) ≤ K_M A e^{-T} (e^{δ T} - 1)`. -/
theorem slowlamestlem (p : Kinetics) {delta tTilde sTilde t : ℝ}
    (hs : 0 < sTilde) (hd0 : 0 ≤ delta) (ht : tTilde ≤ t) :
    let A := (sTilde / p.km) * Real.exp (sTilde / p.km)
    let T := p.k2 * p.e0 * (t - tTilde) / p.km
    let diff := p.lambertReducedSol (1 - delta) tTilde sTilde t -
      p.lambertReducedSol 1 tTilde sTilde t
    diff ≤ p.km * Real.log (1 + Real.lambertW (A * Real.exp (-T)) * (Real.exp (delta * T) - 1)) ∧
    p.km * Real.log (1 + Real.lambertW (A * Real.exp (-T)) * (Real.exp (delta * T) - 1)) ≤
      p.km * Real.lambertW (A * Real.exp (-T)) * (Real.exp (delta * T) - 1) ∧
    diff ≤ p.km * Real.log (1 + A * Real.exp (-T) * (Real.exp (delta * T) - 1)) ∧
    p.km * Real.log (1 + A * Real.exp (-T) * (Real.exp (delta * T) - 1)) ≤
      p.km * A * Real.exp (-T) * (Real.exp (delta * T) - 1) := by
  intro A T diff
  have hA_pos : 0 < A := mul_pos (div_pos hs p.km_pos) (Real.exp_pos _)
  have hT_nn : 0 ≤ T :=
    div_nonneg (mul_nonneg (mul_nonneg p.hk2.le p.he0.le) (sub_nonneg.mpr ht)) p.km_pos.le
  let α : ℝ := A * Real.exp (-T)
  let β : ℝ := α * Real.exp (delta * T)
  have hα_pos : 0 < α := mul_pos hA_pos (Real.exp_pos _)
  have hneg_lt : -Real.exp (-1) < α := lt_trans (neg_lt_zero.mpr (Real.exp_pos _)) hα_pos
  have hexp_ge : 1 ≤ Real.exp (delta * T) := Real.one_le_exp (mul_nonneg hd0 hT_nn)
  have hαβ : α ≤ β := le_mul_of_one_le_right hα_pos.le hexp_ge
  have hsUnder_eq : p.lambertReducedSol 1 tTilde sTilde t = p.km * Real.lambertW α := by
    rw [p.lambertReducedSol_def, one_mul]
  have hsBar_eq : p.lambertReducedSol (1 - delta) tTilde sTilde t = p.km * Real.lambertW β := by
    rw [p.lambertReducedSol_def]
    have hexp_eq : Real.exp (-((1 - delta) * p.k2 * p.e0 * (t - tTilde) / p.km)) =
        Real.exp (-T) * Real.exp (delta * T) := by
      rw [← Real.exp_add]; congr 1; dsimp only [T]; ring
    rw [hexp_eq]; congr 2; dsimp only [β, α, A]; ring
  let c0 : ℝ := Real.exp (Real.lambertW α)
  have hc0_pos : 0 < c0 := Real.exp_pos _
  let f : ℝ → ℝ := fun x ↦ Real.log (x + c0) - Real.lambertW x
  have hf_deriv : ∀ x ∈ Ici α,
      HasDerivAt f ((x + c0)⁻¹ - (x + Real.exp (Real.lambertW x))⁻¹) x := by
    intro x hx
    have hx_pos : 0 < x := hα_pos.trans_le hx
    have hx_neg : -Real.exp (-1) < x := lt_trans (neg_lt_zero.mpr (Real.exp_pos _)) hx_pos
    have hsum_pos : 0 < x + c0 := add_pos hx_pos hc0_pos
    have hd1 : HasDerivAt (fun u ↦ Real.log (u + c0)) (x + c0)⁻¹ x := by
      simpa only [one_div] using ((hasDerivAt_id' x).add_const c0).log hsum_pos.ne'
    have hd2 := Real.hasDerivAt_lambertW hx_neg
    have hW_pos : 0 < Real.lambertW x := Real.lambertW_pos hx_pos
    have hW_mul : Real.lambertW x * Real.exp (Real.lambertW x) = x :=
      Real.lambertW_mul_exp hx_neg.le
    have hd2_eq : Real.exp (-Real.lambertW x) / (1 + Real.lambertW x) =
        (x + Real.exp (Real.lambertW x))⁻¹ := by
      rw [Real.exp_neg, div_eq_mul_inv, ← mul_inv, mul_comm, inv_inj, add_mul, one_mul,
        hW_mul, add_comm]
    exact (hd1.fun_sub hd2).congr_deriv (by rw [hd2_eq])
  have hf_mono : MonotoneOn f (Ici α) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici α)
      (fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hx_mem : α ≤ x := (interior_subset hx : x ∈ Ici α)
    have hx_pos : 0 < x := hα_pos.trans_le hx_mem
    have hx_neg : -Real.exp (-1) < x := lt_trans (neg_lt_zero.mpr (Real.exp_pos _)) hx_pos
    rw [(hf_deriv x hx_mem).deriv]
    have hexp_le : c0 ≤ Real.exp (Real.lambertW x) :=
      Real.exp_le_exp.mpr (Real.lambertW_monoOn hneg_lt.le hx_neg.le hx_mem)
    exact sub_nonneg.mpr (inv_anti₀ (add_pos hx_pos hc0_pos) (by linarith))
  have hf_le : f α ≤ f β := hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hαβ) hαβ
  have hW_diff_le : Real.lambertW β - Real.lambertW α ≤ Real.log ((β + c0) / (α + c0)) := by
    rw [Real.log_div (add_pos (hα_pos.trans_le hαβ) hc0_pos).ne' (add_pos hα_pos hc0_pos).ne']
    dsimp only [f] at hf_le; linarith
  have hWα_pos : 0 < Real.lambertW α := Real.lambertW_pos hα_pos
  have hWα_mul : Real.lambertW α * c0 = α := Real.lambertW_mul_exp hneg_lt.le
  have hratio_le : (β + c0) / (α + c0) ≤ 1 + Real.lambertW α * (Real.exp (delta * T) - 1) := by
    have hid : (β + c0) / (α + c0) =
        1 + (Real.lambertW α * (Real.exp (delta * T) - 1)) / (1 + Real.lambertW α) := by
      have hαc0 : α + c0 = (1 + Real.lambertW α) * c0 := by
        calc α + c0 = Real.lambertW α * c0 + c0 := by rw [hWα_mul]
          _ = (1 + Real.lambertW α) * c0 := by ring
      have hβc0 : β + c0 = (1 + Real.lambertW α * Real.exp (delta * T)) * c0 := by
        dsimp only [β]
        calc α * Real.exp (delta * T) + c0
            = Real.lambertW α * c0 * Real.exp (delta * T) + c0 := by rw [hWα_mul]
          _ = (1 + Real.lambertW α * Real.exp (delta * T)) * c0 := by ring
      rw [hαc0, hβc0]
      field_simp [hc0_pos.ne', (by linarith : 1 + Real.lambertW α ≠ 0)]
      ring
    rw [hid]
    have hnum_nn : 0 ≤ Real.lambertW α * (Real.exp (delta * T) - 1) :=
      mul_nonneg hWα_pos.le (sub_nonneg.mpr hexp_ge)
    linarith [div_le_self hnum_nn (by linarith : 1 ≤ 1 + Real.lambertW α)]
  have hratio_pos : 0 < (β + c0) / (α + c0) :=
    div_pos (add_pos (hα_pos.trans_le hαβ) hc0_pos) (add_pos hα_pos hc0_pos)
  have hlog_step : Real.lambertW β - Real.lambertW α ≤
      Real.log (1 + Real.lambertW α * (Real.exp (delta * T) - 1)) :=
    hW_diff_le.trans (Real.log_le_log hratio_pos hratio_le)
  have hineq1 : diff ≤ p.km * Real.log (1 + Real.lambertW α * (Real.exp (delta * T) - 1)) := by
    dsimp only [diff]; rw [hsBar_eq, hsUnder_eq, ← mul_sub]
    exact mul_le_mul_of_nonneg_left hlog_step p.km_pos.le
  have hlog_add_one : ∀ u : ℝ, 0 ≤ u → Real.log (1 + u) ≤ u := fun u hu ↦ by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
  have hW_nn : 0 ≤ Real.lambertW α * (Real.exp (delta * T) - 1) :=
    mul_nonneg hWα_pos.le (sub_nonneg.mpr hexp_ge)
  have hineq2 : p.km * Real.log (1 + Real.lambertW α * (Real.exp (delta * T) - 1)) ≤
      p.km * Real.lambertW α * (Real.exp (delta * T) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left (hlog_add_one _ hW_nn) p.km_pos.le
    linarith [show p.km * (Real.lambertW α * (Real.exp (delta * T) - 1)) =
      p.km * Real.lambertW α * (Real.exp (delta * T) - 1) by ring]
  have harg_le : 1 + Real.lambertW α * (Real.exp (delta * T) - 1) ≤
      1 + α * (Real.exp (delta * T) - 1) := by
    have hW_self : Real.lambertW α ≤ α := Real.lambertW_le_self hα_pos.le
    nlinarith [sub_nonneg.mpr hexp_ge]
  have hineq3 : diff ≤ p.km * Real.log (1 + α * (Real.exp (delta * T) - 1)) :=
    hineq1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) harg_le) p.km_pos.le)
  have hineq4 : p.km * Real.log (1 + α * (Real.exp (delta * T) - 1)) ≤
      p.km * α * (Real.exp (delta * T) - 1) := by
    have hA_nn : 0 ≤ α * (Real.exp (delta * T) - 1) :=
      mul_nonneg hα_pos.le (sub_nonneg.mpr hexp_ge)
    have hmul := mul_le_mul_of_nonneg_left (hlog_add_one _ hA_nn) p.km_pos.le
    linarith [show p.km * (α * (Real.exp (delta * T) - 1)) =
      p.km * α * (Real.exp (delta * T) - 1) by ring]
  refine ⟨hineq1, hineq2, hineq3, ?_⟩
  simpa only [α, mul_assoc] using hineq4

end LambertEstimates

/-! ### 6. Global Lambert $W$ Error Bound (`Proposition~\ref{penultimateproptwelve}`) -/

section LambertGlobalError

private lemma exp_neg_mul_exp_sub_one_le {delta : ℝ} (hd0 : 0 < delta) (hd1 : delta < 1) (T : ℝ) :
    Real.exp (-T) * (Real.exp (delta * T) - 1) ≤ Real.exp (-1) * (delta / (1 - delta)) := by
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-(1 - delta) * τ) - Real.exp (-τ)
  have hg_eq : ∀ τ, Real.exp (-τ) * (Real.exp (delta * τ) - 1) = g τ := fun τ ↦ by
    dsimp only [g]; rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  let TStar : ℝ := -Real.log (1 - delta) / delta
  have h1d_pos : 0 < 1 - delta := sub_pos.mpr hd1
  have hTStar_ge_one : 1 ≤ TStar := by
    have hlog := Real.log_le_sub_one_of_pos h1d_pos
    exact (one_le_div hd0).mpr (by linarith)
  have hdelta_TStar : delta * TStar = -Real.log (1 - delta) := by
    dsimp only [TStar]; field_simp [hd0.ne']
  have hg_deriv : ∀ τ,
      HasDerivAt g (Real.exp (-τ) * (1 - (1 - delta) * Real.exp (delta * τ))) τ := fun τ ↦ by
    have hd1' : HasDerivAt (fun u ↦ Real.exp (-(1 - delta) * u))
        (Real.exp (-(1 - delta) * τ) * -(1 - delta)) τ :=
      (((hasDerivAt_id' τ).const_mul (-(1 - delta))).congr_deriv (mul_one _)).exp
    have hd2' : HasDerivAt (fun u ↦ Real.exp (-u)) (Real.exp (-τ) * (-1)) τ :=
      ((hasDerivAt_id' τ).neg).exp
    refine (hd1'.fun_sub hd2').congr_deriv ?_
    have hexp : Real.exp (-(1 - delta) * τ) = Real.exp (-τ) * Real.exp (delta * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hg_mono : MonotoneOn g (Iic TStar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic TStar)
      (fun τ _ ↦ (hg_deriv τ).continuousAt.continuousWithinAt)
      (fun τ _ ↦ (hg_deriv τ).differentiableAt.differentiableWithinAt) fun τ hτ ↦ ?_
    have hτ_le : τ ≤ TStar := interior_subset hτ
    rw [(hg_deriv τ).deriv]
    have hexp_le : Real.exp (delta * τ) ≤ (1 - delta)⁻¹ := by
      calc Real.exp (delta * τ) ≤ Real.exp (-Real.log (1 - delta)) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ = (1 - delta)⁻¹ := by rw [Real.exp_neg, Real.exp_log h1d_pos]
    have hprod_le : (1 - delta) * Real.exp (delta * τ) ≤ 1 := by
      calc (1 - delta) * Real.exp (delta * τ) ≤ (1 - delta) * (1 - delta)⁻¹ :=
            mul_le_mul_of_nonneg_left hexp_le h1d_pos.le
        _ = 1 := mul_inv_cancel₀ h1d_pos.ne'
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hprod_le)
  have hg_anti : AntitoneOn g (Ici TStar) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici TStar)
      (fun τ _ ↦ (hg_deriv τ).continuousAt.continuousWithinAt)
      (fun τ _ ↦ (hg_deriv τ).differentiableAt.differentiableWithinAt) fun τ hτ ↦ ?_
    have hτ_ge : TStar ≤ τ := interior_subset hτ
    rw [(hg_deriv τ).deriv]
    have hexp_ge : (1 - delta)⁻¹ ≤ Real.exp (delta * τ) := by
      calc (1 - delta)⁻¹ = Real.exp (-Real.log (1 - delta)) := by
            rw [Real.exp_neg, Real.exp_log h1d_pos]
        _ ≤ Real.exp (delta * τ) := Real.exp_le_exp.mpr (by nlinarith)
    have hprod_ge : 1 ≤ (1 - delta) * Real.exp (delta * τ) := by
      calc (1 : ℝ) = (1 - delta) * (1 - delta)⁻¹ := (mul_inv_cancel₀ h1d_pos.ne').symm
        _ ≤ (1 - delta) * Real.exp (delta * τ) := mul_le_mul_of_nonneg_left hexp_ge h1d_pos.le
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hprod_ge)
  have hg_le_TStar : g T ≤ g TStar := by
    rcases le_total T TStar with hle | hge
    · exact hg_mono (mem_Iic.mpr hle) (mem_Iic.mpr le_rfl) hle
    · exact hg_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hge) hge
  have hg_TStar_le : g TStar ≤ Real.exp (-1) * (delta / (1 - delta)) := by
    rw [← hg_eq TStar, hdelta_TStar]
    have hexp_eq : Real.exp (-Real.log (1 - delta)) - 1 = delta / (1 - delta) := by
      rw [Real.exp_neg, Real.exp_log h1d_pos]
      field_simp [h1d_pos.ne']; ring
    rw [hexp_eq]
    have hexp_le : Real.exp (-TStar) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul_of_nonneg_right hexp_le (div_nonneg hd0.le h1d_pos.le)
  exact (hg_eq T).symm ▸ hg_le_TStar.trans hg_TStar_le

/-- Global Lambert $W$ slow-phase error bound (`Proposition~\ref{penultimateproptwelve}`,
`\eqref{epslwdef}`): for `δ^* ≤ δ < 1` and `t ≥ t̃ ≥ t_cross`,
`0 ≤ s(t) - s̲(t) ≤ s̄_δ(t) - s̲(t) ≤ s₀ exp(s₀/K_M - 1) δ / (1 - δ)`. -/
theorem IsMMSolution.slow_lambert_error_of_delta {p : Kinetics} {s c : ℝ → ℝ}
    (h : p.IsMMSolution s c) {delta tTilde t : ℝ} (hd1 : p.deltaStar ≤ delta)
    (hd2 : delta < 1) (htilde : h.tCross ≤ tTilde) (ht : tTilde ≤ t) :
    0 ≤ s t - p.lambertReducedSol 1 tTilde (s tTilde) t ∧
      s t - p.lambertReducedSol 1 tTilde (s tTilde) t ≤
        p.lambertReducedSol (1 - delta) tTilde (s tTilde) t -
          p.lambertReducedSol 1 tTilde (s tTilde) t ∧
      p.lambertReducedSol (1 - delta) tTilde (s tTilde) t -
          p.lambertReducedSol 1 tTilde (s tTilde) t ≤
        p.s0 * Real.exp (p.s0 / p.km - 1) * (delta / (1 - delta)) := by
  have hsand := h.slow_isocline_sandwich hd1 hd2 htilde ht
  refine ⟨sub_nonneg.mpr hsand.1, sub_le_sub_right hsand.2 _, ?_⟩
  have ht0 : 0 ≤ tTilde := h.tCross_pos.le.trans htilde
  have hs_pos : 0 < s tTilde := h.s_pos ht0
  have hs_le : s tTilde ≤ p.s0 := h.s_le_s0 ht0
  have hd0 : 0 < delta := p.deltaStar_pos.trans_le hd1
  have hlam := p.slowlamestlem hs_pos hd0.le ht
  have hdiff_le := hlam.2.2.1.trans hlam.2.2.2
  have hkmA : p.km * ((s tTilde / p.km) * Real.exp (s tTilde / p.km)) =
      s tTilde * Real.exp (s tTilde / p.km) := by field_simp [p.km_pos.ne']
  have hexp_bd := exp_neg_mul_exp_sub_one_le hd0 hd2 (p.k2 * p.e0 * (t - tTilde) / p.km)
  have hsExp_le : s tTilde * Real.exp (s tTilde / p.km) ≤ p.s0 * Real.exp (p.s0 / p.km) :=
    mul_le_mul hs_le (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hs_le p.km_pos.le))
      (Real.exp_pos _).le p.hs0.le
  have hpre_nn : 0 ≤ s tTilde * Real.exp (s tTilde / p.km) :=
    mul_nonneg hs_pos.le (Real.exp_pos _).le
  have hmul_nn : 0 ≤ Real.exp (-1) * (delta / (1 - delta)) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg hd0.le (sub_pos.mpr hd2).le)
  calc p.lambertReducedSol (1 - delta) tTilde (s tTilde) t -
        p.lambertReducedSol 1 tTilde (s tTilde) t
      ≤ s tTilde * Real.exp (s tTilde / p.km) *
          (Real.exp (-(p.k2 * p.e0 * (t - tTilde) / p.km)) *
            (Real.exp (delta * (p.k2 * p.e0 * (t - tTilde) / p.km)) - 1)) := by
          rw [hkmA] at hdiff_le
          linarith [show s tTilde * Real.exp (s tTilde / p.km) *
            Real.exp (-(p.k2 * p.e0 * (t - tTilde) / p.km)) *
            (Real.exp (delta * (p.k2 * p.e0 * (t - tTilde) / p.km)) - 1) =
            s tTilde * Real.exp (s tTilde / p.km) *
            (Real.exp (-(p.k2 * p.e0 * (t - tTilde) / p.km)) *
            (Real.exp (delta * (p.k2 * p.e0 * (t - tTilde) / p.km)) - 1)) by ring]
    _ ≤ s tTilde * Real.exp (s tTilde / p.km) * (Real.exp (-1) * (delta / (1 - delta))) :=
          mul_le_mul_of_nonneg_left hexp_bd hpre_nn
    _ ≤ p.s0 * Real.exp (p.s0 / p.km) * (Real.exp (-1) * (delta / (1 - delta))) :=
          mul_le_mul_of_nonneg_right hsExp_le hmul_nn
    _ = p.s0 * Real.exp (p.s0 / p.km - 1) * (delta / (1 - delta)) := by
          rw [← mul_assoc, mul_assoc p.s0 (Real.exp (p.s0 / p.km)) (Real.exp (-1)),
            ← Real.exp_add]
          ring_nf

/-- Sharp `ε_W` global slow-phase error bound (`Proposition~\ref{penultimateproptwelve}`,
`\eqref{epslwdef}` at `δ = δ^*`): for `t ≥ t̃ ≥ t_cross`,
`0 ≤ s(t) - s̲(t) ≤ s̄_{δ^*}(t) - s̲(t) ≤ s₀ ε_W`. -/
theorem IsMMSolution.s_sub_lambertReducedSol_le_s0_epsW {p : Kinetics} {s c : ℝ → ℝ}
    (h : p.IsMMSolution s c) {tTilde t : ℝ} (htilde : h.tCross ≤ tTilde) (ht : tTilde ≤ t) :
    0 ≤ s t - p.lambertReducedSol 1 tTilde (s tTilde) t ∧
      s t - p.lambertReducedSol 1 tTilde (s tTilde) t ≤
        p.lambertReducedSol (1 - p.deltaStar) tTilde (s tTilde) t -
          p.lambertReducedSol 1 tTilde (s tTilde) t ∧
      p.lambertReducedSol (1 - p.deltaStar) tTilde (s tTilde) t -
          p.lambertReducedSol 1 tTilde (s tTilde) t ≤
        p.s0 * p.epsW := by
  have hbd := h.slow_lambert_error_of_delta le_rfl p.deltaStar_lt_one htilde ht
  rw [mul_assoc, ← p.epsW_def] at hbd
  exact hbd

/-- Explicit Reich--Selkov upper bound on `ε_W` (`Remark` following
`Proposition~\ref{penultimateproptwelve}`): whenever `ε_{RS} ≤ 0.1`,
`ε_W ≤ (5 / 4) exp(s₀ / K_M - 1) ε_{RS}`. -/
theorem epsW_le_five_fourths_epsRS (p : Kinetics) (hrs : p.epsRS ≤ 1 / 10) :
    p.epsW ≤ (5 / 4 : ℝ) * Real.exp (p.s0 / p.km - 1) * p.epsRS := by
  have hds := p.deltaStar_le_ten_ninths_epsRS hrs
  have hdelta_le : p.deltaStar ≤ (10 / 9 : ℝ) * p.epsRS := hds.1.trans hds.2
  have hdelta_le_1_9 : p.deltaStar ≤ 1 / 9 := by linarith
  have h1d_ge : (8 / 9 : ℝ) ≤ 1 - p.deltaStar := by linarith
  have hdiv : p.deltaStar / (1 - p.deltaStar) ≤ (5 / 4 : ℝ) * p.epsRS := by
    calc p.deltaStar / (1 - p.deltaStar)
        ≤ ((10 / 9 : ℝ) * p.epsRS) / (8 / 9 : ℝ) :=
            div_le_div₀ (by positivity [p.epsRS_pos]) hdelta_le (by norm_num) h1d_ge
      _ = (5 / 4 : ℝ) * p.epsRS := by ring
  rw [p.epsW_def]
  have hmul := mul_le_mul_of_nonneg_left hdiv (Real.exp_pos (p.s0 / p.km - 1)).le
  linarith [show Real.exp (p.s0 / p.km - 1) * ((5 / 4 : ℝ) * p.epsRS) =
    (5 / 4 : ℝ) * Real.exp (p.s0 / p.km - 1) * p.epsRS by ring]

end LambertGlobalError

end Kinetics

end Papers.arxiv_2305_12602
