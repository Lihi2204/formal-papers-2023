module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Halic, "A study of the One-Dimensional Heat-Conduction Equation with Radiation",
arXiv:2311.04065, https://arxiv.org/abs/2311.04065. Original paper copyright (c) 2023 Mihai Halic,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Exact Solution and Calculus of the One-Parameter Deformed Radiation ODE

This module formalizes the explicit solution, boundary conditions, monotonicity, derivatives,
hyperbolic-tangent specialization, and residue-scaling identity for the one-parameter deformed
ordinary differential equation used to construct upper and lower envelopes for the stationary
one-dimensional heat-conduction equation with radiation.

For parameters $t_B > 0$, $\varepsilon > 0$, $C > 0$, and $\varepsilon C < T^{3/2}$, setting
$E(x) = \exp(3\sqrt{2}\, t_B C (1 - x))$, the auxiliary profile
$$
  z(x) = \frac{C\bigl(T^{3/2}(1 + \varepsilon E(x)) + \varepsilon C (E(x) - 1)\bigr)}
              {T^{3/2}(E(x) - 1) + C(E(x) + \varepsilon)}
$$
and its $(2/3)$-power $y(x) = z(x)^{2/3}$ satisfy on $(-\infty, 1]$:
- $y(1) = T$ and $\varepsilon C < z(x) \le T^{3/2}$, hence $0 < y(x) \le T$;
- $\frac{z(x) - \varepsilon C}{z(x) + C} = \frac{T^{3/2} - \varepsilon C}{T^{3/2} + C}
  \exp(-3\sqrt{2}\, t_B C (1 - x))$;
- $y'(x) = \sqrt{2}\,\frac{2 t_B}{1 + \varepsilon}
  \bigl(y(x)^{5/2} + (1 - \varepsilon) C y(x) - \varepsilon C^2 y(x)^{-1/2}\bigr)$;
- $y''(x) = \frac{4 t_B^2}{(1 + \varepsilon)^2}
  \bigl(5 y(x)^4 + 7(1 - \varepsilon) C y(x)^{5/2}
    - 2(4\varepsilon - 1 - \varepsilon^2) C^2 y(x)
    - \varepsilon(1 - \varepsilon) C^3 y(x)^{-1/2} - \varepsilon^2 C^4 y(x)^{-2}\bigr)$.

The parameter hypotheses $0 < \varepsilon$, $0 < C$, and $\varepsilon C < T^{3/2}$ cover both
regimes $0 < \varepsilon < 1$ with $C < \varepsilon^{-1}$ and $\varepsilon \ge 1$ with
$C < \varepsilon^{-1}$ whenever $1 < T$.

## Main declarations

* `Papers.arxiv_2311_04065.zDeformed`, `Papers.arxiv_2311_04065.yDeformed` — the auxiliary
  rational-exponential profile $z(x)$ and deformed ODE solution $y(x) = z(x)^{2/3}$.
* `Papers.arxiv_2311_04065.zDeformed_at_one`, `Papers.arxiv_2311_04065.yDeformed_at_one` —
  right-endpoint values $z(1) = T^{3/2}$ and $y(1) = T$.
* `Papers.arxiv_2311_04065.zDeformed_gt`, `Papers.arxiv_2311_04065.zDeformed_pos`,
  `Papers.arxiv_2311_04065.zDeformed_le`, `Papers.arxiv_2311_04065.yDeformed_pos`,
  `Papers.arxiv_2311_04065.yDeformed_le`,
  `Papers.arxiv_2311_04065.yDeformed_rpow_three_halves` — sharp range bounds on $(-\infty, 1]$.
* `Papers.arxiv_2311_04065.zDeformed_ratio` — Möbius-exponential separation-of-variables identity.
* `Papers.arxiv_2311_04065.yDeformed_at_zero_eq_one_iff`,
  `Papers.arxiv_2311_04065.yDeformed_at_zero_le_one_iff`,
  `Papers.arxiv_2311_04065.one_le_yDeformed_at_zero_iff` — exact characterizations of the
  left-endpoint relations $y(0) = 1$, $y(0) \le 1$, and $1 \le y(0)$.
* `Papers.arxiv_2311_04065.yDeformed_at_zero_ne_one_of_z1_eq_T`,
  `Papers.arxiv_2311_04065.exists_tB_pos_z1_eq_T` — counterexample witness showing that setting
  $z_1 = T$ instead of $z_1 = T^{3/2}$ in the transcendental boundary condition yields
  $y(0) > 1$ at $T = 4, \varepsilon = 1/2, C = 1$.
* `Papers.arxiv_2311_04065.deformedSlope`, `Papers.arxiv_2311_04065.deformedAccel` — right-hand
  side slope and second-derivative polynomials in fractional powers of $y$.
* `Papers.arxiv_2311_04065.deformedSlope_pos`,
  `Papers.arxiv_2311_04065.continuousOn_deformedSlope`,
  `Papers.arxiv_2311_04065.hasDerivAt_zDeformed`,
  `Papers.arxiv_2311_04065.hasDerivAt_yDeformed`,
  `Papers.arxiv_2311_04065.deriv_yDeformed`,
  `Papers.arxiv_2311_04065.hasDerivAt_deformedSlope_sq`,
  `Papers.arxiv_2311_04065.hasDerivAt_deriv_yDeformed`,
  `Papers.arxiv_2311_04065.deriv_deriv_yDeformed`,
  `Papers.arxiv_2311_04065.continuousOn_yDeformed`,
  `Papers.arxiv_2311_04065.strictMonoOn_yDeformed` — first- and second-order ODE identities,
  continuity, and strict monotonicity on $(-\infty, 1]$.
* `Papers.arxiv_2311_04065.yDeformed_one_one_eq_tanh` — specialization at $C = 1, \varepsilon = 1$
  in terms of `Real.tanh` and `Real.artanh`.
* `Papers.arxiv_2311_04065.deformedAccel_sub_five_mul` — exact residue-scaling identity for
  $y'' - 5 B^2 (y^4 - 1)$ under $t_B = B / q$.

## Source correspondence

* `\label{prop:ode}`, `\label{eq:ODE}` (`heat-arxiv.tex`, lines 503–518, `arXiv:2311.04065v1`) —
  `Papers.arxiv_2311_04065.yDeformed`, `Papers.arxiv_2311_04065.yDeformed_at_one`,
  `Papers.arxiv_2311_04065.hasDerivAt_yDeformed`,
  `Papers.arxiv_2311_04065.yDeformed_at_zero_eq_one_iff`.
* `\label{lm:tBp}` (`heat-arxiv.tex`, lines 686–701) —
  `Papers.arxiv_2311_04065.yDeformed_one_one_eq_tanh`.
* `\label{eq:z-ee}`, `\label{eq:odee2}` (`heat-arxiv.tex`,
  lines 998–1040) — `Papers.arxiv_2311_04065.zDeformed_ratio`,
  `Papers.arxiv_2311_04065.yDeformed_at_zero_eq_one_iff`,
  `Papers.arxiv_2311_04065.hasDerivAt_yDeformed`,
  `Papers.arxiv_2311_04065.hasDerivAt_deriv_yDeformed`,
  `Papers.arxiv_2311_04065.deformedAccel_sub_five_mul`.

## Formalization Notes

* Statement discrepancy at `\label{prop:ode}` (`heat-arxiv.tex`, line 517, `arXiv:2311.04065v1`):
  the final sentence states that $y(0) = 1$ holds when the transcendental equation
  `\label{eq:zetac}` is satisfied with $z_1 = T$, whereas `\label{eq:C-ee}` (line 1005) uses the
  genuine right-endpoint value $z_1 = z(1) = T^{3/2}$. Because $T^{3/2} \ne T$ for $T > 1$,
  setting $z_1 = T$ yields $y(0) > 1$, as witnessed at $T = 4, \varepsilon = 1/2, C = 1$ in
  `Papers.arxiv_2311_04065.exists_tB_pos_z1_eq_T` and
  `Papers.arxiv_2311_04065.yDeformed_at_zero_ne_one_of_z1_eq_T`. The sharp condition with
  $T^{3/2}$ is proved in `Papers.arxiv_2311_04065.yDeformed_at_zero_eq_one_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2311_04065

/-! ### Definitions of the Deformed Profile and ODE Right-Hand Sides -/

/-- Auxiliary rational-exponential profile $z(x) = y(x)^{3/2}$ solving the separated deformed
Riccati equation with $z(1) = T^{3/2}$. -/
noncomputable def zDeformed (tB C ε T x : ℝ) : ℝ :=
  let E := Real.exp (3 * Real.sqrt 2 * tB * C * (1 - x))
  C * (T ^ ((3 : ℝ) / 2) * (1 + ε * E) + ε * C * (E - 1)) /
    (T ^ ((3 : ℝ) / 2) * (E - 1) + C * (E + ε))

/-- Unfolding identity for `zDeformed`. -/
theorem zDeformed_def (tB C ε T x : ℝ) :
    zDeformed tB C ε T x =
      C * (T ^ ((3 : ℝ) / 2) * (1 + ε * Real.exp (3 * Real.sqrt 2 * tB * C * (1 - x))) +
          ε * C * (Real.exp (3 * Real.sqrt 2 * tB * C * (1 - x)) - 1)) /
        (T ^ ((3 : ℝ) / 2) * (Real.exp (3 * Real.sqrt 2 * tB * C * (1 - x)) - 1) +
          C * (Real.exp (3 * Real.sqrt 2 * tB * C * (1 - x)) + ε)) :=
  rfl

/-- Explicit solution $y(x) = z(x)^{2/3}$ of the one-parameter deformed radiation ODE with initial
condition $y(1) = T$. -/
noncomputable def yDeformed (tB C ε T x : ℝ) : ℝ := (zDeformed tB C ε T x) ^ ((2 : ℝ) / 3)

/-- Unfolding identity for `yDeformed`. -/
theorem yDeformed_def (tB C ε T x : ℝ) :
    yDeformed tB C ε T x = (zDeformed tB C ε T x) ^ ((2 : ℝ) / 3) :=
  rfl

/-- Normalized first-order slope function $G(y)$ in $y' / \sqrt{2} = G(y)$ for the deformed
radiation ODE. -/
noncomputable def deformedSlope (tB C ε y : ℝ) : ℝ :=
  2 * tB / (1 + ε) * (y ^ ((5 : ℝ) / 2) + (1 - ε) * C * y - ε * C ^ 2 * y ^ (-(1 : ℝ) / 2))

/-- Unfolding identity for `deformedSlope`. -/
theorem deformedSlope_def (tB C ε y : ℝ) :
    deformedSlope tB C ε y =
      2 * tB / (1 + ε) * (y ^ ((5 : ℝ) / 2) + (1 - ε) * C * y - ε * C ^ 2 * y ^ (-(1 : ℝ) / 2)) :=
  rfl

/-- Second-derivative right-hand side $g(y) = \frac{d}{dy}(G(y)^2)$ in $y'' = g(y)$ for the
deformed radiation ODE. -/
noncomputable def deformedAccel (tB C ε y : ℝ) : ℝ :=
  4 * tB ^ 2 / (1 + ε) ^ 2 *
    (5 * y ^ 4 + 7 * (1 - ε) * C * y ^ ((5 : ℝ) / 2) -
      2 * (4 * ε - 1 - ε ^ 2) * C ^ 2 * y -
      ε * (1 - ε) * C ^ 3 * y ^ (-(1 : ℝ) / 2) -
      ε ^ 2 * C ^ 4 * y ^ (-2 : ℝ))

/-- Unfolding identity for `deformedAccel`. -/
theorem deformedAccel_def (tB C ε y : ℝ) :
    deformedAccel tB C ε y =
      4 * tB ^ 2 / (1 + ε) ^ 2 *
        (5 * y ^ 4 + 7 * (1 - ε) * C * y ^ ((5 : ℝ) / 2) -
          2 * (4 * ε - 1 - ε ^ 2) * C ^ 2 * y -
          ε * (1 - ε) * C ^ 3 * y ^ (-(1 : ℝ) / 2) -
          ε ^ 2 * C ^ 4 * y ^ (-2 : ℝ)) :=
  rfl

/-! ### Private Algebraic and Real-Power Helpers -/

private noncomputable def zExp (tB C x : ℝ) : ℝ :=
  Real.exp (3 * Real.sqrt 2 * tB * C * (1 - x))

private noncomputable def zDenom (tB C ε T x : ℝ) : ℝ :=
  T ^ ((3 : ℝ) / 2) * (zExp tB C x - 1) + C * (zExp tB C x + ε)

private lemma pos_of_rpow_three_halves_pos {T : ℝ} (h : 0 < T ^ ((3 : ℝ) / 2)) : 0 < T := by
  by_contra! hle
  rcases hle.lt_or_eq with hlt | rfl
  · rw [Real.rpow_def_of_neg hlt] at h
    have hcos : Real.cos ((3 : ℝ) / 2 * Real.pi) = 0 := by
      rw [show (3 : ℝ) / 2 * Real.pi = Real.pi + Real.pi / 2 by ring,
        Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two]
      ring
    rw [hcos, mul_zero] at h
    exact lt_irrefl 0 h
  · rw [Real.zero_rpow (by norm_num)] at h
    exact lt_irrefl 0 h

private lemma one_le_zExp {tB C x : ℝ} (htB : 0 ≤ tB) (hC : 0 ≤ C) (hx : x ≤ 1) :
    1 ≤ zExp tB C x := by
  apply Real.one_le_exp
  have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx
  positivity

private lemma zDenom_eq_add (tB C ε T x : ℝ) :
    zDenom tB C ε T x = (T ^ ((3 : ℝ) / 2) + C) * (zExp tB C x - 1) + C * (1 + ε) := by
  unfold zDenom
  ring

private lemma zDenom_pos {tB C ε T x : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hεC : ε * C < T ^ ((3 : ℝ) / 2)) (hx : x ≤ 1) :
    0 < zDenom tB C ε T x := by
  rw [zDenom_eq_add]
  have hZ : 0 < T ^ ((3 : ℝ) / 2) := (mul_pos hε hC).trans hεC
  have hE : 0 ≤ zExp tB C x - 1 := sub_nonneg.mpr (one_le_zExp htB.le hC.le hx)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (add_pos hZ hC).le hE)
    (mul_pos hC (add_pos zero_lt_one hε))

private lemma zDeformed_sub_eps_mul {tB C ε T x : ℝ} (hden : zDenom tB C ε T x ≠ 0) :
    zDeformed tB C ε T x - ε * C =
      C * (1 + ε) * (T ^ ((3 : ℝ) / 2) - ε * C) / zDenom tB C ε T x := by
  change C * (T ^ ((3 : ℝ) / 2) * (1 + ε * zExp tB C x) + ε * C * (zExp tB C x - 1)) /
      zDenom tB C ε T x - ε * C = _
  rw [div_sub' hden]
  congr 1
  unfold zDenom
  ring

private lemma zDeformed_add_const {tB C ε T x : ℝ} (hden : zDenom tB C ε T x ≠ 0) :
    zDeformed tB C ε T x + C =
      C * (1 + ε) * (T ^ ((3 : ℝ) / 2) + C) * zExp tB C x / zDenom tB C ε T x := by
  change C * (T ^ ((3 : ℝ) / 2) * (1 + ε * zExp tB C x) + ε * C * (zExp tB C x - 1)) /
      zDenom tB C ε T x + C = _
  field_simp [hden]
  unfold zDenom
  ring

private lemma rpow_three_halves_sub_zDeformed {tB C ε T x : ℝ} (hden : zDenom tB C ε T x ≠ 0) :
    T ^ ((3 : ℝ) / 2) - zDeformed tB C ε T x =
      (zExp tB C x - 1) * (T ^ ((3 : ℝ) / 2) + C) * (T ^ ((3 : ℝ) / 2) - ε * C) /
        zDenom tB C ε T x := by
  change T ^ ((3 : ℝ) / 2) -
      C * (T ^ ((3 : ℝ) / 2) * (1 + ε * zExp tB C x) + ε * C * (zExp tB C x - 1)) /
        zDenom tB C ε T x = _
  rw [sub_div' hden]
  congr 1
  unfold zDenom
  ring

/-! ### Endpoint Values, Positivity, and Range Bounds -/

/-- At $x = 1$, the auxiliary profile $z(x)$ equals $T^{3/2}$ whenever $0 < \varepsilon$ and
$0 < C$. -/
@[simp]
theorem zDeformed_at_one {tB C ε T : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    zDeformed tB C ε T 1 = T ^ ((3 : ℝ) / 2) := by
  have hne : C * (1 + ε) ≠ 0 := (mul_pos hC (add_pos zero_lt_one hε)).ne'
  rw [zDeformed_def, sub_self, mul_zero, Real.exp_zero]
  calc C * (T ^ ((3 : ℝ) / 2) * (1 + ε * 1) + ε * C * (1 - 1)) /
        (T ^ ((3 : ℝ) / 2) * (1 - 1) + C * (1 + ε))
      = T ^ ((3 : ℝ) / 2) * (C * (1 + ε)) / (C * (1 + ε)) := by ring
    _ = T ^ ((3 : ℝ) / 2) := mul_div_cancel_right₀ _ hne

/-- At $x = 1$, the deformed ODE solution $y(x)$ satisfies the initial condition $y(1) = T$. -/
@[simp]
theorem yDeformed_at_one {tB C ε T : ℝ} (hε : 0 < ε) (hC : 0 < C) (hT : 0 ≤ T) :
    yDeformed tB C ε T 1 = T := by
  rw [yDeformed_def, zDeformed_at_one hε hC, ← Real.rpow_mul hT]
  norm_num

/-- On $(-\infty, 1]$, the auxiliary profile $z(x)$ stays strictly above the pole $\varepsilon C$.
-/
theorem zDeformed_gt {tB C ε T x : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hεC : ε * C < T ^ ((3 : ℝ) / 2)) (hx : x ≤ 1) :
    ε * C < zDeformed tB C ε T x := by
  have hden : 0 < zDenom tB C ε T x := zDenom_pos htB hε hC hεC hx
  rw [← sub_pos, zDeformed_sub_eps_mul hden.ne']
  exact div_pos (mul_pos (mul_pos hC (add_pos zero_lt_one hε)) (sub_pos.mpr hεC)) hden

/-- On $(-\infty, 1]$, the auxiliary profile $z(x)$ is strictly positive. -/
theorem zDeformed_pos {tB C ε T x : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hεC : ε * C < T ^ ((3 : ℝ) / 2)) (hx : x ≤ 1) :
    0 < zDeformed tB C ε T x :=
  (mul_pos hε hC).trans (zDeformed_gt htB hε hC hεC hx)

/-- On $(-\infty, 1]$, the auxiliary profile $z(x)$ is bounded above by $T^{3/2}$. -/
theorem zDeformed_le {tB C ε T x : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hεC : ε * C < T ^ ((3 : ℝ) / 2)) (hx : x ≤ 1) :
    zDeformed tB C ε T x ≤ T ^ ((3 : ℝ) / 2) := by
  have hden : 0 < zDenom tB C ε T x := zDenom_pos htB hε hC hεC hx
  have hZ : 0 < T ^ ((3 : ℝ) / 2) := (mul_pos hε hC).trans hεC
  have hE : 0 ≤ zExp tB C x - 1 := sub_nonneg.mpr (one_le_zExp htB.le hC.le hx)
  rw [← sub_nonneg, rpow_three_halves_sub_zDeformed hden.ne']
  exact div_nonneg (mul_nonneg (mul_nonneg hE (add_pos hZ hC).le) (sub_pos.mpr hεC).le) hden.le

/-- On $(-\infty, 1]$, the deformed ODE solution $y(x)$ is strictly positive. -/
theorem yDeformed_pos {tB C ε T x : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hεC : ε * C < T ^ ((3 : ℝ) / 2)) (hx : x ≤ 1) :
    0 < yDeformed tB C ε T x :=
  Real.rpow_pos_of_pos (zDeformed_pos htB hε hC hεC hx) _

/-- On $(-\infty, 1]$, the deformed ODE solution $y(x)$ is bounded above by $T$. -/
theorem yDeformed_le {tB C ε T x : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hεC : ε * C < T ^ ((3 : ℝ) / 2)) (hx : x ≤ 1) :
    yDeformed tB C ε T x ≤ T := by
  have hT : 0 ≤ T := (pos_of_rpow_three_halves_pos ((mul_pos hε hC).trans hεC)).le
  have hz0 : 0 ≤ zDeformed tB C ε T x := (zDeformed_pos htB hε hC hεC hx).le
  calc yDeformed tB C ε T x
      ≤ (T ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow hz0 (zDeformed_le htB hε hC hεC hx) (by norm_num)
    _ = T := by rw [← Real.rpow_mul hT]; norm_num

/-- On $(-\infty, 1]$, raising $y(x)$ to the power $3/2$ recovers $z(x)$. -/
theorem yDeformed_rpow_three_halves {tB C ε T x : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hεC : ε * C < T ^ ((3 : ℝ) / 2)) (hx : x ≤ 1) :
    (yDeformed tB C ε T x) ^ ((3 : ℝ) / 2) = zDeformed tB C ε T x := by
  have hz0 : 0 ≤ zDeformed tB C ε T x := (zDeformed_pos htB hε hC hεC hx).le
  rw [yDeformed_def, ← Real.rpow_mul hz0]
  norm_num

/-! ### Separation-of-Variables Ratio Identity and Left-Boundary Conditions -/

/-- Möbius-exponential ratio identity satisfied by $z(x)$ on $(-\infty, 1]$. -/
theorem zDeformed_ratio {tB C ε T x : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hεC : ε * C < T ^ ((3 : ℝ) / 2)) (hx : x ≤ 1) :
    (zDeformed tB C ε T x - ε * C) / (zDeformed tB C ε T x + C) =
      (T ^ ((3 : ℝ) / 2) - ε * C) / (T ^ ((3 : ℝ) / 2) + C) *
        Real.exp (-(3 * Real.sqrt 2 * tB * C * (1 - x))) := by
  have hden : zDenom tB C ε T x ≠ 0 := (zDenom_pos htB hε hC hεC hx).ne'
  have hC0 : C ≠ 0 := hC.ne'
  have h1ε : 1 + ε ≠ 0 := (add_pos zero_lt_one hε).ne'
  have hZC : T ^ ((3 : ℝ) / 2) + C ≠ 0 := (add_pos ((mul_pos hε hC).trans hεC) hC).ne'
  have hE0 : zExp tB C x ≠ 0 := (Real.exp_pos _).ne'
  rw [zDeformed_sub_eps_mul hden, zDeformed_add_const hden, Real.exp_neg]
  change (C * (1 + ε) * (T ^ ((3 : ℝ) / 2) - ε * C) / zDenom tB C ε T x) /
      (C * (1 + ε) * (T ^ ((3 : ℝ) / 2) + C) * zExp tB C x / zDenom tB C ε T x) =
    (T ^ ((3 : ℝ) / 2) - ε * C) / (T ^ ((3 : ℝ) / 2) + C) * (zExp tB C x)⁻¹
  field_simp

private lemma mobius_le_mobius_iff {C ε u v : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (hu : 0 < u + C) (hv : 0 < v + C) :
    (u - ε * C) / (u + C) ≤ (v - ε * C) / (v + C) ↔ u ≤ v := by
  rw [div_le_div_iff₀ hu hv]
  have hCε : 0 < C * (1 + ε) := mul_pos hC (add_pos zero_lt_one hε)
  have hdiff : (v - ε * C) * (u + C) - (u - ε * C) * (v + C) = C * (1 + ε) * (v - u) := by ring
  constructor
  · intro h
    have h0 : 0 ≤ C * (1 + ε) * (v - u) := by linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h0 hCε)
  · intro h
    have h0 : 0 ≤ C * (1 + ε) * (v - u) := mul_nonneg hCε.le (sub_nonneg.mpr h)
    linarith

private lemma yDeformed_at_zero_le_one_aux {tB C ε T : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hT : 1 < T) (hεC : ε * C < 1) :
    (yDeformed tB C ε T 0 ≤ 1 ↔
      (T ^ ((3 : ℝ) / 2) - ε * C) / (T ^ ((3 : ℝ) / 2) + C) ≤
        (1 - ε * C) / (1 + C) * Real.exp (3 * Real.sqrt 2 * tB * C)) ∧
    (1 ≤ yDeformed tB C ε T 0 ↔
      (1 - ε * C) / (1 + C) * Real.exp (3 * Real.sqrt 2 * tB * C) ≤
        (T ^ ((3 : ℝ) / 2) - ε * C) / (T ^ ((3 : ℝ) / 2) + C)) := by
  have hεCT : ε * C < T ^ ((3 : ℝ) / 2) :=
    hεC.trans (Real.one_lt_rpow hT (by norm_num))
  have hzpos : 0 < zDeformed tB C ε T 0 := zDeformed_pos htB hε hC hεCT zero_le_one
  have hratio := zDeformed_ratio htB hε hC hεCT (x := 0) zero_le_one
  rw [sub_zero, mul_one, Real.exp_neg] at hratio
  have hEpos : 0 < Real.exp (3 * Real.sqrt 2 * tB * C) := Real.exp_pos _
  have hreq : (T ^ ((3 : ℝ) / 2) - ε * C) / (T ^ ((3 : ℝ) / 2) + C) =
      (zDeformed tB C ε T 0 - ε * C) / (zDeformed tB C ε T 0 + C) *
        Real.exp (3 * Real.sqrt 2 * tB * C) := by
    rw [hratio, mul_assoc, inv_mul_cancel₀ hEpos.ne', mul_one]
  have hy_le : yDeformed tB C ε T 0 ≤ 1 ↔ zDeformed tB C ε T 0 ≤ 1 := by
    rw [yDeformed_def]
    exact ⟨fun h ↦ by
        simpa [← Real.rpow_mul hzpos.le] using
          Real.rpow_le_rpow (Real.rpow_nonneg hzpos.le _) h (by norm_num : (0 : ℝ) ≤ 3 / 2),
      fun h ↦ by simpa using Real.rpow_le_rpow hzpos.le h (by norm_num : (0 : ℝ) ≤ 2 / 3)⟩
  have hone_le : 1 ≤ yDeformed tB C ε T 0 ↔ 1 ≤ zDeformed tB C ε T 0 := by
    rw [yDeformed_def]
    exact ⟨fun h ↦ by
        simpa [← Real.rpow_mul hzpos.le] using
          Real.rpow_le_rpow zero_le_one h (by norm_num : (0 : ℝ) ≤ 3 / 2),
      fun h ↦ by simpa using Real.rpow_le_rpow zero_le_one h (by norm_num : (0 : ℝ) ≤ 2 / 3)⟩
  constructor
  · rw [hy_le, hreq, mul_le_mul_iff_left₀ hEpos]
    exact (mobius_le_mobius_iff hε hC (add_pos hzpos hC) (add_pos zero_lt_one hC)).symm
  · rw [hone_le, hreq, mul_le_mul_iff_left₀ hEpos]
    exact (mobius_le_mobius_iff hε hC (add_pos zero_lt_one hC) (add_pos hzpos hC)).symm

/-- Left-endpoint characterization $y(0) \le 1$ in terms of the transcendental equation in $C$ and
$t_B$. -/
theorem yDeformed_at_zero_le_one_iff {tB C ε T : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hT : 1 < T) (hεC : ε * C < 1) :
    yDeformed tB C ε T 0 ≤ 1 ↔
      (T ^ ((3 : ℝ) / 2) - ε * C) / (T ^ ((3 : ℝ) / 2) + C) ≤
        (1 - ε * C) / (1 + C) * Real.exp (3 * Real.sqrt 2 * tB * C) :=
  (yDeformed_at_zero_le_one_aux htB hε hC hT hεC).1

/-- Left-endpoint characterization $1 \le y(0)$ in terms of the transcendental equation in $C$ and
$t_B$. -/
theorem one_le_yDeformed_at_zero_iff {tB C ε T : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hT : 1 < T) (hεC : ε * C < 1) :
    1 ≤ yDeformed tB C ε T 0 ↔
      (1 - ε * C) / (1 + C) * Real.exp (3 * Real.sqrt 2 * tB * C) ≤
        (T ^ ((3 : ℝ) / 2) - ε * C) / (T ^ ((3 : ℝ) / 2) + C) :=
  (yDeformed_at_zero_le_one_aux htB hε hC hT hεC).2

/-- Exact left-endpoint boundary condition: $y(0) = 1$ holds if and only if $(t_B, C, \varepsilon,
T)$ satisfies the transcendental equation with right-endpoint parameter $z_1 = T^{3/2}$. -/
theorem yDeformed_at_zero_eq_one_iff {tB C ε T : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hT : 1 < T) (hεC : ε * C < 1) :
    yDeformed tB C ε T 0 = 1 ↔
      (T ^ ((3 : ℝ) / 2) - ε * C) / (T ^ ((3 : ℝ) / 2) + C) =
        (1 - ε * C) / (1 + C) * Real.exp (3 * Real.sqrt 2 * tB * C) := by
  rw [le_antisymm_iff, yDeformed_at_zero_le_one_iff htB hε hC hT hεC,
    one_le_yDeformed_at_zero_iff htB hε hC hT hεC, le_antisymm_iff]

/-! ### Counterexample Witness for the $z_1 = T$ Boundary-Condition Typo -/

/-- At $T = 4, \varepsilon = 1/2, C = 1$ (satisfying $0 < \varepsilon < 1$,
$0 < C < \varepsilon^{-1}$, and $1 < T$), any $t_B > 0$ solving the transcendental equation with
$z_1 = T$ in place of $z_1 = T^{3/2}$ yields $1 < y(0)$, so $y(0) \ne 1$. -/
theorem yDeformed_at_zero_ne_one_of_z1_eq_T {tB : ℝ} (htB : 0 < tB)
    (h : ((4 : ℝ) - (1 / 2) * 1) / (4 + 1) =
      (1 - (1 / 2) * 1) / (1 + 1) * Real.exp (3 * Real.sqrt 2 * tB * 1)) :
    1 < yDeformed tB 1 (1 / 2) 4 0 ∧ yDeformed tB 1 (1 / 2) 4 0 ≠ 1 := by
  have hlt : 1 < yDeformed tB 1 (1 / 2) 4 0 := by
    rw [← not_le, yDeformed_at_zero_le_one_iff htB (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]
    have h4 : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [mul_one] at h
    linarith
  exact ⟨hlt, hlt.ne'⟩

/-- There exists $t_B > 0$ solving the $z_1 = T$ transcendental equation at $T = 4$,
$\varepsilon = 1/2$, $C = 1$, and for this $t_B$ the deformed solution satisfies $1 < y(0)$ and
$y(0) \ne 1$. -/
theorem exists_tB_pos_z1_eq_T :
    ∃ tB > (0 : ℝ),
      ((4 : ℝ) - (1 / 2) * 1) / (4 + 1) =
        (1 - (1 / 2) * 1) / (1 + 1) * Real.exp (3 * Real.sqrt 2 * tB * 1) ∧
      1 < yDeformed tB 1 (1 / 2) 4 0 ∧
      yDeformed tB 1 (1 / 2) 4 0 ≠ 1 := by
  let tB := Real.log (14 / 5) / (3 * Real.sqrt 2)
  have hden : 0 < 3 * Real.sqrt 2 := by positivity
  have htB : 0 < tB := div_pos (Real.log_pos (by norm_num)) hden
  have hexp : Real.exp (3 * Real.sqrt 2 * tB * 1) = 14 / 5 := by
    have harg : 3 * Real.sqrt 2 * tB * 1 = Real.log (14 / 5) := by
      dsimp [tB]
      field_simp [hden.ne']
    rw [harg, Real.exp_log (by norm_num)]
  have heq : ((4 : ℝ) - (1 / 2) * 1) / (4 + 1) =
      (1 - (1 / 2) * 1) / (1 + 1) * Real.exp (3 * Real.sqrt 2 * tB * 1) := by
    rw [hexp]
    norm_num
  exact ⟨tB, htB, heq, yDeformed_at_zero_ne_one_of_z1_eq_T htB heq⟩

/-! ### First and Second Derivatives, Positivity of Slope, and Monotonicity -/

private lemma rpow_half_powers {y : ℝ} (hy : 0 < y) :
    let u := y ^ ((1 : ℝ) / 2)
    y = u ^ 2 ∧
      y ^ ((3 : ℝ) / 2) = u ^ 3 ∧
      y ^ ((5 : ℝ) / 2) = u ^ 5 ∧
      y ^ (-(1 : ℝ) / 2) = u⁻¹ ∧
      y ^ (-(3 : ℝ) / 2) = (u⁻¹) ^ 3 ∧
      y ^ (-2 : ℝ) = (u⁻¹) ^ 4 := by
  intro u
  have hy0 : 0 ≤ y := hy.le
  have hu2 : u ^ 2 = y := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
    norm_num
  have hu3 : y ^ ((3 : ℝ) / 2) = u ^ 3 := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
    norm_num
  have hu5 : y ^ ((5 : ℝ) / 2) = u ^ 5 := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
    norm_num
  have hum1 : y ^ (-(1 : ℝ) / 2) = u⁻¹ := by
    dsimp [u]
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hy0]
  have hum3 : y ^ (-(3 : ℝ) / 2) = (u⁻¹) ^ 3 := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hy0, hu3, inv_pow]
  have hum4 : y ^ (-2 : ℝ) = (u⁻¹) ^ 4 := by
    have hy2 : y ^ (2 : ℝ) = u ^ 4 := by
      rw [Real.rpow_ofNat, ← hu2]
      ring
    rw [Real.rpow_neg hy0, hy2, inv_pow]
  exact ⟨hu2.symm, hu3, hu5, hum1, hum3, hum4⟩

/-- The normalized deformed slope $G(y)$ is strictly positive whenever $0 < t_B$, $0 < \varepsilon$,
$0 < C$, and $\varepsilon C < y^{3/2}$. -/
theorem deformedSlope_pos {tB C ε y : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hy : ε * C < y ^ ((3 : ℝ) / 2)) :
    0 < deformedSlope tB C ε y := by
  have hy3 : 0 < y ^ ((3 : ℝ) / 2) := (mul_pos hε hC).trans hy
  have hypos : 0 < y := pos_of_rpow_three_halves_pos hy3
  obtain ⟨hy2, hy3u, hy5u, hym1, -, -⟩ := rpow_half_powers hypos
  set u := y ^ ((1 : ℝ) / 2)
  have hu : 0 < u := Real.rpow_pos_of_pos hypos _
  have hpoly : y ^ ((5 : ℝ) / 2) + (1 - ε) * C * y - ε * C ^ 2 * y ^ (-(1 : ℝ) / 2) =
      u⁻¹ * (y ^ ((3 : ℝ) / 2) - ε * C) * (y ^ ((3 : ℝ) / 2) + C) := by
    rw [hy5u, hy3u, hym1]
    nth_rw 1 [hy2]
    field_simp [hu.ne']
    ring
  rw [deformedSlope_def, hpoly]
  exact mul_pos (div_pos (mul_pos zero_lt_two htB) (add_pos zero_lt_one hε))
    (mul_pos (mul_pos (inv_pos.mpr hu) (sub_pos.mpr hy)) (add_pos hy3 hC))

/-- The normalized deformed slope $G(y)$ is continuous on $(0, \infty)$. -/
theorem continuousOn_deformedSlope (tB C ε : ℝ) :
    ContinuousOn (deformedSlope tB C ε) (Set.Ioi 0) := by
  intro y hy
  have hy0 : y ≠ 0 := (Set.mem_Ioi.mp hy).ne'
  unfold deformedSlope
  refine ContinuousAt.continuousWithinAt ?_
  exact continuousAt_const.mul
    (((continuousAt_id.rpow_const (Or.inl hy0)).add (continuousAt_const.mul continuousAt_id)).sub
      (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hy0))))

private lemma hasDerivAt_zDeformed_of_denom_ne_zero {tB C ε T x : ℝ} (hε : 1 + ε ≠ 0)
    (hden : zDenom tB C ε T x ≠ 0) :
    HasDerivAt (zDeformed tB C ε T)
      (3 * Real.sqrt 2 * tB / (1 + ε) *
        ((zDeformed tB C ε T x) ^ 2 + (1 - ε) * C * zDeformed tB C ε T x - ε * C ^ 2)) x := by
  have hexp : HasDerivAt (zExp tB C) (-(3 * Real.sqrt 2 * tB * C) * zExp tB C x) x := by
    unfold zExp
    have hlin : HasDerivAt (fun w ↦ 3 * Real.sqrt 2 * tB * C * (1 - w))
        (-(3 * Real.sqrt 2 * tB * C)) x := by
      simpa [mul_neg, mul_one] using ((hasDerivAt_id x).const_sub 1).const_mul
        (3 * Real.sqrt 2 * tB * C)
    simpa [mul_comm] using hlin.exp
  have hden_deriv : HasDerivAt (zDenom tB C ε T)
      ((T ^ ((3 : ℝ) / 2) + C) * (-(3 * Real.sqrt 2 * tB * C) * zExp tB C x)) x := by
    have hfun : zDenom tB C ε T = fun w ↦
        (T ^ ((3 : ℝ) / 2) + C) * (zExp tB C w - 1) + C * (1 + ε) :=
      funext (zDenom_eq_add tB C ε T)
    rw [hfun]
    exact ((hexp.sub_const 1).const_mul (T ^ ((3 : ℝ) / 2) + C)).add_const (C * (1 + ε))
  have hz_eq : (fun w ↦ ε * C +
      C * (1 + ε) * (T ^ ((3 : ℝ) / 2) - ε * C) / zDenom tB C ε T w) =ᶠ[nhds x]
      zDeformed tB C ε T := by
    filter_upwards [hden_deriv.continuousAt.eventually_ne hden] with w hw
    linarith [zDeformed_sub_eps_mul hw]
  have hquot : HasDerivAt
      (fun w ↦ ε * C + C * (1 + ε) * (T ^ ((3 : ℝ) / 2) - ε * C) / zDenom tB C ε T w)
      (-(C * (1 + ε) * (T ^ ((3 : ℝ) / 2) - ε * C) *
        ((T ^ ((3 : ℝ) / 2) + C) * (-(3 * Real.sqrt 2 * tB * C) * zExp tB C x))) /
          (zDenom tB C ε T x) ^ 2) x := by
    have hc :=
      (hasDerivAt_const x (C * (1 + ε) * (T ^ ((3 : ℝ) / 2) - ε * C))).div hden_deriv hden
    simpa using hc.const_add (ε * C)
  refine (hquot.congr_of_eventuallyEq hz_eq.symm).congr_deriv ?_
  have hsub := zDeformed_sub_eps_mul hden
  have hadd := zDeformed_add_const hden
  have hquad : (zDeformed tB C ε T x) ^ 2 + (1 - ε) * C * zDeformed tB C ε T x - ε * C ^ 2 =
      (zDeformed tB C ε T x - ε * C) * (zDeformed tB C ε T x + C) := by ring
  rw [hquad, hsub, hadd]
  field_simp

/-- First derivative of the auxiliary profile $z(x)$ on $(-\infty, 1]$: $z$ solves the separated
Riccati ODE $z' = \frac{3\sqrt{2}\,t_B}{1 + \varepsilon}(z^2 + (1 - \varepsilon) C z -
\varepsilon C^2)$. -/
theorem hasDerivAt_zDeformed {tB C ε T x : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hεC : ε * C < T ^ ((3 : ℝ) / 2)) (hx : x ≤ 1) :
    HasDerivAt (zDeformed tB C ε T)
      (3 * Real.sqrt 2 * tB / (1 + ε) *
        ((zDeformed tB C ε T x) ^ 2 + (1 - ε) * C * zDeformed tB C ε T x - ε * C ^ 2)) x :=
  hasDerivAt_zDeformed_of_denom_ne_zero (add_pos zero_lt_one hε).ne'
    (zDenom_pos htB hε hC hεC hx).ne'

private lemma hasDerivAt_yDeformed_of_denom_pos {tB C ε T x : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (hεC : ε * C < T ^ ((3 : ℝ) / 2)) (hden : 0 < zDenom tB C ε T x) :
    HasDerivAt (yDeformed tB C ε T)
      (Real.sqrt 2 * deformedSlope tB C ε (yDeformed tB C ε T x)) x := by
  have hzgt : ε * C < zDeformed tB C ε T x := by
    rw [← sub_pos, zDeformed_sub_eps_mul hden.ne']
    exact div_pos (mul_pos (mul_pos hC (add_pos zero_lt_one hε)) (sub_pos.mpr hεC)) hden
  have hzpos : 0 < zDeformed tB C ε T x := (mul_pos hε hC).trans hzgt
  have hz_deriv := hasDerivAt_zDeformed_of_denom_ne_zero (add_pos zero_lt_one hε).ne' hden.ne'
  have hy_raw := hz_deriv.rpow_const (p := (2 : ℝ) / 3) (Or.inl hzpos.ne')
  refine hy_raw.congr_deriv ?_
  set y0 := yDeformed tB C ε T x
  have hy0_pos : 0 < y0 := Real.rpow_pos_of_pos hzpos _
  have hz_eq_y : zDeformed tB C ε T x = y0 ^ ((3 : ℝ) / 2) := by
    dsimp [y0]
    rw [yDeformed_def, ← Real.rpow_mul hzpos.le]
    norm_num
  have hpow_m13 : (zDeformed tB C ε T x) ^ ((2 : ℝ) / 3 - 1) = y0 ^ (-(1 : ℝ) / 2) := by
    rw [hz_eq_y, ← Real.rpow_mul hy0_pos.le]
    congr 1
    ring
  obtain ⟨hy2, hy3u, hy5u, hym1, -, -⟩ := rpow_half_powers hy0_pos
  set u := y0 ^ ((1 : ℝ) / 2)
  have hu : u ≠ 0 := (Real.rpow_pos_of_pos hy0_pos _).ne'
  rw [hpow_m13, hz_eq_y, deformedSlope_def, hy5u, hy3u, hym1]
  nth_rw 1 [hy2]
  field_simp [hu]

/-- First derivative of the deformed ODE solution $y(x)$ on $(-\infty, 1]$: $y$ solves
$y'(x) = \sqrt{2}\,\mathrm{deformedSlope}(t_B, C, \varepsilon, y(x))$. -/
theorem hasDerivAt_yDeformed {tB C ε T x : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hεC : ε * C < T ^ ((3 : ℝ) / 2)) (hx : x ≤ 1) :
    HasDerivAt (yDeformed tB C ε T)
      (Real.sqrt 2 * deformedSlope tB C ε (yDeformed tB C ε T x)) x :=
  hasDerivAt_yDeformed_of_denom_pos hε hC hεC (zDenom_pos htB hε hC hεC hx)

/-- Derivative formula `deriv` for `yDeformed` on $(-\infty, 1]$. -/
theorem deriv_yDeformed {tB C ε T x : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hεC : ε * C < T ^ ((3 : ℝ) / 2)) (hx : x ≤ 1) :
    deriv (yDeformed tB C ε T) x =
      Real.sqrt 2 * deformedSlope tB C ε (yDeformed tB C ε T x) :=
  (hasDerivAt_yDeformed htB hε hC hεC hx).deriv

private lemma hasDerivAt_deformedSlope (tB C ε : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (deformedSlope tB C ε)
      (2 * tB / (1 + ε) *
        ((5 : ℝ) / 2 * y ^ ((3 : ℝ) / 2) + (1 - ε) * C +
          (1 : ℝ) / 2 * ε * C ^ 2 * y ^ (-(3 : ℝ) / 2))) y := by
  unfold deformedSlope
  have h1 : HasDerivAt (fun w : ℝ ↦ w ^ ((5 : ℝ) / 2)) ((5 : ℝ) / 2 * y ^ ((3 : ℝ) / 2)) y := by
    simpa [show (5 : ℝ) / 2 - 1 = (3 : ℝ) / 2 by ring] using
      Real.hasDerivAt_rpow_const (x := y) (p := (5 : ℝ) / 2) (Or.inl hy.ne')
  have h2 : HasDerivAt (fun w : ℝ ↦ (1 - ε) * C * w) ((1 - ε) * C) y := by
    simpa using (hasDerivAt_id y).const_mul ((1 - ε) * C)
  have h3 : HasDerivAt (fun w : ℝ ↦ ε * C ^ 2 * w ^ (-(1 : ℝ) / 2))
      (ε * C ^ 2 * (-(1 : ℝ) / 2 * y ^ (-(3 : ℝ) / 2))) y := by
    have hr := Real.hasDerivAt_rpow_const (x := y) (p := -(1 : ℝ) / 2) (Or.inl hy.ne')
    simpa [show -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 by ring] using hr.const_mul (ε * C ^ 2)
  refine (((h1.add h2).sub h3).const_mul (2 * tB / (1 + ε))).congr_deriv ?_
  ring

/-- Derivative of the squared slope: for $y > 0$, $\frac{d}{dy}\bigl(\mathrm{deformedSlope}(t_B,
C, \varepsilon, y)^2\bigr) = \mathrm{deformedAccel}(t_B, C, \varepsilon, y)$. -/
theorem hasDerivAt_deformedSlope_sq (tB C ε : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun w ↦ deformedSlope tB C ε w ^ 2) (deformedAccel tB C ε y) y := by
  refine ((hasDerivAt_deformedSlope tB C ε hy).pow 2).congr_deriv ?_
  obtain ⟨hy2, hy3u, hy5u, hym1, hym3, hym4⟩ := rpow_half_powers hy
  set u := y ^ ((1 : ℝ) / 2)
  have hu : u ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  have hy4 : y ^ 4 = u ^ 8 := by rw [hy2]; ring
  rw [Nat.cast_ofNat, pow_one, deformedSlope_def, deformedAccel_def,
    hy4, hy5u, hy3u, hym1, hym3, hym4]
  nth_rw 1 [hy2]
  nth_rw 1 [hy2]
  field_simp [hu]
  ring

/-- Second derivative of the deformed ODE solution $y(x)$ on $(-\infty, 1]$: $y'(x)$ is
differentiable at $x$ with derivative $\mathrm{deformedAccel}(t_B, C, \varepsilon, y(x))$. -/
theorem hasDerivAt_deriv_yDeformed {tB C ε T x : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hεC : ε * C < T ^ ((3 : ℝ) / 2)) (hx : x ≤ 1) :
    HasDerivAt (deriv (yDeformed tB C ε T))
      (deformedAccel tB C ε (yDeformed tB C ε T x)) x := by
  have hden_cont : Continuous (zDenom tB C ε T) := by
    unfold zDenom zExp
    fun_prop
  have hopen : IsOpen {w : ℝ | 0 < zDenom tB C ε T w} := isOpen_lt continuous_const hden_cont
  have hx_mem : x ∈ {w : ℝ | 0 < zDenom tB C ε T w} := zDenom_pos htB hε hC hεC hx
  have hev : (deriv (yDeformed tB C ε T)) =ᶠ[nhds x]
      fun w ↦ Real.sqrt 2 * deformedSlope tB C ε (yDeformed tB C ε T w) := by
    filter_upwards [hopen.mem_nhds hx_mem] with w hw
    exact (hasDerivAt_yDeformed_of_denom_pos hε hC hεC hw).deriv
  set y0 := yDeformed tB C ε T x
  have hy0 : 0 < y0 := yDeformed_pos htB hε hC hεC hx
  have hG := hasDerivAt_deformedSlope tB C ε hy0
  have hy_deriv := hasDerivAt_yDeformed htB hε hC hεC hx
  have hcomp := (hG.comp x hy_deriv).const_mul (Real.sqrt 2)
  have hsq_eq : 2 * deformedSlope tB C ε y0 ^ 1 *
      (2 * tB / (1 + ε) * ((5 : ℝ) / 2 * y0 ^ ((3 : ℝ) / 2) + (1 - ε) * C +
        (1 : ℝ) / 2 * ε * C ^ 2 * y0 ^ (-(3 : ℝ) / 2))) = deformedAccel tB C ε y0 := by
    exact (hG.pow 2).unique (hasDerivAt_deformedSlope_sq tB C ε hy0)
  have hval : Real.sqrt 2 * ((2 * tB / (1 + ε) * ((5 : ℝ) / 2 * y0 ^ ((3 : ℝ) / 2) +
        (1 - ε) * C + (1 : ℝ) / 2 * ε * C ^ 2 * y0 ^ (-(3 : ℝ) / 2))) *
        (Real.sqrt 2 * deformedSlope tB C ε y0)) = deformedAccel tB C ε y0 := by
    have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc Real.sqrt 2 * ((2 * tB / (1 + ε) * ((5 : ℝ) / 2 * y0 ^ ((3 : ℝ) / 2) +
            (1 - ε) * C + (1 : ℝ) / 2 * ε * C ^ 2 * y0 ^ (-(3 : ℝ) / 2))) *
            (Real.sqrt 2 * deformedSlope tB C ε y0))
        = (Real.sqrt 2 * Real.sqrt 2) * deformedSlope tB C ε y0 ^ 1 *
            (2 * tB / (1 + ε) * ((5 : ℝ) / 2 * y0 ^ ((3 : ℝ) / 2) + (1 - ε) * C +
              (1 : ℝ) / 2 * ε * C ^ 2 * y0 ^ (-(3 : ℝ) / 2))) := by ring
      _ = deformedAccel tB C ε y0 := by rw [hsqrt]; exact hsq_eq
  exact (hcomp.congr_deriv hval).congr_of_eventuallyEq hev

/-- Iterated `deriv` formula for the second derivative of `yDeformed` on $(-\infty, 1]$. -/
theorem deriv_deriv_yDeformed {tB C ε T x : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hεC : ε * C < T ^ ((3 : ℝ) / 2)) (hx : x ≤ 1) :
    deriv (deriv (yDeformed tB C ε T)) x =
      deformedAccel tB C ε (yDeformed tB C ε T x) :=
  (hasDerivAt_deriv_yDeformed htB hε hC hεC hx).deriv

/-- The deformed ODE solution $y(x)$ is continuous on $(-\infty, 1]$. -/
theorem continuousOn_yDeformed {tB C ε T : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hεC : ε * C < T ^ ((3 : ℝ) / 2)) :
    ContinuousOn (yDeformed tB C ε T) (Set.Iic 1) :=
  fun _ hx ↦ (hasDerivAt_yDeformed htB hε hC hεC hx).continuousAt.continuousWithinAt

/-- The deformed ODE solution $y(x)$ is strictly increasing on $(-\infty, 1]$. -/
theorem strictMonoOn_yDeformed {tB C ε T : ℝ} (htB : 0 < tB) (hε : 0 < ε) (hC : 0 < C)
    (hεC : ε * C < T ^ ((3 : ℝ) / 2)) :
    StrictMonoOn (yDeformed tB C ε T) (Set.Iic 1) := by
  intro a ha b hb hab
  have hZ : 0 < T ^ ((3 : ℝ) / 2) := (mul_pos hε hC).trans hεC
  have hexp_lt : zExp tB C b < zExp tB C a := by
    apply Real.exp_lt_exp.mpr
    have hpos : 0 < 3 * Real.sqrt 2 * tB * C := by positivity
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left hab 1) hpos
  have hden_b : 0 < zDenom tB C ε T b := zDenom_pos htB hε hC hεC hb
  have hden_lt : zDenom tB C ε T b < zDenom tB C ε T a := by
    rw [zDenom_eq_add, zDenom_eq_add]
    linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hexp_lt 1) (add_pos hZ hC)]
  have hnum_pos : 0 < C * (1 + ε) * (T ^ ((3 : ℝ) / 2) - ε * C) :=
    mul_pos (mul_pos hC (add_pos zero_lt_one hε)) (sub_pos.mpr hεC)
  have hz_lt : zDeformed tB C ε T a < zDeformed tB C ε T b := by
    have hden_a : 0 < zDenom tB C ε T a := hden_b.trans hden_lt
    have hdiv : C * (1 + ε) * (T ^ ((3 : ℝ) / 2) - ε * C) / zDenom tB C ε T a <
        C * (1 + ε) * (T ^ ((3 : ℝ) / 2) - ε * C) / zDenom tB C ε T b :=
      div_lt_div_of_pos_left hnum_pos hden_b hden_lt
    linarith [zDeformed_sub_eps_mul hden_a.ne', zDeformed_sub_eps_mul hden_b.ne']
  exact Real.rpow_lt_rpow (zDeformed_pos htB hε hC hεC ha).le hz_lt (by norm_num)

/-! ### Hyperbolic-Tangent Specialization at $C = 1, \varepsilon = 1$ -/

/-- At $C = 1, \varepsilon = 1$, for $0 < t_B$, $1 < T$, and $x \le 1$, the deformed solution
$y(x)$ coincides with the hyperbolic-tangent envelope
$\bigl(\tanh(\mathrm{artanh}(T^{-3/2}) + \frac{3}{2}\sqrt{2}\,t_B(1 - x))\bigr)^{-2/3}$. -/
theorem yDeformed_one_one_eq_tanh {tB T x : ℝ} (htB : 0 < tB) (hT : 1 < T) (hx : x ≤ 1) :
    yDeformed tB 1 1 T x =
      (Real.tanh (Real.artanh (T ^ (-(3 : ℝ) / 2)) +
        (3 / 2) * Real.sqrt 2 * tB * (1 - x))) ^ (-(2 : ℝ) / 3) := by
  have hT0 : 0 < T := zero_lt_one.trans hT
  have hZ1 : 1 < T ^ ((3 : ℝ) / 2) := Real.one_lt_rpow hT (by norm_num)
  have hεC : (1 : ℝ) * 1 < T ^ ((3 : ℝ) / 2) := by linarith
  have hz_pos : 0 < zDeformed tB 1 1 T x := zDeformed_pos htB zero_lt_one zero_lt_one hεC hx
  have hu_eq : T ^ (-(3 : ℝ) / 2) = (T ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hT0.le]
  have hu_mem : T ^ (-(3 : ℝ) / 2) ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [hu_eq]
    have hinv_pos : 0 < (T ^ ((3 : ℝ) / 2))⁻¹ := inv_pos.mpr (zero_lt_one.trans hZ1)
    exact ⟨by linarith, inv_lt_one_of_one_lt₀ hZ1⟩
  set b := (3 / 2 : ℝ) * Real.sqrt 2 * tB * (1 - x)
  have hb_exp : Real.exp (3 * Real.sqrt 2 * tB * 1 * (1 - x)) = Real.exp (2 * b) := by
    congr 1; dsimp [b]; ring
  have htanh_b : Real.tanh b = (Real.exp (2 * b) - 1) / (Real.exp (2 * b) + 1) := by
    have heb : Real.exp b ≠ 0 := (Real.exp_pos b).ne'
    have he2b : Real.exp (2 * b) = Real.exp b * Real.exp b := by
      rw [← Real.exp_add]; ring_nf
    rw [Real.tanh_eq, Real.exp_neg, he2b]
    have hden1 : Real.exp b + (Real.exp b)⁻¹ ≠ 0 := by positivity
    have hden2 : Real.exp b * Real.exp b + 1 ≠ 0 := by positivity
    field_simp
  have hden_z : zDenom tB 1 1 T x ≠ 0 :=
    (zDenom_pos htB zero_lt_one zero_lt_one hεC hx).ne'
  have htanh_sum :
      Real.tanh (Real.artanh (T ^ (-(3 : ℝ) / 2)) + b) = (zDeformed tB 1 1 T x)⁻¹ := by
    rw [Real.tanh_add, Real.tanh_artanh hu_mem, hu_eq, htanh_b, zDeformed_def, hb_exp]
    have hZ_ne : T ^ ((3 : ℝ) / 2) ≠ 0 := (zero_lt_one.trans hZ1).ne'
    have he_add : Real.exp (2 * b) + 1 ≠ 0 := by positivity
    have hnum_z : 1 * (T ^ ((3 : ℝ) / 2) * (1 + 1 * Real.exp (2 * b)) +
        1 * 1 * (Real.exp (2 * b) - 1)) ≠ 0 := by
      have hge : 0 < T ^ ((3 : ℝ) / 2) * (1 + 1 * Real.exp (2 * b)) +
          1 * 1 * (Real.exp (2 * b) - 1) := by
        have hE1 : 1 ≤ Real.exp (2 * b) := by
          rw [← hb_exp]
          exact one_le_zExp htB.le zero_le_one hx
        nlinarith
      linarith
    have hden_exp : T ^ ((3 : ℝ) / 2) * (Real.exp (2 * b) - 1) +
        1 * (Real.exp (2 * b) + 1) ≠ 0 := by
      rw [← hb_exp]
      exact hden_z
    field_simp
    ring
  rw [htanh_sum, Real.inv_rpow hz_pos.le, show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring,
    Real.rpow_neg hz_pos.le, inv_inv, yDeformed_def]

/-! ### Exact Residue-Scaling Identity -/

/-- Exact residue-scaling identity expressing $\mathrm{deformedAccel}(B / q, C, \varepsilon, y)
- 5 B^2 (y^4 - 1)$ as $\frac{4 B^2}{q^2 (1 + \varepsilon)^2}$ times the normalized residue
combination in $y^4, y^{5/2}, y, y^{-1/2}, y^{-2}$ for $0 < y$. -/
theorem deformedAccel_sub_five_mul {B q C ε y : ℝ} (hy : 0 < y) (hq : q ≠ 0) (hε : 1 + ε ≠ 0) :
    deformedAccel (B / q) C ε y - 5 * B ^ 2 * (y ^ 4 - 1) =
      (4 * B ^ 2 / (q ^ 2 * (1 + ε) ^ 2)) *
        ((1 - q ^ 2 * (1 + ε) ^ 2 / 4) * 5 * y ^ 4 +
          7 * (1 - ε) * C * y ^ ((5 : ℝ) / 2) -
          2 * (4 * ε - 1 - ε ^ 2) * C ^ 2 * y -
          ε * (1 - ε) * C ^ 3 * y ^ (-(1 : ℝ) / 2) -
          ε ^ 2 * C ^ 4 * y ^ (-2 : ℝ) +
          5 * q ^ 2 * (1 + ε) ^ 2 / 4) := by
  have hy2 : y ^ (-2 : ℝ) = (y ^ 2)⁻¹ := by
    rw [Real.rpow_neg hy.le, Real.rpow_ofNat]
  rw [deformedAccel_def, hy2]
  field_simp
  ring

end Papers.arxiv_2311_04065
