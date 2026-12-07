module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes G. Borgqvist, Fredrik Ohlsson,
Xingjian Zhou, Ruth E. Baker, "Construction of integrable generalised travelling wave models and
analytical solutions using Lie symmetries", arXiv:2310.08296 (v2),
https://arxiv.org/abs/2310.08296. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_08296.TravellingWaveReduction
public import PaperLib.Analysis.ODE.LienardCenter.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Classic Travelling Wave Models: Aronson–Newman Diffusion and Liénard Oscillators

This module formalizes the two remaining introductory examples from Section 1 (lines 104–110) of
Borgqvist, Ohlsson, Zhou, and Baker (`arXiv:2310.08296v2`):

1. **Aronson–Newman density-dependent diffusion analytical travelling-wave solution (line 104)**:
   For $D(u) = u^{-1}$, $\mu(u) = 0$, and $g(u) = u(1 - u)$, the sigmoid ansatz
   $u(z) = (1 + \Upsilon\exp(b z))^{-1}$ with $\Upsilon > 0$ has ODE residual
   $(1 - c b - b^2) u(z)(1 - u(z))$ and satisfies the travelling-wave ODE if and only if
   $b^2 + c b - 1 = 0$ (i.e., $b = (-c \pm \sqrt{c^2 + 4})/2$). We also prove the
   counterexample to the printed rate $b = 2(c + \sqrt{c^2 + 2})$ and $\Upsilon \le 0$ edge cases
   (constant steady state $u \equiv 1$ when $\Upsilon = 0$ and finite-point blowup when
   $\Upsilon < 0$).
2. **Liénard-type 5-parameter oscillatory ODE (lines 108–109)**:
   The travelling-wave ODE with $D(u) = 1$, $\mu(u) = k_1 u^q + k_2$, and
   $g(u) = k_3 u^{2q + 1} + k_4 u^{q + 1} + \lambda_1 u$ is bridged to the canonical
   `ODE.IsLienardSol` predicate from `PaperLib.Analysis.ODE.LienardCenter.Basic`, and its
   $k_1 = k_4 = 0$ specialization (at $k_2 = 0, k_3 = -1, \lambda_1 = 1, q = (k - 1)/2$) recovers
   Kaliappan's generalised Fisher–KPP model.

## Main declarations

- `Papers.«arxiv-2310.08296».aronsonNewmanSolution`,
  `Papers.«arxiv-2310.08296».aronsonNewmanSolution_ode_residual`,
  `Papers.«arxiv-2310.08296».travellingWaveODE_aronsonNewmanSolution_iff`,
  `Papers.«arxiv-2310.08296».travellingWaveODE_aronsonNewmanSolution_of_quadratic`,
  `Papers.«arxiv-2310.08296».travellingWaveODE_aronsonNewmanSolution_of_quadratic_neg`,
  `Papers.«arxiv-2310.08296».reactionDiffusionAdvectionPDE_aronsonNewmanSolution`,
  `Papers.«arxiv-2310.08296».not_travellingWaveODE_aronsonNewman_paperRate`,
  `Papers.«arxiv-2310.08296».not_tendsto_aronsonNewmanSolution_zero_upsilon_atTop`,
  `Papers.«arxiv-2310.08296».exists_aronsonNewman_singularity_of_upsilon_neg`.
- `Papers.«arxiv-2310.08296».lienardAdvection`,
  `Papers.«arxiv-2310.08296».lienardReaction`,
  `Papers.«arxiv-2310.08296».travellingWaveODE_of_isLienardSol`,
  `Papers.«arxiv-2310.08296».isLienardSol_iff_travellingWaveODE_of_c2`,
  `Papers.«arxiv-2310.08296».travellingWaveODE_lienard_k1_k4_zero`,
  `Papers.«arxiv-2310.08296».isLienardSol_kaliappanSolution`.

## Source correspondence

- Section 1, line 104 (Aronson–Newman density-dependent diffusion model):
  `Papers.«arxiv-2310.08296».aronsonNewmanSolution` and associated theorems.
- Section 1, lines 108–109 (Liénard-type oscillatory ODE and Kaliappan specialization):
  `Papers.«arxiv-2310.08296».lienardAdvection`,
  `Papers.«arxiv-2310.08296».lienardReaction`,
  `Papers.«arxiv-2310.08296».isLienardSol_iff_travellingWaveODE_of_c2`,
  `Papers.«arxiv-2310.08296».travellingWaveODE_lienard_k1_k4_zero`,
  `Papers.«arxiv-2310.08296».isLienardSol_kaliappanSolution`.

## Formalization notes

- **Section 1, line 104 (rate $b$ and sign of $\Upsilon$ in Aronson–Newman)**:
  (a) Direct substitution gives $(u^{-1} u_z)_z + c u_z + u(1 - u) = (1 - c b - b^2) u(1 - u)$,
  so $u$ solves the ODE iff $b^2 + c b - 1 = 0$, whereas the printed rate $b = 2(c + \sqrt{c^2+2})$
  gives $1 - c b - b^2 \neq 0$ (`not_travellingWaveODE_aronsonNewman_paperRate`).
  (b) Treating $\Upsilon$ as arbitrary ignores $\Upsilon = 0$ (constant $u \equiv 1$, failing decay
  to $0$) and $\Upsilon < 0$ (where $1 + \Upsilon \exp(bz) = 0$ at
  $z_0 = \frac{1}{b}\ln(-1/\Upsilon)$ and $u(z) > 1$ diverges as $z \to z_0^-$).
- **Section 1, line 108 (minor parameter typo)**: Text writes $\lambda_1 u$ in $g(u)$ and then lists
  $k_1, k_2, k_3, k_4, \lambda$ (omitting the subscript $1$).
-/

public section

namespace Papers.arxiv_2310_08296

/-! ### 1. Aronson–Newman Density-Dependent Diffusion Travelling Wave Solution -/

/-- The Aronson–Newman sigmoid travelling-wave profile
$$u(z) = (1 + \Upsilon \exp(b z))^{-1}$$
with exponential rate $b \in \mathbb{R}$ and integration constant $\Upsilon \in \mathbb{R}$. -/
noncomputable def aronsonNewmanSolution (b Upsilon z : ℝ) : ℝ :=
  (1 + Upsilon * Real.exp (b * z))⁻¹

theorem aronsonNewmanSolution_def (b Upsilon z : ℝ) :
    aronsonNewmanSolution b Upsilon z = (1 + Upsilon * Real.exp (b * z))⁻¹ := by
  rfl

@[simp, grind =]
theorem aronsonNewmanSolution_apply (b Upsilon z : ℝ) :
    aronsonNewmanSolution b Upsilon z = (1 + Upsilon * Real.exp (b * z))⁻¹ := by
  rfl

/-- For $\Upsilon > 0$, the denominator $1 + \Upsilon \exp(b z)$ is strictly greater than $1$ for
all $z \in \mathbb{R}$. -/
theorem one_lt_aronsonNewmanDenom {b Upsilon : ℝ} (hUps : 0 < Upsilon) (z : ℝ) :
    1 < 1 + Upsilon * Real.exp (b * z) := by
  have hmul : 0 < Upsilon * Real.exp (b * z) := mul_pos hUps (Real.exp_pos _)
  linarith

/-- For $\Upsilon > 0$, $u(z) = (1 + \Upsilon \exp(b z))^{-1}$ is strictly positive for all
$z \in \mathbb{R}$. -/
theorem aronsonNewmanSolution_pos {b Upsilon : ℝ} (hUps : 0 < Upsilon) (z : ℝ) :
    0 < aronsonNewmanSolution b Upsilon z := by
  rw [aronsonNewmanSolution_def]
  exact inv_pos.mpr (lt_trans zero_lt_one (one_lt_aronsonNewmanDenom hUps z))

/-- For $\Upsilon > 0$, $u(z) = (1 + \Upsilon \exp(b z))^{-1}$ is strictly bounded above by $1$ for
all $z \in \mathbb{R}$. -/
theorem aronsonNewmanSolution_lt_one {b Upsilon : ℝ} (hUps : 0 < Upsilon) (z : ℝ) :
    aronsonNewmanSolution b Upsilon z < 1 := by
  rw [aronsonNewmanSolution_def]
  exact inv_lt_one_of_one_lt₀ (one_lt_aronsonNewmanDenom hUps z)

/-- The sigmoid profile $u(z) = (1 + \Upsilon \exp(b z))^{-1}$ satisfies the logistic first-order
differential relation $u'(z) = -b u(z)(1 - u(z))$ wherever $1 + \Upsilon \exp(b z) \neq 0$. -/
theorem hasDerivAt_aronsonNewmanSolution {b Upsilon z : ℝ}
    (hdenom : 1 + Upsilon * Real.exp (b * z) ≠ 0) :
    HasDerivAt (aronsonNewmanSolution b Upsilon)
      (-b * aronsonNewmanSolution b Upsilon z * (1 - aronsonNewmanSolution b Upsilon z)) z := by
  have hlin : HasDerivAt (fun w ↦ b * w) b z := by
    simpa using (hasDerivAt_id z).const_mul b
  have hexp : HasDerivAt (fun w ↦ Real.exp (b * w)) (Real.exp (b * z) * b) z :=
    hlin.exp
  have hq :
      HasDerivAt (fun w ↦ 1 + Upsilon * Real.exp (b * w))
        (Upsilon * (Real.exp (b * z) * b)) z := by
    simpa using (hexp.const_mul Upsilon).const_add 1
  have hinv :
      HasDerivAt (aronsonNewmanSolution b Upsilon)
        (-(Upsilon * (Real.exp (b * z) * b)) / (1 + Upsilon * Real.exp (b * z)) ^ 2) z :=
    hq.inv hdenom
  convert hinv using 1
  rw [aronsonNewmanSolution_def]
  field_simp
  ring

/-- Explicit first derivative formula $u'(z) = -b u(z)(1 - u(z))$ for the Aronson–Newman sigmoid
profile wherever $1 + \Upsilon \exp(b z) \neq 0$. -/
theorem deriv_aronsonNewmanSolution {b Upsilon z : ℝ}
    (hdenom : 1 + Upsilon * Real.exp (b * z) ≠ 0) :
    deriv (aronsonNewmanSolution b Upsilon) z =
      -b * aronsonNewmanSolution b Upsilon z * (1 - aronsonNewmanSolution b Upsilon z) :=
  (hasDerivAt_aronsonNewmanSolution hdenom).deriv

/-- For $\Upsilon > 0$, the density-dependent diffusion flux $u(z)^{-1} u'(z)$ of the
Aronson–Newman profile simplifies to $-b (1 - u(z))$ for all $z \in \mathbb{R}$. -/
theorem aronsonNewmanSolution_inv_mul_deriv {b Upsilon : ℝ} (hUps : 0 < Upsilon) (z : ℝ) :
    (aronsonNewmanSolution b Upsilon z)⁻¹ * deriv (aronsonNewmanSolution b Upsilon) z =
      -b * (1 - aronsonNewmanSolution b Upsilon z) := by
  have hdenom : 1 + Upsilon * Real.exp (b * z) ≠ 0 :=
    ne_of_gt (lt_trans zero_lt_one (one_lt_aronsonNewmanDenom hUps z))
  have hu_ne : aronsonNewmanSolution b Upsilon z ≠ 0 :=
    ne_of_gt (aronsonNewmanSolution_pos hUps z)
  rw [deriv_aronsonNewmanSolution hdenom]
  field_simp

/-- Exact ODE residual identity for the Aronson–Newman profile with $D(u) = u^{-1}$, $\mu(u) = 0$,
and $g(u) = u(1 - u)$ when $\Upsilon > 0$:
$$\frac{\mathrm{d}}{\mathrm{d}z}\left(u(z)^{-1} u'(z)\right) + c u'(z) + u(z)(1 - u(z))
  = (1 - c b - b^2) u(z)(1 - u(z)).$$ -/
theorem aronsonNewmanSolution_ode_residual {b c Upsilon : ℝ} (hUps : 0 < Upsilon) (z : ℝ) :
    deriv (fun w ↦ (aronsonNewmanSolution b Upsilon w)⁻¹ *
        deriv (aronsonNewmanSolution b Upsilon) w) z +
      c * deriv (aronsonNewmanSolution b Upsilon) z +
      aronsonNewmanSolution b Upsilon z * (1 - aronsonNewmanSolution b Upsilon z) =
      (1 - c * b - b ^ 2) * aronsonNewmanSolution b Upsilon z *
        (1 - aronsonNewmanSolution b Upsilon z) := by
  have hflux :
      (fun w ↦ (aronsonNewmanSolution b Upsilon w)⁻¹ *
        deriv (aronsonNewmanSolution b Upsilon) w) =
      fun w ↦ -b * (1 - aronsonNewmanSolution b Upsilon w) := by
    ext w
    exact aronsonNewmanSolution_inv_mul_deriv hUps w
  have hdenom : 1 + Upsilon * Real.exp (b * z) ≠ 0 :=
    ne_of_gt (lt_trans zero_lt_one (one_lt_aronsonNewmanDenom hUps z))
  have hderiv_flux :
      HasDerivAt (fun w ↦ -b * (1 - aronsonNewmanSolution b Upsilon w))
        (-b * -(-b * aronsonNewmanSolution b Upsilon z *
          (1 - aronsonNewmanSolution b Upsilon z))) z :=
    ((hasDerivAt_aronsonNewmanSolution hdenom).const_sub 1).const_mul (-b)
  rw [hflux, hderiv_flux.deriv, deriv_aronsonNewmanSolution hdenom]
  ring

/-- **Exact quadratic characterization for the Aronson–Newman travelling-wave solution**: for
$\Upsilon > 0$, $u(z) = (1 + \Upsilon \exp(b z))^{-1}$ satisfies the density-dependent diffusion
travelling-wave ODE with $D(u) = u^{-1}$, $\mu(u) = 0$, and $g(u) = u(1 - u)$ if and only if
$b^2 + c b - 1 = 0$. -/
theorem travellingWaveODE_aronsonNewmanSolution_iff {b c Upsilon z : ℝ} (hUps : 0 < Upsilon) :
    travellingWaveODE (fun u ↦ u⁻¹) (fun _ ↦ 0) (fun u ↦ u * (1 - u)) c
      (aronsonNewmanSolution b Upsilon) z ↔ b ^ 2 + c * b - 1 = 0 := by
  rw [travellingWaveODE_iff]
  simp only [zero_add]
  rw [aronsonNewmanSolution_ode_residual hUps z]
  have hu_pos : 0 < aronsonNewmanSolution b Upsilon z := aronsonNewmanSolution_pos hUps z
  have hu_lt : aronsonNewmanSolution b Upsilon z < 1 := aronsonNewmanSolution_lt_one hUps z
  have hu_ne : aronsonNewmanSolution b Upsilon z ≠ 0 := ne_of_gt hu_pos
  have h1u_ne : 1 - aronsonNewmanSolution b Upsilon z ≠ 0 := ne_of_gt (sub_pos.mpr hu_lt)
  constructor
  · intro h
    have hmul : (1 - c * b - b ^ 2) * aronsonNewmanSolution b Upsilon z = 0 :=
      (mul_eq_zero.mp h.symm).resolve_right h1u_ne
    have hcoeff : 1 - c * b - b ^ 2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_right hu_ne
    linarith
  · intro h
    have hcoeff : 1 - c * b - b ^ 2 = 0 := by linarith
    rw [hcoeff, zero_mul, zero_mul]

/-- The quadratic root $b = (-c + \sqrt{c^2 + 4}) / 2$ satisfies $b^2 + c b - 1 = 0$ and yields
an exact Aronson–Newman travelling-wave solution for every $c \in \mathbb{R}$ and $\Upsilon > 0$. -/
theorem travellingWaveODE_aronsonNewmanSolution_of_quadratic (c : ℝ) {Upsilon : ℝ}
    (hUps : 0 < Upsilon) (z : ℝ) :
    travellingWaveODE (fun u ↦ u⁻¹) (fun _ ↦ 0) (fun u ↦ u * (1 - u)) c
      (aronsonNewmanSolution ((-c + Real.sqrt (c ^ 2 + 4)) / 2) Upsilon) z := by
  rw [travellingWaveODE_aronsonNewmanSolution_iff hUps]
  have hpos : 0 ≤ c ^ 2 + 4 := by positivity
  calc
    ((-c + Real.sqrt (c ^ 2 + 4)) / 2) ^ 2 + c * ((-c + Real.sqrt (c ^ 2 + 4)) / 2) - 1
      = (c ^ 2 + Real.sqrt (c ^ 2 + 4) ^ 2 - 2 * c * Real.sqrt (c ^ 2 + 4) -
          2 * c ^ 2 + 2 * c * Real.sqrt (c ^ 2 + 4) - 4) / 4 := by ring
    _ = (c ^ 2 + (c ^ 2 + 4) - 2 * c * Real.sqrt (c ^ 2 + 4) -
          2 * c ^ 2 + 2 * c * Real.sqrt (c ^ 2 + 4) - 4) / 4 := by
        rw [Real.sq_sqrt hpos]
    _ = 0 := by ring

/-- The quadratic root $b = (-c - \sqrt{c^2 + 4}) / 2$ also satisfies $b^2 + c b - 1 = 0$ and
yields an exact Aronson–Newman travelling-wave solution for every $c \in \mathbb{R}$ and
$\Upsilon > 0$. -/
theorem travellingWaveODE_aronsonNewmanSolution_of_quadratic_neg (c : ℝ) {Upsilon : ℝ}
    (hUps : 0 < Upsilon) (z : ℝ) :
    travellingWaveODE (fun u ↦ u⁻¹) (fun _ ↦ 0) (fun u ↦ u * (1 - u)) c
      (aronsonNewmanSolution ((-c - Real.sqrt (c ^ 2 + 4)) / 2) Upsilon) z := by
  rw [travellingWaveODE_aronsonNewmanSolution_iff hUps]
  have hpos : 0 ≤ c ^ 2 + 4 := by positivity
  calc
    ((-c - Real.sqrt (c ^ 2 + 4)) / 2) ^ 2 + c * ((-c - Real.sqrt (c ^ 2 + 4)) / 2) - 1
      = (c ^ 2 + Real.sqrt (c ^ 2 + 4) ^ 2 + 2 * c * Real.sqrt (c ^ 2 + 4) -
          2 * c ^ 2 - 2 * c * Real.sqrt (c ^ 2 + 4) - 4) / 4 := by ring
    _ = (c ^ 2 + (c ^ 2 + 4) + 2 * c * Real.sqrt (c ^ 2 + 4) -
          2 * c ^ 2 - 2 * c * Real.sqrt (c ^ 2 + 4) - 4) / 4 := by
        rw [Real.sq_sqrt hpos]
    _ = 0 := by ring

/-- Counterexample showing that the printed rate formula $b = 2(c + \sqrt{c^2 + 2})$ in Section 1,
line 104 gives $b^2 + c b - 1 = 7 \neq 0$ at $c = 0$, failing the travelling-wave ODE at
$\Upsilon = 1, z = 0$. -/
theorem not_travellingWaveODE_aronsonNewman_paperRate :
    ¬ travellingWaveODE (fun u ↦ u⁻¹) (fun _ ↦ 0) (fun u ↦ u * (1 - u)) 0
      (aronsonNewmanSolution (2 * (0 + Real.sqrt (0 ^ 2 + 2))) 1) 0 := by
  rw [travellingWaveODE_aronsonNewmanSolution_iff zero_lt_one]
  have hsq : Real.sqrt (0 ^ 2 + 2) ^ 2 = 2 := by
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  intro h
  have h7 :
      (2 * (0 + Real.sqrt (0 ^ 2 + 2))) ^ 2 + 0 * (2 * (0 + Real.sqrt (0 ^ 2 + 2))) - 1 = 7 := by
    calc
      (2 * (0 + Real.sqrt (0 ^ 2 + 2))) ^ 2 + 0 * (2 * (0 + Real.sqrt (0 ^ 2 + 2))) - 1
        = 4 * Real.sqrt (0 ^ 2 + 2) ^ 2 - 1 := by ring
      _ = 4 * 2 - 1 := by rw [hsq]
      _ = 7 := by norm_num
  linarith

/-- **PDE verification for the Aronson–Newman travelling wave**: for $\Upsilon > 0$ and
$b^2 + c b - 1 = 0$, $u(x, t) = (1 + \Upsilon \exp(b(x - c t)))^{-1}$ satisfies the
density-dependent diffusion PDE $\partial_t u = \partial_x(u^{-1} \partial_x u) + u(1 - u)$ for
all $(x, t) \in \mathbb{R}^2$. -/
theorem reactionDiffusionAdvectionPDE_aronsonNewmanSolution {b c Upsilon : ℝ}
    (hUps : 0 < Upsilon) (hb : b ^ 2 + c * b - 1 = 0) (x t : ℝ) :
    reactionDiffusionAdvectionPDE (fun u ↦ u⁻¹) (fun _ ↦ 0) (fun u ↦ u * (1 - u))
      (fun x' t' ↦ aronsonNewmanSolution b Upsilon (x' - c * t')) x t := by
  have hdenom : 1 + Upsilon * Real.exp (b * (x - c * t)) ≠ 0 :=
    ne_of_gt (lt_trans zero_lt_one (one_lt_aronsonNewmanDenom hUps (x - c * t)))
  have hU : DifferentiableAt ℝ (aronsonNewmanSolution b Upsilon) (x - c * t) :=
    (hasDerivAt_aronsonNewmanSolution hdenom).differentiableAt
  exact (reactionDiffusionAdvectionPDE_travellingWave_iff _ _ _ _ _ x t hU).mpr
    ((travellingWaveODE_aronsonNewmanSolution_iff hUps).mpr hb)

/-- When $\Upsilon = 0$, the Aronson–Newman formula degenerates to the constant function
$u \equiv 1$ and therefore does not decay to $0$ as $z \to \infty$. -/
theorem aronsonNewmanSolution_zero_upsilon_eq_one (b z : ℝ) :
    aronsonNewmanSolution b 0 z = 1 := by
  simp

theorem not_tendsto_aronsonNewmanSolution_zero_upsilon_atTop (b : ℝ) :
    ¬ Filter.Tendsto (aronsonNewmanSolution b 0) Filter.atTop (nhds 0) := by
  intro h0
  have hconst : Filter.Tendsto (aronsonNewmanSolution b 0) Filter.atTop (nhds 1) := by
    have hfun : aronsonNewmanSolution b 0 = fun _ : ℝ ↦ (1 : ℝ) := by
      ext z; exact aronsonNewmanSolution_zero_upsilon_eq_one b z
    rw [hfun]
    exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hconst h0)

/-- When $\Upsilon < 0$ and $b \neq 0$, the denominator $1 + \Upsilon\exp(bz)$ vanishes at
$z_0 = \frac{1}{b}\ln(-1/\Upsilon)$. -/
theorem exists_aronsonNewman_singularity_of_upsilon_neg {b Upsilon : ℝ} (hb : b ≠ 0)
    (hUps : Upsilon < 0) :
    ∃ z₀ : ℝ, 1 + Upsilon * Real.exp (b * z₀) = 0 := by
  refine ⟨(1 / b) * Real.log (-1 / Upsilon), ?_⟩
  have hUps_ne : Upsilon ≠ 0 := hUps.ne
  have harg_pos : 0 < -1 / Upsilon := div_pos_of_neg_of_neg (by norm_num) hUps
  have hbz : b * ((1 / b) * Real.log (-1 / Upsilon)) = Real.log (-1 / Upsilon) := by
    field_simp
  rw [hbz, Real.exp_log harg_pos]
  field_simp
  ring

/-- When $b > 0$ and $\Upsilon < 0$, the Aronson–Newman profile strictly exceeds $1$ on
$(-\infty, z_0)$ where $z_0 = \frac{1}{b}\ln(-1/\Upsilon)$, and blows up to $+\infty$ as
$z \to z_0^-$. -/
theorem one_lt_aronsonNewmanSolution_of_upsilon_neg {b Upsilon z : ℝ} (hb : 0 < b)
    (hUps : Upsilon < 0) (hz : z < (1 / b) * Real.log (-1 / Upsilon)) :
    1 < aronsonNewmanSolution b Upsilon z := by
  have harg_pos : 0 < -1 / Upsilon := div_pos_of_neg_of_neg (by norm_num) hUps
  have hUps_ne : Upsilon ≠ 0 := hUps.ne
  have hb_ne : b ≠ 0 := hb.ne'
  have hbz_lt : b * z < Real.log (-1 / Upsilon) := by
    have hm := mul_lt_mul_of_pos_left hz hb
    have hbc : b * ((1 / b) * Real.log (-1 / Upsilon)) = Real.log (-1 / Upsilon) := by field_simp
    rwa [hbc] at hm
  have hexp_lt : Real.exp (b * z) < -1 / Upsilon := by
    calc
      Real.exp (b * z) < Real.exp (Real.log (-1 / Upsilon)) := Real.exp_lt_exp.mpr hbz_lt
      _ = -1 / Upsilon := Real.exp_log harg_pos
  have hmul_gt : -1 < Upsilon * Real.exp (b * z) := by
    have hm := mul_lt_mul_of_neg_left hexp_lt hUps
    have h1 : Upsilon * (-1 / Upsilon) = -1 := by field_simp
    rwa [h1] at hm
  have hmul_neg : Upsilon * Real.exp (b * z) < 0 := mul_neg_of_neg_of_pos hUps (Real.exp_pos _)
  rw [aronsonNewmanSolution_def]
  exact (one_lt_inv₀ (by linarith)).mpr (by linarith)

theorem tendsto_aronsonNewmanSolution_atTop_nhdsWithin_of_upsilon_neg {b Upsilon : ℝ}
    (hb : 0 < b) (hUps : Upsilon < 0) :
    Filter.Tendsto (aronsonNewmanSolution b Upsilon)
      (nhdsWithin ((1 / b) * Real.log (-1 / Upsilon))
        (Set.Iio ((1 / b) * Real.log (-1 / Upsilon))))
      Filter.atTop := by
  set z₀ : ℝ := (1 / b) * Real.log (-1 / Upsilon)
  have harg_pos : 0 < -1 / Upsilon := div_pos_of_neg_of_neg (by norm_num) hUps
  have hUps_ne : Upsilon ≠ 0 := hUps.ne
  have hb_ne : b ≠ 0 := hb.ne'
  have hden0 : 1 + Upsilon * Real.exp (b * z₀) = 0 := by
    have hbz : b * z₀ = Real.log (-1 / Upsilon) := by dsimp [z₀]; field_simp
    rw [hbz, Real.exp_log harg_pos]
    field_simp
    ring
  have hden_pos : ∀ z ∈ Set.Iio z₀, 0 < 1 + Upsilon * Real.exp (b * z) := by
    intro z hz
    have hexp : Real.exp (b * z) < Real.exp (b * z₀) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hz hb)
    have hmul : Upsilon * Real.exp (b * z₀) < Upsilon * Real.exp (b * z) :=
      mul_lt_mul_of_neg_left hexp hUps
    linarith
  let g : ℝ → ℝ := fun z ↦ 1 + Upsilon * Real.exp (b * z)
  have hg_cont : Continuous g := by fun_prop
  have hg_nhds : Filter.Tendsto g (nhdsWithin z₀ (Set.Iio z₀)) (nhds 0) := by
    have h0 : Filter.Tendsto g (nhdsWithin z₀ (Set.Iio z₀)) (nhds (g z₀)) :=
      (hg_cont.continuousAt (x := z₀)).tendsto.mono_left nhdsWithin_le_nhds
    change Filter.Tendsto g (nhdsWithin z₀ (Set.Iio z₀))
      (nhds (1 + Upsilon * Real.exp (b * z₀))) at h0
    rwa [hden0] at h0
  have hg_within : Filter.Tendsto g (nhdsWithin z₀ (Set.Iio z₀)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g hg_nhds
      (eventually_mem_nhdsWithin.mono fun z hz ↦ hden_pos z hz)
  exact tendsto_inv_nhdsGT_zero.comp hg_within

/-! ### 2. Five-Parameter Liénard-Type Oscillatory ODE Bridge (Section 1, lines 108–109) -/

/-- Advection coefficient $\mu(u) = k_1 u^q + k_2$ of the five-parameter Liénard-type
oscillatory second-order ODE (Section 1, line 108). -/
noncomputable def lienardAdvection (k₁ k₂ q u : ℝ) : ℝ :=
  k₁ * u ^ q + k₂

theorem lienardAdvection_def (k₁ k₂ q u : ℝ) :
    lienardAdvection k₁ k₂ q u = k₁ * u ^ q + k₂ := by
  rfl

@[simp, grind =]
theorem lienardAdvection_apply (k₁ k₂ q u : ℝ) :
    lienardAdvection k₁ k₂ q u = k₁ * u ^ q + k₂ := by
  rfl

/-- Reaction source term $g(u) = k_3 u^{2q + 1} + k_4 u^{q + 1} + \lambda_1 u$ of the
five-parameter Liénard-type oscillatory second-order ODE (Section 1, line 108). -/
noncomputable def lienardReaction (k₃ k₄ lam₁ q u : ℝ) : ℝ :=
  k₃ * u ^ (2 * q + 1) + k₄ * u ^ (q + 1) + lam₁ * u

theorem lienardReaction_def (k₃ k₄ lam₁ q u : ℝ) :
    lienardReaction k₃ k₄ lam₁ q u =
      k₃ * u ^ (2 * q + 1) + k₄ * u ^ (q + 1) + lam₁ * u := by
  rfl

@[simp, grind =]
theorem lienardReaction_apply (k₃ k₄ lam₁ q u : ℝ) :
    lienardReaction k₃ k₄ lam₁ q u =
      k₃ * u ^ (2 * q + 1) + k₄ * u ^ (q + 1) + lam₁ * u := by
  rfl

/-- Every canonical `ODE.IsLienardSol` solution of the five-parameter Liénard system satisfies
the travelling-wave ODE `travellingWaveODE` with $D(u) = 1$. -/
theorem travellingWaveODE_of_isLienardSol {k₁ k₂ k₃ k₄ lam₁ q c : ℝ} {u : ℝ → ℝ}
    (hsol : ODE.IsLienardSol (fun v ↦ lienardAdvection k₁ k₂ q v + c)
      (lienardReaction k₃ k₄ lam₁ q) u) (z : ℝ) :
    travellingWaveODE (fun _ ↦ 1) (lienardAdvection k₁ k₂ q)
      (lienardReaction k₃ k₄ lam₁ q) c u z := by
  rw [travellingWaveODE_iff]
  simp only [one_mul]
  have hd2 := (hsol.hasDerivAt_second z).deriv
  linarith

/-- Twice-differentiable global bridge between `ODE.IsLienardSol` from
`PaperLib.Analysis.ODE.LienardCenter.Basic` and the five-parameter Liénard travelling-wave ODE
(Section 1, line 108). -/
theorem isLienardSol_iff_travellingWaveODE_of_c2 {k₁ k₂ k₃ k₄ lam₁ q c : ℝ} {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (deriv u)) :
    ODE.IsLienardSol (fun v ↦ lienardAdvection k₁ k₂ q v + c)
        (lienardReaction k₃ k₄ lam₁ q) u ↔
      ∀ z : ℝ, travellingWaveODE (fun _ ↦ 1) (lienardAdvection k₁ k₂ q)
        (lienardReaction k₃ k₄ lam₁ q) c u z := by
  constructor
  · intro h z
    exact travellingWaveODE_of_isLienardSol h z
  · intro hode
    rw [ODE.isLienardSol_iff]
    refine ⟨deriv u, fun z ↦ (hu z).hasDerivAt, fun z ↦ ?_⟩
    have hz := hode z
    rw [travellingWaveODE_iff] at hz
    simp only [one_mul] at hz
    have heq :
        deriv (deriv u) z =
          -((lienardAdvection k₁ k₂ q (u z) + c) * deriv u z +
            lienardReaction k₃ k₄ lam₁ q (u z)) := by
      linarith
    rw [← heq]
    exact (hdu z).hasDerivAt

/-- Setting $k_1 = k_4 = 0$ in the five-parameter Liénard travelling-wave ODE absorbs $k_2$ into the
effective wave speed $c + k_2$ and leaves the two-term power reaction
$k_3 u^{2q + 1} + \lambda_1 u$ (Section 1, line 108). -/
theorem travellingWaveODE_lienard_k1_k4_zero {k₂ k₃ lam₁ q c : ℝ} {u : ℝ → ℝ} {z : ℝ} :
    travellingWaveODE (fun _ ↦ 1) (lienardAdvection 0 k₂ q)
        (lienardReaction k₃ 0 lam₁ q) c u z ↔
      travellingWaveODE (fun _ ↦ 1) (fun _ ↦ 0)
        (fun v ↦ k₃ * v ^ (2 * q + 1) + lam₁ * v) (c + k₂) u z := by
  simp only [travellingWaveODE_iff, lienardAdvection_apply, lienardReaction_apply, zero_mul,
    zero_add, add_zero, add_comm k₂ c]

/-- Under $k_1 = k_2 = k_4 = 0$, $k_3 = -1$, $\lambda_1 = 1$, and $q = (k - 1)/2$, the
five-parameter Liénard reaction term equals `kaliappanProliferation k u`. -/
theorem lienardReaction_kaliappan (k u : ℝ) :
    lienardReaction (-1) 0 1 ((k - 1) / 2) u = kaliappanProliferation k u := by
  rw [lienardReaction_def, kaliappanProliferation_def]
  have hexp : 2 * ((k - 1) / 2) + 1 = k := by ring
  rw [hexp]
  ring

/-- Kaliappan's analytical travelling-wave solution ($k > 1$, $\Upsilon < 0$) is a global
`ODE.IsLienardSol` instance for the five-parameter Liénard system with
$k_1 = k_2 = k_4 = 0$, $k_3 = -1$, $\lambda_1 = 1$, $q = (k - 1)/2$, and
$c = \mathrm{kaliappanSpeed}(k)$. -/
theorem isLienardSol_kaliappanSolution {k Upsilon : ℝ} (hk : 1 < k) (hUps : Upsilon < 0) :
    ODE.IsLienardSol
      (fun v ↦ lienardAdvection 0 0 ((k - 1) / 2) v + kaliappanSpeed k)
      (lienardReaction (-1) 0 1 ((k - 1) / 2))
      (kaliappanSolution k Upsilon) := by
  rw [ODE.isLienardSol_iff]
  refine ⟨deriv (kaliappanSolution k Upsilon), fun z ↦ ?_, fun z ↦ ?_⟩
  · have hpos := kaliappanDenom_pos (k := k) hUps z
    exact (hasDerivAt_kaliappanSolution hpos).differentiableAt.hasDerivAt
  · have hpos := kaliappanDenom_pos (k := k) hUps z
    have hcont : Continuous (fun w ↦ 1 - Upsilon * Real.exp (kaliappanRate k * w)) := by fun_prop
    have hev : ∀ᶠ w in nhds z, 0 < 1 - Upsilon * Real.exp (kaliappanRate k * w) :=
      (hcont.tendsto z).eventually (lt_mem_nhds hpos)
    have heq :
        deriv (kaliappanSolution k Upsilon) =ᶠ[nhds z]
          fun w ↦
            (2 / (k - 1)) * kaliappanRate k * kaliappanSolution k Upsilon w *
              (1 / (1 - Upsilon * Real.exp (kaliappanRate k * w)) - 1) :=
      hev.mono fun w hw ↦ deriv_kaliappanSolution hw
    have hbase_diff :
        HasDerivAt (fun w ↦ 1 / (1 - Upsilon * Real.exp (kaliappanRate k * w)) - 1)
          (kaliappanRate k * (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z))) *
            (1 / (1 - Upsilon * Real.exp (kaliappanRate k * z)) - 1)) z := by
      have hlin : HasDerivAt (fun w ↦ kaliappanRate k * w) (kaliappanRate k) z := by
        simpa using (hasDerivAt_id z).const_mul (kaliappanRate k)
      have hq :
          HasDerivAt (fun w ↦ 1 - Upsilon * Real.exp (kaliappanRate k * w))
            (-(Upsilon * (Real.exp (kaliappanRate k * z) * kaliappanRate k))) z := by
        simpa using (hlin.exp.const_mul Upsilon).const_sub 1
      have hinv := (hq.inv hpos.ne').sub_const 1
      simp only [one_div]
      convert hinv using 1
      field_simp
      ring
    have hd2 : DifferentiableAt ℝ (deriv (kaliappanSolution k Upsilon)) z :=
      ((((hasDerivAt_kaliappanSolution hpos).const_mul
        ((2 / (k - 1)) * kaliappanRate k)).mul hbase_diff).congr_of_eventuallyEq
        heq).differentiableAt
    have hode := kaliappanSolution_solves_ode hk hpos
    have h_eq :
        deriv (deriv (kaliappanSolution k Upsilon)) z =
          -((lienardAdvection 0 0 ((k - 1) / 2) (kaliappanSolution k Upsilon z) +
              kaliappanSpeed k) * deriv (kaliappanSolution k Upsilon) z +
            lienardReaction (-1) 0 1 ((k - 1) / 2) (kaliappanSolution k Upsilon z)) := by
      rw [lienardAdvection_apply, lienardReaction_kaliappan, kaliappanProliferation_apply]
      linarith
    rw [← h_eq]
    exact hd2.hasDerivAt

end Papers.arxiv_2310_08296
